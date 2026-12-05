module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.ETSparseNonHomog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2410_12251.PrelimsBounds

/-!
# NP-hardness of $\mathrm{Gap\text{-}ETsparse}$ and Inapproximability (Theorem 2 & Corollary 1.1)

This module formalizes Section 4 (`Gap_ETSparse.tex`) and Appendix A.2 (`Appendix.tex`) of
Baraskar–Dewan–Saha–Sinha:

- **Shared gap-exponent arithmetic** (`exists_gapExponent`, `gap_sparsity_bound`): reduces any
  characteristic `p` and constant `ε ∈ (0, 1/3)` to a fixed polynomial exponent `K(ε)` ensuring
  `s ^ (1/3 - ε) * s₀ ≤ (d_base + 1) ^ 3` and `s₀ < s ^ (1/3 - ε) * s₀`.
- **Higher-order sparsity & 2-variable linear-form rigidity** (`polySparsity_pow_ge_cube_of_three`,
  `linearForm_two_var_structure`): unifies characteristic `0`, odd prime `p`, and characteristic `2`
  (covering both linear and affine forms).
- **Theorem 2(1) & Corollary 1.1(1) (non-homogeneous)**: `etAff_unsat_gap` (Lemmas 4.1, 4.3, 4.4,
  A.5, A.6, A.7), `theorem_gapETsparse_npHard_nonHomog`, and
  `corollary_sparseOrbitComplexity_approx_npHard_nonHomog`.
- **Theorem 2(2) & Corollary 1.1(2) (homogeneous)**: `etHom_unsat_gap` (Lemmas 4.2, 4.5, 4.6),
  `theorem_gapETsparse_npHard_homog`, and
  `corollary_sparseOrbitComplexity_approx_npHard_homog`.
- **Unconditional non-degenerate witness**: `witness_gapETsparse`.
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

/-! ### Shared gap-exponent arithmetic and higher-order sparsity lemmas -/

section GapArithmetic

/-- Choose a fixed integer exponent `K ≥ 2` (depending only on `ε > 0`) such that
`3 ≤ 3 * K * ε`. -/
theorem exists_gapExponent {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ (3 : ℝ) ≤ (3 * K : ℕ) * ε := by
  obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 2 K0, le_max_left _ _, ?_⟩
  have h1 : (1 : ℝ) < (max 2 K0 : ℝ) * ε := by
    have hKle : (K0 : ℝ) ≤ (max 2 K0 : ℝ) := by exact_mod_cast le_max_right 2 K0
    have hlt : 1 / ε < (max 2 K0 : ℝ) := lt_of_lt_of_le hK0 hKle
    exact (div_lt_iff₀ hε).1 hlt
  push_cast
  linarith

/-- Unified real-valued gap inequality for `Gap-ETsparse` (non-homogeneous and homogeneous) and
`Gap-SETsparse` over every characteristic `p` (`C = max 1 p`). -/
theorem gap_sparsity_bound {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3)
    {K C n m dBase dMid s s₀ : ℕ}
    (hK2 : 2 ≤ K) (hKε : (3 : ℝ) ≤ (3 * K : ℕ) * ε)
    (hC : 1 ≤ C) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hdBase : (16 * C * (n + m + 1)) ^ K ≤ dBase)
    (hdMid : dMid ≤ C * (m * (dBase + 1) ^ 2 + 2))
    (hs₀_eq : s₀ = 1 + n * (dMid + 3) + m * (dBase + 1) ^ 2)
    (hs_lo : (dBase + 1) ^ 3 ≤ s)
    (hs_hi : s ≤ 1 + n * (2 * dMid + 3) + m * (dBase + 1) ^ 3) :
    (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (s₀ : ℝ) ≤ ((dBase + 1) ^ 3 : ℝ) ∧
    (s₀ : ℝ) < (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (s₀ : ℝ) ∧
    2 ≤ s ∧ 1 ≤ s₀ := by
  set B := 16 * C * (n + m + 1)
  have hB_ge : 48 ≤ B := by
    have hnm : 3 ≤ n + m + 1 := by omega
    calc 48 = 16 * 1 * 3 := by norm_num
      _ ≤ 16 * C * (n + m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 hC) hnm
  have hB_le_dBase : B ≤ dBase := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ K := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ dBase := hdBase
  have hdBase_pos : 1 ≤ dBase + 1 := Nat.succ_pos _
  have hdBase2_pos : 1 ≤ (dBase + 1) ^ 2 := by nlinarith
  have hdMid_ub : dMid ≤ 3 * C * m * (dBase + 1) ^ 2 := by
    have h2le : 2 ≤ 2 * (m * (dBase + 1) ^ 2) := by
      have : 1 ≤ m * (dBase + 1) ^ 2 := Nat.mul_pos hm hdBase2_pos
      omega
    calc dMid ≤ C * (m * (dBase + 1) ^ 2 + 2) := hdMid
      _ ≤ C * (m * (dBase + 1) ^ 2 + 2 * (m * (dBase + 1) ^ 2)) :=
          Nat.mul_le_mul_left C (Nat.add_le_add_left h2le _)
      _ = 3 * C * m * (dBase + 1) ^ 2 := by ring
  have hCmn_ge1 : 1 ≤ C * m * n * (dBase + 1) ^ 2 := by
    have h1 : 1 ≤ C * m := Nat.mul_pos hC hm
    have h2 : 1 ≤ C * m * n := Nat.mul_pos h1 hn
    exact Nat.mul_pos h2 hdBase2_pos
  have hmn_d2 : m * (dBase + 1) ^ 2 ≤ C * m * n * (dBase + 1) ^ 2 := by
    have h1 : 1 ≤ C * n := Nat.mul_pos hC hn
    calc m * (dBase + 1) ^ 2 = 1 * (m * (dBase + 1) ^ 2) := (one_mul _).symm
      _ ≤ (C * n) * (m * (dBase + 1) ^ 2) := Nat.mul_le_mul_right _ h1
      _ = C * m * n * (dBase + 1) ^ 2 := by ring
  have hn_le : n ≤ C * m * n * (dBase + 1) ^ 2 := by
    have h1 : 1 ≤ C * m * (dBase + 1) ^ 2 := Nat.mul_pos (Nat.mul_pos hC hm) hdBase2_pos
    calc n = 1 * n := (one_mul n).symm
      _ ≤ (C * m * (dBase + 1) ^ 2) * n := Nat.mul_le_mul_right n h1
      _ = C * m * n * (dBase + 1) ^ 2 := by ring
  have hs₀_ub : s₀ ≤ 8 * C * m * n * (dBase + 1) ^ 2 := by
    have hnd : n * dMid ≤ 3 * C * m * n * (dBase + 1) ^ 2 := by
      calc n * dMid ≤ n * (3 * C * m * (dBase + 1) ^ 2) := Nat.mul_le_mul_left n hdMid_ub
        _ = 3 * C * m * n * (dBase + 1) ^ 2 := by ring
    rw [hs₀_eq]
    have hexp : 1 + n * (dMid + 3) + m * (dBase + 1) ^ 2 =
        1 + n * dMid + 3 * n + m * (dBase + 1) ^ 2 := by ring
    rw [hexp]
    have h8 : 8 * C * m * n * (dBase + 1) ^ 2 =
        C * m * n * (dBase + 1) ^ 2 + 3 * C * m * n * (dBase + 1) ^ 2 +
          3 * (C * m * n * (dBase + 1) ^ 2) + C * m * n * (dBase + 1) ^ 2 := by ring
    omega
  have hs_ub : s ≤ 2 * m * (dBase + 1) ^ 3 := by
    have hnd2 : 2 * (n * dMid) ≤ 6 * C * m * n * (dBase + 1) ^ 2 := by
      have hnd : n * dMid ≤ 3 * C * m * n * (dBase + 1) ^ 2 := by
        calc n * dMid ≤ n * (3 * C * m * (dBase + 1) ^ 2) := Nat.mul_le_mul_left n hdMid_ub
          _ = 3 * C * m * n * (dBase + 1) ^ 2 := by ring
      have h6 : 6 * C * m * n * (dBase + 1) ^ 2 = 2 * (3 * C * m * n * (dBase + 1) ^ 2) := by ring
      omega
    have hpre : 1 + n * (2 * dMid + 3) ≤ 10 * C * m * n * (dBase + 1) ^ 2 := by
      have hexp : 1 + n * (2 * dMid + 3) = 1 + 2 * (n * dMid) + 3 * n := by ring
      rw [hexp]
      have h10 : 10 * C * m * n * (dBase + 1) ^ 2 =
          C * m * n * (dBase + 1) ^ 2 + 6 * C * m * n * (dBase + 1) ^ 2 +
            3 * (C * m * n * (dBase + 1) ^ 2) := by ring
      omega
    have h10Cn : 10 * C * n ≤ dBase + 1 := by
      have : 10 * C * n ≤ B := by
        calc 10 * C * n ≤ 16 * C * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right C (by omega))
          _ ≤ 16 * C * (n + m + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hpre2 : 10 * C * m * n * (dBase + 1) ^ 2 ≤ m * (dBase + 1) ^ 3 := by
      calc 10 * C * m * n * (dBase + 1) ^ 2
          = m * (10 * C * n) * (dBase + 1) ^ 2 := by ring
        _ ≤ m * (dBase + 1) * (dBase + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m h10Cn)
        _ = m * (dBase + 1) ^ 3 := by ring
    calc s ≤ 1 + n * (2 * dMid + 3) + m * (dBase + 1) ^ 3 := hs_hi
      _ ≤ m * (dBase + 1) ^ 3 + m * (dBase + 1) ^ 3 := Nat.add_le_add_right (hpre.trans hpre2) _
      _ = 2 * m * (dBase + 1) ^ 3 := by ring
  have hs_ge2 : 2 ≤ s := by
    have : 2 ≤ (dBase + 1) ^ 3 := by nlinarith
    omega
  have hs₀_pos_nat : 1 ≤ s₀ := by omega
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀_pos_nat
  have hstrict : (s₀ : ℝ) < (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (s₀ : ℝ) := by
    have hrpow_gt1 : (1 : ℝ) < (s : ℝ) ^ ((1 : ℝ) / 3 - ε) :=
      Real.one_lt_rpow hs_gt1 (by linarith)
    nlinarith
  have hs_third : (s : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * m : ℝ) * (dBase + 1 : ℝ) := by
    have h2m_ge1 : (1 : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    have h2m_pow : (2 * m : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * m : ℝ) := by
      calc (2 * m : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by norm_num)
        _ = (2 * m : ℝ) := Real.rpow_one _
    have hd_pow : (((dBase + 1 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) = (dBase + 1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (s : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ((2 * m * (dBase + 1) ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs_ub) (by norm_num)
      _ = ((2 * m : ℝ) * (dBase + 1 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by push_cast; rfl
      _ = (2 * m : ℝ) ^ ((1 : ℝ) / 3) * ((dBase + 1 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 * m : ℝ) ^ ((1 : ℝ) / 3) * (dBase + 1 : ℝ) := by rw [hd_pow]
      _ ≤ (2 * m : ℝ) * (dBase + 1 : ℝ) := mul_le_mul_of_nonneg_right h2m_pow (by positivity)
  have hs_eps : (16 * C * m ^ 2 * n : ℝ) ≤ (s : ℝ) ^ ε := by
    have hB_pow : B ^ (3 * K) ≤ s := by
      calc B ^ (3 * K) = (B ^ K) ^ 3 := by rw [← pow_mul, mul_comm]
        _ ≤ dBase ^ 3 := Nat.pow_le_pow_left hdBase 3
        _ ≤ (dBase + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) 3
        _ ≤ s := hs_lo
    have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
    have hB3_ge : 16 * C * m ^ 2 * n ≤ B ^ 3 := by
      have hmle : m ≤ n + m + 1 := by omega
      have hnle : n ≤ n + m + 1 := by omega
      have h16C : 16 * C ≤ (16 * C) ^ 3 := by
        have hpos : 1 ≤ 16 * C := by omega
        calc 16 * C = (16 * C) ^ 1 := (pow_one _).symm
          _ ≤ (16 * C) ^ 3 := Nat.pow_le_pow_right hpos (by omega)
      calc 16 * C * m ^ 2 * n
          = (16 * C) * (m * m * n) := by ring
        _ ≤ (16 * C) ^ 3 * ((n + m + 1) * (n + m + 1) * (n + m + 1)) :=
            Nat.mul_le_mul h16C (Nat.mul_le_mul (Nat.mul_le_mul hmle hmle) hnle)
        _ = (16 * C * (n + m + 1)) ^ 3 := by ring
    calc (16 * C * m ^ 2 * n : ℝ)
        ≤ ((B ^ 3 : ℕ) : ℝ) := by exact_mod_cast hB3_ge
      _ = (B : ℝ) ^ (3 : ℝ) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (B : ℝ) 3]; norm_num
      _ ≤ (B : ℝ) ^ (((3 * K : ℕ) : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le hB_ge1 hKε
      _ = ((B : ℝ) ^ ((3 * K : ℕ) : ℝ)) ^ ε := Real.rpow_mul (by positivity) _ _
      _ = ((B ^ (3 * K) : ℕ) : ℝ) ^ ε := by rw [Real.rpow_natCast, Nat.cast_pow]
      _ ≤ (s : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hB_pow) hε0.le
  have hmain : (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (s₀ : ℝ) ≤ ((dBase + 1) ^ 3 : ℝ) := by
    have hse_pos : (0 : ℝ) < (s : ℝ) ^ ε := Real.rpow_pos_of_pos hs_pos ε
    have hprod_le : (s : ℝ) ^ ((1 : ℝ) / 3) * (s₀ : ℝ) ≤
        ((dBase + 1) ^ 3 : ℝ) * (s : ℝ) ^ ε := by
      have hs₀_real : (s₀ : ℝ) ≤ (8 * C * m * n : ℝ) * (dBase + 1 : ℝ) ^ 2 := by
        exact_mod_cast hs₀_ub
      calc (s : ℝ) ^ ((1 : ℝ) / 3) * (s₀ : ℝ)
          ≤ ((2 * m : ℝ) * (dBase + 1 : ℝ)) * ((8 * C * m * n : ℝ) * (dBase + 1 : ℝ) ^ 2) :=
            mul_le_mul hs_third hs₀_real (by positivity) (by positivity)
        _ = ((dBase + 1) ^ 3 : ℝ) * (16 * C * m ^ 2 * n : ℝ) := by ring
        _ ≤ ((dBase + 1) ^ 3 : ℝ) * (s : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hs_eps (by positivity)
    have hrw : (s : ℝ) ^ ((1 : ℝ) / 3 - ε) * (s₀ : ℝ) * (s : ℝ) ^ ε =
        (s : ℝ) ^ ((1 : ℝ) / 3) * (s₀ : ℝ) := by
      rw [mul_right_comm, ← Real.rpow_add hs_pos, sub_add_cancel]
    exact le_of_mul_le_mul_right (hrw.symm ▸ hprod_le) hse_pos
  exact ⟨hmain, hstrict, hs_ge2, hs₀_pos_nat⟩

end GapArithmetic

section HigherOrderRigidity

variable {F : Type*} [Field F]

/-- Degree-0/degree-1 support splitting for `ℓ + C c` where `ℓ` is a linear form. -/
private theorem polySparsity_linearForm_add_C [DecidableEq F] {N : ℕ} {ℓ : MvPolynomial (Fin N) F}
    (hℓ : IsLinearForm ℓ) (c : F) :
    polySparsity (ℓ + C c) = polySparsity ℓ + if c = 0 then 0 else 1 := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [hc, ↓reduceIte]
    have hdisj : Disjoint ℓ.support (C c : MvPolynomial (Fin N) F).support := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have hdeg1 := (isLinearForm_iff_isHomogeneous ℓ).1 hℓ (MvPolynomial.mem_support_iff.1 hm1)
      rw [MvPolynomial.C_apply, MvPolynomial.support_monomial] at hm2
      simp only [hc, ↓reduceIte, Finset.mem_singleton] at hm2
      subst hm2
      simp at hdeg1
    rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.C_apply,
      polySparsity_monomial_of_ne_zero 0 hc]

/-- Higher-order power lower bound: for any `d = roundToGoodDeg (ringChar F) x` with
`(dBase + 1)^2 ≤ x + 1` and `1 ≤ dBase`, if `h = ℓ + C c` has `polySparsity h ≥ 3`, then
`(dBase + 1)^3 ≤ polySparsity (h ^ d)`. Works uniformly in char 0, odd prime `p`, and char 2. -/
theorem polySparsity_pow_ge_cube_of_three {N : ℕ} {ℓ : MvPolynomial (Fin N) F}
    (hℓ : IsLinearForm ℓ) (c : F) (h3 : 3 ≤ polySparsity (ℓ + C c))
    {x dBase : ℕ} (hdBase : 1 ≤ dBase) (hx : (dBase + 1) ^ 2 ≤ x + 1) :
    (dBase + 1) ^ 3 ≤ polySparsity ((ℓ + C c) ^ roundToGoodDeg (ringChar F) x) := by
  classical
  set p := ringChar F
  set d := roundToGoodDeg p x
  have hd_ge : (dBase + 1) ^ 2 ≤ d + 1 := by
    have := le_roundToGoodDeg p x
    omega
  rcases CharP.char_is_prime_or_zero F p with hp | h0
  · have : CharP F p := ringChar.charP F
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 ≤ p := hp.two_le
    set k := Nat.clog p (x + 1)
    have hd_eq : d = p ^ k - 1 := roundToGoodDeg_eq_of_two_le hp2 x
    have hpk_ge : (dBase + 1) ^ 2 ≤ p ^ k := by
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      omega
    have hpow_ge : (((dBase + 1) ^ 3 : ℕ) : ℝ) ≤ (polySparsity ((ℓ + C c) ^ d) : ℝ) := by
      by_cases hp_eq2 : p = 2
      · have : CharP F 2 := hp_eq2 ▸ ringChar.charP F
        have hpk2_ge : (dBase + 1) ^ 2 ≤ 2 ^ k := hp_eq2 ▸ hpk_ge
        have hd_eq2 : d = 2 ^ k - 1 := hp_eq2 ▸ hd_eq
        have hr1 : (((dBase + 1) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ ((158 : ℝ) / 100) := by
          have hd1_ge1 : (1 : ℝ) ≤ ((dBase + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ dBase + 1)
          calc (((dBase + 1) ^ 3 : ℕ) : ℝ)
              = ((dBase + 1 : ℕ) : ℝ) ^ (3 : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast]; norm_num
            _ ≤ ((dBase + 1 : ℕ) : ℝ) ^ ((2 : ℝ) * ((158 : ℝ) / 100)) :=
                Real.rpow_le_rpow_of_exponent_le hd1_ge1 (by norm_num)
            _ = (((dBase + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ ((158 : ℝ) / 100) :=
                Real.rpow_mul (by positivity) _ _
            _ = (((dBase + 1) ^ 2 : ℕ) : ℝ) ^ ((158 : ℝ) / 100) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast]; norm_num
            _ ≤ ((2 ^ k : ℕ) : ℝ) ^ ((158 : ℝ) / 100) :=
                Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpk2_ge) (by norm_num)
        refine hr1.trans ?_
        rw [hd_eq2]
        by_cases hc : c = 0
        · subst hc; simp only [map_zero, add_zero] at h3 ⊢
          exact polySparsity_linearForm_ge_three_pow_charTwo hℓ
            (hℓ.polySparsity_eq_card_vars ▸ h3) k
        · have h2v : 2 ≤ ℓ.vars.card := by
            rw [polySparsity_linearForm_add_C hℓ c] at h3
            simp only [hc, ↓reduceIte] at h3
            rw [← hℓ.polySparsity_eq_card_vars]; omega
          exact polySparsity_affineForm_ge_two_pow_charTwo hℓ h2v hc k
      · have hp3 : 3 ≤ p := by omega
        have hr1 : (((dBase + 1) ^ 3 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ((163 : ℝ) / 100) := by
          have hd1_ge1 : (1 : ℝ) ≤ ((dBase + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ dBase + 1)
          calc (((dBase + 1) ^ 3 : ℕ) : ℝ)
              = ((dBase + 1 : ℕ) : ℝ) ^ (3 : ℝ) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast]; norm_num
            _ ≤ ((dBase + 1 : ℕ) : ℝ) ^ ((2 : ℝ) * ((163 : ℝ) / 100)) :=
                Real.rpow_le_rpow_of_exponent_le hd1_ge1 (by norm_num)
            _ = (((dBase + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ ((163 : ℝ) / 100) :=
                Real.rpow_mul (by positivity) _ _
            _ = (((dBase + 1) ^ 2 : ℕ) : ℝ) ^ ((163 : ℝ) / 100) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast]; norm_num
            _ ≤ ((p ^ k : ℕ) : ℝ) ^ ((163 : ℝ) / 100) :=
                Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpk_ge) (by norm_num)
        refine hr1.trans ?_
        rw [hd_eq]
        by_cases hc : c = 0
        · subst hc; simp only [map_zero, add_zero] at h3 ⊢
          exact polySparsity_linearForm_ge_three_pow_charP_odd hp3 hℓ
            (hℓ.polySparsity_eq_card_vars ▸ h3) k
        · have h2v : 2 ≤ ℓ.vars.card := by
            rw [polySparsity_linearForm_add_C hℓ c] at h3
            simp only [hc, ↓reduceIte] at h3
            rw [← hℓ.polySparsity_eq_card_vars]; omega
          exact polySparsity_affineForm_ge_two_pow_charP_odd hp3 hℓ h2v hc k
    exact_mod_cast hpow_ge
  · have hcp0 : CharP F 0 := by rw [← h0]; exact ringChar.charP F
    have hcz : CharZero F := CharP.charP_to_charZero F
    have htri : (d + 1) * (d + 2) / 2 ≤ polySparsity ((ℓ + C c) ^ d) := by
      by_cases hc : c = 0
      · subst hc; simp only [map_zero, add_zero] at h3 ⊢
        exact polySparsity_linearForm_ge_three_pow_largeChar hℓ
          (hℓ.polySparsity_eq_card_vars ▸ h3) (Or.inl hcz)
      · have h2v : 2 ≤ ℓ.vars.card := by
          rw [polySparsity_linearForm_add_C hℓ c] at h3
          simp only [hc, ↓reduceIte] at h3
          rw [← hℓ.polySparsity_eq_card_vars]; omega
        exact polySparsity_affineForm_ge_two_pow_largeChar hℓ h2v hc (Or.inl hcz)
    have hcube : (dBase + 1) ^ 3 ≤ (d + 1) * (d + 2) / 2 := by
      have h2mul : 2 * (dBase + 1) ^ 3 ≤ (d + 1) * (d + 2) := by
        have h4 : 2 * (dBase + 1) ^ 3 ≤ (dBase + 1) ^ 2 * (dBase + 1) ^ 2 := by
          have : 2 ≤ dBase + 1 := by omega
          calc 2 * (dBase + 1) ^ 3 ≤ (dBase + 1) * (dBase + 1) ^ 3 :=
                Nat.mul_le_mul_right _ this
            _ = (dBase + 1) ^ 2 * (dBase + 1) ^ 2 := by ring
        calc 2 * (dBase + 1) ^ 3 ≤ (dBase + 1) ^ 2 * (dBase + 1) ^ 2 := h4
          _ ≤ (d + 1) * (d + 2) := Nat.mul_le_mul hd_ge (by omega)
      omega
    exact hcube.trans htri

/-- **Two-variable affine/linear rigidity**: if `ℓx = C α * X v` (`α ≠ 0`) and `ℓy` are linearly
independent linear forms, and both `ℓy + ℓx + C c` and `(if isChar2 then ℓy else ℓy - ℓx) + C c`
have sparsity `≤ 2`, then `c = 0` and `ℓy = C β * X w + C γ * (C α * X v)` with `β ≠ 0`, `w ≠ v`. -/
theorem linearForm_two_var_structure {N : ℕ} {isChar2 : Bool}
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    {ℓx ℓy : MvPolynomial (Fin N) F} (hℓx : IsLinearForm ℓx) (hℓy : IsLinearForm ℓy)
    (hli : ∀ a b : F, a • ℓx + b • ℓy = 0 → a = 0 ∧ b = 0)
    {v : Fin N} {α : F} (hα : α ≠ 0) (hx : ℓx = C α * X v)
    (c : F)
    (h2le : polySparsity (ℓy + ℓx + C c) ≤ 2)
    (h3le : polySparsity ((if isChar2 then ℓy else ℓy - ℓx) + C c) ≤ 2) :
    c = 0 ∧ ∃ (w : Fin N) (β γ : F), β ≠ 0 ∧ w ≠ v ∧
      ℓy = C β * X w + C γ * (C α * X v) := by
  classical
  let ℓ₂ : MvPolynomial (Fin N) F := ℓy + ℓx
  let ℓ₃ : MvPolynomial (Fin N) F := if isChar2 then ℓy else ℓy - ℓx
  have hℓ₂_lin : IsLinearForm ℓ₂ :=
    (isLinearForm_iff_isHomogeneous _).2
      (((isLinearForm_iff_isHomogeneous _).1 hℓy).add ((isLinearForm_iff_isHomogeneous _).1 hℓx))
  have hℓ₃_lin : IsLinearForm ℓ₃ := by
    dsimp only [ℓ₃]; cases isChar2
    · exact (isLinearForm_iff_isHomogeneous _).2
        (((isLinearForm_iff_isHomogeneous _).1 hℓy).sub ((isLinearForm_iff_isHomogeneous _).1 hℓx))
    · exact hℓy
  have hℓ₂_ne : ℓ₂ ≠ 0 := by
    intro h0
    have := (hli 1 1 (by simpa [ℓ₂, add_comm] using h0)).1
    exact one_ne_zero this
  have hℓ₃_ne : ℓ₃ ≠ 0 := by
    intro h0; dsimp only [ℓ₃] at h0; cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h0
      have := (hli (-1) 1 (by
        rw [neg_smul, one_smul, one_smul, add_comm, ← sub_eq_add_neg]; exact h0)).2
      exact one_ne_zero this
    · simp only [↓reduceIte] at h0
      have := (hli 0 1 (by simpa using h0)).2
      exact one_ne_zero this
  have hℓ₂_pos : 1 ≤ polySparsity ℓ₂ := by
    rw [polySparsity_eq_card_support]
    exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓ₂_ne)
  have hℓ₃_pos : 1 ≤ polySparsity ℓ₃ := by
    rw [polySparsity_eq_card_support]
    exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓ₃_ne)
  -- Step 1: Show `c = 0`.
  have hc0 : c = 0 := by
    by_contra hc
    rw [polySparsity_linearForm_add_C hℓ₂_lin c] at h2le
    rw [polySparsity_linearForm_add_C hℓ₃_lin c] at h3le
    simp only [hc, ↓reduceIte] at h2le h3le
    have hsp2 : polySparsity ℓ₂ = 1 := by omega
    have hsp3 : polySparsity ℓ₃ = 1 := by omega
    obtain ⟨w, β, hβ, hℓ₂_eq⟩ := hℓ₂_lin.eq_C_mul_X_of_polySparsity_eq_one hsp2
    obtain ⟨z, γ, hγ, hℓ₃_eq⟩ := hℓ₃_lin.eq_C_mul_X_of_polySparsity_eq_one hsp3
    cases h2 : isChar2
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar hℓ₃_eq ℓ₃
      by_cases hwz : w = z
      · subst hwz
        have hsub : ℓ₂ - ℓ₃ = C (β - γ) * X w := by rw [hℓ₂_eq, hℓ₃_eq, map_sub]; ring
        have hadd : ℓ₂ + ℓ₃ = C (β + γ) * X w := by rw [hℓ₂_eq, hℓ₃_eq, map_add]; ring
        have h2x : ℓ₂ - ℓ₃ = C (2 : F) * ℓx := by
          dsimp only [ℓ₂, ℓ₃]; simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rw [map_ofNat]; ring
        have h2y : ℓ₂ + ℓ₃ = C (2 : F) * ℓy := by
          dsimp only [ℓ₂, ℓ₃]; simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rw [map_ofNat]; ring
        have hdep : (2 * (β + γ)) • ℓx + (-(2 * (β - γ))) • ℓy = 0 := by
          have h1 : (β + γ) • (C (2 : F) * ℓx) - (β - γ) • (C (2 : F) * ℓy) = 0 := by
            rw [← h2x, ← h2y, hsub, hadd, smul_eq_C_mul, smul_eq_C_mul]; ring
          have h2 : (2 * (β + γ)) • ℓx + (-(2 * (β - γ))) • ℓy =
              (β + γ) • (C (2 : F) * ℓx) - (β - γ) • (C (2 : F) * ℓy) := by
            simp only [smul_eq_C_mul, map_mul, map_neg, map_ofNat]; ring
          rw [h2, h1]
        have hzero := (hli _ _ hdep).2
        have hbg : β - γ = 0 := by
          have : 2 * (β - γ) = 0 := neg_eq_zero.1 hzero
          exact (mul_eq_zero.1 this).resolve_left hchar
        have h2x0 : C (2 : F) * ℓx = 0 := by rw [← h2x, hsub, hbg, map_zero, zero_mul]
        have h2x_eq : (2 : F) • ℓx + (0 : F) • ℓy = 0 := by
          simpa [smul_eq_C_mul, map_ofNat] using h2x0
        exact hchar (hli 2 0 h2x_eq).1
      · have h2x : ℓ₂ - ℓ₃ = C (2 * α) * X v := by
          dsimp only [ℓ₂, ℓ₃]; simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rw [hx, map_mul, map_ofNat]; ring
        have hsp_lhs : polySparsity (ℓ₂ - ℓ₃) = 2 := by
          rw [hℓ₂_eq, hℓ₃_eq, sub_eq_add_neg, show -(C γ * X z) =
            C (-γ) * X z by rw [map_neg]; ring]
          have hdisj : Disjoint (C β * X w : MvPolynomial (Fin N) F).support
              (C (-γ) * X z).support := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
              MvPolynomial.C_mul_monomial, mul_one, mul_one, MvPolynomial.support_monomial,
              MvPolynomial.support_monomial]
            simp only [hβ, neg_ne_zero.2 hγ, ↓reduceIte, Finset.disjoint_singleton]
            intro h
            have := congrArg (fun f : Fin N →₀ ℕ => f w) h
            simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hwz] at this
          rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
            polySparsity_monomial_of_ne_zero _ hβ,
            polySparsity_monomial_of_ne_zero _ (neg_ne_zero.2 hγ)]
        have hsp_rhs : polySparsity (C (2 * α) * X v) = 1 := by
          rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
            polySparsity_monomial_of_ne_zero _ (mul_ne_zero hchar hα)]
        rw [h2x] at hsp_lhs; omega
    · have hℓ₃_y : ℓ₃ = ℓy := by dsimp only [ℓ₃]; simp [h2]
      have hzv : z ≠ v := by
        intro heq; subst heq
        have hdep : γ • ℓx + (-α) • ℓy = 0 := by
          rw [← hℓ₃_y, hx, hℓ₃_eq, smul_eq_C_mul, smul_eq_C_mul, map_neg]; ring
        exact hγ (hli _ _ hdep).1
      have hsp_sum : polySparsity ℓ₂ = 2 := by
        have hℓ₂_sum : ℓ₂ = C γ * X z + C α * X v := by
          dsimp only [ℓ₂]; rw [← hℓ₃_y, hℓ₃_eq, hx]
        rw [hℓ₂_sum]
        have hdisj : Disjoint (C γ * X z : MvPolynomial (Fin N) F).support
            (C α * X v).support := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            MvPolynomial.C_mul_monomial, mul_one, mul_one, MvPolynomial.support_monomial,
            MvPolynomial.support_monomial]
          simp only [hγ, hα, ↓reduceIte, Finset.disjoint_singleton]
          intro h
          have := congrArg (fun f : Fin N →₀ ℕ => f z) h
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hzv] at this
        rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
          polySparsity_monomial_of_ne_zero _ hγ, polySparsity_monomial_of_ne_zero _ hα]
      omega
  subst hc0
  simp only [map_zero, add_zero] at h2le h3le
  have h2v : ℓ₂.vars.card ≤ 2 := hℓ₂_lin.polySparsity_eq_card_vars ▸ h2le
  have h3v : ℓ₃.vars.card ≤ 2 := hℓ₃_lin.polySparsity_eq_card_vars ▸ h3le
  -- Step 2: Analyze `V := ℓy.vars.erase v`, showing `V.card = 1`.
  let V : Finset (Fin N) := ℓy.vars.erase v
  have hcoeff_mem : ∀ (ℓ : MvPolynomial (Fin N) F) (z : Fin N), IsLinearForm ℓ →
      (z ∈ ℓ.vars ↔ ℓ.coeff (Finsupp.single z 1) ≠ 0) := fun ℓ z hlin => by
    constructor
    · exact hlin.coeff_single_ne_zero
    · intro hne
      exact (MvPolynomial.mem_vars_iff_mem_support z).2
        ⟨Finsupp.single z 1, MvPolynomial.mem_support_iff.2 hne, by simp⟩
  have hV_sub2 : V ⊆ ℓ₂.vars := by
    intro z hz
    obtain ⟨hzv, hzy⟩ := Finset.mem_erase.1 hz
    rw [hcoeff_mem ℓ₂ z hℓ₂_lin]
    have hx0 : ℓx.coeff (Finsupp.single z 1) = 0 := by
      rw [hx, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single v 1 ≠ Finsupp.single z 1 := fun h => by
        have := congrArg (fun f : Fin N →₀ ℕ => f z) h
        simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hzv] at this
      simp [hne]
    rw [show ℓ₂.coeff (Finsupp.single z 1) =
        ℓy.coeff (Finsupp.single z 1) + ℓx.coeff (Finsupp.single z 1) from
      by simp [ℓ₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply], hx0, add_zero]
    exact hℓy.coeff_single_ne_zero hzy
  have hV_sub3 : V ⊆ ℓ₃.vars := by
    intro z hz
    obtain ⟨hzv, hzy⟩ := Finset.mem_erase.1 hz
    rw [hcoeff_mem ℓ₃ z hℓ₃_lin]
    have hx0 : ℓx.coeff (Finsupp.single z 1) = 0 := by
      rw [hx, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single v 1 ≠ Finsupp.single z 1 := fun h => by
        have := congrArg (fun f : Fin N →₀ ℕ => f z) h
        simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hzv] at this
      simp [hne]
    dsimp only [ℓ₃]; cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (ℓy - ℓx).coeff (Finsupp.single z 1) =
          ℓy.coeff (Finsupp.single z 1) - ℓx.coeff (Finsupp.single z 1) from
        by simp, hx0, sub_zero]
      exact hℓy.coeff_single_ne_zero hzy
    · simp only [↓reduceIte]; exact hℓy.coeff_single_ne_zero hzy
  have hV_ne : V.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    have hsub : ℓy.vars ⊆ {v} := by
      intro z hz
      by_cases hzv : z = v
      · exact Finset.mem_singleton.2 hzv
      · exact absurd (Finset.mem_erase.2 ⟨hzv, hz⟩) (by change z ∉ V; rw [hmt]; simp)
    set cv := ℓy.coeff (Finsupp.single v 1)
    have hℓy_eq : ℓy = C cv * X v := by
      conv_lhs => rw [hℓy.eq_sum_vars]
      rw [Finset.sum_subset hsub]
      · simp [cv]
      · intro z _ hnot
        have h0 : ℓy.coeff (Finsupp.single z 1) = 0 := by
          by_contra hne; exact hnot ((hcoeff_mem ℓy z hℓy).2 hne)
        simp [h0]
    have hdep : cv • ℓx + (-α) • ℓy = 0 := by
      rw [hx, hℓy_eq, smul_eq_C_mul, smul_eq_C_mul, map_neg]; ring
    exact hα (neg_eq_zero.1 (hli _ _ hdep).2)
  have hV_le1 : V.card ≤ 1 := by
    by_contra hge2
    push Not at hge2
    have hv_in : v ∈ ℓ₂.vars ∨ v ∈ ℓ₃.vars := by
      set cv := ℓy.coeff (Finsupp.single v 1)
      have hxv : ℓx.coeff (Finsupp.single v 1) = α := by
        rw [hx, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        simp
      have h2c : ℓ₂.coeff (Finsupp.single v 1) = cv + α := by
        simp [ℓ₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, cv, hxv]
      cases h2 : isChar2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ℓ₃
        have h3c : ℓ₃.coeff (Finsupp.single v 1) = cv - α := by
          simp [ℓ₃, h2, cv, hxv]
        by_cases hc2 : cv + α = 0
        · right; rw [hcoeff_mem ℓ₃ v hℓ₃_lin, h3c]
          intro hc3
          have : 2 * α = (cv + α) - (cv - α) := by ring
          rw [hc2, hc3, sub_self] at this
          exact mul_ne_zero hchar hα this
        · left; rw [hcoeff_mem ℓ₂ v hℓ₂_lin, h2c]; exact hc2
      · by_cases hcv : cv = 0
        · left; rw [hcoeff_mem ℓ₂ v hℓ₂_lin, h2c, hcv, zero_add]; exact hα
        · right; rw [hcoeff_mem ℓ₃ v hℓ₃_lin]
          dsimp only [ℓ₃]; simp only [h2, ↓reduceIte]; exact hcv
    have hv_notV : v ∉ V := Finset.notMem_erase v ℓy.vars
    rcases hv_in with hv2 | hv3
    · have hsub : insert v V ⊆ ℓ₂.vars := Finset.insert_subset hv2 hV_sub2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_notV] at hcard; omega
    · have hsub : insert v V ⊆ ℓ₃.vars := Finset.insert_subset hv3 hV_sub3
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_notV] at hcard; omega
  have hV_eq1 : V.card = 1 := le_antisymm hV_le1 (Finset.card_pos.2 hV_ne)
  obtain ⟨w, hVw⟩ := Finset.card_eq_one.1 hV_eq1
  have hw_memV : w ∈ V := by rw [hVw]; exact Finset.mem_singleton_self w
  obtain ⟨hwv, hwy⟩ := Finset.mem_erase.1 hw_memV
  have hsub_wv : ℓy.vars ⊆ {w, v} := by
    intro z hz
    by_cases hzv : z = v
    · simp [hzv]
    · have : z ∈ V := Finset.mem_erase.2 ⟨hzv, hz⟩
      rw [hVw, Finset.mem_singleton] at this; simp [this]
  refine ⟨rfl, w, ℓy.coeff (Finsupp.single w 1), ℓy.coeff (Finsupp.single v 1) / α,
    hℓy.coeff_single_ne_zero hwy, hwv, ?_⟩
  conv_lhs => rw [hℓy.eq_sum_vars]
  rw [Finset.sum_subset hsub_wv, Finset.sum_pair hwv]
  · rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hα]
  · intro z _ hnot
    have h0 : ℓy.coeff (Finsupp.single z 1) = 0 := by
      by_contra hne; exact hnot ((hcoeff_mem ℓy z hℓy).2 hne)
    simp [h0]

end HigherOrderRigidity

/-! ### Non-homogeneous $\mathrm{Gap\text{-}ETsparse}$ (Theorem 2(1) & Corollary 1.1(1)) -/

section NonHomogeneousGap

variable {F : Type*} [Field F]

/-- **Unsatisfiable gap lower bound (Lemmas 4.1, 4.3, 4.4, A.5, A.6, A.7)**: when `ψ` is
unsatisfiable and `d₁, d₂, d₃, d₄` satisfy the gap degree inequalities, every invertible affine
transform of `etAffPoly` has sparsity at least `(d₄ + 1) ^ 3`. -/
theorem etAff_unsat_gap {isChar2 : Bool} {d₄ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1) (hunsat : ¬ ψ.Satisfiable)
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    (hd4 : max 1 ψ.clauses.length ≤ d₄)
    (hg4 : GoodBinomDeg F d₄)
    {A : Matrix (Fin (2 * ψ.numVars + 1)) (Fin (2 * ψ.numVars + 1)) F} (hA : IsUnit A.det)
    (b : Fin (2 * ψ.numVars + 1) → F) :
    let p := ringChar F
    let d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
    let d₂ := roundToGoodDeg p ((d₃ + 1) ^ 2)
    let d₁ := roundToGoodDeg p (6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2)
    (d₄ + 1) ^ 3 ≤ polySparsity (affineSubst A b (etAffPoly isChar2 d₁ d₂ d₃ d₄ ψ hψ.2.2.1)) := by
  classical
  dsimp only
  set p := ringChar F
  set d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
  set d₂ := roundToGoodDeg p ((d₃ + 1) ^ 2)
  set d₁ := roundToGoodDeg p (6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2)
  have hn : 1 ≤ ψ.numVars := hψ.1
  have hm : 1 ≤ ψ.clauses.length := hψ.2.1
  have hd4_ge1 : 1 ≤ d₄ := le_trans (le_max_left _ _) hd4
  have hd3_ge : ψ.clauses.length * (d₄ + 1) ^ 2 + 1 ≤ d₃ := le_roundToGoodDeg p _
  have hd2_ge : (d₃ + 1) ^ 2 ≤ d₂ := le_roundToGoodDeg p _
  have hd1_ge : 6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁ := le_roundToGoodDeg p _
  have hd2_2d3 : 2 * d₃ ≤ d₂ := by nlinarith
  have hg1 : GoodBinomDeg F d₁ := goodBinomDeg_roundToGoodDeg F _
  have hg2 : GoodBinomDeg F d₂ := goodBinomDeg_roundToGoodDeg F _
  have hcube_le_d2 : (d₄ + 1) ^ 3 ≤ d₂ + 1 := by
    have h1 : (d₄ + 1) ^ 2 ≤ d₃ + 1 := by
      have : (d₄ + 1) ^ 2 ≤ ψ.clauses.length * (d₄ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm
      omega
    have h2 : (d₄ + 1) ^ 3 ≤ (d₄ + 1) ^ 2 * (d₄ + 1) ^ 2 := by
      calc (d₄ + 1) ^ 3 ≤ (d₄ + 1) * (d₄ + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
        _ = (d₄ + 1) ^ 2 * (d₄ + 1) ^ 2 := by ring
    have h3 : (d₄ + 1) ^ 2 * (d₄ + 1) ^ 2 ≤ (d₃ + 1) ^ 2 := by
      rw [sq (d₃ + 1)]; exact Nat.mul_le_mul h1 h1
    omega
  -- Case 1: `A(x₀) + b(x₀)` is a non-trivial affine form.
  by_cases hx0_nt : b (etIdxX0 ψ.numVars) ≠ 0 ∨
      2 ≤ polySparsity (linearSubst A (X (etIdxX0 ψ.numVars)))
  · have hbig := etAff_x0_fixed_or_large_sparsity (isChar2 := isChar2) hψ.2.2.1 hn hd1_ge hd2_2d3
      hd3_ge hg1 hA b hx0_nt
    have hstep : d₂ + 1 ≤ d₁ - (3 * ψ.numVars * (d₂ + 1) + d₃) := by
      have h6 : 6 * ψ.numVars * (d₂ + 1) =
          3 * ψ.numVars * (d₂ + 1) + 3 * ψ.numVars * (d₂ + 1) := by ring
      have h3 : d₂ + 1 ≤ 3 * ψ.numVars * (d₂ + 1) := by
        calc d₂ + 1 = 1 * (d₂ + 1) := (one_mul _).symm
          _ ≤ (3 * ψ.numVars) * (d₂ + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  -- Otherwise `x₀` is fixed: `b(x₀) = 0` and `A(x₀) = C c₀ * X v₀`.
  push Not at hx0_nt
  obtain ⟨hbx0, hℓx0_le1⟩ := hx0_nt
  have hli := linearIndependent_linearSubst_X hA
  have hℓx0_sp1 : polySparsity (linearSubst A (X (etIdxX0 ψ.numVars))) = 1 := by
    have h1 : 1 ≤ polySparsity (linearSubst A (X (etIdxX0 ψ.numVars))) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (hli.ne_zero (etIdxX0 ψ.numVars)))
    omega
  obtain ⟨v₀, c₀, hc₀, hℓx0_eq⟩ :=
    (isLinearForm_linearSubst_X A (etIdxX0 ψ.numVars)).eq_C_mul_X_of_polySparsity_eq_one hℓx0_sp1
  have hx0_aff : affineSubst A b (X (etIdxX0 ψ.numVars)) = C c₀ * X v₀ := by
    rw [affineSubst_X, hbx0, map_zero, add_zero, ← linearSubst_X_eq, hℓx0_eq]
  have hsum := etAff_sparsity_sum_of_x0_fixed (isChar2 := isChar2) hψ.2.2.1 hn hd1_ge hd2_2d3
    hd3_ge hc₀ hx0_aff
  have hstrip : ∀ (e : ℕ) (g : MvPolynomial (Fin (2 * ψ.numVars + 1)) F),
      polySparsity (affineSubst A b (X (etIdxX0 ψ.numVars) ^ e * g)) =
        polySparsity (affineSubst A b g) := by
    intro e g
    rw [map_mul, map_pow, hx0_aff, mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one]
    exact polySparsity_monomial_mul _ (pow_ne_zero e hc₀) _
  -- Case 2: Some `x_j` maps to a non-trivial affine form.
  by_cases hxi_nt : ∃ j : Fin ψ.numVars,
      b (etIdxX ψ.numVars j) ≠ 0 ∨ 2 ≤ polySparsity (linearSubst A (X (etIdxX ψ.numVars j)))
  · obtain ⟨j, hj⟩ := hxi_nt
    have hq1_ge : d₂ + 1 ≤ polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ j)) := by
      rw [etAffQ1_eq, hstrip, map_pow, affineSubst_X, ← linearSubst_X_eq]
      rcases hj with hbj | hsp2
      · exact polySparsity_affineForm_pow_ge (isLinearForm_linearSubst_X A _)
          (hli.ne_zero (etIdxX ψ.numVars j)) hbj hg2
      · by_cases hbj : b (etIdxX ψ.numVars j) = 0
        · rw [hbj, map_zero, add_zero]
          exact polySparsity_linearForm_ge_two_pow (isLinearForm_linearSubst_X A _)
            ((isLinearForm_linearSubst_X A _).polySparsity_eq_card_vars ▸ hsp2) hg2
        · exact polySparsity_affineForm_pow_ge (isLinearForm_linearSubst_X A _)
            (hli.ne_zero (etIdxX ψ.numVars j)) hbj hg2
    have hle_sum := Finset.single_le_sum
      (f := fun i : Fin ψ.numVars =>
        polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
        polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
        polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hsum]; omega
  -- Otherwise every `x_j` has `b(x_j) = 0` and `A(x_j) = C α_j * X v_j`.
  push Not at hxi_nt
  -- Case 3: Some `y_j + x_j` or `(if isChar2 then y_j else y_j - x_j)` has sparsity `≥ 3`.
  by_cases h3_exists : ∃ j : Fin ψ.numVars,
      3 ≤ polySparsity (affineSubst A b (X (etIdxY ψ.numVars j) + X (etIdxX ψ.numVars j))) ∨
      3 ≤ polySparsity (affineSubst A b (if isChar2 then X (etIdxY ψ.numVars j)
        else X (etIdxY ψ.numVars j) - X (etIdxX ψ.numVars j)))
  · obtain ⟨j, hj⟩ := h3_exists
    have hbxj : b (etIdxX ψ.numVars j) = 0 := (hxi_nt j).1
    have hx_ge : (d₄ + 1) ^ 2 ≤ (ψ.clauses.length * (d₄ + 1) ^ 2 + 1) + 1 := by
      have : (d₄ + 1) ^ 2 ≤ ψ.clauses.length * (d₄ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm
      omega
    have hqj_ge : (d₄ + 1) ^ 3 ≤
        polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ j)) +
        polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ j)) +
        polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ j)) := by
      rcases hj with h2 | h3
      · have heq : affineSubst A b (X (etIdxY ψ.numVars j) + X (etIdxX ψ.numVars j)) =
            (linearSubst A (X (etIdxY ψ.numVars j)) + linearSubst A (X (etIdxX ψ.numVars j))) +
              C (b (etIdxY ψ.numVars j)) := by
          rw [map_add, affineSubst_X, affineSubst_X, hbxj, map_zero, add_zero,
            ← linearSubst_X_eq, ← linearSubst_X_eq]; ring
        have hlin : IsLinearForm (linearSubst A (X (etIdxY ψ.numVars j)) +
            linearSubst A (X (etIdxX ψ.numVars j))) :=
          (isLinearForm_iff_isHomogeneous _).2
            (((isLinearForm_iff_isHomogeneous _).1 (isLinearForm_linearSubst_X A _)).add
              ((isLinearForm_iff_isHomogeneous _).1 (isLinearForm_linearSubst_X A _)))
        have hq2 : (d₄ + 1) ^ 3 ≤ polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ j)) := by
          rw [etAffQ2_eq, hstrip, map_pow, heq]
          exact polySparsity_pow_ge_cube_of_three hlin (b (etIdxY ψ.numVars j)) (heq ▸ h2)
            hd4_ge1 hx_ge
        omega
      · have heq : affineSubst A b (if isChar2 then X (etIdxY ψ.numVars j)
            else X (etIdxY ψ.numVars j) - X (etIdxX ψ.numVars j)) =
            (if isChar2 then linearSubst A (X (etIdxY ψ.numVars j))
             else linearSubst A (X (etIdxY ψ.numVars j)) -
               linearSubst A (X (etIdxX ψ.numVars j))) +
              C (b (etIdxY ψ.numVars j)) := by
          cases isChar2
          · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, affineSubst_X, hbxj, map_zero,
              add_zero, ← linearSubst_X_eq]; ring
          · simp only [↓reduceIte, affineSubst_X, ← linearSubst_X_eq]
        have hlin : IsLinearForm (if isChar2 then linearSubst A (X (etIdxY ψ.numVars j))
            else linearSubst A (X (etIdxY ψ.numVars j)) -
              linearSubst A (X (etIdxX ψ.numVars j))) := by
          cases isChar2
          · exact (isLinearForm_iff_isHomogeneous _).2
              (((isLinearForm_iff_isHomogeneous _).1 (isLinearForm_linearSubst_X A _)).sub
                ((isLinearForm_iff_isHomogeneous _).1 (isLinearForm_linearSubst_X A _)))
          · exact isLinearForm_linearSubst_X A _
        have hq3 : (d₄ + 1) ^ 3 ≤
            polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ j)) := by
          rw [etAffQ3_eq, hstrip, map_pow, heq]
          exact polySparsity_pow_ge_cube_of_three hlin (b (etIdxY ψ.numVars j)) (heq ▸ h3)
            hd4_ge1 hx_ge
        omega
    have hle_sum := Finset.single_le_sum
      (f := fun i : Fin ψ.numVars =>
        polySparsity (affineSubst A b (etAffQ1 ψ.numVars d₂ i)) +
        polySparsity (affineSubst A b (etAffQ2 ψ.numVars d₂ d₃ i)) +
        polySparsity (affineSubst A b (etAffQ3 isChar2 ψ.numVars d₂ d₃ i)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hsum]; omega
  -- Case 4: Extract `(v i, w i, α i, β i, γ i)` with `b = 0` on all `x_i, y_i` and evaluate an
  -- unsatisfied clause `R_k`.
  push Not at h3_exists
  have hex : ∀ i : Fin ψ.numVars,
      ∃ t : (Fin (2 * ψ.numVars + 1) × Fin (2 * ψ.numVars + 1)) × (F × F × F),
      b (etIdxX ψ.numVars i) = 0 ∧ b (etIdxY ψ.numVars i) = 0 ∧
      t.2.1 ≠ 0 ∧ t.2.2.1 ≠ 0 ∧
      linearSubst A (X (etIdxX ψ.numVars i)) = C t.2.1 * X t.1.1 ∧
      linearSubst A (X (etIdxY ψ.numVars i)) =
        C t.2.2.1 * X t.1.2 + C t.2.2.2 * (C t.2.1 * X t.1.1) := by
    intro i
    have hbx := (hxi_nt i).1
    have hx_le1 := (hxi_nt i).2
    have hx_sp1 : polySparsity (linearSubst A (X (etIdxX ψ.numVars i))) = 1 := by
      have h1 : 1 ≤ polySparsity (linearSubst A (X (etIdxX ψ.numVars i))) := by
        rw [polySparsity_eq_card_support]
        exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (hli.ne_zero (etIdxX ψ.numVars i)))
      omega
    obtain ⟨vi, αi, hαi, hx_eq⟩ :=
      (isLinearForm_linearSubst_X A (etIdxX ψ.numVars i)).eq_C_mul_X_of_polySparsity_eq_one hx_sp1
    have hli_pair : ∀ a₁ a₂ : F,
        a₁ • linearSubst A (X (etIdxX ψ.numVars i)) +
          a₂ • linearSubst A (X (etIdxY ψ.numVars i)) = 0 → a₁ = 0 ∧ a₂ = 0 := by
      intro a₁ a₂ hcomb
      have hfn := Fintype.linearIndependent_iff.1 hli
        (fun j => if j = etIdxX ψ.numVars i then a₁ else if j = etIdxY ψ.numVars i then a₂ else 0)
        (by
          rw [← Finset.sum_subset
            (Finset.subset_univ ({etIdxX ψ.numVars i, etIdxY ψ.numVars i} : Finset _))]
          · rw [Finset.sum_pair (etIdxY_ne_etIdxX ψ.numVars i i).symm]
            simpa [etIdxY_ne_etIdxX, (etIdxY_ne_etIdxX ψ.numVars i i).symm] using hcomb
          · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [hj.1, hj.2])
      exact ⟨by simpa using hfn (etIdxX ψ.numVars i),
        by simpa [(etIdxY_ne_etIdxX ψ.numVars i i)] using hfn (etIdxY ψ.numVars i)⟩
    have h2le : polySparsity (linearSubst A (X (etIdxY ψ.numVars i)) +
        linearSubst A (X (etIdxX ψ.numVars i)) + C (b (etIdxY ψ.numVars i))) ≤ 2 := by
      have h := (h3_exists i).1
      have heq : affineSubst A b (X (etIdxY ψ.numVars i) + X (etIdxX ψ.numVars i)) =
          linearSubst A (X (etIdxY ψ.numVars i)) + linearSubst A (X (etIdxX ψ.numVars i)) +
            C (b (etIdxY ψ.numVars i)) := by
        rw [map_add, affineSubst_X, affineSubst_X, hbx, map_zero, add_zero,
          ← linearSubst_X_eq, ← linearSubst_X_eq]; ring
      rw [heq] at h; omega
    have h3le : polySparsity ((if isChar2 then linearSubst A (X (etIdxY ψ.numVars i))
        else linearSubst A (X (etIdxY ψ.numVars i)) - linearSubst A (X (etIdxX ψ.numVars i))) +
        C (b (etIdxY ψ.numVars i))) ≤ 2 := by
      have h := (h3_exists i).2
      have heq : affineSubst A b (if isChar2 then X (etIdxY ψ.numVars i)
          else X (etIdxY ψ.numVars i) - X (etIdxX ψ.numVars i)) =
          (if isChar2 then linearSubst A (X (etIdxY ψ.numVars i))
           else linearSubst A (X (etIdxY ψ.numVars i)) -
             linearSubst A (X (etIdxX ψ.numVars i))) + C (b (etIdxY ψ.numVars i)) := by
        cases isChar2
        · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, affineSubst_X, hbx, map_zero,
            add_zero, ← linearSubst_X_eq]; ring
        · simp only [↓reduceIte, affineSubst_X, ← linearSubst_X_eq]
      rw [heq] at h; omega
    obtain ⟨hby, wi, βi, γi, hβi, _, hy_eq⟩ := linearForm_two_var_structure hchar
      (isLinearForm_linearSubst_X A _) (isLinearForm_linearSubst_X A _) hli_pair hαi hx_eq
      (b (etIdxY ψ.numVars i)) h2le h3le
    exact ⟨((vi, wi), (αi, βi, γi)), hbx, hby, hαi, hβi, hx_eq, hy_eq⟩
  choose t ht using hex
  let v : Fin ψ.numVars → Fin (2 * ψ.numVars + 1) := fun i => (t i).1.1
  let w : Fin ψ.numVars → Fin (2 * ψ.numVars + 1) := fun i => (t i).1.2
  let α : Fin ψ.numVars → F := fun i => (t i).2.1
  let β : Fin ψ.numVars → F := fun i => (t i).2.2.1
  let γ : Fin ψ.numVars → F := fun i => (t i).2.2.2
  let u : Fin ψ.numVars → Bool := fun i =>
    if isChar2 then decide (γ i = 0) else decide (γ i = -1)
  have hdist := pairwise_distinct_of_linearSubst_triangular hA (v₀ := v₀) (v := v) (w := w)
    (by rw [hℓx0_eq, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (fun i => by
      rw [(ht i).2.2.2.2.1, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (fun i => by
      rw [(ht i).2.2.2.2.2, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w]))) ?_
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v]))))
  obtain ⟨_, _, hvw_ne, hv_inj, hw_inj⟩ := hdist
  -- Since `ψ` is unsatisfiable, some clause `k` is falsified by `u`.
  have hnot_eval : ¬ ψ.eval u := fun hev => hunsat ⟨u, hev⟩
  rw [Norm3CNF.eval_iff] at hnot_eval
  push Not at hnot_eval
  obtain ⟨c, hc_mem, hc_unsat⟩ := hnot_eval
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc_mem
  have hwf : (ψ.clauses[k]'hk).WellFormed ψ.numVars := hψ.2.2.1 _ (List.getElem_mem hk)
  let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l1.1, lt_trans hwf.1 (lt_trans hwf.2.1 hwf.2.2)⟩
  let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l2.1, lt_trans hwf.2.1 hwf.2.2⟩
  let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l3.1, hwf.2.2⟩
  have hu1 : u j₁ = (ψ.clauses[k]'hk).l1.2 := by
    by_contra hne; exact hc_unsat (Or.inl ⟨j₁.2, hne⟩)
  have hu2 : u j₂ = (ψ.clauses[k]'hk).l2.2 := by
    by_contra hne; exact hc_unsat (Or.inr (Or.inl ⟨j₂.2, hne⟩))
  have hu3 : u j₃ = (ψ.clauses[k]'hk).l3.2 := by
    by_contra hne; exact hc_unsat (Or.inr (Or.inr ⟨j₃.2, hne⟩))
  have hlit_sp : ∀ (j : Fin ψ.numVars) (a : Bool), u j = a →
      polySparsity (affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j a ^ d₄)) = d₄ + 1 ∧
      (affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j a ^ d₄)).vars ⊆ {w j, v j} := by
    intro j a hua
    have hact : affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j a) =
        C (β j) * X (w j) +
          C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
            else (if a then -1 else 1))) * α j) * X (v j) := by
      have hbx := (ht j).1; have hby := (ht j).2.1
      have hAx := (ht j).2.2.2.2.1; have hAy := (ht j).2.2.2.2.2
      rw [etLitForm_eq]
      dsimp only [v, w, α, β, γ]
      cases h2 : isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, affineSubst_X, hbx, hby,
          map_zero, add_zero, ← linearSubst_X_eq, hAx, hAy]
        have ha_eq : (if a = true then (-1 : MvPolynomial (Fin (2 * ψ.numVars + 1)) F) else 1) =
            C (if a = true then (-1 : F) else 1) := by cases a <;> simp
        rw [ha_eq, MvPolynomial.algHom_C, algebraMap_eq]; ring
      · simp only [↓reduceIte, map_add, map_mul, affineSubst_X, hbx, hby,
          map_zero, add_zero, ← linearSubst_X_eq, hAx, hAy]
        have ha_eq : (if a = true then (1 : MvPolynomial (Fin (2 * ψ.numVars + 1)) F) else 0) =
            C (if a = true then (1 : F) else 0) := by cases a <;> simp
        rw [ha_eq, MvPolynomial.algHom_C, algebraMap_eq]; ring
    have hγ_ne : (γ j + (if isChar2 then (if a then (1 : F) else 0)
        else (if a then -1 else 1))) * α j ≠ 0 := by
      refine mul_ne_zero ?_ (ht j).2.2.1
      cases h2 : isChar2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ⊢
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : γ j ≠ -1 := by
            have : decide (γ j = -1) = false := by simpa [u, h2] using hua
            exact of_decide_eq_false this
          intro h0; exact hne (eq_neg_of_add_eq_zero_left h0)
        · simp only [↓reduceIte]
          have heq : γ j = -1 := by
            have : decide (γ j = -1) = true := by simpa [u, h2] using hua
            exact of_decide_eq_true this
          rw [heq]; have : (-1 : F) + -1 = -(2 : F) := by ring
          rw [this]; exact neg_ne_zero.2 hchar
      · simp only [↓reduceIte]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have : decide (γ j = 0) = false := by simpa [u, h2] using hua
          exact of_decide_eq_false this
        · simp only [↓reduceIte]
          have heq : γ j = 0 := by
            have : decide (γ j = 0) = true := by simpa [u, h2] using hua
            exact of_decide_eq_true this
          rw [heq, zero_add]; exact one_ne_zero
    rw [map_pow, hact]
    have hne_wv : w j ≠ v j := (hvw_ne j j).symm
    have hβj : β j ≠ 0 := (ht j).2.2.2.1
    refine ⟨?_, ?_⟩
    · have hℓ : IsLinearForm (C (β j) * X (w j) +
          C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
            else (if a then -1 else 1))) * α j) * X (v j)) := by
        have : C (β j) * X (w j) +
            C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
              else (if a then -1 else 1))) * α j) * X (v j) =
            ∑ z ∈ ({w j, v j} : Finset _), C (if z = w j then β j else
              (γ j + (if isChar2 then (if a then (1 : F) else 0)
                else (if a then -1 else 1))) * α j) * X z := by
          rw [Finset.sum_pair hne_wv]; simp [hne_wv.symm]
        rw [this]; exact isLinearForm_sum_C_mul_X _ _
      have hsp2 : polySparsity (C (β j) * X (w j) +
          C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
            else (if a then -1 else 1))) * α j) * X (v j)) = 2 := by
        have hdisj : Disjoint (C (β j) * X (w j) : MvPolynomial (Fin (2 * ψ.numVars + 1)) F).support
            (C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
              else (if a then -1 else 1))) * α j) * X (v j)).support := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            MvPolynomial.C_mul_monomial, mul_one, mul_one, MvPolynomial.support_monomial,
            MvPolynomial.support_monomial]
          simp only [hβj, hγ_ne, ↓reduceIte, Finset.disjoint_singleton]
          intro h
          have := congrArg (fun f : Fin (2 * ψ.numVars + 1) →₀ ℕ => f (w j)) h
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_wv] at this
        rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
          polySparsity_monomial_of_ne_zero _ hβj, polySparsity_monomial_of_ne_zero _ hγ_ne]
      exact polySparsity_linearForm_two_pow hℓ (hℓ.polySparsity_eq_card_vars ▸ hsp2) hg4
    · intro z hz
      have hsub := (MvPolynomial.vars_pow _ _).trans (MvPolynomial.vars_add_subset _ _) hz
      rcases Finset.mem_union.1 hsub with h1 | h2
      · have := MvPolynomial.vars_mul _ _ h1
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this; simp [this]
      · have := MvPolynomial.vars_mul _ _ h2
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this; simp [this]
  have hj12 : j₁ ≠ j₂ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := hwf.1; omega
  have hj13 : j₁ ≠ j₃ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₁, j₃] at this
    have := hwf.1; have := hwf.2.1; omega
  have hj23 : j₂ ≠ j₃ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₂, j₃] at this; have := hwf.2.1; omega
  have h1 := hlit_sp j₁ _ hu1; have h2 := hlit_sp j₂ _ hu2; have h3 := hlit_sp j₃ _ hu3
  have hdisj12 : Disjoint
      (affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₄)).vars
      (affineSubst A b
        (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₄)).vars := by
    refine Disjoint.mono h1.2 h2.2 ?_
    simp [Finset.disjoint_iff_ne, hvw_ne, (hvw_ne _ _).symm, hw_inj.ne hj12, hv_inj.ne hj12]
  have hdisj12_3 : Disjoint
      (affineSubst A b (etLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₄) *
        affineSubst A b
          (etLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₄)).vars
      (affineSubst A b
        (etLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k]'hk).l3.2 ^ d₄)).vars := by
    refine Disjoint.mono
      ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union h1.2 h2.2)) h3.2 ?_
    simp [Finset.disjoint_iff_ne, hvw_ne, (hvw_ne _ _).symm,
      hw_inj.ne hj13, hv_inj.ne hj13, hw_inj.ne hj23, hv_inj.ne hj23]
  have hRk_sp : polySparsity (affineSubst A b
      (etAffR isChar2 ψ.numVars d₄ k (ψ.clauses[k]'hk) hwf)) = (d₄ + 1) ^ 3 := by
    rw [etAffR_eq, hstrip, map_mul, map_mul, polySparsity_mul_of_disjoint_vars hdisj12_3,
      polySparsity_mul_of_disjoint_vars hdisj12, h1.1, h2.1, h3.1]; ring
  have hle_single := Finset.single_le_sum
    (f := fun l : Fin ψ.clauses.length =>
      polySparsity (affineSubst A b
        (etAffR isChar2 ψ.numVars d₄ l.1 (ψ.clauses[l.1]'l.2)
          (hψ.2.2.1 _ (List.getElem_mem l.2)))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin ψ.clauses.length))
  rw [hsum]; have := hRk_sp.ge.trans hle_single; omega

/-- Polynomial-time gap reduction for non-homogeneous `GapETsparse` with exponent `K`. -/
def etAffGapReduction (p K : ℕ) (φ : CNF ℕ) : SparsePoly ℤ × ℕ :=
  let ψ := normalize3CNF 1 φ
  let n := ψ.numVars
  let m := ψ.clauses.length
  let C := max 1 p
  let d₄ := roundToGoodDeg p ((16 * C * (n + m + 1)) ^ K)
  let d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
  let d₂ := roundToGoodDeg p ((d₃ + 1) ^ 2)
  let d₁ := roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)
  (etAffSparsePoly (decide (p = 2)) d₁ d₂ d₃ d₄ ψ, etTargetS n m d₃ d₄)

@[fun_prop]
theorem computableInPolyTime_etAffGapReduction (p K : ℕ) :
    ComputableInPolyTime (etAffGapReduction p K) encCNF (encPolyNatUnary ℤ encIntBin) := by
  unfold etAffGapReduction
  simp only [etTargetS_eq]
  have hψ : ComputableInPolyTime (normalize3CNF 1) encCNF encNorm3CNF :=
    computableInPolyTime_normalize3CNF 1
  have hn : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).numVars) encCNF encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).clauses.length) encCNF encUnary := by
    fun_prop
  have hbase : ComputableInPolyTime (fun φ =>
      (16 * max 1 p * ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K)
      encCNF encUnary :=
    (ComputableInPolyTime.unary_pow K).comp (by fun_prop)
  have hd4 : ComputableInPolyTime (fun φ =>
      roundToGoodDeg p ((16 * max 1 p *
        ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K))
      encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp hbase
  have hsq4 : ComputableInPolyTime (fun φ =>
      (roundToGoodDeg p ((16 * max 1 p *
        ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K) + 1) ^ 2)
      encCNF encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp
      (ComputableInPolyTime.unary_add' hd4 (ComputableInPolyTime.const 1))
  have hd3 : ComputableInPolyTime (fun φ =>
      let ψ := normalize3CNF 1 φ
      let d₄ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
      roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hm hsq4)
        (ComputableInPolyTime.const 1))
  have hd2 : ComputableInPolyTime (fun φ =>
      let ψ := normalize3CNF 1 φ
      let d₄ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
      let d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
      roundToGoodDeg p ((d₃ + 1) ^ 2)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      ((ComputableInPolyTime.unary_pow 2).comp
        (ComputableInPolyTime.unary_add' hd3 (ComputableInPolyTime.const 1)))
  have hd1 : ComputableInPolyTime (fun φ =>
      let ψ := normalize3CNF 1 φ
      let d₄ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
      let d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
      let d₂ := roundToGoodDeg p ((d₃ + 1) ^ 2)
      roundToGoodDeg p (6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2)) encCNF encUnary := by
    have h6n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hn
    have h6nd2 := ComputableInPolyTime.unary_mul' h6n
      (ComputableInPolyTime.unary_add' hd2 (ComputableInPolyTime.const 1))
    have h2d3 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hd3
    exact (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' h6nd2 h2d3)
        (ComputableInPolyTime.const 2))
  have hpoly : ComputableInPolyTime (fun φ =>
      let ψ := normalize3CNF 1 φ
      let d₄ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
      let d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
      let d₂ := roundToGoodDeg p ((d₃ + 1) ^ 2)
      let d₁ := roundToGoodDeg p (6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2)
      etAffSparsePoly (decide (p = 2)) d₁ d₂ d₃ d₄ ψ)
      encCNF (encSparsePolyUnary ℤ encIntBin) := by
    have h12 : ComputableInPolyTime (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₄ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        let d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
        let d₂ := roundToGoodDeg p ((d₃ + 1) ^ 2)
        let d₁ := roundToGoodDeg p (6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2)
        (d₁, d₂)) encCNF (encPair encUnary encUnary) :=
      ComputableInPolyTime.pair hd1 hd2
    have h34 : ComputableInPolyTime (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₄ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        let d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
        (d₃, d₄)) encCNF (encPair encUnary encUnary) :=
      ComputableInPolyTime.pair hd3 hd4
    have h1234 : ComputableInPolyTime (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₄ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        let d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
        let d₂ := roundToGoodDeg p ((d₃ + 1) ^ 2)
        let d₁ := roundToGoodDeg p (6 * ψ.numVars * (d₂ + 1) + 2 * d₃ + 2)
        ((d₁, d₂), (d₃, d₄)))
        encCNF (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
      ComputableInPolyTime.pair h12 h34
    exact (computableInPolyTime_etAffSparsePoly (decide (p = 2))).comp
      (ComputableInPolyTime.pair h1234 hψ)
  have hs0 : ComputableInPolyTime (fun φ =>
      let ψ := normalize3CNF 1 φ
      let d₄ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
      let d₃ := roundToGoodDeg p (ψ.clauses.length * (d₄ + 1) ^ 2 + 1)
      1 + ψ.numVars * (d₃ + 3) + ψ.clauses.length * (d₄ + 1) ^ 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_mul' hn
          (ComputableInPolyTime.unary_add' hd3 (ComputableInPolyTime.const 3))))
      (ComputableInPolyTime.unary_mul' hm hsq4)
  exact ComputableInPolyTime.pair hpoly (ComputableInPolyTime.unary_to_binary.comp hs0)

end NonHomogeneousGap

/-- Properties of `etAffGapReduction` for any field `F` and `ε ∈ (0, 1/3)` with `K` from
`exists_gapExponent`. -/
theorem etAffGapReduction_spec (F : Type*) [Field F] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3) {K : ℕ}
    (hK2 : 2 ≤ K) (hKε : (3 : ℝ) ≤ (3 * K : ℕ) * ε) (φ : CNF ℕ) :
    let x := etAffGapReduction (ringChar F) K φ
    x.1.IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
    2 ≤ polySparsity (x.1.toMvPolynomial (Int.cast : ℤ → F)) ∧
    1 ≤ x.2 ∧
    (φ ∈ EUThreeSAT → x ∈ (GapETsparse F (Int.cast : ℤ → F) ε).yes) ∧
    (φ ∉ EUThreeSAT → x ∈ (GapETsparse F (Int.cast : ℤ → F) ε).no) := by
  dsimp only [etAffGapReduction]
  set p := ringChar F
  set ψ := normalize3CNF 1 φ
  have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
  set n := ψ.numVars
  set m := ψ.clauses.length
  set C := max 1 p
  set d₄ := roundToGoodDeg p ((16 * C * (n + m + 1)) ^ K)
  set d₃ := roundToGoodDeg p (m * (d₄ + 1) ^ 2 + 1)
  set d₂ := roundToGoodDeg p ((d₃ + 1) ^ 2)
  set d₁ := roundToGoodDeg p (6 * n * (d₂ + 1) + 2 * d₃ + 2)
  have hd4_ge : (16 * C * (n + m + 1)) ^ K ≤ d₄ := le_roundToGoodDeg p _
  have hd3_ge : m * (d₄ + 1) ^ 2 + 1 ≤ d₃ := le_roundToGoodDeg p _
  have hd2_ge : (d₃ + 1) ^ 2 ≤ d₂ := le_roundToGoodDeg p _
  have hd1_ge : 6 * n * (d₂ + 1) + 2 * d₃ + 2 ≤ d₁ := le_roundToGoodDeg p _
  have hd2_2d3 : 2 * d₃ ≤ d₂ := by nlinarith
  have hd3_ub : d₃ ≤ C * (m * (d₄ + 1) ^ 2 + 2) :=
    roundToGoodDeg_le_max_mul p (m * (d₄ + 1) ^ 2 + 1)
  have hg3 : GoodBinomDeg F d₃ := goodBinomDeg_roundToGoodDeg F _
  have hg4 : GoodBinomDeg F d₄ := goodBinomDeg_roundToGoodDeg F _
  have hchar : if decide (p = 2) then (2 : F) = 0 else (2 : F) ≠ 0 := by
    by_cases hp2 : p = 2
    · simp only [hp2, decide_true, ↓reduceIte]
      have hcp : CharP F 2 := hp2 ▸ ringChar.charP F
      exact CharP.cast_eq_zero F 2
    · simp only [hp2, decide_false, Bool.false_eq_true, ↓reduceIte]
      intro h2
      have hdvd : p ∣ 2 := (ringChar.spec F 2).1 (by simpa using h2)
      rcases CharP.char_is_prime_or_zero F p with hp | hp0
      · exact hp2 ((Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left hp.ne_one)
      · rw [hp0] at hdvd; norm_num at hdvd
  have hsp_bds := etAffPoly_sparsity_bounds (F := F) (isChar2 := decide (p = 2)) hwf hd1_ge hd2_2d3
    hd3_ge hg3 hg4
  have hs_lo : (d₄ + 1) ^ 3 ≤
      polySparsity (etAffPoly (R := F) (decide (p = 2)) d₁ d₂ d₃ d₄ ψ hwf.2.2.1) := by
    cases h2 : decide (p = 2)
    · rw [hsp_bds.1 h2]
      have hm1 : 1 ≤ ψ.clauses.length := hwf.2.1
      have : (d₄ + 1) ^ 3 ≤ ψ.clauses.length * (d₄ + 1) ^ 3 := Nat.le_mul_of_pos_left _ hm1
      omega
    · have := (hsp_bds.2 h2).1; omega
  have hs_hi : polySparsity (etAffPoly (R := F) (decide (p = 2)) d₁ d₂ d₃ d₄ ψ hwf.2.2.1) ≤
      1 + n * (2 * d₃ + 3) + m * (d₄ + 1) ^ 3 := by
    cases h2 : decide (p = 2)
    · rw [hsp_bds.1 h2]
    · have h2le := (hsp_bds.2 h2).2
      have hnd : ψ.numVars * (d₃ + 3) ≤ ψ.numVars * (2 * d₃ + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [n, m]; omega
  have hgap := gap_sparsity_bound hε0 hε3 hK2 hKε (le_max_left 1 p) hwf.1 hwf.2.1 hd4_ge hd3_ub
    rfl hs_lo hs_hi
  have heval := toMvPolynomial_etAffSparsePoly (R := F) (decide (p = 2)) d₁ d₂ d₃ d₄ ψ hwf.2.2.1
  have hd4_max : max 1 m ≤ d₄ := by
    have h1C : 1 ≤ C := le_max_left 1 p
    have hB_pos : 1 ≤ 16 * C * (n + m + 1) := by
      have : 1 ≤ n + m + 1 := by omega
      exact Nat.mul_pos (by omega) this
    have hB : 16 * C * (n + m + 1) ≤ d₄ := by
      calc 16 * C * (n + m + 1) = (16 * C * (n + m + 1)) ^ 1 := (pow_one _).symm
        _ ≤ (16 * C * (n + m + 1)) ^ K := Nat.pow_le_pow_right hB_pos (by omega)
        _ ≤ d₄ := hd4_ge
    have hm_le : m ≤ 16 * C * (n + m + 1) := by
      calc m ≤ n + m + 1 := by omega
        _ = 1 * (n + m + 1) := (one_mul _).symm
        _ ≤ (16 * C) * (n + m + 1) := Nat.mul_le_mul_right _ (by omega)
    have h1_le : 1 ≤ 16 * C * (n + m + 1) := hB_pos
    exact max_le (h1_le.trans hB) (hm_le.trans hB)
  refine ⟨isCanonicalSparseRep_etAffSparsePoly hwf.2.2.1 hd1_ge hd2_2d3 hd3_ge hg3 hg4,
    heval ▸ hgap.2.2.1, hgap.2.2.2, ?_, ?_⟩
  · intro hsat
    rw [mem_GapETsparse_yes_iff, heval]
    have hsat' : ψ.Satisfiable := (normalize3CNF_satisfiable_iff 1 φ).2 hsat
    obtain ⟨u, hu⟩ := hsat'
    have hle : sparseOrbitComplexity
        (etAffPoly (R := F) (decide (p = 2)) d₁ d₂ d₃ d₄ ψ hwf.2.2.1) ≤ etTargetS n m d₃ d₄ := by
      rw [sparseOrbitComplexity_le_iff]
      refine ⟨etFwdMatrix (decide (p = 2)) u, 0, ?_,
        etAff_fwd_sparsity_le hwf.2.2.1 hwf.1 hchar hd1_ge hd2_2d3 hd3_ge hg3 hg4 hu⟩
      change IsUnit (etFwdMatrix (F := F) (decide (p = 2)) u).det
      rw [etFwdMatrix_det]; exact isUnit_one
    exact_mod_cast hle
  · intro hno
    rw [mem_GapETsparse_no_iff, heval]
    have hunsat : ¬ ψ.Satisfiable := fun h => hno ((normalize3CNF_satisfiable_iff 1 φ).1 h)
    have hge_nat : (d₄ + 1) ^ 3 ≤
        sparseOrbitComplexity (etAffPoly (R := F) (decide (p = 2)) d₁ d₂ d₃ d₄ ψ hwf.2.2.1) := by
      rw [le_sparseOrbitComplexity_iff]
      intro A b hA
      exact etAff_unsat_gap hwf hunsat hchar hd4_max hg4 hA b
    refine ⟨hgap.1.trans (by exact_mod_cast hge_nat), hgap.2.1⟩

/-- **Theorem 2(1) (`Results.tex:37-40`, `Theorem: gap ETSparse NP-hard`)**: for every field `F`
and every constant `ε ∈ (0, 1/3)`, the promise problem `GapETsparse F Int.cast ε` is NP-hard
(under polynomial-time Karp reductions from `EUThreeSAT` / `ThreeSAT`). -/
theorem theorem_gapETsparse_npHard_nonHomog (F : Type*) [Field F] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3) :
    PromiseProblem.NPHard (encPolyNatUnary ℤ encIntBin)
      (GapETsparse F (Int.cast : ℤ → F) ε) := by
  obtain ⟨K, hK2, hKε⟩ := exists_gapExponent hε0
  refine promiseNPHard_of_EUThreeSAT ⟨etAffGapReduction (ringChar F) K,
    computableInPolyTime_etAffGapReduction (ringChar F) K, ?_, ?_⟩
  · intro φ hφ; exact (etAffGapReduction_spec F hε0 hε3 hK2 hKε φ).2.2.2.1 hφ
  · intro φ hφ; exact (etAffGapReduction_spec F hε0 hε3 hK2 hKε φ).2.2.2.2 hφ

/-- **Corollary 1.1(1) (`Results.tex:46-49`)**: for every field `F` and every `ε ∈ (0, 1/3)`,
a polynomial-time `s^(1/3 - ε)`-approximation algorithm for `sparseOrbitComplexity` on sparse
polynomials implies `P = NP`. -/
theorem corollary_sparseOrbitComplexity_approx_npHard_nonHomog (F : Type*) [Field F] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3)
    (alg : SparsePoly ℤ → ℕ)
    (halg_pt : ComputableInPolyTime alg encIntSparsePolyUnary encNat)
    (halg_approx : IsMinApprox
      (fun p : SparsePoly ℤ => sparseOrbitComplexity (p.toMvPolynomial (Int.cast : ℤ → F)))
      (fun p => (polySparsity (p.toMvPolynomial (Int.cast : ℤ → F)) : ℝ) ^ ((1 : ℝ) / 3 - ε))
      alg) :
    ∀ (α : Type) (enc : α ↪ List Bool), P enc = NP enc := by
  let ε' : ℝ := ε / 2
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'3 : ε' < (1 : ℝ) / 3 := by dsimp only [ε']; linarith
  obtain ⟨K, hK2, hKε'⟩ := exists_gapExponent hε'0
  refine P_eq_NP_of_isMinApprox_of_canonicalGapReduction (Int.cast : ℤ → F)
    (fun p : SparsePoly ℤ => sparseOrbitComplexity (p.toMvPolynomial (Int.cast : ℤ → F)))
    (ε' := ε') (by dsimp only [ε']; linarith) hε3
    (etAffGapReduction (ringChar F) K)
    (computableInPolyTime_etAffGapReduction (ringChar F) K)
    (fun φ => (etAffGapReduction_spec F hε'0 hε'3 hK2 hKε' φ).1)
    (fun φ => (etAffGapReduction_spec F hε'0 hε'3 hK2 hKε' φ).2.1)
    (fun φ => (etAffGapReduction_spec F hε'0 hε'3 hK2 hKε' φ).2.2.1)
    (fun φ hφ => by
      have h := (etAffGapReduction_spec F hε'0 hε'3 hK2 hKε' φ).2.2.2.1 hφ
      rw [mem_GapETsparse_yes_iff] at h
      exact_mod_cast h)
    (fun φ hφ => ((mem_GapETsparse_no_iff F (Int.cast : ℤ → F)).1
      ((etAffGapReduction_spec F hε'0 hε'3 hK2 hKε' φ).2.2.2.2 hφ)).1)
    alg halg_pt halg_approx

end Papers.arxiv_2410_12251
