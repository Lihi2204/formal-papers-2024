module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Lower bounds for negative
   moments of Dirichlet $L$-functions to a fixed modulus", arXiv:2412.02080,
   https://arxiv.org/abs/2412.02080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.DirichletTwistedAsymp
public import Papers.arxiv_2412_02080.SignedBlockLog
public import Papers.arxiv_2412_02080.MultiBlockGcd

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Twisted Second Moment Reduction and Block Estimates

Support infrastructure for Proposition \ref{Prop6} of Peng Gao's preprint `arXiv:2412.02080v1`
(*Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*) under standard
Lean axioms.

Provides the factored twisted second moment reduction onto multi-block GCD bilinear forms and
logarithmic weights, the barrier decomposition into power-support tails, the `powerGcdSum` and
diagonal tail estimates, the unified Euler-product subset bound, and the `q^(19/20)` remainder
absorption bound.

## Main declarations

- `Papers.arxiv_2412_02080.twistedCMain`,
  `Papers.arxiv_2412_02080.twistedErrConst`,
  `Papers.arxiv_2412_02080.twisted_second_moment_factored_le`: constants and multi-block
  factorization of `DirichletCharacter.exists_twisted_second_moment_asymptotic`.
- `Papers.arxiv_2412_02080.prop6RankinCoeff`,
  `Papers.arxiv_2412_02080.prop6SmallPrimeCut`,
  `Papers.arxiv_2412_02080.prop6ErrThreshold`,
  `Papers.arxiv_2412_02080.prop6Const`: explicit `k`- and `(k, N, M)`-dependent thresholds and
  constant for Proposition \ref{Prop6}.

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`),
  Section 2.4 (`Proof of Proposition \ref{Prop6}`, `\eqref{Nestmation}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

open scoped ArithmeticFunction.Omega

/-! ### Unconditional Twisted Second Moment Constants and Factored Reduction -/

/-- Constant `cMain` extracted from `DirichletCharacter.exists_twisted_second_moment_asymptotic`.
-/
noncomputable def twistedCMain : ℂ :=
  Classical.choose DirichletCharacter.exists_twisted_second_moment_asymptotic

/-- Error constant `C > 0` extracted from
`DirichletCharacter.exists_twisted_second_moment_asymptotic`. -/
noncomputable def twistedErrConst : ℝ :=
  Classical.choose
    (Classical.choose_spec DirichletCharacter.exists_twisted_second_moment_asymptotic)

lemma twistedErrConst_pos_and_spec :
    0 < twistedErrConst ∧ ∀ (q L : ℕ) [Fact q.Prime],
      3 ≤ q → (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) → ∀ a : ℕ → ℂ,
      ‖(∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ)) -
        ((q.totient : ℝ) : ℂ) * ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
          a m₁ * star (a m₂) *
            ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
            ((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
              ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) + twistedCMain)‖ ≤
        twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 :=
  Classical.choose_spec (Classical.choose_spec
    DirichletCharacter.exists_twisted_second_moment_asymptotic)

private lemma rpow_neg_half_mul_inv_sqrt {m₁ m₂ : ℕ} (hm1 : 0 < m₁) (hm2 : 0 < m₂) :
    ((m₁ : ℝ) ^ (-(1 / 2 : ℝ))) * ((m₂ : ℝ) ^ (-(1 / 2 : ℝ))) /
        Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) =
      1 / ((m₁ : ℝ) * (m₂ : ℝ)) := by
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm1
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm2
  have h1 : (m₁ : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (m₁ : ℝ))⁻¹ := by
    rw [Real.rpow_neg hm1_pos.le, ← Real.sqrt_eq_rpow]
  have h2 : (m₂ : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (m₂ : ℝ))⁻¹ := by
    rw [Real.rpow_neg hm2_pos.le, ← Real.sqrt_eq_rpow]
  rw [h1, h2, Real.sqrt_mul hm1_pos.le]
  have hs1 : Real.sqrt (m₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm1_pos).ne'
  have hs2 : Real.sqrt (m₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm2_pos).ne'
  have hmul1 : Real.sqrt (m₁ : ℝ) * Real.sqrt (m₁ : ℝ) = (m₁ : ℝ) :=
    Real.mul_self_sqrt hm1_pos.le
  have hmul2 : Real.sqrt (m₂ : ℝ) * Real.sqrt (m₂ : ℝ) = (m₂ : ℝ) :=
    Real.mul_self_sqrt hm2_pos.le
  field_simp [hs1, hs2, hm1_pos.ne', hm2_pos.ne']
  rw [show Real.sqrt (m₁ : ℝ) ^ 2 = Real.sqrt (m₁ : ℝ) * Real.sqrt (m₁ : ℝ) by ring,
    show Real.sqrt (m₂ : ℝ) ^ 2 = Real.sqrt (m₂ : ℝ) * Real.sqrt (m₂ : ℝ) by ring,
    hmul1, hmul2]

private lemma real_log_ratio_split {q g m₁ m₂ : ℕ} (hq : 0 < q) (hg : 0 < g)
    (hm1 : 0 < m₁) (hm2 : 0 < m₂) (c : ℝ) :
    Real.log ((q : ℝ) * ((g : ℝ) ^ 2) / ((m₁ : ℝ) * (m₂ : ℝ))) + c =
      (Real.log (q : ℝ) + c) + 2 * Real.log (g : ℝ) - Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hm10 : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm1.ne'
  have hm20 : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm2.ne'
  rw [Real.log_div (mul_ne_zero hq0 (pow_ne_zero 2 hg0)) (mul_ne_zero hm10 hm20),
    Real.log_mul hq0 (pow_ne_zero 2 hg0), Real.log_pow, Real.log_mul hm10 hm20]
  push_cast
  ring

/-- Multi-block factored twisted second moment inequality for real block coefficients `c₀`. -/
theorem twisted_second_moment_factored_le {ι : Type*} [DecidableEq ι] {J : Finset ι}
    {P supp : ι → Finset ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hsupp : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (P j))
    {q L : ℕ} [NeZero q] (hq : q.Prime) (hq3 : 3 ≤ q) (hL : (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ))
    (hsub : factoredProdFinset J P supp ⊆ Finset.Icc 1 L) (c₀ : ι → ℕ → ℝ) :
    ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
        ‖χ.LFunction (1 / 2)‖ ^ 2 *
          ‖∑ m ∈ factoredProdFinset J P supp,
            (((∏ j ∈ J, c₀ j (blockPart (P j) m)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              χ m‖ ^ 2 ≤
      (q.totient : ℝ) *
        (|Real.log (q : ℝ) + twistedCMain.re| *
          ∏ j ∈ J, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
         2 * ∑ j₀ ∈ J,
           |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
             ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
               Real.log (n₁.gcd n₂ : ℝ)| *
           ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
             ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
         2 * ∑ j₀ ∈ J,
           |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
             ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
               Real.log (n₁ : ℝ)| *
           ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
             ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) +
      twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
        ∏ j ∈ J, ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ) := by
  have : Fact q.Prime := ⟨hq⟩
  set F := factoredProdFinset J P supp
  let a_real : ℕ → ℝ := fun m ↦
    if m ∈ F then (∏ j ∈ J, c₀ j (blockPart (P j) m)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) else 0
  let a : ℕ → ℂ := fun m ↦ (a_real m : ℂ)
  have hspec := twistedErrConst_pos_and_spec.2 q L hq3 hL a
  have hIcc_sum : ∀ χ : DirichletCharacter ℂ q,
      ∑ m ∈ Finset.Icc 1 L, a m * χ m =
        ∑ m ∈ F,
          (((∏ j ∈ J, c₀ j (blockPart (P j) m)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            χ m := fun χ ↦ by
    rw [← Finset.sum_subset hsub (fun m _ hmF ↦ by simp [a, a_real, ite_eq_right hmF])]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [a, a_real, ite_eq_left hm]
  have hdiag_eq : ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 =
      ∏ j ∈ J, ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ) := by
    rw [← Finset.sum_subset hsub (fun m _ hmF ↦ by simp [a, a_real, ite_eq_right hmF])]
    have hterm : ∀ m ∈ F, ‖a m‖ ^ 2 = ∏ j ∈ J, (c₀ j (blockPart (P j) m)) ^ 2 /
        (blockPart (P j) m : ℝ) := fun m hm ↦ by
      have hm_fact : m ∈ Nat.factoredNumbers (J.biUnion P) :=
        ((mem_factoredProdFinset hdisj).mp hm).1
      have hm_prod : m = ∏ j ∈ J, blockPart (P j) m := (prod_blockPart_eq_self hdisj hm_fact).symm
      have hrpow_sq : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (m : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul (Nat.cast_nonneg m)]
        norm_num [Real.rpow_neg_one]
      have hm_cast : (m : ℝ) = ∏ j ∈ J, (blockPart (P j) m : ℝ) := by
        conv_lhs => rw [hm_prod, Nat.cast_prod]
      dsimp [a, a_real]
      rw [ite_eq_left hm, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hrpow_sq,
        Finset.prod_div_distrib, Finset.prod_pow, ← hm_cast, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm]
    exact (prod_sum_factoredNumbers_eq_sum_base hdisj hsupp
      (fun j n ↦ (c₀ j n) ^ 2 / (n : ℝ))).symm
  let M_cplx : ℂ := ∑ m₁ ∈ Finset.Icc 1 L, ∑ m₂ ∈ Finset.Icc 1 L,
    a m₁ * star (a m₂) *
      ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
      ((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
        ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) + twistedCMain)
  have hM_re_eq : M_cplx.re = ∑ m₁ ∈ F, ∑ m₂ ∈ F,
      ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
        (∏ j ∈ J, c₀ j (blockPart (P j) m₁)) * (∏ j ∈ J, c₀ j (blockPart (P j) m₂)) *
        ((Real.log (q : ℝ) + twistedCMain.re) + 2 * Real.log (m₁.gcd m₂ : ℝ) -
          Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) := by
    have hsub_F : M_cplx = ∑ m₁ ∈ F, ∑ m₂ ∈ F,
        a m₁ * star (a m₂) *
          ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
          ((Real.log ((q : ℝ) * ((Nat.gcd m₁ m₂ : ℝ) ^ 2) /
            ((m₁ : ℝ) * (m₂ : ℝ))) : ℝ) + twistedCMain) := by
      dsimp [M_cplx]
      rw [← Finset.sum_subset hsub (fun m₁ _ hm1 ↦ by simp [a, a_real, ite_eq_right hm1])]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      exact (Finset.sum_subset hsub (fun m₂ _ hm2 ↦ by simp [a, a_real, ite_eq_right hm2])).symm
    rw [hsub_F, Complex.re_sum]
    refine Finset.sum_congr rfl fun m₁ hm1 ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m₂ hm2 ↦ ?_
    have hm1_pos : 0 < m₁ := (Finset.mem_Icc.mp (hsub hm1)).1
    have hm2_pos : 0 < m₂ := (Finset.mem_Icc.mp (hsub hm2)).1
    have hg_pos : 0 < m₁.gcd m₂ := Nat.gcd_pos_of_pos_left m₂ hm1_pos
    have ha1 : a m₁ = (((∏ j ∈ J, c₀ j (blockPart (P j) m₁)) *
        (m₁ : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      dsimp [a, a_real]; rw [ite_eq_left hm1]
    have ha2 : star (a m₂) = (((∏ j ∈ J, c₀ j (blockPart (P j) m₂)) *
        (m₂ : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      dsimp [a, a_real]
      rw [ite_eq_left hm2]
      exact Complex.conj_ofReal _
    rw [ha1, ha2]
    simp only [← Complex.ofReal_div, ← Complex.ofReal_mul]
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      real_log_ratio_split hq.pos hg_pos hm1_pos hm2_pos]
    have hsqrt := rpow_neg_half_mul_inv_sqrt hm1_pos hm2_pos
    calc (((∏ j ∈ J, c₀ j (blockPart (P j) m₁)) * (m₁ : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((∏ j ∈ J, c₀ j (blockPart (P j) m₂)) * (m₂ : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((m₁.gcd m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)))) *
          ((Real.log (q : ℝ) + twistedCMain.re) + 2 * Real.log (m₁.gcd m₂ : ℝ) -
            Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ))
        = (m₁.gcd m₂ : ℝ) * ((m₁ : ℝ) ^ (-(1 / 2 : ℝ)) * (m₂ : ℝ) ^ (-(1 / 2 : ℝ)) /
            Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))) *
            (∏ j ∈ J, c₀ j (blockPart (P j) m₁)) * (∏ j ∈ J, c₀ j (blockPart (P j) m₂)) *
            ((Real.log (q : ℝ) + twistedCMain.re) + 2 * Real.log (m₁.gcd m₂ : ℝ) -
              Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) := by ring
      _ = ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
            (∏ j ∈ J, c₀ j (blockPart (P j) m₁)) * (∏ j ∈ J, c₀ j (blockPart (P j) m₂)) *
            ((Real.log (q : ℝ) + twistedCMain.re) + 2 * Real.log (m₁.gcd m₂ : ℝ) -
              Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) := by
          rw [hsqrt]; ring
  let K : ℕ → ℕ → ℝ := fun m₁ m₂ ↦
    ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
      (∏ j ∈ J, c₀ j (blockPart (P j) m₁)) * (∏ j ∈ J, c₀ j (blockPart (P j) m₂))
  have hK_symm : ∀ m₁ m₂ : ℕ, K m₁ m₂ = K m₂ m₁ := fun m₁ m₂ ↦ by
    dsimp [K]; rw [Nat.gcd_comm]; ring
  have hsymm_num : ∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * Real.log (m₂ : ℝ) =
      ∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * Real.log (m₁ : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [hK_symm]
  have hM_split : M_cplx.re =
      (Real.log (q : ℝ) + twistedCMain.re) * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂) +
      2 * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ)) -
      2 * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * Real.log (m₁ : ℝ)) := by
    rw [hM_re_eq]
    have h1 : ∀ m₁ m₂ : ℕ,
        K m₁ m₂ * ((Real.log (q : ℝ) + twistedCMain.re) + 2 * Real.log (m₁.gcd m₂ : ℝ) -
            Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) =
          (Real.log (q : ℝ) + twistedCMain.re) * K m₁ m₂ +
            2 * (K m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ)) -
            K m₁ m₂ * Real.log (m₁ : ℝ) - K m₁ m₂ * Real.log (m₂ : ℝ) := fun m₁ m₂ ↦ by ring
    change ∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * _ = _
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsymm_num]
    ring
  have hbase_eq := factoredProd_gcd_sum_eq_prod hdisj hsupp c₀
  have hgcd_eq := factoredProd_gcd_log_gcd_eq hdisj hsupp c₀
  have hnum_eq := factoredProd_gcd_log_num_eq hdisj hsupp c₀
  have hM_abs : |M_cplx.re| ≤
      |Real.log (q : ℝ) + twistedCMain.re| *
        ∏ j ∈ J, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
      2 * ∑ j₀ ∈ J,
        |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
            Real.log (n₁.gcd n₂ : ℝ)| *
        ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
      2 * ∑ j₀ ∈ J,
        |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
            Real.log (n₁ : ℝ)| *
        ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| := by
    have habs_tri : |M_cplx.re| ≤
        |(Real.log (q : ℝ) + twistedCMain.re) * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂)| +
        |2 * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ))| +
        |2 * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * Real.log (m₁ : ℝ))| := by
      rw [hM_split]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h1_abs : |(Real.log (q : ℝ) + twistedCMain.re) * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂)| =
        |Real.log (q : ℝ) + twistedCMain.re| *
          ∏ j ∈ J, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| := by
      rw [abs_mul]
      congr 1
      change |∑ m₁ ∈ F, ∑ m₂ ∈ F, _ * _ * _| = _
      rw [hbase_eq, Finset.abs_prod]
    have h2_abs : |2 * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ))| ≤
        2 * ∑ j₀ ∈ J,
          |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁.gcd n₂ : ℝ)| *
          ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      change |∑ m₁ ∈ F, ∑ m₂ ∈ F, _ * _ * _ * _| ≤ _
      rw [hgcd_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₀ _ ↦ ?_)
      rw [abs_mul, Finset.abs_prod]
    have h3_abs : |2 * (∑ m₁ ∈ F, ∑ m₂ ∈ F, K m₁ m₂ * Real.log (m₁ : ℝ))| ≤
        2 * ∑ j₀ ∈ J,
          |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁ : ℝ)| *
          ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      change |∑ m₁ ∈ F, ∑ m₂ ∈ F, _ * _ * _ * _| ≤ _
      rw [hnum_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₀ _ ↦ ?_)
      rw [abs_mul, Finset.abs_prod]
    linarith
  let S_real : ℝ := ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
    ‖χ.LFunction (1 / 2)‖ ^ 2 *
      ‖∑ m ∈ F,
        (((∏ j ∈ J, c₀ j (blockPart (P j) m)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ m‖ ^ 2
  have hS_re : ((S_real : ℝ) : ℂ) =
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
        ((‖χ.LFunction (1 / 2)‖ ^ 2 : ℝ) : ℂ) *
          ((‖∑ m ∈ Finset.Icc 1 L, a m * χ m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Complex.ofReal_mul, hIcc_sum χ]
  have hnorm_re : S_real - (q.totient : ℝ) * M_cplx.re ≤
      twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
        ∏ j ∈ J, ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ) := by
    have hdiff_re : S_real - (q.totient : ℝ) * M_cplx.re =
        (((S_real : ℝ) : ℂ) - ((q.totient : ℝ) : ℂ) * M_cplx).re := by
      rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    calc S_real - (q.totient : ℝ) * M_cplx.re
        ≤ |S_real - (q.totient : ℝ) * M_cplx.re| := le_abs_self _
      _ = |(((S_real : ℝ) : ℂ) - ((q.totient : ℝ) : ℂ) * M_cplx).re| := by rw [hdiff_re]
      _ ≤ ‖((S_real : ℝ) : ℂ) - ((q.totient : ℝ) : ℂ) * M_cplx‖ := Complex.abs_re_le_norm _
      _ ≤ twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) * ∑ m ∈ Finset.Icc 1 L, ‖a m‖ ^ 2 := by
          rw [hS_re]; exact hspec
      _ = twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
            ∏ j ∈ J, ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ) := by rw [hdiag_eq]
  have hmain_le : (q.totient : ℝ) * M_cplx.re ≤ (q.totient : ℝ) * |M_cplx.re| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
  have htot_abs := mul_le_mul_of_nonneg_left hM_abs (Nat.cast_nonneg q.totient)
  change S_real ≤ _
  linarith

/-! ### Barrier Decomposition and Power-Support Tail Bounds -/

private lemma rpow_barrier_le_one_add_six_mul' {k : ℝ} (hk : k < 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (u : ℝ) (hu : 0 ≤ u) :
    ((12 * (1 + |k|) * u / (ℓ : ℝ)) ^ ((2 - k / (1 - k)) * (ℓ : ℝ))) ^ 2 ≤
      Real.exp (-2 * (ℓ : ℝ)) +
        Real.exp (2 * (ℓ : ℝ)) * ((12 * (1 + |k|) * u / (ℓ : ℝ)) ^ (6 * ℓ)) := by
  set x : ℝ := 12 * (1 + |k|) * u / (ℓ : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have h1k : 0 < 1 - k := by linarith
  have hk_ratio_pos : 0 < -k / (1 - k) := div_pos (neg_pos.mpr hk) h1k
  have hk_ratio_lt1 : -k / (1 - k) < 1 := by rw [div_lt_one h1k]; linarith
  have hc_lt6 : 2 * (2 - k / (1 - k)) < 6 := by
    have : 2 - k / (1 - k) = 2 + (-k / (1 - k)) := by ring
    linarith
  have hc_gt4 : 4 < 2 * (2 - k / (1 - k)) := by
    have : 2 - k / (1 - k) = 2 + (-k / (1 - k)) := by ring
    linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsq_eq : (x ^ ((2 - k / (1 - k)) * (ℓ : ℝ))) ^ 2 =
      x ^ (2 * (2 - k / (1 - k)) * (ℓ : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_nn]
    congr 1; push_cast; ring
  rw [hsq_eq]
  rcases le_or_gt x (Real.exp (-1)) with hx_le | hx_gt
  · have hx_le1 : x ≤ 1 := hx_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0, Real.zero_rpow (by positivity)]; positivity
    · have hexp_ge : (4 : ℝ) * (ℓ : ℝ) ≤ 2 * (2 - k / (1 - k)) * (ℓ : ℝ) := by nlinarith
      have h1 : x ^ (2 * (2 - k / (1 - k)) * (ℓ : ℝ)) ≤ x ^ ((4 : ℝ) * (ℓ : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 hexp_ge
      have h2 : x ^ ((4 : ℝ) * (ℓ : ℝ)) ≤ Real.exp (-1) ^ ((4 : ℝ) * (ℓ : ℝ)) :=
        Real.rpow_le_rpow hx_nn hx_le (by positivity)
      have h3 : Real.exp (-1) ^ ((4 : ℝ) * (ℓ : ℝ)) = Real.exp (-4 * (ℓ : ℝ)) := by
        rw [← Real.exp_mul]; congr 1; ring
      have h4 : Real.exp (-4 * (ℓ : ℝ)) ≤ Real.exp (-2 * (ℓ : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hnn : 0 ≤ Real.exp (2 * (ℓ : ℝ)) * x ^ (6 * ℓ) := by positivity
      linarith
  · have hex_gt1 : 1 < Real.exp 1 * x := by
      have := mul_lt_mul_of_pos_left hx_gt (Real.exp_pos 1)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      exact this
    set A : ℝ := 2 * (2 - k / (1 - k)) * (ℓ : ℝ)
    have hA_ge : 4 * (ℓ : ℝ) ≤ A := by dsimp [A]; nlinarith
    have hA_le : A ≤ (6 * ℓ : ℕ) := by dsimp [A]; push_cast; nlinarith
    have hpow_ex : (Real.exp 1 * x) ^ A ≤ (Real.exp 1 * x) ^ (6 * ℓ : ℕ) := by
      rw [← Real.rpow_natCast (Real.exp 1 * x) (6 * ℓ)]
      exact Real.rpow_le_rpow_of_exponent_le hex_gt1.le hA_le
    have hsplit_lhs : x ^ A = Real.exp (-A) * (Real.exp 1 * x) ^ A := by
      rw [Real.mul_rpow (Real.exp_pos 1).le hx_nn, ← Real.exp_mul, one_mul, ← mul_assoc,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hsplit_rhs : Real.exp (-A) * (Real.exp 1 * x) ^ (6 * ℓ : ℕ) =
        Real.exp ((6 * (ℓ : ℝ) - A)) * x ^ (6 * ℓ) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    have hexp_diff : Real.exp (6 * (ℓ : ℝ) - A) ≤ Real.exp (2 * (ℓ : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc x ^ A = Real.exp (-A) * (Real.exp 1 * x) ^ A := hsplit_lhs
      _ ≤ Real.exp (-A) * (Real.exp 1 * x) ^ (6 * ℓ : ℕ) :=
          mul_le_mul_of_nonneg_left hpow_ex (Real.exp_pos _).le
      _ = Real.exp (6 * (ℓ : ℝ) - A) * x ^ (6 * ℓ) := hsplit_rhs
      _ ≤ Real.exp (2 * (ℓ : ℝ)) * x ^ (6 * ℓ) :=
          mul_le_mul_of_nonneg_right hexp_diff (by positivity)
      _ ≤ Real.exp (-2 * (ℓ : ℝ)) + Real.exp (2 * (ℓ : ℝ)) * x ^ (6 * ℓ) :=
          le_add_of_nonneg_left (Real.exp_pos _).le

/-- Splitting `(∏_{j ∈ S} ‖N_j‖^2) * (∏_{i ∈ T} ‖Q_i‖^2)` into power-support tail terms over
`U ⊆ T = [1, R] \ S`. -/
theorem prod_subset_polyQ_sq_le_sum_powerset' {q N R : ℕ} {k α : ℝ} (hk : k < 0)
    (hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j) (S : Finset ℕ) (χ : DirichletCharacter ℂ q) :
    (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
        (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2) ≤
      ∑ U ∈ (Finset.Icc 1 R \ S).powerset,
        (∏ j ∈ (Finset.Icc 1 R \ S) \ U, Real.exp (-2 * (ell q N j : ℝ))) *
          (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
          ‖(∏ j ∈ S, curlyN_j q N j χ α) *
            ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
  classical
  set T : Finset ℕ := Finset.Icc 1 R \ S
  have hQ_bound : ∀ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2 ≤
      Real.exp (-2 * (ell q N i : ℝ)) +
        Real.exp (2 * (ell q N i : ℝ)) *
          (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := fun i hi ↦ by
    have hiR : i ≤ R := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).2
    have hi_ge1 : 1 ≤ ell q N i := by
      have := hge2 i (Finset.mem_sdiff.mp hi).1; omega
    rw [norm_polyQ_of_le hiR]
    have hr := rpow_barrier_le_one_add_six_mul' hk hi_ge1 ‖polyP q N i χ‖ (norm_nonneg _)
    have hpow6 : (12 * (1 + |k|) * ‖polyP q N i χ‖ / (ell q N i : ℝ)) ^ (6 * ell q N i) =
        (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
      rw [mul_div_right_comm, mul_pow, norm_pow, ← pow_mul, mul_comm (3 * ell q N i) 2,
        show 2 * (3 * ell q N i) = 6 * ell q N i by ring]
    rw [hpow6] at hr
    linarith
  have hprod_Q : ∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2 ≤
      ∑ U ∈ T.powerset,
        (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
          (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
          (∏ i ∈ U, ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) := by
    calc ∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2
        ≤ ∏ i ∈ T, (Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
              ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 +
            Real.exp (-2 * (ell q N i : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i hi ↦ ?_
          linarith [hQ_bound i hi]
      _ = ∑ U ∈ T.powerset,
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
              ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) *
              (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) :=
          Finset.prod_add (s := T)
            (f := fun i ↦ Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
              ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2)
            (g := fun i ↦ Real.exp (-2 * (ell q N i : ℝ)))
      _ = ∑ U ∈ T.powerset,
            (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
              (∏ i ∈ U, ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [Finset.prod_mul_distrib]; ring
  have hN_nn : 0 ≤ ∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  calc (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2)
      ≤ (∏ j ∈ S, ‖curlyN_j q N j χ α‖ ^ 2) *
          ∑ U ∈ T.powerset,
            (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
              (∏ i ∈ U, ‖polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_Q hN_nn
    _ = ∑ U ∈ T.powerset,
          (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)) *
            ‖(∏ j ∈ S, curlyN_j q N j χ α) *
              ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [norm_mul, mul_pow, norm_prod, norm_prod, Finset.prod_pow, Finset.prod_pow]
        ring

/-- Expansion of `(∏_{j ∈ S} N_j(χ, α)) * (∏_{i ∈ U} P_i(χ)^{3 ℓ_i})` as a single Dirichlet
polynomial supported on `factoredProdFinset (S ∪ U)`. -/
theorem prod_subset_dirichlet_sum_eq' {q N R : ℕ} (α : ℝ)
    {S U : Finset ℕ} (hS : S ⊆ Finset.Icc 1 R) (hU : U ⊆ Finset.Icc 1 R) (hdisj_SU : Disjoint S U)
    (hdisj_P : ∀ i ∈ Finset.Icc 1 R, ∀ j ∈ Finset.Icc 1 R, i ≠ j →
      Disjoint (primeSet q N i) (primeSet q N j))
    (χ : DirichletCharacter ℂ q) :
    (∏ j ∈ S, curlyN_j q N j χ α) * (∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)) =
      ∑ m ∈ factoredProdFinset (S ∪ U) (primeSet q N)
          (fun j ↦ if j ∈ S then blockSupport (primeSet q N j) (ell q N j)
            else powerSupport (primeSet q N j) (3 * ell q N j)),
        (((∏ j ∈ S ∪ U,
          (fun j n : ℕ ↦
            if j ∈ S then α ^ Ω n / (wWeight n : ℝ)
            else ((3 * ell q N j).factorial : ℝ) / (wWeight n : ℝ))
            j (blockPart (primeSet q N j) m)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ m := by
  classical
  let J : Finset ℕ := S ∪ U
  have hJ : J ⊆ Finset.Icc 1 R := Finset.union_subset hS hU
  have hdisj_J : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (primeSet q N i) (primeSet q N j) :=
    fun i hi j hj hij ↦ hdisj_P i (hJ hi) j (hJ hj) hij
  let supp : ℕ → Finset ℕ := fun j ↦
    if j ∈ S then blockSupport (primeSet q N j) (ell q N j)
    else powerSupport (primeSet q N j) (3 * ell q N j)
  let c₀ : ℕ → ℕ → ℝ := fun j n ↦
    if j ∈ S then α ^ Ω n / (wWeight n : ℝ)
    else ((3 * ell q N j).factorial : ℝ) / (wWeight n : ℝ)
  let c : ℕ → ℕ → ℂ := fun j n ↦ ((c₀ j n * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hsupp_fact : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (primeSet q N j) := by
    intro j _ n hn
    dsimp [supp] at hn
    split_ifs at hn
    · exact (mem_blockSupport.mp hn).1
    · exact (mem_powerSupport.mp hn).1
  have hS_term : ∀ j ∈ S, curlyN_j q N j χ α = ∑ n ∈ supp j, c j n * χ n := fun j hj ↦ by
    have hsupp_j : supp j = blockSupport (primeSet q N j) (ell q N j) := by
      dsimp [supp]; exact ite_eq_left hj
    rw [hsupp_j, curlyN_j_def, polyP_def,
      truncExp_primeSum_dirichletCharacter_eq_sum_blockSupport χ
        (fun _ hp ↦ prime_of_mem_primeSet hp) α (ell q N j)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [c, c₀]; rw [ite_eq_left hj]
  have hU_term : ∀ i ∈ U, polyP q N i χ ^ (3 * ell q N i) = ∑ n ∈ supp i, c i n * χ n := by
    intro i hi
    have hiS : i ∉ S := Finset.disjoint_right.mp hdisj_SU hi
    have hsupp_i : supp i = powerSupport (primeSet q N i) (3 * ell q N i) := by
      dsimp [supp]; exact ite_eq_right hiS
    rw [hsupp_i, polyP_def,
      primeSum_pow_eq_sum_powerSupport (f := fun n : ℕ ↦ χ n)
        (fun _ hp ↦ prime_of_mem_primeSet hp) (3 * ell q N i)
        (by simp) (fun {a b} _ _ ↦ by rw [Nat.cast_mul, map_mul])]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [c, c₀]; rw [ite_eq_right hiS]
  calc (∏ j ∈ S, curlyN_j q N j χ α) * (∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i))
      = (∏ j ∈ S, ∑ n ∈ supp j, c j n * χ n) * (∏ i ∈ U, ∑ n ∈ supp i, c i n * χ n) := by
        rw [Finset.prod_congr rfl hS_term, Finset.prod_congr rfl hU_term]
    _ = ∏ j ∈ J, ∑ n ∈ supp j, c j n * χ n := (Finset.prod_union hdisj_SU).symm
    _ = ∑ m ∈ factoredProdFinset J (primeSet q N) supp,
          (∏ j ∈ J, c j (blockPart (primeSet q N j) m)) * χ m :=
        prod_sum_factoredNumbers_eq_sum hdisj_J hsupp_fact c (by simp)
          (fun _ _ _ ↦ by rw [Nat.cast_mul, map_mul])
    _ = _ := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_fact : m ∈ Nat.factoredNumbers (J.biUnion (primeSet q N)) :=
          ((mem_factoredProdFinset hdisj_J).mp hm).1
        have hm_prod : m = ∏ j ∈ J, blockPart (primeSet q N j) m :=
          (prod_blockPart_eq_self hdisj_J hm_fact).symm
        have hrpow : ∏ j ∈ J, ((blockPart (primeSet q N j) m : ℝ) ^ (-(1 / 2 : ℝ))) =
            (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.finsetProd_rpow J _ fun j _ ↦ Nat.cast_nonneg _]
          congr 1; exact_mod_cast hm_prod.symm
        dsimp [c]
        rw [← Complex.ofReal_prod]
        congr 2
        rw [Finset.prod_mul_distrib, hrpow]

/-- Combined `powerGcdSum` and diagonal tail estimate on `i ∈ U`. -/
theorem powerSupport_tail_factor_le {q N M R i : ℕ} {k : ℝ} (hq : 3 ≤ q)
    (hN : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) + 1 ≤ N)
    (hM_k : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M : ℝ))
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1)
    (hR : R = Rparam q N M)
    (hanti : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j) (hR1 : 1 ≤ R)
    (hR_pos : 0 < ell q N R) (hi : i ∈ Finset.Icc 1 R) :
    Real.exp (2 * (ell q N i : ℝ)) *
        (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
        powerGcdSum (primeSet q N i) (3 * ell q N i) ≤
      Real.exp (-2 * (ell q N i : ℝ)) ∧
    Real.exp (2 * (ell q N i : ℝ)) *
        (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
        ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
          (((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ)) ^ 2 / (n : ℝ) ≤
      Real.exp (-2 * (ell q N i : ℝ)) := by
  subst hR
  have hN1 : 1 ≤ N := by omega
  have hi_gt : 10 ^ M < ell q N i := pow_ten_lt_ell_of_mem_Icc hN1 hq hM_bound h1 hi
  have hi_pos : (0 : ℝ) < (ell q N i : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hi_gt
  have hP_i : ∀ p ∈ primeSet q N i, p.Prime := fun _ hp ↦ prime_of_mem_primeSet hp
  have hsum_P := sum_primeSet_one_div_le hN1 hq hR1 hanti hR_pos hcut hi
  have hsum_nn : 0 ≤ ∑ p ∈ primeSet q N i, (1 / (p : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hell_real : (10 ^ M : ℝ) < (ell q N i : ℝ) := by exact_mod_cast hi_gt
  have hN_ge : 100 * (12 * (1 + |k|)) ^ 2 ≤ (N : ℝ) := by
    have h1' : 100 * (12 * (1 + |k|)) ^ 2 ≤ (Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have h2' : (Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) ≤ N)
    linarith
  have hC2_pos : 0 < (12 * (1 + |k|)) ^ 2 := by positivity
  have hsum_le : ∑ p ∈ primeSet q N i, (1 / (p : ℝ)) ≤
      (ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2) := by
    have ht1 : (ell q N i : ℝ) / (N : ℝ) ≤
        (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) :=
      div_le_div_of_nonneg_left hi_pos.le (by positivity) hN_ge
    have ht2 : mertensBlockErr ≤ (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hhalf : (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) +
        (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) =
        (ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2) := by
      field_simp [hC2_pos.ne']
      ring
    calc ∑ p ∈ primeSet q N i, (1 / (p : ℝ))
        ≤ (ell q N i : ℝ) / (N : ℝ) + mertensBlockErr := hsum_P
      _ ≤ (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) +
            (ell q N i : ℝ) / (100 * (12 * (1 + |k|)) ^ 2) := add_le_add ht1 ht2
      _ = (ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2) := hhalf
  have hsum_le_3ell : ∑ p ∈ primeSet q N i, (1 : ℝ) / (p : ℝ) ≤ ((3 * ell q N i : ℕ) : ℝ) := by
    have h12 : (1 : ℝ) ≤ 50 * (12 * (1 + |k|)) ^ 2 := by
      have : 0 ≤ |k| := abs_nonneg k
      nlinarith
    have hdiv : (ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2) ≤ (ell q N i : ℝ) :=
      div_le_self hi_pos.le h12
    push_cast
    linarith [hsum_le]
  have hpgcd_le := powerGcdSum_le hP_i hsum_le_3ell
  have hcoeff := sum_powerSupport_sq_coeff_le hP_i (3 * ell q N i)
  have hdiag_le :
      ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
          (((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ)) ^ 2 / (n : ℝ) ≤
        ((3 * ell q N i).factorial : ℝ) *
          (∑ p ∈ primeSet q N i, (1 / (p : ℝ))) ^ (3 * ell q N i) := by
    refine le_trans (le_of_eq ?_) hcoeff
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers (mem_powerSupport.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hrpow_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [mul_pow, hrpow_sq, div_eq_mul_inv]
  have hbase_le : (12 * (1 + |k|) / (ell q N i : ℝ)) ^ 2 *
      (Real.exp 1 * (3 * (ell q N i : ℝ)) * ((ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2))) =
      Real.exp 1 * 3 / 50 := by
    have h12 : (12 * (1 + |k|)) ≠ 0 := by positivity
    field_simp [h12, hi_pos.ne']
  have he_gt1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hprod_gcd :
      (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
        powerGcdSum (primeSet q N i) (3 * ell q N i) ≤
      (Real.exp 1 * 3 / 50 : ℝ) ^ (3 * ell q N i) := by
    calc (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          powerGcdSum (primeSet q N i) (3 * ell q N i)
        ≤ (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            (Real.exp 1 * ((3 * ell q N i : ℕ) : ℝ) *
              ∑ p ∈ primeSet q N i, (1 : ℝ) / (p : ℝ)) ^ (3 * ell q N i) :=
          mul_le_mul_of_nonneg_left hpgcd_le (by positivity)
      _ ≤ (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            (Real.exp 1 * (3 * (ell q N i : ℝ)) *
              ((ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2))) ^ (3 * ell q N i) := by
          push_cast; gcongr
      _ = ((12 * (1 + |k|) / (ell q N i : ℝ)) ^ 2 *
            (Real.exp 1 * (3 * (ell q N i : ℝ)) *
              ((ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2)))) ^ (3 * ell q N i) := by
          rw [show 6 * ell q N i = 2 * (3 * ell q N i) by ring, pow_mul, ← mul_pow]
      _ = (Real.exp 1 * 3 / 50 : ℝ) ^ (3 * ell q N i) := by rw [hbase_le]
  have hprod_diag :
      (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
        ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
          (((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ)) ^ 2 / (n : ℝ) ≤
      (Real.exp 1 * 3 / 50 : ℝ) ^ (3 * ell q N i) := by
    have hpow_fac : ((3 * ell q N i).factorial : ℝ) ≤
        (Real.exp 1 * (3 * (ell q N i : ℝ))) ^ (3 * ell q N i) := by
      have h1 : ((3 * ell q N i).factorial : ℝ) ≤ (3 * (ell q N i : ℝ)) ^ (3 * ell q N i) := by
        exact_mod_cast Nat.factorial_le_pow (3 * ell q N i)
      refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      exact le_mul_of_one_le_left (by positivity) he_gt1
    calc (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
            (((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ)) ^ 2 / (n : ℝ)
        ≤ (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            (((3 * ell q N i).factorial : ℝ) *
              (∑ p ∈ primeSet q N i, (1 / (p : ℝ))) ^ (3 * ell q N i)) :=
          mul_le_mul_of_nonneg_left hdiag_le (by positivity)
      _ ≤ (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            ((Real.exp 1 * (3 * (ell q N i : ℝ))) ^ (3 * ell q N i) *
              ((ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2)) ^ (3 * ell q N i)) := by
          gcongr
      _ = ((12 * (1 + |k|) / (ell q N i : ℝ)) ^ 2 *
            (Real.exp 1 * (3 * (ell q N i : ℝ)) *
              ((ell q N i : ℝ) / (50 * (12 * (1 + |k|)) ^ 2)))) ^ (3 * ell q N i) := by
          rw [show 6 * ell q N i = 2 * (3 * ell q N i) by ring, pow_mul, ← mul_pow, ← mul_pow]
      _ = (Real.exp 1 * 3 / 50 : ℝ) ^ (3 * ell q N i) := by rw [hbase_le]
  have h350_le : Real.exp 2 * (Real.exp 1 * 3 / 50 : ℝ) ^ 3 ≤ Real.exp (-2) := by
    have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h7 : Real.exp 1 ^ 7 < 3 ^ 7 := pow_lt_pow_left₀ he_lt3 (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h7
    have he7 : Real.exp 7 < 2187 := by
      have h37 : ((3 : ℝ) ^ 7) = 2187 := by norm_num
      linarith
    have hprod_lt : Real.exp 7 * (27 / 125000 : ℝ) ≤ 1 := by linarith
    have hsplit : Real.exp 2 * (Real.exp 1 * 3 / 50 : ℝ) ^ 3 =
        Real.exp (-2) * (Real.exp 7 * (27 / 125000 : ℝ)) := by
      have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hexp9 : Real.exp (-2) * Real.exp 7 = Real.exp 2 * Real.exp 3 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      calc Real.exp 2 * (Real.exp 1 * 3 / 50 : ℝ) ^ 3
          = (Real.exp 2 * Real.exp 1 ^ 3) * (27 / 125000 : ℝ) := by ring
        _ = (Real.exp 2 * Real.exp 3) * (27 / 125000 : ℝ) := by rw [hexp3]
        _ = Real.exp (-2) * (Real.exp 7 * (27 / 125000 : ℝ)) := by rw [← hexp9]; ring
    rw [hsplit]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hprod_lt
  have hexp_pow : Real.exp (2 * (ell q N i : ℝ)) * (Real.exp 1 * 3 / 50 : ℝ) ^ (3 * ell q N i) ≤
      Real.exp (-2 * (ell q N i : ℝ)) := by
    rw [show (2 * (ell q N i : ℝ)) = (ell q N i : ℕ) * (2 : ℝ) by ring, Real.exp_nat_mul,
      pow_mul, ← mul_pow,
      show (-2 * (ell q N i : ℝ)) = (ell q N i : ℕ) * (-2 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) h350_le _
  refine ⟨?_, ?_⟩
  · calc Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            powerGcdSum (primeSet q N i) (3 * ell q N i)
        = Real.exp (2 * (ell q N i : ℝ)) *
            ((12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
              powerGcdSum (primeSet q N i) (3 * ell q N i)) := by ring
      _ ≤ Real.exp (2 * (ell q N i : ℝ)) * (Real.exp 1 * 3 / 50 : ℝ) ^ (3 * ell q N i) :=
          mul_le_mul_of_nonneg_left hprod_gcd (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * (ell q N i : ℝ)) := hexp_pow
  · calc Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
            ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
              (((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ)) ^ 2 / (n : ℝ)
        = Real.exp (2 * (ell q N i : ℝ)) *
            ((12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
              ∑ n ∈ powerSupport (primeSet q N i) (3 * ell q N i),
                (((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ)) ^ 2 / (n : ℝ)) := by ring
      _ ≤ Real.exp (2 * (ell q N i : ℝ)) * (Real.exp 1 * 3 / 50 : ℝ) ^ (3 * ell q N i) :=
          mul_le_mul_of_nonneg_left hprod_diag (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * (ell q N i : ℝ)) := hexp_pow

/-! ### Explicit `Prop6` Parameters, Euler-Product Lower/Upper Bounds, and Absorption -/

/-- Rankin upper-bound coefficient `20 * (1 + |k|) + 100 * (1 + |k|)^2 + exp (20 * (1 + |k|))`
at `α = k - 1`. -/
noncomputable def prop6RankinCoeff (k : ℝ) : ℝ :=
  20 * (1 + |k|) + 100 * (1 + |k|) ^ 2 + Real.exp (20 * (1 + |k|))

/-- Small-prime threshold `⌈10 * exp (2 * (1 + |k|))⌉ + 3` used in
`prod_eulerFactor_lower_bound`. -/
noncomputable def prop6SmallPrimeCut (k : ℝ) : ℕ :=
  Nat.ceil (10 * Real.exp (2 * (1 + |k|))) + 3

/-- Explicit prime modulus threshold `Q₀(k)` ensuring the `q^(19/20) * (log q)^((k-1)^2)`
twisted-moment remainder is bounded by `φ(q) * (log q)^(k^2)`. -/
noncomputable def prop6ErrThreshold (k : ℝ) : ℝ :=
  let m₀ : ℕ := Nat.ceil (2 * |k| + 1) + 1
  let A : ℝ := (3 / 2 : ℝ) * twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) *
    (40 * (m₀ : ℝ)) ^ m₀
  max 3 (A ^ 40)

/-- Explicit positive constant `C6` in `prop6_of_params`. -/
noncomputable def prop6Const (k : ℝ) (N M : ℕ) : ℝ :=
  let C_pref : ℝ := Real.exp (11 * (1 - Real.exp (-1 : ℝ))⁻¹)
  let C_prod3 : ℝ := Real.exp (3 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
  let C_prod2 : ℝ := Real.exp (2 * (1 - Real.exp (-1 : ℝ))⁻¹)
  let C_prod22 : ℝ := Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹)
  let C_S : ℝ := Real.exp (Real.exp (2 * (1 + |k|)) +
    max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr))
  let C_log : ℝ :=
    4 * Real.exp (-(2 * (k - 1) / 3)) * (1 + |k|) * Real.exp (2 * (1 + |k|)) + 1
  let C_main_fac : ℝ := (1 + |twistedCMain.re|) + 32 * C_log +
    12 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹
  2 * C_pref * (C_prod3 * C_prod2 * C_S * C_main_fac + C_prod22)

/-- Positivity of `prop6Const k N M`. -/
lemma prop6Const_pos (k : ℝ) (N M : ℕ) : 0 < prop6Const k N M := by
  dsimp [prop6Const]
  have h1 : 0 < 1 - Real.exp (-1 : ℝ) := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have h2 : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
    have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hlog_pos : 0 < 4 * Real.exp (-(2 * (k - 1) / 3)) * (1 + |k|) *
      Real.exp (2 * (1 + |k|)) + 1 := by positivity
  have hfac_pos : 0 < (1 + |twistedCMain.re|) +
      32 * (4 * Real.exp (-(2 * (k - 1) / 3)) * (1 + |k|) * Real.exp (2 * (1 + |k|)) + 1) +
      12 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by positivity
  positivity

/-- Blockwise Euler-product lower, Rankin upper, tail, and reciprocal sum bounds for the
`(k - 1)`-shifted prime blocks `primeSet q N j`. -/
theorem eulerFactor_block_bounds {q N M R j : ℕ} {k : ℝ} (hk : k < 0) (hq : 3 ≤ q)
    (hN : Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) + 1 ≤ N)
    (hM_k : max (200 * (1 + |k|) + 5)
      (max (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr)
        (max (2 * prop6RankinCoeff k * mertensBlockErr)
          (25 * (prop6SmallPrimeCut k : ℝ) * (2 + 2 * (1 + |k|) / 3)))) ≤ (10 ^ M : ℝ))
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1) (hR : R = Rparam q N M)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR1 : 1 ≤ R)
    (hR_pos : 0 < ell q N R) (hj : j ∈ Finset.Icc 1 R) :
    Real.exp (-(ell q N j : ℝ) / 5) ≤ ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) ∧
    ∏ p ∈ primeSet q N j, eulerFactor p (10 * |k - 1|) (ell q N j) ≤ Real.exp (ell q N j : ℝ) ∧
    20 * |k - 1| * Real.exp (20 * |k - 1|) ≤ Real.exp ((ell q N j : ℝ) / 5) ∧
    ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) ≤ (ell q N j : ℝ) / 50 := by
  subst hR
  have hN1 : 1 ≤ N := by omega
  have hj_gt : 10 ^ M < ell q N j := pow_ten_lt_ell_of_mem_Icc hN1 hq hM_bound h1 hj
  have hell_gt : (10 ^ M : ℝ) < (ell q N j : ℝ) := by exact_mod_cast hj_gt
  have hell_pos : (0 : ℝ) < (ell q N j : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hj_gt)
  have habs_km1 : |k - 1| = 1 + |k| := by
    rw [abs_of_neg (by linarith : k - 1 < 0), abs_of_neg hk]; ring
  have hP_j : ∀ p ∈ primeSet q N j, p.Prime ∧ 3 ≤ p := fun p hp ↦
    ⟨prime_of_mem_primeSet hp,
      two_lt_of_mem_primeSet hj hp (by omega) hanti hR_pos hcut⟩
  have hquad : -1 ≤ 2 * (k - 1) + (k - 1) ^ 2 := by
    nlinarith [sq_nonneg k]
  have hsum_P := sum_primeSet_one_div_le hN1 hq hR1 hanti hR_pos hcut hj
  have hM1 : 200 * (1 + |k|) + 5 ≤ (10 ^ M : ℝ) := le_trans (le_max_left _ _) hM_k
  have hM2 : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hM_k)
  have hM3 : 2 * prop6RankinCoeff k * mertensBlockErr ≤ (10 ^ M : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_k))
  have hM4 : 25 * (prop6SmallPrimeCut k : ℝ) * (2 + 2 * (1 + |k|) / 3) ≤ (10 ^ M : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_k))
  have hN_ge100 : 100 ≤ N := by
    have h144 : (100 : ℝ) ≤ 100 * (12 * (1 + |k|)) ^ 2 := by
      have : 0 ≤ |k| := abs_nonneg k
      nlinarith
    have hceil_r : (100 : ℝ) ≤ (Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) : ℝ) :=
      h144.trans (Nat.le_ceil _)
    have hceil : 100 ≤ Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) := by exact_mod_cast hceil_r
    have hmax : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) ≤
        Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) :=
      Nat.ceil_mono (le_max_left _ _)
    omega
  have hN_ge_rk : 2 * prop6RankinCoeff k ≤ (N : ℝ) := by
    have h1' : 2 * prop6RankinCoeff k ≤ Nat.ceil (2 * prop6RankinCoeff k) := Nat.le_ceil _
    have h2' : Nat.ceil (2 * prop6RankinCoeff k) ≤
        Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) :=
      Nat.ceil_mono (le_max_right _ _)
    have h3' : (Nat.ceil (2 * prop6RankinCoeff k) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast h2'.trans (by omega)
    linarith
  have hmert_50 : mertensBlockErr ≤ (ell q N j : ℝ) / 100 := by
    have h100 : 100 * mertensBlockErr ≤ 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr := by
      have : (1 : ℝ) ≤ (12 * (1 + |k|)) ^ 2 := by
        have : 0 ≤ |k| := abs_nonneg k
        nlinarith
      have hm_nn : 0 ≤ mertensBlockErr := mertensBlockErr_pos.le
      nlinarith
    linarith
  have hN_100 : (ell q N j : ℝ) / (N : ℝ) ≤ (ell q N j : ℝ) / 100 :=
    div_le_div_of_nonneg_left hell_pos.le (by norm_num) (by exact_mod_cast hN_ge100)
  have hsum_50 : ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) ≤ (ell q N j : ℝ) / 50 := by linarith
  have hℓ2 : 2 ≤ ell q N j := by
    have h2' : (2 : ℝ) < (ell q N j : ℝ) := by
      have : 0 ≤ |k| := abs_nonneg k; linarith
    exact_mod_cast h2'.le
  have hℓ10 : 10 * |k - 1| / 3 ≤ (ell q N j : ℝ) := by
    rw [habs_km1]; linarith [abs_nonneg k]
  have hℓ1 : |k - 1| / 3 + 1 ≤ (ell q N j : ℝ) := by
    rw [habs_km1]; linarith [abs_nonneg k]
  have hlb_raw := prod_eulerFactor_lower_bound hP_j (by linarith : k - 1 ≤ 0) hquad hℓ2 hℓ10 hℓ1
  dsimp only at hlb_raw
  rw [habs_km1] at hlb_raw
  have hc₀_ge : Real.exp (-(2 + 2 * (1 + |k|) / 3)) ≤
      min (1 : ℝ) ((1 / 4 : ℝ) * Real.exp (2 * (k - 1) / 3)) := by
    refine le_min (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg k])) ?_
    have he4 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 2)).mpr (by linarith)
    calc Real.exp (-(2 + 2 * (1 + |k|) / 3))
        = Real.exp (-2 : ℝ) * Real.exp (-(2 * (1 + |k|) / 3)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 4 : ℝ) * Real.exp (2 * (k - 1) / 3) := by
          gcongr
          rw [abs_of_neg hk]; linarith
  have hc₀_pow : Real.exp (-(ell q N j : ℝ) / 25) ≤
      (min (1 : ℝ) ((1 / 4 : ℝ) * Real.exp (2 * (k - 1) / 3))) ^ prop6SmallPrimeCut k := by
    have hexp_pow : Real.exp (-((prop6SmallPrimeCut k : ℝ) * (2 + 2 * (1 + |k|) / 3))) ≤
        (min (1 : ℝ) ((1 / 4 : ℝ) * Real.exp (2 * (k - 1) / 3))) ^ prop6SmallPrimeCut k := by
      calc Real.exp (-((prop6SmallPrimeCut k : ℝ) * (2 + 2 * (1 + |k|) / 3)))
          = (Real.exp (-(2 + 2 * (1 + |k|) / 3))) ^ prop6SmallPrimeCut k := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hc₀_ge _
    refine (Real.exp_le_exp.mpr ?_).trans hexp_pow
    linarith
  have h4s : Real.exp (-(4 * (ell q N j : ℝ) / 25)) ≤
      Real.exp (-4 * ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hfull_lb : Real.exp (-(ell q N j : ℝ) / 5) ≤
      ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) := by
    calc Real.exp (-(ell q N j : ℝ) / 5)
        = Real.exp (-(ell q N j : ℝ) / 25) * Real.exp (-(4 * (ell q N j : ℝ) / 25)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (min (1 : ℝ) ((1 / 4 : ℝ) * Real.exp (2 * (k - 1) / 3))) ^ prop6SmallPrimeCut k *
            Real.exp (-4 * ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) :=
          mul_le_mul hc₀_pow h4s (Real.exp_pos _).le (pow_nonneg (by positivity) _)
      _ ≤ ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) := hlb_raw
  have hrank_ub : ∏ p ∈ primeSet q N j, eulerFactor p (10 * |k - 1|) (ell q N j) ≤
      Real.exp (ell q N j : ℝ) := by
    refine (prod_eulerFactor_rankin_le (fun p hp ↦ (hP_j p hp).1) (k - 1) hℓ2).trans
      (Real.exp_le_exp.mpr ?_)
    rw [← sq_abs (k - 1), habs_km1]
    change prop6RankinCoeff k * ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) ≤ (ell q N j : ℝ)
    have hrk_pos : 0 < prop6RankinCoeff k := by dsimp [prop6RankinCoeff]; positivity
    have h1' : prop6RankinCoeff k * ((ell q N j : ℝ) / (N : ℝ)) ≤ (ell q N j : ℝ) / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < (N : ℝ))]
      nlinarith
    have h2' : prop6RankinCoeff k * mertensBlockErr ≤ (ell q N j : ℝ) / 2 := by linarith
    calc prop6RankinCoeff k * ∑ p ∈ primeSet q N j, (1 / (p : ℝ))
        ≤ prop6RankinCoeff k * ((ell q N j : ℝ) / (N : ℝ) + mertensBlockErr) :=
          mul_le_mul_of_nonneg_left hsum_P hrk_pos.le
      _ = prop6RankinCoeff k * ((ell q N j : ℝ) / (N : ℝ)) +
            prop6RankinCoeff k * mertensBlockErr := mul_add _ _ _
      _ ≤ (ell q N j : ℝ) / 2 + (ell q N j : ℝ) / 2 := add_le_add h1' h2'
      _ = (ell q N j : ℝ) := by ring
  have hℓ_tail : 20 * |k - 1| * Real.exp (20 * |k - 1|) ≤ Real.exp ((ell q N j : ℝ) / 5) := by
    rw [habs_km1]
    have hlin : 20 * (1 + |k|) ≤ Real.exp (20 * (1 + |k|)) := by
      linarith [Real.add_one_le_exp (20 * (1 + |k|))]
    calc 20 * (1 + |k|) * Real.exp (20 * (1 + |k|))
        ≤ Real.exp (20 * (1 + |k|)) * Real.exp (20 * (1 + |k|)) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = Real.exp (40 * (1 + |k|)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((ell q N j : ℝ) / 5) := Real.exp_le_exp.mpr (by linarith)
  exact ⟨hfull_lb, hrank_ub, hℓ_tail, hsum_50⟩

/-- Unified Euler-product subset bound handling both `0 ≤ k^2 - 1` and `k^2 - 1 < 0`. -/
theorem prod_eulerFactor_subset_le {q N M R : ℕ} {k : ℝ} (hk : k < 0) (hq : 3 ≤ q)
    (hN1 : 1 ≤ N)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1) (hR : R = Rparam q N M)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR1 : 1 ≤ R)
    (hR_pos : 0 < ell q N R) (hdisj : (Finset.Icc 1 R : Set ℕ).PairwiseDisjoint (primeSet q N))
    (hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j)
    (hs_50 : ∀ i ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N i, (1 / (p : ℝ)) ≤ (ell q N i : ℝ) / 50)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 R) :
    ∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) ≤
      Real.exp (Real.exp (2 * (1 + |k|)) +
        max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr)) *
      Real.log (q : ℝ) ^ (k ^ 2 - 1) *
      ∏ i ∈ Finset.Icc 1 R \ S, Real.exp ((ell q N i : ℝ) / 50) := by
  subst hR
  set R : ℕ := Rparam q N M
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hq3'
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  have hlogq_pos : 0 < Real.log (q : ℝ) := zero_lt_one.trans hlogq_gt1
  have habs_km1 : |k - 1| = 1 + |k| := by
    rw [abs_of_neg (by linarith : k - 1 < 0), abs_of_neg hk]; ring
  have hquad_eq : 2 * (k - 1) + (k - 1) ^ 2 = k ^ 2 - 1 := by ring
  have hblock_le : ∀ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) ≤
      Real.exp ((k ^ 2 - 1) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ))) +
        Real.exp (2 * (1 + |k|)) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2))) := fun j hj ↦ by
    have hP_j : ∀ p ∈ primeSet q N j, p.Prime := fun _ hp ↦ prime_of_mem_primeSet hp
    have hfac : ∀ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) ≤
        Real.exp ((k ^ 2 - 1) * (1 / (p : ℝ)) +
          Real.exp (2 * (1 + |k|)) * (1 / (p : ℝ) ^ 2)) := fun p hp ↦ by
      have h1' := eulerFactor_le_exp (hP_j p hp) (k - 1) (hge2 j (hS hj))
      rw [habs_km1, hquad_eq] at h1'
      refine h1'.trans_eq ?_
      congr 1; ring
    calc ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)
        ≤ ∏ p ∈ primeSet q N j, Real.exp ((k ^ 2 - 1) * (1 / (p : ℝ)) +
            Real.exp (2 * (1 + |k|)) * (1 / (p : ℝ) ^ 2)) :=
          Finset.prod_le_prod₀ (fun p hp ↦ eulerFactor_nonneg (hP_j p hp) _ _) hfac
      _ = Real.exp (∑ p ∈ primeSet q N j, ((k ^ 2 - 1) * (1 / (p : ℝ)) +
            Real.exp (2 * (1 + |k|)) * (1 / (p : ℝ) ^ 2))) := (Real.exp_sum _ _).symm
      _ = Real.exp ((k ^ 2 - 1) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ))) +
            Real.exp (2 * (1 + |k|)) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hprod_nn : ∀ j ∈ S, 0 ≤ ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) :=
    fun j _ ↦ Finset.prod_nonneg fun p hp ↦ eulerFactor_nonneg (prime_of_mem_primeSet hp) _ _
  have hsq_le : ∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2) ≤ 1 := by
    calc ∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2)
        ≤ ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = ∑ p ∈ (Finset.Icc 1 R).biUnion (primeSet q N), (1 / (p : ℝ) ^ 2) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ 1 := sum_prime_one_div_sq_le_one fun p hp ↦ by
          rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpj⟩
          exact prime_of_mem_primeSet hpj
  have hS_lin_le : (k ^ 2 - 1) * (∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) ≤
      (k ^ 2 - 1) * Real.log (Real.log (q : ℝ)) +
        max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) +
        ∑ i ∈ Finset.Icc 1 R \ S, (ell q N i : ℝ) / 50 := by
    have hmert_le := sum_biUnion_primeSet_one_div_le hR1 hq hanti hR_pos hcut
    have hmert_ge := sum_biUnion_primeSet_one_div_ge hN1 hq hM_bound h1 hcut
    change _ ≤ ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) at hmert_ge
    have hMN_nn : 0 ≤ (10 ^ M : ℝ) / (N : ℝ) := by positivity
    have hT_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 R \ S, (ell q N i : ℝ) / 50 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    by_cases hk2 : 0 ≤ k ^ 2 - 1
    · have hS_le_full : ∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) ≤
          ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity
      have h1' : (k ^ 2 - 1) * (∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) ≤
          (k ^ 2 - 1) * (Real.log (Real.log (q : ℝ)) + mertensBlockErr) :=
        mul_le_mul_of_nonneg_left (hS_le_full.trans hmert_le) hk2
      have hmax_ge : k ^ 2 - 1 ≤ max (k ^ 2 - 1) 1 := le_max_left _ _
      have hm_nn : 0 ≤ (10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr :=
        add_nonneg hMN_nn mertensBlockErr_pos.le
      nlinarith
    · push Not at hk2
      have h1k2_pos : 0 < 1 - k ^ 2 := by linarith
      have h1k2_le1 : 1 - k ^ 2 ≤ 1 := by linarith [sq_nonneg k]
      have hmax_ge1 : 1 ≤ max (k ^ 2 - 1) 1 := le_max_right _ _
      have hsplit_sum :
          (∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) +
            (∑ i ∈ Finset.Icc 1 R \ S, ∑ p ∈ primeSet q N i, (1 / (p : ℝ))) =
          ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) :=
        (add_comm _ _).trans (Finset.sum_sdiff hS)
      have hT_sum : ∑ i ∈ Finset.Icc 1 R \ S, ∑ p ∈ primeSet q N i, (1 / (p : ℝ)) ≤
          ∑ i ∈ Finset.Icc 1 R \ S, (ell q N i : ℝ) / 50 :=
        Finset.sum_le_sum fun i hi ↦ hs_50 i (Finset.mem_sdiff.mp hi).1
      have hmul_full : (k ^ 2 - 1) * (∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) ≤
          (k ^ 2 - 1) *
            (Real.log (Real.log (q : ℝ)) - ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr)) :=
        mul_le_mul_of_nonpos_left hmert_ge hk2.le
      have hmul_T : (1 - k ^ 2) *
            (∑ i ∈ Finset.Icc 1 R \ S, ∑ p ∈ primeSet q N i, (1 / (p : ℝ))) ≤
          1 * (∑ i ∈ Finset.Icc 1 R \ S, (ell q N i : ℝ) / 50) :=
        mul_le_mul h1k2_le1 hT_sum (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          positivity) zero_le_one
      have hrew : (k ^ 2 - 1) * (∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) =
          (k ^ 2 - 1) * (∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) +
            (1 - k ^ 2) * (∑ i ∈ Finset.Icc 1 R \ S, ∑ p ∈ primeSet q N i, (1 / (p : ℝ))) := by
        rw [← hsplit_sum]; ring
      have hm_nn : 0 ≤ (10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr :=
        add_nonneg hMN_nn mertensBlockErr_pos.le
      have hdiff_err : (1 - k ^ 2) * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) ≤
          max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr) :=
        mul_le_mul_of_nonneg_right (h1k2_le1.trans hmax_ge1) hm_nn
      linarith
  have hrpow_log : Real.exp ((k ^ 2 - 1) * Real.log (Real.log (q : ℝ))) =
      Real.log (q : ℝ) ^ (k ^ 2 - 1) := by
    rw [Real.rpow_def_of_pos hlogq_pos, mul_comm]
  calc ∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)
      ≤ ∏ j ∈ S, Real.exp ((k ^ 2 - 1) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ))) +
          Real.exp (2 * (1 + |k|)) * (∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2))) :=
        Finset.prod_le_prod₀ hprod_nn hblock_le
    _ = Real.exp ((k ^ 2 - 1) * (∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) +
          Real.exp (2 * (1 + |k|)) * (∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2))) := by
        rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ Real.exp ((Real.exp (2 * (1 + |k|)) +
            max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr)) +
          (k ^ 2 - 1) * Real.log (Real.log (q : ℝ)) +
          ∑ i ∈ Finset.Icc 1 R \ S, (ell q N i : ℝ) / 50) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq_mul : Real.exp (2 * (1 + |k|)) *
              (∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ) ^ 2)) ≤
            Real.exp (2 * (1 + |k|)) :=
          mul_le_of_le_one_right (Real.exp_pos _).le hsq_le
        linarith
    _ = Real.exp (Real.exp (2 * (1 + |k|)) +
          max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr)) *
        Real.log (q : ℝ) ^ (k ^ 2 - 1) *
        ∏ i ∈ Finset.Icc 1 R \ S, Real.exp ((ell q N i : ℝ) / 50) := by
        rw [Real.exp_add, Real.exp_add, hrpow_log, Real.exp_sum]

/-- Mertens first-theorem bound on `∑ j₀ ∈ S, ∑ p ∈ primeSet q N j₀, log p / p`. -/
theorem sum_biUnion_primeSet_log_div_le {q N R : ℕ} (hq : 3 ≤ q) (hR1 : 1 ≤ R)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1)
    (hdisj : (Finset.Icc 1 R : Set ℕ).PairwiseDisjoint (primeSet q N))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 R) :
    ∑ j₀ ∈ S, ∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ) ≤ 8 * Real.log (q : ℝ) := by
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hq3'
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  have hdisj_S : (S : Set ℕ).PairwiseDisjoint (primeSet q N) := hdisj.subset hS
  have hsub_q : S.biUnion (primeSet q N) ⊆ Nat.primesLE ⌊(q : ℝ)⌋₊ := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    have hjR := hS hj
    have hp_mem_all : p ∈ (Finset.Icc 1 R).biUnion (primeSet q N) :=
      Finset.mem_biUnion.mpr ⟨j, hjR, hpj⟩
    rw [biUnion_primeSet_eq hR1 (by omega) hanti hR_pos hcut] at hp_mem_all
    have hp_below := (Finset.mem_filter.mp hp_mem_all).1
    have hp_prime := (Nat.mem_primesBelow.mp hp_below).2
    have hp_lt := (Nat.mem_primesBelow.mp hp_below).1
    have hcut_le : primeCutoff q N R ≤ (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hℓ_ge1 : (1 : ℝ) ≤ (ell q N R : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (ell q N R : ℝ) := by exact_mod_cast hR_pos
        nlinarith
      have hexp_le : (1 : ℝ) / (ell q N R : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hℓ_ge1 (by positivity)
      rw [primeCutoff_def]
      exact (Real.rpow_le_rpow_of_exponent_le hq1 hexp_le).trans_eq (Real.rpow_one _)
    have hp_le_real : (p : ℝ) ≤ primeCutoff q N R := by
      have hle : p ≤ ⌊primeCutoff q N R⌋₊ := Nat.lt_succ_iff.mp hp_lt
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (primeCutoff_nonneg q N R))
    have hp_le_q : p ≤ ⌊(q : ℝ)⌋₊ := Nat.le_floor (hp_le_real.trans hcut_le)
    rw [Nat.mem_primesLE]
    exact ⟨hp_le_q, hp_prime⟩
  have hmert := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
    (x := (q : ℝ)) (by exact_mod_cast (by omega : 2 ≤ q)))).2
  calc ∑ j₀ ∈ S, ∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)
      = ∑ p ∈ S.biUnion (primeSet q N), Real.log (p : ℝ) / (p : ℝ) :=
        (Finset.sum_biUnion hdisj_S).symm
    _ ≤ ∑ p ∈ Nat.primesLE ⌊(q : ℝ)⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun p hp _ ↦
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
            (Nat.cast_nonneg _)
    _ ≤ Real.log (q : ℝ) + 7 := by linarith
    _ ≤ 8 * Real.log (q : ℝ) := by linarith

/-- Absorption of the `q ^ (19 / 20) * (log q) ^ ((k - 1) ^ 2)` twisted-moment remainder into
`φ(q) * (log q) ^ (k ^ 2)` for `prop6ErrThreshold k ≤ q`. -/
theorem log_rpow_absorb_le {k : ℝ} (hk : k < 0) {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hq_tw : prop6ErrThreshold k ≤ (q : ℝ)) :
    twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) *
        (q : ℝ) ^ (19 / 20 : ℝ) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) ≤
      (q.totient : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hq_ge3
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  have hlogq_pos : 0 < Real.log (q : ℝ) := zero_lt_one.trans hlogq_gt1
  let m₀ : ℕ := Nat.ceil (2 * |k| + 1) + 1
  let A : ℝ := (3 / 2 : ℝ) * twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) *
    (40 * (m₀ : ℝ)) ^ m₀
  have hCtw_pos : 0 < twistedErrConst := twistedErrConst_pos_and_spec.1
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have hA_nn : 0 ≤ A := by positivity
  have hA40 : A ^ 40 ≤ (q : ℝ) := (le_max_right 3 (A ^ 40)).trans hq_tw
  have hA_le_q : A ≤ (q : ℝ) ^ (1 / 40 : ℝ) := by
    calc A = (A ^ 40) ^ (1 / 40 : ℝ) := by
          rw [← Real.rpow_natCast A 40, ← Real.rpow_mul hA_nn]
          norm_num
      _ ≤ (q : ℝ) ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (pow_nonneg hA_nn 40) hA40 (by norm_num)
  have hlog_le_rpow : Real.log (q : ℝ) ≤ (40 * (m₀ : ℝ)) * (q : ℝ) ^ (1 / (40 * (m₀ : ℝ))) := by
    have h1' : Real.log ((q : ℝ) ^ (1 / (40 * (m₀ : ℝ)))) ≤ (q : ℝ) ^ (1 / (40 * (m₀ : ℝ))) := by
      have hy_pos : 0 < (q : ℝ) ^ (1 / (40 * (m₀ : ℝ))) := Real.rpow_pos_of_pos hq_pos _
      linarith [Real.log_le_sub_one_of_pos hy_pos]
    have hlog_eq : Real.log (q : ℝ) =
        (40 * (m₀ : ℝ)) * Real.log ((q : ℝ) ^ (1 / (40 * (m₀ : ℝ)))) := by
      rw [Real.log_rpow hq_pos]
      field_simp [hm₀_pos.ne']
    rw [hlog_eq]
    exact mul_le_mul_of_nonneg_left h1' (by positivity)
  have hlog_pow_le : Real.log (q : ℝ) ^ m₀ ≤ (40 * (m₀ : ℝ)) ^ m₀ * (q : ℝ) ^ (1 / 40 : ℝ) := by
    have hpow := pow_le_pow_left₀ hlogq_pos.le hlog_le_rpow m₀
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / (40 * (m₀ : ℝ)))) m₀,
      ← Real.rpow_mul hq_pos.le] at hpow
    have hexp_eq : (1 / (40 * (m₀ : ℝ))) * (m₀ : ℝ) = 1 / 40 := by
      field_simp [hm₀_pos.ne']
    rwa [hexp_eq] at hpow
  have hexp_diff : (k - 1) ^ 2 = k ^ 2 + (2 * |k| + 1) := by
    rw [abs_of_neg hk]; ring
  have hrpow_diff : Real.log (q : ℝ) ^ ((k - 1) ^ 2) ≤
      Real.log (q : ℝ) ^ (k ^ 2) * Real.log (q : ℝ) ^ m₀ := by
    rw [hexp_diff, Real.rpow_add hlogq_pos, ← Real.rpow_natCast (Real.log (q : ℝ)) m₀]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlogq_pos.le _)
    refine Real.rpow_le_rpow_of_exponent_le hlogq_gt1.le ?_
    have h1' := Nat.le_ceil (2 * |k| + 1)
    have h2' : (Nat.ceil (2 * |k| + 1) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (Nat.le_succ _)
    linarith
  have hcoeff_le : twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) *
      Real.log (q : ℝ) ^ m₀ ≤ (2 / 3 : ℝ) * (q : ℝ) ^ (1 / 20 : ℝ) := by
    calc twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ m₀
        ≤ twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) *
            ((40 * (m₀ : ℝ)) ^ m₀ * (q : ℝ) ^ (1 / 40 : ℝ)) := by gcongr
      _ = (2 / 3 : ℝ) * A * (q : ℝ) ^ (1 / 40 : ℝ) := by dsimp [A]; ring
      _ ≤ (2 / 3 : ℝ) * (q : ℝ) ^ (1 / 40 : ℝ) * (q : ℝ) ^ (1 / 40 : ℝ) := by gcongr
      _ = (2 / 3 : ℝ) * ((q : ℝ) ^ (1 / 40 : ℝ) * (q : ℝ) ^ (1 / 40 : ℝ)) := by ring
      _ = (2 / 3 : ℝ) * (q : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_add hq_pos]; norm_num
  have htot_ge : (2 / 3 : ℝ) * (q : ℝ) ≤ (q.totient : ℝ) := by
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    linarith
  have hq_split : (q : ℝ) ^ (19 / 20 : ℝ) * (q : ℝ) ^ (1 / 20 : ℝ) = (q : ℝ) := by
    rw [← Real.rpow_add hq_pos]; norm_num
  calc twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) *
          (q : ℝ) ^ (19 / 20 : ℝ) * Real.log (q : ℝ) ^ ((k - 1) ^ 2)
      ≤ twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) *
          (q : ℝ) ^ (19 / 20 : ℝ) * (Real.log (q : ℝ) ^ (k ^ 2) * Real.log (q : ℝ) ^ m₀) := by
        gcongr
    _ = (twistedErrConst * Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ m₀) *
          (q : ℝ) ^ (19 / 20 : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by ring
    _ ≤ ((2 / 3 : ℝ) * (q : ℝ) ^ (1 / 20 : ℝ)) *
          (q : ℝ) ^ (19 / 20 : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by gcongr
    _ = ((2 / 3 : ℝ) * ((q : ℝ) ^ (19 / 20 : ℝ) * (q : ℝ) ^ (1 / 20 : ℝ))) *
          Real.log (q : ℝ) ^ (k ^ 2) := by ring
    _ = ((2 / 3 : ℝ) * (q : ℝ)) * Real.log (q : ℝ) ^ (k ^ 2) := by rw [hq_split]
    _ ≤ (q.totient : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by gcongr

/-- On `powerSupport (primeSet q N j₀) (3 * ell q N j₀)`, every element and GCD has logarithm
bounded by `3 * Real.log q`. -/
theorem powerSupport_log_le {q N R j₀ n₁ n₂ : ℕ} (hq : 1 ≤ q)
    (hanti : ∀ i ∈ Finset.Ico 1 R, ell q N (i + 1) ≤ ell q N i) (hR_pos : 0 < ell q N R)
    (hcut : 2 ≤ primeCutoff q N 1) (hj₀ : j₀ ∈ Finset.Icc 1 R)
    (hn1 : n₁ ∈ powerSupport (primeSet q N j₀) (3 * ell q N j₀)) :
    Real.log (n₁.gcd n₂ : ℝ) ≤ 3 * Real.log (q : ℝ) ∧ Real.log (n₁ : ℝ) ≤ 3 * Real.log (q : ℝ) := by
  have hn1_pos : (0 : ℝ) < (n₁ : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers
      (mem_powerSupport.mp hn1).1))
  have hgcd_pos : (0 : ℝ) < (n₁.gcd n₂ : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left n₂ (Nat.pos_of_ne_zero
      (Nat.ne_zero_of_mem_factoredNumbers (mem_powerSupport.mp hn1).1)))
  have hmono := primeCutoff_monoOn hq hanti hR_pos
  have hcut_j0 : 1 ≤ primeCutoff q N j₀ := by
    have hR1 : 1 ≤ R := (Finset.mem_Icc.mp hj₀).1.trans (Finset.mem_Icc.mp hj₀).2
    have := hcut.trans (hmono (Finset.mem_Icc.mpr ⟨by omega, hR1⟩) hj₀
      (Finset.mem_Icc.mp hj₀).1)
    linarith
  have hn1_block : n₁ ∈ blockSupport (primeSet q N j₀) (3 * ell q N j₀) :=
    powerSupport_subset_blockSupport le_rfl hn1
  have hn1_le_sup : (n₁ : ℝ) ≤ ((max 1 ((blockSupport (primeSet q N j₀)
      (3 * ell q N j₀)).sup id) : ℕ) : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := id) hn1_block).trans (le_max_right 1 _)
  have hpow_le := hn1_le_sup.trans (blockSupport_sup_le_primeCutoff_pow hcut_j0 (3 * ell q N j₀))
  have hcut_pow : primeCutoff q N j₀ ^ (3 * ell q N j₀) ≤ (q : ℝ) ^ 3 := by
    have hj0_pos : (0 : ℝ) < (ell q N j₀ : ℝ) := by
      exact_mod_cast ell_pos_of_pos_top (Finset.mem_Icc.mp hj₀).1
        (Finset.mem_Icc.mp hj₀).2 hR_pos
    have hj0_ge1 : (1 : ℝ) ≤ (ell q N j₀ : ℝ) := by
      exact_mod_cast ell_pos_of_pos_top (Finset.mem_Icc.mp hj₀).1
        (Finset.mem_Icc.mp hj₀).2 hR_pos
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [primeCutoff_def, ← Real.rpow_natCast _ (3 * ell q N j₀), ← Real.rpow_mul (by positivity)]
    have hexp_le : (1 : ℝ) / (ell q N j₀ : ℝ) ^ 2 * ((3 * ell q N j₀ : ℕ) : ℝ) ≤ (3 : ℝ) := by
      push_cast
      have h1' : (1 : ℝ) / (ell q N j₀ : ℝ) ^ 2 * (3 * (ell q N j₀ : ℝ)) =
          3 / (ell q N j₀ : ℝ) := by field_simp [hj0_pos.ne']
      rw [h1']
      exact div_le_self (by norm_num) hj0_ge1
    exact (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le).trans_eq (Real.rpow_natCast _ 3)
  have hn1_le_q3 : (n₁ : ℝ) ≤ (q : ℝ) ^ 3 := hpow_le.trans hcut_pow
  have hlog_n1 : Real.log (n₁ : ℝ) ≤ 3 * Real.log (q : ℝ) := by
    calc Real.log (n₁ : ℝ) ≤ Real.log ((q : ℝ) ^ 3) := Real.log_le_log hn1_pos hn1_le_q3
      _ = 3 * Real.log (q : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlog_gcd : Real.log (n₁.gcd n₂ : ℝ) ≤ Real.log (n₁ : ℝ) :=
    Real.log_le_log hgcd_pos (by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero
        (Nat.ne_zero_of_mem_factoredNumbers (mem_powerSupport.mp hn1).1))
        (Nat.gcd_dvd_left n₁ n₂))
  exact ⟨hlog_gcd.trans hlog_n1, hlog_n1⟩

/-- Given `N ≥ 1`, `M`, `q.Prime`, and `⌈exp (max (exp (10^M)) (((8*N+2)^2 * 2)^2))⌉ + 3 ≤ q`,
the first block length satisfies `10^M < ell q N 1` and the first prime cutoff satisfies
`2 ≤ primeCutoff q N 1`. -/
lemma ell_one_and_primeCutoff_of_large_q {N M q : ℕ} (hN1 : 1 ≤ N) (hq : q.Prime)
    (hq_exp_ge : Nat.ceil (Real.exp (max (Real.exp (10 ^ M : ℝ))
      (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2))) + 3 ≤ q) :
    10 ^ M < ell q N 1 ∧ 2 ≤ primeCutoff q N 1 := by
  set B : ℝ := max (Real.exp (10 ^ M : ℝ)) (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2)
  have hq_exp : Real.exp B < (q : ℝ) := by
    have hlt : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have hq0 : (⌈Real.exp B⌉₊ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp B⌉₊ < q)
    linarith
  have hu_gt : B < Real.log (q : ℝ) := by
    rw [← Real.log_exp B]; exact Real.log_lt_log (Real.exp_pos B) hq_exp
  have hu_exp : Real.exp (10 ^ M : ℝ) < Real.log (q : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hu_gt
  have hu_pos : 0 < Real.log (q : ℝ) := lt_trans (Real.exp_pos _) hu_exp
  have hloglog : (10 ^ M : ℝ) < Real.log (Real.log (q : ℝ)) := by
    rw [← Real.log_exp (10 ^ M : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hu_exp
  have h1 : 10 ^ M < ell q N 1 := by
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h10_pos : (0 : ℝ) < (10 ^ M : ℝ) := by positivity
    have h10_lt : (10 ^ M : ℝ) < (N : ℝ) * Real.log (Real.log (q : ℝ)) := by
      have hmul : 1 * (10 ^ M : ℝ) < (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
        mul_lt_mul' hN_real hloglog h10_pos.le (by positivity)
      linarith
    have hceil : (N : ℝ) * Real.log (Real.log (q : ℝ)) ≤
        (⌈(N : ℝ) * Real.log (Real.log (q : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((10 ^ M : ℕ) : ℝ) < (ell q N 1 : ℝ) := by
      rw [ell_one]; push_cast; linarith
    exact_mod_cast hcast
  have hcut : 2 ≤ primeCutoff q N 1 := by
    have hu_ge1 : 1 ≤ Real.log (q : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp (10 ^ M : ℝ) := Real.one_le_exp (by positivity)
      linarith
    have hlog2_le : (ell q N 1 : ℝ) ^ 2 * Real.log 2 ≤ Real.log (q : ℝ) := by
      have hlog_u : Real.log (Real.log (q : ℝ)) <
          4 * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
        set y := Real.sqrt (Real.sqrt (Real.log (q : ℝ)))
        have hy : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
        have hy4 : y ^ 4 = Real.log (q : ℝ) := by
          calc y ^ 4 = (Real.sqrt (Real.sqrt (Real.log (q : ℝ))) ^ 2) ^ 2 := by ring
            _ = Real.sqrt (Real.log (q : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
            _ = Real.log (q : ℝ) := Real.sq_sqrt hu_pos.le
        have hlog : Real.log (Real.log (q : ℝ)) = 4 * Real.log y := by
          rw [← hy4, Real.log_pow]; norm_num
        linarith [Real.log_le_sub_one_of_pos hy]
      have harg_nn : 0 ≤ (N : ℝ) * Real.log (Real.log (q : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hu_ge1)
      have hell1_lt : (ell q N 1 : ℝ) <
          (8 * (N : ℝ) + 2) * Real.sqrt (Real.sqrt (Real.log (q : ℝ))) := by
        rw [ell_one]; push_cast
        have hceil_lt := Nat.ceil_lt_add_one harg_nn
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity,
          show (1 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.log (q : ℝ))) from
            Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu_ge1)]
      have hell1_sq : (ell q N 1 : ℝ) ^ 2 <
          (8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ)) := by
        have hsq' := pow_lt_pow_left₀ hell1_lt (Nat.cast_nonneg (ell q N 1)) (by norm_num : 2 ≠ 0)
        rwa [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at hsq'
      have hu_sq_bound : ((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2 < Real.log (q : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hu_gt
      have hsqrt_bound : (8 * (N : ℝ) + 2) ^ 2 * 2 ≤ Real.sqrt (Real.log (q : ℝ)) :=
        Real.le_sqrt_of_sq_le hu_sq_bound.le
      have hlog2_lt2 : Real.log 2 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq' : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
        rw [← Real.exp_nat_mul] at hsq'
        norm_num at hsq'
        linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (ell q N 1 : ℝ) ^ 2 * Real.log 2
          ≤ ((8 * (N : ℝ) + 2) ^ 2 * Real.sqrt (Real.log (q : ℝ))) * 2 :=
            mul_le_mul hell1_sq.le hlog2_lt2.le (Real.log_nonneg one_le_two) (by positivity)
        _ = ((8 * (N : ℝ) + 2) ^ 2 * 2) * Real.sqrt (Real.log (q : ℝ)) := by ring
        _ ≤ Real.sqrt (Real.log (q : ℝ)) * Real.sqrt (Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_bound (Real.sqrt_nonneg _)
        _ = Real.log (q : ℝ) := Real.mul_self_sqrt hu_pos.le
    have hell1_pos : 0 < (ell q N 1 : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h1
    have hdiv : Real.log 2 ≤ Real.log (q : ℝ) / (ell q N 1 : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hell1_pos)).mpr (by linarith)
    have hcut_pos : 0 < primeCutoff q N 1 :=
      Real.rpow_pos_of_pos (by exact_mod_cast hq.pos) _
    rw [← Real.log_le_log_iff (by norm_num) hcut_pos, primeCutoff_def,
      Real.log_rpow (by exact_mod_cast hq.pos)]
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  exact ⟨h1, hcut⟩

end Papers.arxiv_2412_02080
