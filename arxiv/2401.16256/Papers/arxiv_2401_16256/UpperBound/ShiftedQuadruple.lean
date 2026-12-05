module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16256.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.ArithmeticFunction.VaughanWooleyFactor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Reciprocal-Phase Uncoupling and Quadruple Divisor Bounds (`arXiv:2401.16256`, Section 3.1)

Deterministic off-diagonal pair uncoupling and Vaughan--Wooley fixed-divisor quadruple bounds used
in the proof of Lemma 3 of Seth Hardy's *Bounds for exponential sums with
random multiplicative coefficients* (`arXiv:2401.16256`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_16256.dyadicPairCoeff`, `Papers.arxiv_2401_16256.dyadicOffDiagSum`,
  `Papers.arxiv_2401_16256.dyadicOffDiagSum_eq_sum_pairCoeff`,
  `Papers.arxiv_2401_16256.norm_dyadicPairCoeff_le`: off-diagonal dyadic sum decomposition and
  uncoupled Ramanujan/reciprocal-phase bound.
- `Papers.arxiv_2401_16256.dyadicFixedDivisorQuadSum_le`: Vaughan--Wooley bound for
  multiplicative off-diagonal quadruples with prescribed difference divisors $(d_1, d_2)$.

## Source correspondence

`main.tex` (`arXiv:2401.16256`), `main.tex:375-425`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2401_16256

/-! ### 1. Deterministic off-diagonal pair coefficient and uncoupled $(r, k)$ bound -/

/-- Deterministic exponential-sum coefficient for an off-diagonal pair on $[M, R_1]$. -/
noncomputable def dyadicPairCoeff (N q j M R₁ m₁ m₂ : ℕ) : ℂ :=
  (∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
    CircleMethod.stdExp ((b : ℝ) * (((m₁ : ℤ) - m₂ : ℤ) : ℝ) / (q : ℝ))) *
  ∑ r ∈ Finset.Icc (max M (max m₁ m₂)) R₁,
    CircleMethod.stdExp (((j : ℝ) * (((m₁ : ℤ) - m₂ : ℤ) : ℝ)) / (4 * Real.pi * ((r : ℝ) + 1))) *
      ∑ k ∈ variationKRange N r (j : ℤ), CircleMethod.stdExp
        ((k : ℝ) * ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))

theorem dyadicPairCoeff_def (N q j M R₁ m₁ m₂ : ℕ) :
    dyadicPairCoeff N q j M R₁ m₁ m₂ =
      (∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        CircleMethod.stdExp ((b : ℝ) * (((m₁ : ℤ) - m₂ : ℤ) : ℝ) / (q : ℝ))) *
      ∑ r ∈ Finset.Icc (max M (max m₁ m₂)) R₁,
        CircleMethod.stdExp (((j : ℝ) * (((m₁ : ℤ) - m₂ : ℤ) : ℝ)) /
          (4 * Real.pi * ((r : ℝ) + 1))) *
          ∑ k ∈ variationKRange N r (j : ℤ), CircleMethod.stdExp
            ((k : ℝ) * ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ)))) := by
  rfl

/-- Off-diagonal shifted exponential sum over $r \in [M, R_1]$ at modulus $q$ and shift $j$. -/
noncomputable def dyadicOffDiagSum {Ω : Type*} (f : ℕ → Ω → ℂ) (N q j M R₁ : ℕ) (ω : Ω) : ℂ :=
  ∑ r ∈ Finset.Icc M R₁, ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
    ∑ k ∈ variationKRange N r (j : ℤ), ∑ m₁ ∈ Finset.Icc 1 r,
      ∑ m₂ ∈ (Finset.Icc 1 r).filter (· ≠ m₁),
        f m₁ ω * starRingEnd ℂ (f m₂ ω) * CircleMethod.stdExp ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) *
          ((b : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
            (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))

theorem dyadicOffDiagSum_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N q j M R₁ : ℕ) (ω : Ω) :
    dyadicOffDiagSum f N q j M R₁ ω =
      ∑ r ∈ Finset.Icc M R₁, ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∑ k ∈ variationKRange N r (j : ℤ), ∑ m₁ ∈ Finset.Icc 1 r,
          ∑ m₂ ∈ (Finset.Icc 1 r).filter (· ≠ m₁),
            f m₁ ω * starRingEnd ℂ (f m₂ ω) * CircleMethod.stdExp ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) *
              ((b : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
                (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ)))) := by rfl

/-- Summation interchange expressing `dyadicOffDiagSum` in terms of `dyadicPairCoeff`. -/
theorem dyadicOffDiagSum_eq_sum_pairCoeff {Ω : Type*} (g : ℕ → Ω → ℂ)
    (N q j M R₁ : ℕ) (ω : Ω) :
    dyadicOffDiagSum g N q j M R₁ ω =
      ∑ m₁ ∈ Finset.Icc 1 R₁, ∑ m₂ ∈ (Finset.Icc 1 R₁).filter (· ≠ m₁),
        dyadicPairCoeff N q j M R₁ m₁ m₂ * (g m₁ ω * starRingEnd ℂ (g m₂ ω)) := by
  let B_cop := (Finset.Icc 1 q).filter (Nat.Coprime · q)
  let e_b (b m₁ m₂ : ℕ) : ℂ := CircleMethod.stdExp ((b : ℝ) * (((m₁ : ℤ) - m₂ : ℤ) : ℝ) / (q : ℝ))
  let e_rk (r m₁ m₂ : ℕ) : ℂ :=
    CircleMethod.stdExp (((j : ℝ) * (((m₁ : ℤ) - m₂ : ℤ) : ℝ)) / (4 * Real.pi * ((r : ℝ) + 1))) *
      ∑ k ∈ variationKRange N r (j : ℤ), CircleMethod.stdExp
        ((k : ℝ) * ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))
  let T (r m₁ m₂ : ℕ) : ℂ :=
    (∑ b ∈ B_cop, e_b b m₁ m₂) * e_rk r m₁ m₂ * (g m₁ ω * starRingEnd ℂ (g m₂ ω))
  have hr_eq : ∀ r ∈ Finset.Icc M R₁,
      (∑ b ∈ B_cop, ∑ k ∈ variationKRange N r (j : ℤ), ∑ m₁ ∈ Finset.Icc 1 r,
        ∑ m₂ ∈ (Finset.Icc 1 r).filter (· ≠ m₁),
          g m₁ ω * starRingEnd ℂ (g m₂ ω) * CircleMethod.stdExp ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) *
            ((b : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
              (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))) =
      ∑ m₁ ∈ Finset.Icc 1 R₁, ∑ m₂ ∈ (Finset.Icc 1 R₁).filter (· ≠ m₁),
        if m₁ ≤ r ∧ m₂ ≤ r then T r m₁ m₂ else 0 := fun r hr ↦ by
    have hrR : r ≤ R₁ := (Finset.mem_Icc.mp hr).2
    have h1 : ∀ b ∈ B_cop,
        (∑ k ∈ variationKRange N r (j : ℤ), ∑ m₁ ∈ Finset.Icc 1 r,
          ∑ m₂ ∈ (Finset.Icc 1 r).filter (· ≠ m₁),
            g m₁ ω * starRingEnd ℂ (g m₂ ω) * CircleMethod.stdExp ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) *
              ((b : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
                (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))) =
        ∑ m₁ ∈ Finset.Icc 1 r, ∑ m₂ ∈ (Finset.Icc 1 r).filter (· ≠ m₁),
          e_b b m₁ m₂ * (e_rk r m₁ m₂ * (g m₁ ω * starRingEnd ℂ (g m₂ ω))) := fun b _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      dsimp [e_b, e_rk]; rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      set d : ℝ := (((m₁ : ℤ) - m₂ : ℤ) : ℝ)
      rw [show d * ((b : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
            (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))) =
          ((b : ℝ) * d / (q : ℝ)) + ((((j : ℝ) * d) / (4 * Real.pi * ((r : ℝ) + 1))) +
            ((k : ℝ) * (d / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))) by ring,
        CircleMethod.stdExp_add, CircleMethod.stdExp_add]
      ring
    have hIcc1 : Finset.Icc 1 r = (Finset.Icc 1 R₁).filter (· ≤ r) := by
      ext m₁; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, hIcc1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    by_cases hm₁ : m₁ ≤ r
    · simp only [hm₁, true_and, ↓reduceIte]; rw [Finset.sum_comm]
      have hIcc2 : ((Finset.Icc 1 R₁).filter (· ≤ r)).filter (· ≠ m₁) =
          ((Finset.Icc 1 R₁).filter (· ≠ m₁)).filter (· ≤ r) := by
        ext m₂; simp only [Finset.mem_filter]; tauto
      rw [hIcc2, Finset.sum_filter]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      split_ifs <;> [ (dsimp [T]; rw [← Finset.sum_mul, ← mul_assoc]); rfl ]
    · simp only [hm₁, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [dyadicOffDiagSum, Finset.sum_congr rfl hr_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  have hdom : (Finset.Icc M R₁).filter (fun r ↦ m₁ ≤ r ∧ m₂ ≤ r) =
      Finset.Icc (max M (max m₁ m₂)) R₁ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hdom]; dsimp [T, e_b, e_rk]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← dyadicPairCoeff_def]

private noncomputable def vdcWeight (M : ℕ) (θ : ℝ) : ℝ :=
  |θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ)

private lemma two_mul_sqrt_le_vdcWeight {M : ℕ} (hM : 1 ≤ M) {θ : ℝ} (hθ : θ ≠ 0) :
    2 * Real.sqrt (M : ℝ) ≤ vdcWeight M θ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  have hsM := Real.sqrt_pos.mpr hM_pos; have hsθ := Real.sqrt_pos.mpr hθ_pos
  rw [vdcWeight, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    show (M : ℝ) ^ (3 / 2 : ℝ) = (M : ℝ) * Real.sqrt M by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hM_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]]
  have hcomb : Real.sqrt |θ| / Real.sqrt M + (M : ℝ) * Real.sqrt M / Real.sqrt |θ| -
      2 * Real.sqrt M = (Real.sqrt |θ| - M) ^ 2 / (Real.sqrt M * Real.sqrt |θ|) := by
    field_simp [hsM.ne', hsθ.ne']; nlinarith [Real.sq_sqrt hθ_pos.le, Real.sq_sqrt hM_pos.le]
  linarith [div_nonneg (sq_nonneg (Real.sqrt |θ| - M)) (mul_pos hsM hsθ).le]

private lemma norm_sum_Icc_stdExp_div_add_one_sub {M M' R'' : ℕ}
    (hM : 1 ≤ M) (hM1 : M ≤ M') (hR : R'' ≤ 2 * M) {θ : ℝ} (hθ : θ ≠ 0) :
    ‖∑ r ∈ Finset.Icc M' R'', CircleMethod.stdExp ((θ / (4 * Real.pi)) / ((r : ℝ) + 1))‖ ≤
      4840 * vdcWeight M θ := by
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  have hφ_ne : θ / (4 * Real.pi) ≠ 0 := div_ne_zero hθ (by positivity)
  by_cases hle : M' ≤ R''
  · have hraw : ‖∑ r ∈ Finset.Icc M' R'',
        CircleMethod.stdExp ((θ / (4 * Real.pi)) / ((r : ℝ) + 1))‖ ≤
        1210 * vdcWeight M (θ / (4 * Real.pi)) := by
      rcases eq_or_lt_of_le hR with rfl | hlt
      · refine (exponential_sum_result_two hM hM1 hle hφ_ne).trans ?_
        dsimp only [vdcWeight]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      · have hsplit : Finset.Icc M' (2 * M) =
            Finset.Icc M' R'' ∪ Finset.Icc (R'' + 1) (2 * M) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc M' R'') (Finset.Icc (R'' + 1) (2 * M)) := by
          rw [Finset.disjoint_left]; intro r hr1 hr2; rw [Finset.mem_Icc] at hr1 hr2; omega
        have hsum := Finset.sum_union hdisj
          (f := fun r : ℕ ↦ CircleMethod.stdExp ((θ / (4 * Real.pi)) / ((r : ℝ) + 1)))
        rw [← hsplit] at hsum; rw [eq_sub_of_add_eq hsum.symm]
        exact (norm_sub_le _ _).trans ((add_le_add
          (exponential_sum_result_two hM hM1 (hle.trans hlt.le) hφ_ne)
          (exponential_sum_result_two (M' := R'' + 1) hM (by omega) (by omega) hφ_ne)).trans_eq
          (by dsimp [vdcWeight]; ring))
    have hscale : vdcWeight M (θ / (4 * Real.pi)) ≤ 4 * vdcWeight M θ := by
      dsimp only [vdcWeight]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
        Real.div_rpow hθ_pos.le (by positivity)]
      have h4pi_ge1 : 1 ≤ (4 * Real.pi) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
      have h4pi_le4 : (4 * Real.pi) ^ (1 / 2 : ℝ) ≤ 4 :=
        (Real.rpow_le_rpow (by positivity) (by linarith [Real.pi_lt_four] : 4 * Real.pi ≤ 16)
          (by norm_num)).trans_eq <| by
          rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
      have ht1 : (|θ| ^ (1 / 2 : ℝ) / (4 * Real.pi) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ) ≤
          4 * (|θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) :=
        (div_le_div_of_nonneg_right (div_le_self (by positivity) h4pi_ge1) (by positivity)).trans
          (by linarith [show (0 : ℝ) ≤ |θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) by positivity])
      have ht2 : (M : ℝ) ^ (3 / 2 : ℝ) / (|θ| ^ (1 / 2 : ℝ) / (4 * Real.pi) ^ (1 / 2 : ℝ)) ≤
          4 * ((M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ)) := by
        rw [div_div_eq_mul_div, mul_comm ((M : ℝ) ^ (3 / 2 : ℝ)), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right h4pi_le4 (by positivity)
      linarith
    exact hraw.trans ((mul_le_mul_of_nonneg_left hscale (by norm_num)).trans_eq (by ring))
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty, norm_zero]
    linarith [two_mul_sqrt_le_vdcWeight hM hθ, Real.sqrt_nonneg (M : ℝ)]

private lemma norm_sum_Icc_stdExp_div_sub {M M' R'' : ℕ}
    (hM : 1 ≤ M) (hM1 : M ≤ M') (hR : R'' ≤ 2 * M) {θ : ℝ} (hθ : θ ≠ 0) :
    ‖∑ r ∈ Finset.Icc M' R'', CircleMethod.stdExp ((θ / (4 * Real.pi)) / (r : ℝ))‖ ≤
      4841 * vdcWeight M θ := by
  have hw_ge2 : 2 ≤ vdcWeight M θ := by
    have : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hM)
    linarith [two_mul_sqrt_le_vdcWeight hM hθ]
  have hshift : ∀ A : ℕ, M + 1 ≤ A →
      ‖∑ r ∈ Finset.Icc A R'', CircleMethod.stdExp ((θ / (4 * Real.pi)) / (r : ℝ))‖ ≤
        4840 * vdcWeight M θ := fun A hA ↦ by
    by_cases hAR : A ≤ R''
    · rw [show ∑ r ∈ Finset.Icc A R'', CircleMethod.stdExp ((θ / (4 * Real.pi)) / (r : ℝ)) =
          ∑ n ∈ Finset.Icc (A - 1) (R'' - 1),
            CircleMethod.stdExp ((θ / (4 * Real.pi)) / ((n : ℝ) + 1)) from
        Finset.sum_bij (fun r _ ↦ r - 1) (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
          (fun n hn ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hn; omega,
            by rw [Finset.mem_Icc] at hn; omega⟩, by omega⟩)
          fun r hr ↦ by
            rw [Finset.mem_Icc] at hr
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_add_cancel]]
      exact norm_sum_Icc_stdExp_div_add_one_sub hM (by omega) (by omega) hθ
    · rw [Finset.Icc_eq_empty hAR, Finset.sum_empty, norm_zero]; linarith
  rcases eq_or_lt_of_le hM1 with rfl | hM_lt
  · by_cases hMR : M ≤ R''
    · have hins : Finset.Icc M R'' = insert M (Finset.Icc (M + 1) R'') := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have htri := (norm_add_le (CircleMethod.stdExp ((θ / (4 * Real.pi)) / (M : ℝ)))
        (∑ r ∈ Finset.Icc (M + 1) R'', CircleMethod.stdExp ((θ / (4 * Real.pi)) / (r : ℝ)))).trans
        (add_le_add (CircleMethod.norm_stdExp _).le (hshift (M + 1) le_rfl))
      linarith
    · rw [Finset.Icc_eq_empty hMR, Finset.sum_empty, norm_zero]; linarith
  · exact (hshift M' hM_lt).trans (by linarith)

private lemma sum_Icc_mul_eq_abel {M' : ℕ} (k : ℕ) (B a : ℕ → ℂ) :
    ∑ r ∈ Finset.Icc M' (M' + k), B r * a r =
      B (M' + k) * (∑ n ∈ Finset.Icc M' (M' + k), a n) +
        ∑ r ∈ Finset.Ico M' (M' + k), (B r - B (r + 1)) * ∑ n ∈ Finset.Icc M' r, a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M' + (k + 1) = (M' + k) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Icc_succ_top (by omega : M' ≤ (M' + k) + 1)]
    ring

private lemma distInt_eq_abs_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    Real.distInt x = |x| := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  have hle : Real.distInt x ≤ |x| := by simpa using Real.distInt_le_abs_sub_int x 0
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    have htri : |(m : ℝ)| ≤ |x - (m : ℝ)| + |x| :=
      (le_of_eq (by ring_nf : |(m : ℝ)| = |((m : ℝ) - x) + x|)).trans
        ((abs_add_le _ _).trans_eq (by rw [abs_sub_comm]))
    linarith [hm ▸ hle]
  subst hm0; simpa using hm

private noncomputable def rkExpSum (N j M' R'' : ℕ) (d : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc M' R'',
    CircleMethod.stdExp (((j : ℝ) * (d : ℝ)) / (4 * Real.pi * ((r : ℝ) + 1))) *
      ∑ k ∈ variationKRange N r (j : ℤ),
        CircleMethod.stdExp ((k : ℝ) * ((d : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))

private lemma sum_variationKRange_eq_range_pow (N r j : ℕ) (β : ℝ) :
    ∑ k ∈ variationKRange N r (j : ℤ), CircleMethod.stdExp ((k : ℝ) * β) =
      ∑ k ∈ Finset.range (⌊(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌋₊ + 1),
        CircleMethod.stdExp β ^ k := by
  set X : ℝ := (j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))
  rw [variationKRange_of_nonneg N r (by omega), Int.cast_natCast,
    ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ X)]
  symm
  exact Finset.sum_bij (fun k _ ↦ (k : ℤ))
    (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      Int.toNat_of_nonneg (Finset.mem_Icc.mp hk).1⟩)
    fun k _ ↦ by rw [Int.cast_natCast, CircleMethod.stdExp_nat_mul]

private lemma norm_rkExpSum_le_caseA {N M M' R'' j : ℕ} {d : ℤ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hMN : (M : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ))
    (hM1 : M ≤ M') (hMR : M' ≤ R'') (hR : R'' ≤ 2 * M) (hj : 1 ≤ j) (hd : d ≠ 0) :
    ‖rkExpSum N j M' R'' d‖ ≤
      9680 * (N : ℝ) ^ (2 / 5 : ℝ) * ((j : ℝ) / (M : ℝ) ^ 2) *
        vdcWeight M ((j : ℝ) * (d : ℝ)) := by
  set θ₁ : ℝ := (j : ℝ) * (d : ℝ)
  have hθ₁ : θ₁ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr hd)
  set β : ℝ := (d : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))
  let K (r : ℕ) : ℕ := ⌊(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌋₊
  let B (r : ℕ) : ℂ := ∑ k ∈ range (K r + 1), CircleMethod.stdExp β ^ k
  let a (r : ℕ) : ℂ := CircleMethod.stdExp ((θ₁ / (4 * Real.pi)) / ((r : ℝ) + 1))
  have hrk_eq : rkExpSum N j M' R'' d = ∑ r ∈ Icc M' R'', B r * a r := by
    rw [rkExpSum]; refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_variationKRange_eq_range_pow, mul_comm (B r)]; congr 1; dsimp [a, θ₁]; rw [div_div]
  have hK_anti (r : ℕ) (hr : 1 ≤ r) : K (r + 1) ≤ K r :=
    Nat.floor_mono <| div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by have : (0 : ℝ) < r := Nat.cast_pos.mpr hr; push_cast; nlinarith)
  have hB_norm (r : ℕ) : ‖B r‖ ≤ (K r : ℝ) + 1 := (norm_sum_le _ _).trans_eq (by simp [norm_pow])
  have hB_diff (r : ℕ) (hr : 1 ≤ r) : ‖B r - B (r + 1)‖ ≤ (K r : ℝ) - (K (r + 1) : ℝ) := by
    rw [sub_eq_of_eq_add' (sum_range_add_sum_Ico _ (Nat.add_le_add_right (hK_anti r hr) 1)).symm]
    exact (norm_sum_le _ _).trans_eq
      (by simp [norm_pow, Nat.add_sub_add_right, Nat.cast_sub (hK_anti r hr)])
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le hMR
  rw [hrk_eq, hk_eq, sum_Icc_mul_eq_abel k B a]
  have hS_bound : ∀ r ∈ Icc M' (M' + k), ‖∑ n ∈ Icc M' r, a n‖ ≤ 4840 * vdcWeight M θ₁ :=
    fun r hr ↦ norm_sum_Icc_stdExp_div_add_one_sub hM hM1 ((mem_Icc.mp hr).2.trans (hk_eq ▸ hR)) hθ₁
  have hw_nn : 0 ≤ 4840 * vdcWeight M θ₁ := mul_nonneg (by norm_num)
    ((by positivity : (0 : ℝ) ≤ 2 * Real.sqrt M).trans (two_mul_sqrt_le_vdcWeight hM hθ₁))
  have htel : (K (M' + k) : ℝ) + 1 + ∑ r ∈ Ico M' (M' + k), ((K r : ℝ) - K (r + 1)) = K M' + 1 := by
    have hsub (m : ℕ) : ∑ r ∈ Ico M' (M' + m), ((K r : ℝ) - K (r + 1)) = K M' - K (M' + m) := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show M' + (m + 1) = (M' + m) + 1 by omega, sum_Ico_succ_top (by omega), ihm]; ring
    rw [hsub k]; ring
  have hKM'_le : (K M' : ℝ) + 1 ≤ 2 * ((N : ℝ) ^ (2 / 5 : ℝ) * ((j : ℝ) / (M : ℝ) ^ 2)) := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hM_le_M' : (M : ℝ) ≤ M' := mod_cast hM1
    have hKM' : (K M' : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) * ((j : ℝ) / (M : ℝ) ^ 2) :=
      (Nat.floor_le (by positivity)).trans ((div_le_div_of_nonneg_left (c := (M : ℝ) ^ 2)
        (by positivity) (by positivity) (by nlinarith)).trans_eq (by ring))
    have hM2 : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
      rw [sq]; exact (mul_le_mul hMN hMN hM_pos.le (by positivity)).trans_eq
        (by rw [← Real.rpow_add (Nat.cast_pos.mpr hN)]; norm_num)
    have h1_le : 1 ≤ (N : ℝ) ^ (2 / 5 : ℝ) * ((j : ℝ) / (M : ℝ) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
      nlinarith [show (1 : ℝ) ≤ j from mod_cast hj,
        show (0 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) by positivity]
    linarith
  have hstep1 : ‖B (M' + k) * (∑ n ∈ Icc M' (M' + k), a n) +
      ∑ r ∈ Ico M' (M' + k), (B r - B (r + 1)) * ∑ n ∈ Icc M' r, a n‖ ≤
      ((K (M' + k) : ℝ) + 1) * (4840 * vdcWeight M θ₁) +
        ∑ r ∈ Ico M' (M' + k), ((K r : ℝ) - K (r + 1)) * (4840 * vdcWeight M θ₁) :=
    ((norm_add_le _ _).trans (add_le_add (le_of_eq (norm_mul _ _))
      ((norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _))))).trans
      (add_le_add (mul_le_mul (hB_norm _) (hS_bound _ (mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (norm_nonneg _) (by positivity)) (sum_le_sum fun r hr ↦ by
          rw [mem_Ico] at hr
          exact mul_le_mul (hB_diff r (by omega)) (hS_bound r (mem_Icc.mpr ⟨hr.1, hr.2.le⟩))
            (norm_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (hK_anti r (by omega))))))
  rw [← sum_mul, ← add_mul, htel] at hstep1
  exact hstep1.trans ((mul_le_mul_of_nonneg_right hKM'_le hw_nn).trans_eq (by ring))

private lemma norm_rkExpSum_le_caseB {N M M' R'' j : ℕ} {d : ℤ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hMN : (M : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ))
    (hM1 : M ≤ M') (hR : R'' ≤ 2 * M) (hj : 1 ≤ j) (hd : d ≠ 0) (hd_le : |(d : ℝ)| ≤ 2 * (M : ℝ)) :
    ‖rkExpSum N j M' R'' d‖ ≤
      40000 * (N : ℝ) ^ (2 / 5 : ℝ) * (1 / |(d : ℝ)|) * vdcWeight M ((j : ℝ) * (d : ℝ)) := by
  set θ₁ : ℝ := (j : ℝ) * (d : ℝ)
  have hθ₁ : θ₁ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr hd)
  have hd_pos : 0 < |(d : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN25_pos : (0 : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
  have h4piN_pos : 0 < 4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ) := mul_pos (by positivity) hN25_pos
  set β : ℝ := (d : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))
  have hβ_abs : |β| = |(d : ℝ)| / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ)) := by
    dsimp [β]; rw [abs_div, abs_of_pos h4piN_pos]
  have hβ_lt_half : |β| < 1 / 2 := by
    have := hMN.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num :
      (1 / 5 : ℝ) ≤ 2 / 5))
    rw [hβ_abs, div_lt_iff₀ h4piN_pos]; nlinarith [Real.pi_gt_three]
  have hdenom_ge : |(d : ℝ)| / (Real.pi * (N : ℝ) ^ (2 / 5 : ℝ)) ≤ ‖CircleMethod.stdExp β - 1‖ := by
    have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one β
    rw [distInt_eq_abs_of_abs_lt_half hβ_lt_half, hβ_abs] at h4
    exact (le_of_eq (by field_simp [Real.pi_ne_zero, hN25_pos.ne'])).trans h4
  have hdenom_pos := lt_of_lt_of_le (div_pos hd_pos (mul_pos Real.pi_pos hN25_pos)) hdenom_ge
  have hω_ne1 : CircleMethod.stdExp β ≠ 1 := sub_ne_zero.mp (norm_ne_zero_iff.mp hdenom_pos.ne')
  have hinv_le : 1 / ‖CircleMethod.stdExp β - 1‖ ≤ Real.pi * (N : ℝ) ^ (2 / 5 : ℝ) / |(d : ℝ)| :=
    (one_div_le_one_div_of_le (div_pos hd_pos (mul_pos Real.pi_pos hN25_pos)) hdenom_ge).trans_eq
      (one_div_div _ _)
  let K (r : ℕ) : ℕ := ⌊(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌋₊
  let a (r : ℕ) : ℂ := CircleMethod.stdExp ((θ₁ / (4 * Real.pi)) / ((r : ℝ) + 1))
  have hgeom : rkExpSum N j M' R'' d =
      (CircleMethod.stdExp β / (CircleMethod.stdExp β - 1)) *
        (∑ r ∈ Icc M' R'', CircleMethod.stdExp β ^ K r * a r) -
      (1 / (CircleMethod.stdExp β - 1)) * ∑ r ∈ Icc M' R'', a r := by
    rw [rkExpSum, mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_variationKRange_eq_range_pow, geom_sum_eq hω_ne1, pow_succ,
      show CircleMethod.stdExp (((j : ℝ) * d) / (4 * Real.pi * ((r : ℝ) + 1))) = a r by
        dsimp [a, θ₁]; rw [div_div]]; ring
  have hshift_sum : ‖∑ r ∈ Icc M' R'', CircleMethod.stdExp β ^ K r * a r‖ ≤
      4841 * vdcWeight M θ₁ + (M : ℝ) * |(d : ℝ)| / (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [sum_congr rfl (fun r (_ : r ∈ Icc M' R'') ↦ show CircleMethod.stdExp β ^ K r * a r =
        CircleMethod.stdExp ((θ₁ / (4 * Real.pi)) / r) + (CircleMethod.stdExp β ^ K r * a r -
          CircleMethod.stdExp ((θ₁ / (4 * Real.pi)) / r)) by ring), sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_Icc_stdExp_div_sub hM hM1 hR hθ₁) ?_)
    have hlip_term : ∀ r ∈ Icc M' R'',
        ‖CircleMethod.stdExp β ^ K r * a r - CircleMethod.stdExp ((θ₁ / (4 * Real.pi)) / r)‖ ≤
          |(d : ℝ)| / (2 * (N : ℝ) ^ (2 / 5 : ℝ)) := fun r hr ↦ by
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hM.trans (hM1.trans (mem_Icc.mp hr).1))
      set X : ℝ := (j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))
      set δ : ℝ := X - K r
      have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (Nat.floor_le (by positivity))
      have hδ_le1 : δ ≤ 1 := by linarith [Nat.lt_floor_add_one X]
      rw [show CircleMethod.stdExp β ^ K r * a r =
          CircleMethod.stdExp ((θ₁ / (4 * Real.pi)) / r - δ * β) by
        dsimp [a]; rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add]; congr 1
        rw [show (K r : ℝ) = X - δ by dsimp [δ]; ring]; dsimp [X, β, θ₁]
        field_simp [hr_pos.ne', (by positivity : (r : ℝ) + 1 ≠ 0), Real.pi_ne_zero, hN25_pos.ne']
        ring]
      refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
      rw [show (θ₁ / (4 * Real.pi)) / r - δ * β - (θ₁ / (4 * Real.pi)) / r = -(δ * β) by ring,
        abs_neg, abs_mul, abs_of_nonneg hδ_nn]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_le1 (abs_nonneg _))
        (by positivity)).trans_eq ?_
      rw [one_mul, hβ_abs]; field_simp [Real.pi_ne_zero, hN25_pos.ne']; ring
    have hcard : ((Icc M' R'').card : ℝ) ≤ 2 * M := by
      rw [Nat.card_Icc]; exact_mod_cast (show R'' + 1 - M' ≤ 2 * M by omega)
    refine ((norm_sum_le _ _).trans (sum_le_sum hlip_term)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp [hN25_pos.ne'])
  have hw_ge2 : 2 ≤ vdcWeight M θ₁ := by
    have : (1 : ℝ) ≤ Real.sqrt M := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hM)
    linarith [two_mul_sqrt_le_vdcWeight hM hθ₁]
  have hpiM_le : Real.pi * M ≤ 4 * ((N : ℝ) ^ (2 / 5 : ℝ) * (1 / |(d : ℝ)|) * vdcWeight M θ₁) := by
    have hM2_le : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
      rw [sq]; exact (mul_le_mul hMN hMN (Nat.cast_nonneg M) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hN_pos]; norm_num)
    have hM_le_div : (M : ℝ) ≤ 2 * ((N : ℝ) ^ (2 / 5 : ℝ) / |(d : ℝ)|) := by
      rw [mul_div_assoc', le_div_iff₀ hd_pos]
      nlinarith [mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg M)]
    exact ((mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg M)).trans
      (mul_le_mul_of_nonneg_left hM_le_div (by norm_num))).trans
      ((le_of_eq (by ring : 4 * (2 * ((N : ℝ) ^ (2 / 5 : ℝ) / |(d : ℝ)|)) =
        4 * ((N : ℝ) ^ (2 / 5 : ℝ) * (1 / |(d : ℝ)|) * 2))).trans (by gcongr))
  rw [hgeom]
  have h1 : ‖(CircleMethod.stdExp β / (CircleMethod.stdExp β - 1)) *
      (∑ r ∈ Icc M' R'', CircleMethod.stdExp β ^ K r * a r)‖ ≤
      (Real.pi * (N : ℝ) ^ (2 / 5 : ℝ) / |(d : ℝ)|) *
        (4841 * vdcWeight M θ₁ + (M : ℝ) * |(d : ℝ)| / (N : ℝ) ^ (2 / 5 : ℝ)) := by
    rw [norm_mul, norm_div, CircleMethod.norm_stdExp]
    exact mul_le_mul hinv_le hshift_sum (norm_nonneg _) (by positivity)
  have h2 : ‖(1 / (CircleMethod.stdExp β - 1)) * ∑ r ∈ Icc M' R'', a r‖ ≤
      (Real.pi * (N : ℝ) ^ (2 / 5 : ℝ) / |(d : ℝ)|) * (4840 * vdcWeight M θ₁) := by
    rw [norm_mul, norm_div, norm_one]
    exact mul_le_mul hinv_le (norm_sum_Icc_stdExp_div_add_one_sub hM hM1 hR hθ₁) (norm_nonneg _)
      (by positivity)
  have hpi4 : Real.pi * (N : ℝ) ^ (2 / 5 : ℝ) / |(d : ℝ)| ≤
      4 * ((N : ℝ) ^ (2 / 5 : ℝ) * (1 / |(d : ℝ)|)) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Real.pi_lt_four.le hN25_pos.le)
      hd_pos.le).trans_eq (by ring)
  calc _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = (Real.pi * (N : ℝ) ^ (2 / 5 : ℝ) / |(d : ℝ)|) * (9681 * vdcWeight M θ₁) + Real.pi * M := by
        rw [mul_add, show (Real.pi * (N : ℝ) ^ (2 / 5 : ℝ) / |(d : ℝ)|) *
          ((M : ℝ) * |(d : ℝ)| / (N : ℝ) ^ (2 / 5 : ℝ)) = Real.pi * M by
          field_simp [hd_pos.ne', hN25_pos.ne']]; ring
    _ ≤ (4 * ((N : ℝ) ^ (2 / 5 : ℝ) * (1 / |(d : ℝ)|))) * (9681 * vdcWeight M θ₁) +
          4 * ((N : ℝ) ^ (2 / 5 : ℝ) * (1 / |(d : ℝ)|) * vdcWeight M θ₁) :=
        add_le_add (mul_le_mul_of_nonneg_right hpi4 (by positivity)) hpiM_le
    _ ≤ 40000 * (N : ℝ) ^ (2 / 5 : ℝ) * (1 / |(d : ℝ)|) * vdcWeight M θ₁ :=
        (le_of_eq (by ring : _ = 38728 * (N : ℝ) ^ (2 / 5 : ℝ) * (1 / |(d : ℝ)|) *
          vdcWeight M θ₁)).trans (by gcongr; norm_num)

private lemma min_mul_vdcWeight_le {M j : ℕ} {d : ℝ} (hM : 1 ≤ M) (hj : 1 ≤ j) (hd : d ≠ 0) :
    min ((j : ℝ) / (M : ℝ) ^ 2) (1 / |d|) * vdcWeight M ((j : ℝ) * d) ≤
      2 * Real.sqrt (j : ℝ) / (Real.sqrt (M : ℝ) * Real.sqrt |d|) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hd_pos : 0 < |d| := abs_pos.mpr hd; have hsM := Real.sqrt_pos.mpr hM_pos
  have hsj := Real.sqrt_pos.mpr hj_pos; have hsd := Real.sqrt_pos.mpr hd_pos
  rw [vdcWeight, abs_mul, abs_of_pos hj_pos, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hj_pos.le, show (M : ℝ) ^ (3 / 2 : ℝ) = (M : ℝ) * Real.sqrt M by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hM_pos, Real.rpow_one,
        Real.sqrt_eq_rpow], mul_add]
  have ht1 := (mul_le_mul_of_nonneg_right (min_le_right ((j : ℝ) / (M : ℝ) ^ 2) (1 / |d|))
    (by positivity : 0 ≤ Real.sqrt j * Real.sqrt |d| / Real.sqrt M)).trans_eq
    (show (1 / |d|) * (Real.sqrt j * Real.sqrt |d| / Real.sqrt M) =
      Real.sqrt j / (Real.sqrt M * Real.sqrt |d|) by
      field_simp [hd_pos.ne', hsM.ne', hsd.ne']; nlinarith [Real.sq_sqrt hd_pos.le])
  have ht2 := (mul_le_mul_of_nonneg_right (min_le_left ((j : ℝ) / (M : ℝ) ^ 2) (1 / |d|))
    (by positivity : 0 ≤ (M : ℝ) * Real.sqrt M / (Real.sqrt j * Real.sqrt |d|))).trans_eq
    (show ((j : ℝ) / (M : ℝ) ^ 2) * ((M : ℝ) * Real.sqrt M / (Real.sqrt j * Real.sqrt |d|)) =
      Real.sqrt j / (Real.sqrt M * Real.sqrt |d|) by
      field_simp [hM_pos.ne', hsM.ne', hsj.ne', hsd.ne']
      nlinarith [Real.sq_sqrt hM_pos.le, Real.sq_sqrt hj_pos.le])
  exact (add_le_add ht1 ht2).trans_eq (by ring)

/-- Pointwise bound on `‖dyadicPairCoeff N q j M R₁ m₁ m₂‖` combining the Ramanujan gcd bound
with the uncoupled reciprocal-phase estimate over $r \in [\max(M, m_1, m_2), R_1]$. -/
theorem norm_dyadicPairCoeff_le {N q j M R₁ m₁ m₂ : ℕ}
    (hN : 1 ≤ N) (hq : 1 ≤ q) (hj : 1 ≤ j) (hM : 1 ≤ M)
    (hMN : (M : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ)) (hMR : M ≤ R₁) (hR : R₁ ≤ 2 * M)
    (hm₁ : m₁ ∈ Finset.Icc 1 R₁) (hm₂ : m₂ ∈ Finset.Icc 1 R₁) (hne : m₁ ≠ m₂) :
    ‖dyadicPairCoeff N q j M R₁ m₁ m₂‖ ≤
      80000 * (N : ℝ) ^ (2 / 5 : ℝ) * (Int.gcd ((m₁ : ℤ) - m₂) q : ℝ) *
        Real.sqrt (j : ℝ) / (Real.sqrt (M : ℝ) * Real.sqrt |(m₁ : ℝ) - m₂|) := by
  set d : ℤ := (m₁ : ℤ) - m₂
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  rcases mem_Icc.mp hm₁ with ⟨_, hm₁R⟩; rcases mem_Icc.mp hm₂ with ⟨_, hm₂R⟩
  have hd_le : |(d : ℝ)| ≤ 2 * (M : ℝ) := by
    exact_mod_cast (abs_le.mpr ⟨by dsimp [d]; omega, by dsimp [d]; omega⟩ : |d| ≤ 2 * (M : ℤ))
  have hrk : ‖rkExpSum N j (max M (max m₁ m₂)) R₁ d‖ ≤
      40000 * (N : ℝ) ^ (2 / 5 : ℝ) * min ((j : ℝ) / (M : ℝ) ^ 2) (1 / |(d : ℝ)|) *
        vdcWeight M ((j : ℝ) * (d : ℝ)) := by
    by_cases hcmp : (j : ℝ) / (M : ℝ) ^ 2 ≤ 1 / |(d : ℝ)|
    · rw [min_eq_left hcmp]
      have hθ₁ : (j : ℝ) * d ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr hd)
      have := (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt M).trans (two_mul_sqrt_le_vdcWeight hM hθ₁)
      exact (norm_rkExpSum_le_caseA hN hM hMN (le_max_left _ _)
        (max_le hMR (max_le hm₁R hm₂R)) hR hj hd).trans (by gcongr; norm_num)
    · rw [min_eq_right (le_of_not_ge hcmp)]
      exact norm_rkExpSum_le_caseB hN hM hMN (le_max_left _ _) hR hj hd hd_le
  have hrk' : ‖rkExpSum N j (max M (max m₁ m₂)) R₁ d‖ ≤
      80000 * (N : ℝ) ^ (2 / 5 : ℝ) * Real.sqrt j / (Real.sqrt M * Real.sqrt |(d : ℝ)|) :=
    ((hrk.trans_eq (by ring : _ = 40000 * (N : ℝ) ^ (2 / 5 : ℝ) *
      (min ((j : ℝ) / (M : ℝ) ^ 2) (1 / |(d : ℝ)|) * vdcWeight M ((j : ℝ) * (d : ℝ))))).trans
      (mul_le_mul_of_nonneg_left (min_mul_vdcWeight_le hM hj (Int.cast_ne_zero.mpr hd))
        (by positivity))).trans_eq (by ring)
  rw [dyadicPairCoeff_def, norm_mul]
  exact (mul_le_mul (CircleMethod.norm_sum_coprime_stdExp_le_gcd hq d) hrk' (norm_nonneg _)
    (Nat.cast_nonneg _)).trans_eq
    (by rw [show (d : ℝ) = (m₁ : ℝ) - m₂ by dsimp [d]; push_cast; rfl]; ring)

/-! ### 2. Vaughan--Wooley fixed-divisor multiplicative quadruple bound -/

private lemma sum_a3_a4_inv_sub_le {K L : ℕ} (hL : 1 ≤ L) :
    ∑ a₃ ∈ Finset.Icc 1 K,
      ∑ a₄ ∈ (Finset.Icc 1 K).filter (fun a₄ : ℕ ↦ a₃ ≠ a₄ ∧ (L : ℤ) ∣ (a₃ : ℤ) - a₄),
        (1 : ℝ) / |(a₃ : ℝ) - a₄| ≤
      2 * (K : ℝ) * (1 + Real.log (K : ℝ)) / (L : ℝ) := by
  let I := Finset.Icc 1 K
  let P_gt := (I ×ˢ I).filter fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ L ∣ p.1 - p.2
  have hsymm : (∑ a₃ ∈ I, ∑ a₄ ∈ I.filter (fun a₄ : ℕ ↦ a₃ ≠ a₄ ∧ (L : ℤ) ∣ (a₃ : ℤ) - a₄),
        (1 : ℝ) / |(a₃ : ℝ) - a₄|) = 2 * ∑ p ∈ P_gt, (1 : ℝ) / ((p.1 - p.2 : ℕ) : ℝ) := by
    let P_set := (I ×ˢ I).filter fun p : ℕ × ℕ ↦ p.1 ≠ p.2 ∧ (L : ℤ) ∣ (p.1 : ℤ) - p.2
    let P_lt := (I ×ˢ I).filter fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ L ∣ p.2 - p.1
    have hpart : P_set = P_gt ∪ P_lt := by
      ext ⟨x, y⟩; simp only [P_set, P_gt, P_lt, mem_filter, mem_union]
      refine ⟨fun ⟨hxy, hne, hd⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd' : (L : ℤ) ∣ (y : ℤ) - x := by simpa using dvd_neg.mpr hd
          exact Or.inr ⟨hxy, hlt, Int.ofNat_dvd.mp (Nat.cast_sub (R := ℤ) hlt.le ▸ hd')⟩
        · exact Or.inl ⟨hxy, hgt, Int.ofNat_dvd.mp (Nat.cast_sub (R := ℤ) hgt.le ▸ hd)⟩
      · rcases h with ⟨hxy, hgt, hd⟩ | ⟨hxy, hlt, hd⟩
        · exact ⟨hxy, by omega, Nat.cast_sub (R := ℤ) hgt.le ▸ Int.ofNat_dvd.mpr hd⟩
        · have hd' : (L : ℤ) ∣ (y : ℤ) - x := Nat.cast_sub (R := ℤ) hlt.le ▸ Int.ofNat_dvd.mpr hd
          exact ⟨hxy, by omega, by simpa using dvd_neg.mpr hd'⟩
    have hdisj : Disjoint P_gt P_lt := by
      rw [disjoint_left]; rintro ⟨x, y⟩ h1 h2; simp only [P_gt, P_lt, mem_filter] at h1 h2; omega
    have hgt_eq : ∑ p ∈ P_gt, (1 : ℝ) / |(p.1 : ℝ) - p.2| =
        ∑ p ∈ P_gt, (1 : ℝ) / ((p.1 - p.2 : ℕ) : ℝ) := sum_congr rfl fun ⟨x, y⟩ h ↦ by
      simp only [P_gt, mem_filter] at h
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.2.1.le)), Nat.cast_sub h.2.1.le]
    have hlt_eq : ∑ p ∈ P_lt, (1 : ℝ) / |(p.1 : ℝ) - p.2| =
        ∑ p ∈ P_gt, (1 : ℝ) / ((p.1 - p.2 : ℕ) : ℝ) :=
      sum_bij (fun p _ ↦ (p.2, p.1))
        (fun ⟨_, _⟩ h ↦ by
          simp only [P_lt, P_gt, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun ⟨x, y⟩ h ↦ ⟨(y, x), by
          simp only [P_lt, P_gt, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩)
        fun ⟨x, y⟩ h ↦ by
          simp only [P_lt, mem_filter] at h
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.2.1.le)),
            Nat.cast_sub h.2.1.le]
    rw [show (∑ a₃ ∈ I, ∑ a₄ ∈ I.filter (fun a₄ : ℕ ↦ a₃ ≠ a₄ ∧ (L : ℤ) ∣ (a₃ : ℤ) - a₄),
        (1 : ℝ) / |(a₃ : ℝ) - a₄|) = ∑ p ∈ P_set, (1 : ℝ) / |(p.1 : ℝ) - p.2| by
      simp only [P_set, sum_filter, sum_product], hpart, sum_union hdisj, hgt_eq, hlt_eq]; ring
  have hinj : ∑ p ∈ P_gt, (1 : ℝ) / ((p.1 - p.2 : ℕ) : ℝ) ≤
      ∑ q ∈ I ×ˢ I, (1 : ℝ) / ((q.2 * L : ℕ) : ℝ) := by
    let e (p : ℕ × ℕ) : ℕ × ℕ := (p.2, (p.1 - p.2) / L)
    let g (q : ℕ × ℕ) : ℝ := (1 : ℝ) / ((q.2 * L : ℕ) : ℝ)
    have he_mem : ∀ p ∈ P_gt, e p ∈ I ×ˢ I := by
      rintro ⟨x, y⟩ hp; simp only [P_gt, I, e, mem_filter, mem_product, mem_Icc] at hp ⊢
      rcases hp with ⟨⟨hx, hy⟩, hlt, k, hk⟩
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; omega
      exact ⟨hy, by rw [hk, Nat.mul_div_cancel_left _ hL]; exact hk_pos,
        (Nat.div_le_self _ _).trans (by omega)⟩
    have he_inj : Set.InjOn e P_gt := by
      rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h; simp only [P_gt, e, mem_coe, mem_filter] at hp₁ hp₂ h
      have hy : y₁ = y₂ := congrArg Prod.fst h
      have hsub := (Nat.mul_div_cancel' hp₁.2.2).symm.trans
        ((congrArg (L * ·) (congrArg Prod.snd h)).trans (Nat.mul_div_cancel' hp₂.2.2))
      exact Prod.ext (by omega) hy
    calc ∑ p ∈ P_gt, (1 : ℝ) / ((p.1 - p.2 : ℕ) : ℝ) = ∑ p ∈ P_gt, g (e p) :=
          sum_congr rfl fun p hp ↦ by
            simp only [P_gt, mem_filter] at hp; dsimp [g, e]; rw [Nat.div_mul_cancel hp.2.2]
      _ = ∑ q ∈ P_gt.image e, g q := (sum_image he_inj).symm
      _ ≤ ∑ q ∈ I ×ˢ I, g q := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr he_mem)
          fun _ _ _ ↦ by dsimp [g]; positivity
  have hharm : ∑ n ∈ I, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (K : ℝ) := by
    have h := harmonic_le_one_add_log K; rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simpa only [I, Rat.cast_inv, Rat.cast_natCast, one_div] using h
  rw [show Finset.Icc 1 K = I from rfl, hsymm]
  calc 2 * ∑ p ∈ P_gt, (1 : ℝ) / ((p.1 - p.2 : ℕ) : ℝ)
      ≤ 2 * ∑ q ∈ I ×ˢ I, (1 : ℝ) / ((q.2 * L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hinj zero_le_two
    _ = (2 * (K : ℝ) / (L : ℝ)) * ∑ n ∈ I, (1 : ℝ) / (n : ℝ) := by
        rw [sum_product]; dsimp only [I]
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, show (∑ n ∈ Finset.Icc 1 K,
          (1 : ℝ) / ((n * L : ℕ) : ℝ)) = (1 / (L : ℝ)) * ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / n by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by push_cast; ring]; ring
    _ ≤ 2 * (K : ℝ) * (1 + Real.log (K : ℝ)) / (L : ℝ) :=
        (mul_le_mul_of_nonneg_left hharm (by positivity)).trans_eq (by ring)

/-- Vaughan--Wooley multiplicative quadruple bound over off-diagonal solutions to
$m_1 m_3 = m_2 m_4$ in $[1, 2M]^4$ with $d_1 \mid (m_1 - m_2)$ and $d_2 \mid (m_3 - m_4)$. -/
theorem dyadicFixedDivisorQuadSum_le {M d₁ d₂ : ℕ} (hM : 1 ≤ M) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    ∑ x ∈ (((Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 (2 * M))) ×ˢ
        ((Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 (2 * M)))).filter
        (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
          x.1.1 * x.2.1 = x.1.2 * x.2.2 ∧ (d₁ : ℤ) ∣ (x.1.1 : ℤ) - x.1.2 ∧
          (d₂ : ℤ) ∣ (x.2.1 : ℤ) - x.2.2),
      1 / ((M : ℝ) * Real.sqrt |(x.1.1 : ℝ) - x.1.2| * Real.sqrt |(x.2.1 : ℝ) - x.2.2|) ≤
    4 * (1 + Real.log (2 * (M : ℝ))) *
      ((∑ a₁ ∈ Finset.Icc 1 (2 * M), ∑ a₂ ∈ Finset.Icc 1 a₁,
          1 / ((a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₂ : ℝ) ^ (1 / 2 : ℝ) *
            (Nat.lcm (d₁ / a₁.gcd d₁) (d₂ / a₂.gcd d₂) : ℝ))) +
        ∑ a₂ ∈ Finset.Icc 1 (2 * M), ∑ a₁ ∈ Finset.Icc 1 a₂,
          1 / ((a₂ : ℝ) ^ (3 / 2 : ℝ) * (a₁ : ℝ) ^ (1 / 2 : ℝ) *
            (Nat.lcm (d₂ / a₂.gcd d₂) (d₁ / a₁.gcd d₁) : ℝ))) := by
  set B : ℕ := 2 * M; let IB := Finset.Icc 1 B
  let Lfn (a₁ a₂ : ℕ) : ℕ := Nat.lcm (d₁ / a₁.gcd d₁) (d₂ / a₂.gcd d₂)
  let termA (u₁ u₂ x₁ x₂ : ℕ) : ℝ :=
    1 / ((x₁ : ℝ) ^ (3 / 2 : ℝ) * (x₂ : ℝ) ^ (1 / 2 : ℝ) *
      (Nat.lcm (u₁ / x₁.gcd u₁) (u₂ / x₂.gcd u₂) : ℝ))
  let Q_dom := ((IB ×ˢ IB) ×ˢ (IB ×ˢ IB)).filter fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
    x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ x.1.1 * x.2.1 = x.1.2 * x.2.2 ∧
      (d₁ : ℤ) ∣ (x.1.1 : ℤ) - x.1.2 ∧ (d₂ : ℤ) ∣ (x.2.1 : ℤ) - x.2.2
  let A_dom := (IB ×ˢ IB).sigma fun ab ↦
    let K := min (B / ab.1) (B / ab.2)
    ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter
      fun cd : ℕ × ℕ ↦ cd.1 ≠ cd.2 ∧ (Lfn ab.1 ab.2 : ℤ) ∣ (cd.1 : ℤ) - cd.2
  let e (x : (ℕ × ℕ) × (ℕ × ℕ)) : Σ _ : ℕ × ℕ, ℕ × ℕ :=
    let a₁ := x.1.1.gcd x.1.2; ⟨(a₁, x.2.2 / (x.1.1 / a₁)), (x.1.1 / a₁, x.1.2 / a₁)⟩
  let gA (z : Σ _ : ℕ × ℕ, ℕ × ℕ) : ℝ :=
    1 / ((M : ℝ) * Real.sqrt (z.1.1 : ℝ) * Real.sqrt (z.1.2 : ℝ) * |(z.2.1 : ℝ) - z.2.2|)
  have hfact : ∀ x ∈ Q_dom, let z := e x
      z ∈ A_dom ∧ x.1.1 = z.1.1 * z.2.1 ∧ x.1.2 = z.1.1 * z.2.2 ∧
        x.2.1 = z.1.2 * z.2.2 ∧ x.2.2 = z.1.2 * z.2.1 := by
    rintro ⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩⟩ hx
    simp only [Q_dom, IB, mem_filter, mem_product, mem_Icc] at hx
    rcases hx with ⟨⟨⟨⟨hm₁1, hm₁B⟩, ⟨_, hm₂B⟩⟩, ⟨⟨hm₃1, hm₃B⟩, ⟨_, hm₄B⟩⟩⟩,
      hne1, _, hmul, hdiv1, hdiv2⟩
    obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, h1, h2, h3, h4, hcop, hne_a, hlcm⟩ :=
      Nat.exists_vaughanWooley_factor_of_dvd hm₁1 hm₃1 hd₁ hd₂ hmul hdiv1 hdiv2
    obtain ⟨ha₁_eq, ha₃_eq, ha₄_eq, ha₂_eq⟩ :=
      Nat.vaughanWooley_factor_unique ha₁ ha₃ h1 h2 h4 hcop
    rw [show e ((m₁, m₂), (m₃, m₄)) = ⟨(a₁, a₂), (a₃, a₄)⟩ by
      dsimp [e]; rw [ha₁_eq, ha₂_eq, ha₃_eq, ha₄_eq]]
    have ha₁B : a₁ ≤ B := (Nat.le_mul_of_pos_right a₁ ha₃).trans (h1.symm.le.trans hm₁B)
    have ha₂B : a₂ ≤ B := (Nat.le_mul_of_pos_right a₂ ha₃).trans (h4.symm.le.trans hm₄B)
    have ha₃K : a₃ ≤ min (B / a₁) (B / a₂) := le_min
      ((Nat.le_div_iff_mul_le ha₁).mpr (by rw [mul_comm, ← h1]; exact hm₁B))
      ((Nat.le_div_iff_mul_le ha₂).mpr (by rw [mul_comm, ← h4]; exact hm₄B))
    have ha₄K : a₄ ≤ min (B / a₁) (B / a₂) := le_min
      ((Nat.le_div_iff_mul_le ha₁).mpr (by rw [mul_comm, ← h2]; exact hm₂B))
      ((Nat.le_div_iff_mul_le ha₂).mpr (by rw [mul_comm, ← h3]; exact hm₃B))
    refine ⟨?_, h1, h2, h3, h4⟩
    simp only [A_dom, IB, mem_sigma, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨ha₁, ha₁B⟩, ⟨ha₂, ha₂B⟩⟩, ⟨⟨ha₃, ha₃K⟩, ⟨ha₄, ha₄K⟩⟩, hne_a hne1, hlcm⟩
  have he_inj : Set.InjOn e Q_dom := by
    rintro ⟨⟨m₁, m₂⟩, ⟨m₃, m₄⟩⟩ hx ⟨⟨n₁, n₂⟩, ⟨n₃, n₄⟩⟩ hy h
    rcases hfact _ (mem_coe.mp hx) with ⟨_, hm1, hm2, hm3, hm4⟩
    rcases hfact _ (mem_coe.mp hy) with ⟨_, hn1, hn2, hn3, hn4⟩
    dsimp only at hm1 hm2 hm3 hm4 hn1 hn2 hn3 hn4
    have h11 := congrArg (·.1.1) h; have h12 := congrArg (·.1.2) h
    have h21 := congrArg (·.2.1) h; have h22 := congrArg (·.2.2) h
    exact Prod.ext (Prod.ext (by rw [hm1, hn1, h11, h21]) (by rw [hm2, hn2, h11, h22]))
      (Prod.ext (by rw [hm3, hn3, h12, h22]) (by rw [hm4, hn4, h12, h21]))
  have hQ_le_A : ∑ x ∈ Q_dom,
      1 / ((M : ℝ) * Real.sqrt |(x.1.1 : ℝ) - x.1.2| * Real.sqrt |(x.2.1 : ℝ) - x.2.2|) ≤
      ∑ z ∈ A_dom, gA z := by
    have hval : ∀ x ∈ Q_dom, 1 / ((M : ℝ) * Real.sqrt |(x.1.1 : ℝ) - x.1.2| *
        Real.sqrt |(x.2.1 : ℝ) - x.2.2|) = gA (e x) := fun x hx ↦ by
      rcases hfact x hx with ⟨_, h1, h2, h3, h4⟩; set z := e x
      have hs1 : Real.sqrt |(x.1.1 : ℝ) - x.1.2| =
          Real.sqrt (z.1.1 : ℝ) * Real.sqrt |(z.2.1 : ℝ) - z.2.2| := by
        rw [h1, h2, show ((z.1.1 * z.2.1 : ℕ) : ℝ) - ((z.1.1 * z.2.2 : ℕ) : ℝ) =
          (z.1.1 : ℝ) * ((z.2.1 : ℝ) - z.2.2) by push_cast; ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
      have hs2 : Real.sqrt |(x.2.1 : ℝ) - x.2.2| =
          Real.sqrt (z.1.2 : ℝ) * Real.sqrt |(z.2.1 : ℝ) - z.2.2| := by
        rw [h3, h4, show ((z.1.2 * z.2.2 : ℕ) : ℝ) - ((z.1.2 * z.2.1 : ℕ) : ℝ) =
          -((z.1.2 : ℝ) * ((z.2.1 : ℝ) - z.2.2)) by push_cast; ring,
          abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
      dsimp [gA]; rw [hs1, hs2]; congr 1
      rw [show (M : ℝ) * (Real.sqrt z.1.1 * Real.sqrt |(z.2.1 : ℝ) - z.2.2|) *
        (Real.sqrt z.1.2 * Real.sqrt |(z.2.1 : ℝ) - z.2.2|) = (M : ℝ) * Real.sqrt z.1.1 *
        Real.sqrt z.1.2 * (Real.sqrt |(z.2.1 : ℝ) - z.2.2| * Real.sqrt |(z.2.1 : ℝ) - z.2.2|)
        by ring, Real.mul_self_sqrt (abs_nonneg _)]
    calc _ = ∑ x ∈ Q_dom, gA (e x) := sum_congr rfl hval
      _ = ∑ z ∈ Q_dom.image e, gA z := (sum_image he_inj).symm
      _ ≤ ∑ z ∈ A_dom, gA z := sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr fun x hx ↦ (hfact x hx).1) fun _ _ _ ↦ by dsimp [gA]; positivity
  have hA_bound : ∑ z ∈ A_dom, gA z ≤ ∑ a₁ ∈ IB, ∑ a₂ ∈ IB,
      (1 / ((M : ℝ) * Real.sqrt a₁ * Real.sqrt a₂)) *
        (2 * ((min (B / a₁) (B / a₂) : ℕ) : ℝ) * (1 + Real.log B) / Lfn a₁ a₂) := by
    simp only [A_dom, gA, sum_sigma, sum_product]
    refine sum_le_sum fun a₁ ha₁ ↦ sum_le_sum fun a₂ ha₂ ↦ ?_
    set K := min (B / a₁) (B / a₂)
    have hK_le : K ≤ B := (min_le_left _ _).trans (Nat.div_le_self _ _)
    have hL_pos : 1 ≤ Lfn a₁ a₂ := by
      have := Nat.div_pos (Nat.gcd_le_right a₁ hd₁) (Nat.gcd_pos_of_pos_left d₁ (mem_Icc.mp ha₁).1)
      have := Nat.div_pos (Nat.gcd_le_right a₂ hd₂) (Nat.gcd_pos_of_pos_left d₂ (mem_Icc.mp ha₂).1)
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    rw [show (∑ cd ∈ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter
          (fun cd : ℕ × ℕ ↦ cd.1 ≠ cd.2 ∧ (Lfn a₁ a₂ : ℤ) ∣ (cd.1 : ℤ) - cd.2),
          1 / ((M : ℝ) * Real.sqrt a₁ * Real.sqrt a₂ * |(cd.1 : ℝ) - cd.2|)) =
        (1 / ((M : ℝ) * Real.sqrt a₁ * Real.sqrt a₂)) * ∑ a₃ ∈ Finset.Icc 1 K,
          ∑ a₄ ∈ (Finset.Icc 1 K).filter (fun a₄ : ℕ ↦ a₃ ≠ a₄ ∧ (Lfn a₁ a₂ : ℤ) ∣ (a₃ : ℤ) - a₄),
            (1 : ℝ) / |(a₃ : ℝ) - a₄| by
      simp only [sum_filter, sum_product, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
    refine mul_le_mul_of_nonneg_left ((sum_a3_a4_inv_sub_le hL_pos).trans ?_) (by positivity)
    rcases eq_or_ne K 0 with hK0 | hK_ne
    · rw [hK0]; simp
    · have := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK_ne)) (Nat.cast_le.mpr hK_le)
      gcongr
  have hcase : ∀ u₁ u₂ x₁ x₂ : ℕ, 1 ≤ x₁ → 1 ≤ x₂ →
      (1 / ((M : ℝ) * Real.sqrt x₁ * Real.sqrt x₂)) * (2 * (2 * (M : ℝ) / x₁) *
        (1 + Real.log B) / (Nat.lcm (u₁ / x₁.gcd u₁) (u₂ / x₂.gcd u₂) : ℝ)) =
      4 * (1 + Real.log (2 * (M : ℝ))) * termA u₁ u₂ x₁ x₂ := fun u₁ u₂ x₁ x₂ hx₁ hx₂ ↦ by
    have hx₁_pos : (0 : ℝ) < x₁ := Nat.cast_pos.mpr hx₁
    have hx₂_pos : (0 : ℝ) < x₂ := Nat.cast_pos.mpr hx₂
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    dsimp [termA]; rw [show (B : ℝ) = 2 * M by dsimp [B]; push_cast; rfl,
      show (x₁ : ℝ) ^ (3 / 2 : ℝ) = (x₁ : ℝ) * Real.sqrt x₁ by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx₁_pos, Real.rpow_one,
          Real.sqrt_eq_rpow], ← Real.sqrt_eq_rpow]
    field_simp [hM_pos.ne', hx₁_pos.ne', (Real.sqrt_pos.mpr hx₁_pos).ne',
      (Real.sqrt_pos.mpr hx₂_pos).ne']; ring
  have hsplit_a : ∀ a₁ ∈ IB, ∀ a₂ ∈ IB,
      (1 / ((M : ℝ) * Real.sqrt a₁ * Real.sqrt a₂)) *
        (2 * ((min (B / a₁) (B / a₂) : ℕ) : ℝ) * (1 + Real.log B) / Lfn a₁ a₂) ≤
      4 * (1 + Real.log (2 * (M : ℝ))) * ((if a₂ ≤ a₁ then termA d₁ d₂ a₁ a₂ else 0) +
        if a₁ ≤ a₂ then termA d₂ d₁ a₂ a₁ else 0) := fun a₁ ha₁ a₂ ha₂ ↦ by
    have ha₁1 := (mem_Icc.mp ha₁).1; have ha₂1 := (mem_Icc.mp ha₂).1
    have hB_cast : (B : ℝ) = 2 * M := by dsimp [B]; push_cast; rfl
    have hlog_nn : 0 ≤ 1 + Real.log (B : ℝ) := by
      rw [hB_cast]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * M by
        linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM])]
    have hdiv_le (x : ℕ) (hx : 1 ≤ x) : ((B / x : ℕ) : ℝ) ≤ 2 * (M : ℝ) / x := by
      rw [← hB_cast, le_div_iff₀ (Nat.cast_pos.mpr hx)]; exact_mod_cast Nat.div_mul_le_self B x
    by_cases hle : a₂ ≤ a₁
    · have hmin_le := (Nat.cast_le.mpr (min_le_left (B / a₁) (B / a₂))).trans (hdiv_le a₁ ha₁1)
      have hnn2 : (0 : ℝ) ≤ if a₁ ≤ a₂ then termA d₂ d₁ a₂ a₁ else 0 := by
        dsimp [termA]; split_ifs <;> positivity
      calc _ ≤ (1 / ((M : ℝ) * Real.sqrt a₁ * Real.sqrt a₂)) *
              (2 * (2 * (M : ℝ) / a₁) * (1 + Real.log B) / Lfn a₁ a₂) := by gcongr
        _ = 4 * (1 + Real.log (2 * (M : ℝ))) * termA d₁ d₂ a₁ a₂ := hcase d₁ d₂ a₁ a₂ ha₁1 ha₂1
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (by simp only [hle, ↓reduceIte]; exact le_add_of_nonneg_right hnn2)
            (by rw [← hB_cast]; linarith)
    · have hle' : a₁ ≤ a₂ := by omega
      have hmin_le := (Nat.cast_le.mpr (min_le_right (B / a₁) (B / a₂))).trans (hdiv_le a₂ ha₂1)
      calc _ ≤ (1 / ((M : ℝ) * Real.sqrt a₁ * Real.sqrt a₂)) *
              (2 * (2 * (M : ℝ) / a₂) * (1 + Real.log B) / Lfn a₁ a₂) := by gcongr
        _ = (1 / ((M : ℝ) * Real.sqrt a₂ * Real.sqrt a₁)) * (2 * (2 * (M : ℝ) / a₂) *
              (1 + Real.log B) / (Nat.lcm (d₂ / a₂.gcd d₂) (d₁ / a₁.gcd d₁) : ℝ)) := by
            dsimp [Lfn]; rw [Nat.lcm_comm]; ring
        _ = 4 * (1 + Real.log (2 * (M : ℝ))) * termA d₂ d₁ a₂ a₁ := hcase d₂ d₁ a₂ a₁ ha₂1 ha₁1
        _ ≤ _ := by simp only [hle, hle', ↓reduceIte, zero_add]; exact le_rfl
  refine (hQ_le_A.trans (hA_bound.trans (sum_le_sum fun a₁ ha₁ ↦
    sum_le_sum fun a₂ ha₂ ↦ hsplit_a a₁ ha₁ a₂ ha₂))).trans_eq ?_
  simp_rw [← mul_sum]; congr 1; simp_rw [sum_add_distrib]; congr 1
  · refine sum_congr rfl fun a₁ ha₁ ↦ ?_
    rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext a₂; simp only [IB, mem_filter, mem_Icc]; have := (mem_Icc.mp ha₁).2; omega
  · rw [sum_comm]; refine sum_congr rfl fun a₂ ha₂ ↦ ?_
    rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext a₁; simp only [IB, mem_filter, mem_Icc]; have := (mem_Icc.mp ha₂).2; omega

end Papers.arxiv_2401_16256
