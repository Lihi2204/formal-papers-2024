module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.Defs

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Papers.arxiv_2409_06469.BinomialProduct

/-!
# Quantitative Quantum Zeno Limit in Strong Topology

This module establishes the quantitative strong-topology quantum Zeno limit theorem for strongly
power-convergent contractions on complex Banach spaces, proved entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_06469.zenoProd_eq_genBinomProd`: rewriting `(M exp(t L / n))^n` as a
  generalised binomial product `genBinomProd M (M ∘ (n • (exp(t L / n) - 1))) n`.
- `Papers.arxiv_2409_06469.norm_discreteDeriv_exp_sub_le`: discrete-derivative Taylor bound
  `‖n • (exp(A / n) - 1) - A‖ ≤ n⁻¹ * exp(‖A‖ / n) * ‖A^2‖`.
- `Papers.arxiv_2409_06469.norm_zenoProd_sub_effectiveZenoOp_le_ennreal` and
  `Papers.arxiv_2409_06469.norm_zenoProd_sub_effectiveZenoOp_le`: quantitative convergence bounds
  in `ℝ≥0∞` and `ℝ` for the strong quantum Zeno limit.
- `Papers.arxiv_2409_06469.tendsto_zenoProd`: strong quantum Zeno convergence
  `lim_{n → ∞} (M exp(t L / n))^n x = exp(t P L P) P x`.

## Source correspondence

- `General_Bino_Formel_and_Application.tex`, Theorem 4.1 (,
  `\eqref{eq:StrongZenoConv}`, `\eqref{eq:SpeedZeno}`, `\eqref{eq:ZenoSpeedBound}`):
  `zenoProd_eq_genBinomProd`, `norm_discreteDeriv_exp_sub_le`,
  `norm_zenoProd_sub_effectiveZenoOp_le_ennreal`, `norm_zenoProd_sub_effectiveZenoOp_le`,
  `tendsto_zenoProd`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2409_06469

section QuantumZenoStrong

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Rewriting the quantum Zeno product `(M * exp((t / n) • L))^n` as a generalised binomial
product `genBinomProd M (M ∘ (n • (exp((t / n) • L) - 1))) n` for `1 ≤ n`. -/
theorem zenoProd_eq_genBinomProd (M L : X →L[ℂ] X) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    zenoProd M L t n =
      genBinomProd M (M.comp ((n : ℝ) • (NormedSpace.exp ((t / (n : ℝ)) • L) - 1))) n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zenoProd_def, genBinomProd_def]
  congr 1; ext x
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    _root_.add_apply, _root_.smul_apply, _root_.sub_apply, _root_.one_apply_eq_self]
  rw [M.map_smul_of_tower (n : ℝ), smul_smul, inv_mul_cancel₀ hn0, one_smul, ← map_add,
    add_sub_cancel]

private theorem norm_one_clm_le_one : ‖(1 : X →L[ℂ] X)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound 1 zero_le_one fun z ↦ by simp

private theorem norm_pow_mul_le_pow_mul (A B : X →L[ℂ] X) (k : ℕ) :
    ‖A ^ k * B‖ ≤ ‖A‖ ^ k * ‖B‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact le_trans (norm_mul_le (A ^ k) B)
      (mul_le_mul_of_nonneg_right (norm_pow_le' A hk) (norm_nonneg B))

private theorem mul_pow_comp_eq_of_comp_eq {M P A : X →L[ℂ] X} (hPM : P.comp M = P) :
    ∀ k : ℕ, ((M.comp A) * P) ^ (k + 1) = M.comp ((A * P) ^ (k + 1))
  | 0 => by
      simp only [zero_add, pow_one, ← ContinuousLinearMap.mul_def, mul_assoc]
  | k + 1 => by
      have hPM' : P * M = P := by rwa [ContinuousLinearMap.mul_def]
      have hpow : ((A * P) ^ (k + 1)) * M = (A * P) ^ (k + 1) := by
        rw [pow_succ, mul_assoc, mul_assoc, hPM']
      rw [pow_succ ((M.comp A) * P) (k + 1), mul_pow_comp_eq_of_comp_eq hPM k]
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.mul_def]
      calc (M * (A * P) ^ (k + 1)) * ((M * A) * P)
          = M * (((A * P) ^ (k + 1) * M) * (A * P)) := by simp only [mul_assoc]
        _ = M * ((A * P) ^ (k + 1) * (A * P)) := by rw [hpow]
        _ = M * (A * P) ^ (k + 2) := by rw [← pow_succ]

private theorem powerSpeed_apply_comp_le {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (m : ℕ) (y : X) :
    powerSpeed M P m (M y) ≤ powerSpeed M P m y := by
  have hPM : P.comp M = P := (comp_eq_of_isStronglyPowerConvergentTo hP).2.1
  have hbnd : BddAbove (Set.range fun k : {n' : ℕ // m ≤ n'} ↦ ‖(M ^ k.1 - P) y‖) := by
    refine ⟨(1 + ‖P‖) * ‖y‖, ?_⟩; rintro _ ⟨k, rfl⟩
    calc ‖(M ^ k.1 - P) y‖ ≤ ‖(M ^ k.1) y‖ + ‖P y‖ := norm_sub_le _ _
      _ ≤ ‖M ^ k.1‖ * ‖y‖ + ‖P‖ * ‖y‖ := add_le_add ((M ^ k.1).le_opNorm y) (P.le_opNorm y)
      _ ≤ 1 * ‖y‖ + ‖P‖ * ‖y‖ := by
          gcongr
          rcases Nat.eq_zero_or_pos k.1 with hk0 | hk
          · rw [hk0, pow_zero]; exact norm_one_clm_le_one
          · exact le_trans (norm_pow_le' M hk) (pow_le_one₀ (norm_nonneg M)
              (isContraction_iff.mp hM))
      _ = (1 + ‖P‖) * ‖y‖ := by ring
  rw [powerSpeed_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨n', hn'⟩, rfl⟩
  have hPMy : P (M y) = P y := by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hPM y
  have hrew : (M ^ n' - P) (M y) = (M ^ (n' + 1) - P) y := by
    rw [_root_.sub_apply, _root_.sub_apply, pow_succ, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, hPMy]
  dsimp only
  rw [hrew, powerSpeed_def]
  exact le_csSup hbnd ⟨⟨n' + 1, Nat.le_succ_of_le hn'⟩, rfl⟩

private theorem norm_mul_proj_pow_apply_le {P : X →L[ℂ] X} (hP : ‖P‖ ≤ 1) (A : X →L[ℂ] X)
    (l : ℕ) (x : X) : ‖((A * P) ^ l) x‖ ≤ ‖A‖ ^ l * ‖x‖ := by
  have hAP : ‖A * P‖ ≤ ‖A‖ :=
    le_trans (norm_mul_le A P)
      (le_trans (mul_le_mul_of_nonneg_left hP (norm_nonneg A)) (le_of_eq (mul_one ‖A‖)))
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · calc ‖((A * P) ^ l) x‖ ≤ ‖(A * P) ^ l‖ * ‖x‖ := ((A * P) ^ l).le_opNorm x
      _ ≤ ‖A * P‖ ^ l * ‖x‖ := mul_le_mul_of_nonneg_right (norm_pow_le' _ hl) (norm_nonneg x)
      _ ≤ ‖A‖ ^ l * ‖x‖ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hAP l) (norm_nonneg x)

section Complete

variable [CompleteSpace X]

/-- Discrete-derivative Taylor remainder bound
`‖n • (exp((1 / n) • A) - 1) - A‖ ≤ (1 / n) * exp(‖A‖ / n) * ‖A^2‖` for `1 ≤ n`. -/
theorem norm_discreteDeriv_exp_sub_le (A : X →L[ℂ] X) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : ℝ) • (NormedSpace.exp ((1 / (n : ℝ)) • A) - 1) - A‖ ≤
      (1 / (n : ℝ)) * Real.exp (‖A‖ / (n : ℝ)) * ‖A ^ 2‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let B : X →L[ℂ] X := (1 / (n : ℝ)) • A
  let f : ℕ → X →L[ℂ] X := fun k ↦ ((k.factorial : ℝ)⁻¹) • B ^ k
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖B‖ ^ k / (k.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖B‖) fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      div_eq_inv_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, mul_one]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) norm_one_clm_le_one
    · exact mul_le_mul_of_nonneg_left (norm_pow_le' B hk) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hf1_sum : Summable (fun k : ℕ ↦ f (k + 1)) := (summable_nat_add_iff 1).mpr hf_sum
  have hf2_sum : Summable (fun k : ℕ ↦ f (k + 2)) := (summable_nat_add_iff 2).mpr hf_sum
  have hexp : NormedSpace.exp B = 1 + B + ∑' k : ℕ, f (k + 2) := by
    have h0 := congr_fun (NormedSpace.exp_eq_tsum ℝ (𝔸 := X →L[ℂ] X)) B
    change NormedSpace.exp B = ∑' k : ℕ, f k at h0
    rw [h0, hf_sum.tsum_eq_zero_add, hf1_sum.tsum_eq_zero_add]
    simp [f, add_assoc]
  have hsub : (n : ℝ) • (NormedSpace.exp B - 1) - A = ∑' k : ℕ, (n : ℝ) • f (k + 2) := by
    have hB : (n : ℝ) • B = A := by simp [B, smul_smul, hn0]
    have h1 : 1 + B + (∑' k : ℕ, f (k + 2)) - 1 = B + ∑' k : ℕ, f (k + 2) := by abel
    rw [hexp, h1, smul_add, hB, add_sub_cancel_left,
      ← (hf2_sum.hasSum.const_smul (n : ℝ)).tsum_eq]
  have hmaj_sum : Summable (fun k : ℕ ↦
      (1 / (n : ℝ)) * ((‖A‖ / (n : ℝ)) ^ k / (k.factorial : ℝ)) * ‖A ^ 2‖) := by
    simpa only [mul_assoc] using
      ((Real.summable_pow_div_factorial (‖A‖ / (n : ℝ))).mul_right ‖A ^ 2‖).mul_left
        (1 / (n : ℝ))
  have hterm : ∀ k : ℕ, ‖(n : ℝ) • f (k + 2)‖ ≤
      (1 / (n : ℝ)) * ((‖A‖ / (n : ℝ)) ^ k / (k.factorial : ℝ)) * ‖A ^ 2‖ := fun k ↦ by
    have hfac_le : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)
    have hinv_le : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac_le
    have hBk : B ^ (k + 2) = ((1 / (n : ℝ)) ^ (k + 2)) • (A ^ k * A ^ 2) := by
      change ((1 / (n : ℝ)) • A) ^ (k + 2) = _
      rw [smul_pow, pow_add A k 2]
    have hscalar : |(n : ℝ) * (((k + 2).factorial : ℝ)⁻¹ * (1 / (n : ℝ)) ^ (k + 2))| =
        ((k + 2).factorial : ℝ)⁻¹ * ((1 / (n : ℝ)) * (1 / (n : ℝ)) ^ k) := by
      rw [abs_of_nonneg (by positivity), pow_succ, pow_succ]
      field_simp [hn0]
    calc ‖(n : ℝ) • f (k + 2)‖
        = ‖((n : ℝ) * (((k + 2).factorial : ℝ)⁻¹ * (1 / (n : ℝ)) ^ (k + 2))) •
            (A ^ k * A ^ 2)‖ := by
          dsimp [f]; rw [hBk, smul_smul, smul_smul, mul_assoc]
      _ = (((k + 2).factorial : ℝ)⁻¹ * ((1 / (n : ℝ)) * (1 / (n : ℝ)) ^ k)) *
            ‖A ^ k * A ^ 2‖ := by
          rw [norm_smul, Real.norm_eq_abs, hscalar]
      _ ≤ ((k.factorial : ℝ)⁻¹ * ((1 / (n : ℝ)) * (1 / (n : ℝ)) ^ k)) * (‖A‖ ^ k * ‖A ^ 2‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (by positivity))
            (norm_pow_mul_le_pow_mul A (A ^ 2) k) (norm_nonneg _) (by positivity)
      _ = (1 / (n : ℝ)) * ((‖A‖ / (n : ℝ)) ^ k / (k.factorial : ℝ)) * ‖A ^ 2‖ := by
          rw [div_pow, one_pow, div_eq_mul_inv]; ring
  have hsmul_sum : Summable (fun k : ℕ ↦ ‖(n : ℝ) • f (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj_sum
  calc ‖(n : ℝ) • (NormedSpace.exp B - 1) - A‖
      = ‖∑' k : ℕ, (n : ℝ) • f (k + 2)‖ := by rw [hsub]
    _ ≤ ∑' k : ℕ, ‖(n : ℝ) • f (k + 2)‖ := norm_tsum_le_tsum_norm hsmul_sum
    _ ≤ ∑' k : ℕ, (1 / (n : ℝ)) * ((‖A‖ / (n : ℝ)) ^ k / (k.factorial : ℝ)) * ‖A ^ 2‖ :=
        hsmul_sum.tsum_le_tsum hterm hmaj_sum
    _ = (1 / (n : ℝ)) * Real.exp (‖A‖ / (n : ℝ)) * ‖A ^ 2‖ := by
        have hexp_sum : (∑' k : ℕ, (‖A‖ / (n : ℝ)) ^ k / (k.factorial : ℝ)) =
            Real.exp (‖A‖ / (n : ℝ)) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        simp_rw [mul_assoc, tsum_mul_left, ← mul_assoc, tsum_mul_right, hexp_sum]
        ring

private def zenoBinomSeq (M A : X →L[ℂ] X) (n : ℕ) : ℝ → X →L[ℂ] X := fun _ ↦
  if n = 0 then M.comp A else M.comp ((n : ℝ) • (NormedSpace.exp ((1 / (n : ℝ)) • A) - 1))

private theorem zenoBinomSeq_approx {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (L : X →L[ℂ] X) (t : ℝ) :
    let A := t • L
    let s' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (1 / (n : ℝ)) * (Real.exp ‖A‖ * ‖A ^ 2‖)
    (IsUniformlyStronglyPowerConvergentOn (fun _ : ℝ ↦ M) {0} P) ∧
    (∀ n : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 0, ‖zenoBinomSeq M A n r - M.comp A‖ ≤ s' n) ∧
    Tendsto s' atTop (𝓝 0) ∧
    effectiveBinomOp P (M.comp A) = effectiveZenoOp P L t := by
  intro A s'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isUniformlyStronglyPowerConvergentOn_iff]; intro y
    simpa [tendstoUniformlyOn_singleton_iff_tendsto] using isStronglyPowerConvergentTo_iff.mp hP y
  · intro n r _
    by_cases hn0 : n = 0
    · simp [zenoBinomSeq, s', hn0]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hexp_le : Real.exp (‖A‖ / (n : ℝ)) ≤ Real.exp ‖A‖ :=
        Real.exp_le_exp.mpr (div_le_self (norm_nonneg A) (by exact_mod_cast hn1))
      simp only [zenoBinomSeq, s', hn0, ↓reduceIte, ← ContinuousLinearMap.comp_sub]
      calc ‖M.comp ((n : ℝ) • (NormedSpace.exp ((1 / (n : ℝ)) • A) - 1) - A)‖
          ≤ 1 * ((1 / (n : ℝ)) * Real.exp (‖A‖ / (n : ℝ)) * ‖A ^ 2‖) :=
            le_trans (M.opNorm_comp_le _) (mul_le_mul (isContraction_iff.mp hM)
              (norm_discreteDeriv_exp_sub_le A hn1) (norm_nonneg _) zero_le_one)
        _ ≤ (1 / (n : ℝ)) * (Real.exp ‖A‖ * ‖A ^ 2‖) := by rw [one_mul, mul_assoc]; gcongr
  · have hdiv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (Real.exp ‖A‖ * ‖A ^ 2‖)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (Real.exp ‖A‖ * ‖A ^ 2‖)
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : n ≠ 0 := by omega
    simp [s', hn0]
  · have hPM : P.comp M = P := (comp_eq_of_isStronglyPowerConvergentTo hP).2.1
    rw [effectiveBinomOp_def, effectiveZenoOp_def]; congr 2; ext y
    simp only [A, ContinuousLinearMap.comp_apply, _root_.smul_apply]
    have hPMy : P (M (t • L (P y))) = P (t • L (P y)) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hPM (t • L (P y))
    rw [hPMy, P.map_smul_of_tower t]

/-- `ℝ≥0∞` quantitative speed bound for the strong quantum Zeno limit `(M exp(t L / n))^n x →
exp(t P L P) P x`, valid for all `1 ≤ n` and all sequences `N : ℕ → ℕ` with `∀ l, 1 ≤ N l`. -/
theorem norm_zenoProd_sub_effectiveZenoOp_le_ennreal {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (L : X →L[ℂ] X) {t : ℝ} (_ht : 0 ≤ t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : X, ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) →
      ENNReal.ofReal ‖zenoProd M L t n x - effectiveZenoOp P L t x‖ ≤
        ENNReal.ofReal C * sSupZenoENNReal M P (t • L) n x N := by
  let A : X →L[ℂ] X := t • L
  let K : ℝ := Real.exp ‖A‖ * ‖A ^ 2‖
  let s' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (1 / (n : ℝ)) * K
  obtain ⟨hP_unif, hs'_bound, hs'_tendsto, heff⟩ := zenoBinomSeq_approx hM hP L t
  have hΛ_sup : supOpNormOn (fun _ : ℝ ↦ M.comp A) (Set.Icc (0 : ℝ) 0) ≤ ‖A‖ := by
    rw [supOpNormOn_def]; refine csSup_le ((Set.nonempty_Icc.mpr le_rfl).image _) ?_
    rintro _ ⟨_, _, rfl⟩
    exact le_trans (M.opNorm_comp_le A)
      (le_trans (mul_le_mul_of_nonneg_right (isContraction_iff.mp hM) (norm_nonneg A))
        (le_of_eq (one_mul ‖A‖)))
  obtain ⟨C₀, hC₀1, hbound⟩ := norm_genBinomProd_sub_effectiveBinomOp_le_ennreal_of_le
    (le_rfl : (0 : ℝ) ≤ 0) (fun _ _ ↦ hM) hP_unif
    (fun _ hr ↦ by simp [Set.mem_singleton_iff.mp hr]) hs'_bound hs'_tendsto
    (fun _ ↦ continuousOn_const) (norm_nonneg A) hΛ_sup
  have hC₀0 : 0 ≤ C₀ := le_trans zero_le_one hC₀1
  have hPM : P.comp M = P := (comp_eq_of_isStronglyPowerConvergentTo hP).2.1
  refine ⟨C₀ * (K + 1), by nlinarith [show 0 ≤ K by positivity], fun n hn x N hN ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hzeno_eq : zenoProd M L t n = genBinomProd M (zenoBinomSeq M A n 0) n := by
    rw [zenoProd_eq_genBinomProd M L t hn]
    simp [zenoBinomSeq, A, hn0, div_eq_mul_inv, mul_comm t, smul_smul]
  have hmain := hbound n hn 0 (Set.mem_singleton 0) x N hN
  rw [← hzeno_eq, heff] at hmain
  have hterm_le : ∀ l : ℕ,
      ‖A‖ ^ (-(l : ℤ)) *
          uniformPowerSpeed (fun _ : ℝ ↦ M) {0} P (N l) ((((M.comp A) * P) ^ l) x) +
        (N l : ℝ) / (n : ℝ) * ‖x‖ ≤ zenoRateTerm M P A n x (N l) l := fun l ↦ by
    rw [← powerSpeed_eq_uniformPowerSpeed_singleton, zenoRateTerm_def]
    gcongr; rcases l with _ | k
    · simp
    · rw [mul_pow_comp_eq_of_comp_eq hPM k, ContinuousLinearMap.comp_apply]
      exact powerSpeed_apply_comp_le hM hP (N (k + 1)) _
  have hiSup_le : (⨆ l : ℕ, ENNReal.ofReal
      (‖A‖ ^ (-(l : ℤ)) *
          uniformPowerSpeed (fun _ : ℝ ↦ M) {0} P (N l) ((((M.comp A) * P) ^ l) x) +
        (N l : ℝ) / (n : ℝ) * ‖x‖)) ≤ sSupZenoENNReal M P A n x N := by
    rw [sSupZenoENNReal_def]
    exact iSup_mono fun l ↦ ENNReal.ofReal_le_ofReal (hterm_le l)
  have hs'_le_rate0 : s' n * ‖x‖ ≤ K * zenoRateTerm M P A n x (N 0) 0 := by
    have hN0 : (1 : ℝ) ≤ (N 0 : ℝ) := by exact_mod_cast hN 0
    have hspd0 : 0 ≤ powerSpeed M P (N 0) x := powerSpeed_nonneg hM hP (N 0) x
    have h1n : (1 / (n : ℝ)) * ‖x‖ ≤ (N 0 : ℝ) / (n : ℝ) * ‖x‖ := by gcongr
    simp only [s', hn0, ↓reduceIte, zenoRateTerm_def, Int.ofNat_zero, neg_zero, zpow_zero, one_mul,
      pow_zero, _root_.one_apply_eq_self]
    nlinarith [show 0 ≤ K by positivity]
  have hs'_ennreal : ENNReal.ofReal (s' n * ‖x‖) ≤
      ENNReal.ofReal K * sSupZenoENNReal M P A n x N := by
    calc ENNReal.ofReal (s' n * ‖x‖)
        ≤ ENNReal.ofReal (K * zenoRateTerm M P A n x (N 0) 0) :=
          ENNReal.ofReal_le_ofReal hs'_le_rate0
      _ = ENNReal.ofReal K * ENNReal.ofReal (zenoRateTerm M P A n x (N 0) 0) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal K * sSupZenoENNReal M P A n x N := by
          rw [sSupZenoENNReal_def]
          exact mul_le_mul_right
            (le_iSup (fun l ↦ ENNReal.ofReal (zenoRateTerm M P A n x (N l) l)) 0) _
  calc ENNReal.ofReal ‖zenoProd M L t n x - effectiveZenoOp P L t x‖
      ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal K * sSupZenoENNReal M P A n x N +
          sSupZenoENNReal M P A n x N) :=
        le_trans hmain (mul_le_mul_right (add_le_add hs'_ennreal hiSup_le) _)
    _ = ENNReal.ofReal (C₀ * (K + 1)) * sSupZenoENNReal M P A n x N := by
        rw [ENNReal.ofReal_mul hC₀0, ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.ofReal_one, mul_assoc, add_mul, one_mul]

/-- Real quantitative speed bound for the strong quantum Zeno limit `(M exp(t L / n))^n x →
exp(t P L P) P x`, valid for all `1 ≤ n` and bounded sequences `N : ℕ → ℕ` with `∀ l, 1 ≤ N l`. -/
theorem norm_zenoProd_sub_effectiveZenoOp_le {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (L : X →L[ℂ] X) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ∀ N : ℕ → ℕ, (∀ l, 1 ≤ N l) → BddAbove (Set.range N) →
        ‖zenoProd M L t n x - effectiveZenoOp P L t x‖ ≤
          C * sSupZeno M P (t • L) n x N := by
  obtain ⟨C, hC1, hbound⟩ := norm_zenoProd_sub_effectiveZenoOp_le_ennreal hM hP L ht
  obtain ⟨hP_unif, _, _, _⟩ := zenoBinomSeq_approx hM hP L t
  refine ⟨C, hC1, fun n hn x N hN ⟨M_N, hM_N⟩ ↦ ?_⟩
  let A : X →L[ℂ] X := t • L
  have hP_contr : ‖P‖ ≤ 1 :=
    isContraction_iff.mp (isContraction_of_isStronglyPowerConvergentTo hM hP)
  have hbnd : BddAbove (Set.range fun l : ℕ ↦ zenoRateTerm M P A n x (N l) l) := by
    refine ⟨2 * ‖x‖ + (M_N : ℝ) / (n : ℝ) * ‖x‖, ?_⟩; rintro _ ⟨l, rfl⟩
    have hNl_le : (N l : ℝ) ≤ (M_N : ℝ) := by exact_mod_cast hM_N ⟨l, rfl⟩
    have h2 : (N l : ℝ) / (n : ℝ) * ‖x‖ ≤ (M_N : ℝ) / (n : ℝ) * ‖x‖ := by gcongr
    have hspd_le : powerSpeed M P (N l) (((A * P) ^ l) x) ≤ 2 * (‖A‖ ^ l * ‖x‖) := by
      rw [powerSpeed_eq_uniformPowerSpeed_singleton]
      exact le_trans (uniformPowerSpeed_le_two_mul_norm (fun _ _ ↦ hM) hP_unif (N l) _)
        (mul_le_mul_of_nonneg_left (norm_mul_proj_pow_apply_le hP_contr A l x) (by positivity))
    have h1 : ‖A‖ ^ (-(l : ℤ)) * powerSpeed M P (N l) (((A * P) ^ l) x) ≤ 2 * ‖x‖ := by
      calc ‖A‖ ^ (-(l : ℤ)) * powerSpeed M P (N l) (((A * P) ^ l) x)
          ≤ 2 * ((‖A‖ ^ (-(l : ℤ)) * ‖A‖ ^ l) * ‖x‖) :=
            le_trans (mul_le_mul_of_nonneg_left hspd_le (zpow_nonneg (norm_nonneg A) _))
              (le_of_eq (by ring))
        _ ≤ 2 * (1 * ‖x‖) := by
            gcongr; by_cases hA : ‖A‖ = 0
            · cases l <;> simp [hA]
            · rw [zpow_neg, zpow_natCast, inv_mul_cancel₀
                (ne_of_gt (pow_pos (lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)) l))]
        _ = 2 * ‖x‖ := by ring
    dsimp only; rw [zenoRateTerm_def]; linarith
  have hiSup_le : sSupZenoENNReal M P A n x N ≤ ENNReal.ofReal (sSupZeno M P A n x N) := by
    rw [sSupZenoENNReal_def, sSupZeno_def]
    exact iSup_le fun l ↦ ENNReal.ofReal_le_ofReal (le_csSup hbnd ⟨l, rfl⟩)
  have hS_nonneg : 0 ≤ sSupZeno M P A n x N := by
    have h0 : 0 ≤ zenoRateTerm M P A n x (N 0) 0 := by
      rw [zenoRateTerm_def]
      have hspd := powerSpeed_nonneg hM hP (N 0) (((A * P) ^ 0) x)
      positivity
    rw [sSupZeno_def]; exact le_trans h0 (le_csSup hbnd ⟨0, rfl⟩)
  have henn : ENNReal.ofReal ‖zenoProd M L t n x - effectiveZenoOp P L t x‖ ≤
      ENNReal.ofReal (C * sSupZeno M P A n x N) := by
    calc ENNReal.ofReal ‖zenoProd M L t n x - effectiveZenoOp P L t x‖
        ≤ ENNReal.ofReal C * ENNReal.ofReal (sSupZeno M P A n x N) :=
          le_trans (hbound n hn x N hN) (mul_le_mul_right hiSup_le _)
      _ = ENNReal.ofReal (C * sSupZeno M P A n x N) :=
          (ENNReal.ofReal_mul (le_trans zero_le_one hC1)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_trans zero_le_one hC1) hS_nonneg)).mp henn

/-- Strong quantum Zeno limit `(M exp(t L / n))^n x → exp(t P L P) P x` as `n → ∞` for every
contraction `M` strongly power-convergent to `P`, `L : X →L[ℂ] X`, `t ≥ 0`, and `x : X`. -/
theorem tendsto_zenoProd {M P : X →L[ℂ] X} (hM : IsContraction M)
    (hP : IsStronglyPowerConvergentTo M P) (L : X →L[ℂ] X) {t : ℝ} (_ht : 0 ≤ t) (x : X) :
    Tendsto (fun n : ℕ ↦ zenoProd M L t n x) atTop (𝓝 (effectiveZenoOp P L t x)) := by
  obtain ⟨hP_unif, hs'_bound, hs'_tendsto, heff⟩ := zenoBinomSeq_approx hM hP L t
  have hunif := tendstoUniformlyOn_genBinomProd (le_rfl : (0 : ℝ) ≤ 0) (fun _ _ ↦ hM) hP_unif
    (fun _ hr ↦ by simp [Set.mem_singleton_iff.mp hr]) hs'_bound hs'_tendsto
    (fun _ ↦ continuousOn_const) x
  have htend0 : Tendsto (fun n : ℕ ↦ genBinomProd M (zenoBinomSeq M (t • L) n 0) n x) atTop
      (𝓝 (effectiveBinomOp P (M.comp (t • L)) x)) := by
    simpa [tendstoUniformlyOn_singleton_iff_tendsto] using hunif
  rw [← heff]
  refine htend0.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : n ≠ 0 := by omega
  dsimp only
  rw [zenoProd_eq_genBinomProd M L t hn]
  simp [zenoBinomSeq, hn0, div_eq_mul_inv, mul_comm t, smul_smul]

end Complete

end QuantumZenoStrong

end Papers.arxiv_2409_06469
