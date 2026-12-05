module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10870.AlmostLWise
public import Papers.arxiv_2411_10870.MatrixTraceMoments
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Almost `ℓ`-wise Concentration and Matrix Samplers

This module proves the matrix almost `ℓ`-wise concentration inequality and the resulting almost
`ℓ`-wise matrix sampler of `arXiv:2411.10870`:

- `matrix_k_wise_step_counterexample` and `matrix_k_wise_concentration_repaired`
  (`lem:matrix_k_wise_concentration`).
- `matrix_ell_wise_sampler` (`lem:matrix_ell_wise_sampler`).
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Matrix Almost `ℓ`-wise Concentration (`lem:matrix_k_wise_concentration`) -/

/-- **Counterexample to intermediate step `main.tex:1224` of `lem:matrix_k_wise_concentration`**:
at `d = 2`, there exist Hermitian matrices `f₀, f₁, f₂` with `‖f_i‖ ≤ 1` and a Hermitian mean `M`
with `‖M‖ ≤ 1` such that `W_i = (f_i - M) / 2` satisfies `Tr(W₀²) - Tr(W₁ W₂) = 7/4 + √3/4 > 2 = d`
(even when `M` is an exact convex combination of matrices of norm `≤ 1`), refuting the
unit-span claim `E_D[Tr(W_{i₁} W_{i₂})] - E_U[Tr(W'_{i₁} W'_{i₂})] ≤ γ d`. -/
theorem matrix_k_wise_step_counterexample :
    ∃ (f₀ f₁ f₂ M : Matrix (Fin 2) (Fin 2) ℂ),
      f₀.IsHermitian ∧ f₁.IsHermitian ∧ f₂.IsHermitian ∧ M.IsHermitian ∧
      ‖f₀‖ ≤ 1 ∧ ‖f₁‖ ≤ 1 ∧ ‖f₂‖ ≤ 1 ∧ ‖M‖ ≤ 1 ∧
      let W₀ := ((2 : ℝ)⁻¹) • (f₀ - M)
      let W₁ := ((2 : ℝ)⁻¹) • (f₁ - M)
      let W₂ := ((2 : ℝ)⁻¹) • (f₂ - M)
      (2 : ℝ) < (W₀ * W₀).trace.re - (W₁ * W₂).trace.re := by
  -- Take `M = diag(-1, 1)`, `f₀ = diag(1, -1)` (so `W₀ = diag(1, -1)`, `Tr(W₀²) = 2`),
  -- `f₁ = [[0, 1], [1, 0]]` (`W₁ = [[1/2, 1/2], [1/2, -1/2]]`),
  -- `f₂ = [[-1/2, -√3/2], [-√3/2, 1/2]]` (`W₂ = [[1/4, -√3/4], [-√3/4, -1/4]]`).
  -- Notice `f₀² = f₁² = f₂² = M² = I`, so all four are Hermitian involutions with `‖·‖ = 1`!
  -- And `Tr(W₁ W₂) = 1/8 - √3/4 + 1/8 = 1/4 - √3/4 < 0`, so `Tr(W₀²) - Tr(W₁ W₂) = 7/4 + √3/4 > 2`!
  let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, 1]
  let f₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let f₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let f₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(-(1 / 2 : ℝ) : ℂ), -(s3 / 2); -(s3 / 2), ((1 / 2 : ℝ) : ℂ)]
  have hnorm_of_invol (A : Matrix (Fin 2) (Fin 2) ℂ) (hH : A.IsHermitian) (hsq : A * A = 1) :
      ‖A‖ ≤ 1 := by
    have hcs := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [hH.eq, hsq, norm_one] at hcs
    nlinarith [norm_nonneg A]
  have hM_H : M.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hf₀_H : f₀.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [f₀]
  have hf₁_H : f₁.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [f₁]
  have hf₂_H : f₂.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [f₂, s3]
  have hM_sq : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  have hf₀_sq : f₀ * f₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f₀, Matrix.mul_apply]
  have hf₁_sq : f₁ * f₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f₁, Matrix.mul_apply]
  have hf₂_sq : f₂ * f₂ = 1 := by
    have hs3 : s3 ^ 2 = 3 := by
      dsimp only [s3]; rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext i j; fin_cases i <;> fin_cases j
    · simp [f₂, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination (1 / 4 : ℂ) * hs3
    · simp [f₂, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [f₂, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [f₂, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination (1 / 4 : ℂ) * hs3
  refine ⟨f₀, f₁, f₂, M, hf₀_H, hf₁_H, hf₂_H, hM_H,
    hnorm_of_invol f₀ hf₀_H hf₀_sq, hnorm_of_invol f₁ hf₁_H hf₁_sq,
    hnorm_of_invol f₂ hf₂_H hf₂_sq, hnorm_of_invol M hM_H hM_sq, ?_⟩
  dsimp only
  have htr0 : ((((2 : ℝ)⁻¹) • (f₀ - M)) * (((2 : ℝ)⁻¹) • (f₀ - M))).trace.re = 2 := by
    simp [f₀, M, Matrix.trace, Fin.sum_univ_two, Complex.real_smul]
    norm_num
  have htr12 : ((((2 : ℝ)⁻¹) • (f₁ - M)) * (((2 : ℝ)⁻¹) • (f₂ - M))).trace.re =
      (1 - Real.sqrt 3) / 4 := by
    simp [f₁, f₂, M, s3, Matrix.trace, Fin.sum_univ_two, Complex.real_smul]
    ring
  rw [htr0, htr12]
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

/-- **Repaired Matrix Almost `ℓ`-wise Concentration (`lem:matrix_k_wise_concentration`)**:
for any `γ`-almost `ℓ`-wise independent distribution `D` on `(BitString m)^t` (`t ≥ 1`, even
`ℓ ≥ 2`) and any Hermitian-valued `f : BitString m → ℂ^{d × d}` with `‖f x‖ ≤ 1`,
`Pr_D [‖avgMatrix f - E f‖ ≤ ε] ≥ 1 - d * (4 * ℓ / (ε² * t))^(ℓ / 2) - 2^(ℓ + 1) * γ * d / ε^ℓ`.

Note that the first term is strictly sharper than the paper's `d * (16 ℓ / (ε² t))^(ℓ / 2)`,
while the second term carries the sharp factor `2^(ℓ + 1)` reflecting `|Tr(W_{i₁}…W_{i_ℓ})| ≤ d`
(see `matrix_k_wise_step_counterexample`). -/
theorem matrix_k_wise_concentration_repaired {m t ℓ d : ℕ} (ht : 1 ≤ t) (hℓ_pos : 2 ≤ ℓ)
    (hℓ_even : Even ℓ) {γ ε : ℝ} (hε : 0 < ε) {D : PMF (Fin t → BitString m)}
    (hD : IsAlmostLWiseIndependent ℓ γ D)
    (f : BitString m → Matrix (Fin d) (Fin d) ℂ)
    (hf_herm : ∀ x, (f x).IsHermitian) (hf_norm : ∀ x, ‖f x‖ ≤ 1) :
    1 - (d : ℝ) * (4 * (ℓ : ℝ) / (ε ^ 2 * (t : ℝ))) ^ (ℓ / 2) -
        (2 : ℝ) ^ (ℓ + 1) * γ * (d : ℝ) / ε ^ ℓ ≤
      (D.toOuterMeasure {z | ‖avgMatrix (fun i => f (z i)) - expectUniformMatrix f‖ ≤
        ε}).toReal := by
  classical
  obtain ⟨h, rfl⟩ := hℓ_even
  have hh_pos : 1 ≤ h := by omega
  have h2h : h + h = 2 * h := by omega
  have hhalf : (2 * h) / 2 = h := by omega
  rw [h2h, hhalf]
  let W : BitString m → Matrix (Fin d) (Fin d) ℂ :=
    fun x => ((2 : ℝ)⁻¹) • (f x - expectUniformMatrix f)
  have hW_herm (x : BitString m) : (W x).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [W, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sub, (hf_herm x).eq]
    congr 2
    rw [expectUniformMatrix_conjTranspose]
    congr 1
    funext y
    exact (hf_herm y).eq
  have hW_norm (x : BitString m) : ‖W x‖ ≤ 1 := by
    dsimp only [W]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := norm_sub_le (f x) (expectUniformMatrix f)
    have h2 := norm_expectUniformMatrix_le_one hf_norm
    linarith [hf_norm x]
  let U : PMF (Fin t → BitString m) := PMF.uniformOfFintype (Fin t → BitString m)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  -- Step 1: Compare `𝔼_D [Re Tr ((∑ W(z_i))^(2h))]` with `𝔼_U [Re Tr ((∑ W(u_i))^(2h))]`.
  have hmom_diff :
      ∑ z : Fin t → BitString m, (D z).toReal * ((∑ i : Fin t, W (z i)) ^ (2 * h)).trace.re ≤
        (∑ u : Fin t → BitString m, (U u).toReal * ((∑ i : Fin t, W (u i)) ^ (2 * h)).trace.re) +
          2 * γ * (d : ℝ) * (t : ℝ) ^ (2 * h) := by
    have hexpand (z : Fin t → BitString m) :
        ((∑ i : Fin t, W (z i)) ^ (2 * h)).trace.re =
          ∑ v : Fin (2 * h) → Fin t, (matWordProd (fun i => W (z i)) v).trace.re := by
      have h1 := sum_smul_pow_eq_sum_matWordProd (2 * h) (fun _ : Fin t => (1 : ℝ))
        (fun i => W (z i))
      simp only [one_smul, Finset.prod_const_one] at h1
      rw [h1, Matrix.trace_sum, Complex.re_sum]
    simp_rw [hexpand, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    have htuple (v : Fin (2 * h) → Fin t) :
        (∑ z : Fin t → BitString m, (D z).toReal * (matWordProd (fun i => W (z i)) v).trace.re) -
          (∑ u : Fin t → BitString m, (U u).toReal * (matWordProd (fun i => W (u i)) v).trace.re) ≤
        2 * (d : ℝ) * γ := by
      let S : Finset (Fin t) := univ.image v
      have hS_le : #S ≤ 2 * h := by
        calc #S ≤ #(univ : Finset (Fin (2 * h))) := Finset.card_image_le
          _ = 2 * h := by simp
      let g : (S → BitString m) → ℝ := fun w =>
        ((List.ofFn fun r : Fin (2 * h) => W (w ⟨v r,
          mem_image_of_mem v (mem_univ r)⟩)).prod).trace.re
      have hpush (P : PMF (Fin t → BitString m)) :
          ∑ z : Fin t → BitString m, (P z).toReal * (matWordProd (fun i => W (z i)) v).trace.re =
            ∑ w : S → BitString m, ((P.map S.restrict) w).toReal * g w := by
        have h1 (w : S → BitString m) :
            ((P.map S.restrict) w).toReal =
              ∑ z ∈ univ.filter (fun z : Fin t →
                BitString m => S.restrict z = w), (P z).toReal := by
          rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hzw : S.restrict z = w
          · simp [hzw]
          · simp [hzw, Ne.symm hzw]
        simp_rw [h1, Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := S.restrict)
          (t := (univ : Finset (S → BitString m))) (fun _ _ => mem_univ _)]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z hz => ?_
        have hzw : S.restrict z = w := (mem_filter.mp hz).2
        congr 1
        dsimp only [g]
        rw [matWordProd_eq_ofFn_prod]
        congr 4
        funext r
        have := congrFun hzw ⟨v r, mem_image_of_mem v (mem_univ r)⟩
        simpa [Finset.restrict] using congrArg W this
      rw [hpush D, hpush U, uniformOfFintype_pi_map_restrict S]
      have hg_bd (w : S → BitString m) : |g w| ≤ (d : ℝ) := by
        dsimp only [g]
        have h1 : ‖(List.ofFn fun r : Fin (2 * h) =>
            W (w ⟨v r, mem_image_of_mem v (mem_univ r)⟩)).prod‖ ≤ 1 := by
          let A : Fin t → Matrix (Fin d) (Fin d) ℂ :=
            fun i => if hi : i ∈ S then W (w ⟨i, hi⟩) else 0
          have hA : ∀ i, ‖A i‖ ≤ 1 := fun i => by
            dsimp only [A]; split_ifs with hi
            · exact hW_norm _
            · simp
          have hmat := matWordProd_norm_le hA v
          have heq : matWordProd A v =
              (List.ofFn fun r : Fin (2 * h) =>
                W (w ⟨v r, mem_image_of_mem v (mem_univ r)⟩)).prod := by
            rw [matWordProd_eq_ofFn_prod]; congr 2; funext r
            dsimp only [A]
            split_ifs with h
            · rfl
            · exact absurd (mem_image_of_mem v (mem_univ r)) h
          rwa [← heq]
        calc |((List.ofFn fun r : Fin (2 * h) =>
                W (w ⟨v r, mem_image_of_mem v (mem_univ r)⟩)).prod).trace.re|
            ≤ ‖((List.ofFn fun r : Fin (2 * h) =>
                W (w ⟨v r, mem_image_of_mem v (mem_univ r)⟩)).prod).trace‖ :=
              Complex.abs_re_le_norm _
          _ ≤ (d : ℝ) * ‖(List.ofFn fun r : Fin (2 * h) =>
                W (w ⟨v r, mem_image_of_mem v (mem_univ r)⟩)).prod‖ := norm_trace_le _
          _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
          _ = (d : ℝ) := mul_one _
      have hdist := abs_sum_mul_sub_le (D.map S.restrict)
        (PMF.uniformOfFintype (S → BitString m)) g hg_bd
      exact ((le_abs_self _).trans hdist).trans
        (mul_le_mul_of_nonneg_left (hD S (by omega)) (by positivity))
    calc ∑ v : Fin (2 * h) → Fin t,
            ∑ z : Fin t → BitString m, (D z).toReal * (matWordProd (fun i => W (z i)) v).trace.re
        ≤ ∑ v : Fin (2 * h) → Fin t,
            ((∑ u : Fin t → BitString m,
                (U u).toReal * (matWordProd (fun i => W (u i)) v).trace.re) + 2 * (d : ℝ) * γ) :=
          Finset.sum_le_sum fun v _ => by linarith [htuple v]
      _ = (∑ v : Fin (2 * h) → Fin t,
            ∑ u : Fin t → BitString m,
              (U u).toReal * (matWordProd (fun i => W (u i)) v).trace.re) +
            2 * γ * (d : ℝ) * (t : ℝ) ^ (2 * h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  -- Step 2: Bound `𝔼_U [Re Tr ((∑ W(u_i))^(2h))] ≤ d * (2 h * t) ^ h` via
  -- `trace_moment_no_rad_of_diff_le`
  -- with `B = 1` (since `W a - W b = (f a - f b) / 2` has norm `≤ 1`!)!
  have hU_bound :
      ∑ u : Fin t → BitString m, (U u).toReal * ((∑ i : Fin t, W (u i)) ^ (2 * h)).trace.re ≤
        (d : ℝ) * (((2 * h : ℕ) : ℝ) * (t : ℝ)) ^ h := by
    let μ : Fin t → PMF (BitString m) := fun _ => PMF.uniformOfFintype (BitString m)
    have hU_eq (u : Fin t → BitString m) :
        (U u).toReal = ∏ i : Fin t, (μ i (u i)).toReal := by
      simp only [U, μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
      push_cast; rw [← inv_pow]
    simp_rw [hU_eq]
    have hmean (i : Fin t) : ∑ a : BitString m, (μ i a).toReal • W a = 0 := by
      have h1 : ∀ a : BitString m, (μ i a).toReal = ((2 : ℝ) ^ m)⁻¹ := fun a => by
        simp [μ, PMF.uniformOfFintype_apply]
      simp_rw [h1, ← Finset.smul_sum]
      simp only [W, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        BitString.card, ← Nat.cast_smul_eq_nsmul ℝ, expectUniformMatrix_eq_smul_sum]
      rw [smul_sub, smul_smul, smul_smul]
      push_cast
      rw [show (2 : ℝ)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m = (2 : ℝ)⁻¹ by
        field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity], sub_self, smul_zero]
    have hdiff (i : Fin t) (a b : BitString m) : ‖W a - W b‖ ≤ 1 := by
      have heq : W a - W b = ((2 : ℝ)⁻¹) • (f a - f b) := by
        dsimp only [W]; rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := norm_sub_le (f a) (f b)
      linarith [hf_norm a, hf_norm b]
    have hres := trace_moment_no_rad_of_diff_le μ (fun _ => W) (fun _ a => hW_herm a) hmean
      (B := 1) zero_lt_one hdiff (by omega) ⟨h, by omega⟩
    rw [h2h, hhalf, one_pow, mul_one] at hres
    exact hres
  -- Step 3: Markov's inequality using `‖∑ W(z_i)‖^(2h) ≤ Re Tr ((∑ W(z_i))^(2h))`.
  have hcompl := toOuterMeasure_toReal_add_compl D
    {z | ‖avgMatrix (fun i => f (z i)) - expectUniformMatrix f‖ ≤ ε}
  suffices hbad :
      (D.toOuterMeasure {z | ‖avgMatrix (fun i => f (z i)) - expectUniformMatrix f‖ ≤ ε}ᶜ).toReal ≤
        (d : ℝ) * (4 * ((2 * h : ℕ) : ℝ) / (ε ^ 2 * (t : ℝ))) ^ h +
          (2 : ℝ) ^ (2 * h + 1) * γ * (d : ℝ) / ε ^ (2 * h) by
    linarith
  rw [toOuterMeasure_apply_toReal]
  have hte_pos : (0 : ℝ) < ((t : ℝ) * ε / 2) ^ (2 * h) := by positivity
  have hsum_herm (z : Fin t → BitString m) : (∑ i : Fin t, W (z i)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hW_herm (z i)).eq
  have hmarkov :
      (∑ z : Fin t → BitString m,
        if z ∈ {z | ‖avgMatrix (fun i => f (z i)) - expectUniformMatrix f‖ ≤ ε}ᶜ
          then (D z).toReal else 0) * ((t : ℝ) * ε / 2) ^ (2 * h) ≤
        ∑ z : Fin t → BitString m, (D z).toReal * ((∑ i : Fin t, W (z i)) ^ (2 * h)).trace.re := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with hz
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      have hrel :
          avgMatrix (fun i => f (z i)) - expectUniformMatrix f =
            ((2 : ℝ) / (t : ℝ)) • ∑ i : Fin t, W (z i) := by
        simp only [W, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, avgMatrix_eq_smul_sum,
          smul_sub, smul_smul]
        congr 1
        · congr 1; field_simp [ht_pos.ne']
        · rw [show (2 : ℝ) / (t : ℝ) * ((2 : ℝ)⁻¹ * (t : ℝ)) = 1 by field_simp [ht_pos.ne'],
            one_smul]
      rw [hrel, norm_smul, Real.norm_of_nonneg (by positivity)] at hz
      have hgt : (t : ℝ) * ε / 2 < ‖∑ i : Fin t, W (z i)‖ := by
        have h1 : (2 : ℝ) / (t : ℝ) * ‖∑ i : Fin t, W (z i)‖ =
            ‖∑ i : Fin t, W (z i)‖ / ((t : ℝ) / 2) := by ring
        rw [h1, lt_div_iff₀ (by positivity)] at hz
        linarith
      have hpow : ((t : ℝ) * ε / 2) ^ (2 * h) ≤ ((∑ i : Fin t, W (z i)) ^ (2 * h)).trace.re :=
        (pow_le_pow_left₀ (by positivity) hgt.le (2 * h)).trans
          (norm_pow_le_re_trace_pow_of_isHermitian (hsum_herm z) h hh_pos)
      exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg
        ((pow_nonneg (norm_nonneg _) _).trans
          (norm_pow_le_re_trace_pow_of_isHermitian (hsum_herm z) h hh_pos))
  have hle_div :
      (∑ z : Fin t → BitString m,
        if z ∈ {z | ‖avgMatrix (fun i => f (z i)) - expectUniformMatrix f‖ ≤ ε}ᶜ
          then (D z).toReal else 0) ≤
      ((d : ℝ) * (((2 * h : ℕ) : ℝ) * (t : ℝ)) ^ h + 2 * γ * (d : ℝ) * (t : ℝ) ^ (2 * h)) /
        ((t : ℝ) * ε / 2) ^ (2 * h) := by
    rw [le_div_iff₀ hte_pos]
    exact hmarkov.trans (hmom_diff.trans (add_le_add_left hU_bound _))
  have hdec_eq :
      (∑ z : Fin t → BitString m,
        @ite ℝ (z ∈ {z | ‖avgMatrix (fun i => f (z i)) - expectUniformMatrix f‖ ≤ ε}ᶜ)
          (Classical.propDecidable _) (D z).toReal 0) =
      (∑ z : Fin t → BitString m,
        if z ∈ {z | ‖avgMatrix (fun i => f (z i)) - expectUniformMatrix f‖ ≤ ε}ᶜ
          then (D z).toReal else 0) :=
    Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
  rw [hdec_eq]
  refine hle_div.trans_eq ?_
  rw [add_div]
  congr 1
  · have hden : ((t : ℝ) * ε / 2) ^ (2 * h) = (ε ^ 2 * (t : ℝ) / 4) ^ h * (t : ℝ) ^ h := by
      rw [pow_mul]; ring
    rw [hden, div_pow, div_pow]
    have ht_ne : (t : ℝ) ^ h ≠ 0 := by positivity
    have hε_ne : (ε ^ 2 * (t : ℝ)) ^ h ≠ 0 := by positivity
    have h4_ne : (4 : ℝ) ^ h ≠ 0 := by positivity
    field_simp [ht_ne, hε_ne, h4_ne]
    ring
  · rw [div_pow, mul_pow, pow_succ]
    have ht_ne : (t : ℝ) ^ (2 * h) ≠ 0 := by positivity
    have hε_ne : ε ^ (2 * h) ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ (2 * h) ≠ 0 := by positivity
    field_simp [ht_ne, hε_ne, h2_ne]

/-! ### Almost `ℓ`-wise Matrix Sampler (`lem:matrix_ell_wise_sampler`) -/

/-- **Almost `ℓ`-wise Independence Matrix Sampler (`lem:matrix_ell_wise_sampler`)**:
there exist universal constants `C_t, C_n > 0` such that for all `m ≥ 1`, `d ≥ 1`,
`0 < δ < 1`, `0 < ε < 1` with `δ ≤ d * ε`, and `2 ≤ s < d / δ`, there exists a `d`-dimensional
`(δ, ε)` matrix sampler for domain `BitString m` with
`t ≤ C_t * (s / ε²) * log₂(d / δ)` samples and
`n ≤ C_n * (((m + log₂(1 / ε)) / log₂ s) * log₂(d / δ) + log₂(d / δ))` random bits. -/
theorem matrix_ell_wise_sampler :
    ∃ (C_t C_n : ℝ), 0 < C_t ∧ 0 < C_n ∧
      ∀ {m d : ℕ}, 1 ≤ m → 1 ≤ d → ∀ {δ ε s : ℝ},
        0 < δ → δ < 1 → 0 < ε → ε < 1 → δ ≤ (d : ℝ) * ε → 2 ≤ s → s < (d : ℝ) / δ →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * (s / ε ^ 2) * Real.logb 2 ((d : ℝ) / δ) ∧
          (n : ℝ) ≤ C_n * ((((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) *
              Real.logb 2 ((d : ℝ) / δ) + Real.logb 2 ((d : ℝ) / δ)) ∧
          IsMatrixSampler d samp δ ε := by
  refine ⟨200, 120, by norm_num, by norm_num, ?_⟩
  intro m d hm hd δ ε s hδ hδ1 hε hε1 hδdε hs2 hsδ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_pos : 0 < s := by linarith
  have hlog_s_ge : 1 ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]; exact hs2
  have hlog_s_pos : 0 < Real.logb 2 s := by linarith
  have h2_lt_dδ : (2 : ℝ) < (d : ℝ) / δ := lt_of_le_of_lt hs2 hsδ
  have hlog_dδ_gt1 : 1 < Real.logb 2 ((d : ℝ) / δ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one]; exact h2_lt_dδ
  have hlog_s_lt : Real.logb 2 s < Real.logb 2 ((d : ℝ) / δ) :=
    Real.logb_lt_logb (by norm_num) hs_pos hsδ
  have hratio_gt1 : 1 < Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s :=
    (one_lt_div hlog_s_pos).mpr hlog_s_lt
  have hlog_8dδ : Real.logb 2 (8 * (d : ℝ) / δ) = Real.logb 2 ((d : ℝ) / δ) + 3 := by
    rw [show 8 * (d : ℝ) / δ = 2 ^ (3 : ℕ) * ((d : ℝ) / δ) by ring,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num; ring
  -- Apply `matrix_k_wise_concentration_repaired` at dimension `2 * d = d + d` (for Hermitian
  -- dilation)!
  -- Need: `(2 * d) * (4 * ℓ / (ε² * t))^(ℓ / 2) ≤ δ / 2` and `2^(ℓ + 1) * γ * (2 * d) / ε^ℓ ≤ δ /
  -- 2`.
  set h : ℕ := max 1 ⌈Real.logb 2 (4 * (d : ℝ) / δ) / Real.logb 2 s⌉₊
  set ℓ : ℕ := 2 * h
  set t : ℕ := max 1 ⌈4 * (ℓ : ℝ) * s / ε ^ 2⌉₊
  set γ : ℝ := δ * ε ^ ℓ / ((2 : ℝ) ^ (ℓ + 3) * (d : ℝ))
  have hh1 : 1 ≤ h := le_max_left _ _
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓ_even : Even ℓ := ⟨h, by omega⟩
  have ht1 : 1 ≤ t := le_max_left _ _
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := by
    have hεp : ε ^ ℓ ≤ 1 := pow_le_one₀ hε.le hε1.le
    have hden : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 3) * (d : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 3) := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    dsimp only [γ]
    rw [div_le_one (by positivity)]
    nlinarith
  have hlog_4dδ : Real.logb 2 (4 * (d : ℝ) / δ) = Real.logb 2 ((d : ℝ) / δ) + 2 := by
    rw [show 4 * (d : ℝ) / δ = 2 ^ (2 : ℕ) * ((d : ℝ) / δ) by ring,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num; ring
  have hh_ge : Real.logb 2 (4 * (d : ℝ) / δ) / Real.logb 2 s ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hh_le : (h : ℝ) ≤ 4 * (Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s) := by
    have hnn : 0 ≤ Real.logb 2 (4 * (d : ℝ) / δ) / Real.logb 2 s := by
      rw [hlog_4dδ]; positivity
    have h1 : (h : ℝ) ≤ Real.logb 2 (4 * (d : ℝ) / δ) / Real.logb 2 s + 1 := by
      dsimp only [h]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (Nat.ceil_lt_add_one hnn).le
    rw [hlog_4dδ, add_div] at h1
    have h2 : 2 / Real.logb 2 s ≤ 2 := by
      rw [div_le_iff₀ hlog_s_pos]; linarith
    linarith
  have hℓ_le : (ℓ : ℝ) ≤ 8 * (Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s) := by
    push_cast [ℓ]; linarith
  have hℓ_le_dδ : (ℓ : ℝ) ≤ 8 * Real.logb 2 ((d : ℝ) / δ) := by
    have : Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s ≤ Real.logb 2 ((d : ℝ) / δ) :=
      div_le_self (by linarith) hlog_s_ge
    linarith
  have ht_ge : 4 * (ℓ : ℝ) * s / ε ^ 2 ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have ht_le : (t : ℝ) ≤ 4 * (ℓ : ℝ) * s / ε ^ 2 + 1 := by
    dsimp only [t]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith [show 0 ≤ 4 * (ℓ : ℝ) * s / ε ^ 2 by positivity])
      (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨n, G, hn_le, hG⟩ := exists_almost_l_wise_generator (ℓ :=
    ℓ) ht1 hm (by omega) hγ_pos hγ_le1
  have ht_bound : (t : ℝ) ≤ 200 * (s / ε ^ 2) * Real.logb 2 ((d : ℝ) / δ) := by
    have h1 : 4 * (ℓ : ℝ) * s / ε ^ 2 ≤ 32 * (s / ε ^ 2) * Real.logb 2 ((d : ℝ) / δ) := by
      calc 4 * (ℓ : ℝ) * s / ε ^ 2 = (ℓ : ℝ) * (4 * (s / ε ^ 2)) := by ring
        _ ≤ (8 * Real.logb 2 ((d : ℝ) / δ)) * (4 * (s / ε ^ 2)) :=
          mul_le_mul_of_nonneg_right hℓ_le_dδ (by positivity)
        _ = 32 * (s / ε ^ 2) * Real.logb 2 ((d : ℝ) / δ) := by ring
    have h2 : (1 : ℝ) ≤ 32 * (s / ε ^ 2) * Real.logb 2 ((d : ℝ) / δ) := by
      have hsε : 2 ≤ s / ε ^ 2 := by
        have hεsq : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hs2, hεsq]
      nlinarith only [hsε, hlog_dδ_gt1]
    linarith only [ht_le, h1, h2]
  refine ⟨n, t, G, ht1, ht_bound, ?_, ?_⟩
  · -- Randomness bound `n ≤ 120 * (((m + log₂(1/ε)) / log₂ s) * log₂(d/δ) + log₂(d/δ))`.
    have hlog_γ :
        Real.logb 2 (1 / γ) =
          Real.logb 2 ((d : ℝ) / δ) + (ℓ : ℝ) * Real.logb 2 (1 / ε) + (ℓ : ℝ) + 3 := by
      have hrew : 1 / γ = ((d : ℝ) / δ) * (1 / ε) ^ ℓ * (2 : ℝ) ^ (ℓ + 3) := by
        dsimp only [γ]; rw [one_div_pow]; field_simp [hδ.ne', hε.ne', hd_pos.ne']
      rw [hrew, Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog_le_id (u : ℝ) (hu : 1 ≤ u) : Real.logb 2 u ≤ u := by
      have hln := Real.log_le_sub_one_of_pos (show 0 < u / 2 by positivity)
      have hrew : Real.log u = Real.log 2 + Real.log (u / 2) := by
        rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; ring
      rw [Real.logb, div_le_iff₀ (by linarith only [hlog2_ge]), hrew]
      nlinarith only [hln, hlog2_ge, hu]
    have hlog_ε_nn : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hε).mpr hε1.le)
    have hlog_ε_le : Real.logb 2 (1 / ε) ≤ Real.logb 2 ((d : ℝ) / δ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by rw [div_le_div_iff₀ hε hδ]; linarith only [hδdε])
    have hlog_ℓm : Real.logb 2 ((ℓ * m : ℝ) + 2) ≤
        (ℓ : ℝ) + (m : ℝ) + 4 := by
      have hprod : (ℓ * m : ℝ) + 2 ≤ ((ℓ : ℝ) + 2) * ((m : ℝ) + 2) := by
        have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
        nlinarith only [hℓ_nn, hm_nn]
      calc Real.logb 2 ((ℓ * m : ℝ) + 2)
          ≤ Real.logb 2 (((ℓ : ℝ) + 2) * ((m : ℝ) + 2)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hprod
        _ = Real.logb 2 ((ℓ : ℝ) + 2) + Real.logb 2 ((m : ℝ) + 2) :=
            Real.logb_mul (by positivity) (by positivity)
        _ ≤ ((ℓ : ℝ) + 2) + ((m : ℝ) + 2) :=
            add_le_add (hlog_le_id _ (by linarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]))
              (hlog_le_id _ (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]))
        _ = (ℓ : ℝ) + (m : ℝ) + 4 := by ring
    have ht2_le : (t : ℝ) + 2 ≤ 256 * ((d : ℝ) / δ) ^ 4 := by
      have hsε : s / ε ^ 2 ≤ ((d : ℝ) / δ) ^ 3 := by
        have h1 : 1 / ε ≤ (d : ℝ) / δ := by rw [div_le_div_iff₀ hε hδ]; linarith only [hδdε]
        have h2 : 1 / ε ^ 2 ≤ ((d : ℝ) / δ) ^ 2 := by
          rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
        calc s / ε ^ 2 = s * (1 / ε ^ 2) := by ring
          _ ≤ ((d : ℝ) / δ) * ((d : ℝ) / δ) ^ 2 :=
            mul_le_mul hsδ.le h2 (by positivity) (by positivity)
          _ = ((d : ℝ) / δ) ^ 3 := by ring
      have hlog_le_dδ : Real.logb 2 ((d : ℝ) / δ) ≤ (d : ℝ) / δ :=
        hlog_le_id _ (by linarith only [h2_lt_dδ])
      have hpow4 : 1 ≤ ((d : ℝ) / δ) ^ 4 := one_le_pow₀ (by linarith only [h2_lt_dδ])
      have hprod4 : (s / ε ^ 2) * Real.logb 2 ((d : ℝ) / δ) ≤ ((d : ℝ) / δ) ^ 4 := by
        calc (s / ε ^ 2) * Real.logb 2 ((d : ℝ) / δ)
            ≤ ((d : ℝ) / δ) ^ 3 * ((d : ℝ) / δ) :=
              mul_le_mul hsε hlog_le_dδ (by linarith only [hlog_dδ_gt1]) (by positivity)
          _ = ((d : ℝ) / δ) ^ 4 := by ring
      linarith only [ht_bound, hprod4, hpow4]
    have hlog_tm2 :
        Real.logb 2 (Real.logb 2 ((t * m : ℝ) + 2) + 2) ≤
          4 * Real.logb 2 ((d : ℝ) / δ) + (m : ℝ) + 12 := by
      have htm : (t * m : ℝ) + 2 ≤ ((t : ℝ) + 2) * ((m : ℝ) + 2) := by
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := by positivity
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
        nlinarith only [ht_nn, hm_nn]
      have h1 : Real.logb 2 ((t * m : ℝ) + 2) ≤
          Real.logb 2 ((t : ℝ) + 2) + Real.logb 2 ((m : ℝ) + 2) := by
        rw [← Real.logb_mul (by positivity) (by positivity)]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) htm
      have h2 : Real.logb 2 ((t : ℝ) + 2) ≤ 4 * Real.logb 2 ((d : ℝ) / δ) + 8 := by
        have hlt := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ht2_le
        have h256 : Real.logb 2 (256 : ℝ) = 8 := by
          rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
        rw [Real.logb_mul (by norm_num) (by positivity), h256, Real.logb_pow] at hlt
        push_cast at hlt; linarith only [hlt]
      have h3 : Real.logb 2 ((m : ℝ) + 2) ≤ (m : ℝ) + 2 :=
        hlog_le_id _ (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
      have h4 : Real.logb 2 ((t * m : ℝ) + 2) + 2 ≤
          4 * Real.logb 2 ((d : ℝ) / δ) + (m : ℝ) + 12 := by linarith only [h1, h2, h3]
      have hge1 : 1 ≤ Real.logb 2 ((t * m : ℝ) + 2) + 2 := by
        have hnn : 0 ≤ Real.logb 2 ((t * m : ℝ) + 2) :=
          Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ (t * m : ℝ) by positivity])
        linarith only [hnn]
      exact (hlog_le_id _ hge1).trans h4
    have hm_le : (m : ℝ) ≤ (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) *
        Real.logb 2 ((d : ℝ) / δ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have h1 : (m : ℝ) ≤ (m : ℝ) * (Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s) := by
        nlinarith only [hratio_gt1, hm_nn]
      have h2 : (m : ℝ) * (Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s) ≤
          ((m : ℝ) + Real.logb 2 (1 / ε)) * (Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlog_ε_nn]) (by positivity)
      have h3 : ((m : ℝ) + Real.logb 2 (1 / ε)) * (Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s) =
          (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) * Real.logb 2 ((d : ℝ) / δ) := by ring
      linarith only [h1, h2, h3]
    have hℓm_main :
        (ℓ : ℝ) * ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) ≤
          16 * (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) *
            Real.logb 2 ((d : ℝ) / δ) := by
      have h1 : (m : ℝ) + 2 * Real.logb 2 (1 / ε) ≤ 2 * ((m : ℝ) + Real.logb 2 (1 / ε)) := by
        linarith only [hlog_ε_nn, show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have h2 : (ℓ : ℝ) * ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) ≤
          (8 * (Real.logb 2 ((d : ℝ) / δ) / Real.logb 2 s)) *
            (2 * ((m : ℝ) + Real.logb 2 (1 / ε))) :=
        mul_le_mul hℓ_le h1 (by positivity) (by positivity)
      exact h2.trans_eq (by ring)
    have hX_nn : 0 ≤ (((m : ℝ) + Real.logb 2 (1 / ε)) / Real.logb 2 s) *
        Real.logb 2 ((d : ℝ) / δ) := by positivity
    rw [hlog_γ] at hn_le
    linarith only [hn_le, hlog_ℓm, hlog_tm2, hℓm_main, hm_le, hℓ_le_dδ, hlog_dδ_gt1, hX_nn]
  · -- Prove `IsMatrixSampler d G δ ε` via `hermitian_implies_general` +
    -- `matrix_k_wise_concentration_repaired`.
    refine hermitian_implies_general fun g hg => ?_
    have hconc := matrix_k_wise_concentration_repaired (d := d + d) ht1 hℓ2 hℓ_even hε hG g
      (fun x => (hg x).1) (fun x => (hg x).2)
    have hterm1 : ((d + d : ℕ) : ℝ) * (4 * (ℓ : ℝ) / (ε ^ 2 * (t : ℝ))) ^ (ℓ / 2) ≤ δ / 2 := by
      have hhalf : ℓ / 2 = h := by omega
      rw [hhalf]
      have hbase : 4 * (ℓ : ℝ) / (ε ^ 2 * (t : ℝ)) ≤ s⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := (div_le_iff₀ (by positivity)).mp ht_ge
        calc 4 * (ℓ : ℝ) = (4 * (ℓ : ℝ) * s) * s⁻¹ := by field_simp [hs_pos.ne']
          _ ≤ ((t : ℝ) * ε ^ 2) * s⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = s⁻¹ * (ε ^ 2 * (t : ℝ)) := by ring
      have hsh : (4 * (d : ℝ) / δ) ≤ s ^ h := by
        rw [← Real.rpow_natCast]
        have hlog_le : Real.logb 2 (4 * (d : ℝ) / δ) ≤ (h : ℝ) * Real.logb 2 s :=
          (div_le_iff₀ hlog_s_pos).mp hh_ge
        have hrpow : (2 : ℝ) ^ Real.logb 2 (4 * (d : ℝ) / δ) ≤
            (2 : ℝ) ^ ((h : ℝ) * Real.logb 2 s) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          mul_comm (h : ℝ), Real.rpow_mul zero_le_two,
          Real.rpow_logb (by norm_num) (by norm_num) hs_pos] at hrpow
        exact hrpow
      calc ((d + d : ℕ) : ℝ) * (4 * (ℓ : ℝ) / (ε ^ 2 * (t : ℝ))) ^ h
          ≤ (2 * (d : ℝ)) * (s⁻¹) ^ h := by
            push_cast; rw [← two_mul]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase h)
              (by positivity)
        _ = (2 * (d : ℝ)) * (s ^ h)⁻¹ := by rw [inv_pow]
        _ ≤ (2 * (d : ℝ)) * (4 * (d : ℝ) / δ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsh) (by positivity)
        _ = δ / 2 := by field_simp [hδ.ne', hd_pos.ne']; ring
    have hterm2 : (2 : ℝ) ^ (ℓ + 1) * γ * ((d + d : ℕ) : ℝ) / ε ^ ℓ = δ / 2 := by
      dsimp only [γ]
      push_cast
      have hpow : (2 : ℝ) ^ (ℓ + 3) = (2 : ℝ) ^ (ℓ + 1) * 4 := by
        rw [show ℓ + 3 = (ℓ + 1) + 2 by omega, pow_add]; norm_num
      rw [hpow]
      field_simp [hε.ne', hd_pos.ne']
      ring
    have hprob_eq :
        (((PMF.uniformOfFintype (BitString n)).map G).toOuterMeasure
            {z | ‖avgMatrix (fun i => g (z i)) - expectUniformMatrix g‖ ≤ ε}).toReal =
          uniformProb {x | ‖avgMatrix (fun i => g (G x i)) - expectUniformMatrix g‖ ≤ ε} :=
      (uniformProb_preimage_eq_map G
        {z | ‖avgMatrix (fun i => g (z i)) - expectUniformMatrix g‖ ≤ ε}).symm
    rw [hprob_eq] at hconc
    linarith

end Papers.arxiv_2411_10870
