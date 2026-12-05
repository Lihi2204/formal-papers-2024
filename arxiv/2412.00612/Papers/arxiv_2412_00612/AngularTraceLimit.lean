/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Camper, "A Szeg\H{o} Limit Theorem
   for Radially-Compressed Toeplitz Operators", arXiv:2412.00612v1,
   https://arxiv.org/abs/2412.00612. Original paper copyright (c) 2024 Trevor Camper, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2412_00612.TraceBounds

/-!
# Angular Symbols and Bourget–McMillen Density-1 Monomial Trace Limit

This module defines the angular extension `radialExtend g` (`z ↦ g(arg z)`), computes the
matrix entries of `w.compressedToeplitzMatrix (radialExtend g) N` in terms of Fourier coefficients
and moment weights, and proves the Bourget–McMillen density-1 monomial trace limit
`(N + 1)⁻¹ tr(M_N(g)^k) → ∫_0^{2π} g(θ)^k dθ/(2π)` under `w.HasMomentRatioLimit`.

## Main declarations

- `Papers.arxiv_2412_00612.radialExtend`: angular extension `z ↦ g(arg z)` to `ℂ`.
- `Papers.arxiv_2412_00612.RadialMomentWeight.compressedToeplitzMatrix_radialExtend_apply`:
  matrix entry formula `ĝ(j - l) * momentWeight j l` for angular symbols.
- `Papers.arxiv_2412_00612.RadialMomentWeight`
  `.tendsto_normalized_trace_compressedToeplitzMatrix_radialExtend_pow`:
  density-1 monomial trace limit `(N + 1)⁻¹ tr(M_N(g)^k) → ∫_0^{2π} g(θ)^k dθ/(2π)`.

## Source correspondence

- `main.tex` (`arXiv:2412.00612v1`, Section 3: angular symbol matrix
  representation and density-1 monomial trace asymptotics in the proof of Theorem 3.4).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real Topology InnerProductSpace ComplexConjugate

open AddCircle Filter MeasureTheory Set Matrix

namespace Papers.arxiv_2412_00612

local instance instFactTwoPiPos''' : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_sum_finset {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Angular Symbols and Bourget–McMillen Density-1 Monomial Trace Limit -/

/-- Radial extension `z ↦ g(arg z)` of an angular function `g : AddCircle (2 * π) → ℝ` to `ℂ`. -/
def radialExtend (g : AddCircle (2 * π) → ℝ) : ℂ → ℝ :=
  fun z ↦ g (Complex.arg z : AddCircle (2 * π))

lemma radialExtend_apply (g : AddCircle (2 * π) → ℝ) (z : ℂ) :
    radialExtend g z = g (Complex.arg z : AddCircle (2 * π)) := rfl

lemma measurable_radialExtend {g : AddCircle (2 * π) → ℝ} (hg : Measurable g) :
    Measurable (radialExtend g) := by
  have hcont : Continuous (fun x : ℝ ↦ (x : AddCircle (2 * π))) := continuous_quotient_mk'
  exact hg.comp (hcont.measurable.comp Complex.measurable_arg)

lemma radialExtend_polarEval {r : ℝ} (hr : 0 < r) (θ : AddCircle (2 * π))
    (g : AddCircle (2 * π) → ℝ) :
    radialExtend g (polarEval r θ) = g θ := by
  rw [radialExtend_apply]; congr 1
  have hmem : θ ∈ ((↑) : ℝ → AddCircle (2 * π)) '' Set.Ioc (-π) (-π + 2 * π) := by
    rw [AddCircle.coe_image_Ioc_eq]; exact Set.mem_univ θ
  obtain ⟨t, ht, rfl⟩ := hmem
  rw [show -π + 2 * π = π by ring] at ht
  rw [polarEval_def]
  simp only [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp,
    div_self Real.two_pi_pos.ne', one_mul, Complex.exp_mul_I]
  rw [Complex.arg_mul_cos_add_sin_mul_I hr ⟨ht.1, ht.2⟩]

namespace RadialMomentWeight

variable (w : RadialMomentWeight)

/-- For an angular symbol `radialExtend g`, the `(j, l)` entry of `w.compressedToeplitzMatrix`
factorizes as `ĝ(j - l) * momentWeight j l`. -/
theorem compressedToeplitzMatrix_radialExtend_apply {g : AddCircle (2 * π) → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ θ : AddCircle (2 * π), |g θ| ≤ M)
    (N : ℕ) (j l : Fin (N + 1)) :
    (w.compressedToeplitzMatrix (radialExtend g) N) j l =
      fourierCoeff (fun θ ↦ (g θ : ℂ)) ((j : ℤ) - (l : ℤ)) * (w.momentWeight j l : ℂ) := by
  rw [compressedToeplitzMatrix_apply]
  have hint : Integrable (fun z : ℂ ↦ (radialExtend g z : ℂ) *
      (w.monomialFun l z * star (w.monomialFun j z))) w.diskMeasure :=
    w.integrable_symbol_mul_monomialFun (measurable_radialExtend hg_meas)
      (fun z _ ↦ hg_bdd _) l j
  rw [w.integral_diskMeasure_eq_polar hint]
  let denom : ℝ := Real.sqrt (w.moment (2 * (j : ℕ) + 1)) * Real.sqrt (w.moment (2 * (l : ℕ) + 1))
  have h_eval : ∀ r ∈ radialSet w.radius, ∀ θ : AddCircle (2 * π),
      (radialExtend g (polarEval r θ) : ℂ) *
        (w.monomialFun l (polarEval r θ) * star (w.monomialFun j (polarEval r θ))) =
      (((r ^ ((j : ℕ) + (l : ℕ)) / denom : ℝ) : ℂ)) *
        (fourier (-((j : ℤ) - (l : ℤ))) θ * (g θ : ℂ)) := by
    intro r hr θ; rw [radialExtend_polarEval hr.1 θ g]
    have hconj_c : conj (AddCircle.toCircle θ : ℂ) = (AddCircle.toCircle θ : ℂ)⁻¹ := by
      have hmul : (AddCircle.toCircle θ : ℂ) * conj (AddCircle.toCircle θ : ℂ) = 1 := by
        rw [Complex.mul_conj, ← Complex.ofReal_one]
        congr 1; exact Circle.normSq_coe (AddCircle.toCircle θ)
      exact (mul_eq_one_iff_eq_inv₀ (Circle.coe_ne_zero _)).mp (by rw [mul_comm]; exact hmul)
    have hf : fourier (-((j : ℤ) - (l : ℤ))) θ =
        (AddCircle.toCircle θ : ℂ) ^ (l : ℕ) * (conj (AddCircle.toCircle θ : ℂ)) ^ (j : ℕ) := by
      rw [show -((j : ℤ) - (l : ℤ)) = (l : ℤ) + -(j : ℤ) by ring, fourier_apply, add_zsmul,
        toCircle_add, Circle.coe_mul, natCast_zsmul, toCircle_nsmul, Circle.coe_pow,
        neg_smul, toCircle_neg, Circle.coe_inv, natCast_zsmul, toCircle_nsmul,
        Circle.coe_pow, ← inv_pow, hconj_c]
    rw [polarEval_def]
    simp only [monomialFun_apply, mul_pow, Complex.star_def, denom]
    rw [map_div₀ (starRingEnd ℂ), map_mul (starRingEnd ℂ), Complex.conj_ofReal,
      map_pow (starRingEnd ℂ), Complex.conj_ofReal, hf]
    push_cast; rw [map_pow (starRingEnd ℂ)]; ring
  have h_radial : ∀ r ∈ radialSet w.radius,
      (r * w.density r) • (∫ θ : AddCircle (2 * π), (radialExtend g (polarEval r θ) : ℂ) *
        (w.monomialFun l (polarEval r θ) * star (w.monomialFun j (polarEval r θ)))
        ∂(haarAddCircle (T := 2 * π))) =
      fourierCoeff (fun θ ↦ (g θ : ℂ)) ((j : ℤ) - (l : ℤ)) *
        (((r ^ ((j : ℕ) + (l : ℕ) + 1) * w.density r) / denom : ℝ) : ℂ) := by
    intro r hr
    have hcongr : (∫ θ : AddCircle (2 * π), (radialExtend g (polarEval r θ) : ℂ) *
        (w.monomialFun l (polarEval r θ) * star (w.monomialFun j (polarEval r θ)))
        ∂(haarAddCircle (T := 2 * π))) =
        (((r ^ ((j : ℕ) + (l : ℕ)) / denom : ℝ) : ℂ)) *
        fourierCoeff (fun θ ↦ (g θ : ℂ)) ((j : ℤ) - (l : ℤ)) := by
      simp_rw [h_eval r hr]; rw [integral_const_mul]; rfl
    rw [hcongr, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      show r * w.density r * (r ^ ((j : ℕ) + (l : ℕ)) / denom) =
        (r ^ ((j : ℕ) + (l : ℕ) + 1) * w.density r) / denom by rw [pow_succ']; ring, mul_comm]
  rw [setIntegral_congr_fun (measurableSet_radialSet w.radius) h_radial]
  have hint_rad : IntegrableOn (fun r : ℝ ↦
      (r ^ ((j : ℕ) + (l : ℕ) + 1) * w.density r) / denom) (radialSet w.radius) volume :=
    (w.integrable_moment ((j : ℕ) + (l : ℕ) + 1)).div_const _
  rw [integral_const_mul, integral_complex_ofReal, integral_div,
    ← w.moment_eq ((j : ℕ) + (l : ℕ) + 1)]; rfl

private lemma integral_fourier_eq_ite (m : ℤ) :
    (∫ θ : AddCircle (2 * π), fourier m θ ∂(haarAddCircle (T := 2 * π))) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have horth := orthonormal_fourier (T := 2 * π)
    have h0 : ⟪fourierLp (T := 2 * π) 2 (-m), fourierLp (T := 2 * π) 2 0⟫_ℂ = 0 :=
      horth.2 (neg_ne_zero.mpr hm)
    rw [L2.inner_def] at h0
    have hae0 : (fun θ : AddCircle (2 * π) ↦
        ⟪(fourierLp (T := 2 * π) 2 (-m)) θ, (fourierLp (T := 2 * π) 2 0) θ⟫_ℂ) =ᵐ[haarAddCircle]
        fun θ : AddCircle (2 * π) ↦ fourier m θ := by
      filter_upwards [coeFn_fourierLp (T := 2 * π) 2 (-m),
        coeFn_fourierLp (T := 2 * π) 2 0] with θ h1 h2
      rw [h1, h2]; simp [RCLike.inner_apply]
    rwa [integral_congr_ae hae0] at h0

private lemma fourierCoeff_trigPoly {D : ℕ} {c : ℤ → ℂ} {Q : AddCircle (2 * π) → ℝ}
    (hQ : ∀ θ : AddCircle (2 * π),
      (Q θ : ℂ) = ∑ m ∈ Finset.Icc (-D : ℤ) D, c m * fourier m θ) (m : ℤ) :
    fourierCoeff (fun θ ↦ (Q θ : ℂ)) m = if m ∈ Finset.Icc (-D : ℤ) D then c m else 0 := by
  simp_rw [fourierCoeff, smul_eq_mul, hQ, Finset.mul_sum]
  rw [integral_sum_finset (Finset.Icc (-D : ℤ) D) fun d _ ↦
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)]
  have hterm : ∀ d ∈ Finset.Icc (-D : ℤ) D,
      (∫ θ : AddCircle (2 * π), fourier (-m) θ * (c d * fourier d θ)
        ∂(haarAddCircle (T := 2 * π))) = if m = d then c d else 0 := fun d _ ↦ by
    have hmul : ∀ θ : AddCircle (2 * π),
        fourier (-m) θ * (c d * fourier d θ) = c d * fourier (d + -m) θ := fun θ ↦ by
      rw [mul_left_comm, ← fourier_add, add_comm d (-m)]
    simp_rw [hmul, integral_const_mul, integral_fourier_eq_ite]
    split_ifs with h1 h2 h2
    · simp
    · omega
    · omega
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

private def validSteps (D k : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-D : ℤ) D).filter (fun s ↦ ∑ r : Fin k, s r = 0)

private lemma integral_trigPoly_pow {D : ℕ} {c : ℤ → ℂ} {Q : AddCircle (2 * π) → ℝ}
    (hQ : ∀ θ : AddCircle (2 * π),
      (Q θ : ℂ) = ∑ m ∈ Finset.Icc (-D : ℤ) D, c m * fourier m θ) (k : ℕ) :
    (∫ θ : AddCircle (2 * π), (Q θ : ℂ) ^ k ∂(haarAddCircle (T := 2 * π))) =
      ∑ s ∈ validSteps D k, ∏ r : Fin k, c (s r) := by
  simp_rw [hQ, Finset.sum_pow']
  rw [integral_sum_finset (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-D : ℤ) D) fun s _ ↦
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)]
  have hprod_fourier : ∀ (s : Fin k → ℤ) (θ : AddCircle (2 * π)),
      (∏ r : Fin k, fourier (s r) θ) = fourier (∑ r : Fin k, s r) θ := by
    intro s θ; induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih, ← fourier_add, add_comm]
  have hterm : ∀ s ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-D : ℤ) D),
      (∫ θ : AddCircle (2 * π), ∏ r : Fin k, c (s r) * fourier (s r) θ
        ∂(haarAddCircle (T := 2 * π))) =
      if ∑ r : Fin k, s r = 0 then ∏ r : Fin k, c (s r) else 0 := fun s _ ↦ by
    have hprod : ∀ θ : AddCircle (2 * π), (∏ r : Fin k, c (s r) * fourier (s r) θ) =
        (∏ r : Fin k, c (s r)) * fourier (∑ r : Fin k, s r) θ := fun θ ↦ by
      rw [Finset.prod_mul_distrib, hprod_fourier]
    simp_rw [hprod, integral_const_mul, integral_fourier_eq_ite]; split_ifs with h <;> simp
  rw [Finset.sum_congr rfl hterm, validSteps, Finset.sum_filter]

private lemma tendsto_momentWeight_shift (hmom : w.HasMomentRatioLimit) (a b : ℕ) :
    Tendsto (fun l : ℕ ↦ w.momentWeight (l + a) (l + b)) atTop (𝓝 1) := by
  by_cases hab : b ≤ a
  · refine ((hmom (a - b)).comp (tendsto_add_atTop_nat b)).congr fun l ↦ ?_
    dsimp only [Function.comp_apply]; rw [show l + b + (a - b) = l + a by omega]
  · refine ((hmom (b - a)).comp (tendsto_add_atTop_nat a)).congr fun l ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show l + a + (b - a) = l + b by omega, w.momentWeight_symm]

private lemma matrix_pow_apply_eq_sum_paths {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (k : ℕ) (x y : m) :
    (A ^ k) x y = ∑ j : Fin (k + 1) → m,
      if j 0 = x ∧ j (Fin.last k) = y then ∏ r : Fin k, A (j r.castSucc) (j r.succ) else 0 := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have huniq : (∑ j : Fin 1 → m, if j 0 = x ∧ j 0 = y then (1 : ℂ) else 0) =
        if x = y then 1 else 0 := by
      rw [Finset.sum_eq_single (fun _ ↦ x)]
      · simp
      · intro j _ hj; simp [show j 0 ≠ x from fun h ↦ hj (funext fun r ↦ by fin_cases r; exact h)]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simpa using huniq.symm
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih x]
    have heq : (∑ z : m, (∑ j : Fin (k + 1) → m,
          if j 0 = x ∧ j (Fin.last k) = z then
            ∏ r : Fin k, A (j r.castSucc) (j r.succ) else 0) * A z y) =
        ∑ p : m × (Fin (k + 1) → m), if p.2 0 = x ∧ p.1 = y then
          (∏ r : Fin k, A (p.2 r.castSucc) (p.2 r.succ)) * A (p.2 (Fin.last k)) p.1 else 0 := by
      have hlhs : (∑ z : m, (∑ j : Fin (k + 1) → m,
            if j 0 = x ∧ j (Fin.last k) = z then
              ∏ r : Fin k, A (j r.castSucc) (j r.succ) else 0) * A z y) =
          ∑ j : Fin (k + 1) → m, if j 0 = x then
            (∏ r : Fin k, A (j r.castSucc) (j r.succ)) * A (j (Fin.last k)) y else 0 := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj0 : j 0 = x
        · simp only [hj0, true_and]
          rw [Finset.sum_eq_single (j (Fin.last k))]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · intro hz; exact False.elim (hz (Finset.mem_univ _))
        · simp [hj0]
      have hrhs : (∑ p : m × (Fin (k + 1) → m), if p.2 0 = x ∧ p.1 = y then
            (∏ r : Fin k, A (p.2 r.castSucc) (p.2 r.succ)) * A (p.2 (Fin.last k)) p.1 else 0) =
          ∑ j : Fin (k + 1) → m, if j 0 = x then
            (∏ r : Fin k, A (j r.castSucc) (j r.succ)) * A (j (Fin.last k)) y else 0 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj0 : j 0 = x
        · simp only [hj0, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp [hj0]
      exact hlhs.trans hrhs.symm
    rw [heq]
    let e := Fin.snocEquiv (fun _ : Fin (k + 2) ↦ m)
    let g : (Fin (k + 2) → m) → ℂ := fun j ↦
      if j 0 = x ∧ j (Fin.last (k + 1)) = y then ∏ r : Fin (k + 1), A (j r.castSucc) (j r.succ)
      else 0
    rw [← Equiv.sum_comp e g]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [g, e, Fin.snocEquiv_apply]
    let j' : Fin (k + 2) → m := Fin.snoc p.2 p.1
    have hj'0 : j' (0 : Fin (k + 1)).castSucc = p.2 0 :=
      Fin.snoc_castSucc (n := k + 1) (α := fun _ : Fin (k + 2) ↦ m) p.1 p.2 (0 : Fin (k + 1))
    have hj'last : j' (Fin.last (k + 1)) = p.1 :=
      Fin.snoc_last (n := k + 1) (α := fun _ : Fin (k + 2) ↦ m) p.1 p.2
    have hj'prod : (∏ r : Fin (k + 1), A (j' r.castSucc) (j' r.succ)) =
        (∏ r : Fin k, A (p.2 r.castSucc) (p.2 r.succ)) * A (p.2 (Fin.last k)) p.1 := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have h1 : j' r.castSucc.castSucc = p.2 r.castSucc :=
          Fin.snoc_castSucc (n := k + 1) (α := fun _ : Fin (k + 2) ↦ m) p.1 p.2 r.castSucc
        have h2 : j' r.castSucc.succ = p.2 r.succ :=
          Fin.snoc_castSucc (n := k + 1) (α := fun _ : Fin (k + 2) ↦ m) p.1 p.2 r.succ
        rw [h1, h2]
      · have h1 : j' (Fin.last k).castSucc = p.2 (Fin.last k) :=
          Fin.snoc_castSucc (n := k + 1) (α := fun _ : Fin (k + 2) ↦ m) p.1 p.2 (Fin.last k)
        have h2 : j' (Fin.last k).succ = p.1 :=
          Fin.snoc_last (n := k + 1) (α := fun _ : Fin (k + 2) ↦ m) p.1 p.2
        rw [h1, h2]
    change (if p.2 0 = x ∧ p.1 = y then
        (∏ r : Fin k, A (p.2 r.castSucc) (p.2 r.succ)) * A (p.2 (Fin.last k)) p.1 else 0) =
      if j' (0 : Fin (k + 1)).castSucc = x ∧ j' (Fin.last (k + 1)) = y then
        ∏ r : Fin (k + 1), A (j' r.castSucc) (j' r.succ) else 0
    rw [hj'0, hj'last, hj'prod]

private lemma trace_matrix_pow_eq_sum_closed_paths {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (k : ℕ) :
    Matrix.trace (A ^ k) = ∑ j : Fin (k + 1) → m,
      if j 0 = j (Fin.last k) then ∏ r : Fin k, A (j r.castSucc) (j r.succ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, matrix_pow_apply_eq_sum_paths]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j 0 = j (Fin.last k)
  · rw [Finset.sum_eq_single (j 0)]
    · simp [h]
    · intro x _ hx; simp [Ne.symm hx]
    · intro hx; exact False.elim (hx (Finset.mem_univ _))
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hx
    · exact False.elim (h (hx.1.trans hx.2.symm))
    · rfl

private noncomputable def walkFromStep {D k : ℕ} (s : validSteps D k) (j₀ : ℕ) : Fin (k + 1) → ℤ :=
  fun r ↦ (j₀ : ℤ) - ∑ u ∈ Finset.univ.filter (fun u : Fin k ↦ u.1 < r.1), s.1 u

private lemma walkFromStep_zero {D k : ℕ} (s : validSteps D k) (j₀ : ℕ) :
    walkFromStep s j₀ 0 = j₀ := by simp [walkFromStep]

private lemma walkFromStep_last {D k : ℕ} (s : validSteps D k) (j₀ : ℕ) :
    walkFromStep s j₀ (Fin.last k) = j₀ := by
  have hall : Finset.univ.filter (fun u : Fin k ↦ u.1 < (Fin.last k).1) = Finset.univ := by
    ext u; simp
  have hsum0 : ∑ u : Fin k, s.1 u = 0 := (Finset.mem_filter.mp s.2).2
  simp [walkFromStep, hsum0]

private lemma walkFromStep_sub_succ {D k : ℕ} (s : validSteps D k) (j₀ : ℕ) (r : Fin k) :
    walkFromStep s j₀ r.castSucc - walkFromStep s j₀ r.succ = s.1 r := by
  simp only [walkFromStep]
  have hsplit : Finset.univ.filter (fun u : Fin k ↦ u.1 < r.succ.1) =
      insert r (Finset.univ.filter (fun u : Fin k ↦ u.1 < r.castSucc.1)) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; ring

private lemma walkFromStep_bounds {D k : ℕ} (s : validSteps D k) (j₀ : ℕ) (r : Fin (k + 1)) :
    (j₀ : ℤ) - (k * D : ℕ) ≤ walkFromStep s j₀ r ∧
      walkFromStep s j₀ r ≤ (j₀ : ℤ) + (k * D : ℕ) := by
  have hs_mem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp s.2).1
  have hcard : (Finset.univ.filter (fun u : Fin k ↦ u.1 < r.1)).card ≤ k := by
    simpa using Finset.card_le_univ (Finset.univ.filter (fun u : Fin k ↦ u.1 < r.1))
  have habs : |∑ u ∈ Finset.univ.filter (fun u : Fin k ↦ u.1 < r.1), s.1 u| ≤ (k * D : ℕ) := by
    calc |∑ u ∈ Finset.univ.filter (fun u : Fin k ↦ u.1 < r.1), s.1 u|
        ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin k ↦ u.1 < r.1), |s.1 u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.univ.filter (fun u : Fin k ↦ u.1 < r.1), (D : ℤ) :=
          Finset.sum_le_sum fun u _ ↦ abs_le.mpr (Finset.mem_Icc.mp (hs_mem u))
      _ = ((Finset.univ.filter (fun u : Fin k ↦ u.1 < r.1)).card : ℤ) * D := by simp
      _ ≤ (k : ℤ) * D := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard) (Nat.cast_nonneg D)
      _ = (k * D : ℕ) := by push_cast; ring
  have hle := abs_le.mp habs
  simp only [walkFromStep]; exact ⟨by linarith, by linarith⟩

private lemma trace_trigPoly_pow_eq_sum_validSteps {D : ℕ} {c : ℤ → ℂ} {Q : AddCircle (2 * π) → ℝ}
    {M : ℝ} (hQ_meas : Measurable Q) (hQ_bdd : ∀ θ : AddCircle (2 * π), |Q θ| ≤ M)
    (hQ : ∀ θ : AddCircle (2 * π),
      (Q θ : ℂ) = ∑ m ∈ Finset.Icc (-D : ℤ) D, c m * fourier m θ) (N k : ℕ) :
    Matrix.trace ((w.compressedToeplitzMatrix (radialExtend Q) N) ^ k) =
      ∑ s : validSteps D k, ∑ j₀ ∈ Finset.range (N + 1),
        if ∀ r : Fin (k + 1), 0 ≤ walkFromStep s j₀ r ∧ walkFromStep s j₀ r ≤ (N : ℤ) then
          (∏ r : Fin k, c (s.1 r)) *
            ∏ r : Fin k, (w.momentWeight (Int.toNat (walkFromStep s j₀ r.castSucc))
              (Int.toNat (walkFromStep s j₀ r.succ)) : ℂ)
        else 0 := by
  let A := w.compressedToeplitzMatrix (radialExtend Q) N
  change Matrix.trace (A ^ k) = _
  rw [trace_matrix_pow_eq_sum_closed_paths]
  let validPaths : Finset (Fin (k + 1) → Fin (N + 1)) := Finset.univ.filter fun j ↦
    j 0 = j (Fin.last k) ∧ ∀ r : Fin k, (j r.castSucc : ℤ) - (j r.succ : ℤ) ∈ Finset.Icc (-D : ℤ) D
  have hfilter_paths : (∑ j : Fin (k + 1) → Fin (N + 1),
        if j 0 = j (Fin.last k) then ∏ r : Fin k, A (j r.castSucc) (j r.succ) else 0) =
      ∑ j ∈ validPaths, ∏ r : Fin k, A (j r.castSucc) (j r.succ) := by
    dsimp only [validPaths]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2 h2
    · rfl
    · push Not at h2; obtain ⟨r₀, hr₀⟩ := h2 h1
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_; dsimp only [A]
      rw [w.compressedToeplitzMatrix_radialExtend_apply hQ_meas hQ_bdd, fourierCoeff_trigPoly hQ]
      simp [hr₀]
    · exact False.elim (h1 h2.1)
    · rfl
  rw [hfilter_paths]
  let validPairs : Finset ((validSteps D k) × Fin (N + 1)) := Finset.univ.filter fun p ↦
    ∀ r : Fin (k + 1), 0 ≤ walkFromStep p.1 (p.2 : ℕ) r ∧ walkFromStep p.1 (p.2 : ℕ) r ≤ (N : ℤ)
  have hsum_pairs : (∑ s : validSteps D k, ∑ j₀ ∈ Finset.range (N + 1),
        if ∀ r : Fin (k + 1), 0 ≤ walkFromStep s j₀ r ∧ walkFromStep s j₀ r ≤ (N : ℤ) then
          (∏ r : Fin k, c (s.1 r)) *
            ∏ r : Fin k, (w.momentWeight (Int.toNat (walkFromStep s j₀ r.castSucc))
              (Int.toNat (walkFromStep s j₀ r.succ)) : ℂ) else 0) =
      ∑ p ∈ validPairs, (∏ r : Fin k, c (p.1.1 r)) *
        ∏ r : Fin k, (w.momentWeight (Int.toNat (walkFromStep p.1 (p.2 : ℕ) r.castSucc))
          (Int.toNat (walkFromStep p.1 (p.2 : ℕ) r.succ)) : ℂ) := by
    dsimp only [validPairs]; rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum_pairs]
  refine (Finset.sum_bij (s := validPairs) (t := validPaths)
    (i := fun p hp ↦ fun r : Fin (k + 1) ↦
      (⟨Int.toNat (walkFromStep p.1 (p.2 : ℕ) r), by
        have hr := (Finset.mem_filter.mp hp).2 r; omega⟩ : Fin (N + 1)))
    (hi := fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      dsimp only [validPaths]; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · ext; simp [walkFromStep_zero, walkFromStep_last]
      · intro r; have h0 := hp' r.castSucc; have h1 := hp' r.succ
        have hstep := walkFromStep_sub_succ p.1 (p.2 : ℕ) r
        have hsub : ((Int.toNat (walkFromStep p.1 (p.2 : ℕ) r.castSucc) : ℤ) -
            (Int.toNat (walkFromStep p.1 (p.2 : ℕ) r.succ) : ℤ)) = p.1.1 r := by omega
        rw [hsub]; exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp p.1.2).1 r)
    (i_inj := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hp₁' := (Finset.mem_filter.mp hp₁).2; have hp₂' := (Finset.mem_filter.mp hp₂).2
      have hj0 : p₁.2 = p₂.2 := by
        have h0 := congr_arg Fin.val (congr_fun heq 0); dsimp only at h0
        rw [walkFromStep_zero, walkFromStep_zero, Int.toNat_natCast, Int.toNat_natCast] at h0
        exact Fin.ext h0
      have hs : p₁.1 = p₂.1 := by
        ext r; have hrc := congr_arg Fin.val (congr_fun heq r.castSucc)
        have hrs := congr_arg Fin.val (congr_fun heq r.succ); dsimp only at hrc hrs
        have h1 := hp₁' r.castSucc; have h2 := hp₁' r.succ
        have h3 := hp₂' r.castSucc; have h4 := hp₂' r.succ
        have hs1 := walkFromStep_sub_succ p₁.1 (p₁.2 : ℕ) r
        have hs2 := walkFromStep_sub_succ p₂.1 (p₂.2 : ℕ) r; omega
      exact Prod.ext hs hj0)
    (i_surj := fun j hj ↦ by
      dsimp only [validPaths] at hj; obtain ⟨_, hj0last, hjstep⟩ := Finset.mem_filter.mp hj
      have htel : ∀ (g : Fin k → ℤ) (hg : ∀ r, g r = (j r.castSucc : ℤ) - (j r.succ : ℤ))
          (p : ℕ) (hp : p ≤ k), (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < p), g r) =
          (j 0 : ℤ) - (j ⟨p, by omega⟩ : ℤ) := by
        intro g hg p hp; induction p with
        | zero => simp
        | succ p ih =>
          have hsplit : Finset.univ.filter (fun r : Fin k ↦ r.1 < p + 1) =
              insert ⟨p, by omega⟩ (Finset.univ.filter (fun r : Fin k ↦ r.1 < p)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih (by omega), hg]
          simp only [Fin.castSucc_mk, Fin.succ_mk]; ring
      let s : validSteps D k := ⟨fun r ↦ (j r.castSucc : ℤ) - (j r.succ : ℤ), by
        rw [validSteps, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun r ↦ hjstep r, ?_⟩
        have hall : Finset.univ.filter (fun r : Fin k ↦ r.1 < k) = Finset.univ := by ext r; simp
        rw [← hall, htel _ (fun _ ↦ rfl) k le_rfl]
        exact sub_eq_zero.mpr (congr_arg (fun x : Fin (N + 1) ↦ (x : ℤ)) hj0last)⟩
      have hwalk_eq : ∀ r : Fin (k + 1), walkFromStep s (j 0 : ℕ) r = (j r : ℤ) := fun r ↦ by
        simp only [walkFromStep]; rw [htel _ (fun _ ↦ rfl) r.1 (by omega)]; ring
      refine ⟨(s, j 0), ?_, ?_⟩
      · dsimp only [validPairs]; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun r ↦ ?_⟩
        rw [hwalk_eq r]; exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp (j r).2)⟩
      · ext r; dsimp only; rw [hwalk_eq r, Int.toNat_natCast])
    (h := fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_; dsimp only [A]
      rw [w.compressedToeplitzMatrix_radialExtend_apply hQ_meas hQ_bdd, fourierCoeff_trigPoly hQ]
      have hs_mem : p.1.1 r ∈ Finset.Icc (-D : ℤ) D :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp p.1.2).1 r
      have h0 := hp' r.castSucc; have h1 := hp' r.succ
      have hstep := walkFromStep_sub_succ p.1 (p.2 : ℕ) r
      have hsub : ((Int.toNat (walkFromStep p.1 (p.2 : ℕ) r.castSucc) : ℤ) -
          (Int.toNat (walkFromStep p.1 (p.2 : ℕ) r.succ) : ℤ)) = p.1.1 r := by omega
      rw [hsub]; simp [hs_mem])).symm

private lemma tendsto_normalized_trace_trigPoly_pow (hmom : w.HasMomentRatioLimit)
    {D : ℕ} {c : ℤ → ℂ} {Q : AddCircle (2 * π) → ℝ}
    (hQ : ∀ θ : AddCircle (2 * π),
      (Q θ : ℂ) = ∑ m ∈ Finset.Icc (-D : ℤ) D, c m * fourier m θ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace ((w.compressedToeplitzMatrix (radialExtend Q) N) ^ k))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), (Q θ : ℂ) ^ k ∂(haarAddCircle (T := 2 * π)))) := by
  rw [integral_trigPoly_pow hQ k]
  have hQ_cont : Continuous Q := Complex.continuous_re.comp
    (show Continuous (fun θ : AddCircle (2 * π) ↦ (Q θ : ℂ)) by simp_rw [hQ]; fun_prop)
  obtain ⟨M, hM_bdd⟩ := (isCompact_univ (X := AddCircle (2 * π))).exists_bound_of_continuousOn
    hQ_cont.continuousOn
  have hQ_bdd : ∀ θ : AddCircle (2 * π), |Q θ| ≤ M := fun θ ↦ by
    simpa [Real.norm_eq_abs] using hM_bdd θ (mem_univ θ)
  let K₀ : ℕ := k * D
  let coeffProd : validSteps D k → ℂ := fun s ↦ ∏ r : Fin k, c (s.1 r)
  let weightProd : validSteps D k → ℕ → ℂ := fun s j₀ ↦
    ∏ r : Fin k, (w.momentWeight (Int.toNat (walkFromStep s j₀ r.castSucc))
      (Int.toNat (walkFromStep s j₀ r.succ)) : ℂ)
  have hweight_lim : ∀ s : validSteps D k,
      Tendsto (fun j₀ : ℕ ↦ coeffProd s * weightProd s j₀) atTop (𝓝 (coeffProd s)) := fun s ↦ by
    have hprod : Tendsto (fun j₀ : ℕ ↦ weightProd s j₀) atTop (𝓝 (∏ _ : Fin k, (1 : ℂ))) := by
      refine tendsto_prod_finset Finset.univ fun r _ ↦ ?_
      let a : ℕ := Int.toNat (walkFromStep s K₀ r.castSucc)
      let b : ℕ := Int.toNat (walkFromStep s K₀ r.succ)
      have ha_ev : ∀ᶠ j₀ : ℕ in atTop,
          Int.toNat (walkFromStep s j₀ r.castSucc) = (j₀ - K₀) + a := by
        filter_upwards [eventually_ge_atTop K₀] with j₀ hj₀
        have hbnd := (walkFromStep_bounds s K₀ r.castSucc).1
        rw [show walkFromStep s j₀ r.castSucc =
          ((j₀ - K₀ : ℕ) : ℤ) + walkFromStep s K₀ r.castSucc by
          simp only [walkFromStep]; omega]; omega
      have hb_ev : ∀ᶠ j₀ : ℕ in atTop, Int.toNat (walkFromStep s j₀ r.succ) = (j₀ - K₀) + b := by
        filter_upwards [eventually_ge_atTop K₀] with j₀ hj₀
        have hbnd := (walkFromStep_bounds s K₀ r.succ).1
        rw [show walkFromStep s j₀ r.succ = ((j₀ - K₀ : ℕ) : ℤ) + walkFromStep s K₀ r.succ by
          simp only [walkFromStep]; omega]; omega
      have hshift : Tendsto (fun j₀ : ℕ ↦ j₀ - K₀) atTop atTop :=
        tendsto_atTop_atTop.mpr fun B ↦ ⟨B + K₀, fun j₀ hj₀ ↦ by omega⟩
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((w.tendsto_momentWeight_shift hmom a b).comp hshift)).congr' ?_
      filter_upwards [ha_ev, hb_ev] with j₀ hja hjb
      dsimp only [Function.comp_apply]; rw [hja, hjb]
    rw [Finset.prod_const_one] at hprod; simpa using hprod.const_mul (coeffProd s)
  have hces := tendsto_cesaro (tendsto_sum_finset Finset.univ fun s _ ↦ hweight_lim s)
  rw [Metric.tendsto_atTop] at hces ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hces (ε / 2) (half_pos hε)
  let B_const : ℝ := ∑ s : validSteps D k, ‖coeffProd s‖
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (K₀ : ℝ) * B_const / ε + 2 * K₀)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  let trN : ℂ := ((N + 1 : ℝ)⁻¹) •
    Matrix.trace ((w.compressedToeplitzMatrix (radialExtend Q) N) ^ k)
  let cesN : ℂ := ((N + 1 : ℝ)⁻¹) • ∑ j₀ ∈ Finset.range (N + 1),
    ∑ s : validSteps D k, coeffProd s * weightProd s j₀
  let limC : ℂ := ∑ s : validSteps D k, coeffProd s
  have hbdry_bound : ‖trN - cesN‖ < ε / 2 := by
    dsimp only [trN, cesN]
    rw [w.trace_trigPoly_pow_eq_sum_validSteps hQ_cont.measurable hQ_bdd hQ N k,
      Finset.sum_comm, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
    have hweight_le_one : ∀ (s : validSteps D k) (j₀ : ℕ),
        ‖coeffProd s * weightProd s j₀‖ ≤ ‖coeffProd s‖ := fun s j₀ ↦ by
      dsimp only [coeffProd, weightProd]; rw [norm_mul, norm_prod, norm_prod]
      have hprod1 : ∏ r : Fin k, ‖(w.momentWeight (Int.toNat (walkFromStep s j₀ r.castSucc))
          (Int.toNat (walkFromStep s j₀ r.succ)) : ℂ)‖ ≤ 1 := by
        induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha]
          have ha1 : ‖(w.momentWeight (Int.toNat (walkFromStep s j₀ a.castSucc))
              (Int.toNat (walkFromStep s j₀ a.succ)) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (w.momentWeight_nonneg _ _)]
            exact w.momentWeight_le_one _ _
          exact (mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans
            ((mul_le_mul_of_nonneg_right ha1 zero_le_one).trans (one_mul _).le)
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod1
    let bdrySet : Finset ℕ := (Finset.range (N + 1)).filter fun j₀ ↦ j₀ < K₀ ∨ N - K₀ < j₀
    have hbdry_card : (bdrySet.card : ℝ) ≤ 2 * K₀ := by
      have hsub : bdrySet ⊆ Finset.range K₀ ∪ Finset.Ico (N + 1 - K₀) (N + 1) := by
        intro j₀ hj₀; simp only [bdrySet, Finset.mem_filter, Finset.mem_range] at hj₀
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        rcases hj₀.2 with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, hj₀.1⟩
      have hcard_le : bdrySet.card ≤ K₀ + K₀ :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (by rw [Finset.card_range, Nat.card_Ico]; omega))
      exact_mod_cast (by omega : bdrySet.card ≤ 2 * K₀)
    have hfilter_eq : (∑ j₀ ∈ Finset.range (N + 1),
          ((∑ s : validSteps D k,
              if ∀ r : Fin (k + 1), 0 ≤ walkFromStep s j₀ r ∧ walkFromStep s j₀ r ≤ (N : ℤ) then
                coeffProd s * weightProd s j₀ else 0) -
            ∑ s : validSteps D k, coeffProd s * weightProd s j₀)) =
        ∑ j₀ ∈ bdrySet, ((∑ s : validSteps D k,
              if ∀ r : Fin (k + 1), 0 ≤ walkFromStep s j₀ r ∧ walkFromStep s j₀ r ≤ (N : ℤ) then
                coeffProd s * weightProd s j₀ else 0) -
            ∑ s : validSteps D k, coeffProd s * weightProd s j₀) := by
      dsimp only [bdrySet]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
      split_ifs with h
      · rfl
      · rw [Finset.mem_range] at hj₀; push Not at h; obtain ⟨hge, hle⟩ := h
        have hall : ∀ s : validSteps D k, ∀ r : Fin (k + 1),
            0 ≤ walkFromStep s j₀ r ∧ walkFromStep s j₀ r ≤ (N : ℤ) := fun s r ↦ by
          obtain ⟨hb1, hb2⟩ := walkFromStep_bounds s j₀ r; dsimp [K₀] at hge hle hb1 hb2; omega
        simp [hall]
    have hsum_bdry : ‖∑ j₀ ∈ Finset.range (N + 1),
        ((∑ s : validSteps D k,
            if ∀ r : Fin (k + 1), 0 ≤ walkFromStep s j₀ r ∧ walkFromStep s j₀ r ≤ (N : ℤ) then
              coeffProd s * weightProd s j₀ else 0) -
          ∑ s : validSteps D k, coeffProd s * weightProd s j₀)‖ ≤
        (2 * (K₀ : ℝ)) * B_const := by
      rw [hfilter_eq]
      calc ‖∑ j₀ ∈ bdrySet, _‖ ≤ ∑ j₀ ∈ bdrySet, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ bdrySet, B_const := by
            refine Finset.sum_le_sum fun j₀ _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            calc ‖∑ s : validSteps D k, _‖ ≤ ∑ s : validSteps D k, ‖_‖ := norm_sum_le _ _
              _ ≤ ∑ s : validSteps D k, ‖coeffProd s‖ := by
                  refine Finset.sum_le_sum fun s _ ↦ ?_
                  split_ifs
                  · simp only [sub_self, norm_zero]; exact norm_nonneg _
                  · simpa using hweight_le_one s j₀
              _ = B_const := rfl
        _ = (bdrySet.card : ℝ) * B_const := by simp
        _ ≤ (2 * (K₀ : ℝ)) * B_const :=
            mul_le_mul_of_nonneg_right hbdry_card (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hN_gt : 4 * (K₀ : ℝ) * B_const / ε < N + 1 := by
      have : (N₂ : ℝ) ≤ N := Nat.cast_le.mpr (le_trans (le_max_right _ _) hN)
      linarith [show (0 : ℝ) ≤ 2 * K₀ by positivity]
    calc (N + 1 : ℝ)⁻¹ * ‖∑ j₀ ∈ Finset.range (N + 1), _‖
        ≤ (N + 1 : ℝ)⁻¹ * ((2 * (K₀ : ℝ)) * B_const) :=
          mul_le_mul_of_nonneg_left hsum_bdry (inv_nonneg.mpr hN1_pos.le)
      _ < ε / 2 := by
          rw [inv_mul_eq_div, div_lt_iff₀ hN1_pos]
          have hmul := (div_lt_iff₀ hε).mp hN_gt; linarith
  rw [dist_eq_norm]
  change ‖trN - ∑ s ∈ validSteps D k, ∏ r : Fin k, c (s r)‖ < ε
  rw [(Finset.sum_coe_sort (validSteps D k) (fun s ↦ ∏ r : Fin k, c (s r))).symm]
  calc ‖trN - limC‖ ≤ ‖trN - cesN‖ + ‖cesN - limC‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hbdry_bound (by
        simpa [dist_eq_norm, cesN, limC, Real.norm_eq_abs] using
          hN₁ N (le_trans (le_max_left _ _) hN))
    _ = ε := add_halves ε

private def fejerKernel (D : ℕ) (t : AddCircle (2 * π)) : ℝ :=
  ((D + 1 : ℝ)⁻¹) * ‖∑ n ∈ Finset.range (D + 1), fourier (n : ℤ) t‖ ^ 2

private lemma fejerKernel_nonneg (D : ℕ) (t : AddCircle (2 * π)) :
    0 ≤ fejerKernel D t := by unfold fejerKernel; positivity

private lemma fejerKernel_eq_sum (D : ℕ) (t : AddCircle (2 * π)) :
    (fejerKernel D t : ℂ) =
      ∑ d ∈ Finset.Icc (-D : ℤ) D,
        (((D + 1 - d.natAbs : ℕ) : ℂ) / (D + 1 : ℂ)) * fourier d t := by
  have hsq : ((‖∑ n ∈ Finset.range (D + 1), fourier (n : ℤ) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
        fourier ((p.1 : ℤ) - (p.2 : ℤ)) t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hconj : starRingEnd ℂ (fourier (p.2 : ℤ) t) = fourier (-(p.2 : ℤ)) t := by
      have hmul : fourier (p.2 : ℤ) t * starRingEnd ℂ (fourier (p.2 : ℤ) t) = 1 := by
        rw [Complex.mul_conj, ← Complex.ofReal_one]
        congr 1; exact Circle.normSq_coe (AddCircle.toCircle _)
      have hinv : starRingEnd ℂ (fourier (p.2 : ℤ) t) = (fourier (p.2 : ℤ) t)⁻¹ :=
        (mul_eq_one_iff_eq_inv₀ (Circle.coe_ne_zero _)).mp (by rw [mul_comm]; exact hmul)
      rw [hinv, fourier_apply, fourier_apply, neg_smul, toCircle_neg, Circle.coe_inv]
    rw [hconj, ← fourier_add, sub_eq_add_neg]
  have hfib : (∑ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
        fourier ((p.1 : ℤ) - (p.2 : ℤ)) t) =
      ∑ d ∈ Finset.Icc (-D : ℤ) D, ((D + 1 - d.natAbs : ℕ) : ℂ) * fourier d t := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ)) (t := Finset.Icc (-D : ℤ) D)
      (fun p hp ↦ by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_Icc]; omega)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    rw [show (∑ p ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
          (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = d), fourier ((p.1 : ℤ) - (p.2 : ℤ)) t) =
        ∑ _ ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
          (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = d), fourier d t from
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const]
    have hcard : (Finset.range (D + 1 - d.natAbs)).card =
        ((Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
          (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = d)).card :=
      Finset.card_bij
        (fun i (_ : i ∈ Finset.range (D + 1 - d.natAbs)) ↦
          if 0 ≤ d then (i + d.natAbs, i) else (i, i + d.natAbs))
        (fun i hi ↦ by
          rw [Finset.mem_range] at hi
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          split_ifs <;> refine ⟨⟨by omega, by omega⟩, by omega⟩)
        (fun i₁ _ i₂ _ heq ↦ by
          split_ifs at heq with h0
          · exact (Prod.mk.inj heq).2
          · exact (Prod.mk.inj heq).1)
        (fun p hp ↦ by
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          rcases le_or_gt 0 d with h0 | h0
          · refine ⟨p.2, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [h0, ↓reduceIte]; exact Prod.ext (by dsimp; omega) rfl
          · refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [not_le.mpr h0, ↓reduceIte]; exact Prod.ext rfl (by dsimp; omega))
    rw [Finset.card_range] at hcard; rw [← hcard, nsmul_eq_mul]
  simp only [fejerKernel, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]
  rw [hsq, hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring

private lemma integral_fejerKernel (D : ℕ) :
    (∫ t : AddCircle (2 * π), fejerKernel D t ∂(haarAddCircle (T := 2 * π))) = 1 := by
  apply Complex.ofReal_injective; rw [← integral_complex_ofReal]; simp_rw [fejerKernel_eq_sum]
  rw [integral_sum_finset (Finset.Icc (-D : ℤ) D) fun d _ ↦
    ((map_continuous (fourier d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
  simp_rw [integral_const_mul, integral_fourier_eq_ite]
  rw [Finset.sum_eq_single 0]
  · simp [div_self (by norm_cast : (D + 1 : ℂ) ≠ 0)]
  · intro d _ hd; simp [hd]
  · intro h0; exfalso; apply h0; rw [Finset.mem_Icc]; omega

private lemma integral_fejerKernel_sub (D : ℕ) (θ : AddCircle (2 * π)) :
    (∫ φ : AddCircle (2 * π), fejerKernel D (θ - φ) ∂(haarAddCircle (T := 2 * π))) =
      ∫ t : AddCircle (2 * π), fejerKernel D t ∂(haarAddCircle (T := 2 * π)) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  conv_lhs =>
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (2 * π) 0, zero_add,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  conv_rhs =>
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (2 * π) 0, zero_add,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  congr 1
  rw [show (fun t : ℝ ↦ fejerKernel D ((QuotientAddGroup.mk a : AddCircle (2 * π)) -
        (t : AddCircle (2 * π)))) =
      fun t : ℝ ↦ fejerKernel D ((a - t : ℝ) : AddCircle (2 * π)) from rfl,
    intervalIntegral.integral_comp_sub_left
    (fun y : ℝ ↦ fejerKernel D (y : AddCircle (2 * π))) a, sub_zero]
  have hper : Function.Periodic (fun y : ℝ ↦ fejerKernel D (y : AddCircle (2 * π))) (2 * π) :=
    fun y ↦ by simp [QuotientAddGroup.mk_add_of_mem]
  simpa using hper.intervalIntegral_add_eq (a - 2 * π) 0

private def fejerMean (D : ℕ) (g : AddCircle (2 * π) → ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  ∫ φ : AddCircle (2 * π), fejerKernel D (θ - φ) * g φ ∂(haarAddCircle (T := 2 * π))

private lemma abs_fejerMean_le {g : AddCircle (2 * π) → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ θ : AddCircle (2 * π), |g θ| ≤ M)
    (D : ℕ) (θ : AddCircle (2 * π)) :
    |fejerMean D g θ| ≤ M := by
  have hint_ker : Integrable (fun φ : AddCircle (2 * π) ↦ fejerKernel D (θ - φ))
      (haarAddCircle (T := 2 * π)) :=
    (show Continuous (fun φ : AddCircle (2 * π) ↦ fejerKernel D (θ - φ)) by
      unfold fejerKernel; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_prod : Integrable (fun φ : AddCircle (2 * π) ↦ fejerKernel D (θ - φ) * g φ)
      (haarAddCircle (T := 2 * π)) := by
    simpa [mul_comm] using hint_ker.bdd_mul hg_meas.aestronglyMeasurable
      (ae_of_all _ fun φ ↦ by simpa [Real.norm_eq_abs] using hg_bdd φ)
  rw [fejerMean, ← Real.norm_eq_abs]
  calc ‖∫ φ : AddCircle (2 * π), fejerKernel D (θ - φ) * g φ ∂(haarAddCircle (T := 2 * π))‖
      ≤ ∫ φ : AddCircle (2 * π), ‖fejerKernel D (θ - φ) * g φ‖
          ∂(haarAddCircle (T := 2 * π)) := norm_integral_le_integral_norm _
    _ ≤ ∫ φ : AddCircle (2 * π), fejerKernel D (θ - φ) * M ∂(haarAddCircle (T := 2 * π)) := by
        refine integral_mono hint_prod.norm (hint_ker.mul_const M) fun φ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKernel_nonneg D _)]
        exact mul_le_mul_of_nonneg_left (hg_bdd φ) (fejerKernel_nonneg D _)
    _ = (∫ φ : AddCircle (2 * π), fejerKernel D (θ - φ) ∂(haarAddCircle (T := 2 * π))) * M :=
        integral_mul_const _ _
    _ = M := by rw [integral_fejerKernel_sub, integral_fejerKernel, one_mul]

private lemma fejerMean_eq_trigPoly {g : AddCircle (2 * π) → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ θ : AddCircle (2 * π), |g θ| ≤ M)
    (D : ℕ) (θ : AddCircle (2 * π)) :
    (fejerMean D g θ : ℂ) =
      ∑ d ∈ Finset.Icc (-D : ℤ) D,
        ((((D + 1 - d.natAbs : ℕ) : ℂ) / (D + 1 : ℂ)) *
          fourierCoeff (fun φ ↦ (g φ : ℂ)) d) * fourier d θ := by
  rw [fejerMean, ← integral_complex_ofReal]
  have hint_g : Integrable (fun φ : AddCircle (2 * π) ↦ (g φ : ℂ))
      (haarAddCircle (T := 2 * π)) :=
    Integrable.of_bound (Complex.measurable_ofReal.comp hg_meas).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun φ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_trans (hg_bdd φ) (le_max_left M 0))
  have h_expand : ∀ φ : AddCircle (2 * π), ((fejerKernel D (θ - φ) * g φ : ℝ) : ℂ) =
      ∑ d ∈ Finset.Icc (-D : ℤ) D,
        ((((D + 1 - d.natAbs : ℕ) : ℂ) / (D + 1 : ℂ)) * fourier d θ) *
          (fourier (-d) φ * (g φ : ℂ)) := fun φ ↦ by
    rw [Complex.ofReal_mul, fejerKernel_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show fourier d (θ - φ) = fourier d θ * fourier (-d) φ by
      rw [fourier_apply, fourier_apply, fourier_apply, smul_sub, sub_eq_add_neg, toCircle_add,
        Circle.coe_mul, neg_smul]]; ring
  simp_rw [h_expand]
  rw [integral_sum_finset (Finset.Icc (-D : ℤ) D) fun d _ ↦
    (hint_g.bdd_mul (c := 1) (map_continuous (fourier (-d))).aestronglyMeasurable
      (ae_of_all _ fun φ ↦ by simp [fourier_apply, Circle.norm_coe])).const_mul _]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul]; simp only [fourierCoeff, smul_eq_mul]; ring

private lemma ae_coeFn_finset_sum_Lp {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℂ 2 (haarAddCircle (T := 2 * π))) :
    ((∑ i ∈ s, f i : Lp ℂ 2 (haarAddCircle (T := 2 * π))) : AddCircle (2 * π) → ℂ)
      =ᵐ[haarAddCircle (T := 2 * π)]
    fun θ : AddCircle (2 * π) ↦ ∑ i ∈ s, (f i : AddCircle (2 * π) → ℂ) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with θ h1 h2
    simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2]

private lemma tendsto_L1_fejerMean {g : AddCircle (2 * π) → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ θ : AddCircle (2 * π), |g θ| ≤ M) :
    Tendsto (fun D : ℕ ↦
      ∫ θ : AddCircle (2 * π), |fejerMean D g θ - g θ| ∂(haarAddCircle (T := 2 * π)))
      atTop (𝓝 0) := by
  let μ := haarAddCircle (T := 2 * π)
  have hg_memLp : MemLp (fun θ : AddCircle (2 * π) ↦ (g θ : ℂ)) 2 μ :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hg_meas).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun θ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_trans (hg_bdd θ) (le_max_left M 0))
  let G : Lp ℂ 2 μ := hg_memLp.toLp (fun θ : AddCircle (2 * π) ↦ (g θ : ℂ))
  have hcoeff : ∀ m : ℤ, fourierCoeff G m = fourierCoeff (fun θ ↦ (g θ : ℂ)) m := fun m ↦
    congr_fun (fourierCoeff_congr_ae hg_memLp.coeFn_toLp) m
  have hsum := hasSum_fourier_series_L2 (T := 2 * π) G
  have hsym : Tendsto (fun d : ℕ ↦
      ∑ m ∈ Finset.Icc (-d : ℤ) d, fourierCoeff G m • fourierLp (T := 2 * π) 2 m)
      atTop (𝓝 G) := by
    rw [HasSum] at hsum
    refine hsum.comp (tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun d hd m hm ↦ ?_⟩)
    have hm_le : m.natAbs ≤ d := le_trans (Finset.le_sup hm) hd
    rw [Finset.mem_Icc]; omega
  have hces := tendsto_cesaro hsym
  rw [tendsto_iff_norm_sub_tendsto_zero] at hces
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hces
    (fun D ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun D ↦ ?_)
  let term : ℤ → Lp ℂ 2 μ := fun m ↦ fourierCoeff G m • fourierLp (T := 2 * π) 2 m
  let F : Lp ℂ 2 μ := ((D + 1 : ℝ)⁻¹) • ∑ d ∈ Finset.range (D + 1),
    ∑ m ∈ Finset.Icc (-d : ℤ) d, term m
  have hterm_ae : ∀ m : ℤ, ((term m : Lp ℂ 2 μ) : AddCircle (2 * π) → ℂ) =ᵐ[μ]
      fun θ : AddCircle (2 * π) ↦ fourierCoeff G m * fourier m θ := fun m ↦ by
    filter_upwards [Lp.coeFn_smul (fourierCoeff G m) (fourierLp (T := 2 * π) 2 m),
      coeFn_fourierLp (T := 2 * π) 2 m] with θ h1 h2
    simp only [term, Pi.smul_apply, smul_eq_mul] at h1 ⊢; rw [h1, h2]
  have hae_F : (F : AddCircle (2 * π) → ℂ) =ᵐ[μ] fun θ ↦ (fejerMean D g θ : ℂ) := by
    have h_inner : ∀ d ∈ Finset.range (D + 1),
        ((∑ m ∈ Finset.Icc (-d : ℤ) d, term m : Lp ℂ 2 μ) : AddCircle (2 * π) → ℂ) =ᵐ[μ]
          fun θ : AddCircle (2 * π) ↦
            ∑ m ∈ Finset.Icc (-d : ℤ) d, fourierCoeff G m * fourier m θ := by
      intro d _
      have hall : ∀ᵐ θ ∂μ, ∀ m ∈ Finset.Icc (-d : ℤ) d,
          ((term m : Lp ℂ 2 μ) : AddCircle (2 * π) → ℂ) θ = fourierCoeff G m * fourier m θ :=
        ae_ball_iff (Finset.countable_toSet _) |>.mpr fun m _ ↦ hterm_ae m
      filter_upwards [ae_coeFn_finset_sum_Lp (Finset.Icc (-d : ℤ) d) term, hall] with θ h1 h2
      rw [h1]; exact Finset.sum_congr rfl h2
    have hall_outer : ∀ᵐ θ ∂μ, ∀ d ∈ Finset.range (D + 1),
        ((∑ m ∈ Finset.Icc (-d : ℤ) d, term m : Lp ℂ 2 μ) : AddCircle (2 * π) → ℂ) θ =
          ∑ m ∈ Finset.Icc (-d : ℤ) d, fourierCoeff G m * fourier m θ :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr h_inner
    filter_upwards [Lp.coeFn_smul ((D + 1 : ℝ)⁻¹)
        (∑ d ∈ Finset.range (D + 1), ∑ m ∈ Finset.Icc (-d : ℤ) d, term m),
      ae_coeFn_finset_sum_Lp (Finset.range (D + 1)) (fun d ↦ ∑ m ∈ Finset.Icc (-d : ℤ) d, term m),
      hall_outer] with θ h1 h2 h3
    simp only [F, Pi.smul_apply] at h1 ⊢
    rw [h1, h2, Finset.sum_congr rfl h3, fejerMean_eq_trigPoly hg_meas hg_bdd D θ,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one]
    have hswap : (∑ d ∈ Finset.range (D + 1),
          ∑ m ∈ Finset.Icc (-d : ℤ) d, fourierCoeff G m * fourier m θ) =
        ∑ m ∈ Finset.Icc (-D : ℤ) D,
          ((D + 1 - m.natAbs : ℕ) : ℂ) * (fourierCoeff G m * fourier m θ) := by
      have hite : ∀ d ∈ Finset.range (D + 1),
          (∑ m ∈ Finset.Icc (-d : ℤ) d, fourierCoeff G m * fourier m θ) =
          ∑ m ∈ Finset.Icc (-D : ℤ) D,
            if m.natAbs ≤ d then fourierCoeff G m * fourier m θ else 0 := fun d hd ↦ by
        rw [Finset.mem_range] at hd
        rw [show (∑ m ∈ Finset.Icc (-d : ℤ) d, fourierCoeff G m * fourier m θ) =
            ∑ m ∈ (Finset.Icc (-D : ℤ) D).filter (fun m ↦ m.natAbs ≤ d),
              fourierCoeff G m * fourier m θ by
          congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega, Finset.sum_filter]
      rw [Finset.sum_congr rfl hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 2
      rw [show (Finset.range (D + 1)).filter (fun d ↦ m.natAbs ≤ d) =
          Finset.Ico m.natAbs (D + 1) by
        ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Nat.card_Ico]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [hcoeff m]; ring
  have hae_diff : (fun θ : AddCircle (2 * π) ↦ |fejerMean D g θ - g θ|) =ᵐ[μ]
      fun θ : AddCircle (2 * π) ↦ ‖(F - G) θ‖ := by
    filter_upwards [hae_F, hg_memLp.coeFn_toLp, Lp.coeFn_sub F G] with θ hF hG hsub
    rw [hsub, Pi.sub_apply, hF, hG, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [integral_congr_ae hae_diff,
    integral_norm_eq_lintegral_eNorm (hf := Lp.aestronglyMeasurable (F - G))]
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le
    (f := ((F - G : Lp ℂ 2 μ) : AddCircle (2 * π) → ℂ))
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (μ := μ)
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top (F - G)) h1
  rw [← Lp.norm_def,
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (F - G))] at hreal
  exact hreal

private lemma norm_ofReal_pow_sub_le {M : ℝ} (hM : 0 ≤ M) (k : ℕ) (x y : ℝ)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    ‖(x : ℂ) ^ k - (y : ℂ) ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * |x - y| := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [show (x : ℂ) ^ (m + 1) - (y : ℂ) ^ (m + 1) =
        (x : ℂ) ^ m * ((x : ℂ) - (y : ℂ)) + ((x : ℂ) ^ m - (y : ℂ) ^ m) * (y : ℂ) by
      rw [pow_succ, pow_succ]; ring, Nat.add_sub_cancel]
    calc ‖(x : ℂ) ^ m * ((x : ℂ) - (y : ℂ)) + ((x : ℂ) ^ m - (y : ℂ) ^ m) * (y : ℂ)‖
        ≤ ‖(x : ℂ) ^ m * ((x : ℂ) - (y : ℂ))‖ + ‖((x : ℂ) ^ m - (y : ℂ) ^ m) * (y : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ M ^ m * |x - y| + ((m : ℝ) * M ^ (m - 1) * |x - y|) * M := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx m) (abs_nonneg _)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul ih hy (abs_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (pow_nonneg hM _)) (abs_nonneg _))
      _ = ((m + 1 : ℕ) : ℝ) * M ^ m * |x - y| := by
          cases m with
          | zero => simp
          | succ m' =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            calc M ^ (m' + 1) * |x - y| + ((m' : ℝ) + 1) * M ^ m' * |x - y| * M
                = M ^ (m' + 1) * |x - y| + ((m' : ℝ) + 1) * (M ^ m' * M) * |x - y| := by ring
              _ = ((m' : ℝ) + 1 + 1) * M ^ (m' + 1) * |x - y| := by rw [← pow_succ]; ring

/-- Bourget–McMillen density-1 monomial trace limit (`arXiv:2412.00612`, Section 3): under
`w.HasMomentRatioLimit`, for any bounded measurable `g : AddCircle (2 * π) → ℝ` and `k : ℕ`,
`(N + 1)⁻¹ tr(M_N(g)^k) → ∫_0^{2π} g(θ)^k dθ/(2π)` as `N → ∞`. -/
theorem tendsto_normalized_trace_compressedToeplitzMatrix_radialExtend_pow
    (hmom : w.HasMomentRatioLimit)
    {g : AddCircle (2 * π) → ℝ} {M : ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ θ : AddCircle (2 * π), |g θ| ≤ M) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace ((w.compressedToeplitzMatrix (radialExtend g) N) ^ k))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), (g θ : ℂ) ^ k ∂(haarAddCircle (T := 2 * π)))) := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hg_bdd 0)
  let C_const : ℝ := (k : ℝ) * M ^ (k - 1) + 1
  have hC_pos : 0 < C_const := by positivity
  have hL1 := tendsto_L1_fejerMean hg_meas hg_bdd
  rw [Metric.tendsto_atTop] at hL1 ⊢
  intro ε hε
  obtain ⟨D, hD⟩ := hL1 (ε / (3 * C_const)) (div_pos hε (by positivity))
  have hD_small : (∫ θ : AddCircle (2 * π), |fejerMean D g θ - g θ|
      ∂(haarAddCircle (T := 2 * π))) < ε / (3 * C_const) := by
    have h0 := hD D le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h0
  let Q : AddCircle (2 * π) → ℝ := fejerMean D g
  let c : ℤ → ℂ := fun d ↦
    (((D + 1 - d.natAbs : ℕ) : ℂ) / (D + 1 : ℂ)) * fourierCoeff (fun φ ↦ (g φ : ℂ)) d
  have hQ_poly : ∀ θ : AddCircle (2 * π),
      (Q θ : ℂ) = ∑ d ∈ Finset.Icc (-D : ℤ) D, c d * fourier d θ :=
    fejerMean_eq_trigPoly hg_meas hg_bdd D
  have hQ_cont : Continuous Q := Complex.continuous_re.comp
    (show Continuous (fun θ : AddCircle (2 * π) ↦ (Q θ : ℂ)) by simp_rw [hQ_poly]; fun_prop)
  have hQ_bdd : ∀ θ : AddCircle (2 * π), |Q θ| ≤ M := abs_fejerMean_le hg_meas hg_bdd D
  have hpoly_lim := w.tendsto_normalized_trace_trigPoly_pow hmom hQ_poly k
  rw [Metric.tendsto_atTop] at hpoly_lim
  obtain ⟨N₀, hN₀⟩ := hpoly_lim (ε / 3) (by positivity)
  let intQ : ℂ := ∫ θ : AddCircle (2 * π), (Q θ : ℂ) ^ k ∂(haarAddCircle (T := 2 * π))
  let intG : ℂ := ∫ θ : AddCircle (2 * π), (g θ : ℂ) ^ k ∂(haarAddCircle (T := 2 * π))
  have h_int_diff : ‖intQ - intG‖ < ε / 3 := by
    have hint_Q : Integrable (fun θ : AddCircle (2 * π) ↦ (Q θ : ℂ) ^ k)
        (haarAddCircle (T := 2 * π)) :=
      (Continuous.pow (by simp_rw [hQ_poly]; fun_prop) k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_g : Integrable (fun θ : AddCircle (2 * π) ↦ (g θ : ℂ) ^ k)
        (haarAddCircle (T := 2 * π)) :=
      Integrable.of_bound
        ((Complex.measurable_ofReal.comp hg_meas).pow_const k).aestronglyMeasurable (M ^ k)
        (ae_of_all _ fun θ ↦ by
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd θ) k)
    have hint_L1 : Integrable (fun θ : AddCircle (2 * π) ↦ |Q θ - g θ|)
        (haarAddCircle (T := 2 * π)) :=
      Integrable.of_bound ((hQ_cont.measurable.sub hg_meas).norm.aestronglyMeasurable) (M + M)
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact le_trans (abs_sub _ _) (add_le_add (hQ_bdd θ) (hg_bdd θ)))
    dsimp only [intQ, intG]; rw [← integral_sub hint_Q hint_g]
    calc ‖∫ θ : AddCircle (2 * π), ((Q θ : ℂ) ^ k - (g θ : ℂ) ^ k) ∂(haarAddCircle (T := 2 * π))‖
        ≤ ∫ θ : AddCircle (2 * π), ‖(Q θ : ℂ) ^ k - (g θ : ℂ) ^ k‖
            ∂(haarAddCircle (T := 2 * π)) := norm_integral_le_integral_norm _
      _ ≤ ∫ θ : AddCircle (2 * π), ((k : ℝ) * M ^ (k - 1)) * |Q θ - g θ|
            ∂(haarAddCircle (T := 2 * π)) := by
          refine integral_mono (hint_Q.sub hint_g).norm (hint_L1.const_mul _) fun θ ↦ ?_
          simpa [mul_assoc] using
            norm_ofReal_pow_sub_le hM_nonneg k (Q θ) (g θ) (hQ_bdd θ) (hg_bdd θ)
      _ = ((k : ℝ) * M ^ (k - 1)) *
            ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π)) :=
          integral_const_mul _ _
      _ ≤ C_const * ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_const]; linarith)
            (integral_nonneg fun _ ↦ abs_nonneg _)
      _ < C_const * (ε / (3 * C_const)) := mul_lt_mul_of_pos_left hD_small hC_pos
      _ = ε / 3 := by field_simp [hC_pos.ne']
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  let trG : ℂ := ((N + 1 : ℝ)⁻¹) •
    Matrix.trace ((w.compressedToeplitzMatrix (radialExtend g) N) ^ k)
  let trQ : ℂ := ((N + 1 : ℝ)⁻¹) •
    Matrix.trace ((w.compressedToeplitzMatrix (radialExtend Q) N) ^ k)
  have h_mat_diff : ‖trG - trQ‖ < ε / 3 := by
    dsimp only [trG, trQ]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
    have hlem32 := w.norm_trace_compressedToeplitzMatrix_pow_sub_le hM_nonneg
      (measurable_radialExtend hg_meas) (measurable_radialExtend hQ_cont.measurable)
      (fun z _ ↦ hg_bdd _) (fun z _ ↦ hQ_bdd _) N k
    have h_polar_eq : ∀ n : ℕ, (∫ z : ℂ, |radialExtend g z - radialExtend Q z| *
          (‖z‖ ^ (2 * n) / w.moment (2 * n + 1)) ∂w.diskMeasure) =
        ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π)) := fun n ↦ by
      have hint_z : Integrable (fun z : ℂ ↦ |radialExtend g z - radialExtend Q z| *
          (‖z‖ ^ (2 * n) / w.moment (2 * n + 1))) w.diskMeasure := by
        simp_rw [← w.norm_monomialFun_sq n]
        refine Integrable.bdd_mul (c := M + M) (w.integrable_norm_monomialFun_sq n)
          ((measurable_radialExtend hg_meas).sub
            (measurable_radialExtend hQ_cont.measurable)).norm.aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact le_trans (abs_sub _ _) (add_le_add (hg_bdd _) (hQ_bdd _))
      rw [w.integral_diskMeasure_eq_polar hint_z]
      have h_in : ∀ r ∈ radialSet w.radius, (r * w.density r) •
            (∫ θ : AddCircle (2 * π),
              |radialExtend g (polarEval r θ) - radialExtend Q (polarEval r θ)| *
                (‖polarEval r θ‖ ^ (2 * n) / w.moment (2 * n + 1))
              ∂(haarAddCircle (T := 2 * π))) =
          w.radialProbDensity n r *
            ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π)) := fun r hr ↦ by
        have hconst : ∀ θ : AddCircle (2 * π),
            |radialExtend g (polarEval r θ) - radialExtend Q (polarEval r θ)| *
              (‖polarEval r θ‖ ^ (2 * n) / w.moment (2 * n + 1)) =
            (r ^ (2 * n) / w.moment (2 * n + 1)) * |Q θ - g θ| := fun θ ↦ by
          rw [radialExtend_polarEval hr.1 θ g, radialExtend_polarEval hr.1 θ Q,
            norm_polarEval hr.1.le, abs_sub_comm, mul_comm]
        simp_rw [hconst, integral_const_mul, smul_eq_mul, radialProbDensity_def]
        rw [show r ^ (2 * n + 1) = r * r ^ (2 * n) by ring]; ring
      rw [setIntegral_congr_fun (measurableSet_radialSet w.radius) h_in, integral_mul_const,
        w.integral_radialProbDensity_eq_one n, one_mul]
    simp_rw [h_polar_eq] at hlem32
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hlem32
    calc (N + 1 : ℝ)⁻¹ * ‖Matrix.trace ((w.compressedToeplitzMatrix (radialExtend g) N) ^ k) -
          Matrix.trace ((w.compressedToeplitzMatrix (radialExtend Q) N) ^ k)‖
        ≤ (N + 1 : ℝ)⁻¹ * ((k : ℝ) * M ^ (k - 1) * ((N + 1 : ℝ) *
            ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π)))) :=
          mul_le_mul_of_nonneg_left hlem32 (inv_nonneg.mpr hN1_pos.le)
      _ = ((k : ℝ) * M ^ (k - 1)) *
            ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π)) := by
          rw [show (N + 1 : ℝ)⁻¹ * ((k : ℝ) * M ^ (k - 1) * ((N + 1 : ℝ) *
              ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π)))) =
              ((N + 1 : ℝ)⁻¹ * (N + 1 : ℝ)) * (((k : ℝ) * M ^ (k - 1)) *
                ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π))) by ring,
            inv_mul_cancel₀ hN1_pos.ne', one_mul]
      _ ≤ C_const * ∫ θ : AddCircle (2 * π), |Q θ - g θ| ∂(haarAddCircle (T := 2 * π)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_const]; linarith)
            (integral_nonneg fun _ ↦ abs_nonneg _)
      _ < C_const * (ε / (3 * C_const)) := mul_lt_mul_of_pos_left hD_small hC_pos
      _ = ε / 3 := by field_simp [hC_pos.ne']
  rw [dist_eq_norm]; change ‖trG - intG‖ < ε
  calc ‖trG - intG‖ ≤ ‖trG - trQ‖ + ‖trQ - intG‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖trG - trQ‖ + (‖trQ - intQ‖ + ‖intQ - intG‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ < ε / 3 + (ε / 3 + ε / 3) :=
        add_lt_add h_mat_diff (add_lt_add (by simpa [dist_eq_norm, trQ, intQ] using hN₀ N hN)
          h_int_diff)
    _ = ε := by ring

end RadialMomentWeight

end Papers.arxiv_2412_00612
