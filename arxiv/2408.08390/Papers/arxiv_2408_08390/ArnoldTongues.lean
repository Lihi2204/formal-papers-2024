module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import Papers.arxiv_2408_08390.StabilityBoundaries

/-!
# Resonant Gradient Degeneracy and Second-Order Arnold Tongue Asymptotics

At $(n^2 / 4, 0)$ for $n \ge 1$, both sensitivity traces and the Fréchet derivative of the
monodromy trace map $f(a, \epsilon) = \mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}$ vanish even
though $\frac{\partial \Theta}{\partial a}(2\pi, 0; n^2 / 4, 0) \ne 0$. This module proves an
exact second-order Duhamel expansion along rays $a = n^2 / 4 + c \epsilon$ resolving the $n$-th
Arnold tongue instability and stability cones in terms of the $n$-th Fourier cosine and sine
integrals of $p$, and instantiates the primary tongue instability for Mathieu's equation
($p = \cos$, $n = 1$).

## Main declarations

* `trace_hillSensitivityA_nat_sq_div_four_eq_zero`,
  `trace_hillSensitivityEps_nat_sq_div_four_eq_zero`,
  `fderiv_hillTraceMap_nat_sq_div_four_eq_zero`: gradient degeneracy at Arnold tongue vertices
  $(n^2 / 4, 0)$ ($n \ge 1$).
* `hillCosineIntegral`, `hillSineIntegral`,
  `tendsto_ray_hillTraceMap_nat_sq_div_four_general`, `tendsto_ray_hillTraceMap_nat_sq_div_four`,
  `exists_pos_two_lt_abs_trace_of_lt_tongue_slope`,
  `exists_pos_abs_trace_lt_two_of_tongue_slope_lt`, `hillCosineIntegral_cos_one`,
  `hillSineIntegral_cos_one`, `exists_mathieu_primary_tongue_instability`: Fourier coefficient
  integrals, second-order Duhamel ray expansion, Arnold tongue cones, and Mathieu's primary tongue
  at $a = 1 / 4$.

## Source correspondence

* Source file: `stability_plot_method.tex`.
* `\label{fig:plot-boundaries-explanation}` (line 288) and `\label{sec:numerical-considerations}`
  (lines 301–306): `trace_hillSensitivityA_nat_sq_div_four_eq_zero`,
  `trace_hillSensitivityEps_nat_sq_div_four_eq_zero`,
  `fderiv_hillTraceMap_nat_sq_div_four_eq_zero`, `tendsto_ray_hillTraceMap_nat_sq_div_four`,
  `exists_pos_two_lt_abs_trace_of_lt_tongue_slope`,
  `exists_pos_abs_trace_lt_two_of_tongue_slope_lt`,
  `exists_mathieu_primary_tongue_instability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08390

open Filter Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### 1. Gradient Degeneracy at $(n^2 / 4, 0)$ ($n \ge 1$) and Second-Order Arnold Tongues -/

private noncomputable def evalEntryCLMTongue (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul, Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.single_le_sum (f := fun k ↦ ‖M i k‖₊) (fun _ _ ↦ bot_le)
        (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun r ↦ ∑ k : Fin 2, ‖M r k‖₊) (Finset.mem_univ i))

private noncomputable def traceCLMTongue : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  evalEntryCLMTongue 0 0 + evalEntryCLMTongue 1 1

private lemma traceCLMTongue_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    traceCLMTongue M = M.trace :=
  (Matrix.trace_fin_two M).symm

private lemma trace_intervalIntegral_tongue {a b : ℝ} {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : Continuous F) : (∫ s in a..b, F s).trace = ∫ s in a..b, (F s).trace := by
  simp_rw [← traceCLMTongue_apply]
  exact (traceCLMTongue.intervalIntegral_comp_comm
    (hF.intervalIntegrable (μ := MeasureTheory.volume) a b)).symm

private lemma continuous_hillSTM_left_tongue {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    Continuous (fun s ↦ hillSTM p t s a ε) := by
  simp_rw [hillSTM_def]
  exact (TauCeti.continuous_linearPropagator (continuous_hillGenerator hp a ε)).comp
    (continuous_const.prodMk continuous_id)

private lemma continuous_hillSTM_right_tongue {p : ℝ → ℝ} (hp : Continuous p) (s a ε : ℝ) :
    Continuous (fun t ↦ hillSTM p t s a ε) := by
  simp_rw [hillSTM_def]
  exact (TauCeti.continuous_linearPropagator (continuous_hillGenerator hp a ε)).comp
    (continuous_id.prodMk continuous_const)

private lemma trace_hillSensitivityA_eq_integral_trace_tongue {p : ℝ → ℝ} (hp : Continuous p)
    (a ε : ℝ) : (hillSensitivityA p (2 * Real.pi) a ε).trace = ∫ s in (0 : ℝ)..(2 * Real.pi),
      (hillSTM p (2 * Real.pi) s a ε * partialAGenerator * hillSTM p s 0 a ε).trace := by
  rw [hillSensitivityA_eq_integral hp]
  exact trace_intervalIntegral_tongue (((continuous_hillSTM_left_tongue hp (2 * Real.pi) a ε).mul
    continuous_const).mul (continuous_hillSTM_right_tongue hp 0 a ε))

private lemma trace_hillSensitivityEps_eq_integral_trace_tongue {p : ℝ → ℝ} (hp : Continuous p)
    (a ε : ℝ) : (hillSensitivityEps p (2 * Real.pi) a ε).trace = ∫ s in (0 : ℝ)..(2 * Real.pi),
      (hillSTM p (2 * Real.pi) s a ε * partialEpsGenerator p s * hillSTM p s 0 a ε).trace := by
  rw [hillSensitivityEps_eq_integral hp]
  have hBp : Continuous (partialEpsGenerator p) :=
    (funext fun s ↦ partialEpsGenerator_def p s) ▸ hp.smul continuous_const
  exact trace_intervalIntegral_tongue (((continuous_hillSTM_left_tongue hp (2 * Real.pi) a ε).mul
    hBp).mul (continuous_hillSTM_right_tongue hp 0 a ε))

private lemma hillSTM_mul_hillSTM {p : ℝ → ℝ} (hp : Continuous p) (t u s a ε : ℝ) :
    hillSTM p t u a ε * hillSTM p u s a ε = hillSTM p t s a ε := by
  rw [hillSTM_def, hillSTM_def, hillSTM_def]
  exact TauCeti.linearPropagator_mul_linearPropagator (continuous_hillGenerator hp a ε) t u s

private lemma hillSTM_two_pi_nat_sq_div_four_of_pos {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ}
    (hn : 0 < n) (s : ℝ) : hillSTM p (2 * Real.pi) s ((n : ℝ) ^ 2 / 4) 0 =
      (-1 : ℝ) ^ n • hillSTM p 0 s ((n : ℝ) ^ 2 / 4) 0 := by
  rw [← hillSTM_mul_hillSTM hp (2 * Real.pi) 0 s, ← hillMonodromy_def,
    hillMonodromy_nat_sq_div_four_of_pos p hn, Matrix.smul_mul, Matrix.one_mul]

private lemma trace_duhamel_nat_sq_div_four_of_pos {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ}
    (hn : 0 < n) (s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (hillSTM p (2 * Real.pi) s ((n : ℝ) ^ 2 / 4) 0 * M *
      hillSTM p s 0 ((n : ℝ) ^ 2 / 4) 0).trace = (-1 : ℝ) ^ n * M.trace := by
  rw [hillSTM_two_pi_nat_sq_div_four_of_pos hp hn s, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hillSTM_mul_hillSTM hp, hillSTM_self hp, Matrix.one_mul]

private lemma trace_partialAGenerator : partialAGenerator.trace = 0 := by
  rw [Matrix.trace_fin_two]; simp

/-- At every positive resonant spring constant $a = n^2 / 4$ ($n \ge 1$) and $\epsilon = 0$, the
trace of $\frac{\partial \Theta}{\partial a}(2\pi, 0; n^2 / 4, 0)$ vanishes (whereas the matrix
derivative itself is nonzero by `hillSensitivityA_two_pi_ne_zero`). -/
theorem trace_hillSensitivityA_nat_sq_div_four_eq_zero {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ}
    (hn : 0 < n) : (hillSensitivityA p (2 * Real.pi) ((n : ℝ) ^ 2 / 4) 0).trace = 0 := by
  rw [trace_hillSensitivityA_eq_integral_trace_tongue hp]
  have hcongr : (∫ s in (0 : ℝ)..(2 * Real.pi),
      (hillSTM p (2 * Real.pi) s ((n : ℝ) ^ 2 / 4) 0 * partialAGenerator *
        hillSTM p s 0 ((n : ℝ) ^ 2 / 4) 0).trace) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [trace_duhamel_nat_sq_div_four_of_pos hp hn s partialAGenerator, trace_partialAGenerator,
        mul_zero]
  rw [hcongr, intervalIntegral.integral_zero]

/-- At every positive resonant spring constant $a = n^2 / 4$ ($n \ge 1$) and $\epsilon = 0$, the
trace of $\frac{\partial \Theta}{\partial \epsilon}(2\pi, 0; n^2 / 4, 0)$ vanishes. -/
theorem trace_hillSensitivityEps_nat_sq_div_four_eq_zero {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ}
    (hn : 0 < n) : (hillSensitivityEps p (2 * Real.pi) ((n : ℝ) ^ 2 / 4) 0).trace = 0 := by
  rw [trace_hillSensitivityEps_eq_integral_trace_tongue hp]
  have hcongr : (∫ s in (0 : ℝ)..(2 * Real.pi),
      (hillSTM p (2 * Real.pi) s ((n : ℝ) ^ 2 / 4) 0 * partialEpsGenerator p s *
        hillSTM p s 0 ((n : ℝ) ^ 2 / 4) 0).trace) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [trace_duhamel_nat_sq_div_four_of_pos hp hn s (partialEpsGenerator p s),
        partialEpsGenerator_def, Matrix.trace_smul, trace_partialAGenerator, smul_zero, mul_zero]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Degeneracy of the monodromy trace gradient at Arnold tongue vertices: for every $n \ge 1$ and
continuous forcing `p`, `fderiv ℝ (hillTraceMap p) (n^2 / 4, 0) = 0`. -/
theorem fderiv_hillTraceMap_nat_sq_div_four_eq_zero {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ}
    (hn : 0 < n) : fderiv ℝ (hillTraceMap p) ((n : ℝ) ^ 2 / 4, 0) = 0 := by
  by_contra hne
  rcases partialA_ne_zero_or_partialEps_ne_zero_of_fderiv_ne_zero hne with hpa | hpe
  · rw [partialA_hillTraceMap hp, trace_hillSensitivityA_nat_sq_div_four_eq_zero hp hn] at hpa
    exact hpa rfl
  · rw [partialEps_hillTraceMap hp, trace_hillSensitivityEps_nat_sq_div_four_eq_zero hp hn] at hpe
    exact hpe rfl

/-- The $n$-th Fourier cosine integral $\int_0^{2\pi} p(t) \cos(n t)\,\mathrm{d}t$ of `p`. -/
noncomputable def hillCosineIntegral (p : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), p t * Real.cos ((n : ℝ) * t)

/-- Unfolded interval-integral definition of `hillCosineIntegral`. -/
theorem hillCosineIntegral_def (p : ℝ → ℝ) (n : ℕ) :
    hillCosineIntegral p n = ∫ t in (0 : ℝ)..(2 * Real.pi), p t * Real.cos ((n : ℝ) * t) := by rfl

/-- The $n$-th Fourier sine integral $\int_0^{2\pi} p(t) \sin(n t)\,\mathrm{d}t$ of `p`. -/
noncomputable def hillSineIntegral (p : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), p t * Real.sin ((n : ℝ) * t)

/-- Unfolded interval-integral definition of `hillSineIntegral`. -/
theorem hillSineIntegral_def (p : ℝ → ℝ) (n : ℕ) :
    hillSineIntegral p n = ∫ t in (0 : ℝ)..(2 * Real.pi), p t * Real.sin ((n : ℝ) * t) := by rfl

private lemma hillGenerator_ray_sub (p : ℝ → ℝ) (a₀ c ε t : ℝ) :
    hillGenerator p (a₀ + c * ε) ε t - hillGenerator p a₀ 0 t =
      ε • ((c + p t) • partialAGenerator) := by
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp
  · rw [Fin.mk_one, Fin.zero_eta, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      hillGenerator_apply, hillGenerator_apply, partialAGenerator_apply]
    simp only [Fin.isValue, one_ne_zero, and_self, ↓reduceIte, smul_eq_mul]; ring
  · simp

private lemma trace_partialAGenerator_mul_partialAGenerator (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    (partialAGenerator * U * partialAGenerator * V).trace = U 0 1 * V 0 1 := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, partialAGenerator_apply, Fin.isValue,
    one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; ring

private lemma second_order_kernel_nat_sq_div_four {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ}
    (hn : 0 < n) (c t s : ℝ) :
    let a₀ : ℝ := (n : ℝ) ^ 2 / 4
    let Δ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦ (c + p τ) • partialAGenerator
    (-1 : ℝ) ^ n * (hillSTM p (2 * Real.pi) t a₀ 0 * Δ t *
        (hillSTM p t s a₀ 0 * Δ s * hillSTM p s 0 a₀ 0)).trace =
      (2 / (n : ℝ) ^ 2) *
        (((c + p t) * Real.cos ((n : ℝ) * t)) * ((c + p s) * Real.cos ((n : ℝ) * s)) +
          ((c + p t) * Real.sin ((n : ℝ) * t)) * ((c + p s) * Real.sin ((n : ℝ) * s)) -
          (c + p t) * (c + p s)) := by
  intro a₀ Δ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hsqrt : Real.sqrt a₀ = (n : ℝ) / 2 := by
    dsimp [a₀]; rw [show (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hmat : hillSTM p (2 * Real.pi) t a₀ 0 * Δ t *
      (hillSTM p t s a₀ 0 * Δ s * hillSTM p s 0 a₀ 0) =
      ((-1 : ℝ) ^ n * (c + p t) * (c + p s)) •
        (hillSTM p 0 t a₀ 0 * partialAGenerator * hillSTM p t s a₀ 0 *
          partialAGenerator * hillSTM p s 0 a₀ 0) := by
    dsimp [Δ]; rw [hillSTM_two_pi_nat_sq_div_four_of_pos hp hn t]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]; congr 1; ring
  have htr_cyc : (hillSTM p 0 t a₀ 0 * partialAGenerator * hillSTM p t s a₀ 0 *
      partialAGenerator * hillSTM p s 0 a₀ 0).trace =
      hillSTM p t s a₀ 0 0 1 * hillSTM p s t a₀ 0 0 1 := by
    calc (hillSTM p 0 t a₀ 0 * partialAGenerator * hillSTM p t s a₀ 0 *
          partialAGenerator * hillSTM p s 0 a₀ 0).trace
        = (hillSTM p 0 t a₀ 0 * (partialAGenerator * hillSTM p t s a₀ 0 * partialAGenerator *
            hillSTM p s 0 a₀ 0)).trace := by simp only [Matrix.mul_assoc]
      _ = (partialAGenerator * hillSTM p t s a₀ 0 * partialAGenerator *
            (hillSTM p s 0 a₀ 0 * hillSTM p 0 t a₀ 0)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = hillSTM p t s a₀ 0 0 1 * hillSTM p s t a₀ 0 0 1 := by
            rw [hillSTM_mul_hillSTM hp s 0 t a₀ 0]
            exact trace_partialAGenerator_mul_partialAGenerator _ _
  have hentry (u v : ℝ) : hillSTM p u v a₀ 0 0 1 =
      Real.sin (((n : ℝ) / 2) * (u - v)) / ((n : ℝ) / 2) := by
    rw [hillSTM_eps_zero_of_pos p ha₀ u v, hsqrt]; simp
  have hsin_prod : hillSTM p t s a₀ 0 0 1 * hillSTM p s t a₀ 0 0 1 =
      -4 * Real.sin (((n : ℝ) / 2) * (t - s)) ^ 2 / (n : ℝ) ^ 2 := by
    rw [hentry t s, hentry s t, show ((n : ℝ) / 2) * (s - t) = -(((n : ℝ) / 2) * (t - s)) by ring,
      Real.sin_neg]; field_simp [hn_ne]; ring
  have htrig : 2 * Real.sin (((n : ℝ) / 2) * (t - s)) ^ 2 =
      1 - Real.cos ((n : ℝ) * t) * Real.cos ((n : ℝ) * s) -
        Real.sin ((n : ℝ) * t) * Real.sin ((n : ℝ) * s) := by
    set θ := ((n : ℝ) / 2) * (t - s)
    have h2θ : 2 * θ = (n : ℝ) * t - (n : ℝ) * s := by dsimp [θ]; ring
    have hc2 := Real.cos_two_mul θ; rw [h2θ, Real.cos_sub] at hc2
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (c + p t) * (c + p s)) = (c + p t) * (c + p s) := by
    calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (c + p t) * (c + p s))
        = ((-1 : ℝ) * (-1 : ℝ)) ^ n * ((c + p t) * (c + p s)) := by rw [mul_pow]; ring
      _ = (c + p t) * (c + p s) := by norm_num
  rw [hmat, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, hsign, htr_cyc, hsin_prod,
    show -4 * Real.sin (((n : ℝ) / 2) * (t - s)) ^ 2 =
      -2 * (2 * Real.sin (((n : ℝ) / 2) * (t - s)) ^ 2) by ring, htrig]
  field_simp [hn_ne]; ring

private lemma continuous_intervalIntegral_zero {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, g s) :=
  (show Differentiable ℝ (fun t ↦ ∫ s in (0 : ℝ)..t, g s) from
    fun t ↦ (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt).continuous

private lemma intervalIntegrable_mul_integral {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ) :
    IntervalIntegrable (fun t ↦ g t * ∫ s in (0 : ℝ)..t, g s) MeasureTheory.volume 0 T :=
  (hg.mul (continuous_intervalIntegral_zero hg)).intervalIntegrable 0 T

private lemma integral_mul_integral_eq_sq_div_two {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, g t * ∫ s in (0 : ℝ)..t, g s) = (∫ s in (0 : ℝ)..T, g s) ^ 2 / 2 := by
  set G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hsq_deriv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun τ ↦ G τ ^ 2 / 2) (g t * G t) t :=
    fun t _ ↦ ((((hg.integral_hasStrictDerivAt 0 t).hasDerivAt).pow 2).div_const 2).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_deriv
    (intervalIntegrable_mul_integral hg T), show G 0 = 0 by simp [G]]; ring

private lemma integral_cos_nat_mul_two_pi {n : ℕ} (hn : 0 < n) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t)) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun τ ↦ Real.sin ((n : ℝ) * τ) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun τ ↦ (n : ℝ) * τ) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    exact ((hlin.sin).div_const (n : ℝ)).congr_deriv (by field_simp [hn_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0
      (2 * Real.pi)),
    show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_zero]

private lemma integral_sin_nat_mul_two_pi {n : ℕ} (hn : 0 < n) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t)) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun τ ↦ -Real.cos ((n : ℝ) * τ) / (n : ℝ)) (Real.sin ((n : ℝ) * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun τ ↦ (n : ℝ) * τ) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    exact (((hlin.cos).neg).div_const (n : ℝ)).congr_deriv (by field_simp [hn_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0
      (2 * Real.pi)),
    show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_nat_mul_pi, pow_mul, neg_one_sq, one_pow, mul_zero, Real.cos_zero, sub_self]

private lemma integral_const_add_mul_eq_zero_mean {p h : ℝ → ℝ} (hp : Continuous p)
    (hh : Continuous h) (hh0 : (∫ s in (0 : ℝ)..(2 * Real.pi), h s) = 0) (c : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), (c + p s) * h s) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), p s * h s := by
  have hc1 : Continuous (fun s ↦ c * h s) := continuous_const.mul hh
  have hc2 : Continuous (fun s ↦ p s * h s) := hp.mul hh
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 (2 * Real.pi))
    (hc2.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const_mul, hh0, mul_zero,
    zero_add]

private noncomputable def rayInnerIntegral (p : ℝ → ℝ) (n : ℕ) (c ε t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ s in (0 : ℝ)..t, hillSTM p t s ((n : ℝ) ^ 2 / 4) 0 * ((c + p s) • partialAGenerator) *
    TauCeti.dysonSeriesLeft (hillGenerator p ((n : ℝ) ^ 2 / 4 + c * ε) ε) s

private noncomputable def rayDuhamelRemainder (p : ℝ → ℝ) (n : ℕ) (c ε : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * ∫ t in (0 : ℝ)..(2 * Real.pi),
    (hillSTM p (2 * Real.pi) t ((n : ℝ) ^ 2 / 4) 0 * ((c + p t) • partialAGenerator) *
      rayInnerIntegral p n c ε t).trace

private lemma continuous_uncurry_rayInnerIntegral {p : ℝ → ℝ} (hp : Continuous p) (n : ℕ)
    (c : ℝ) : Continuous (Function.uncurry (rayInnerIntegral p n c)) := by
  set a₀ : ℝ := (n : ℝ) ^ 2 / 4
  set M_ray : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε t ↦ hillGenerator p (a₀ + c * ε) ε t
  have hM_ray : ContinuousOn (fun x : ℝ × ℝ ↦ M_ray x.1 x.2) (univ ×ˢ univ) := by
    rw [univ_prod_univ, continuousOn_univ]; refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [M_ray] using continuous_const
    · simpa [M_ray] using continuous_const
    · rw [Fin.mk_one, Fin.zero_eta]
      simp only [M_ray, hillGenerator_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact ((continuous_const.add (continuous_const.mul continuous_fst)).add
        (continuous_fst.mul (hp.comp continuous_snd))).neg
    · simpa [M_ray] using continuous_const
  have hΘ : Continuous (fun q : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (M_ray q.1) q.2) := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact TauCeti.continuousOn_parametric_dysonSeriesLeft hM_ray
  have hΦ₀ : Continuous (fun q : ℝ × ℝ ↦ hillSTM p q.1 q.2 a₀ 0) := by
    simp_rw [hillSTM_def]
    exact TauCeti.continuous_linearPropagator (continuous_hillGenerator hp a₀ 0)
  have hK : Continuous (Function.uncurry fun (q : ℝ × ℝ) (s : ℝ) ↦
      hillSTM p q.2 s a₀ 0 * ((c + p s) • partialAGenerator) *
        TauCeti.dysonSeriesLeft (M_ray q.1) s) :=
    ((hΦ₀.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
      (((continuous_const.add hp).smul continuous_const).comp continuous_snd)).mul
      (hΘ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := MeasureTheory.volume) hK continuous_snd

private lemma continuous_rayDuhamelRemainder {p : ℝ → ℝ} (hp : Continuous p) (n : ℕ) (c : ℝ) :
    Continuous (rayDuhamelRemainder p n c) := by
  set a₀ : ℝ := (n : ℝ) ^ 2 / 4
  have hmat : Continuous (fun q : ℝ × ℝ ↦
      hillSTM p (2 * Real.pi) q.2 a₀ 0 * ((c + p q.2) • partialAGenerator) *
        rayInnerIntegral p n c q.1 q.2) :=
    (((continuous_hillSTM_left_tongue hp (2 * Real.pi) a₀ 0).comp continuous_snd).mul
      (((continuous_const.add hp).smul continuous_const).comp continuous_snd)).mul
      (continuous_uncurry_rayInnerIntegral hp n c)
  have hK_out : Continuous (Function.uncurry fun (ε : ℝ) (t : ℝ) ↦
      (hillSTM p (2 * Real.pi) t a₀ 0 * ((c + p t) • partialAGenerator) *
        rayInnerIntegral p n c ε t).trace) :=
    (traceCLMTongue.continuous.comp hmat).congr fun _ ↦ traceCLMTongue_apply _
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := MeasureTheory.volume) hK_out continuous_const)

private lemma trace_hillMonodromy_ray_sub_two_eq {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ}
    (hn : 0 < n) (c ε : ℝ) :
    (-1 : ℝ) ^ n * (hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace - 2 =
      ε ^ 2 * rayDuhamelRemainder p n c ε := by
  set a₀ : ℝ := (n : ℝ) ^ 2 / 4
  set M₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := hillGenerator p a₀ 0
  set Mε : ℝ → Matrix (Fin 2) (Fin 2) ℝ := hillGenerator p (a₀ + c * ε) ε
  have hM₀ : Continuous M₀ := continuous_hillGenerator hp a₀ 0
  have hMε : Continuous Mε := continuous_hillGenerator hp (a₀ + c * ε) ε
  have hduh_t : ∀ t : ℝ,
      TauCeti.dysonSeriesLeft Mε t = hillSTM p t 0 a₀ 0 + ε • rayInnerIntegral p n c ε t := by
    intro t
    have hd := TauCeti.dysonSeriesLeft_sub_dysonSeriesLeft hM₀ hMε t
    rw [← hillSTM_zero_right p t a₀ 0] at hd
    have hcongr : (∫ s in (0 : ℝ)..t,
        TauCeti.linearPropagator M₀ t s * (Mε s - M₀ s) * TauCeti.dysonSeriesLeft Mε s) =
        ε • rayInnerIntegral p n c ε t := by
      rw [rayInnerIntegral, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp [M₀, Mε]
      rw [hillGenerator_ray_sub p a₀ c ε s, ← hillSTM_def, Matrix.mul_smul, Matrix.smul_mul]
    exact eq_add_of_sub_eq' (hd.trans hcongr)
  have htr_diff : (hillMonodromy p (a₀ + c * ε) ε).trace - (hillMonodromy p a₀ 0).trace =
      ε ^ 2 * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (hillSTM p (2 * Real.pi) t a₀ 0 * ((c + p t) • partialAGenerator) *
          rayInnerIntegral p n c ε t).trace := by
    rw [hillMonodromy_def, hillMonodromy_def, hillSTM_zero_right, hillSTM_zero_right,
      ← Matrix.trace_sub, TauCeti.dysonSeriesLeft_sub_dysonSeriesLeft hM₀ hMε (2 * Real.pi)]
    have hcont_int : Continuous (fun t ↦
        TauCeti.linearPropagator M₀ (2 * Real.pi) t * (Mε t - M₀ t) *
          TauCeti.dysonSeriesLeft Mε t) :=
      (((TauCeti.continuous_linearPropagator hM₀).comp
        (continuous_const.prodMk continuous_id)).mul (hMε.sub hM₀)).mul
        (TauCeti.continuous_dysonSeriesLeft hMε)
    rw [trace_intervalIntegral_tongue hcont_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp [M₀, Mε]
    rw [hillGenerator_ray_sub p a₀ c ε t, ← hillSTM_def, hduh_t t]
    set X := hillSTM p (2 * Real.pi) t a₀ 0; set Y := (c + p t) • partialAGenerator
    set Z := hillSTM p t 0 a₀ 0; set W := rayInnerIntegral p n c ε t
    have hmat_alg : X * (ε • Y) * (Z + ε • W) = ε • (X * Y * Z) + (ε ^ 2) • (X * Y * W) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul]; ring
    rw [hmat_alg, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_duhamel_nat_sq_div_four_of_pos hp hn t Y]
    have htrY : Y.trace = 0 := by
      dsimp [Y]; rw [Matrix.trace_smul, trace_partialAGenerator, smul_zero]
    rw [htrY, mul_zero, smul_zero, zero_add, smul_eq_mul]
  have htr0 : (-1 : ℝ) ^ n * (hillMonodromy p a₀ 0).trace = 2 := by
    rw [trace_hillMonodromy_nat_sq_div_four]
    calc (-1 : ℝ) ^ n * (2 * (-1 : ℝ) ^ n)
        = 2 * ((-1 : ℝ) * (-1 : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = 2 := by norm_num
  calc (-1 : ℝ) ^ n * (hillMonodromy p (a₀ + c * ε) ε).trace - 2
      = (-1 : ℝ) ^ n * ((hillMonodromy p (a₀ + c * ε) ε).trace - (hillMonodromy p a₀ 0).trace) +
          ((-1 : ℝ) ^ n * (hillMonodromy p a₀ 0).trace - 2) := by ring
    _ = ε ^ 2 * rayDuhamelRemainder p n c ε := by
          rw [htr_diff, htr0, sub_self, add_zero]; dsimp [rayDuhamelRemainder]; ring

private lemma rayDuhamelRemainder_zero {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ} (hn : 0 < n)
    (c : ℝ) : rayDuhamelRemainder p n c 0 =
      (hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2 -
        (2 * Real.pi * c + ∫ t in (0 : ℝ)..(2 * Real.pi), p t) ^ 2) / (n : ℝ) ^ 2 := by
  set a₀ : ℝ := (n : ℝ) ^ 2 / 4
  let g₀ : ℝ → ℝ := fun t ↦ c + p t
  let g₁ : ℝ → ℝ := fun t ↦ (c + p t) * Real.cos ((n : ℝ) * t)
  let g₂ : ℝ → ℝ := fun t ↦ (c + p t) * Real.sin ((n : ℝ) * t)
  have hcos : Continuous (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin : Continuous (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hg₀ : Continuous g₀ := continuous_const.add hp
  have hg₁ : Continuous g₁ := hg₀.mul hcos
  have hg₂ : Continuous g₂ := hg₀.mul hsin
  have hK0 : ∀ t : ℝ, (-1 : ℝ) ^ n *
      (hillSTM p (2 * Real.pi) t a₀ 0 * ((c + p t) • partialAGenerator) *
        rayInnerIntegral p n c 0 t).trace =
      (2 / (n : ℝ) ^ 2) * (g₁ t * (∫ s in (0 : ℝ)..t, g₁ s) + g₂ t * (∫ s in (0 : ℝ)..t, g₂ s) -
        g₀ t * (∫ s in (0 : ℝ)..t, g₀ s)) := by
    intro t
    let L_t : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      traceCLMTongue.comp (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)
        (hillSTM p (2 * Real.pi) t a₀ 0 * ((c + p t) • partialAGenerator)))
    have hK_in0 : Continuous (fun s ↦ hillSTM p t s a₀ 0 * ((c + p s) • partialAGenerator) *
        TauCeti.dysonSeriesLeft (hillGenerator p (a₀ + c * 0) 0) s) :=
      (((continuous_hillSTM_left_tongue hp t a₀ 0).mul
        ((continuous_const.add hp).smul continuous_const))).mul
        (TauCeti.continuous_dysonSeriesLeft (continuous_hillGenerator hp (a₀ + c * 0) 0))
    have hcomm := (L_t.intervalIntegral_comp_comm
      (hK_in0.intervalIntegrable (μ := MeasureTheory.volume) 0 t)).symm
    have htr_eq : (hillSTM p (2 * Real.pi) t a₀ 0 * ((c + p t) • partialAGenerator) *
        rayInnerIntegral p n c 0 t).trace = ∫ s in (0 : ℝ)..t,
          (hillSTM p (2 * Real.pi) t a₀ 0 * ((c + p t) • partialAGenerator) *
            (hillSTM p t s a₀ 0 * ((c + p s) • partialAGenerator) *
              hillSTM p s 0 a₀ 0)).trace := by
      rw [← traceCLMTongue_apply]
      refine hcomm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
      rw [mul_zero, add_zero, ← hillSTM_zero_right]; exact traceCLMTongue_apply _
    rw [htr_eq, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr
        (fun s _ ↦ second_order_kernel_nat_sq_div_four hp hn c t s),
      intervalIntegral.integral_const_mul]; congr 1
    have hi1 := (hg₁.intervalIntegrable (μ := MeasureTheory.volume) 0 t).const_mul (g₁ t)
    have hi2 := (hg₂.intervalIntegrable (μ := MeasureTheory.volume) 0 t).const_mul (g₂ t)
    have hi0 := (hg₀.intervalIntegrable (μ := MeasureTheory.volume) 0 t).const_mul (g₀ t)
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi0, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hstep : rayDuhamelRemainder p n c 0 = (2 / (n : ℝ) ^ 2) *
      (((∫ s in (0 : ℝ)..(2 * Real.pi), g₁ s) ^ 2 / 2 +
        (∫ s in (0 : ℝ)..(2 * Real.pi), g₂ s) ^ 2 / 2) -
        (∫ s in (0 : ℝ)..(2 * Real.pi), g₀ s) ^ 2 / 2) := by
    rw [rayDuhamelRemainder, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr (fun t _ ↦ hK0 t), intervalIntegral.integral_const_mul]
    congr 1
    have hj1 := intervalIntegrable_mul_integral hg₁ (2 * Real.pi)
    have hj2 := intervalIntegrable_mul_integral hg₂ (2 * Real.pi)
    have hj0 := intervalIntegrable_mul_integral hg₀ (2 * Real.pi)
    rw [intervalIntegral.integral_sub (hj1.add hj2) hj0, intervalIntegral.integral_add hj1 hj2,
      integral_mul_integral_eq_sq_div_two hg₁, integral_mul_integral_eq_sq_div_two hg₂,
      integral_mul_integral_eq_sq_div_two hg₀]
  have hint_g₁ : (∫ s in (0 : ℝ)..(2 * Real.pi), g₁ s) = hillCosineIntegral p n :=
    (integral_const_add_mul_eq_zero_mean hp hcos (integral_cos_nat_mul_two_pi hn) c).trans
      (hillCosineIntegral_def p n).symm
  have hint_g₂ : (∫ s in (0 : ℝ)..(2 * Real.pi), g₂ s) = hillSineIntegral p n :=
    (integral_const_add_mul_eq_zero_mean hp hsin (integral_sin_nat_mul_two_pi hn) c).trans
      (hillSineIntegral_def p n).symm
  have hint_g₀ : (∫ s in (0 : ℝ)..(2 * Real.pi), g₀ s) =
      2 * Real.pi * c + ∫ s in (0 : ℝ)..(2 * Real.pi), p s := by
    dsimp [g₀]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hp.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hstep, hint_g₁, hint_g₂, hint_g₀]; field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- **General second-order Duhamel ray expansion at $(n^2 / 4, 0)$ ($n \ge 1$)**: for any
continuous forcing profile `p` (without assuming zero mean), $n \ge 1$, and ray slope $c \in
\mathbb{R}$,
$\lim_{\epsilon \to 0,\, \epsilon \ne 0}
((-1)^n \mathrm{Tr}\{\Theta(2\pi, 0; n^2 / 4 + c \epsilon, \epsilon)\} - 2) / \epsilon^2 =
(I_c^2 + I_s^2 - (2\pi c + \int_0^{2\pi} p(t)\,\mathrm{d}t)^2) / n^2$. -/
theorem tendsto_ray_hillTraceMap_nat_sq_div_four_general {p : ℝ → ℝ} (hp : Continuous p) {n : ℕ}
    (hn : 0 < n) (c : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        ((-1 : ℝ) ^ n * (hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace - 2) / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2 -
        (2 * Real.pi * c + ∫ t in (0 : ℝ)..(2 * Real.pi), p t) ^ 2) / (n : ℝ) ^ 2)) := by
  rw [← rayDuhamelRemainder_zero hp hn c]
  refine ((continuous_rayDuhamelRemainder hp n c).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [trace_hillMonodromy_ray_sub_two_eq hp hn c ε, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]

/-- **Second-order Duhamel ray expansion at $(n^2 / 4, 0)$ ($n \ge 1$) for zero-mean forcing**:
when `p` is continuous with $\int_0^{2\pi} p(t)\,\mathrm{d}t = 0$ and $n \ge 1$,
$\lim_{\epsilon \to 0,\, \epsilon \ne 0}
((-1)^n \mathrm{Tr}\{\Theta(2\pi, 0; n^2 / 4 + c \epsilon, \epsilon)\} - 2) / \epsilon^2 =
(I_c^2 + I_s^2 - 4\pi^2 c^2) / n^2$. -/
theorem tendsto_ray_hillTraceMap_nat_sq_div_four {p : ℝ → ℝ} (hp : Continuous p)
    (hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), p t) = 0) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        ((-1 : ℝ) ^ n * (hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace - 2) / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2 -
        4 * Real.pi ^ 2 * c ^ 2) / (n : ℝ) ^ 2)) := by
  have h := tendsto_ray_hillTraceMap_nat_sq_div_four_general hp hn c
  rwa [hmean, add_zero, show (2 * Real.pi * c) ^ 2 = 4 * Real.pi ^ 2 * c ^ 2 by ring] at h

private lemma mul_self_two_pi_abs (c : ℝ) :
    (2 * Real.pi * |c|) * (2 * Real.pi * |c|) = 4 * Real.pi ^ 2 * c ^ 2 := by
  calc (2 * Real.pi * |c|) * (2 * Real.pi * |c|)
      = 4 * Real.pi ^ 2 * |c| ^ 2 := by ring
    _ = 4 * Real.pi ^ 2 * c ^ 2 := by rw [sq_abs]

/-- **Arnold tongue instability cone at $(n^2 / 4, 0)$ ($n \ge 1$)**: for continuous zero-mean
forcing `p`, whenever $2\pi |c| < \sqrt{I_c^2 + I_s^2}$, there exists $\delta > 0$ such that
$2 < |\mathrm{Tr}\{\Theta(2\pi, 0; n^2 / 4 + c \epsilon, \epsilon)\}|$ for all $0 < |\epsilon| <
\delta$. -/
theorem exists_pos_two_lt_abs_trace_of_lt_tongue_slope {p : ℝ → ℝ} (hp : Continuous p)
    (hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), p t) = 0) {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hc : 2 * Real.pi * |c| <
      Real.sqrt (hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2)) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      2 < |(hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace| := by
  have hsq_lt : 4 * Real.pi ^ 2 * c ^ 2 <
      hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2 := by
    have hmul := mul_self_lt_mul_self (by positivity) hc
    rwa [Real.mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), mul_self_two_pi_abs] at hmul
  have hL_pos : 0 < (hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2 -
      4 * Real.pi ^ 2 * c ^ 2) / (n : ℝ) ^ 2 :=
    div_pos (sub_pos.mpr hsq_lt) (sq_pos_of_pos (Nat.cast_pos.mpr hn))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_ray_hillTraceMap_nat_sq_div_four hp hmean hn c).eventually (Ioi_mem_nhds hL_pos))
  refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_ne : ε ≠ 0 := abs_pos.mp hε_pos
  have hnum_pos : 0 < (-1 : ℝ) ^ n * (hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace - 2 :=
    (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hε_ne)).mp
      (hball ⟨by simpa [Real.dist_eq] using hε_lt, hε_ne⟩)
  have hle_abs : (-1 : ℝ) ^ n * (hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace ≤
      |(hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace| := by
    calc (-1 : ℝ) ^ n * (hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace
        ≤ |(-1 : ℝ) ^ n * (hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace| := le_abs_self _
      _ = |(hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith

/-- **Elliptic stability outside the Arnold tongue cone at $(n^2 / 4, 0)$ ($n \ge 1$)**: for
continuous zero-mean forcing `p`, whenever $\sqrt{I_c^2 + I_s^2} < 2\pi |c|$, there exists
$\delta > 0$ such that $|\mathrm{Tr}\{\Theta(2\pi, 0; n^2 / 4 + c \epsilon, \epsilon)\}| < 2$ for
all $0 < |\epsilon| < \delta$. -/
theorem exists_pos_abs_trace_lt_two_of_tongue_slope_lt {p : ℝ → ℝ} (hp : Continuous p)
    (hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), p t) = 0) {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hc : Real.sqrt (hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2) <
      2 * Real.pi * |c|) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      |(hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace| < 2 := by
  have hsq_gt : hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2 <
      4 * Real.pi ^ 2 * c ^ 2 := by
    have hmul := mul_self_lt_mul_self (Real.sqrt_nonneg _) hc
    rwa [Real.mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), mul_self_two_pi_abs] at hmul
  have hL_neg : (hillCosineIntegral p n ^ 2 + hillSineIntegral p n ^ 2 -
      4 * Real.pi ^ 2 * c ^ 2) / (n : ℝ) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hsq_gt) (sq_pos_of_pos (Nat.cast_pos.mpr hn))
  set f : ℝ → ℝ := fun ε ↦ (-1 : ℝ) ^ n * (hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace
  have hf_cont : Continuous f :=
    continuous_const.mul ((contDiff_trace_hillMonodromy hp).continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_id))
  have hf0 : f 0 = 2 := by
    dsimp [f]
    rw [mul_zero, add_zero, trace_hillMonodromy_nat_sq_div_four, ← mul_assoc,
      mul_comm ((-1 : ℝ) ^ n) 2, mul_assoc, ← mul_pow]; norm_num
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_ray_hillTraceMap_nat_sq_div_four hp hmean hn c).eventually (Iio_mem_nhds hL_neg))
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.mem_nhds_iff.mp
    (hf_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < f 0)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_ne : ε ≠ 0 := abs_pos.mp hε_pos
  have hq_neg : (f ε - 2) / ε ^ 2 < 0 :=
    hball₁ ⟨by simpa [Real.dist_eq] using hε_lt.trans_le (min_le_left _ _), hε_ne⟩
  have hf_lt_two : f ε < 2 := by
    by_contra! hge; exact not_le_of_gt hq_neg (div_nonneg (sub_nonneg.mpr hge) (sq_nonneg ε))
  have hf_pos : 0 < f ε :=
    hball₂ (by simpa [Real.dist_eq] using hε_lt.trans_le (min_le_right _ _))
  have habs_f : |f ε| = |(hillMonodromy p ((n : ℝ) ^ 2 / 4 + c * ε) ε).trace| := by
    dsimp [f]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs_f, abs_lt]; exact ⟨by linarith, hf_lt_two⟩

/-- Explicit first Fourier cosine integral of `Real.cos` over $[0, 2\pi]$:
$\int_0^{2\pi} \cos^2(t)\,\mathrm{d}t = \pi$. -/
theorem hillCosineIntegral_cos_one : hillCosineIntegral Real.cos 1 = Real.pi := by
  rw [hillCosineIntegral_def]
  have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun τ ↦ τ / 2 + Real.sin (2 * τ) / 4) (Real.cos t * Real.cos ((1 : ℕ) * t)) t :=
    fun t _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      refine (((hasDerivAt_id t).div_const 2).add ((hlin.sin).div_const 4)).congr_deriv ?_
      rw [Nat.cast_one, one_mul, Real.cos_two_mul]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * Real.pi)),
    show (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero, Real.sin_zero]; ring

/-- Explicit first Fourier sine integral of `Real.cos` over $[0, 2\pi]$:
$\int_0^{2\pi} \cos(t) \sin(t)\,\mathrm{d}t = 0$. -/
theorem hillSineIntegral_cos_one : hillSineIntegral Real.cos 1 = 0 := by
  rw [hillSineIntegral_def]
  have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun τ ↦ Real.sin τ ^ 2 / 2) (Real.cos t * Real.sin ((1 : ℕ) * t)) t :=
    fun t _ ↦ ((((Real.hasDerivAt_sin t).pow 2).div_const 2)).congr_deriv
      (by rw [Nat.cast_one, one_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * Real.pi)),
    Real.sin_two_pi, Real.sin_zero]; ring

/-- **Primary Arnold tongue instability of Mathieu's equation ($p = \cos$, $n = 1$)**: along every
ray $a = 1 / 4 + c \epsilon$ with $|c| < 1 / 2$ (in particular along $c = 0$, $a = 1 / 4$), there
exists $\delta > 0$ such that for all $0 < |\epsilon| < \delta$,
$2 < |\mathrm{Tr}\{\Theta(2\pi, 0; 1 / 4 + c \epsilon, \epsilon)\}|$ and Mathieu's equation admits
an exponentially growing trajectory. -/
theorem exists_mathieu_primary_tongue_instability {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      2 < |(hillMonodromy Real.cos (1 / 4 + c * ε) ε).trace| ∧
      ∃ x : ℝ → Fin 2 → ℝ,
        (∀ t, HasDerivAt x (hillGenerator Real.cos (1 / 4 + c * ε) ε t *ᵥ x t) t) ∧
        (∃ lam > 0, ∃ C > 0, ∀ k : ℕ,
          C * Real.exp (lam * (k * (2 * Real.pi))) ≤ ‖x (k * (2 * Real.pi))‖) ∧
        ∀ B : ℝ, ∃ t ≥ 0, B < ‖x t‖ := by
  have hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)), Real.sin_two_pi, Real.sin_zero,
      sub_self]
  have hcone : 2 * Real.pi * |c| <
      Real.sqrt (hillCosineIntegral Real.cos 1 ^ 2 + hillSineIntegral Real.cos 1 ^ 2) := by
    rw [hillCosineIntegral_cos_one, hillSineIntegral_cos_one, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq Real.pi_pos.le]
    nlinarith [Real.pi_pos]
  obtain ⟨δ, hδ_pos, htr⟩ := exists_pos_two_lt_abs_trace_of_lt_tongue_slope Real.continuous_cos
    hmean Nat.one_pos hcone
  refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hgt : 2 < |(hillMonodromy Real.cos (1 / 4 + c * ε) ε).trace| := by
    simpa using htr ε hε_pos hε_lt
  exact ⟨hgt, exists_exp_growth_of_two_lt_abs_trace Real.continuous_cos Real.cos_periodic hgt⟩

end Papers.arxiv_2408_08390

end
