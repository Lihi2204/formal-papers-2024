module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.MonodromyConjugation
public import Papers.arxiv_2404_06999.PropagatorApprox

/-!
# Monodromy Operator Asymptotic Remainder Estimate (Theorem 2.1)

This module proves Theorem 2.1 of Treschev's *On quantum Floquet theorem*, combining the forward
($t = 2\pi$)
and backward ($t = -2\pi$, adjoint) propagator mode estimates from `PropagatorApprox` to bound
the second-order monodromy remainder
$\mathcal{M}^{(2)} = \mathcal{M} - \mathcal{M}^{(0)} - \mathcal{M}^{(d)} - \mathcal{M}^{(1)}$.

## Main declarations

* `Papers.arxiv_2404_06999.monodromyRemConst`: explicit constant $c_{\mathcal{M}}(c_v, h, \alpha)$
  in Theorem 2.1.
* `Papers.arxiv_2404_06999.norm_seqMatrixEntry_monodromyRem_le`: Theorem 2.1, establishing
  $\|\mathcal{M}^{(2)}_{jk}\| \le
  \frac{c_{\mathcal{M}} e^{-\beta |j - k|}}
  {\langle j \rangle \langle k \rangle \langle j - k \rangle^{\alpha - 1}}$.

## Source correspondence

* Monodromy remainder estimate (`Theorem 2.1`): `monodromyRemConst`,
  `norm_seqMatrixEntry_monodromyRem_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace Interval Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-- Explicit constant $c_{\mathcal{M}} = c_{\mathcal{M}}(c_v, h, \alpha)$ in Theorem 2.1. -/
noncomputable def monodromyRemConst (c_v h : ℝ) (α : ℕ) : ℝ :=
  2 * (propApproxConst c_v h α (2 * Real.pi) +
    9 * (2 + 2 * Real.pi) * h * c_v)

lemma monodromyRemConst_nonneg {c_v h : ℝ} (hcv : 0 ≤ c_v) (hh : 0 < h) (α : ℕ) :
    0 ≤ monodromyRemConst c_v h α := by
  dsimp only [monodromyRemConst]
  have hp := propApproxConst_nonneg hcv hh Real.two_pi_pos.le α
  have hpi := Real.pi_pos.le
  positivity

private lemma spatialFourierCoeff_eq_zero_of_two_pi {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (m : ℤ)
    {T : ℝ} (hT : T = 2 * Real.pi ∨ T = -2 * Real.pi) :
    spatialFourierCoeff V m T = spatialFourierCoeff V m 0 := by
  rcases hT with rfl | rfl
  · simpa using periodic_spatialFourierCoeff hV.periodic_time m 0
  · have hper := periodic_spatialFourierCoeff hV.periodic_time m (-2 * Real.pi)
    simpa using hper.symm

private lemma norm_propagatorColumn_sub_monodromyApproxAt_le
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 3 ≤ α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h)
    {T : ℝ} (hT : T = 2 * Real.pi ∨ T = -2 * Real.pi) (k₀ k : ℤ) :
    ‖propagatorColumn V hV (show 2 ≤ α by omega) h k₀ T k -
        seqMatrixEntry
          (monodromyM0At h T + monodromyMdAt V hV h T +
            monodromyM1At V hV (show 2 ≤ α by omega) h T) k k₀‖ ≤
      (propApproxConst c_v h α (2 * Real.pi) +
        9 * (2 + 2 * Real.pi) * h * c_v) *
        Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  have hα2 : 2 ≤ α := by omega
  have hγ1 : 1 ≤ γ := by omega
  have hcv := hV.cv_nonneg
  have hTabs : |T| ≤ 2 * Real.pi := by
    rcases hT with rfl | rfl
    · rw [abs_of_pos Real.two_pi_pos]
    · rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
        abs_of_pos Real.two_pi_pos]
  have h_col := norm_propagatorColumn_sub_firstApproxMode_le hV hmean hα hγ1 hh k₀
    Real.two_pi_pos.le hTabs k
  have h_mode_sub :
      ‖firstApproxMode V h k₀ k T -
          seqMatrixEntry (monodromyM0At h T + monodromyMdAt V hV h T +
            monodromyM1At V hV hα2 h T) k k₀‖ ≤
        (9 * (2 + 2 * Real.pi) * h * c_v) *
          Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    rw [seqMatrixEntry_add, seqMatrixEntry_add, seqMatrixEntry_monodromyM0At,
      seqMatrixEntry_monodromyMdAt, seqMatrixEntry_monodromyM1At]
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      rw [firstApproxMode_self]
      have h0 : (∫ τ in (0 : ℝ)..T, spatialFourierCoeff V (-2 * k) τ) = 0 ∨ k ≠ -k := by
        by_cases hk0 : k = 0
        · left; subst hk0
          simp only [mul_zero]
          have hzero : ∀ τ : ℝ, spatialFourierCoeff V 0 τ = 0 := fun τ ↦ by
            simpa using (hasZeroSpatialMean_iff V).mp hmean τ
          simp [hzero]
        · right; omega
      have h_eq : freePhase h T k -
          ((if k = k then Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) else 0) +
            (if k = -k then
              (Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) /
                (Complex.I * (h : ℂ))) *
                ∫ τ in (0 : ℝ)..T, spatialFourierCoeff V (-2 * k) τ
            else 0) +
            (if k ^ 2 = k ^ 2 then 0 else
              spatialFourierCoeff V (k - k) 0 *
                (Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
                  Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) /
                ((k : ℂ) ^ 2 - (k : ℂ) ^ 2))) = 0 := by
        rcases h0 with hint0 | hne
        · have hint0' : ∫ τ in (0 : ℝ)..T, spatialFourierCoeff V (-(2 * k)) τ = 0 := by
            simpa [neg_mul] using hint0
          simp [freePhase_def, hint0']
        · simp [freePhase_def, hne]
      rw [h_eq, norm_zero]
      have hpi := Real.pi_pos.le
      exact div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (mul_nonneg (japaneseBracket_pow_pos _ _).le (japaneseBracket_pow_pos _ _).le)
    · by_cases hneg : k = -k₀
      · have hsq : k ^ 2 = k₀ ^ 2 := by rw [hneg]; ring
        have h_eq : firstApproxMode V h k₀ k T -
            ((if k = k₀ then
                Complex.exp (((T : ℂ) * (k₀ : ℂ) ^ 2) / (Complex.I * (h : ℂ))) else 0) +
              (if k = -k₀ then
                (Complex.exp (((T : ℂ) * (k₀ : ℂ) ^ 2) / (Complex.I * (h : ℂ))) /
                  (Complex.I * (h : ℂ))) *
                  ∫ τ in (0 : ℝ)..T, spatialFourierCoeff V (-2 * k₀) τ
              else 0) +
              (if k ^ 2 = k₀ ^ 2 then 0 else
                spatialFourierCoeff V (k - k₀) 0 *
                  (Complex.exp (((T : ℂ) * (k₀ : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
                    Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) /
                  ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2))) = 0 := by
          rw [firstApproxMode_of_ne V h hkk₀ T]
          simp only [hneg, ↓reduceIte, freePhase_def]
          have hsub_eq : (-k₀ - k₀ : ℤ) = -2 * k₀ := by ring
          have hsq_c : ((-k₀ : ℤ) : ℂ) ^ 2 = (k₀ : ℂ) ^ 2 := by push_cast; ring
          have hneg_ne : -k₀ ≠ k₀ := fun h ↦ hkk₀ (hneg.trans h)
          simp only [hsub_eq, hsq_c, sub_self, mul_zero, zero_div, Complex.exp_zero, mul_one,
            hneg_ne, ↓reduceIte]
          simp
        rw [h_eq, norm_zero]
        have hpi := Real.pi_pos.le
        exact div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
          (mul_nonneg (japaneseBracket_pow_pos _ _).le (japaneseBracket_pow_pos _ _).le)
      · have hsq : k ^ 2 ≠ k₀ ^ 2 := fun h ↦
          (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim hkk₀ hneg
        rw [firstApproxMode_eq_ibp hV hγ1 hh hsq T,
          spatialFourierCoeff_eq_zero_of_two_pi hV (k - k₀) hT]
        simp only [hkk₀, hneg, hsq, ↓reduceIte, zero_add, freePhase_def]
        have h_diff_eq :
            ((spatialFourierCoeff V (k - k₀) 0 *
                Complex.exp (((T : ℂ) * (k₀ : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
              spatialFourierCoeff V (k - k₀) 0 *
                Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) /
              ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2) + firstApproxRem V h k₀ k T) -
            spatialFourierCoeff V (k - k₀) 0 *
              (Complex.exp (((T : ℂ) * (k₀ : ℂ) ^ 2) / (Complex.I * (h : ℂ))) -
                Complex.exp (((T : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) /
              ((k₀ : ℂ) ^ 2 - (k : ℂ) ^ 2) =
            firstApproxRem V h k₀ k T := by ring
        rw [h_diff_eq]
        have hr := norm_firstApproxRem_le hV hγ hh k₀ k T
        have hpow : (japaneseBracket (k - k₀)) ^ (α - 1) ≤ (japaneseBracket (k - k₀)) ^ α :=
          pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
        calc
          ‖firstApproxRem V h k₀ k T‖
            ≤ 9 * (2 + |T|) * h * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ α) := hr
          _ ≤ 9 * (2 + 2 * Real.pi) * h * c_v * Real.exp (-β * |(k - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by linarith) hh.le) hcv)
                  (Real.exp_pos _).le)
                (mul_pos (japaneseBracket_pow_pos _ _) (japaneseBracket_pow_pos _ _))
                (mul_le_mul_of_nonneg_left hpow (japaneseBracket_pow_pos _ _).le)
  calc
    ‖propagatorColumn V hV hα2 h k₀ T k -
        seqMatrixEntry (monodromyM0At h T + monodromyMdAt V hV h T +
          monodromyM1At V hV hα2 h T) k k₀‖
      = ‖(propagatorColumn V hV hα2 h k₀ T k - firstApproxMode V h k₀ k T) +
          (firstApproxMode V h k₀ k T -
            seqMatrixEntry (monodromyM0At h T + monodromyMdAt V hV h T +
              monodromyM1At V hV hα2 h T) k k₀)‖ := by ring_nf
    _ ≤ ‖propagatorColumn V hV hα2 h k₀ T k - firstApproxMode V h k₀ k T‖ +
          ‖firstApproxMode V h k₀ k T -
            seqMatrixEntry (monodromyM0At h T + monodromyMdAt V hV h T +
              monodromyM1At V hV hα2 h T) k k₀‖ := norm_add_le _ _
    _ ≤ propApproxConst c_v h α (2 * Real.pi) * Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
        (9 * (2 + 2 * Real.pi) * h * c_v) *
          Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) :=
        add_le_add h_col h_mode_sub
    _ = (propApproxConst c_v h α (2 * Real.pi) +
          9 * (2 + 2 * Real.pi) * h * c_v) *
          Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring

/-- Theorem 2.1:
for any zero-mean potential $V \in C^{\alpha,\beta,\gamma}$ with $\alpha \ge 3$ and
$\gamma \ge 2$, and any $h > 0$, the remainder
$\mathcal{M}^{(2)} = \mathcal{M} - \mathcal{M}^{(0)} - \mathcal{M}^{(d)} - \mathcal{M}^{(1)}$
satisfies
$\|\mathcal{M}^{(2)}_{jk}\| \le
\frac{c_{\mathcal{M}} e^{-\beta |j - k|}}
{\langle j \rangle \langle k \rangle \langle j - k \rangle^{\alpha - 1}}$. -/
theorem norm_seqMatrixEntry_monodromyRem_le
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 3 ≤ α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h) (j k : ℤ) :
    ‖seqMatrixEntry
        (monodromySeq V hV (show 2 ≤ α by omega) h - monodromyM0 h - monodromyMd V hV h -
          monodromyM1 V hV (show 2 ≤ α by omega) h) j k‖ ≤
      monodromyRemConst c_v h α * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
  have hα2 : 2 ≤ α := by omega
  let C₁ : ℝ := propApproxConst c_v h α (2 * Real.pi) +
    9 * (2 + 2 * Real.pi) * h * c_v
  have hC₁ : 0 ≤ C₁ := by
    dsimp only [C₁]
    have hp := propApproxConst_nonneg hV.cv_nonneg hh Real.two_pi_pos.le α
    have hcv := hV.cv_nonneg
    have hpi := Real.pi_pos.le
    positivity
  let R_op : SeqL2 →L[ℂ] SeqL2 :=
    monodromySeq V hV hα2 h - monodromyM0 h - monodromyMd V hV h - monodromyM1 V hV hα2 h
  have h_fwd : ‖seqMatrixEntry R_op j k‖ ≤
      C₁ * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket k) ^ 2 * (japaneseBracket (j - k)) ^ (α - 1)) := by
    have h1 := norm_propagatorColumn_sub_monodromyApproxAt_le hV hmean hα hγ hh
      (T := 2 * Real.pi) (Or.inl rfl) k j
    have heq : seqMatrixEntry R_op j k =
        propagatorColumn V hV hα2 h k (2 * Real.pi) j -
          seqMatrixEntry (monodromyM0At h (2 * Real.pi) + monodromyMdAt V hV h (2 * Real.pi) +
            monodromyM1At V hV hα2 h (2 * Real.pi)) j k := by
      dsimp only [R_op]
      rw [propagatorColumn_two_pi, ← monodromyM0_def, ← monodromyMd_def, ← monodromyM1_def]
      simp [seqMatrixEntry_sub, seqMatrixEntry_add, sub_sub]
    rw [heq]
    exact h1
  have h_bwd : ‖seqMatrixEntry R_op j k‖ ≤
      C₁ * Real.exp (-β * |(j - k : ℝ)|) /
        ((japaneseBracket j) ^ 2 * (japaneseBracket (j - k)) ^ (α - 1)) := by
    have h1 := norm_propagatorColumn_sub_monodromyApproxAt_le hV hmean hα hγ hh
      (T := -2 * Real.pi) (Or.inr rfl) j k
    have hadj : ContinuousLinearMap.adjoint R_op =
        schrodingerPropagatorSeq V hV hα2 h (-2 * Real.pi) -
          (monodromyM0At h (-2 * Real.pi) + monodromyMdAt V hV h (-2 * Real.pi) +
            monodromyM1At V hV hα2 h (-2 * Real.pi)) := by
      dsimp only [R_op]
      rw [map_sub, map_sub, map_sub,
        ← schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq,
        monodromyM0_def, adjoint_monodromyM0At,
        monodromyMd_def, adjoint_monodromyMdAt,
        monodromyM1_def, adjoint_monodromyM1At]
      abel
    have h_star_eq : star (seqMatrixEntry R_op j k) =
        propagatorColumn V hV hα2 h j (-2 * Real.pi) k -
          seqMatrixEntry (monodromyM0At h (-2 * Real.pi) + monodromyMdAt V hV h (-2 * Real.pi) +
            monodromyM1At V hV hα2 h (-2 * Real.pi)) k j := by
      rw [← seqMatrixEntry_adjoint R_op k j, hadj, seqMatrixEntry_sub,
        propagatorColumn_neg_two_pi, schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq]
    rw [← norm_star, h_star_eq, abs_sub_comm (j : ℝ) (k : ℝ), japaneseBracket_sub_comm j k]
    exact h1
  by_cases hjk : japaneseBracket j ≤ japaneseBracket k
  · have hmul_le : japaneseBracket j * japaneseBracket k ≤ (japaneseBracket k) ^ 2 := by
      nlinarith [japaneseBracket_pos j, japaneseBracket_pos k]
    calc
      ‖seqMatrixEntry R_op j k‖
        ≤ C₁ * Real.exp (-β * |(j - k : ℝ)|) /
            ((japaneseBracket k) ^ 2 * (japaneseBracket (j - k)) ^ (α - 1)) := h_fwd
      _ ≤ C₁ * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) :=
          div_le_div_of_nonneg_left (mul_nonneg hC₁ (Real.exp_pos _).le)
            (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _))
              (japaneseBracket_pow_pos _ _))
            (mul_le_mul_of_nonneg_right hmul_le (japaneseBracket_pow_pos _ _).le)
      _ ≤ monodromyRemConst c_v h α * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
          dsimp only [monodromyRemConst, C₁]
          refine div_le_div_of_nonneg_right ?_
            (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
              (japaneseBracket_pow_pos _ _).le)
          nlinarith [Real.exp_pos (-β * |(j - k : ℝ)|)]
  · push Not at hjk
    have hmul_le : japaneseBracket j * japaneseBracket k ≤ (japaneseBracket j) ^ 2 := by
      nlinarith [japaneseBracket_pos j, japaneseBracket_pos k]
    calc
      ‖seqMatrixEntry R_op j k‖
        ≤ C₁ * Real.exp (-β * |(j - k : ℝ)|) /
            ((japaneseBracket j) ^ 2 * (japaneseBracket (j - k)) ^ (α - 1)) := h_bwd
      _ ≤ C₁ * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) :=
          div_le_div_of_nonneg_left (mul_nonneg hC₁ (Real.exp_pos _).le)
            (mul_pos (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _))
              (japaneseBracket_pow_pos _ _))
            (mul_le_mul_of_nonneg_right hmul_le (japaneseBracket_pow_pos _ _).le)
      _ ≤ monodromyRemConst c_v h α * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
          dsimp only [monodromyRemConst, C₁]
          refine div_le_div_of_nonneg_right ?_
            (mul_nonneg (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
              (japaneseBracket_pow_pos _ _).le)
          nlinarith [Real.exp_pos (-β * |(j - k : ℝ)|)]

end Papers.arxiv_2404_06999
