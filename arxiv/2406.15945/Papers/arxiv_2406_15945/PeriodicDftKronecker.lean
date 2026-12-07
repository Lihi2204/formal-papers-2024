module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15945.AsymptoticGammaBeta

/-!
# Periodic DFT Codebook Orthogonality and End-to-End Kronecker CRB Factorization

This module establishes the periodic discrete Fourier transform (DFT) codebook column
orthogonality across $Q = L M_{\mathrm{I}}$ snapshots, the exact probing-power and transmit-steering
derivative correlation identities under the periodic DFT codebook, and the end-to-end Kronecker
Cramér-Rao bound (CRB) factorization on the vectorized echoed observation model.

## Main declarations

* `Papers.arxiv_2406_15945.sum_star_dftColumn_mul_dftColumn`,
  `sum_star_periodicDftSignal_correl_mul`, `periodicDftSignal_correl_norm_sq`,
  `periodicDftSignal_probingPower_eq`, `periodicDftSignal_deriv_correl_norm_sq`,
  `periodicDftSignal_deriv_correl_eq_double_sum_re`:
  Periodic DFT column orthogonality over $Q = L M_{\mathrm{I}}$ snapshots and exact probing-power
  and derivative-correlation identities.
* `Papers.arxiv_2406_15945.SignalObsIdx`, `txCodebookVec`, `rxPatternVec`, `vecSignalMeanVec`,
  `vecSignalMeanVec_eq_mul`, `deriv_patternWeightedRxSector`,
  `deriv_patternWeightedTxSector_eq_star`, `deriv_txCodebookVec`, `deriv_vecSignalMeanVec`,
  `cramerRaoBoundGeneral_vecSignalMeanVec_eq`:
  End-to-end vectorized observation index, Leibniz derivative, and Kronecker CRB reduction on
  `vecSignalMeanEntry`.

## Source correspondence

* Section II.C:
  periodic DFT radiation codebook and vectorized echoed signal model.
* Section III.A:
  end-to-end Kronecker CRB reduction and exact probing-power representation.
* Section III.B and Appendix A.2: periodic DFT correlation identities for
  $\mathbf{b}^{\mathrm{p}}(\theta)^H \mathbf{X}^H$ and
  $\dot{\mathbf{b}}^{\mathrm{p}}(\theta)^T \mathbf{R}_X \dot{\mathbf{b}}^{\mathrm{p}}(\theta)^*$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix ComplexConjugate

/-! ### Private Algebraic, Summation, and Calculus Helpers -/

private theorem mul_geom_sum (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply]; ring

private theorem self_mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private theorem hasDerivAt_star_complex {f : ℝ → ℂ} {df : ℂ} {θ : ℝ} (hf : HasDerivAt f df θ) :
    HasDerivAt (fun t ↦ star (f t)) (star df) θ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt θ hf

private theorem deriv_star_complex (f : ℝ → ℂ) (θ : ℝ) :
    deriv (fun t ↦ star (f t)) θ = star (deriv f θ) := by
  by_cases hf : DifferentiableAt ℝ f θ
  · exact (hasDerivAt_star_complex hf.hasDerivAt).deriv
  · have hsf : ¬ DifferentiableAt ℝ (fun t ↦ star (f t)) θ := fun h ↦
      hf (by simpa only [star_star] using (hasDerivAt_star_complex h.hasDerivAt).differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hsf, star_zero]

private theorem hasDerivAt_sum_apply {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {df : ι → ℂ} {θ : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (df i) θ) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, df i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const θ (0 : ℂ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem abs_sin_pi_mul_pos {x : ℝ} (hx_pos : 0 < |x|) (hx_lt : |x| < 1) :
    0 < |Real.sin (Real.pi * x)| := by
  have hs : 0 < Real.sin (Real.pi * |x|) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx_pos) (by nlinarith [Real.pi_pos])
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hs; exact abs_pos.mpr hs.ne'
  · rw [show Real.pi * x = -(Real.pi * |x|) by rw [abs_of_neg hx]; ring,
      Real.sin_neg, abs_neg]; exact abs_pos.mpr hs.ne'

/-! ### Section 1: Periodic DFT Codebook Orthogonality and Exact Probing Power -/

/-- Orthogonality of columns of the $M_{\mathrm{I}}$-point discrete Fourier transform codebook
repeated periodically across $Q = L M_{\mathrm{I}}$ snapshots:
$\sum_{q=0}^{L M_{\mathrm{I}} - 1} \overline{[\mathbf{f}_q]_{m_1}} [\mathbf{f}_q]_{m_2} =
L M_{\mathrm{I}} \delta_{m_1, m_2}$. -/
theorem sum_star_dftColumn_mul_dftColumn (L M_I : ℕ) (hM : 0 < M_I) (m₁ m₂ : Fin M_I) :
    ∑ q : Fin (L * M_I), star (dftColumn M_I q m₁) * dftColumn M_I q m₂ =
      if m₁ = m₂ then ((L * M_I : ℕ) : ℂ) else 0 := by
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [ite_true, star_dftColumn_mul_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hm, ite_false]
    set δ : ℝ := ((m₁ : ℝ) - (m₂ : ℝ)) / (M_I : ℝ)
    set ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ))
    have hM_pos : (0 : ℝ) < (M_I : ℝ) := Nat.cast_pos.mpr hM
    have hM_ne : (M_I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have h_term : ∀ q : ℕ, star (dftColumn M_I q m₁) * dftColumn M_I q m₂ = ω ^ q := by
      intro q; rw [dftColumn_def, dftColumn_def]
      have h_conj :
          star (Complex.exp (-Complex.I *
            (2 * (Real.pi : ℂ) * ((m₁ : ℝ) : ℂ) * ((q : ℝ) : ℂ) / ((M_I : ℝ) : ℂ)))) =
          Complex.exp (Complex.I *
            (2 * (Real.pi : ℂ) * ((m₁ : ℝ) : ℂ) * ((q : ℝ) : ℂ) / ((M_I : ℝ) : ℂ))) := by
        change (starRingEnd ℂ) (Complex.exp _) = _
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
          neg_neg]
      rw [h_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1
      dsimp [ω, δ]; push_cast; field_simp [hM_ne]; ring
    simp_rw [h_term]
    rw [Fin.sum_univ_eq_sum_range (fun q ↦ ω ^ q) (L * M_I)]
    have hω_pow : ω ^ (L * M_I) = 1 := by
      dsimp [ω, δ]; rw [← Complex.exp_nat_mul]
      have h_exp :
          ((L * M_I : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi *
            (((m₁ : ℝ) - (m₂ : ℝ)) / (M_I : ℝ)) : ℝ) : ℂ)) =
          (((L : ℤ) * ((m₁ : ℤ) - (m₂ : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hM_ne]
      rw [h_exp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hω_ne : ω ≠ 1 := by
      intro h_eq
      have h_cos : Real.cos (2 * (Real.pi * δ)) = 1 := by
        have h_re : ω.re = Real.cos (2 * Real.pi * δ) := by
          dsimp [ω]; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
        rw [← mul_assoc, ← h_re, h_eq, Complex.one_re]
      have h_sin_zero : Real.sin (Real.pi * δ) ^ 2 = 0 := by
        nlinarith [Real.cos_two_mul (Real.pi * δ), Real.sin_sq_add_cos_sq (Real.pi * δ), h_cos]
      have hδ_pos : 0 < |δ| := by
        dsimp [δ]; rw [abs_div, abs_of_pos hM_pos]
        refine div_pos (abs_pos.mpr fun h ↦ hm (Fin.ext (Nat.cast_injective (by linarith :
          ((m₁ : ℕ) : ℝ) = ((m₂ : ℕ) : ℝ))))) hM_pos
      have hδ_lt : |δ| < 1 := by
        dsimp [δ]; rw [abs_div, abs_of_pos hM_pos, div_lt_one hM_pos, abs_lt]
        have hm₁ : (m₁ : ℝ) < (M_I : ℝ) := Nat.cast_lt.mpr m₁.2
        have hm₂ : (m₂ : ℝ) < (M_I : ℝ) := Nat.cast_lt.mpr m₂.2
        have hm₁_nn : (0 : ℝ) ≤ (m₁ : ℕ) := Nat.cast_nonneg (m₁ : ℕ)
        have hm₂_nn : (0 : ℝ) ≤ (m₂ : ℕ) := Nat.cast_nonneg (m₂ : ℕ)
        constructor <;> linarith
      have h_abs_pos := abs_sin_pi_mul_pos hδ_pos hδ_lt
      nlinarith [sq_pos_of_pos h_abs_pos, sq_abs (Real.sin (Real.pi * δ))]
    have h_geom := mul_geom_sum ω (L * M_I)
    rw [hω_pow, sub_self] at h_geom
    exact (mul_eq_zero.mp h_geom).resolve_left (sub_ne_zero.mpr hω_ne)

/-- Bilinear correlation identity for the periodic DFT radiation codebook across $Q = L M$
snapshots and $L$ sectors: the snapshot inner product reduces to $P^{\mathrm{tr}}$ times the
elementwise inner product of the sector-summed weight vectors. -/
theorem sum_star_periodicDftSignal_correl_mul (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M : ℕ)
    (hL : 0 < L) (hM : 0 < M) (w₁ w₂ : ℕ → Fin M → ℂ) :
    ∑ q : Fin (L * M),
      star (∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (w₁ l m) * periodicDftSignal P_tr L M q m) *
      (∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (w₂ l m) * periodicDftSignal P_tr L M q m) =
      (P_tr : ℂ) * ∑ m : Fin M,
        (∑ l ∈ Finset.Icc 1 L, w₁ l m) * star (∑ l ∈ Finset.Icc 1 L, w₂ l m) := by
  set c : ℝ := Real.sqrt (P_tr / ((L : ℝ) * (M : ℝ)))
  set W₁ : Fin M → ℂ := fun m ↦ ∑ l ∈ Finset.Icc 1 L, w₁ l m
  set W₂ : Fin M → ℂ := fun m ↦ ∑ l ∈ Finset.Icc 1 L, w₂ l m
  have h_col : ∀ (w : ℕ → Fin M → ℂ) (q : Fin (L * M)),
      (∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M, star (w l m) * periodicDftSignal P_tr L M q m) =
        (c : ℂ) * ∑ m : Fin M, star (∑ l ∈ Finset.Icc 1 L, w l m) * dftColumn M q m := by
    intro w q; rw [Finset.sum_comm]
    simp_rw [periodicDftSignal_def, ← Finset.sum_mul, ← star_sum]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by dsimp [c]; ring
  simp_rw [h_col w₁, h_col w₂]
  have h_sum : ∀ q : Fin (L * M),
      star ((c : ℂ) * ∑ m : Fin M, star (W₁ m) * dftColumn M q m) *
        ((c : ℂ) * ∑ m : Fin M, star (W₂ m) * dftColumn M q m) =
      ((c ^ 2 : ℝ) : ℂ) * ∑ m₁ : Fin M, ∑ m₂ : Fin M,
        (W₁ m₁ * star (W₂ m₂)) * (star (dftColumn M q m₁) * dftColumn M q m₂) := by
    intro q
    have h_st : star ((c : ℂ) * ∑ m : Fin M, star (W₁ m) * dftColumn M q m) =
        (c : ℂ) * ∑ m₁ : Fin M, W₁ m₁ * star (dftColumn M q m₁) := by
      rw [star_mul, star_sum, mul_comm]; congr 1
      · simp only [Complex.star_def, Complex.conj_ofReal]
      · refine Finset.sum_congr rfl fun m₁ _ ↦ by rw [star_mul, star_star, mul_comm]
    rw [h_st, mul_mul_mul_comm, ← Complex.ofReal_mul, ← sq, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
  rw [Finset.sum_congr rfl fun q _ ↦ h_sum q, ← Finset.mul_sum, Finset.sum_comm]
  have h_in :
      (∑ m₁ : Fin M, ∑ q : Fin (L * M), ∑ m₂ : Fin M,
        (W₁ m₁ * star (W₂ m₂)) * (star (dftColumn M q m₁) * dftColumn M q m₂)) =
      ((L * M : ℕ) : ℂ) * ∑ m₁ : Fin M, W₁ m₁ * star (W₂ m₁) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_star_dftColumn_mul_dftColumn L M hM, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hc_sq : c ^ 2 = P_tr / ((L : ℝ) * (M : ℝ)) :=
    Real.sq_sqrt (div_nonneg hP (by positivity))
  rw [h_in, hc_sq, ← mul_assoc]
  congr 1; push_cast
  field_simp [Nat.cast_ne_zero.mpr hL.ne', Nat.cast_ne_zero.mpr hM.ne']

/-- Squared Euclidean norm of the periodic DFT codebook correlation across $Q = L M$ snapshots:
$\sum_{q=0}^{L M - 1} \left\|\sum_{l=1}^L \sum_{m=0}^{M-1} \overline{w_{l, m}}
[\mathbf{x}_{l, q}]_m\right\|^2 = P^{\mathrm{tr}} \sum_{m=0}^{M-1} \left\|\sum_{l=1}^L
w_{l, m}\right\|^2$. -/
theorem periodicDftSignal_correl_norm_sq (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M : ℕ)
    (hL : 0 < L) (hM : 0 < M) (w : ℕ → Fin M → ℂ) :
    ∑ q : Fin (L * M),
      ‖∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (w l m) * periodicDftSignal P_tr L M q m‖ ^ 2 =
      P_tr * ∑ m : Fin M, ‖∑ l ∈ Finset.Icc 1 L, w l m‖ ^ 2 := by
  refine Complex.ofReal_inj.mp ?_
  calc ((∑ q : Fin (L * M), ‖∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
          star (w l m) * periodicDftSignal P_tr L M q m‖ ^ 2 : ℝ) : ℂ)
      = ∑ q : Fin (L * M),
          star (∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
            star (w l m) * periodicDftSignal P_tr L M q m) *
          (∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
            star (w l m) * periodicDftSignal P_tr L M q m) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (star_mul_self_eq_norm_sq _).symm
    _ = (P_tr : ℂ) * ∑ m : Fin M, (∑ l ∈ Finset.Icc 1 L, w l m) *
          star (∑ l ∈ Finset.Icc 1 L, w l m) :=
        sum_star_periodicDftSignal_correl_mul P_tr hP L M hL hM w w
    _ = ((P_tr * ∑ m : Fin M, ‖∑ l ∈ Finset.Icc 1 L, w l m‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [self_mul_star_eq_norm_sq, ← Complex.ofReal_sum, Complex.ofReal_mul]

/-- Exact probing-power identity $\|\mathbf{b}^{\mathrm{p}}(\theta)^H \mathbf{X}^H\|^2 = e(\theta)$
under the periodic DFT radiation codebook over $Q = L M$ snapshots. -/
theorem periodicDftSignal_probingPower_eq (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M : ℕ)
    (hL : 0 < L) (hM : 0 < M) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    ∑ q : Fin (L * M),
      ‖∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (patternWeightedTxSector L M l F θ m) * periodicDftSignal P_tr L M q m‖ ^ 2 =
      probingPowerExact P_tr L M F θ := by
  rw [periodicDftSignal_correl_norm_sq P_tr hP L M hL hM, probingPowerExact_def]

/-- Exact derivative-correlation identity
$\dot{\mathbf{b}}^{\mathrm{p}}(\theta)^T \mathbf{R}_X \dot{\mathbf{b}}^{\mathrm{p}}(\theta)^* =
P^{\mathrm{tr}} \left\|\sum_{l=1}^L \dot{\mathbf{b}}^{\mathrm{p}}_l(\theta)\right\|^2$ under the
periodic DFT radiation codebook over $Q = L M$ snapshots. -/
theorem periodicDftSignal_deriv_correl_norm_sq (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M : ℕ)
    (hL : 0 < L) (hM : 0 < M) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    ∑ q : Fin (L * M),
      ‖∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (deriv (fun t ↦ patternWeightedTxSector L M l F t m) θ) *
          periodicDftSignal P_tr L M q m‖ ^ 2 =
      P_tr * ∑ m : Fin M,
        ‖∑ l ∈ Finset.Icc 1 L, deriv (fun t ↦ patternWeightedTxSector L M l F t m) θ‖ ^ 2 :=
  periodicDftSignal_correl_norm_sq P_tr hP L M hL hM _

/-- Double-sector sum expansion of the periodic DFT transmit-derivative correlation:
$\sum_{q=0}^{L M - 1} \|\dot{\mathbf{b}}^{\mathrm{p}}(\theta)^H \mathbf{x}_q\|^2 =
P^{\mathrm{tr}} \mathfrak{R}\left\{\sum_{l_1=1}^L \sum_{l_2=1}^L
\dot{\mathbf{b}}^{\mathrm{p}}_{l_1}(\theta)^T
\dot{\mathbf{b}}^{\mathrm{p}}_{l_2}(\theta)^*\right\}$. -/
theorem periodicDftSignal_deriv_correl_eq_double_sum_re (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M : ℕ)
    (hL : 0 < L) (hM : 0 < M) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    ∑ q : Fin (L * M),
      ‖∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        star (deriv (fun t ↦ patternWeightedTxSector L M l F t m) θ) *
          periodicDftSignal P_tr L M q m‖ ^ 2 =
      P_tr * (∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L, ∑ m : Fin M,
        deriv (fun t ↦ patternWeightedTxSector L M l₁ F t m) θ *
          star (deriv (fun t ↦ patternWeightedTxSector L M l₂ F t m) θ)).re := by
  rw [periodicDftSignal_deriv_correl_norm_sq P_tr hP L M hL hM F θ]; congr 1
  have h_eq :
      ((∑ m : Fin M, ‖∑ l ∈ Finset.Icc 1 L,
          deriv (fun t ↦ patternWeightedTxSector L M l F t m) θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ l₁ ∈ Finset.Icc 1 L, ∑ l₂ ∈ Finset.Icc 1 L, ∑ m : Fin M,
        deriv (fun t ↦ patternWeightedTxSector L M l₁ F t m) θ *
          star (deriv (fun t ↦ patternWeightedTxSector L M l₂ F t m) θ) := by
    rw [Complex.ofReal_sum]
    simp_rw [← self_mul_star_eq_norm_sq, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simpa only [Complex.ofReal_re] using congrArg Complex.re h_eq

/-! ### Section 2: End-to-End Kronecker CRB on `vecSignalMeanEntry` -/

/-- Finite index type $Q \times (L \times M_{\mathrm{S}})$ indexing the vectorized echoed signal
observations across snapshots $q \in \{0, \dots, Q - 1\}$, sectors $l \in \{1, \dots, L\}$, and
sensors $m \in \{0, \dots, M_{\mathrm{S}} - 1\}$. -/
abbrev SignalObsIdx (L M_S Q : ℕ) : Type := Fin Q × (Fin L × Fin M_S)

/-- Transmit codebook-projected steering vector
$[\mathbf{X}^T \mathbf{b}^{\mathrm{p}}(\theta)^*]_q = \sum_{l=1}^L \sum_{m=0}^{M_{\mathrm{I}}-1}
[\mathbf{x}_{l, q}]_m \overline{[\mathbf{b}^{\mathrm{p}}_l(\theta)]_m}$ across snapshots
$q \in \{0, \dots, Q - 1\}$. -/
noncomputable def txCodebookVec (L M_I Q : ℕ) (F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (q : Fin Q) : ℂ :=
  ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M_I,
    X l q m * star (patternWeightedTxSector L M_I l F_I θ m)

/-- Definitional expansion of `txCodebookVec`. -/
theorem txCodebookVec_def (L M_I Q : ℕ) (F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (q : Fin Q) :
    txCodebookVec L M_I Q F_I X θ q =
      ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M_I,
        X l q m * star (patternWeightedTxSector L M_I l F_I θ m) := rfl

/-- Stacked pattern-weighted receive steering vector
$[\mathbf{a}^{\mathrm{p}}(\theta)]_{(l, m)} = F_{\mathrm{S}}(\theta, l + 1)
[\mathbf{a}_{l+1}(\theta)]_m$ indexed over `Fin L × Fin M_S` via $l \mapsto l + 1$. -/
noncomputable def rxPatternVec (L M_S : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (r : Fin L × Fin M_S) : ℂ :=
  patternWeightedRxSector L M_S (r.1.1 + 1) F_S θ r.2

/-- Definitional expansion of `rxPatternVec`. -/
theorem rxPatternVec_def (L M_S : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) (r : Fin L × Fin M_S) :
    rxPatternVec L M_S F_S θ r = patternWeightedRxSector L M_S (r.1.1 + 1) F_S θ r.2 := rfl

/-- Vectorized echoed signal mean $\boldsymbol{\mu}(\theta)$ on `SignalObsIdx L M_S Q`, mapping
$(q, (l, m))$ to `vecSignalMeanEntry` at snapshot $q$, sector $l + 1$, and sensor $m$. -/
noncomputable def vecSignalMeanVec (L M_S M_I Q : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (p : SignalObsIdx L M_S Q) : ℂ :=
  vecSignalMeanEntry L M_S M_I F_S F_I X θ p.1 (p.2.1.1 + 1) p.2.2

/-- Definitional expansion of `vecSignalMeanVec`. -/
theorem vecSignalMeanVec_def (L M_S M_I Q : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (p : SignalObsIdx L M_S Q) :
    vecSignalMeanVec L M_S M_I Q F_S F_I X θ p =
      vecSignalMeanEntry L M_S M_I F_S F_I X θ p.1 (p.2.1.1 + 1) p.2.2 := rfl

/-- Exact Kronecker factorization of `vecSignalMeanVec` into `txCodebookVec` and `rxPatternVec`. -/
theorem vecSignalMeanVec_eq_mul (L M_S M_I Q : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (p : SignalObsIdx L M_S Q) :
    vecSignalMeanVec L M_S M_I Q F_S F_I X θ p =
      txCodebookVec L M_I Q F_I X θ p.1 * rxPatternVec L M_S F_S θ p.2 := by
  rw [vecSignalMeanVec_def, vecSignalMeanEntry_def, txCodebookVec_def, rxPatternVec_def]

/-- Scalar `HasDerivAt` for the pattern-weighted receive steering vector entry
$F_{\mathrm{S}}(\theta, l) [\mathbf{a}_l(\theta)]_m$. -/
theorem hasDerivAt_patternWeightedRxSector (L M_S l : ℕ) (F_S dF_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (hFS : HasDerivAt (fun t ↦ F_S t l) (dF_S θ l) θ) (m : Fin M_S) :
    HasDerivAt (fun t ↦ patternWeightedRxSector L M_S l F_S t m)
      ((dF_S θ l : ℂ) * rxSteeringSector L M_S l θ m +
        (F_S θ l : ℂ) * deriv (fun t ↦ rxSteeringSector L M_S l t m) θ) θ := by
  have h_eq : (fun t ↦ patternWeightedRxSector L M_S l F_S t m) =
      fun t ↦ (F_S t l : ℂ) * rxSteeringSector L M_S l t m :=
    funext fun t ↦ patternWeightedRxSector_def L M_S l F_S t m
  rw [h_eq, deriv_rxSteeringSector]
  exact hFS.ofReal_comp.mul (hasDerivAt_rxSteeringSector L M_S l θ m)

/-- Angular derivative of `patternWeightedRxSector` when $F_{\mathrm{S}}(\cdot, l)$ has derivative
`dF_S θ l` at $\theta$. -/
theorem deriv_patternWeightedRxSector (L M_S l : ℕ) (F_S dF_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (hFS : HasDerivAt (fun t ↦ F_S t l) (dF_S θ l) θ) (m : Fin M_S) :
    deriv (fun t ↦ patternWeightedRxSector L M_S l F_S t m) θ =
      (dF_S θ l : ℂ) * rxSteeringSector L M_S l θ m +
        (F_S θ l : ℂ) * deriv (fun t ↦ rxSteeringSector L M_S l t m) θ :=
  (hasDerivAt_patternWeightedRxSector L M_S l F_S dF_S θ hFS m).deriv

/-- Scalar `HasDerivAt` for the pattern-weighted transmit steering vector entry
$F_{\mathrm{I}}(\theta, l) [\mathbf{b}_l(\theta)]_m$. -/
theorem hasDerivAt_patternWeightedTxSector (L M_I l : ℕ) (F_I dF_I : ℝ → ℕ → ℝ) (θ : ℝ)
    (hFI : HasDerivAt (fun t ↦ F_I t l) (dF_I θ l) θ) (m : Fin M_I) :
    HasDerivAt (fun t ↦ patternWeightedTxSector L M_I l F_I t m)
      (star ((dF_I θ l : ℂ) * rxSteeringSector L M_I l θ m +
        (F_I θ l : ℂ) * deriv (fun t ↦ rxSteeringSector L M_I l t m) θ)) θ := by
  have h_eq : (fun t ↦ patternWeightedTxSector L M_I l F_I t m) =
      fun t ↦ star (patternWeightedRxSector L M_I l F_I t m) :=
    funext fun t ↦ patternWeightedTxSector_eq_star_patternWeightedRxSector L M_I l F_I t m
  rw [h_eq]
  exact hasDerivAt_star_complex (hasDerivAt_patternWeightedRxSector L M_I l F_I dF_I θ hFI m)

/-- Conjugation symmetry of the angular derivatives of pattern-weighted transmit and receive
steering vectors sharing array size $M$ and pattern $F$:
$\dot{\mathbf{b}}^{\mathrm{p}}_l(\theta) = \overline{\dot{\mathbf{a}}^{\mathrm{p}}_l(\theta)}$. -/
theorem deriv_patternWeightedTxSector_eq_star (L M l : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) (m : Fin M) :
    deriv (fun t ↦ patternWeightedTxSector L M l F t m) θ =
      star (deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ) := by
  have h_eq : (fun t ↦ patternWeightedTxSector L M l F t m) =
      fun t ↦ star (patternWeightedRxSector L M l F t m) :=
    funext fun t ↦ patternWeightedTxSector_eq_star_patternWeightedRxSector L M l F t m
  rw [h_eq, deriv_star_complex]

/-- Scalar `HasDerivAt` of `txCodebookVec` at $\theta$. -/
theorem hasDerivAt_txCodebookVec (L M_I Q : ℕ) (F_I dF_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ)
    (hFI : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_I t l) (dF_I θ l) θ) (q : Fin Q) :
    HasDerivAt (fun t ↦ txCodebookVec L M_I Q F_I X t q)
      (∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M_I,
        X l q m * star (deriv (fun t ↦ patternWeightedTxSector L M_I l F_I t m) θ)) θ := by
  have h_eq : (fun t ↦ txCodebookVec L M_I Q F_I X t q) =
      fun t ↦ ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M_I,
        X l q m * star (patternWeightedTxSector L M_I l F_I t m) :=
    funext fun t ↦ txCodebookVec_def L M_I Q F_I X t q
  rw [h_eq]
  refine hasDerivAt_sum_apply (Finset.Icc 1 L) fun l hl ↦
    hasDerivAt_sum_apply Finset.univ fun m _ ↦ ?_
  have h_tx := hasDerivAt_patternWeightedTxSector L M_I l F_I dF_I θ (hFI l hl) m
  have h_st := hasDerivAt_star_complex h_tx
  rw [← h_tx.deriv] at h_st
  exact h_st.const_mul (X l q m)

/-- Angular derivative of `txCodebookVec` at $\theta$. -/
theorem deriv_txCodebookVec (L M_I Q : ℕ) (F_I dF_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ)
    (hFI : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_I t l) (dF_I θ l) θ) (q : Fin Q) :
    deriv (fun t ↦ txCodebookVec L M_I Q F_I X t q) θ =
      ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M_I,
        X l q m * star (deriv (fun t ↦ patternWeightedTxSector L M_I l F_I t m) θ) :=
  (hasDerivAt_txCodebookVec L M_I Q F_I dF_I X θ hFI q).deriv

/-- Leibniz product derivative identity for the vectorized echoed signal mean `vecSignalMeanVec`:
$\dot{\boldsymbol{\mu}}_{(q, r)}(\theta) = \dot{u}_q(\theta) v_r(\theta) +
u_q(\theta) \dot{v}_r(\theta)$. -/
theorem deriv_vecSignalMeanVec (L M_S M_I Q : ℕ) (F_S dF_S F_I dF_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ)
    (hFS : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_S t l) (dF_S θ l) θ)
    (hFI : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_I t l) (dF_I θ l) θ)
    (p : SignalObsIdx L M_S Q) :
    deriv (fun t ↦ vecSignalMeanVec L M_S M_I Q F_S F_I X t p) θ =
      deriv (fun t ↦ txCodebookVec L M_I Q F_I X t p.1) θ * rxPatternVec L M_S F_S θ p.2 +
        txCodebookVec L M_I Q F_I X θ p.1 *
          deriv (fun t ↦ rxPatternVec L M_S F_S t p.2) θ := by
  have h_tx := hasDerivAt_txCodebookVec L M_I Q F_I dF_I X θ hFI p.1
  have h_rx := hasDerivAt_patternWeightedRxSector L M_S (p.2.1.1 + 1) F_S dF_S θ
    (hFS _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) p.2.2
  have h_tx' : HasDerivAt (fun t ↦ txCodebookVec L M_I Q F_I X t p.1)
      (deriv (fun t ↦ txCodebookVec L M_I Q F_I X t p.1) θ) θ := by
    rw [h_tx.deriv]; exact h_tx
  have h_rx' : HasDerivAt (fun t ↦ rxPatternVec L M_S F_S t p.2)
      (deriv (fun t ↦ rxPatternVec L M_S F_S t p.2) θ) θ := by
    change HasDerivAt (fun t ↦ patternWeightedRxSector L M_S (p.2.1.1 + 1) F_S t p.2.2) _ θ
    rw [show deriv (fun t ↦ rxPatternVec L M_S F_S t p.2) θ =
      deriv (fun t ↦ patternWeightedRxSector L M_S (p.2.1.1 + 1) F_S t p.2.2) θ from rfl,
      h_rx.deriv]
    exact h_rx
  rw [show (fun t ↦ vecSignalMeanVec L M_S M_I Q F_S F_I X t p) =
    fun t ↦ txCodebookVec L M_I Q F_I X t p.1 * rxPatternVec L M_S F_S t p.2 from
      funext fun t ↦ vecSignalMeanVec_eq_mul L M_S M_I Q F_S F_I X t p]
  exact (h_tx'.mul h_rx').deriv

/-- End-to-end Kronecker-factored Cramér-Rao bound on `vecSignalMeanVec` and its true angular
derivative `deriv`: `cramerRaoBoundGeneral` reduces identically to the weighted sum of transmit and
receive Fisher information components scaled by `gammaFactorExact`. -/
theorem cramerRaoBoundGeneral_vecSignalMeanVec_eq (σ_sq : ℝ) (α : ℂ)
    (L M_S M_I Q : ℕ) (F_S dF_S F_I dF_I : ℝ → ℕ → ℝ) (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ)
    (hFS : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_S t l) (dF_S θ l) θ)
    (hFI : ∀ l ∈ Finset.Icc 1 L, HasDerivAt (fun t ↦ F_I t l) (dF_I θ l) θ)
    (htx : 0 < ∑ q : Fin Q, ‖txCodebookVec L M_I Q F_I X θ q‖ ^ 2)
    (hrx : 0 < ∑ r : Fin L × Fin M_S, ‖rxPatternVec L M_S F_S θ r‖ ^ 2)
    (hdtx : (∑ q : Fin Q, ‖deriv (fun t ↦ txCodebookVec L M_I Q F_I X t q) θ‖ ^ 2) ≠ 0)
    (hdrx : (∑ r : Fin L × Fin M_S, ‖deriv (fun t ↦ rxPatternVec L M_S F_S t r) θ‖ ^ 2) ≠ 0) :
    cramerRaoBoundGeneral σ_sq α (vecSignalMeanVec L M_S M_I Q F_S F_I X θ)
      (fun p ↦ deriv (fun t ↦ vecSignalMeanVec L M_S M_I Q F_S F_I X t p) θ) =
      (σ_sq / (2 * ‖α‖ ^ 2)) *
        ((∑ q : Fin Q, ‖deriv (fun t ↦ txCodebookVec L M_I Q F_I X t q) θ‖ ^ 2) *
            (∑ r : Fin L × Fin M_S, ‖rxPatternVec L M_S F_S θ r‖ ^ 2) *
            gammaFactorExact (txCodebookVec L M_I Q F_I X θ)
              (fun q ↦ deriv (fun t ↦ txCodebookVec L M_I Q F_I X t q) θ) +
          (∑ q : Fin Q, ‖txCodebookVec L M_I Q F_I X θ q‖ ^ 2) *
            (∑ r : Fin L × Fin M_S, ‖deriv (fun t ↦ rxPatternVec L M_S F_S t r) θ‖ ^ 2) *
            gammaFactorExact (rxPatternVec L M_S F_S θ)
              (fun r ↦ deriv (fun t ↦ rxPatternVec L M_S F_S t r) θ))⁻¹ := by
  have h_mu : vecSignalMeanVec L M_S M_I Q F_S F_I X θ =
      fun p : Fin Q × (Fin L × Fin M_S) ↦
        txCodebookVec L M_I Q F_I X θ p.1 * rxPatternVec L M_S F_S θ p.2 :=
    funext fun p ↦ vecSignalMeanVec_eq_mul L M_S M_I Q F_S F_I X θ p
  have h_dmu :
      (fun p : SignalObsIdx L M_S Q ↦
        deriv (fun t ↦ vecSignalMeanVec L M_S M_I Q F_S F_I X t p) θ) =
      fun p : Fin Q × (Fin L × Fin M_S) ↦
        deriv (fun t ↦ txCodebookVec L M_I Q F_I X t p.1) θ * rxPatternVec L M_S F_S θ p.2 +
          txCodebookVec L M_I Q F_I X θ p.1 *
            deriv (fun t ↦ rxPatternVec L M_S F_S t p.2) θ :=
    funext fun p ↦ deriv_vecSignalMeanVec L M_S M_I Q F_S dF_S F_I dF_I X θ hFS hFI p
  rw [h_mu, h_dmu, cramerRaoBoundGeneral_def,
    kronecker_fisher_info_eq_gammaFactorExact _ _ _ _ htx hrx hdtx hdrx]

end Papers.arxiv_2406_15945
