module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.ConservationLaws

/-!
# Proofs of Benjamin–Ono Conservation Laws and Refutation of Printed `\eqref{CQ4}`

This module completes the formalization of Section 5 (`L1916–2059`) and the `\eqref{CQ4}`
erratum of Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16):

1. Conservation of mass (`cqMass_conserved`, `\eqref{CQ1}`) for every `IsBOSolution` with
   `s > N / 2 + 1`.
2. Conservation of momentum (`cqMomentum_conserved_of_two_le`, `cqMomentum_conserved`,
   `\eqref{CQ2}`) for every `IsBOSolution` with `s ≥ 2` (automatic whenever `N ≥ 2`).
3. Conservation of energy (`cqEnergy_conserved_smooth`, `\eqref{CQ3}`) and the repaired fourth
   conservation law (`cqH1Repaired_conserved_smooth`, `L2006–2058` with `+ 2 u_x^2`) for smooth
   solutions with `s > N / 2 + 3` (extended to `s > N / 2 + 1` in `LocalWellPosedness.lean`).
4. Explicit refutation of the printed fourth conservation law `cqH1Stated` (`\eqref{CQ4}`,
   `L1831` & `L1877–1880` with `- 3 / 2 u_x^2`): along any smooth solution starting from
   `sinThreeModeWitness s` ($u_0(x) = \sin x + \sin(\sqrt{2}\, x) + \sin((1 + \sqrt{2})\, x)$)
   with frequency vector `sqrtTwoFreq = (1, √2)`, the initial derivative of `cqH1Stated` is
   strictly negative (`-(21 / 4) * (2 + √2)`), so `cqH1Stated` is not conserved on `[0, T]` for
   any `T > 0` (`cqH1Stated_not_conserved`).

## Source correspondence

Formalizes Section 5 (`L1916–2059`) of `arxiv-copy-BO-QP.tex`
(`arXiv:2412.12457v1`).

## Formalization Notes

Equations `(24)` (`L1831`) and `\eqref{CQ4}` (`L1877–1880`) print `- 3 / 2 u_x^2` instead of
`+ 2 u_x^2` (`L2006`). `cqH1Repaired_conserved_smooth` establishes conservation of the `+ 2 u_x^2`
functional (`L2006–2058`), whereas `hasDerivWithinAt_cqH1Stated_sinThreeModeWitness_neg` and
`cqH1Stated_not_conserved` prove that `cqH1Stated` strictly decreases initially from
`sinThreeModeWitness s` and fails to be conserved on `[0, T]` for every `T > 0`.
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Private Algebraic, Integration-by-Parts, and Calculus Helpers -/

private lemma eq_of_hasDerivWithinAt_Icc_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {T : ℝ}
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : f t = f 0 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0) hf (fun _ _ ↦ by simp) t ht
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

private lemma inner_hilbertTransform_self {N : ℕ} (α : Fin N → ℝ) (w : QPSobolev N 0) :
    ⟪QPSobolev.hilbertTransform α w, w⟫_ℝ = 0 := by
  have h1 := QPSobolev.inner_hilbertTransform_left α w w
  have h2 := real_inner_comm (QPSobolev.hilbertTransform α w) w
  linarith

private lemma hilbertTransform_hilbertTransform_of_coeff_zero {N : ℕ} {s : ℝ}
    {α : Fin N → ℝ} (hα : IsNonresonant α) {w : QPSobolev N s} (hw0 : w.coeff 0 = 0) :
    QPSobolev.hilbertTransform α (QPSobolev.hilbertTransform α w) = -w := by
  ext k
  simp only [QPSobolev.hilbertTransform_coeff, QPSobolev.neg_coeff]
  by_cases hk : k = 0
  · subst hk; simp [hw0]
  · have hne : freqDot α k ≠ 0 := (isNonresonant_iff α).mp hα k hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Real.sign_of_neg hlt]
      push_cast
      linear_combination (w.coeff k) * Complex.I_sq
    · rw [Real.sign_of_pos hgt]
      push_cast
      linear_combination (w.coeff k) * Complex.I_sq

private lemma inner_hilbertTransform_hilbertTransform {N : ℕ} {α : Fin N → ℝ}
    (hα : IsNonresonant α) (v : QPSobolev N 0) {w : QPSobolev N 0} (hw0 : w.coeff 0 = 0) :
    ⟪QPSobolev.hilbertTransform α v, QPSobolev.hilbertTransform α w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [QPSobolev.inner_hilbertTransform_left, hilbertTransform_hilbertTransform_of_coeff_zero hα hw0,
    inner_neg_right, neg_neg]

private lemma inner_toL2_derivOp_right {N : ℕ} {s₁ s₂ : ℝ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (α : Fin N → ℝ) (v : QPSobolev N s₁) (w : QPSobolev N s₂) :
    ⟪QPSobolev.toL2 (by linarith) v,
        QPSobolev.toL2 (by linarith) (QPSobolev.derivOp α w)⟫_ℝ =
      -⟪QPSobolev.toL2 (by linarith) (QPSobolev.derivOp α v),
        QPSobolev.toL2 (by linarith) w⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ← QPSobolev.tsum_coeff_mul_neg_zero,
    ← QPSobolev.tsum_coeff_mul_neg_zero, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  simp only [QPSobolev.toL2_coeff, QPSobolev.derivOp_coeff, freqDot_neg, Complex.ofReal_neg]
  ring

private lemma inner_toL2_hilbert_derivOp_left {N : ℕ} {s₁ s₂ : ℝ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (α : Fin N → ℝ) (v : QPSobolev N s₁) (w : QPSobolev N s₂) :
    ⟪QPSobolev.toL2 (by linarith) (QPSobolev.hilbertTransform α (QPSobolev.derivOp α v)),
        QPSobolev.toL2 (by linarith) w⟫_ℝ =
      ⟪QPSobolev.toL2 (by linarith) v,
        QPSobolev.toL2 (by linarith) (QPSobolev.hilbertTransform α (QPSobolev.derivOp α w))⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← QPSobolev.tsum_coeff_mul_neg_zero, ← QPSobolev.tsum_coeff_mul_neg_zero]
  refine tsum_congr fun k ↦ ?_
  simp only [QPSobolev.toL2_coeff, QPSobolev.hilbertTransform_coeff, QPSobolev.derivOp_coeff,
    freqDot_neg, Real.sign_neg, Complex.ofReal_neg]
  ring

private lemma toL2_hilbertTransform_deriv2Op {N : ℕ} {s : ℝ} (hs2 : 2 ≤ s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    QPSobolev.toL2 (by linarith : 0 ≤ s - 2)
        (QPSobolev.hilbertTransform α (QPSobolev.deriv2Op α u)) =
      QPSobolev.toL2 (by linarith : 0 ≤ s - 1 - 1)
        (QPSobolev.derivOp α (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u))) := by
  ext k
  simp only [QPSobolev.toL2_coeff, QPSobolev.hilbertTransform_coeff, QPSobolev.deriv2Op_coeff,
    QPSobolev.derivOp_coeff]
  calc -Complex.I * (Real.sign (freqDot α k) : ℂ) * (-((freqDot α k : ℂ) ^ 2) * u.coeff k)
      = Complex.I ^ 2 * (-Complex.I * (Real.sign (freqDot α k) : ℂ) *
          ((freqDot α k : ℂ) ^ 2 * u.coeff k)) := by rw [Complex.I_sq]; ring
    _ = Complex.I * (freqDot α k : ℂ) *
          (-Complex.I * (Real.sign (freqDot α k) : ℂ) *
            (Complex.I * (freqDot α k : ℂ) * u.coeff k)) := by ring

private lemma toL2_deriv2Op_eq {N : ℕ} {s : ℝ} (hs2 : 2 ≤ s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    QPSobolev.toL2 (by linarith : 0 ≤ s - 2) (QPSobolev.deriv2Op α u) =
      QPSobolev.toL2 (by linarith : 0 ≤ s - 1 - 1)
        (QPSobolev.derivOp α (QPSobolev.derivOp α u)) := by
  ext k; simp only [QPSobolev.toL2_coeff, QPSobolev.derivOp_derivOp_coeff]

private lemma algebraPow_one_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    QPSobolev.algebraPow hs u 1 = u := by
  rw [QPSobolev.algebraPow_succ, QPSobolev.algebraPow_zero, QPSobolev.constOne_algebraMul]

private lemma algebraPow_two_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    QPSobolev.algebraPow hs u 2 = QPSobolev.algebraMul hs u u := by
  rw [QPSobolev.algebraPow_succ, algebraPow_one_eq]

private lemma algebraPow_three_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    QPSobolev.algebraPow hs u 3 = QPSobolev.algebraMul hs (QPSobolev.algebraMul hs u u) u := by
  rw [QPSobolev.algebraPow_succ, algebraPow_two_eq]

private lemma algebraPow_four_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : QPSobolev N s) :
    QPSobolev.algebraPow hs u 4 = QPSobolev.algebraMul hs (QPSobolev.algebraPow hs u 3) u := by
  rw [QPSobolev.algebraPow_succ]

private lemma inner_toL2_mul_derivOp {N : ℕ} {s : ℝ} (hs1 : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (v w : QPSobolev N s) :
    ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs1))
          (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs1) v w),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs1))
          (QPSobolev.derivOp α w)⟫_ℝ =
      -(1 / 2 : ℝ) *
        ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs1))
            (QPSobolev.algebraMul (lt_trans (lt_add_one _) hs1) w w),
          QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs1))
            (QPSobolev.derivOp α v)⟫_ℝ := by
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs1
  have hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs1
  have hs_ge1 : 1 ≤ s := by linarith [(by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  have hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt hs₁
  let I := ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ v w),
    QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α w)⟫_ℝ
  have h1 : I = -⟪QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α (QPSobolev.algebraMul hs₀ v w)),
      QPSobolev.toL2 hs_nn w⟫_ℝ :=
    inner_toL2_derivOp_right hs_ge1 hs_ge1 α (QPSobolev.algebraMul hs₀ v w) w
  have h2 : QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α (QPSobolev.algebraMul hs₀ v w)) =
      QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁ (QPSobolev.derivOp α v)
        (QPSobolev.castLE (sub_le_self s zero_le_one) w)) +
      QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁
        (QPSobolev.castLE (sub_le_self s zero_le_one) v) (QPSobolev.derivOp α w)) := by
    rw [QPSobolev.derivOp_algebraMul hs1 α v w, map_add]
  have h3 : ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁
        (QPSobolev.castLE (sub_le_self s zero_le_one) v) (QPSobolev.derivOp α w)),
      QPSobolev.toL2 hs_nn w⟫_ℝ = I := by
    rw [QPSobolev.toL2_algebraMul, QPSobolev.inner_l1L2Mul_left hs₁
      (QPSobolev.castLE (sub_le_self s zero_le_one) v)
      (QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α w)) (QPSobolev.toL2 hs_nn w)]
    have hw : QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) v)
        (QPSobolev.toL2 hs_nn w) = QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ v w) := by
      ext k; simp
    rw [hw, real_inner_comm]
  have h4 : ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁ (QPSobolev.derivOp α v)
        (QPSobolev.castLE (sub_le_self s zero_le_one) w)),
      QPSobolev.toL2 hs_nn w⟫_ℝ =
      ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ w w),
        QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α v)⟫_ℝ := by
    rw [QPSobolev.algebraMul_comm hs₁, QPSobolev.toL2_algebraMul,
      QPSobolev.inner_l1L2Mul_left hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) w)
        (QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α v)) (QPSobolev.toL2 hs_nn w)]
    have hww : QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) w)
        (QPSobolev.toL2 hs_nn w) = QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ w w) := by
      ext k; simp
    rw [hww, real_inner_comm]
  rw [h2, inner_add_left, h3, h4] at h1
  change I = -(_ + I) at h1
  linarith

/-! ### Section 1: Mass Conservation (`\eqref{CQ1}`, `L1916–1938`) -/

/-- Vanishing of the zeroth Fourier mode of the Benjamin–Ono vector field (`L1921–1936`):
for $s > N/2 + 1$, $\widehat{u u_x + H u_{xx}}(0) = 0$. -/
theorem coeff_zero_boVectorField_eq_zero {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u : QPSobolev N s) :
    (boVectorField hs α u).coeff 0 = 0 := by
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hnonlin : (boNonlinear hs α u).coeff 0 = 0 := by
    rw [boNonlinear_def, QPSobolev.algebraMul_coeff]
    have hpow := QPSobolev.tsum_algebraPow_mul_derivOp_eq_zero hs α u 1
    rw [algebraPow_one_eq hs₀ u] at hpow
    simpa only [QPSobolev.castLE_coeff, zero_sub] using hpow
  have hlin : (boLinear α u).coeff 0 = 0 := by
    rw [boLinear_def, QPSobolev.hilbertTransform_apply_zero_mode]
  rw [boVectorField_def, QPSobolev.add_coeff, QPSobolev.castLE_coeff, hnonlin, hlin, add_zero]

/-- Conservation of the zeroth Fourier mode (`L1937`) for any `IsBOSolution` on `[0, T]`. -/
theorem coeff_zero_isBOSolution_eq {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T, (u t).coeff 0 = u₀.coeff 0 := by
  have hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ (u τ).coeff 0) 0 (Set.Icc 0 T) t := by
    intro t ht
    have hclm := (QPSobolev.coeffCLM (N := N) (s := s - 2) 0).hasFDerivAt.comp_hasDerivWithinAt
      t (hu.hasDerivWithinAt ht)
    have hfun : (QPSobolev.coeffCLM (N := N) (s := s - 2) 0 ∘
        fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ)) = fun τ ↦ (u τ).coeff 0 := by
      ext τ; simp
    rw [hfun] at hclm
    simpa only [QPSobolev.coeffCLM_apply, coeff_zero_boVectorField_eq_zero hs α (u t)] using hclm
  intro t ht
  rw [eq_of_hasDerivWithinAt_Icc_zero hderiv ht, hu.init]

/-- Conservation of mass (`\eqref{CQ1}`, `L1916–1938`): for any `IsBOSolution` with $s > N/2 + 1$,
`cqMass (u t) = cqMass u₀` for all $t \in [0, T]$. -/
theorem cqMass_conserved {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T, cqMass (u t) = cqMass u₀ := fun t ht ↦ by
  rw [cqMass_def, cqMass_def, coeff_zero_isBOSolution_eq hu t ht]

/-- `HasAveragedIntegral` form of mass conservation (`\eqref{CQ1}`) for non-resonant $\alpha$. -/
theorem hasAveragedIntegral_cqMass_isBOSolution {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} (hα : IsNonresonant α) {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T, HasAveragedIntegral ((u t).eval α) (cqMass u₀) := fun t ht ↦ by
  rw [← cqMass_conserved hu t ht]
  exact hasAveragedIntegral_cqMass (lt_trans (lt_add_one _) hs) hα (u t)

/-- Averaged-integral conservation of mass (`\eqref{CQ1}`) for non-resonant $\alpha$. -/
theorem averagedIntegral_cqMass_conserved {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} (hα : IsNonresonant α) {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T, averagedIntegral ((u t).eval α) = averagedIntegral (u₀.eval α) := by
  intro t ht
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  rw [← cqMass_eq_averagedIntegral hs₀ hα (u t), ← cqMass_eq_averagedIntegral hs₀ hα u₀]
  exact cqMass_conserved hu t ht

/-! ### Section 2: Momentum Conservation (`\eqref{CQ2}`, `L1939–1955`) -/

/-- Algebraic vanishing of the $L^2_{qp}$ momentum pairing (`L1943–1946`): for $s > N/2 + 1$
and $s \ge 2$, $\langle u, F(u) \rangle_{L^2_{qp}} = 0$. -/
theorem inner_toL2_boVectorField_eq_zero {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (hs2 : 2 ≤ s) (α : Fin N → ℝ) (u : QPSobolev N s) :
    ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u,
      QPSobolev.toL2 (sub_nonneg.mpr hs2) (boVectorField hs α u)⟫_ℝ = 0 := by
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  have hs₁_nn : 0 ≤ s - 1 := by linarith
  have hs₂_nn : 0 ≤ s - 2 := sub_nonneg.mpr hs2
  have hsplit : QPSobolev.toL2 hs₂_nn (boVectorField hs α u) =
      QPSobolev.toL2 hs₁_nn (boNonlinear hs α u) + QPSobolev.toL2 hs₂_nn (boLinear α u) := by
    rw [boVectorField_def, map_add, QPSobolev.toL2_castLE]
  rw [hsplit, inner_add_right]
  have hnonlin : ⟪QPSobolev.toL2 hs_nn u, QPSobolev.toL2 hs₁_nn (boNonlinear hs α u)⟫_ℝ = 0 := by
    apply Complex.ofReal_injective
    rw [← QPSobolev.tsum_coeff_mul_neg_zero, Complex.ofReal_zero]
    let u₁ := QPSobolev.castLE (sub_le_self s zero_le_one) u
    have h1 : ∑' k : Fin N → ℤ, (QPSobolev.toL2 hs_nn u).coeff k *
          (QPSobolev.toL2 hs₁_nn (boNonlinear hs α u)).coeff (-k) =
        ∑' k : Fin N → ℤ, u₁.coeff k *
          (QPSobolev.algebraMul hs₁ u₁ (QPSobolev.derivOp α u)).coeff (-k) :=
      tsum_congr fun k ↦ by simp [u₁, boNonlinear_def]
    have h2 := (QPSobolev.tsum_algebraMul_coeff_mul_neg_eq hs₁ u₁ u₁
      (QPSobolev.derivOp α u)).1.symm
    have hpow2 : QPSobolev.algebraMul hs₁ u₁ u₁ =
        QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.algebraPow hs₀ u 2) := by
      rw [algebraPow_two_eq hs₀ u, QPSobolev.castLE_algebraMul hs₁ hs₀]
    rw [h1, h2, hpow2]
    simpa only [QPSobolev.castLE_coeff] using
      QPSobolev.tsum_algebraPow_mul_derivOp_eq_zero hs α u 2
  have hlin : ⟪QPSobolev.toL2 hs_nn u, QPSobolev.toL2 hs₂_nn (boLinear α u)⟫_ℝ = 0 := by
    apply Complex.ofReal_injective
    rw [real_inner_comm, ← QPSobolev.tsum_coeff_mul_neg_zero, Complex.ofReal_zero]
    have h0 := QPSobolev.tsum_hilbert_deriv2_fracDeriv_eq_zero α le_rfl
      (QPSobolev.castLE (by linarith : (0 : ℝ) + 1 ≤ s) u)
    refine (tsum_congr fun k ↦ ?_).trans h0
    simp [boLinear_def]
  rw [hnonlin, hlin, add_zero]

/-- Conservation of momentum (`\eqref{CQ2}`, `L1939–1955`) whenever $s > N/2 + 1$ and $s \ge 2$:
`cqMomentum _ (u t) = cqMomentum _ u₀` for all $t \in [0, T]$. -/
theorem cqMomentum_conserved_of_two_le {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    (hs2 : 2 ≤ s) {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      cqMomentum (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) (u t) =
        cqMomentum (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀ := by
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)
  have hs₂_nn : 0 ≤ s - 2 := sub_nonneg.mpr hs2
  have hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ cqMomentum hs_nn (u τ)) 0 (Set.Icc 0 T) t := by
    intro t ht
    have hf : HasDerivWithinAt (fun τ ↦ QPSobolev.toL2 hs_nn (u τ))
        (QPSobolev.toL2 hs₂_nn (boVectorField hs α (u t))) (Set.Icc 0 T) t := by
      have hcomp := (QPSobolev.toL2 (N := N) hs₂_nn).hasFDerivAt.comp_hasDerivWithinAt
        t (hu.hasDerivWithinAt ht)
      have hfun : (QPSobolev.toL2 (N := N) hs₂_nn ∘
          fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ)) =
          fun τ ↦ QPSobolev.toL2 hs_nn (u τ) := by ext τ k; simp
      rwa [hfun] at hcomp
    have hsq := hf.norm_sq
    rw [inner_toL2_boVectorField_eq_zero hs hs2 α (u t), mul_zero] at hsq
    simpa only [cqMomentum_def] using hsq
  intro t ht
  rw [eq_of_hasDerivWithinAt_Icc_zero hderiv ht, hu.init]

/-- Conservation of momentum (`\eqref{CQ2}`, `L1939–1955`) for $N \ge 2$ and any $s > N/2 + 1$
(since $s > N/2 + 1 \ge 2$ automatically). -/
theorem cqMomentum_conserved {N : ℕ} (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      cqMomentum (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) (u t) =
        cqMomentum (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀ := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs2 : 2 ≤ s := by linarith
  exact cqMomentum_conserved_of_two_le hs2 hu

/-- `HasAveragedIntegral` form of momentum conservation (`\eqref{CQ2}`) for $s \ge 2$ and
non-resonant $\alpha$. -/
theorem hasAveragedIntegral_cqMomentum_isBOSolution_of_two_le {N : ℕ} {s : ℝ}
    {hs : (N : ℝ) / 2 + 1 < s} (hs2 : 2 ≤ s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      HasAveragedIntegral (fun x ↦ ((u t).eval α x) ^ 2)
        (cqMomentum (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀) := by
  intro t ht
  rw [← cqMomentum_conserved_of_two_le hs2 hu t ht]
  exact hasAveragedIntegral_cqMomentum (lt_trans (lt_add_one _) hs) hα (u t)

/-- `HasAveragedIntegral` form of momentum conservation (`\eqref{CQ2}`) for $N \ge 2$,
$s > N/2 + 1$, and non-resonant $\alpha$. -/
theorem hasAveragedIntegral_cqMomentum_isBOSolution {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      HasAveragedIntegral (fun x ↦ ((u t).eval α x) ^ 2)
        (cqMomentum (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) u₀) := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs2 : 2 ≤ s := by linarith
  exact hasAveragedIntegral_cqMomentum_isBOSolution_of_two_le hs2 hα hu

/-- Averaged-integral conservation of momentum (`\eqref{CQ2}`) for $s \ge 2$ and
non-resonant $\alpha$. -/
theorem averagedIntegral_cqMomentum_conserved_of_two_le {N : ℕ} {s : ℝ}
    {hs : (N : ℝ) / 2 + 1 < s} (hs2 : 2 ≤ s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      averagedIntegral (fun x ↦ ((u t).eval α x) ^ 2) =
        averagedIntegral (fun x ↦ (u₀.eval α x) ^ 2) := by
  intro t ht
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  rw [← cqMomentum_eq_averagedIntegral hs₀ hα (u t), ← cqMomentum_eq_averagedIntegral hs₀ hα u₀]
  exact cqMomentum_conserved_of_two_le hs2 hu t ht

/-- Averaged-integral conservation of momentum (`\eqref{CQ2}`) for $N \ge 2$, $s > N/2 + 1$,
and non-resonant $\alpha$. -/
theorem averagedIntegral_cqMomentum_conserved {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      averagedIntegral (fun x ↦ ((u t).eval α x) ^ 2) =
        averagedIntegral (fun x ↦ (u₀.eval α x) ^ 2) := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs2 : 2 ≤ s := by linarith
  exact averagedIntegral_cqMomentum_conserved_of_two_le hs2 hα hu

/-! ### Section 3: Energy Conservation (`\eqref{CQ3}`, `L1956–1996`) -/

/-- Algebraic cancellation of the gradient pairing for the energy `\eqref{CQ3}` (`L1973–1995`):
for $s > N/2 + 3$, $\langle u^2 + 2 H u_x, u u_x + H u_{xx} \rangle_{L^2_{qp}} = 0$. -/
theorem inner_cqEnergy_grad_boVectorField_eq_zero {N : ℕ} {s : ℝ}
    (hs3 : (N : ℝ) / 2 + 3 < s) (α : Fin N → ℝ) (u : QPSobolev N s) :
    ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (by linarith : (N : ℝ) / 2 < s))
          (QPSobolev.algebraMul (by linarith : (N : ℝ) / 2 < s) u u) +
        (2 : ℝ) • QPSobolev.toL2
          (QPSobolev.nonneg_of_div_two_lt (by linarith : (N : ℝ) / 2 < s - 1))
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)),
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (by linarith : (N : ℝ) / 2 < s - 2))
        (boVectorField (by linarith : (N : ℝ) / 2 + 1 < s) α u)⟫_ℝ = 0 := by
  have hs : (N : ℝ) / 2 + 1 < s := by linarith
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hs₂ : (N : ℝ) / 2 < s - 2 := by linarith
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  have hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt hs₁
  have hs₂_nn : 0 ≤ s - 2 := QPSobolev.nonneg_of_div_two_lt hs₂
  have hN0 : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
  have hs_ge1 : 1 ≤ s := by linarith
  have hs1_ge1 : 1 ≤ s - 1 := by linarith
  have hs2_ge : 2 ≤ s := by linarith
  let u2 := QPSobolev.algebraMul hs₀ u u
  let hux := QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)
  let nonlin := boNonlinear hs α u
  let lin := boLinear α u
  have hF : QPSobolev.toL2 hs₂_nn (boVectorField hs α u) =
      QPSobolev.toL2 hs₁_nn nonlin + QPSobolev.toL2 hs₂_nn lin := by
    rw [boVectorField_def, map_add, QPSobolev.toL2_castLE]
  have h1 : ⟪QPSobolev.toL2 hs_nn u2, QPSobolev.toL2 hs₁_nn nonlin⟫_ℝ = 0 := by
    dsimp only [nonlin]
    rw [real_inner_comm, boNonlinear_def, QPSobolev.toL2_algebraMul,
      QPSobolev.inner_l1L2Mul_left hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) u)
        (QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α u)) (QPSobolev.toL2 hs_nn u2)]
    have hu3 : QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) u)
        (QPSobolev.toL2 hs_nn u2) = QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ u 3) := by
      have hm : QPSobolev.l1L2Mul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) u)
          (QPSobolev.toL2 hs_nn u2) =
          QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ u u2) := by
        ext k; simp [u2]
      rw [hm, QPSobolev.algebraMul_comm hs₀ u u2, algebraPow_three_eq hs₀ u]
    rw [hu3, real_inner_comm]
    exact QPSobolev.inner_algebraPow_derivOp_eq_zero hs α u 3
  have h2 : ⟪QPSobolev.toL2 hs₁_nn hux, QPSobolev.toL2 hs₂_nn lin⟫_ℝ = 0 := by
    dsimp only [lin, hux]
    rw [boLinear_def, toL2_hilbertTransform_deriv2Op hs2_ge α u]
    simpa [algebraPow_one_eq hs₁ hux] using
      QPSobolev.inner_algebraPow_derivOp_eq_zero (by linarith : (N : ℝ) / 2 + 1 < s - 1) α hux 1
  have hcross : ⟪QPSobolev.toL2 hs_nn u2, QPSobolev.toL2 hs₂_nn lin⟫_ℝ +
      2 * ⟪QPSobolev.toL2 hs₁_nn hux, QPSobolev.toL2 hs₁_nn nonlin⟫_ℝ = 0 := by
    dsimp only [lin, hux]
    rw [boLinear_def, toL2_hilbertTransform_deriv2Op hs2_ge α u,
      inner_toL2_derivOp_right hs_ge1 hs1_ge1 α u2 hux]
    have hu2_deriv : QPSobolev.derivOp α u2 = (2 : ℝ) • nonlin := by
      have h := QPSobolev.derivOp_algebraPow hs α u 1
      rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, algebraPow_two_eq hs₀ u,
        algebraPow_one_eq hs₀ u] at h
      dsimp only [u2, nonlin]
      rw [boNonlinear_def]
      exact h
    rw [hu2_deriv, map_smul, real_inner_smul_left, real_inner_comm (QPSobolev.toL2 hs₁_nn nonlin)]
    ring
  rw [hF, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left]
  linarith [h1, h2, hcross]

/-- Time derivative of the energy `cqEnergy` (`\eqref{CQ3}`) along any smooth `IsBOSolution`
($s > N/2 + 3$) vanishes on `[0, T]`. -/
theorem hasDerivWithinAt_cqEnergy_of_isBOSolution {N : ℕ} {s : ℝ}
    (hs3 : (N : ℝ) / 2 + 3 < s) {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ cqEnergy hs α (u τ)) 0 (Set.Icc 0 T) t := by
  intro t ht
  have hs₂ : (N : ℝ) / 2 + 1 < s - 2 := by linarith
  have hs₂₀ : (N : ℝ) / 2 < s - 2 := lt_trans (lt_add_one _) hs₂
  have hs₂₁ : (N : ℝ) / 2 < s - 2 - 1 := lt_sub_iff_add_lt.mpr hs₂
  have hs₂_nn : 0 ≤ s - 2 := QPSobolev.nonneg_of_div_two_lt hs₂₀
  have hs₃_nn : 0 ≤ s - 2 - 1 := QPSobolev.nonneg_of_div_two_lt hs₂₁
  have hle₂ : s - 2 ≤ s := by linarith
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  have hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  have hs2_ge1 : 1 ≤ s - 2 := by linarith [(by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
  let v : ℝ → QPSobolev N (s - 2) := fun τ ↦ QPSobolev.castLE hle₂ (u τ)
  let v' : QPSobolev N (s - 2) := boVectorField hs α (u t)
  have hv : HasDerivWithinAt v v' (Set.Icc 0 T) t := hu.hasDerivWithinAt ht
  let T₀ : QPSobolev N (s - 2) →L[ℝ] QPSobolev N 0 := QPSobolev.toL2 hs₂_nn
  let M : QPSobolev N (s - 2) →L[ℝ] QPSobolev N (s - 2) →L[ℝ] QPSobolev N (s - 2) :=
    QPSobolev.mulCLM hs₂₀
  let L : QPSobolev N (s - 2) →L[ℝ] QPSobolev N 0 :=
    (QPSobolev.toL2 hs₃_nn).comp ((QPSobolev.hilbertTransform α).comp (QPSobolev.derivOp α))
  have hv_T₀ : HasDerivWithinAt (fun τ ↦ T₀ (v τ)) (T₀ v') (Set.Icc 0 T) t :=
    T₀.hasFDerivAt.comp_hasDerivWithinAt t hv
  have hv_M : HasDerivWithinAt (fun τ ↦ QPSobolev.algebraMul hs₂₀ (v τ) (v τ))
      ((2 : ℝ) • QPSobolev.algebraMul hs₂₀ (v t) v') (Set.Icc 0 T) t := by
    convert (M.hasFDerivAt.comp_hasDerivWithinAt t hv).clm_apply hv using 1
    · ext τ k; simp [M]
    · simp only [Function.comp_apply, M, QPSobolev.mulCLM_apply]
      rw [QPSobolev.algebraMul_comm hs₂₀ v' (v t), two_smul]
  have hv_T₀M := T₀.hasFDerivAt.comp_hasDerivWithinAt t hv_M
  have hterm1 : HasDerivWithinAt
      (fun τ ↦ (1 / 3 : ℝ) * ⟪T₀ (QPSobolev.algebraMul hs₂₀ (v τ) (v τ)), T₀ (v τ)⟫_ℝ)
      ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ (u t) (u t)), T₀ v'⟫_ℝ
      (Set.Icc 0 T) t := by
    have hin := (hv_T₀M.inner ℝ hv_T₀).const_mul (1 / 3 : ℝ)
    have hcross : ⟪T₀ ((2 : ℝ) • QPSobolev.algebraMul hs₂₀ (v t) v'), T₀ (v t)⟫_ℝ =
        2 * ⟪T₀ (QPSobolev.algebraMul hs₂₀ (v t) (v t)), T₀ v'⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, QPSobolev.toL2_algebraMul,
        QPSobolev.inner_l1L2Mul_left hs₂₀ (v t) (T₀ v') (T₀ (v t))]
      have hmul : QPSobolev.l1L2Mul hs₂₀ (v t) (T₀ (v t)) =
          T₀ (QPSobolev.algebraMul hs₂₀ (v t) (v t)) := QPSobolev.toL2_algebraMul hs₂₀ _ _ |>.symm
      rw [hmul, real_inner_comm]
    have hcast : T₀ (QPSobolev.algebraMul hs₂₀ (v t) (v t)) =
        QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ (u t) (u t)) := by ext k; simp [T₀, v]
    convert hin using 1
    · rfl
    · dsimp only [Function.comp_apply]; rw [hcross, hcast]; ring
  have hv_L : HasDerivWithinAt (fun τ ↦ L (v τ)) (L v') (Set.Icc 0 T) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hv
  have hterm2 : HasDerivWithinAt (fun τ ↦ ⟪L (v τ), T₀ (v τ)⟫_ℝ)
      (2 * ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))),
        T₀ v'⟫_ℝ) (Set.Icc 0 T) t := by
    have hin := hv_L.inner ℝ hv_T₀
    have hsym : ⟪L v', T₀ (v t)⟫_ℝ = ⟪L (v t), T₀ v'⟫_ℝ :=
      (inner_toL2_hilbert_derivOp_left hs2_ge1 hs2_ge1 α v' (v t)).trans (real_inner_comm _ _)
    have hcast : L (v t) =
        QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))) := by
      ext k; simp [L, v]
    convert hin using 1
    rw [hsym, hcast]; ring
  have hsum := hterm1.add hterm2
  have hd0 : ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ (u t) (u t)), T₀ v'⟫_ℝ +
      2 * ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))),
        T₀ v'⟫_ℝ = 0 := by
    have hgrad := inner_cqEnergy_grad_boVectorField_eq_zero hs3 α (u t)
    rwa [inner_add_left, real_inner_smul_left] at hgrad
  convert hsum using 1
  · ext τ; rw [← cqEnergy_castLE hs₂ hs hle₂ α (u τ), cqEnergy_def]; rfl
  · exact hd0.symm

/-- Conservation of energy (`\eqref{CQ3}`, `L1956–1996`) for smooth `IsBOSolution` ($s > N/2 + 3$):
`cqEnergy hs α (u t) = cqEnergy hs α u₀` for all $t \in [0, T]$. -/
theorem cqEnergy_conserved_smooth {N : ℕ} {s : ℝ} (hs3 : (N : ℝ) / 2 + 3 < s)
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ}
    {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T, cqEnergy hs α (u t) = cqEnergy hs α u₀ := fun t ht ↦ by
  rw [eq_of_hasDerivWithinAt_Icc_zero (hasDerivWithinAt_cqEnergy_of_isBOSolution hs3 hu) ht,
    hu.init]

/-- `HasAveragedIntegral` form of energy conservation (`\eqref{CQ3}`) for smooth solutions
($s > N/2 + 3$) and non-resonant $\alpha$. -/
theorem hasAveragedIntegral_cqEnergy_isBOSolution {N : ℕ} {s : ℝ} (hs3 : (N : ℝ) / 2 + 3 < s)
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α) {u₀ : QPSobolev N s}
    {T : ℝ} {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      HasAveragedIntegral
        (fun x ↦ ((u t).eval α x) ^ 3 / 3 +
          (u t).eval α x * (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))).eval α x)
        (cqEnergy hs α u₀) := fun t ht ↦ by
  rw [← cqEnergy_conserved_smooth hs3 hu t ht]
  exact hasAveragedIntegral_cqEnergy hs hα (u t)

/-- Averaged-integral conservation of energy (`\eqref{CQ3}`) for smooth solutions ($s > N/2 + 3$)
and non-resonant $\alpha$. -/
theorem averagedIntegral_cqEnergy_conserved_smooth {N : ℕ} {s : ℝ} (hs3 : (N : ℝ) / 2 + 3 < s)
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α) {u₀ : QPSobolev N s}
    {T : ℝ} {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      averagedIntegral (fun x ↦ ((u t).eval α x) ^ 3 / 3 +
        (u t).eval α x * (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))).eval α x) =
      averagedIntegral (fun x ↦ (u₀.eval α x) ^ 3 / 3 +
        u₀.eval α x * (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u₀)).eval α x) := by
  intro t ht
  rw [← cqEnergy_eq_averagedIntegral hs hα (u t), ← cqEnergy_eq_averagedIntegral hs hα u₀]
  exact cqEnergy_conserved_smooth hs3 hu t ht

/-! ### Section 4: Repaired Fourth Conservation Law (`\eqref{CQ4}` with `+ 2 u_x^2`) -/

/-- Algebraic cancellation of the gradient pairing for the repaired fourth conservation law
(`L2006–2058`): for $s > N/2 + 3$, non-resonant $\alpha$, and $u \in H^s_{qp}$,
$\langle u^3 + 3(u H u_x + H(u u_x)) - 4 u_{xx}, u u_x + H u_{xx} \rangle_{L^2_{qp}} = 0$. -/
theorem inner_cqH1Repaired_grad_boVectorField_eq_zero {N : ℕ} {s : ℝ}
    (hs3 : (N : ℝ) / 2 + 3 < s) {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (by linarith : (N : ℝ) / 2 < s))
          (QPSobolev.algebraPow (by linarith : (N : ℝ) / 2 < s) u 3) +
        (3 : ℝ) • QPSobolev.toL2
          (QPSobolev.nonneg_of_div_two_lt (by linarith : (N : ℝ) / 2 < s - 1))
          (QPSobolev.algebraMul (by linarith : (N : ℝ) / 2 < s - 1)
            (QPSobolev.castLE (sub_le_self s zero_le_one) u)
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)) +
           QPSobolev.hilbertTransform α
             (boNonlinear (by linarith : (N : ℝ) / 2 + 1 < s) α u)) -
        (4 : ℝ) • QPSobolev.toL2
          (QPSobolev.nonneg_of_div_two_lt (by linarith : (N : ℝ) / 2 < s - 2))
          (QPSobolev.deriv2Op α u),
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (by linarith : (N : ℝ) / 2 < s - 2))
        (boVectorField (by linarith : (N : ℝ) / 2 + 1 < s) α u)⟫_ℝ = 0 := by
  have hs : (N : ℝ) / 2 + 1 < s := by linarith
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hs₁_1 : (N : ℝ) / 2 + 1 < s - 1 := by linarith
  have hs₂ : (N : ℝ) / 2 < s - 2 := by linarith
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  have hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt hs₁
  have hs₂_nn : 0 ≤ s - 2 := QPSobolev.nonneg_of_div_two_lt hs₂
  have hN0 : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
  have hs_ge1 : 1 ≤ s := by linarith
  have hs1_ge1 : 1 ≤ s - 1 := by linarith
  have hs2_ge : 2 ≤ s := by linarith
  let u₁ := QPSobolev.castLE (sub_le_self s zero_le_one) u
  let ux := QPSobolev.derivOp α u
  let hux := QPSobolev.hilbertTransform α ux
  let u3 := QPSobolev.algebraPow hs₀ u 3
  let nonlin := boNonlinear hs α u
  let lin := boLinear α u
  let uHux := QPSobolev.algebraMul hs₁ u₁ hux
  let Hnonlin := QPSobolev.hilbertTransform α nonlin
  let uxx := QPSobolev.deriv2Op α u
  have hF : QPSobolev.toL2 hs₂_nn (boVectorField hs α u) =
      QPSobolev.toL2 hs₁_nn nonlin + QPSobolev.toL2 hs₂_nn lin := by
    rw [boVectorField_def, map_add, QPSobolev.toL2_castLE]
  have hlin_eq : QPSobolev.toL2 hs₂_nn lin =
      QPSobolev.toL2 (by linarith : 0 ≤ s - 1 - 1) (QPSobolev.derivOp α hux) := by
    dsimp only [lin, hux]
    rw [boLinear_def]
    exact toL2_hilbertTransform_deriv2Op hs2_ge α u
  have huxx_eq : QPSobolev.toL2 hs₂_nn uxx =
      QPSobolev.toL2 (by linarith : 0 ≤ s - 1 - 1) (QPSobolev.derivOp α ux) :=
    toL2_deriv2Op_eq hs2_ge α u
  have hA1 : ⟪QPSobolev.toL2 hs_nn u3, QPSobolev.toL2 hs₁_nn nonlin⟫_ℝ = 0 := by
    dsimp only [nonlin]
    rw [real_inner_comm, boNonlinear_def, QPSobolev.toL2_algebraMul,
      QPSobolev.inner_l1L2Mul_left hs₁ u₁ (QPSobolev.toL2 hs₁_nn ux) (QPSobolev.toL2 hs_nn u3)]
    have hu4 : QPSobolev.l1L2Mul hs₁ u₁ (QPSobolev.toL2 hs_nn u3) =
        QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ u 4) := by
      have hm : QPSobolev.l1L2Mul hs₁ u₁ (QPSobolev.toL2 hs_nn u3) =
          QPSobolev.toL2 hs_nn (QPSobolev.algebraMul hs₀ u u3) := by
        ext k; simp [u₁, u3]
      rw [hm, QPSobolev.algebraMul_comm hs₀ u u3, algebraPow_four_eq hs₀ u]
    rw [hu4, real_inner_comm]
    exact QPSobolev.inner_algebraPow_derivOp_eq_zero hs α u 4
  have hA2 : ⟪QPSobolev.toL2 hs₁_nn Hnonlin, QPSobolev.toL2 hs₁_nn nonlin⟫_ℝ = 0 := by
    have hH : QPSobolev.toL2 hs₁_nn Hnonlin =
        QPSobolev.hilbertTransform α (QPSobolev.toL2 hs₁_nn nonlin) := by
      ext k; simp [Hnonlin]
    rw [hH]
    exact inner_hilbertTransform_self α (QPSobolev.toL2 hs₁_nn nonlin)
  have hA3 : ⟪QPSobolev.toL2 hs₂_nn uxx, QPSobolev.toL2 hs₂_nn lin⟫_ℝ = 0 := by
    have hH : QPSobolev.toL2 hs₂_nn lin =
        QPSobolev.hilbertTransform α (QPSobolev.toL2 hs₂_nn uxx) := by
      ext k; simp [lin, boLinear_def, uxx]
    rw [real_inner_comm, hH]
    exact inner_hilbertTransform_self α (QPSobolev.toL2 hs₂_nn uxx)
  have hB : ⟪QPSobolev.toL2 hs_nn u3, QPSobolev.toL2 hs₂_nn lin⟫_ℝ +
      3 * ⟪QPSobolev.toL2 hs₁_nn uHux, QPSobolev.toL2 hs₁_nn nonlin⟫_ℝ = 0 := by
    rw [hlin_eq, inner_toL2_derivOp_right hs_ge1 hs1_ge1 α u3 hux]
    have hu3_deriv : QPSobolev.derivOp α u3 = (3 : ℝ) • QPSobolev.algebraMul hs₁
        (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.algebraPow hs₀ u 2)) ux := by
      have h := QPSobolev.derivOp_algebraPow hs α u 2
      rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
      exact h
    have hmul_eq : QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁
        (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.algebraPow hs₀ u 2)) ux) =
        QPSobolev.l1L2Mul hs₁ u₁ (QPSobolev.toL2 hs₁_nn nonlin) := by
      dsimp only [nonlin]
      rw [algebraPow_two_eq hs₀ u, QPSobolev.castLE_algebraMul hs₁ hs₀,
        QPSobolev.algebraMul_assoc, boNonlinear_def, QPSobolev.toL2_algebraMul]
    rw [hu3_deriv, map_smul, hmul_eq, real_inner_smul_left,
      QPSobolev.inner_l1L2Mul_left hs₁ u₁ (QPSobolev.toL2 hs₁_nn nonlin)
        (QPSobolev.toL2 hs₁_nn hux)]
    have huH : QPSobolev.l1L2Mul hs₁ u₁ (QPSobolev.toL2 hs₁_nn hux) = QPSobolev.toL2 hs₁_nn uHux :=
      (QPSobolev.toL2_algebraMul hs₁ u₁ hux).symm
    rw [huH, real_inner_comm (QPSobolev.toL2 hs₁_nn nonlin)]
    ring
  have hU : ⟪QPSobolev.toL2 hs₁_nn Hnonlin, QPSobolev.toL2 hs₂_nn lin⟫_ℝ =
      ⟪QPSobolev.toL2 hs₂_nn uxx, QPSobolev.toL2 hs₁_nn nonlin⟫_ℝ := by
    have huxx0 : (QPSobolev.toL2 hs₂_nn uxx).coeff 0 = 0 := by simp [uxx]
    have hH1 : QPSobolev.toL2 hs₁_nn Hnonlin =
        QPSobolev.hilbertTransform α (QPSobolev.toL2 hs₁_nn nonlin) := by ext k; simp [Hnonlin]
    have hH2 : QPSobolev.toL2 hs₂_nn lin =
        QPSobolev.hilbertTransform α (QPSobolev.toL2 hs₂_nn uxx) := by
      ext k; simp [lin, boLinear_def, uxx]
    rw [hH1, hH2, inner_hilbertTransform_hilbertTransform hα _ huxx0, real_inner_comm]
  have hIBP1 : ⟪QPSobolev.toL2 hs₁_nn uHux, QPSobolev.toL2 hs₂_nn lin⟫_ℝ =
      -(1 / 2 : ℝ) * ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁ hux hux),
        QPSobolev.toL2 hs₁_nn ux⟫_ℝ := by
    rw [hlin_eq]
    convert inner_toL2_mul_derivOp hs₁_1 α u₁ hux using 3
    ext k; simp [u₁, ux]
  have hIBP2 : ⟪QPSobolev.toL2 hs₂_nn uxx, QPSobolev.toL2 hs₁_nn nonlin⟫_ℝ =
      -(1 / 2 : ℝ) * ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁ ux ux),
        QPSobolev.toL2 hs₁_nn ux⟫_ℝ := by
    rw [real_inner_comm, huxx_eq]
    convert inner_toL2_mul_derivOp hs₁_1 α u₁ ux using 3 <;>
      ext k <;> simp [nonlin, boNonlinear_def, u₁, ux]
  have hux0 : ux.coeff 0 = 0 := by simp [ux]
  have hcotlar : QPSobolev.algebraMul hs₁ hux hux - QPSobolev.algebraMul hs₁ ux ux =
      (2 : ℝ) • QPSobolev.hilbertTransform α (QPSobolev.algebraMul hs₁ ux hux) :=
    QPSobolev.cotlar_identity_of_coeff_zero hs₁ hα hux0
  have hcotlar_inner :
      -(3 / 2 : ℝ) * ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁ hux hux),
          QPSobolev.toL2 hs₁_nn ux⟫_ℝ +
        (1 / 2 : ℝ) * ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁ ux ux),
          QPSobolev.toL2 hs₁_nn ux⟫_ℝ = 0 := by
    have hux_sq : QPSobolev.algebraMul hs₁ ux ux = QPSobolev.algebraMul hs₁ hux hux -
        (2 : ℝ) • QPSobolev.hilbertTransform α (QPSobolev.algebraMul hs₁ ux hux) :=
      eq_sub_of_add_eq (by rw [← hcotlar]; abel)
    have hH : ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α
          (QPSobolev.algebraMul hs₁ ux hux)),
        QPSobolev.toL2 hs₁_nn ux⟫_ℝ =
        -⟪QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁ hux hux),
          QPSobolev.toL2 hs₁_nn ux⟫_ℝ := by
      have hH_eq : QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α
          (QPSobolev.algebraMul hs₁ ux hux)) =
          QPSobolev.hilbertTransform α (QPSobolev.toL2 hs₁_nn
            (QPSobolev.algebraMul hs₁ ux hux)) := by
        ext k; simp
      rw [hH_eq, QPSobolev.inner_hilbertTransform_left]
      congr 1
      have hHux : QPSobolev.hilbertTransform α (QPSobolev.toL2 hs₁_nn ux) =
          QPSobolev.toL2 hs₁_nn hux := by ext k; simp [hux]
      rw [hHux, QPSobolev.algebraMul_comm hs₁ ux hux, QPSobolev.toL2_algebraMul,
        QPSobolev.inner_l1L2Mul_left hs₁ hux (QPSobolev.toL2 hs₁_nn ux) (QPSobolev.toL2 hs₁_nn hux)]
      have hmul : QPSobolev.l1L2Mul hs₁ hux (QPSobolev.toL2 hs₁_nn hux) =
          QPSobolev.toL2 hs₁_nn (QPSobolev.algebraMul hs₁ hux hux) :=
        (QPSobolev.toL2_algebraMul hs₁ hux hux).symm
      rw [hmul, real_inner_comm]
    rw [hux_sq, map_sub, map_smul, inner_sub_left, real_inner_smul_left, hH]
    ring
  rw [hF, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_add_right, inner_add_right, inner_add_right]
  have hmid : QPSobolev.toL2 hs₁_nn (uHux + Hnonlin) =
      QPSobolev.toL2 hs₁_nn uHux + QPSobolev.toL2 hs₁_nn Hnonlin := map_add _ _ _
  change _ = (0 : ℝ)
  rw [hmid, inner_add_left, inner_add_left]
  linarith [hA1, hA2, hA3, hB, hU, hIBP1, hIBP2, hcotlar_inner]

/-- Time derivative of the repaired fourth functional `cqH1Repaired` (`L2006`) along any smooth
`IsBOSolution` ($s > N/2 + 3$) with non-resonant $\alpha$ vanishes on `[0, T]`. -/
theorem hasDerivWithinAt_cqH1Repaired_of_isBOSolution {N : ℕ} {s : ℝ}
    (hs3 : (N : ℝ) / 2 + 3 < s) {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    (hα : IsNonresonant α) {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ cqH1Repaired hs α (u τ)) 0 (Set.Icc 0 T) t := by
  intro t ht
  have hs₂ : (N : ℝ) / 2 + 1 < s - 2 := by linarith
  have hs₂₀ : (N : ℝ) / 2 < s - 2 := lt_trans (lt_add_one _) hs₂
  have hs₂₁ : (N : ℝ) / 2 < s - 2 - 1 := lt_sub_iff_add_lt.mpr hs₂
  have hs₂_nn : 0 ≤ s - 2 := QPSobolev.nonneg_of_div_two_lt hs₂₀
  have hs₃_nn : 0 ≤ s - 2 - 1 := QPSobolev.nonneg_of_div_two_lt hs₂₁
  have hle₂ : s - 2 ≤ s := by linarith
  have hs₀ : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs₀
  have hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt hs₁
  have hs2_ge1 : 1 ≤ s - 2 := by linarith [(by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
  let v : ℝ → QPSobolev N (s - 2) := fun τ ↦ QPSobolev.castLE hle₂ (u τ)
  let v' : QPSobolev N (s - 2) := boVectorField hs α (u t)
  have hv : HasDerivWithinAt v v' (Set.Icc 0 T) t := hu.hasDerivWithinAt ht
  let T₀ : QPSobolev N (s - 2) →L[ℝ] QPSobolev N 0 := QPSobolev.toL2 hs₂_nn
  let M : QPSobolev N (s - 2) →L[ℝ] QPSobolev N (s - 2) →L[ℝ] QPSobolev N (s - 2) :=
    QPSobolev.mulCLM hs₂₀
  let D : QPSobolev N (s - 2) →L[ℝ] QPSobolev N 0 :=
    (QPSobolev.toL2 hs₃_nn).comp (QPSobolev.derivOp α)
  let L : QPSobolev N (s - 2) →L[ℝ] QPSobolev N 0 :=
    (QPSobolev.toL2 hs₃_nn).comp ((QPSobolev.hilbertTransform α).comp (QPSobolev.derivOp α))
  have hv_T₀ : HasDerivWithinAt (fun τ ↦ T₀ (v τ)) (T₀ v') (Set.Icc 0 T) t :=
    T₀.hasFDerivAt.comp_hasDerivWithinAt t hv
  have hv_M2 : HasDerivWithinAt (fun τ ↦ QPSobolev.algebraMul hs₂₀ (v τ) (v τ))
      ((2 : ℝ) • QPSobolev.algebraMul hs₂₀ (v t) v') (Set.Icc 0 T) t := by
    convert (M.hasFDerivAt.comp_hasDerivWithinAt t hv).clm_apply hv using 1
    · ext τ k; simp [M]
    · simp only [Function.comp_apply, M, QPSobolev.mulCLM_apply]
      rw [QPSobolev.algebraMul_comm hs₂₀ v' (v t), two_smul]
  have hv_M3 : HasDerivWithinAt (fun τ ↦ QPSobolev.algebraPow hs₂₀ (v τ) 3)
      ((3 : ℝ) • QPSobolev.algebraMul hs₂₀ (QPSobolev.algebraMul hs₂₀ (v t) (v t)) v')
      (Set.Icc 0 T) t := by
    convert (M.hasFDerivAt.comp_hasDerivWithinAt t hv_M2).clm_apply hv using 1
    · ext τ k; simp [M]
    · simp only [Function.comp_apply, M, QPSobolev.mulCLM_apply, QPSobolev.smul_algebraMul]
      rw [QPSobolev.algebraMul_comm hs₂₀ (QPSobolev.algebraMul hs₂₀ (v t) v') (v t),
        ← QPSobolev.algebraMul_assoc]
      module
  have hv_T₀M3 := T₀.hasFDerivAt.comp_hasDerivWithinAt t hv_M3
  have hterm1 : HasDerivWithinAt
      (fun τ ↦ (1 / 4 : ℝ) * ⟪T₀ (QPSobolev.algebraPow hs₂₀ (v τ) 3), T₀ (v τ)⟫_ℝ)
      ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ (u t) 3), T₀ v'⟫_ℝ
      (Set.Icc 0 T) t := by
    have hin := (hv_T₀M3.inner ℝ hv_T₀).const_mul (1 / 4 : ℝ)
    have hcross :
        ⟪T₀ ((3 : ℝ) • QPSobolev.algebraMul hs₂₀ (QPSobolev.algebraMul hs₂₀ (v t) (v t)) v'),
          T₀ (v t)⟫_ℝ = 3 * ⟪T₀ (QPSobolev.algebraPow hs₂₀ (v t) 3), T₀ v'⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, QPSobolev.toL2_algebraMul,
        QPSobolev.inner_l1L2Mul_left hs₂₀ (QPSobolev.algebraMul hs₂₀ (v t) (v t)) (T₀ v')
          (T₀ (v t))]
      have hmul : QPSobolev.l1L2Mul hs₂₀ (QPSobolev.algebraMul hs₂₀ (v t) (v t)) (T₀ (v t)) =
          T₀ (QPSobolev.algebraPow hs₂₀ (v t) 3) := by
        rw [algebraPow_three_eq hs₂₀, QPSobolev.toL2_algebraMul]
      rw [hmul, real_inner_comm]
    have hcast : T₀ (QPSobolev.algebraPow hs₂₀ (v t) 3) =
        QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ (u t) 3) := by
      rw [← QPSobolev.castLE_algebraPow hs₂₀ hs₀ hle₂ (u t) 3]; ext k; simp [T₀]
    convert hin using 1
    · rfl
    · dsimp only [Function.comp_apply]; rw [hcross, hcast]; ring
  have hv_T₀M2 := T₀.hasFDerivAt.comp_hasDerivWithinAt t hv_M2
  have hv_L := L.hasFDerivAt.comp_hasDerivWithinAt t hv
  have hterm2 : HasDerivWithinAt
      (fun τ ↦ (3 / 2 : ℝ) * ⟪T₀ (QPSobolev.algebraMul hs₂₀ (v τ) (v τ)), L (v τ)⟫_ℝ)
      ((3 : ℝ) * ⟪QPSobolev.toL2 hs₁_nn
          (QPSobolev.algebraMul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) (u t))
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))) +
           QPSobolev.hilbertTransform α (boNonlinear hs α (u t))),
        T₀ v'⟫_ℝ) (Set.Icc 0 T) t := by
    have hin := (hv_T₀M2.inner ℝ hv_L).const_mul (3 / 2 : ℝ)
    have hp1 : ⟪T₀ (QPSobolev.algebraMul hs₂₀ (v t) (v t)), L v'⟫_ℝ =
        2 * ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (boNonlinear hs α (u t))),
          T₀ v'⟫_ℝ := by
      dsimp only [T₀, L, ContinuousLinearMap.comp_apply]
      rw [← inner_toL2_hilbert_derivOp_left hs2_ge1 hs2_ge1 α
        (QPSobolev.algebraMul hs₂₀ (v t) (v t)) v']
      have hu2_d : QPSobolev.derivOp α (QPSobolev.algebraMul hs₂₀ (v t) (v t)) =
          (2 : ℝ) • QPSobolev.castLE (by linarith : s - 2 - 1 ≤ s - 1)
            (boNonlinear hs α (u t)) := by
        have h := QPSobolev.derivOp_algebraPow hs α (u t) 1
        rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, algebraPow_two_eq hs₀,
          algebraPow_one_eq hs₀] at h
        have hcast : QPSobolev.algebraMul hs₂₀ (v t) (v t) =
            QPSobolev.castLE hle₂ (QPSobolev.algebraMul hs₀ (u t) (u t)) := by ext k; simp [v]
        rw [hcast, QPSobolev.derivOp_castLE, h, map_smul]; ext k; simp [boNonlinear_def]
      have hL : QPSobolev.toL2 hs₃_nn (QPSobolev.hilbertTransform α
          (QPSobolev.castLE (by linarith : s - 2 - 1 ≤ s - 1) (boNonlinear hs α (u t)))) =
          QPSobolev.toL2 hs₁_nn (QPSobolev.hilbertTransform α (boNonlinear hs α (u t))) := by
        ext k; simp
      rw [hu2_d, map_smul, map_smul, real_inner_smul_left, hL]
    have hp2 : ⟪T₀ ((2 : ℝ) • QPSobolev.algebraMul hs₂₀ (v t) v'), L (v t)⟫_ℝ =
        2 * ⟪QPSobolev.toL2 hs₁_nn
          (QPSobolev.algebraMul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) (u t))
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t)))),
          T₀ v'⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, QPSobolev.toL2_algebraMul,
        QPSobolev.inner_l1L2Mul_left hs₂₀ (v t) (T₀ v') (L (v t))]
      have hmul : QPSobolev.l1L2Mul hs₂₀ (v t) (L (v t)) = QPSobolev.toL2 hs₁_nn
          (QPSobolev.algebraMul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) (u t))
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t)))) := by
        ext k; simp [L, v]
      rw [hmul, real_inner_comm]
    convert hin using 1
    · rfl
    · dsimp only [Function.comp_apply]; rw [hp1, hp2, map_add, inner_add_left]; ring
  have hv_D := D.hasFDerivAt.comp_hasDerivWithinAt t hv
  have hterm3 : HasDerivWithinAt (fun τ ↦ 2 * ‖D (v τ)‖ ^ 2)
      (-((4 : ℝ) * ⟪QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op α (u t)), T₀ v'⟫_ℝ))
      (Set.Icc 0 T) t := by
    have hin := hv_D.norm_sq.const_mul (2 : ℝ)
    have hux_deriv : ⟪D (v t), D v'⟫_ℝ =
        -⟪QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op α (u t)), T₀ v'⟫_ℝ := by
      have hs1_ge1 : 1 ≤ s - 1 := by linarith [(by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
      have h := inner_toL2_derivOp_right hs1_ge1 hs2_ge1 α (QPSobolev.derivOp α (u t)) v'
      have hDvt : D (v t) = QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp α (u t)) := by
        ext k; simp [D, v]
      have hl3 : QPSobolev.toL2 (by linarith : 0 ≤ s - 1 - 1)
          (QPSobolev.derivOp α (QPSobolev.derivOp α (u t))) =
          QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op α (u t)) :=
        (toL2_deriv2Op_eq (by linarith : 2 ≤ s) α (u t)).symm
      have hDv' : D v' = QPSobolev.toL2 (by linarith : 0 ≤ s - 2 - 1) (QPSobolev.derivOp α v') :=
        rfl
      rw [hDvt, hDv', h, hl3]
    convert hin using 1
    · rfl
    · dsimp only [Function.comp_apply]; rw [hux_deriv]; ring
  have hsum := (hterm1.add hterm2).add hterm3
  have hd0 : ⟪QPSobolev.toL2 hs_nn (QPSobolev.algebraPow hs₀ (u t) 3), T₀ v'⟫_ℝ +
      (3 : ℝ) * ⟪QPSobolev.toL2 hs₁_nn
          (QPSobolev.algebraMul hs₁ (QPSobolev.castLE (sub_le_self s zero_le_one) (u t))
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))) +
           QPSobolev.hilbertTransform α (boNonlinear hs α (u t))),
        T₀ v'⟫_ℝ +
      -((4 : ℝ) * ⟪QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op α (u t)), T₀ v'⟫_ℝ) = 0 := by
    have hgrad := inner_cqH1Repaired_grad_boVectorField_eq_zero hs3 hα (u t)
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hgrad
    linarith
  convert hsum using 1
  · ext τ; rw [← cqH1Repaired_castLE hs₂ hs hle₂ α (u τ), cqH1Repaired_def]; rfl
  · exact hd0.symm

/-- Conservation of the repaired fourth functional `cqH1Repaired` (`L2006–2058` with `+ 2 u_x^2`)
for smooth `IsBOSolution` ($s > N/2 + 3$) and non-resonant $\alpha$. -/
theorem cqH1Repaired_conserved_smooth {N : ℕ} {s : ℝ} (hs3 : (N : ℝ) / 2 + 3 < s)
    {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T, cqH1Repaired hs α (u t) = cqH1Repaired hs α u₀ := fun t ht ↦ by
  rw [eq_of_hasDerivWithinAt_Icc_zero (hasDerivWithinAt_cqH1Repaired_of_isBOSolution hs3 hα hu) ht,
    hu.init]

/-- `HasAveragedIntegral` form of `cqH1Repaired_conserved_smooth` (`L2006`) for smooth
solutions ($s > N/2 + 3$) and non-resonant $\alpha$. -/
theorem hasAveragedIntegral_cqH1Repaired_isBOSolution {N : ℕ} {s : ℝ}
    (hs3 : (N : ℝ) / 2 + 3 < s) {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    (hα : IsNonresonant α) {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      HasAveragedIntegral
        (fun x ↦ ((u t).eval α x) ^ 4 / 4 +
          (3 / 2 : ℝ) * ((u t).eval α x) ^ 2 *
            (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))).eval α x +
          2 * ((QPSobolev.derivOp α (u t)).eval α x) ^ 2)
        (cqH1Repaired hs α u₀) := fun t ht ↦ by
  rw [← cqH1Repaired_conserved_smooth hs3 hα hu t ht]
  exact hasAveragedIntegral_cqH1Repaired hs hα (u t)

/-- Averaged-integral conservation of `cqH1Repaired` (`L2006`) for smooth solutions ($s > N/2 + 3$)
and non-resonant $\alpha$. -/
theorem averagedIntegral_cqH1Repaired_conserved_smooth {N : ℕ} {s : ℝ}
    (hs3 : (N : ℝ) / 2 + 3 < s) {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    (hα : IsNonresonant α) {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ∀ t ∈ Set.Icc 0 T,
      averagedIntegral (fun x ↦ ((u t).eval α x) ^ 4 / 4 +
        (3 / 2 : ℝ) * ((u t).eval α x) ^ 2 *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (u t))).eval α x +
        2 * ((QPSobolev.derivOp α (u t)).eval α x) ^ 2) =
      averagedIntegral (fun x ↦ (u₀.eval α x) ^ 4 / 4 +
        (3 / 2 : ℝ) * (u₀.eval α x) ^ 2 *
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u₀)).eval α x +
        2 * ((QPSobolev.derivOp α u₀).eval α x) ^ 2) := fun t ht ↦ by
  rw [← cqH1Repaired_eq_averagedIntegral hs hα (u t),
    ← cqH1Repaired_eq_averagedIntegral hs hα u₀]
  exact cqH1Repaired_conserved_smooth hs3 hα hu t ht

/-! ### Section 5: Refutation of Printed `\eqref{CQ4}` (`- 3 / 2 u_x^2`, `L1831` & `L1877–1880`) -/

/-- Six-mode lattice support `{(±1, 0), (0, ±1), (±1, ±1)}` of
$u_0(x) = \sin x + \sin(\sqrt{2}\, x) + \sin((1 + \sqrt{2})\, x)$. -/
def sinThreeModeSupp : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]}

private lemma sum_sinThreeModeSupp {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ℤ) → M) :
    ∑ k ∈ sinThreeModeSupp, f k =
      f ![1, 0] + f ![-1, 0] + f ![0, 1] + f ![0, -1] + f ![1, 1] + f ![-1, -1] := by
  dsimp only [sinThreeModeSupp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma vec2_eq_iff (a b c d : ℤ) : (![a, b] : Fin 2 → ℤ) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma vec2_neg (a b : ℤ) : -(![a, b] : Fin 2 → ℤ) = ![-a, -b] := by
  ext i; fin_cases i <;> rfl

private lemma vec2_sub (a b c d : ℤ) : (![a, b] : Fin 2 → ℤ) - ![c, d] = ![a - c, b - d] := by
  ext i; fin_cases i <;> rfl

private lemma freqDot_sqrtTwoFreq_vec2 (a b : ℤ) :
    freqDot sqrtTwoFreq ![a, b] = (a : ℝ) + Real.sqrt 2 * (b : ℝ) := by
  simp [freqDot_def, sqrtTwoFreq_def, Fin.sum_univ_two]

private def sinThreeModeCoeff (k : Fin 2 → ℤ) : ℂ :=
  if k = ![1, 0] ∨ k = ![0, 1] ∨ k = ![1, 1] then -(Complex.I / 2)
  else if k = ![-1, 0] ∨ k = ![0, -1] ∨ k = ![-1, -1] then Complex.I / 2
  else 0

private lemma sinThreeModeCoeff_supp (k : Fin 2 → ℤ) (hk : k ∉ sinThreeModeSupp) :
    sinThreeModeCoeff k = 0 := by
  simp only [sinThreeModeSupp, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases hk with ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [sinThreeModeCoeff]
  rw [ite_eq_right_iff.mpr (by tauto), ite_eq_right_iff.mpr (by tauto)]

private lemma sinThreeModeCoeff_herm (k : Fin 2 → ℤ) :
    sinThreeModeCoeff (-k) = star (sinThreeModeCoeff k) := by
  have hfin : ∀ a b : ℤ, k = ![a, b] ↔ (k 0 = a ∧ k 1 = b) := fun a b ↦
    ⟨by rintro rfl; simp, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simpa using ‹_›⟩
  have hfin_neg : ∀ a b : ℤ, -k = ![a, b] ↔ (-k 0 = a ∧ -k 1 = b) := fun a b ↦
    ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩,
      fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simpa using ‹_›⟩
  simp only [sinThreeModeCoeff, hfin, hfin_neg]
  by_cases hpos : (k 0 = 1 ∧ k 1 = 0) ∨ (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 1 ∧ k 1 = 1)
  · have hn1 : ¬((-k 0 = 1 ∧ -k 1 = 0) ∨ (-k 0 = 0 ∧ -k 1 = 1) ∨
        (-k 0 = 1 ∧ -k 1 = 1)) := by omega
    have hn2 : (-k 0 = -1 ∧ -k 1 = 0) ∨ (-k 0 = 0 ∧ -k 1 = -1) ∨
        (-k 0 = -1 ∧ -k 1 = -1) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn2))]
    simp; ring
  · by_cases hneg : (k 0 = -1 ∧ k 1 = 0) ∨ (k 0 = 0 ∧ k 1 = -1) ∨ (k 0 = -1 ∧ k 1 = -1)
    · have hn1 : (-k 0 = 1 ∧ -k 1 = 0) ∨ (-k 0 = 0 ∧ -k 1 = 1) ∨
          (-k 0 = 1 ∧ -k 1 = 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn1))]
      simp; ring
    · have hn1 : ¬((-k 0 = 1 ∧ -k 1 = 0) ∨ (-k 0 = 0 ∧ -k 1 = 1) ∨
          (-k 0 = 1 ∧ -k 1 = 1)) := by omega
      have hn2 : ¬((-k 0 = -1 ∧ -k 1 = 0) ∨ (-k 0 = 0 ∧ -k 1 = -1) ∨
          (-k 0 = -1 ∧ -k 1 = -1)) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h))]
      simp

/-- Explicit three-mode trigonometric polynomial witness
$u_0(x) = \sin x + \sin(\sqrt{2}\, x) + \sin((1 + \sqrt{2})\, x)$ in `QPSobolev 2 s`, with
Fourier coefficients `-I / 2` at `(1, 0), (0, 1), (1, 1)` and `I / 2` at
`(-1, 0), (0, -1), (-1, -1)`. -/
def sinThreeModeWitness (s : ℝ) : QPSobolev 2 s :=
  QPSobolev.ofFinset sinThreeModeSupp sinThreeModeCoeff sinThreeModeCoeff_supp
    sinThreeModeCoeff_herm

/-- Exact Fourier coefficients of `sinThreeModeWitness s`. -/
@[simp] lemma sinThreeModeWitness_coeff (s : ℝ) (k : Fin 2 → ℤ) :
    (sinThreeModeWitness s).coeff k =
      if k = ![1, 0] ∨ k = ![0, 1] ∨ k = ![1, 1] then -(Complex.I / 2)
      else if k = ![-1, 0] ∨ k = ![0, -1] ∨ k = ![-1, -1] then Complex.I / 2
      else 0 := by
  rw [sinThreeModeWitness, QPSobolev.ofFinset_coeff, sinThreeModeCoeff]

/-- The three-mode witness `sinThreeModeWitness s` is nonzero in `QPSobolev 2 s`. -/
theorem sinThreeModeWitness_ne_zero (s : ℝ) : sinThreeModeWitness s ≠ 0 := by
  intro h
  have h0 := congrArg (fun u : QPSobolev 2 s ↦ u.coeff ![1, 0]) h
  simp only [sinThreeModeWitness_coeff, true_or, ↓reduceIte, QPSobolev.zero_coeff] at h0
  exact (neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero (by norm_num))) h0

/-- Pointwise evaluation of `sinThreeModeWitness s` against `sqrtTwoFreq` equals
$\sin x + \sin(\sqrt{2}\, x) + \sin((1 + \sqrt{2})\, x)$. -/
theorem eval_sinThreeModeWitness (s x : ℝ) :
    (sinThreeModeWitness s).eval sqrtTwoFreq x =
      Real.sin x + Real.sin (Real.sqrt 2 * x) + Real.sin ((1 + Real.sqrt 2) * x) := by
  have htsum : (sinThreeModeWitness s).evalComplex sqrtTwoFreq x =
      ∑ k ∈ sinThreeModeSupp, (sinThreeModeWitness s).coeff k *
        Complex.exp (Complex.I * (freqDot sqrtTwoFreq k : ℂ) * (x : ℂ)) := by
    rw [QPSobolev.evalComplex_def]
    exact tsum_eq_sum fun k hk ↦ by
      rw [sinThreeModeWitness, QPSobolev.ofFinset_coeff, sinThreeModeCoeff_supp k hk, zero_mul]
  have hsum : ∑ k ∈ sinThreeModeSupp, (sinThreeModeWitness s).coeff k *
      Complex.exp (Complex.I * (freqDot sqrtTwoFreq k : ℂ) * (x : ℂ)) =
      -(Complex.I / 2) * Complex.exp ((x : ℂ) * Complex.I) +
      (Complex.I / 2) * Complex.exp (((-x : ℝ) : ℂ) * Complex.I) +
      -(Complex.I / 2) * Complex.exp (((Real.sqrt 2 * x : ℝ) : ℂ) * Complex.I) +
      (Complex.I / 2) * Complex.exp (((-(Real.sqrt 2 * x) : ℝ) : ℂ) * Complex.I) +
      -(Complex.I / 2) * Complex.exp ((((1 + Real.sqrt 2) * x : ℝ) : ℂ) * Complex.I) +
      (Complex.I / 2) * Complex.exp (((-((1 + Real.sqrt 2) * x) : ℝ) : ℂ) * Complex.I) := by
    have e1 : Complex.I * (freqDot sqrtTwoFreq ![1, 0] : ℂ) * (x : ℂ) = (x : ℂ) * Complex.I := by
      simp [freqDot_sqrtTwoFreq_vec2]; ring
    have e2 : Complex.I * (freqDot sqrtTwoFreq ![-1, 0] : ℂ) * (x : ℂ) =
        ((-x : ℝ) : ℂ) * Complex.I := by
      simp [freqDot_sqrtTwoFreq_vec2]; ring
    have e3 : Complex.I * (freqDot sqrtTwoFreq ![0, 1] : ℂ) * (x : ℂ) =
        ((Real.sqrt 2 * x : ℝ) : ℂ) * Complex.I := by
      simp [freqDot_sqrtTwoFreq_vec2]; ring
    have e4 : Complex.I * (freqDot sqrtTwoFreq ![0, -1] : ℂ) * (x : ℂ) =
        ((-(Real.sqrt 2 * x) : ℝ) : ℂ) * Complex.I := by
      simp [freqDot_sqrtTwoFreq_vec2]; ring
    have e5 : Complex.I * (freqDot sqrtTwoFreq ![1, 1] : ℂ) * (x : ℂ) =
        (((1 + Real.sqrt 2) * x : ℝ) : ℂ) * Complex.I := by
      simp [freqDot_sqrtTwoFreq_vec2]; ring
    have e6 : Complex.I * (freqDot sqrtTwoFreq ![-1, -1] : ℂ) * (x : ℂ) =
        (((-((1 + Real.sqrt 2) * x) : ℝ) : ℂ) * Complex.I) := by
      simp [freqDot_sqrtTwoFreq_vec2]; ring
    rw [sum_sinThreeModeSupp, e1, e2, e3, e4, e5, e6]
    simp only [sinThreeModeWitness_coeff, vec2_eq_iff]
    norm_num
  rw [QPSobolev.eval_def, htsum, hsum]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im, zero_div, one_div, zero_mul, neg_zero,
    zero_sub, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

/-- Explicit Fourier coefficients of `derivOp sqrtTwoFreq (sinThreeModeWitness s)`:
`1/2` at `(±1, 0)`, `√2 / 2` at `(0, ±1)`, `(1 + √2) / 2` at `(±1, ±1)`, and `0` elsewhere. -/
theorem derivOp_sinThreeModeWitness (s : ℝ) (k : Fin 2 → ℤ) :
    (QPSobolev.derivOp sqrtTwoFreq (sinThreeModeWitness s)).coeff k =
      if k = ![1, 0] ∨ k = ![-1, 0] then (1 / 2 : ℂ)
      else if k = ![0, 1] ∨ k = ![0, -1] then ((Real.sqrt 2 / 2 : ℝ) : ℂ)
      else if k = ![1, 1] ∨ k = ![-1, -1] then (((1 + Real.sqrt 2) / 2 : ℝ) : ℂ)
      else 0 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [QPSobolev.derivOp_coeff, sinThreeModeWitness_coeff]
  by_cases h1 : k = ![1, 0]
  · subst h1; simp [freqDot_sqrtTwoFreq_vec2]; linear_combination (-1 / 2 : ℂ) * hI2
  · by_cases hm1 : k = ![-1, 0]
    · subst hm1
      simp [freqDot_sqrtTwoFreq_vec2]
      linear_combination (-1 / 2 : ℂ) * hI2
    · by_cases h2 : k = ![0, 1]
      · subst h2
        simp [freqDot_sqrtTwoFreq_vec2]
        linear_combination (-(Real.sqrt 2 : ℂ) / 2) * hI2
      · by_cases hm2 : k = ![0, -1]
        · subst hm2
          simp [freqDot_sqrtTwoFreq_vec2]
          linear_combination (-(Real.sqrt 2 : ℂ) / 2) * hI2
        · by_cases h3 : k = ![1, 1]
          · subst h3
            simp [freqDot_sqrtTwoFreq_vec2]
            linear_combination (-((1 + (Real.sqrt 2 : ℂ)) / 2)) * hI2
          · by_cases hm3 : k = ![-1, -1]
            · subst hm3
              simp [freqDot_sqrtTwoFreq_vec2]
              linear_combination (-((1 + (Real.sqrt 2 : ℂ)) / 2)) * hI2
            · simp [h1, hm1, h2, hm2, h3, hm3]

private lemma deriv2Op_sinThreeModeWitness_supp (s : ℝ) {k : Fin 2 → ℤ}
    (hk : k ∉ sinThreeModeSupp) :
    (QPSobolev.deriv2Op sqrtTwoFreq (sinThreeModeWitness s)).coeff k = 0 := by
  rw [QPSobolev.deriv2Op_coeff, sinThreeModeWitness, QPSobolev.ofFinset_coeff,
    sinThreeModeCoeff_supp k hk, mul_zero]

private lemma inner_deriv2Op_boNonlinear_sinThreeModeWitness {s : ℝ}
    (hs : (2 : ℝ) / 2 + 1 < s) :
    ⟪QPSobolev.toL2 (by linarith : 0 ≤ s - 2)
          (QPSobolev.deriv2Op sqrtTwoFreq (sinThreeModeWitness s)),
        QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs))
          (boNonlinear hs sqrtTwoFreq (sinThreeModeWitness s))⟫_ℝ =
      -(3 / 4 : ℝ) * (Real.sqrt 2 * (1 + Real.sqrt 2)) := by
  let u₀ := sinThreeModeWitness s
  have hs₁ : (2 : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt hs₁
  have hs₂_nn : 0 ≤ s - 2 := by linarith
  apply Complex.ofReal_injective
  rw [← QPSobolev.tsum_coeff_mul_neg_zero]
  have htsum_k :
      (∑' k : Fin 2 → ℤ,
        (QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op sqrtTwoFreq u₀)).coeff k *
          (QPSobolev.toL2 hs₁_nn (boNonlinear hs sqrtTwoFreq u₀)).coeff (-k)) =
      ∑ k ∈ sinThreeModeSupp,
        (QPSobolev.deriv2Op sqrtTwoFreq u₀).coeff k *
          (∑ j ∈ sinThreeModeSupp,
            u₀.coeff j * (QPSobolev.derivOp sqrtTwoFreq u₀).coeff (-k - j)) := by
    rw [tsum_eq_sum (s := sinThreeModeSupp)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [QPSobolev.toL2_coeff, boNonlinear_def, QPSobolev.algebraMul_coeff,
        QPSobolev.castLE_coeff]
      congr 1
      refine tsum_eq_sum fun j hj ↦ ?_
      rw [show u₀.coeff j = 0 from by
        dsimp only [u₀]
        rw [sinThreeModeWitness, QPSobolev.ofFinset_coeff, sinThreeModeCoeff_supp j hj],
        zero_mul]
    · intro k hk
      rw [QPSobolev.toL2_coeff, deriv2Op_sinThreeModeWitness_supp s hk, zero_mul]
  rw [htsum_k]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp_rw [sum_sinThreeModeSupp]
  simp only [QPSobolev.deriv2Op_coeff, derivOp_sinThreeModeWitness, sinThreeModeWitness_coeff,
    u₀, vec2_neg, vec2_sub, freqDot_sqrtTwoFreq_vec2, vec2_eq_iff, Int.cast_one, Int.cast_neg,
    Int.cast_zero]
  norm_num
  calc _ = ((3 / 4 : ℂ) * (Real.sqrt 2 : ℂ) * (1 + Real.sqrt 2)) * Complex.I ^ 2 := by ring
    _ = -((3 / 4 : ℂ) * ((Real.sqrt 2 : ℂ) * (1 + Real.sqrt 2))) := by rw [hI2]; ring

/-- Initial time derivative of $\|u_x\|_{L^2_{qp}}^2$ along any smooth `IsBOSolution` starting from
`sinThreeModeWitness s` ($u_0(x) = \sin x + \sin(\sqrt{2}\, x) + \sin((1 + \sqrt{2})\, x)$)
equals $\frac{3}{2} \sqrt{2}(1 + \sqrt{2}) = \frac{3}{2}(2 + \sqrt{2}) > 0$. -/
theorem hasDerivWithinAt_norm_derivOp_sinThreeModeWitness {s T : ℝ}
    (hs3 : (2 : ℝ) / 2 + 3 < s) (hT : 0 < T) {u : ℝ → QPSobolev 2 s}
    (hu : IsBOSolution (by linarith : (2 : ℝ) / 2 + 1 < s)
      sqrtTwoFreq (sinThreeModeWitness s) T u) :
    HasDerivWithinAt
      (fun τ ↦ ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (by linarith : (2 : ℝ) / 2 < s - 1))
        (QPSobolev.derivOp sqrtTwoFreq (u τ))‖ ^ 2)
      ((3 / 2 : ℝ) * (Real.sqrt 2 * (1 + Real.sqrt 2))) (Set.Icc 0 T) 0 := by
  have hs : (2 : ℝ) / 2 + 1 < s := by linarith
  have hs₁_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt (lt_sub_iff_add_lt.mpr hs)
  have hs₂_nn : 0 ≤ s - 2 := QPSobolev.nonneg_of_div_two_lt (by linarith : (2 : ℝ) / 2 < s - 2)
  have hs₃_nn : 0 ≤ s - 2 - 1 := by linarith
  have hle₂ : s - 2 ≤ s := by linarith
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  let D : QPSobolev 2 (s - 2) →L[ℝ] QPSobolev 2 0 :=
    (QPSobolev.toL2 hs₃_nn).comp (QPSobolev.derivOp sqrtTwoFreq)
  have hv : HasDerivWithinAt (fun τ ↦ QPSobolev.castLE hle₂ (u τ))
      (boVectorField hs sqrtTwoFreq (sinThreeModeWitness s)) (Set.Icc 0 T) 0 := by
    simpa only [hu.init] using hu.hasDerivWithinAt ht0
  have hD := (D.hasFDerivAt.comp_hasDerivWithinAt 0 hv).norm_sq
  have hD0 : D (QPSobolev.castLE hle₂ (u 0)) =
      QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp sqrtTwoFreq (sinThreeModeWitness s)) := by
    rw [hu.init]; ext k; simp [D]
  have hderiv_val :
      2 * ⟪D (QPSobolev.castLE hle₂ (u 0)),
        D (boVectorField hs sqrtTwoFreq (sinThreeModeWitness s))⟫_ℝ =
      (3 / 2 : ℝ) * (Real.sqrt 2 * (1 + Real.sqrt 2)) := by
    rw [hD0]
    have hibp := inner_toL2_derivOp_right (by linarith : 1 ≤ s - 1) (by linarith : 1 ≤ s - 2)
      sqrtTwoFreq (QPSobolev.derivOp sqrtTwoFreq (sinThreeModeWitness s))
      (boVectorField hs sqrtTwoFreq (sinThreeModeWitness s))
    have hd2 : QPSobolev.toL2 (by linarith : 0 ≤ s - 1 - 1)
        (QPSobolev.derivOp sqrtTwoFreq (QPSobolev.derivOp sqrtTwoFreq (sinThreeModeWitness s))) =
        QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op sqrtTwoFreq (sinThreeModeWitness s)) :=
      (toL2_deriv2Op_eq (by linarith : 2 ≤ s) sqrtTwoFreq (sinThreeModeWitness s)).symm
    have hF : QPSobolev.toL2 (by linarith : 0 ≤ s - 2)
        (boVectorField hs sqrtTwoFreq (sinThreeModeWitness s)) =
        QPSobolev.toL2 hs₁_nn (boNonlinear hs sqrtTwoFreq (sinThreeModeWitness s)) +
        QPSobolev.toL2 hs₂_nn (boLinear sqrtTwoFreq (sinThreeModeWitness s)) := by
      rw [boVectorField_def, map_add, QPSobolev.toL2_castLE]
    have hlin0 : ⟪QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op sqrtTwoFreq (sinThreeModeWitness s)),
        QPSobolev.toL2 hs₂_nn (boLinear sqrtTwoFreq (sinThreeModeWitness s))⟫_ℝ = 0 := by
      have hH : QPSobolev.toL2 hs₂_nn (boLinear sqrtTwoFreq (sinThreeModeWitness s)) =
          QPSobolev.hilbertTransform sqrtTwoFreq
            (QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op sqrtTwoFreq (sinThreeModeWitness s))) := by
        ext k; simp [boLinear_def]
      rw [real_inner_comm, hH]
      exact inner_hilbertTransform_self sqrtTwoFreq _
    have hl_match :
        ⟪QPSobolev.toL2 hs₁_nn (QPSobolev.derivOp sqrtTwoFreq (sinThreeModeWitness s)),
          D (boVectorField hs sqrtTwoFreq (sinThreeModeWitness s))⟫_ℝ =
        -⟪QPSobolev.toL2 hs₂_nn (QPSobolev.deriv2Op sqrtTwoFreq (sinThreeModeWitness s)),
          QPSobolev.toL2 hs₂_nn (boVectorField hs sqrtTwoFreq (sinThreeModeWitness s))⟫_ℝ := by
      dsimp only [D, ContinuousLinearMap.comp_apply]
      rw [hibp, hd2]
    rw [hl_match, hF, inner_add_right, hlin0, add_zero,
      inner_deriv2Op_boNonlinear_sinThreeModeWitness hs]
    ring
  convert hD using 1
  · ext τ; congr 2; ext k; simp [D]
  · exact hderiv_val.symm

/-- Strictly negative initial derivative of the printed fourth functional `cqH1Stated`
(`\eqref{CQ4}`, `L1831` & `L1877–1880`) at `t = 0` along any smooth `IsBOSolution` from
`sinThreeModeWitness s`: the derivative equals `-(21 / 4) * (2 + √2) < 0`. -/
theorem hasDerivWithinAt_cqH1Stated_sinThreeModeWitness_neg {s T : ℝ}
    (hs3 : (2 : ℝ) / 2 + 3 < s) (hT : 0 < T) {u : ℝ → QPSobolev 2 s}
    (hu : IsBOSolution (by linarith : (2 : ℝ) / 2 + 1 < s)
      sqrtTwoFreq (sinThreeModeWitness s) T u) :
    HasDerivWithinAt
      (fun τ ↦ cqH1Stated (by linarith : (2 : ℝ) / 2 + 1 < s) sqrtTwoFreq (u τ))
      (-(21 / 4 : ℝ) * (2 + Real.sqrt 2)) (Set.Icc 0 T) 0 := by
  have hs : (2 : ℝ) / 2 + 1 < s := by linarith
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hrep := hasDerivWithinAt_cqH1Repaired_of_isBOSolution hs3 isNonresonant_sqrtTwoFreq hu 0 ht0
  have hkin := (hasDerivWithinAt_norm_derivOp_sinThreeModeWitness hs3 hT hu).const_mul (7 / 2 : ℝ)
  have hsub := hrep.sub hkin
  have hd : 0 - (7 / 2 : ℝ) * ((3 / 2 : ℝ) * (Real.sqrt 2 * (1 + Real.sqrt 2))) =
      -(21 / 4 : ℝ) * (2 + Real.sqrt 2) := by
    have hsq : Real.sqrt 2 * (1 + Real.sqrt 2) = 2 + Real.sqrt 2 := by
      calc Real.sqrt 2 * (1 + Real.sqrt 2)
          = Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
        _ = 2 + Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
    rw [hsq]; ring
  convert hsub using 1
  · ext τ; exact cqH1Stated_eq_sub hs sqrtTwoFreq (u τ)
  · exact hd.symm

/-- Refutation of the printed fourth conservation law `\eqref{CQ4}` (`L1831` & `L1877–1880`):
for every $s > 4$, $T > 0$, and smooth `IsBOSolution` starting at `sinThreeModeWitness s` with
$\alpha = (1, \sqrt{2})$, there exists $t \in (0, T)$ at which
`cqH1Stated hs sqrtTwoFreq (u t) < cqH1Stated hs sqrtTwoFreq (sinThreeModeWitness s)`. -/
theorem cqH1Stated_not_conserved {s T : ℝ} (hs3 : (2 : ℝ) / 2 + 3 < s) (hT : 0 < T)
    {u : ℝ → QPSobolev 2 s}
    (hu : IsBOSolution (by linarith : (2 : ℝ) / 2 + 1 < s)
      sqrtTwoFreq (sinThreeModeWitness s) T u) :
    ∃ t ∈ Set.Ioo 0 T,
      cqH1Stated (by linarith : (2 : ℝ) / 2 + 1 < s) sqrtTwoFreq (u t) <
        cqH1Stated (by linarith : (2 : ℝ) / 2 + 1 < s) sqrtTwoFreq (sinThreeModeWitness s) := by
  have hderiv := hasDerivWithinAt_Ioi_of_Icc ⟨le_rfl, hT⟩
    (hasDerivWithinAt_cqH1Stated_sinThreeModeWitness_neg hs3 hT hu)
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  rw [Set.sdiff_singleton_eq_self (fun h : (0 : ℝ) ∈ Set.Ioi 0 ↦ lt_irrefl 0 h)] at hlim
  have hpos : 0 < (21 / 4 : ℝ) * (2 + Real.sqrt 2) := by positivity
  have hneg : -(21 / 4 : ℝ) * (2 + Real.sqrt 2) < 0 := by linarith
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (fun τ ↦ cqH1Stated (by linarith : (2 : ℝ) / 2 + 1 < s) sqrtTwoFreq (u τ))
        0 t < 0 :=
    hlim.eventually (gt_mem_nhds hneg)
  have hev_Ioo : Set.Ioo 0 T ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hT, fun z hz ↦ ⟨hz.2, hz.1⟩⟩
  obtain ⟨t, ht_neg, ht_Ioo⟩ := ((hev_neg.and hev_Ioo).exists)
  refine ⟨t, ht_Ioo, ?_⟩
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht_Ioo.1, zero_mul, sub_lt_zero, hu.init] at ht_neg
  exact ht_neg

end Papers.arxiv_2412_12457

end
