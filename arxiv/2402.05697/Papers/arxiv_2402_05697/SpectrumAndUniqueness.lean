module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MittagLefflerAndSpectrum

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transformation-Kernel Bounds and Theorem 3.1 Unconditional Uniqueness (Eq. (3.3), Theorem 3.1)

This module completes the Section 2–3 spectral-uniqueness pipeline for V. A. Yurko, *"Global
Solution of the Inverse Spectral Problem for Differential Operators on a Finite Interval with
Complex Weights"* (`arXiv:2402.05697v1`), re-exporting Eqs. (2.8)–(2.10), Erratum 4, and the
complete two-branch eigenvalue enumeration, and proving Eq. (3.3) and **Theorem 3.1**:

* `mapP_offSpectrum_bounds_left`, `mapP_offSpectrum_bounds_right`:
  unconditional Eq. (3.3) estimates $|\mathcal{P}_0(x, \rho^2)| \le C / |\rho|$ and
  $|\mathcal{P}_1(x, \rho^2) - 1| \le C / |\rho|$ on $G_\delta \cap \tilde G_\delta$ across
  $[0, b]$ and $[b, T]$.
* `weylM_eq_of_spectralDataEq`, `weylM_eq_iff_spectralDataEq`,
  `spectralDataEq_of_simple_weylRes_eq`: unconditional equivalence
  $M(\lambda) \equiv \tilde M(\lambda) \iff W = \tilde W$ between the Weyl function and the
  spectral data (general multiplicities and simple-zero specialization).
* `uniqueness_of_weylM`, `uniqueness_of_spectralData`, `uniqueness_of_simple_spectralData`:
  **Theorem 3.1**, proving that either $M \equiv \tilde M$ or $W = \tilde W$ uniquely determines
  $b, a_1, a_2, d_1, h, H, d_2$, the piecewise weight $r(x)$, and the potential $q(x)$ a.e. on
  $(0, T)$ and $[0, T]$.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 237–268
  (Eqs. (2.8)–(2.10), re-exported via `MittagLefflerAndSpectrum.lean`, `EigenfunctionBounds.lean`,
  and `WeylSequenceAsymptotics.lean`).
* `main.tex` (`arXiv:2402.05697v1`), lines 290–339 (Inverse
  Problem 3.1, Theorem 3.1, and Eq. (3.3)).

## Formalization notes

None in this module; see `WeylSequenceAsymptotics.lean` for Erratum 4 (the omitted constant factor
$\exp(2 i C_2 a_1 l_1)$ in Eq. (2.9) for $M_{k2}$).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set Topology

namespace Papers.arxiv_2402_05697

private lemma exists_sq_eq_complex_local (z : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

/-! ### Part 1: Eq. (3.3) Off-Spectrum Transformation-Kernel Bounds -/

/-- **Eq. (3.3) on `[0, b]`**: for two regular operators `L, Ltilde` sharing `(T, b, a₁, a₂, d₁)`
and any `δ > 0`, `‖𝒫₀(x, ρ²)‖ ≤ C / ‖ρ‖` and `‖𝒫₁(x, ρ²) - 1‖ ≤ C / ‖ρ‖` on
`offSpectrumGDelta L δ ∩ offSpectrumGDelta Ltilde δ` for `ρ₀ ≤ ‖ρ‖`. -/
theorem mapP_offSpectrum_bounds_left (L Ltilde : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b)
    (ha₁ : L.a₁ = Ltilde.a₁) (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ),
      ∀ ρ ∈ offSpectrumGDelta L δ ∩ offSpectrumGDelta Ltilde δ, ρ₀ ≤ ‖ρ‖ →
        ∀ x ∈ Icc 0 L.b,
          ‖mapP0Left L Ltilde (ρ ^ 2) x‖ ≤ C / ‖ρ‖ ∧
          ‖mapP1Left L Ltilde (ρ ^ 2) x - 1‖ ≤ C / ‖ρ‖ := by
  obtain ⟨ρ₀, hρ₀, C, hC, hbd⟩ := phi_psiDeriv_sub_psi_phiDeriv_left_asymptotics L Ltilde
    (canonicalBirkhoffSectorFSS L) (canonicalBirkhoffSectorFSS Ltilde) hT hb ha₁ ha₂ hd₁ hδ
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ hρ hρ_norm x hx ↦ ?_⟩
  simpa only [mapP0Left_apply, mapP1Left_apply] using hbd ρ hρ hρ_norm x hx

/-- **Eq. (3.3) on `[b, T]`**: for two regular operators `L, Ltilde` sharing `(T, b, a₁, a₂, d₁)`
and any `δ > 0`, `‖𝒫₀(x, ρ²)‖ ≤ C / ‖ρ‖` and `‖𝒫₁(x, ρ²) - 1‖ ≤ C / ‖ρ‖` on
`offSpectrumGDelta L δ ∩ offSpectrumGDelta Ltilde δ` for `ρ₀ ≤ ‖ρ‖`. -/
theorem mapP_offSpectrum_bounds_right (L Ltilde : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b)
    (ha₁ : L.a₁ = Ltilde.a₁) (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ),
      ∀ ρ ∈ offSpectrumGDelta L δ ∩ offSpectrumGDelta Ltilde δ, ρ₀ ≤ ‖ρ‖ →
        ∀ x ∈ Icc L.b L.T,
          ‖mapP0Right L Ltilde (ρ ^ 2) x‖ ≤ C / ‖ρ‖ ∧
          ‖mapP1Right L Ltilde (ρ ^ 2) x - 1‖ ≤ C / ‖ρ‖ := by
  obtain ⟨ρ₀, hρ₀, C, hC, hbd⟩ := phi_psiDeriv_sub_psi_phiDeriv_right_asymptotics L Ltilde
    (canonicalBirkhoffSectorFSS L) (canonicalBirkhoffSectorFSS Ltilde) hT hb ha₁ ha₂ hd₁ hδ
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ hρ hρ_norm x hx ↦ ?_⟩
  simpa only [mapP0Right_apply, mapP1Right_apply] using hbd ρ hρ hρ_norm x hx

/-! ### Part 2: Unconditional Equivalence `M ≡ M̃ ↔ W = W̃` (`main.tex`, lines 294–295) -/

/-- Direction `W = W̃ ⇒ M ≡ M̃` for arbitrary regular operators `L, Ltilde`. -/
theorem weylM_eq_of_spectralDataEq (L Ltilde : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hW : SpectralDataEq L Ltilde) :
    ∀ lam : ℂ, L.charDelta lam ≠ 0 → L.weylM lam = Ltilde.weylM lam := by
  let F := canonicalBirkhoffSectorFSS L
  let Ftilde := canonicalBirkhoffSectorFSS Ltilde
  obtain ⟨δ, hδ, r, hr_mono, hr_tend, hr0, hr_mem⟩ :=
    exists_joint_offSpectrum_circle_seq L Ltilde F Ftilde
  obtain ⟨ρ₁, _, C₁, hC₁, hM₁⟩ := weylM_upper_bound_on_offSpectrumGDelta L F hδ
  obtain ⟨ρ₂, _, C₂, hC₂, hM₂⟩ := weylM_upper_bound_on_offSpectrumGDelta Ltilde Ftilde hδ
  obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.mp hr_tend (max ρ₁ ρ₂)
  let R : ℕ → ℝ := fun n ↦ (r (n + n₀)) ^ 2
  let B : ℕ → ℝ := fun n ↦ (C₁ + C₂) / r (n + n₀)
  have hR_tend : Tendsto R atTop atTop := by
    have hr_shift : Tendsto (fun n : ℕ ↦ r (n + n₀)) atTop atTop :=
      hr_tend.comp (tendsto_add_atTop_nat n₀)
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := by
      simpa only [sq, id_eq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
    exact hsq.comp hr_shift
  have hB_tend : Tendsto B atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hr_tend.comp (tendsto_add_atTop_nat n₀))
  have hR_sph : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
      L.charDelta z ≠ 0 ∧ Ltilde.charDelta z ≠ 0 := by
    intro n z hz
    obtain ⟨ρ, hρ_sq⟩ := exists_sq_eq_complex_local z
    have hr_nn : 0 ≤ r (n + n₀) := le_trans (by linarith) (hr_mono.monotone (Nat.zero_le _))
    have hρ_norm : ‖ρ‖ = r (n + n₀) := by
      have h1 : ‖ρ‖ ^ 2 = (r (n + n₀)) ^ 2 := by
        rw [← norm_pow, hρ_sq]; simpa [R, Metric.mem_sphere, dist_zero_right] using hz
      nlinarith [norm_nonneg ρ]
    obtain ⟨h1, h2⟩ := hr_mem (n + n₀) ρ hρ_norm
    rw [← hρ_sq]
    exact ⟨charDelta_ne_zero_of_mem_offSpectrumGDelta hδ h1,
      charDelta_ne_zero_of_mem_offSpectrumGDelta hδ h2⟩
  have hbound : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
      ‖L.weylM z‖ + ‖Ltilde.weylM z‖ ≤ B n := by
    intro n z hz
    obtain ⟨ρ, hρ_sq⟩ := exists_sq_eq_complex_local z
    have hr_nn : 0 ≤ r (n + n₀) := le_trans (by linarith) (hr_mono.monotone (Nat.zero_le _))
    have hρ_norm : ‖ρ‖ = r (n + n₀) := by
      have h1 : ‖ρ‖ ^ 2 = (r (n + n₀)) ^ 2 := by
        rw [← norm_pow, hρ_sq]; simpa [R, Metric.mem_sphere, dist_zero_right] using hz
      nlinarith [norm_nonneg ρ]
    obtain ⟨h1, h2⟩ := hr_mem (n + n₀) ρ hρ_norm
    have hρ_ge : max ρ₁ ρ₂ ≤ ‖ρ‖ := by rw [hρ_norm]; exact hn₀ (n + n₀) (Nat.le_add_left n₀ n)
    have b1 := hM₁ ρ h1 ((le_max_left _ _).trans hρ_ge)
    have b2 := hM₂ ρ h2 ((le_max_right _ _).trans hρ_ge)
    rw [hρ_norm] at b1 b2
    rw [← hρ_sq]
    calc
      ‖L.weylM (ρ ^ 2)‖ + ‖Ltilde.weylM (ρ ^ 2)‖ ≤ C₁ / r (n + n₀) + C₂ / r (n + n₀) :=
        add_le_add b1 b2
      _ = B n := by dsimp only [B]; ring
  exact weylM_eq_of_spectralDataEq_of_circles hW hR_tend hB_tend hR_sph hbound

/-- Full equivalence `M ≡ M̃ ↔ W = W̃` for regular operators (`main.tex`, lines 294–295). -/
theorem weylM_eq_iff_spectralDataEq (L Ltilde : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] :
    (∀ lam : ℂ, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 →
      L.weylM lam = Ltilde.weylM lam) ↔ SpectralDataEq L Ltilde := by
  constructor
  · intro hM
    have hne1 : ∃ z, L.charDelta z ≠ 0 := by
      obtain ⟨δ, hδ, r, _, _, hr0, hr_mem⟩ :=
        exists_offSpectrum_circle_seq L (canonicalBirkhoffSectorFSS L)
      have hρ : ((r 0 : ℝ) : ℂ) ∈ offSpectrumGDelta L δ :=
        hr_mem 0 ((r 0 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)])
      exact ⟨((r 0 : ℝ) : ℂ) ^ 2, charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hρ⟩
    have hne2 : ∃ z, Ltilde.charDelta z ≠ 0 := by
      obtain ⟨δ, hδ, r, _, _, hr0, hr_mem⟩ :=
        exists_offSpectrum_circle_seq Ltilde (canonicalBirkhoffSectorFSS Ltilde)
      have hρ : ((r 0 : ℝ) : ℂ) ∈ offSpectrumGDelta Ltilde δ :=
        hr_mem 0 ((r 0 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)])
      exact ⟨((r 0 : ℝ) : ℂ) ^ 2, charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hρ⟩
    exact spectralDataEq_of_weylM_eq hne1 hne2 hM
  · intro hW lam hΔ _
    exact weylM_eq_of_spectralDataEq L Ltilde hW lam hΔ

/-- Simple-zero bridge: equality of zero sets and simple Weyl residues `weylRes` implies
`SpectralDataEq`. -/
theorem spectralDataEq_of_simple_weylRes_eq {L Ltilde : JumpSturmLiouville}
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (hzero : ∀ z : ℂ, L.charDelta z = 0 ↔ Ltilde.charDelta z = 0)
    (hres : ∀ z : ℂ, L.charDelta z = 0 → weylRes L z = weylRes Ltilde z) :
    SpectralDataEq L Ltilde := by
  intro z₀
  refine ⟨hzero z₀, ?_⟩
  by_cases hΔ : L.charDelta z₀ = 0
  · have hΔt : Ltilde.charDelta z₀ = 0 := (hzero z₀).mp hΔ
    set P := meromPrincipalPoly L.charDeltaZero L.charDelta z₀
    set Ptilde := meromPrincipalPoly Ltilde.charDeltaZero Ltilde.charDelta z₀
    have hP0 : P.coeff 0 = 0 := coeff_zero_meromPrincipalPoly L.charDeltaZero L.charDelta z₀
    have hPt0 : Ptilde.coeff 0 = 0 :=
      coeff_zero_meromPrincipalPoly Ltilde.charDeltaZero Ltilde.charDelta z₀
    apply Polynomial.funext
    intro w
    by_cases hw : w = 0
    · subst hw
      rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, hP0, hPt0]
    · have h1 := simple_pole_principalPart L.differentiable_charDeltaZero
        L.differentiable_charDelta hΔ (hsimple z₀ hΔ) (z₀ + w⁻¹)
      have h2 := simple_pole_principalPart Ltilde.differentiable_charDeltaZero
        Ltilde.differentiable_charDelta hΔt (hsimple_tilde z₀ hΔt) (z₀ + w⁻¹)
      have harg : (z₀ + w⁻¹ - z₀)⁻¹ = w := by simp
      rw [harg] at h1 h2
      have hres_eq : weylRes L z₀ = weylRes Ltilde z₀ := hres z₀ hΔ
      rw [weylRes_apply, weylRes_apply] at hres_eq
      dsimp only [P, Ptilde]
      rw [h1, h2, hres_eq]
  · have hΔt : Ltilde.charDelta z₀ ≠ 0 := fun h ↦ hΔ ((hzero z₀).mpr h)
    rw [meromPrincipalPoly_weylM_eq_zero_of_charDelta_ne_zero hΔ,
      meromPrincipalPoly_weylM_eq_zero_of_charDelta_ne_zero hΔt]

/-! ### Part 3: **Theorem 3.1** — Unconditional Uniqueness of the Operator `L` -/

/-- **Theorem 3.1 (Uniqueness from the Weyl Function `M`, `main.tex`, lines 306–339)**:
if two regular Sturm–Liouville jump operators `L, Ltilde` on `(0, T)` have identical Weyl
functions `L.weylM lam = Ltilde.weylM lam` away from their spectra, then all parameters and
coefficients coincide: `b = b̃`, `a₁ = ã₁`, `a₂ = ã₂`, `d₁ = d̃₁`, `h = h̃`, `H = H̃`, `d₂ = d̃₂`,
`r = r̃`, and `q = q̃` a.e. on `(0, T)` and `[0, T]`. -/
theorem uniqueness_of_weylM (L Ltilde : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T)
    (hM : ∀ lam : ℂ, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 →
      L.weylM lam = Ltilde.weylM lam) :
    L.b = Ltilde.b ∧ L.a₁ = Ltilde.a₁ ∧ L.a₂ = Ltilde.a₂ ∧ L.d₁ = Ltilde.d₁ ∧
      L.h = Ltilde.h ∧ L.H = Ltilde.H ∧ L.d₂ = Ltilde.d₂ ∧
      L.weightR = Ltilde.weightR ∧
      L.q =ᵐ[volume.restrict (Ioo 0 L.T)] Ltilde.q ∧
      L.q =ᵐ[volume.restrict (Icc 0 L.T)] Ltilde.q := by
  let F := canonicalBirkhoffSectorFSS L
  let Ftilde := canonicalBirkhoffSectorFSS Ltilde
  have ha₁ : L.a₁ = Ltilde.a₁ := eq_a1_of_weylM_eq L Ltilde F Ftilde hM
  have hW : SpectralDataEq L Ltilde := (weylM_eq_iff_spectralDataEq L Ltilde).mp hM
  obtain ⟨hb, ha₂, hd₁⟩ :=
    eq_b_a2_d1_of_zeroSet_eq L Ltilde F Ftilde hT ha₁ (fun z ↦ (hW z).1)
  obtain ⟨δ, hδ, r, hr_mono, hr_tend, hr0, hr_mem⟩ :=
    exists_joint_offSpectrum_circle_seq L Ltilde F Ftilde
  obtain ⟨ρL, _, CL, hCL, hbdL⟩ :=
    mapP_offSpectrum_bounds_left L Ltilde hT hb ha₁ ha₂ hd₁ hδ
  obtain ⟨ρR, _, CR, hCR, hbdR⟩ :=
    mapP_offSpectrum_bounds_right L Ltilde hT hb ha₁ ha₂ hd₁ hδ
  obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.mp hr_tend (max ρL ρR)
  let R : ℕ → ℝ := fun n ↦ (r (n + n₀)) ^ 2
  have hR_tend : Tendsto R atTop atTop := by
    have hr_shift : Tendsto (fun n : ℕ ↦ r (n + n₀)) atTop atTop :=
      hr_tend.comp (tendsto_add_atTop_nat n₀)
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := by
      simpa only [sq, id_eq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
    exact hsq.comp hr_shift
  have hR_sph : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
      L.charDelta z ≠ 0 ∧ Ltilde.charDelta z ≠ 0 := by
    intro n z hz
    obtain ⟨ρ, hρ_sq⟩ := exists_sq_eq_complex_local z
    have hr_nn : 0 ≤ r (n + n₀) := le_trans (by linarith) (hr_mono.monotone (Nat.zero_le _))
    have hρ_norm : ‖ρ‖ = r (n + n₀) := by
      have h1 : ‖ρ‖ ^ 2 = (r (n + n₀)) ^ 2 := by
        rw [← norm_pow, hρ_sq]; simpa [R, Metric.mem_sphere, dist_zero_right] using hz
      nlinarith [norm_nonneg ρ]
    obtain ⟨h1, h2⟩ := hr_mem (n + n₀) ρ hρ_norm
    rw [← hρ_sq]
    exact ⟨charDelta_ne_zero_of_mem_offSpectrumGDelta hδ h1,
      charDelta_ne_zero_of_mem_offSpectrumGDelta hδ h2⟩
  have hP_left : ∀ x ∈ Icc 0 L.b, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
        ‖mapP0Left L Ltilde z x‖ ≤ B n ∧ ‖mapP1Left L Ltilde z x - 1‖ ≤ B n := by
    intro x hx
    refine ⟨fun n ↦ CL / r (n + n₀),
      tendsto_const_nhds.div_atTop (hr_tend.comp (tendsto_add_atTop_nat n₀)), fun n z hz ↦ ?_⟩
    obtain ⟨ρ, hρ_sq⟩ := exists_sq_eq_complex_local z
    have hr_nn : 0 ≤ r (n + n₀) := le_trans (by linarith) (hr_mono.monotone (Nat.zero_le _))
    have hρ_norm : ‖ρ‖ = r (n + n₀) := by
      have h1 : ‖ρ‖ ^ 2 = (r (n + n₀)) ^ 2 := by
        rw [← norm_pow, hρ_sq]; simpa [R, Metric.mem_sphere, dist_zero_right] using hz
      nlinarith [norm_nonneg ρ]
    have hρ_ge : ρL ≤ ‖ρ‖ := by
      rw [hρ_norm]; exact (le_max_left _ _).trans (hn₀ (n + n₀) (Nat.le_add_left n₀ n))
    dsimp only
    rw [← hρ_sq, ← hρ_norm]
    exact hbdL ρ (hr_mem (n + n₀) ρ hρ_norm) hρ_ge x hx
  have hP_right : ∀ x ∈ Icc L.b L.T, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
        ‖mapP0Right L Ltilde z x‖ ≤ B n ∧ ‖mapP1Right L Ltilde z x - 1‖ ≤ B n := by
    intro x hx
    refine ⟨fun n ↦ CR / r (n + n₀),
      tendsto_const_nhds.div_atTop (hr_tend.comp (tendsto_add_atTop_nat n₀)), fun n z hz ↦ ?_⟩
    obtain ⟨ρ, hρ_sq⟩ := exists_sq_eq_complex_local z
    have hr_nn : 0 ≤ r (n + n₀) := le_trans (by linarith) (hr_mono.monotone (Nat.zero_le _))
    have hρ_norm : ‖ρ‖ = r (n + n₀) := by
      have h1 : ‖ρ‖ ^ 2 = (r (n + n₀)) ^ 2 := by
        rw [← norm_pow, hρ_sq]; simpa [R, Metric.mem_sphere, dist_zero_right] using hz
      nlinarith [norm_nonneg ρ]
    have hρ_ge : ρR ≤ ‖ρ‖ := by
      rw [hρ_norm]; exact (le_max_right _ _).trans (hn₀ (n + n₀) (Nat.le_add_left n₀ n))
    dsimp only
    rw [← hρ_sq, ← hρ_norm]
    exact hbdR ρ (hr_mem (n + n₀) ρ hρ_norm) hρ_ge x hx
  obtain ⟨hh, hd₂, hH, _, _, hq_Ioo⟩ :=
    operator_eq_of_weylM_eq_of_mapP_tendsto_zero_circles hT hb ha₁ ha₂ hd₁ hM
      hR_tend hR_sph hP_left hP_right
  have hweightR : L.weightR = Ltilde.weightR := by
    ext x
    rw [L.weightR_def, Ltilde.weightR_def, hb, ha₁, ha₂]
  have hq_Icc : L.q =ᵐ[volume.restrict (Icc 0 L.T)] Ltilde.q := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ⟨hb, ha₁, ha₂, hd₁, hh, hH, hd₂, hweightR, hq_Ioo, hq_Icc⟩

/-- **Theorem 3.1 (Uniqueness from the Spectral Data `W`, `main.tex`, lines 306–339)**:
if two regular Sturm–Liouville jump operators `L, Ltilde` on `(0, T)` share the same spectral data
`SpectralDataEq L Ltilde` (eigenvalues and principal parts of `M`), then all parameters and
coefficients coincide: `b = b̃`, `a₁ = ã₁`, `a₂ = ã₂`, `d₁ = d̃₁`, `h = h̃`, `H = H̃`, `d₂ = d̃₂`,
`r = r̃`, and `q = q̃` a.e. on `(0, T)` and `[0, T]`. -/
theorem uniqueness_of_spectralData (L Ltilde : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hW : SpectralDataEq L Ltilde) :
    L.b = Ltilde.b ∧ L.a₁ = Ltilde.a₁ ∧ L.a₂ = Ltilde.a₂ ∧ L.d₁ = Ltilde.d₁ ∧
      L.h = Ltilde.h ∧ L.H = Ltilde.H ∧ L.d₂ = Ltilde.d₂ ∧
      L.weightR = Ltilde.weightR ∧
      L.q =ᵐ[volume.restrict (Ioo 0 L.T)] Ltilde.q ∧
      L.q =ᵐ[volume.restrict (Icc 0 L.T)] Ltilde.q :=
  uniqueness_of_weylM L Ltilde hT ((weylM_eq_iff_spectralDataEq L Ltilde).mpr hW)

/-- **Theorem 3.1 (Simple-Spectrum Uniqueness from `{λ_k, M_k}`)**:
specialization of `uniqueness_of_spectralData` when all eigenvalues of both operators are simple
and share identical simple Weyl residues `weylRes`. -/
theorem uniqueness_of_simple_spectralData (L Ltilde : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (hzero : ∀ z : ℂ, L.charDelta z = 0 ↔ Ltilde.charDelta z = 0)
    (hres : ∀ z : ℂ, L.charDelta z = 0 → weylRes L z = weylRes Ltilde z) :
    L.b = Ltilde.b ∧ L.a₁ = Ltilde.a₁ ∧ L.a₂ = Ltilde.a₂ ∧ L.d₁ = Ltilde.d₁ ∧
      L.h = Ltilde.h ∧ L.H = Ltilde.H ∧ L.d₂ = Ltilde.d₂ ∧
      L.weightR = Ltilde.weightR ∧
      L.q =ᵐ[volume.restrict (Ioo 0 L.T)] Ltilde.q ∧
      L.q =ᵐ[volume.restrict (Icc 0 L.T)] Ltilde.q :=
  uniqueness_of_spectralData L Ltilde hT
    (spectralDataEq_of_simple_weylRes_eq hsimple hsimple_tilde hzero hres)

end Papers.arxiv_2402_05697
