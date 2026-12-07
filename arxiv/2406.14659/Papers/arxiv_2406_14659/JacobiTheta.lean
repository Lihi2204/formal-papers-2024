module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2406_14659.EisensteinImagAxis
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Papers.arxiv_2406_14659.DiskPowerSeries
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo

/-!
# Jacobi Thetanull Functions `Θ₂, Θ₃, Θ₄` and Fourth Powers `H₂, H₃, H₄` on `ℍ`

This module defines Jacobi's thetanull functions `Θ₂, Θ₃, Θ₄` and their fourth powers
`H₂ = Θ₂⁴`, `H₃ = Θ₃⁴`, `H₄ = Θ₄⁴` on `ℍ`, proves their holomorphy, Dedekind `η`-quotient and
Siegel-function representations, nonvanishing on `ℍ`, Jacobi's identity `H₃ = H₂ + H₄`, the
discriminant formula `Δ = (1/256)(H₂ H₃ H₄)²`, and the weight-`2` transformation laws under `T`
and `S` together with their imaginary-axis `S`-inversions.

## Main declarations

- `theta2`, `theta3`, `theta4`, `H2`, `H3`, `H4`, `mdifferentiable_theta2`,
  `mdifferentiable_theta3`, `mdifferentiable_theta4`, `mdifferentiable_H2`,
  `mdifferentiable_H3`, `mdifferentiable_H4`: definitions, series, and holomorphy on `ℍ`.
- `theta2_eq_eta`, `theta3_eq_eta`, `theta4_eq_eta`, `H2_eq_siegelFunction_mul_eta`,
  `H3_eq_neg_siegelFunction_mul_eta`, `H4_eq_siegelFunction_mul_eta`, `H2_ne_zero`,
  `H3_ne_zero`, `H4_ne_zero`: `η`-product and Siegel-function formulas and nonvanishing.
- `jacobi_theta_fourth_identity`, `discriminant_eq_H2_H3_H4`, `discriminant_eq_H2_H4`,
  `H2_slash_T`, `H3_slash_T`, `H4_slash_T`, `H2_slash_S`, `H3_slash_S`, `H4_slash_S`,
  `H2_imagAxis_inv`, `H3_imagAxis_inv`, `H4_imagAxis_inv`: Jacobi identity, discriminant formula,
  and `SL₂(ℤ)` generator transformations.

## Source correspondence

- Adapted from `arXiv:2406.14659`, Section 2.2 (Eqs. (20), (21), and (24)).
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

/-! ### 3. Jacobi Thetanull Functions and Modular Identities -/

section JacobiTheta

/-- Jacobi's thetanull function `Θ₂(z) = ∑_{n ∈ ℤ} exp (π i (n + 1/2)² z)` on `ℍ`. -/
@[nolint defsWithUnderscore]
noncomputable def theta2 (z : ℍ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * z / 4) * jacobiTheta₂ (z / 2) z

theorem theta2_def (z : ℍ) :
    theta2 z = Complex.exp (Real.pi * Complex.I * z / 4) * jacobiTheta₂ (z / 2) z := by rfl

/-- Jacobi's thetanull function `Θ₃(z) = ∑_{n ∈ ℤ} exp (π i n² z)` on `ℍ`. -/
@[nolint defsWithUnderscore]
noncomputable def theta3 (z : ℍ) : ℂ :=
  jacobiTheta₂ 0 z

theorem theta3_def (z : ℍ) : theta3 z = jacobiTheta₂ 0 z := by rfl

/-- Jacobi's thetanull function `Θ₄(z) = ∑_{n ∈ ℤ} (-1)^n exp (π i n² z)` on `ℍ`. -/
@[nolint defsWithUnderscore]
noncomputable def theta4 (z : ℍ) : ℂ :=
  jacobiTheta₂ (1 / 2) z

theorem theta4_def (z : ℍ) : theta4 z = jacobiTheta₂ (1 / 2) z := by rfl

/-- Fourth power `H₂ = Θ₂⁴` on `ℍ`. -/
@[nolint defsWithUnderscore]
noncomputable def H2 (z : ℍ) : ℂ := theta2 z ^ 4

theorem H2_def (z : ℍ) : H2 z = theta2 z ^ 4 := by rfl

/-- Fourth power `H₃ = Θ₃⁴` on `ℍ`. -/
@[nolint defsWithUnderscore]
noncomputable def H3 (z : ℍ) : ℂ := theta3 z ^ 4

theorem H3_def (z : ℍ) : H3 z = theta3 z ^ 4 := by rfl

/-- Fourth power `H₄ = Θ₄⁴` on `ℍ`. -/
@[nolint defsWithUnderscore]
noncomputable def H4 (z : ℍ) : ℂ := theta4 z ^ 4

theorem H4_def (z : ℍ) : H4 z = theta4 z ^ 4 := by rfl

/-- Bilateral series expansion of `Θ₂(z)`. -/
theorem theta2_eq_tsum (z : ℍ) :
    theta2 z = ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * z) := by
  rw [theta2_def, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; ring

/-- Bridge `Θ₃(z) = jacobiTheta z` on `ℍ`. -/
theorem theta3_eq_jacobiTheta (z : ℍ) : theta3 z = jacobiTheta z :=
  (jacobiTheta_eq_jacobiTheta₂ (z : ℂ)).symm

/-- Bilateral series expansion of `Θ₃(z)`. -/
theorem theta3_eq_tsum (z : ℍ) :
    theta3 z = ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z) := by
  rw [theta3_eq_jacobiTheta, jacobiTheta]

/-- Bilateral series expansion of `Θ₄(z)`. -/
theorem theta4_eq_tsum (z : ℍ) :
    theta4 z = ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z) := by
  rw [theta4_def, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, show 2 * (Real.pi : ℂ) * Complex.I * n * (1 / 2) +
      Real.pi * Complex.I * n ^ 2 * z =
      n * (Real.pi * Complex.I) + Real.pi * Complex.I * n ^ 2 * z by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Bridge `Θ₄(z) = jacobiTheta (z + 1)` on `ℍ`. -/
theorem theta4_eq_jacobiTheta_add_one (z : ℍ) : theta4 z = jacobiTheta (z + 1) := by
  rw [theta4_eq_tsum, jacobiTheta]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : (n : ℂ) * ((n : ℂ) - 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  have hexp : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * ((z : ℂ) + 1) =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (z : ℂ) := by
    linear_combination ((Real.pi : ℂ) * Complex.I) * hm'
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Holomorphy of `Θ₂` on `ℍ`. -/
theorem mdifferentiable_theta2 : MDiff theta2 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have h1 : DifferentiableAt ℂ (fun τ : ℂ ↦ Complex.exp (Real.pi * Complex.I * τ / 4)) w :=
    by fun_prop
  have h2 : DifferentiableAt ℂ (fun τ : ℂ ↦ jacobiTheta₂ (τ / 2) τ) w :=
    DifferentiableAt.comp (f := fun τ : ℂ ↦ (τ / 2, τ)) w
      (hasFDerivAt_jacobiTheta₂ (w / 2) hw).differentiableAt (by fun_prop)
  have hEq : (fun τ : ℂ ↦ theta2 (ofComplex τ)) =ᶠ[𝓝 w]
      fun τ : ℂ ↦ Complex.exp (Real.pi * Complex.I * τ / 4) * jacobiTheta₂ (τ / 2) τ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with τ hτ
    simp [theta2_def, ofComplex_apply_of_im_pos hτ]
  exact (h1.mul h2).congr_of_eventuallyEq hEq |>.differentiableWithinAt

/-- Holomorphy of `Θ₃` on `ℍ`. -/
theorem mdifferentiable_theta3 : MDiff theta3 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have hEq : (fun τ : ℂ ↦ theta3 (ofComplex τ)) =ᶠ[𝓝 w] fun τ : ℂ ↦ jacobiTheta₂ 0 τ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with τ hτ
    simp [theta3_def, ofComplex_apply_of_im_pos hτ]
  exact (differentiableAt_jacobiTheta₂_snd 0 hw).congr_of_eventuallyEq hEq
    |>.differentiableWithinAt

/-- Holomorphy of `Θ₄` on `ℍ`. -/
theorem mdifferentiable_theta4 : MDiff theta4 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have hEq : (fun τ : ℂ ↦ theta4 (ofComplex τ)) =ᶠ[𝓝 w]
      fun τ : ℂ ↦ jacobiTheta₂ (1 / 2) τ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with τ hτ
    simp [theta4_def, ofComplex_apply_of_im_pos hτ]
  exact (differentiableAt_jacobiTheta₂_snd (1 / 2) hw).congr_of_eventuallyEq hEq
    |>.differentiableWithinAt

/-- Holomorphy of `H₂ = Θ₂⁴` on `ℍ`. -/
theorem mdifferentiable_H2 : MDiff H2 := mdifferentiable_theta2.pow 4

/-- Holomorphy of `H₃ = Θ₃⁴` on `ℍ`. -/
theorem mdifferentiable_H3 : MDiff H3 := mdifferentiable_theta3.pow 4

/-- Holomorphy of `H₄ = Θ₄⁴` on `ℍ`. -/
theorem mdifferentiable_H4 : MDiff H4 := mdifferentiable_theta4.pow 4

/-- Rewriting `exp(π i n² z)` as `exp(π i z)^{|n|²}`. -/
theorem cexp_pi_I_natAbs_sq (z : ℍ) (n : ℤ) :
    Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z) =
      Complex.exp (Real.pi * Complex.I * z) ^ n.natAbs ^ 2 := by
  rw [← Complex.exp_nat_mul]
  congr 1
  have hn : ((n.natAbs : ℤ) ^ 2 : ℤ) = n ^ 2 := Int.natAbs_sq n
  have hnc : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    calc ((n.natAbs ^ 2 : ℕ) : ℂ) = (((n.natAbs : ℤ) ^ 2 : ℤ) : ℂ) := by norm_cast
      _ = ((n ^ 2 : ℤ) : ℂ) := by rw [hn]
      _ = (n : ℂ) ^ 2 := by push_cast; rfl
  rw [hnc]; ring

/-- Parity identity `(-1)^n = (-1)^{|n|²}` for `n : ℤ`. -/
theorem neg_one_zpow_eq_natAbs_sq (n : ℤ) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n.natAbs ^ 2) := by
  have hpar : (-1 : ℂ) ^ (n.natAbs ^ 2) = (-1 : ℂ) ^ n.natAbs := by
    rcases Nat.even_or_odd n.natAbs with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, (show Even ((m + m) ^ 2) from ⟨2 * m ^ 2, by ring⟩).neg_one_pow,
        (show Even (m + m) from ⟨m, rfl⟩).neg_one_pow]
    · rw [hm, (show Odd ((2 * m + 1) ^ 2) from ⟨2 * m ^ 2 + 2 * m, by ring⟩).neg_one_pow,
        (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow]
  rw [hpar]
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    exact zpow_natCast (-1 : ℂ) n.natAbs
  · conv_lhs => rw [h]
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma diskSummable_rescale_ramanujanPhi (a : ℂ) (ha : ‖a‖ ≤ 1) :
    DiskSummable (PowerSeries.rescale a (PowerSeries.ramanujanPhi ℂ)) := by
  refine diskSummable_of_isBigO_pow (l := 0) (IsBigO.of_bound 2 (Eventually.of_forall fun n ↦ ?_))
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi, pow_zero, norm_one, mul_one,
    norm_mul, norm_pow]
  have ha_pow : ‖a‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg a) ha
  split_ifs
  · simpa using ha_pow.trans (by norm_num)
  · calc ‖a‖ ^ n * ‖(2 : ℂ)‖ ≤ 1 * 2 := by
          gcongr; norm_num
      _ = 2 := one_mul 2
  · simp

private lemma evalPS_rescale_ramanujanPhi (a s : ℂ) (ha : ‖a‖ ≤ 1) (hs : ‖s‖ < 1) :
    evalPS (PowerSeries.rescale a (PowerSeries.ramanujanPhi ℂ)) s =
      ∑' n : ℤ, a ^ (n.natAbs ^ 2) * s ^ (n.natAbs ^ 2) := by
  have has : ‖a * s‖ < 1 := by
    rw [norm_mul]
    calc ‖a‖ * ‖s‖ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg s)
      _ < 1 := by simpa using hs
  let g : ℕ → ℂ := fun n ↦ PowerSeries.coeff n (PowerSeries.ramanujanPhi ℂ) * (a * s) ^ n
  have hg_sum : Summable g := by
    have hds := (diskSummable_def _).mp (diskSummable_rescale_ramanujanPhi 1 (by simp)) (a * s) has
    simpa [g] using hds.of_norm
  have heval : evalPS (PowerSeries.rescale a (PowerSeries.ramanujanPhi ℂ)) s =
      1 + ∑' n : ℕ+, g n := by
    rw [evalPS_def, show (fun n : ℕ ↦ PowerSeries.coeff n
        (PowerSeries.rescale a (PowerSeries.ramanujanPhi ℂ)) * s ^ n) = g by
      ext n; simp only [g, PowerSeries.coeff_rescale, mul_pow]; ring]
    rw [hg_sum.tsum_eq_zero_add, show g 0 = 1 by simp [g], ← tsum_pnat_eq_tsum_succ]
  let sqMap : ℕ+ → ℕ+ := fun k ↦ ⟨(k : ℕ) ^ 2, sq_pos_of_pos k.pos⟩
  have hsq_inj : Function.Injective sqMap := fun k₁ k₂ h ↦
    Subtype.ext (Nat.pow_left_injective two_ne_zero (congrArg Subtype.val h))
  have hgeo : Summable fun n : ℕ ↦ ‖a * s‖ ^ n :=
    summable_geometric_of_lt_one (norm_nonneg (a * s)) has
  have hsum_k : Summable fun k : ℕ+ ↦ (2 : ℂ) * (a * s) ^ ((k : ℕ) ^ 2) := by
    have hinj : Function.Injective (fun k : ℕ+ ↦ (k : ℕ) ^ 2) := fun k₁ k₂ hk ↦
      Subtype.ext (Nat.pow_left_injective two_ne_zero hk)
    have hk0 : Summable fun k : ℕ+ ↦ (a * s) ^ ((k : ℕ) ^ 2) :=
      (hgeo.comp_injective hinj).of_norm_bounded fun k ↦ (norm_pow _ _).le
    exact hk0.mul_left 2
  have hbij : (∑' n : ℕ+, g n) = 2 * ∑' k : ℕ+, (a * s) ^ ((k : ℕ) ^ 2) := by
    have hcomp : HasSum ((fun n : ℕ+ ↦ g n) ∘ sqMap)
        (2 * ∑' k : ℕ+, (a * s) ^ ((k : ℕ) ^ 2)) := by
      have hh := hsum_k.hasSum.congr_fun
        (g := (fun n : ℕ+ ↦ g n) ∘ sqMap) fun k ↦ by
          change PowerSeries.coeff ((k : ℕ) ^ 2) (PowerSeries.ramanujanPhi ℂ) *
            (a * s) ^ ((k : ℕ) ^ 2) = 2 * (a * s) ^ ((k : ℕ) ^ 2)
          rw [PowerSeries.coeff_ramanujanPhi_sq ℂ k.ne_zero]
      rwa [tsum_mul_left] at hh
    have hoff : ∀ n : ℕ+, n ∉ Set.range sqMap → g n = 0 := fun n hn ↦ by
      have hnsq : ¬ IsSquare (n : ℕ) := by
        rintro ⟨m, hm⟩
        have hm0 : m ≠ 0 := fun h0 ↦ n.ne_zero (by rw [hm, h0, mul_zero])
        exact hn ⟨⟨m, Nat.pos_of_ne_zero hm0⟩,
          Subtype.ext (show m ^ 2 = (n : ℕ) by rw [sq, ← hm])⟩
      simp [g, PowerSeries.coeff_ramanujanPhi_eq_zero ℂ hnsq]
    exact (hsq_inj.hasSum_iff hoff |>.mp hcomp).tsum_eq
  let f : ℤ → ℂ := fun n ↦ (a * s) ^ (n.natAbs ^ 2)
  have hf_even : f.Even := fun n ↦ by simp [f]
  have hf_sum : Summable f := by
    have hnat : Summable fun n : ℕ ↦ (a * s) ^ (n ^ 2) := by
      refine hgeo.of_norm_bounded fun n ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) has.le (by nlinarith)
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa [f] using hnat, ?_⟩
    simpa [f] using hnat
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hf_sum
  simp only [f, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, Int.natAbs_natCast, nsmul_eq_mul, Nat.cast_ofNat] at hsplit
  rw [heval, hbij, ← hsplit]
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow]

private lemma diskSummable_ramanujanPsi : DiskSummable (PowerSeries.ramanujanPsi ℂ) := by
  refine diskSummable_of_isBigO_pow (l := 0) (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))
  rw [PowerSeries.coeff_ramanujanPsi, pow_zero, norm_one, mul_one]
  dsimp only
  split_ifs <;> simp

private lemma evalPS_ramanujanPsi (q : ℂ) (hq : ‖q‖ < 1) :
    evalPS (PowerSeries.ramanujanPsi ℂ) q = ∑' k : ℕ, q ^ (k * (k + 1) / 2) := by
  let tri : ℕ → ℕ := fun k ↦ k * (k + 1) / 2
  have htri_inj : Function.Injective tri := fun a b h ↦ by
    have ha := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
    have hb := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self b))
    have h2 : a * (a + 1) = b * (b + 1) := by
      dsimp [tri] at h
      linarith
    nlinarith
  have hq_sum : Summable fun n : ℕ ↦ q ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded fun n ↦ (norm_pow q n).le
  have hsum_tri : Summable fun k : ℕ ↦ q ^ tri k := hq_sum.comp_injective htri_inj
  have hcomp : HasSum ((fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.ramanujanPsi ℂ) * q ^ n) ∘ tri)
      (∑' k : ℕ, q ^ tri k) :=
    hsum_tri.hasSum.congr_fun fun k ↦ by simp [Function.comp_apply, tri,
      PowerSeries.coeff_ramanujanPsi_tri]
  have hoff : ∀ n : ℕ, n ∉ Set.range tri →
      PowerSeries.coeff n (PowerSeries.ramanujanPsi ℂ) * q ^ n = 0 := fun n hn ↦ by
    simp [PowerSeries.coeff_ramanujanPsi_eq_zero ℂ fun k hk ↦ hn ⟨k, hk⟩]
  rw [evalPS_def]
  exact (htri_inj.hasSum_iff hoff |>.mp hcomp).tsum_eq

open scoped PowerSeries.WithPiTopology in
private lemma diskSummable_and_evalPS_expand_pentagonal {m : ℕ} (hm : m ≠ 0) :
    DiskSummable (PowerSeries.expand m hm (PowerSeries.pentagonalSeries ℂ)) ∧
      ∀ s : ℂ, ‖s‖ < 1 →
        evalPS (PowerSeries.expand m hm (PowerSeries.pentagonalSeries ℂ)) s =
          ∏' n : ℕ, (1 - s ^ (m * (n + 1))) := by
  rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
  have h := diskSummable_and_evalPS_tprod (fun _ ↦ (-1 : ℂ)) (fun n ↦ m * (n + 1))
    (fun _ ↦ by simp) (fun n ↦ Nat.le_mul_of_pos_left (n + 1) (Nat.pos_of_ne_zero hm))
  simpa [sub_eq_add_neg, neg_smul, neg_mul] using h

open scoped PowerSeries.WithPiTopology in
/-- Product formula `Θ₃(z) = η((z + 1)/2)² / (e^{π i / 12} η(z))` on `ℍ`. -/
theorem theta3_eq_eta (z : ℍ) :
    theta3 z = ModularForm.eta ((z + 1) / 2) ^ 2 /
      (Complex.exp (Real.pi * Complex.I / 12) * ModularForm.eta z) := by
  set s : ℂ := Complex.exp (Real.pi * Complex.I * z)
  have hs : ‖s‖ < 1 := TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one z.im_pos
  have hth : theta3 z = evalPS (PowerSeries.ramanujanPhi ℂ) s := by
    have hr := evalPS_rescale_ramanujanPhi 1 s (by simp) hs
    rw [PowerSeries.rescale_one, RingHom.id_apply] at hr
    rw [hr, theta3_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [one_pow, one_mul, cexp_pi_I_natAbs_sq]
  obtain ⟨hds_odd, hev_odd⟩ :=
    diskSummable_and_evalPS_tprod (fun _ ↦ (1 : ℂ)) (fun n ↦ 2 * n + 1)
      (fun _ ↦ by simp) (fun n ↦ by omega)
  obtain ⟨hds_p2, hev_p2⟩ := diskSummable_and_evalPS_expand_pentagonal (m := 2) (NeZero.ne 2)
  have hprod : theta3 z = (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 *
      ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1)) := by
    simp only [one_smul, one_mul] at hds_odd hev_odd
    rw [hth, PowerSeries.ramanujanPhi_eq_tprod,
      evalPS_mul (diskSummable_pow hds_odd 2) hds_p2 hs, evalPS_pow hds_odd 2 hs,
      hev_odd s hs, hev_p2 s hs]
    congr 1
    refine tprod_congr fun n ↦ ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have heta1 := TauCeti.ModularForm.eta_add_one_div_two z.im_pos
  have heta0 := TauCeti.ModularForm.eta_eq_exp_mul_tprod (z : ℂ)
  have hη : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have hexp12 : Complex.exp (Real.pi * Complex.I / 12) ≠ 0 := Complex.exp_ne_zero _
  have hsq : ModularForm.eta ((z + 1) / 2) ^ 2 =
      Complex.exp (Real.pi * Complex.I / 12) * ModularForm.eta z * theta3 z := by
    rw [heta1, hprod]
    have h1 : Complex.exp (-(Real.pi * Complex.I * (z : ℂ) / 24)) ^ 2 =
        (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24))⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    have h2 : Complex.exp (Real.pi * Complex.I / 24) ^ 2 =
        Complex.exp (Real.pi * Complex.I / 12) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24))⁻¹ * ModularForm.eta (z : ℂ) =
        ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1)) := by
      rw [heta0, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
    calc (Complex.exp (Real.pi * Complex.I / 24) *
            Complex.exp (-(Real.pi * Complex.I * z / 24)) * ModularForm.eta z *
            ∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2
        = Complex.exp (Real.pi * Complex.I / 24) ^ 2 *
            (Complex.exp (-(Real.pi * Complex.I * z / 24)) ^ 2 * ModularForm.eta z) *
            ModularForm.eta z * (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 := by ring
      _ = Complex.exp (Real.pi * Complex.I / 12) *
            (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1))) *
            ModularForm.eta z * (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 := by rw [h1, h2, h3]
      _ = _ := by ring
  rw [hsq]; field_simp

open scoped PowerSeries.WithPiTopology in
/-- Product formula `Θ₄(z) = η(z / 2)² / η(z)` on `ℍ`. -/
theorem theta4_eq_eta (z : ℍ) :
    theta4 z = ModularForm.eta (z / 2) ^ 2 / ModularForm.eta z := by
  set s : ℂ := Complex.exp (Real.pi * Complex.I * z)
  have hs : ‖s‖ < 1 := TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one z.im_pos
  have hth : theta4 z = evalPS (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℂ)) s := by
    rw [evalPS_rescale_ramanujanPhi (-1) s (by simp) hs, theta4_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [neg_one_zpow_eq_natAbs_sq, cexp_pi_I_natAbs_sq]
  obtain ⟨hds_odd, hev_odd⟩ :=
    diskSummable_and_evalPS_tprod (fun _ ↦ (-1 : ℂ)) (fun n ↦ 2 * n + 1)
      (fun _ ↦ by simp) (fun n ↦ by omega)
  obtain ⟨hds_p2, hev_p2⟩ := diskSummable_and_evalPS_expand_pentagonal (m := 2) (NeZero.ne 2)
  have hprod : theta4 z = (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 *
      ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1)) := by
    have hsmul : ∀ m : ℕ,
        (1 : PowerSeries ℂ) + (-1 : ℂ) • (PowerSeries.X : PowerSeries ℂ) ^ (2 * m + 1) =
          1 - (PowerSeries.X : PowerSeries ℂ) ^ (2 * m + 1) := fun m ↦ by
      rw [neg_one_smul, sub_eq_add_neg]
    simp only [hsmul, neg_mul, one_mul, ← sub_eq_add_neg] at hds_odd hev_odd
    rw [hth, PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod,
      evalPS_mul (diskSummable_pow hds_odd 2) hds_p2 hs, evalPS_pow hds_odd 2 hs,
      hev_odd s hs, hev_p2 s hs]
    congr 1
    refine tprod_congr fun n ↦ ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have heta1 := TauCeti.ModularForm.eta_div_two z.im_pos
  have heta0 := TauCeti.ModularForm.eta_eq_exp_mul_tprod (z : ℂ)
  have hη : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have hsq : ModularForm.eta (z / 2) ^ 2 = ModularForm.eta z * theta4 z := by
    rw [heta1, hprod]
    have h1 : Complex.exp (-(Real.pi * Complex.I * (z : ℂ) / 24)) ^ 2 =
        (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24))⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    have h3 : (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24))⁻¹ * ModularForm.eta (z : ℂ) =
        ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1)) := by
      rw [heta0, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
    calc (Complex.exp (-(Real.pi * Complex.I * z / 24)) * ModularForm.eta z *
            ∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2
        = (Complex.exp (-(Real.pi * Complex.I * z / 24)) ^ 2 * ModularForm.eta z) *
            ModularForm.eta z * (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 := by ring
      _ = (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1))) *
            ModularForm.eta z * (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 := by rw [h1, h3]
      _ = _ := by ring
  rw [hsq]; field_simp

/-- Product formula `Θ₂(z) = 2 η(2z)² / η(z)` on `ℍ`. -/
theorem theta2_eq_eta (z : ℍ) :
    theta2 z = 2 * ModularForm.eta (2 * z) ^ 2 / ModularForm.eta z := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hth : theta2 z =
      2 * Complex.exp (Real.pi * Complex.I * z / 4) * evalPS (PowerSeries.ramanujanPsi ℂ) q := by
    rw [evalPS_ramanujanPsi q hq, theta2_eq_tsum]
    have hq_sum : Summable fun n : ℕ ↦ q ^ n :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded fun n ↦ (norm_pow q n).le
    have htri : Summable fun k : ℕ ↦
        Complex.exp (Real.pi * Complex.I * z / 4) * q ^ (k * (k + 1) / 2) :=
      (hq_sum.comp_injective fun a b (h : a * (a + 1) / 2 = b * (b + 1) / 2) ↦ by
        have ha := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
        have hb := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self b))
        have h2 : a * (a + 1) = b * (b + 1) := by linarith
        nlinarith).mul_left _
    have hpos_term : ∀ n : ℕ,
        Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * z) =
          Complex.exp (Real.pi * Complex.I * z / 4) * q ^ (n * (n + 1) / 2) := fun n ↦ by
      simp only [q, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have h2 : ((n * (n + 1) / 2 : ℕ) : ℂ) * 2 = (n : ℂ) * ((n : ℂ) + 1) := by
        have hd := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
        exact_mod_cast hd
      linear_combination (Real.pi * Complex.I * (z : ℂ)) * h2.symm
    have hneg_term : ∀ n : ℕ,
        Complex.exp (Real.pi * Complex.I * ((Int.negSucc n : ℂ) + 1 / 2) ^ 2 * z) =
          Complex.exp (Real.pi * Complex.I * z / 4) * q ^ (n * (n + 1) / 2) := fun n ↦ by
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      simp only [q, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have h2 : ((n * (n + 1) / 2 : ℕ) : ℂ) * 2 = (n : ℂ) * ((n : ℂ) + 1) := by
        have hd := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
        exact_mod_cast hd
      linear_combination (Real.pi * Complex.I * (z : ℂ)) * h2.symm
    have hsum_pos : HasSum (fun n : ℕ ↦
        Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * z))
        (Complex.exp (Real.pi * Complex.I * z / 4) * ∑' k : ℕ, q ^ (k * (k + 1) / 2)) := by
      have hh := htri.hasSum.congr_fun fun n ↦ hpos_term n
      rwa [tsum_mul_left] at hh
    have hsum_neg : HasSum (fun n : ℕ ↦
        Complex.exp (Real.pi * Complex.I * ((Int.negSucc n : ℂ) + 1 / 2) ^ 2 * z))
        (Complex.exp (Real.pi * Complex.I * z / 4) * ∑' k : ℕ, q ^ (k * (k + 1) / 2)) := by
      have hh := htri.hasSum.congr_fun fun n ↦ hneg_term n
      rwa [tsum_mul_left] at hh
    have hint : HasSum (fun m : ℤ ↦
        Complex.exp (Real.pi * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * z))
        (Complex.exp (Real.pi * Complex.I * z / 4) * ∑' k : ℕ, q ^ (k * (k + 1) / 2) +
          Complex.exp (Real.pi * Complex.I * z / 4) * ∑' k : ℕ, q ^ (k * (k + 1) / 2)) :=
      (HasSum.int_rec hsum_pos hsum_neg).congr_fun fun m ↦ by cases m <;> rfl
    rw [hint.tsum_eq]; ring
  obtain ⟨hds_p1, hev_p1⟩ := diskSummable_and_evalPS_expand_pentagonal (m := 1) (NeZero.ne 1)
  obtain ⟨hds_p2, hev_p2⟩ := diskSummable_and_evalPS_expand_pentagonal (m := 2) (NeZero.ne 2)
  have heval_mul := congrArg (fun P ↦ evalPS P q)
    (PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ℂ))
  rw [PowerSeries.expand_one, AlgHom.coe_id, id_eq] at hds_p1 hev_p1
  rw [evalPS_mul hds_p1 diskSummable_ramanujanPsi hq, evalPS_pow hds_p2 2 hq,
    hev_p1 q hq, hev_p2 q hq] at heval_mul
  simp only [one_mul] at heval_mul
  have h2n : (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) =
      (∏' n : ℕ, (1 + q ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (n + 1))) := by
    rw [TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow hq]
    refine tprod_congr fun n ↦ ?_
    rw [pow_mul]
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero (𝕜 := ℂ) hq
  have hpsi_prod : evalPS (PowerSeries.ramanujanPsi ℂ) q =
      (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2 := by
    rw [h2n] at heval_mul
    apply mul_left_cancel₀ hne
    linear_combination heval_mul
  have hprod : theta2 z = 2 * Complex.exp (Real.pi * Complex.I * z / 4) *
      (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2 := by
    rw [hth, hpsi_prod]; ring
  have heta2 := TauCeti.ModularForm.eta_two_mul z.im_pos
  have heta0 := TauCeti.ModularForm.eta_eq_exp_mul_tprod (z : ℂ)
  have hη : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have hsq : 2 * ModularForm.eta (2 * z) ^ 2 = ModularForm.eta z * theta2 z := by
    rw [heta2, hprod]
    have h1 : Complex.exp (Real.pi * Complex.I * (z : ℂ) / 12) ^ 2 =
        Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) *
          (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24))⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h3 : (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24))⁻¹ * ModularForm.eta (z : ℂ) =
        ∏' n : ℕ, (1 - q ^ (n + 1)) := by
      rw [heta0, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
    calc 2 * (Complex.exp (Real.pi * Complex.I * (z : ℂ) / 12) * ModularForm.eta (z : ℂ) *
            ∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2
        = 2 * (Complex.exp (Real.pi * Complex.I * (z : ℂ) / 12) ^ 2 * ModularForm.eta (z : ℂ)) *
            ModularForm.eta (z : ℂ) * (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2 := by ring
      _ = 2 * (Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) *
            ((Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24))⁻¹ * ModularForm.eta (z : ℂ))) *
            ModularForm.eta (z : ℂ) * (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2 := by
          rw [h1]; ring
      _ = 2 * (Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) *
            ∏' n : ℕ, (1 - q ^ (n + 1))) *
            ModularForm.eta (z : ℂ) * (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2 := by rw [h3]
      _ = _ := by ring
  rw [hsq]; field_simp

/-- Siegel-function bridge `H₂(z) = η(z)⁴ g_{(0, 1/2)}(z)⁴` on `ℍ`. -/
theorem H2_eq_siegelFunction_mul_eta (z : ℍ) :
    H2 z = ModularForm.eta z ^ 4 * TauCeti.ModularForm.siegelFunction ![0, 1 / 2] z ^ 4 := by
  have hη : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have hg := TauCeti.ModularForm.siegelFunction_zero_half_eq_eta z.im_pos
  rw [H2_def, theta2_eq_eta, hg]
  field_simp
  rw [Complex.I_pow_four]; ring

/-- Siegel-function bridge `H₄(z) = η(z)⁴ g_{(1/2, 0)}(z)⁴` on `ℍ`. -/
theorem H4_eq_siegelFunction_mul_eta (z : ℍ) :
    H4 z = ModularForm.eta z ^ 4 * TauCeti.ModularForm.siegelFunction ![1 / 2, 0] z ^ 4 := by
  have hη : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have hg := TauCeti.ModularForm.siegelFunction_half_zero_eq_eta z.im_pos
  rw [H4_def, theta4_eq_eta, hg]
  field_simp

/-- Siegel-function bridge `H₃(z) = -η(z)⁴ g_{(1/2, 1/2)}(z)⁴` on `ℍ`. -/
theorem H3_eq_neg_siegelFunction_mul_eta (z : ℍ) :
    H3 z = -(ModularForm.eta z ^ 4 *
      TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] z ^ 4) := by
  have hη : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have hg := TauCeti.ModularForm.siegelFunction_half_half_eq_eta z.im_pos
  rw [H3_def, theta3_eq_eta, hg]
  have hexp : Complex.exp (Real.pi * Complex.I / 12) ^ 4 *
      Complex.exp (-(Real.pi * Complex.I / 3)) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have ha : ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 12) +
        ((4 : ℕ) : ℂ) * -(Real.pi * Complex.I / 3) = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [ha, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  field_simp
  linear_combination ModularForm.eta (((z : ℂ) + 1) / 2) ^ 8 * hexp

/-- Nonvanishing of `H₂` on `ℍ`. -/
theorem H2_ne_zero (z : ℍ) : H2 z ≠ 0 := by
  rw [H2_eq_siegelFunction_mul_eta]
  refine mul_ne_zero (pow_ne_zero 4 (ModularForm.eta_ne_zero z.im_pos))
    (pow_ne_zero 4 (TauCeti.ModularForm.siegelFunction_ne_zero ?_ z.im_pos))
  intro s hs
  have h1 := congrFun hs 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 2 * (s 1 : ℝ) := congrArg (2 * ·) h1
  have h3 : (1 : ℤ) = 2 * s 1 := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (s 1 : ℝ))
  omega

/-- Nonvanishing of `H₃` on `ℍ`. -/
theorem H3_ne_zero (z : ℍ) : H3 z ≠ 0 := by
  rw [H3_eq_neg_siegelFunction_mul_eta]
  refine neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 (ModularForm.eta_ne_zero z.im_pos))
    (pow_ne_zero 4 (TauCeti.ModularForm.siegelFunction_ne_zero ?_ z.im_pos)))
  intro s hs
  have h0 := congrFun hs 0
  simp only [Matrix.cons_val_zero] at h0
  have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 2 * (s 0 : ℝ) := congrArg (2 * ·) h0
  have h3 : (1 : ℤ) = 2 * s 0 := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (s 0 : ℝ))
  omega

/-- Nonvanishing of `H₄` on `ℍ`. -/
theorem H4_ne_zero (z : ℍ) : H4 z ≠ 0 := by
  rw [H4_eq_siegelFunction_mul_eta]
  refine mul_ne_zero (pow_ne_zero 4 (ModularForm.eta_ne_zero z.im_pos))
    (pow_ne_zero 4 (TauCeti.ModularForm.siegelFunction_ne_zero ?_ z.im_pos))
  intro s hs
  have h0 := congrFun hs 0
  simp only [Matrix.cons_val_zero] at h0
  have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 2 * (s 0 : ℝ) := congrArg (2 * ·) h0
  have h3 : (1 : ℤ) = 2 * s 0 := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (s 0 : ℝ))
  omega

/-- **Jacobi's aequatio identica**: `H₃ = H₂ + H₄` (`Θ₃⁴ = Θ₂⁴ + Θ₄⁴`) on `ℍ`. -/
theorem jacobi_theta_fourth_identity : H3 = H2 + H4 := by
  ext z
  have hsum := TauCeti.ModularForm.siegelFunction_pow_four_add_add z
  rw [Pi.add_apply, H2_eq_siegelFunction_mul_eta, H3_eq_neg_siegelFunction_mul_eta,
    H4_eq_siegelFunction_mul_eta]
  linear_combination -ModularForm.eta (z : ℂ) ^ 4 * hsum

/-- Discriminant in terms of `H₂, H₃, H₄`: `Δ = (1 / 256) (H₂ H₃ H₄)²`. -/
theorem discriminant_eq_H2_H3_H4 :
    ModularForm.discriminant = (1 / 256 : ℂ) • (H2 * H3 * H4) ^ 2 := by
  ext z
  have hmul := TauCeti.ModularForm.siegelFunction_pow_four_mul_mul z
  simp only [Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul,
    discriminant_eq_eta_pow, H2_eq_siegelFunction_mul_eta, H3_eq_neg_siegelFunction_mul_eta,
    H4_eq_siegelFunction_mul_eta]
  have hprod : ModularForm.eta (z : ℂ) ^ 4 *
      TauCeti.ModularForm.siegelFunction ![0, 1 / 2] z ^ 4 *
      -(ModularForm.eta (z : ℂ) ^ 4 *
        TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] z ^ 4) *
      (ModularForm.eta (z : ℂ) ^ 4 *
        TauCeti.ModularForm.siegelFunction ![1 / 2, 0] z ^ 4) =
      16 * ModularForm.eta (z : ℂ) ^ 12 := by
    calc _ = -ModularForm.eta (z : ℂ) ^ 12 *
          (TauCeti.ModularForm.siegelFunction ![0, 1 / 2] z ^ 4 *
            TauCeti.ModularForm.siegelFunction ![1 / 2, 0] z ^ 4 *
            TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] z ^ 4) := by ring
      _ = -ModularForm.eta (z : ℂ) ^ 12 * (-16) := by rw [hmul]
      _ = 16 * ModularForm.eta (z : ℂ) ^ 12 := by ring
  rw [hprod]; ring

/-- Discriminant in terms of `H₂, H₄`: `Δ = (1 / 256) H₂² (H₂ + H₄)² H₄²`. -/
theorem discriminant_eq_H2_H4 :
    ModularForm.discriminant = (1 / 256 : ℂ) • (H2 ^ 2 * (H2 + H4) ^ 2 * H4 ^ 2) := by
  rw [discriminant_eq_H2_H3_H4, jacobi_theta_fourth_identity]
  ext z; simp; ring

private lemma denom_T_eq_one (z : ℍ) :
    denom (ModularGroup.T : GL (Fin 2) ℝ) z = 1 := by
  simp [UpperHalfPlane.denom]

/-- Weight-`2` slash transformation `(H₃ ∣₂ T) = H₄`. -/
theorem H3_slash_T : (H3 ∣[(2 : ℤ)] ModularGroup.T) = H4 := by
  ext z
  rw [ModularForm.SL_slash_apply, modular_T_smul, denom_T_eq_one, one_zpow, mul_one,
    H3_def, H4_def, theta3_eq_jacobiTheta, theta4_eq_jacobiTheta_add_one]
  congr 2
  rw [coe_vadd, ofReal_one, add_comm]

/-- Weight-`2` slash transformation `(H₄ ∣₂ T) = H₃`. -/
theorem H4_slash_T : (H4 ∣[(2 : ℤ)] ModularGroup.T) = H3 := by
  ext z
  rw [ModularForm.SL_slash_apply, modular_T_smul, denom_T_eq_one, one_zpow, mul_one,
    H4_def, H3_def, theta4_eq_tsum, theta3_eq_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : (n : ℂ) * ((n : ℂ) - 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  have hexp : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * ((z : ℂ) + 1) =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (z : ℂ) := by
    linear_combination ((Real.pi : ℂ) * Complex.I) * hm'
  rw [coe_vadd, ofReal_one, add_comm (1 : ℂ) z, hexp, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    ← mul_assoc, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, one_mul]

/-- Weight-`2` slash transformation `(H₂ ∣₂ T) = -H₂`. -/
theorem H2_slash_T : (H2 ∣[(2 : ℤ)] ModularGroup.T) = -H2 := by
  ext z
  rw [ModularForm.SL_slash_apply, modular_T_smul, denom_T_eq_one, one_zpow, mul_one,
    Pi.neg_apply, H2_def, H2_def]
  have hth : theta2 ((1 : ℝ) +ᵥ z) = Complex.exp (Real.pi * Complex.I / 4) * theta2 z := by
    rw [theta2_eq_tsum, theta2_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
    have hm' : (n : ℂ) * ((n : ℂ) + 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
    have hexp : (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (((1 : ℝ) +ᵥ z : ℍ) : ℂ) =
        (Real.pi : ℂ) * Complex.I / 4 + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ) := by
      rw [coe_vadd, ofReal_one]
      linear_combination ((Real.pi : ℂ) * Complex.I) * hm'
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hth, mul_pow, ← Complex.exp_nat_mul,
    show ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I, neg_one_mul]

private lemma cpow_one_div_two_pow_four (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 4 = x ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h2 : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
      rw [sq, ← Complex.cpow_add _ _ hx]
      norm_num
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]

/-- Weight-`2` slash transformation `(H₃ ∣₂ S) = -H₃`. -/
theorem H3_slash_S : (H3 ∣[(2 : ℤ)] ModularGroup.S) = -H3 := by
  ext z
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, Pi.neg_apply,
    H3_def, H3_def, theta3_def, theta3_def, ModularGroup.coe_S_smul]
  have hfe := jacobiTheta₂_functional_equation 0 (z : ℂ)
  rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Complex.exp_zero, mul_one] at hfe
  have hne : ((-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, _⟩
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) z.ne_zero h0
  have hS : jacobiTheta₂ 0 (-1 / (z : ℂ)) = (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) *
      jacobiTheta₂ 0 (z : ℂ) := by
    rw [hfe, ← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  rw [hS, mul_pow, cpow_one_div_two_pow_four,
    show (-Complex.I * (z : ℂ)) ^ 2 = -(z : ℂ) ^ 2 by linear_combination (z : ℂ) ^ 2 * Complex.I_sq,
    show (z : ℂ) ^ (-(2 : ℤ)) = ((z : ℂ) ^ 2)⁻¹ by rw [zpow_neg]; norm_cast]
  field_simp

/-- Weight-`2` slash transformation `(H₄ ∣₂ S) = -H₂`. -/
theorem H4_slash_S : (H4 ∣[(2 : ℤ)] ModularGroup.S) = -H2 := by
  ext z
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, Pi.neg_apply,
    H4_def, H2_def, theta4_def, theta2_def, ModularGroup.coe_S_smul]
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hfe := jacobiTheta₂_functional_equation (1 / 2) (-1 / (z : ℂ))
  have harg : (1 / 2 : ℂ) / (-1 / (z : ℂ)) = -(z : ℂ) / 2 := by field_simp
  have hinv : -1 / (-1 / (z : ℂ)) = (z : ℂ) := by field_simp
  have hexp : -Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / (-1 / (z : ℂ)) =
      Real.pi * Complex.I * (z : ℂ) / 4 := by field_simp; ring
  have hneg : jacobiTheta₂ (-(z : ℂ) / 2) (z : ℂ) = jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ) := by
    rw [jacobiTheta₂, jacobiTheta₂, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, jacobiTheta₂_term]
    congr 1; ring
  rw [harg, hinv, hexp, hneg] at hfe
  rw [hfe]
  have hpow4 : (1 / (-Complex.I * (-1 / (z : ℂ))) ^ (1 / 2 : ℂ)) ^ 4 = -(z : ℂ) ^ 2 := by
    rw [one_div, inv_pow, cpow_one_div_two_pow_four]
    have hsq : (-Complex.I * (-1 / (z : ℂ))) ^ 2 = -((z : ℂ) ^ 2)⁻¹ := by
      have h1 : (-Complex.I * (-1 / (z : ℂ))) ^ 2 = Complex.I ^ 2 * ((z : ℂ) ^ 2)⁻¹ := by
        field_simp
      rw [h1, Complex.I_sq]; ring
    rw [hsq, inv_neg, inv_inv]
  calc (1 / (-Complex.I * (-1 / (z : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) *
          jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ)) ^ 4 * (z : ℂ) ^ (-(2 : ℤ))
      = (1 / (-Complex.I * (-1 / (z : ℂ))) ^ (1 / 2 : ℂ)) ^ 4 *
          (Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) *
            jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ)) ^ 4 * ((z : ℂ) ^ 2)⁻¹ := by
          rw [show (z : ℂ) ^ (-(2 : ℤ)) = ((z : ℂ) ^ 2)⁻¹ by rw [zpow_neg]; norm_cast]
          ring
    _ = -(z : ℂ) ^ 2 * (Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) *
          jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ)) ^ 4 * ((z : ℂ) ^ 2)⁻¹ := by rw [hpow4]
    _ = -(Complex.exp (Real.pi * Complex.I * (z : ℂ) / 4) *
          jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ)) ^ 4 := by field_simp

/-- Weight-`2` slash transformation `(H₂ ∣₂ S) = -H₄`. -/
theorem H2_slash_S : (H2 ∣[(2 : ℤ)] ModularGroup.S) = -H4 := by
  ext z
  have h4 := congrFun H4_slash_S (ModularGroup.S • z)
  have hSS : ModularGroup.S • (ModularGroup.S • z) = z := by
    ext
    rw [ModularGroup.coe_S_smul, ModularGroup.coe_S_smul]
    field_simp
  rw [ModularForm.SL_slash_apply, hSS, ModularGroup.denom_S, ModularGroup.coe_S_smul,
    Pi.neg_apply] at h4
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hpow : (-1 / (z : ℂ)) ^ (-(2 : ℤ)) = (z : ℂ) ^ 2 := by
    rw [show (-1 / (z : ℂ)) = -(z : ℂ)⁻¹ by ring, zpow_neg,
      show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, neg_sq, inv_pow, inv_inv]
  rw [hpow] at h4
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, Pi.neg_apply,
    show (z : ℂ) ^ (-(2 : ℤ)) = ((z : ℂ) ^ 2)⁻¹ by rw [zpow_neg]; norm_cast]
  have hz2 : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have h4' : H2 (ModularGroup.S • z) = -(H4 z * (z : ℂ) ^ 2) := neg_eq_iff_eq_neg.mp h4.symm
  rw [h4']; field_simp

/-- Imaginary-axis `S`-inversion of `H₂`: `H₂(i / t) = t² H₄(i t)` for `t > 0`. -/
theorem H2_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    H2 (imagAxis (1 / t) (one_div_pos.mpr ht)) = (t : ℂ) ^ 2 * H4 (imagAxis t ht) := by
  have h := imagAxis_inv_of_slash_S (-1 : ℂ) (fun z ↦ by simpa using congrFun H2_slash_S z) t ht
  have h2 : -1 * (Complex.I * (t : ℂ)) ^ (2 : ℤ) = (t : ℂ) ^ 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, mul_pow, Complex.I_sq]; ring
  rw [h, h2]

/-- Imaginary-axis `S`-inversion of `H₃`: `H₃(i / t) = t² H₃(i t)` for `t > 0`. -/
theorem H3_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    H3 (imagAxis (1 / t) (one_div_pos.mpr ht)) = (t : ℂ) ^ 2 * H3 (imagAxis t ht) := by
  have h := imagAxis_inv_of_slash_S (-1 : ℂ) (fun z ↦ by simpa using congrFun H3_slash_S z) t ht
  have h2 : -1 * (Complex.I * (t : ℂ)) ^ (2 : ℤ) = (t : ℂ) ^ 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, mul_pow, Complex.I_sq]; ring
  rw [h, h2]

/-- Imaginary-axis `S`-inversion of `H₄`: `H₄(i / t) = t² H₂(i t)` for `t > 0`. -/
theorem H4_imagAxis_inv (t : ℝ) (ht : 0 < t) :
    H4 (imagAxis (1 / t) (one_div_pos.mpr ht)) = (t : ℂ) ^ 2 * H2 (imagAxis t ht) := by
  have h := imagAxis_inv_of_slash_S (-1 : ℂ) (fun z ↦ by simpa using congrFun H4_slash_S z) t ht
  have h2 : -1 * (Complex.I * (t : ℂ)) ^ (2 : ℤ) = (t : ℂ) ^ 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, mul_pow, Complex.I_sq]; ring
  rw [h, h2]


end JacobiTheta

end Papers.arxiv_2406_14659
