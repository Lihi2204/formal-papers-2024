module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14659.JacobiTheta

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Papers.arxiv_2406_14659.DiskPowerSeries
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo
import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant

/-!
# Jacobi Theta `q`-Expansions, Level-2 Modularity, Polynomial Identities, and Serre Derivatives

This module establishes the `r₄(k)` Fourier expansions, imaginary-axis positivity, cusp asymptotics,
`Γ(2)` weight-`2` modularity, polynomial expressions for `E₄` and `E₆` in terms of `H₂, H₃, H₄`,
the lemniscatic special value `E₄(i) = 3 Γ(1/4)⁸ / (64 π⁶)`, and the Serre derivatives of `H₂, H₃,
H₄` and their monomials `H₂ᵃ H₄ᵇ`.

## Main declarations

- `r4`, `H2_qHalf_expansion`, `H3_qHalf_expansion`, `H4_qHalf_expansion`,
  `H2_add_two_mul_H4_sub_two_q_expansion`: four-square representation counts and Fourier expansions
  (Eqs. (17)–(19)).
- `isImagAxisPos_H2`, `isImagAxisPos_H3`, `isImagAxisPos_H4`, `isBigO_exp_H2`,
  `isBigO_exp_H4_sub_one`, `tendsto_H2_atImInfty`, `tendsto_H3_atImInfty`, `tendsto_H4_atImInfty`,
  `H2_mem_quasiModularSubmodule`, `H3_mem_quasiModularSubmodule`, `H4_mem_quasiModularSubmodule`:
  imaginary-axis positivity, cusp asymptotics, and membership in `M₂(Γ(2))`.
- `E4_eq_H2_H4`, `E4_eq_H2_H3_H4`, `E6_eq_H2_H4`, `E6_eq_H2_H3_H4`, `E4_I_eq`: Eisenstein polynomial
  identities (Eqs. (22) and (23)) and lemniscatic special value (Eq. (28)).
- `serreDerivative_H2`, `serreDerivative_H3`, `serreDerivative_H4`,
  `serreDerivative_H2_pow_mul_H4_pow`: Jacobi thetanull Serre derivatives (Eqs. (26) and (83)).

## Source correspondence

- Adapted from `arXiv:2406.14659v1`, Sections 2.2, 2.3, 2.4 (Eq. (28)), and Appendix B.1
  (Eq. (83)).
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

section JacobiThetaIdentities

/-- Four-square representation number `r₄(k) = #{x ∈ ℤ⁴ : x₀² + x₁² + x₂² + x₃² = k}`. -/
@[nolint defsWithUnderscore]
noncomputable def r4 (k : ℕ) : ℕ :=
  Set.ncard {x : Fin 4 → ℤ | ∑ i : Fin 4, x i ^ 2 = k}

theorem r4_def (k : ℕ) :
    r4 k = Set.ncard {x : Fin 4 → ℤ | ∑ i : Fin 4, x i ^ 2 = k} := (rfl)

private lemma r4_set_subset_box (k : ℕ) :
    {x : Fin 4 → ℤ | ∑ i : Fin 4, x i ^ 2 = k} ⊆
      (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(k : ℤ)) k : Set (Fin 4 → ℤ)) := by
  intro x hx
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hsq : x i ^ 2 ≤ k :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans_eq hx
  have hna : ((x i).natAbs : ℤ) ≤ x i ^ 2 := by
    have hle : (x i).natAbs ≤ (x i).natAbs ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    have h1 : ((x i).natAbs : ℤ) ≤ ((x i).natAbs ^ 2 : ℕ) := by exact_mod_cast hle
    rwa [Nat.cast_pow, Int.natAbs_sq] at h1
  exact abs_le.mp (by rw [Int.abs_eq_natAbs]; exact hna.trans hsq)

private lemma finite_r4_set (k : ℕ) :
    {x : Fin 4 → ℤ | ∑ i : Fin 4, x i ^ 2 = k}.Finite :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(k : ℤ)) k).finite_toSet.subset
    (r4_set_subset_box k)

private lemma r4_le_card_box (k : ℕ) : r4 k ≤ (2 * k + 1) ^ 4 := by
  let B : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(k : ℤ)) k
  calc r4 k ≤ (B : Set (Fin 4 → ℤ)).ncard :=
        Set.ncard_le_ncard (r4_set_subset_box k) B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ = (Finset.Icc (-(k : ℤ)) k).card ^ 4 := by simp [B, Fintype.card_piFinset]
    _ = (2 * k + 1) ^ 4 := by congr 1; rw [Int.card_Icc]; omega

private lemma theta_fourth_pow_tsum (a : ℂ) (ha : ‖a‖ ≤ 1) (z : ℍ) :
    (∑' n : ℤ, a ^ (n.natAbs ^ 2) *
        Complex.exp (Real.pi * Complex.I * z) ^ (n.natAbs ^ 2)) ^ 4 =
      ∑' k : ℕ, (r4 k : ℂ) * a ^ k * Complex.exp (Real.pi * Complex.I * z) ^ k := by
  set s : ℂ := Complex.exp (Real.pi * Complex.I * z)
  have hs : ‖s‖ < 1 := TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one z.im_pos
  have has : ‖a * s‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg s)).trans_lt (by simpa using hs)
  let f : ℤ → ℂ := fun n ↦ (a * s) ^ (n.natAbs ^ 2)
  have hf_norm : Summable fun n : ℤ ↦ ‖f n‖ := by
    have hnat : Summable fun n : ℕ ↦ ‖(a * s) ^ (n ^ 2)‖ :=
      (summable_geometric_of_lt_one (norm_nonneg (a * s)) has).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [norm_pow, sq]
          exact pow_le_pow_of_le_one (norm_nonneg _) has.le (Nat.le_mul_self n)
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa [f] using hnat, by simpa [f] using hnat⟩
  let φ : (Fin 4 → ℤ) → ℕ := fun x ↦ ∑ i : Fin 4, (x i).natAbs ^ 2
  let g : (Fin 4 → ℤ) → ℂ := fun x ↦ (a * s) ^ φ x
  have hg_eq : ∀ x : Fin 4 → ℤ, ∏ i : Fin 4, f (x i) = g x := fun x ↦ by
    simp [f, g, φ, Finset.prod_pow_eq_pow_sum]
  have hg_sum : Summable g :=
    (TauCeti.summable_norm_prod_of_summable_norm (ι := Fin 4) (fun _ ↦ hf_norm)).of_norm.congr
      hg_eq
  have h4_eq :
      (∑' n : ℤ, a ^ (n.natAbs ^ 2) * s ^ (n.natAbs ^ 2)) ^ 4 = ∑' x : Fin 4 → ℤ, g x := by
    rw [show (∑' n : ℤ, a ^ (n.natAbs ^ 2) * s ^ (n.natAbs ^ 2)) = ∑' n : ℤ, f n from
        tsum_congr fun n ↦ by simp [f, mul_pow],
      show (∑' n : ℤ, f n) ^ 4 = ∏ _ : Fin 4, ∑' n : ℤ, f n by simp,
      TauCeti.prod_tsum_of_summable_norm (fun _ ↦ hf_norm)]
    exact tsum_congr hg_eq
  rw [h4_eq, ← (hg_sum.hasSum.tsum_fiberwise φ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hset : φ ⁻¹' {k} = {x : Fin 4 → ℤ | ∑ i : Fin 4, x i ^ 2 = k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred, φ]
    have hcast : ((∑ i : Fin 4, (x i).natAbs ^ 2 : ℕ) : ℤ) = ∑ i : Fin 4, x i ^ 2 := by
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ sq_abs (x i)
    exact ⟨fun hk ↦ by rw [← hk, hcast], fun hk ↦ by exact_mod_cast hcast.trans hk⟩
  have hconst : (∑' x : φ ⁻¹' {k}, g x) = ∑' _ : φ ⁻¹' {k}, (a * s) ^ k :=
    tsum_congr fun ⟨x, hx⟩ ↦ by dsimp only [g]; rw [Set.mem_singleton_iff.mp hx]
  rw [hconst, tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq, hset, ← r4_def, mul_pow, mul_assoc]

/-- `q^{1/2}`-expansion `H₃(z) = ∑_{k ≥ 0} r₄(k) q^{k/2}` (`q^{1/2} = exp (π i z)`). -/
theorem H3_qHalf_expansion (z : ℍ) :
    H3 z = ∑' k : ℕ, (r4 k : ℂ) * Complex.exp (Real.pi * Complex.I * z) ^ k := by
  rw [H3_def, theta3_eq_tsum]
  convert theta_fourth_pow_tsum 1 (by simp) z using 2
  · congr 1; ext n; rw [one_pow, one_mul, cexp_pi_I_natAbs_sq]
  · ext k; simp

/-- `q^{1/2}`-expansion `H₄(z) = ∑_{k ≥ 0} (-1)^k r₄(k) q^{k/2}`. -/
theorem H4_qHalf_expansion (z : ℍ) :
    H4 z = ∑' k : ℕ, (-1 : ℂ) ^ k * (r4 k : ℂ) *
      Complex.exp (Real.pi * Complex.I * z) ^ k := by
  rw [H4_def, theta4_eq_tsum]
  convert theta_fourth_pow_tsum (-1) (by simp) z using 2
  · congr 1; ext n; rw [neg_one_zpow_eq_natAbs_sq, cexp_pi_I_natAbs_sq]
  · ext k; ring

@[simp]
theorem r4_zero : r4 0 = 1 := by
  rw [r4_def, Nat.cast_zero]
  have hset : {x : Fin 4 → ℤ | ∑ i : Fin 4, x i ^ 2 = 0} = {0} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_singleton_iff, Fin.sum_univ_four]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    have s := fun i ↦ sq_nonneg (x i)
    have : x 0 = 0 := by nlinarith [s 0, s 1, s 2, s 3]
    have : x 1 = 0 := by nlinarith [s 0, s 1, s 2, s 3]
    have : x 2 = 0 := by nlinarith [s 0, s 1, s 2, s 3]
    have : x 3 = 0 := by nlinarith [s 0, s 1, s 2, s 3]
    ext i; fin_cases i <;> assumption
  rw [hset, Set.ncard_singleton]

/-- Positivity `0 < r₄(1)` of the unit-norm four-square representation count. -/
theorem r4_one_pos : 0 < r4 1 := by
  rw [r4_def]
  refine (Set.ncard_pos (finite_r4_set 1)).mpr ⟨![1, 0, 0, 0], ?_⟩
  simp [Fin.sum_univ_four]

private lemma summable_r4_mul_pow {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun k : ℕ ↦ (r4 k : ℂ) * s ^ k := by
  have hds : DiskSummable (PowerSeries.mk fun k ↦ (r4 k : ℂ)) := by
    refine diskSummable_of_isBigO_pow (l := 4) (IsBigO.of_bound 81 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [PowerSeries.coeff_mk, Complex.norm_natCast,
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) 4)]
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have h1 : ((r4 k : ℕ) : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 4 := by exact_mod_cast r4_le_card_box k
    calc ((r4 k : ℕ) : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 4 := h1
      _ ≤ (3 * (k : ℝ)) ^ 4 := by gcongr; linarith
      _ = 81 * (k : ℝ) ^ 4 := by ring
  simpa using ((diskSummable_def _).mp hds s hs).of_norm

private lemma summable_r4_mul_cexp_pi_I (z : ℍ) :
    Summable fun k : ℕ ↦ (r4 k : ℂ) * Complex.exp (Real.pi * Complex.I * z) ^ k :=
  summable_r4_mul_pow (TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one z.im_pos)

private lemma summable_alt_r4_mul_cexp_pi_I (z : ℍ) :
    Summable fun k : ℕ ↦
      (-1 : ℂ) ^ k * (r4 k : ℂ) * Complex.exp (Real.pi * Complex.I * z) ^ k := by
  refine (summable_r4_mul_pow (s := -Complex.exp (Real.pi * Complex.I * z)) ?_).congr fun k ↦ ?_
  · simpa using TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one z.im_pos
  · rw [neg_pow]; ring

private lemma injective_two_mul : Function.Injective (fun m : ℕ ↦ 2 * m) :=
  mul_right_injective₀ two_ne_zero

private lemma injective_two_mul_add_one : Function.Injective (fun m : ℕ ↦ 2 * m + 1) :=
  (add_left_injective 1).comp injective_two_mul

/-- `q^{1/2}`-expansion `H₂(z) = 2 ∑_{m ≥ 0} r₄(2m + 1) q^{m + 1/2}`. -/
theorem H2_qHalf_expansion (z : ℍ) :
    H2 z = 2 * ∑' m : ℕ, (r4 (2 * m + 1) : ℂ) *
      Complex.exp (Real.pi * Complex.I * z) ^ (2 * m + 1) := by
  set s : ℂ := Complex.exp (Real.pi * Complex.I * z)
  have hsum3 := summable_r4_mul_cexp_pi_I z
  have hsum4 := summable_alt_r4_mul_cexp_pi_I z
  have h234 : H2 z = H3 z - H4 z := by
    have h := congrFun jacobi_theta_fourth_identity z
    rw [Pi.add_apply] at h; linear_combination -h
  let F : ℕ → ℂ := fun k ↦ (r4 k : ℂ) * s ^ k - (-1 : ℂ) ^ k * (r4 k : ℂ) * s ^ k
  have hF : Summable F := hsum3.sub hsum4
  have hFe : Summable fun m : ℕ ↦ F (2 * m) := hF.comp_injective injective_two_mul
  have hFo : Summable fun m : ℕ ↦ F (2 * m + 1) := hF.comp_injective injective_two_mul_add_one
  rw [h234, H3_qHalf_expansion, H4_qHalf_expansion, ← hsum3.tsum_sub hsum4]
  change (∑' k : ℕ, F k) = _
  rw [← tsum_even_add_odd hFe hFo]
  have heven : (∑' m : ℕ, F (2 * m)) = 0 := by
    rw [← tsum_zero]; refine tsum_congr fun m ↦ ?_
    dsimp only [F]; rw [pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, sub_self]
  have hodd : (∑' m : ℕ, F (2 * m + 1)) =
      2 * ∑' m : ℕ, (r4 (2 * m + 1) : ℂ) * s ^ (2 * m + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    dsimp only [F]
    rw [pow_add (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, pow_one]; ring
  rw [heven, zero_add, hodd]

/-- `q`-expansion `H₂(z) + 2 H₄(z) - 2 = 2 ∑_{n ≥ 1} r₄(2n) q^n`. -/
theorem H2_add_two_mul_H4_sub_two_q_expansion (z : ℍ) :
    H2 z + 2 * H4 z - 2 = 2 * ∑' n : ℕ+, (r4 (2 * n) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) := by
  set s : ℂ := Complex.exp (Real.pi * Complex.I * z)
  have hsum3 := summable_r4_mul_cexp_pi_I z
  have hsum4 := summable_alt_r4_mul_cexp_pi_I z
  have h234 : H2 z + 2 * H4 z = H3 z + H4 z := by
    have h := congrFun jacobi_theta_fourth_identity z
    rw [Pi.add_apply] at h; linear_combination -h
  have hs2 : ∀ m : ℕ, s ^ (2 * m) = Complex.exp (2 * Real.pi * Complex.I * z) ^ m := fun m ↦ by
    simp only [s, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let G : ℕ → ℂ := fun k ↦ (r4 k : ℂ) * s ^ k + (-1 : ℂ) ^ k * (r4 k : ℂ) * s ^ k
  have hG : Summable G := hsum3.add hsum4
  have hGe : Summable fun m : ℕ ↦ G (2 * m) := hG.comp_injective injective_two_mul
  have hGo : Summable fun m : ℕ ↦ G (2 * m + 1) := hG.comp_injective injective_two_mul_add_one
  rw [h234, H3_qHalf_expansion, H4_qHalf_expansion, ← hsum3.tsum_add hsum4]
  change (∑' k : ℕ, G k) - 2 = _
  rw [← tsum_even_add_odd hGe hGo]
  have hodd : (∑' m : ℕ, G (2 * m + 1)) = 0 := by
    rw [← tsum_zero]; refine tsum_congr fun m ↦ ?_
    dsimp only [G]
    rw [pow_add (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, pow_one]; ring
  have heven : ∀ m : ℕ, G (2 * m) =
      2 * ((r4 (2 * m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ m) := fun m ↦ by
    dsimp only [G]; rw [pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul, hs2 m]; ring
  have hsum_even : Summable fun m : ℕ ↦
      (r4 (2 * m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ m := by
    simpa using (hGe.congr heven).mul_left (1 / 2 : ℂ)
  rw [hodd, add_zero, tsum_congr heven, tsum_mul_left, hsum_even.tsum_eq_zero_add,
    show (r4 (2 * 0) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ 0 = 1 by simp [r4_zero],
    ← tsum_pnat_eq_tsum_succ
      (f := fun k : ℕ ↦ (r4 (2 * k) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ k)]
  ring

/-- Positivity of `H₂` along the positive imaginary axis. -/
theorem isImagAxisPos_H2 : IsImagAxisPos H2 := by
  intro t ht
  refine ⟨2 * ∑' m : ℕ, (r4 (2 * m + 1) : ℝ) * Real.exp (-Real.pi * t) ^ (2 * m + 1), ?_, ?_⟩
  · have hsum : Summable fun m : ℕ ↦
        (r4 (2 * m + 1) : ℝ) * Real.exp (-Real.pi * t) ^ (2 * m + 1) := by
      have hc := (summable_r4_mul_cexp_pi_I (imagAxis t ht)).comp_injective
        injective_two_mul_add_one
      refine (Complex.reCLM.summable hc).congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Complex.reCLM_apply, cexp_pi_I_imagAxis]
      norm_cast
    have h0 : 0 < (r4 (2 * 0 + 1) : ℝ) * Real.exp (-Real.pi * t) ^ (2 * 0 + 1) :=
      mul_pos (Nat.cast_pos.mpr r4_one_pos) (pow_pos (Real.exp_pos _) _)
    have hle := hsum.le_tsum 0 fun m _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
    linarith
  · rw [H2_qHalf_expansion, cexp_pi_I_imagAxis]
    push_cast; rfl

/-- Positivity of `H₄` along the positive imaginary axis. -/
theorem isImagAxisPos_H4 : IsImagAxisPos H4 := by
  intro t ht
  obtain ⟨y, hy_pos, hy_eq⟩ := isImagAxisPos_H2 (1 / t) (one_div_pos.mpr ht)
  have hinv := H2_imagAxis_inv t ht
  have ht2 : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.ne')
  have hEq : H4 (imagAxis t ht) = ((y / t ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← hy_eq, hinv, mul_div_cancel_left₀ _ ht2]
  exact ⟨y / t ^ 2, div_pos hy_pos (sq_pos_of_pos ht), hEq⟩

/-- Positivity of `H₃` along the positive imaginary axis. -/
theorem isImagAxisPos_H3 : IsImagAxisPos H3 := by
  rw [jacobi_theta_fourth_identity]
  exact isImagAxisPos_H2.add isImagAxisPos_H4

private lemma isBigO_exp_of_qHalf_tail {F : ℍ → ℂ} (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ = 1)
    (hF : ∀ z : ℍ, F z - 1 = Complex.exp (Real.pi * Complex.I * z) *
      ∑' k : ℕ, c k * (r4 (k + 1) : ℂ) * Complex.exp (Real.pi * Complex.I * z) ^ k) :
    (fun z : ℍ ↦ F z - 1) =O[atImInfty] fun z : ℍ ↦ Real.exp (-Real.pi * z.im) := by
  let Q : PowerSeries ℂ := PowerSeries.mk fun k ↦ c k * (r4 (k + 1) : ℂ)
  have hQ_ds : DiskSummable Q := by
    refine diskSummable_of_isBigO_pow (l := 4) (IsBigO.of_bound 1296 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [PowerSeries.coeff_mk, norm_mul, hc k, one_mul, Complex.norm_natCast,
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) 4)]
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have h1 : ((r4 (k + 1) : ℕ) : ℝ) ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 4 := by
      exact_mod_cast r4_le_card_box (k + 1)
    push_cast at h1
    calc ((r4 (k + 1) : ℕ) : ℝ) ≤ (2 * ((k : ℝ) + 1) + 1) ^ 4 := h1
      _ ≤ (6 * (k : ℝ)) ^ 4 := by gcongr; linarith
      _ = 1296 * (k : ℝ) ^ 4 := by ring
  let M : ℝ := ∑' k : ℕ, ‖PowerSeries.coeff k Q * (Real.exp (-Real.pi) : ℂ) ^ k‖
  refine IsBigO.of_bound M ?_
  rw [UpperHalfPlane.atImInfty, eventually_comap]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy z hz
  subst hz
  set s : ℂ := Complex.exp (Real.pi * Complex.I * z)
  have hs_norm : ‖s‖ = Real.exp (-Real.pi * z.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have hs_le : ‖s‖ ≤ Real.exp (-Real.pi) :=
    hs_norm ▸ Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hs_lt : ‖s‖ < 1 := TauCeti.UpperHalfPlane.norm_exp_pi_I_lt_one z.im_pos
  have hQ_sum := (diskSummable_def _).mp hQ_ds s hs_lt
  have h0_sum := (diskSummable_def _).mp hQ_ds (Real.exp (-Real.pi)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  rw [hF z, norm_mul, hs_norm, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm M]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc ‖∑' k : ℕ, c k * (r4 (k + 1) : ℂ) * s ^ k‖
      = ‖∑' k : ℕ, PowerSeries.coeff k Q * s ^ k‖ := by simp [Q]
    _ ≤ ∑' k : ℕ, ‖PowerSeries.coeff k Q * s ^ k‖ := norm_tsum_le_tsum_norm hQ_sum
    _ ≤ M := hQ_sum.tsum_le_tsum (fun k ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg s) hs_le k)
          (norm_nonneg _)) h0_sum

/-- Exponential decay `H₃(z) - 1 = O(exp (-π Im z))` at `i∞`. -/
theorem isBigO_exp_H3_sub_one :
    (fun z : ℍ ↦ H3 z - 1) =O[atImInfty] fun z : ℍ ↦ Real.exp (-Real.pi * z.im) := by
  refine isBigO_exp_of_qHalf_tail (fun _ ↦ 1) (fun _ ↦ norm_one) fun z ↦ ?_
  rw [H3_qHalf_expansion, (summable_r4_mul_cexp_pi_I z).tsum_eq_zero_add,
    show (r4 0 : ℂ) * Complex.exp (Real.pi * Complex.I * z) ^ 0 = 1 by simp [r4_zero],
    add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [pow_succ']; ring

/-- Exponential decay `H₄(z) - 1 = O(exp (-π Im z))` at `i∞`. -/
theorem isBigO_exp_H4_sub_one :
    (fun z : ℍ ↦ H4 z - 1) =O[atImInfty] fun z : ℍ ↦ Real.exp (-Real.pi * z.im) := by
  refine isBigO_exp_of_qHalf_tail (fun k ↦ (-1 : ℂ) ^ (k + 1)) (fun k ↦ by simp) fun z ↦ ?_
  rw [H4_qHalf_expansion, (summable_alt_r4_mul_cexp_pi_I z).tsum_eq_zero_add,
    show (-1 : ℂ) ^ 0 * (r4 0 : ℂ) * Complex.exp (Real.pi * Complex.I * z) ^ 0 = 1 by
      simp [r4_zero],
    add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [pow_succ']; ring

/-- Exponential decay `H₂(z) = O(exp (-π Im z))` at `i∞`. -/
theorem isBigO_exp_H2 :
    H2 =O[atImInfty] fun z : ℍ ↦ Real.exp (-Real.pi * z.im) := by
  refine (isBigO_exp_H3_sub_one.sub isBigO_exp_H4_sub_one).congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun z ↦ ?_
  have h := congrFun jacobi_theta_fourth_identity z
  dsimp only [Pi.add_apply] at h ⊢
  linear_combination h

private lemma tendsto_exp_neg_pi_atImInfty :
    Tendsto (fun z : ℍ ↦ Real.exp (-Real.pi * z.im)) atImInfty (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) Filter.tendsto_comap)

/-- Cusp limit `H₂(z) → 0` as `Im(z) → +∞`. -/
theorem tendsto_H2_atImInfty : Tendsto H2 atImInfty (𝓝 0) :=
  isBigO_exp_H2.trans_tendsto tendsto_exp_neg_pi_atImInfty

/-- Cusp limit `H₃(z) → 1` as `Im(z) → +∞`. -/
theorem tendsto_H3_atImInfty : Tendsto H3 atImInfty (𝓝 1) := by
  simpa using (isBigO_exp_H3_sub_one.trans_tendsto tendsto_exp_neg_pi_atImInfty).add_const (1 : ℂ)

/-- Cusp limit `H₄(z) → 1` as `Im(z) → +∞`. -/
theorem tendsto_H4_atImInfty : Tendsto H4 atImInfty (𝓝 1) := by
  simpa using (isBigO_exp_H4_sub_one.trans_tendsto tendsto_exp_neg_pi_atImInfty).add_const (1 : ℂ)

private lemma isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {L : ℂ}
    (hf : Tendsto f atImInfty (𝓝 L)) : IsBoundedAtImInfty f := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hev : ∀ᶠ z : ℍ in atImInfty, ‖f z - L‖ < 1 := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hf 1 zero_lt_one
  rw [UpperHalfPlane.atImInfty, eventually_comap] at hev
  obtain ⟨A, hA⟩ := eventually_atTop.mp hev
  refine ⟨‖L‖ + 1, A, fun z hz ↦ ?_⟩
  have hlt : ‖f z - L‖ < 1 := hA z.im hz z rfl
  rw [show f z = f z - L + L by ring]
  exact (norm_add_le _ _).trans (by linarith)

/-- Boundedness of `H₂` at `i∞`. -/
theorem isBoundedAtImInfty_H2 : IsBoundedAtImInfty H2 :=
  isBoundedAtImInfty_of_tendsto tendsto_H2_atImInfty

/-- Boundedness of `H₃` at `i∞`. -/
theorem isBoundedAtImInfty_H3 : IsBoundedAtImInfty H3 :=
  isBoundedAtImInfty_of_tendsto tendsto_H3_atImInfty

/-- Boundedness of `H₄` at `i∞`. -/
theorem isBoundedAtImInfty_H4 : IsBoundedAtImInfty H4 :=
  isBoundedAtImInfty_of_tendsto tendsto_H4_atImInfty

/-- Expression for `E₄` in terms of `H₂` and `H₄`: `E₄ = H₂² + H₂ H₄ + H₄²`. -/
theorem E4_eq_H2_H4 : (ModularForm.E₄ : ℍ → ℂ) = H2 ^ 2 + H2 * H4 + H4 ^ 2 := by
  have him : ∀ t : ℝ, ∀ ht : 0 < t,
      (ModularForm.E₄ (imagAxis t ht) : ℂ) =
        (H2 ^ 2 + H2 * H4 + H4 ^ 2) (imagAxis t ht) := by
    intro t ht
    set z := imagAxis t ht
    obtain ⟨e4, he4p, he4⟩ := isImagAxisPos_E4 t ht
    obtain ⟨x2, hx2p, hx2⟩ := isImagAxisPos_H2 t ht
    obtain ⟨x4, hx4p, hx4⟩ := isImagAxisPos_H4 t ht
    have hweb := TauCeti.ModularForm.siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three z
    rw [TauCeti.ModularForm.j_apply, discriminant_eq_eta_pow] at hweb
    set g₀ := TauCeti.ModularForm.siegelFunction ![0, 1 / 2] z
    have hη24 : ModularForm.eta (z : ℂ) ^ 24 ≠ 0 :=
      pow_ne_zero 24 (ModularForm.eta_ne_zero z.im_pos)
    have hH2 : H2 z = ModularForm.eta (z : ℂ) ^ 4 * g₀ ^ 4 := H2_eq_siegelFunction_mul_eta z
    have hdisc : ModularForm.eta (z : ℂ) ^ 24 =
        (1 / 256 : ℂ) * H2 z ^ 2 * (H2 z + H4 z) ^ 2 * H4 z ^ 2 := by
      have hd := congrFun discriminant_eq_H2_H4 z
      rw [discriminant_eq_eta_pow, Pi.smul_apply, smul_eq_mul] at hd
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply] at hd
      linear_combination hd
    have hcube : (ModularForm.E₄ z : ℂ) ^ 3 = (H2 z ^ 2 + H2 z * H4 z + H4 z ^ 2) ^ 3 := by
      have h1 : (g₀ ^ 12 + 16) ^ 3 * ModularForm.eta (z : ℂ) ^ 24 =
          (ModularForm.E₄ z : ℂ) ^ 3 * g₀ ^ 12 := by
        rw [hweb, mul_comm (_ / _), ← mul_div_assoc, div_mul_cancel₀ _ hη24, mul_comm]
      have h4 : (H2 z ^ 3 + 16 * ModularForm.eta (z : ℂ) ^ 12) ^ 3 =
          (ModularForm.E₄ z : ℂ) ^ 3 * H2 z ^ 3 := by
        calc (H2 z ^ 3 + 16 * ModularForm.eta (z : ℂ) ^ 12) ^ 3
            = (g₀ ^ 12 + 16) ^ 3 * ModularForm.eta (z : ℂ) ^ 24 *
                ModularForm.eta (z : ℂ) ^ 12 := by rw [hH2]; ring
          _ = (ModularForm.E₄ z : ℂ) ^ 3 * H2 z ^ 3 := by rw [h1, hH2]; ring
      have h5 : (16 * ModularForm.eta (z : ℂ) ^ 12) ^ 2 = (H2 z * (H2 z + H4 z) * H4 z) ^ 2 := by
        rw [show (16 * ModularForm.eta (z : ℂ) ^ 12) ^ 2 =
          256 * ModularForm.eta (z : ℂ) ^ 24 by ring, hdisc]; ring
      set r : ℝ := Real.exp (-2 * Real.pi * t) with hr
      have hr0 : 0 < r := Real.exp_pos _
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      obtain ⟨hp1, _⟩ := tprod_one_sub_pow_pos_and_lt_one hr0 hr1
      have hmult1 : Multipliable fun n : ℕ ↦ 1 - r ^ (n + 1) := by
        simpa using TauCeti.multipliable_one_sub_pow_mul (𝕜 := ℝ)
          (by simpa [Real.norm_of_nonneg hr0.le] using hr1) 1
      have hη_re : ModularForm.eta (z : ℂ) =
          ((Real.exp (-Real.pi * t / 12) * ∏' n : ℕ, (1 - r ^ (n + 1)) : ℝ) : ℂ) := by
        rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
        have he1 : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / 24) =
            (Real.exp (-Real.pi * t / 12) : ℂ) := by
          rw [coe_imagAxis, Complex.ofReal_exp]
          congr 1; push_cast; linear_combination (Real.pi * t / 12) * Complex.I_mul_I
        have he2 : (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n + 1))) =
            ((∏' n : ℕ, (1 - r ^ (n + 1)) : ℝ) : ℂ) := by
          rw [cexp_two_pi_I_imagAxis, ← hr]
          simpa using (hmult1.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
        rw [he1, he2]; push_cast; rfl
      have hη12_pos : 0 < 16 * (Real.exp (-Real.pi * t / 12) *
          ∏' n : ℕ, (1 - r ^ (n + 1))) ^ 12 := by positivity
      have hsq_real : (16 * (Real.exp (-Real.pi * t / 12) *
          ∏' n : ℕ, (1 - r ^ (n + 1))) ^ 12) ^ 2 = (x2 * (x2 + x4) * x4) ^ 2 := by
        rw [hη_re, show H2 z = x2 from hx2, show H4 z = x4 from hx4] at h5
        exact_mod_cast h5
      have h16 : 16 * ModularForm.eta (z : ℂ) ^ 12 = H2 z * (H2 z + H4 z) * H4 z := by
        have h_real := (sq_eq_sq₀ hη12_pos.le (by positivity)).mp hsq_real
        rw [hη_re, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, h_real,
          show H2 z = x2 from hx2, show H4 z = x4 from hx4]
        push_cast; rfl
      rw [h16] at h4
      have h8 : H2 z ^ 3 * (H2 z ^ 2 + H2 z * H4 z + H4 z ^ 2) ^ 3 =
          H2 z ^ 3 * (ModularForm.E₄ z : ℂ) ^ 3 := by linear_combination h4
      exact (mul_left_cancel₀ (pow_ne_zero 3 (H2_ne_zero z)) h8).symm
    have hcube_real : e4 ^ 3 = (x2 ^ 2 + x2 * x4 + x4 ^ 2) ^ 3 := by
      rw [show (ModularForm.E₄ z : ℂ) = e4 from he4, show H2 z = x2 from hx2,
        show H4 z = x4 from hx4] at hcube
      exact_mod_cast hcube
    have hreal : e4 = x2 ^ 2 + x2 * x4 + x4 ^ 2 :=
      (pow_left_inj₀ he4p.le (by positivity) (by norm_num : 3 ≠ 0)).mp hcube_real
    simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
    rw [show (ModularForm.E₄ z : ℂ) = e4 from he4, show H2 z = x2 from hx2,
      show H4 z = x4 from hx4]
    exact_mod_cast hreal
  have hmd : MDiff ((ModularForm.E₄ : ℍ → ℂ) - (H2 ^ 2 + H2 * H4 + H4 ^ 2)) :=
    ModularForm.E₄.holo'.sub ((mdifferentiable_H2.pow 2).add
      (mdifferentiable_H2.mul mdifferentiable_H4) |>.add (mdifferentiable_H4.pow 2))
  refine sub_eq_zero.mp (eq_zero_of_mdiff_of_imagAxis_atTop hmd ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact ⟨ht, sub_eq_zero.mpr (him t ht)⟩

/-- Symmetric expression `E₄ = (1 / 2) (H₂² + H₃² + H₄²)`. -/
theorem E4_eq_H2_H3_H4 :
    (ModularForm.E₄ : ℍ → ℂ) = (1 / 2 : ℂ) • (H2 ^ 2 + H3 ^ 2 + H4 ^ 2) := by
  rw [E4_eq_H2_H4, jacobi_theta_fourth_identity]
  ext z
  simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Expression for `E₆` in terms of `H₂` and `H₄`:
`E₆ = (1 / 2) (H₂ + 2 H₄) (2 H₂ + H₄) (H₄ - H₂)`. -/
theorem E6_eq_H2_H4 :
    (ModularForm.E₆ : ℍ → ℂ) =
      (1 / 2 : ℂ) • ((H2 + (2 : ℂ) • H4) * ((2 : ℂ) • H2 + H4) * (H4 - H2)) := by
  let R : ℍ → ℂ := (1 / 2 : ℂ) • ((H2 + (2 : ℂ) • H4) * ((2 : ℂ) • H2 + H4) * (H4 - H2))
  have hsq : ∀ z : ℍ, (ModularForm.E₆ z : ℂ) ^ 2 = R z ^ 2 := by
    intro z
    have hdisc_E := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
    have hE4 := congrFun E4_eq_H2_H4 z
    have hdisc_H := congrFun discriminant_eq_H2_H4 z
    simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, R] at hE4 hdisc_H ⊢
    rw [hdisc_H, hE4] at hdisc_E
    linear_combination 1728 * hdisc_E
  have hlim_E6 : Tendsto (fun z : ℍ ↦ (ModularForm.E₆ z : ℂ)) atImInfty (𝓝 1) := by
    have h := isBigO_exp_E6_sub_one.trans_tendsto
      (show Tendsto (fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im)) atImInfty (𝓝 0) from
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) Filter.tendsto_comap))
    simpa using h.add_const (1 : ℂ)
  have hlim_R : Tendsto R atImInfty (𝓝 1) := by
    have h1 := tendsto_H2_atImInfty.add (tendsto_H4_atImInfty.const_mul 2)
    have h2 := (tendsto_H2_atImInfty.const_mul 2).add tendsto_H4_atImInfty
    have h3 := tendsto_H4_atImInfty.sub tendsto_H2_atImInfty
    have hm : Tendsto (fun z : ℍ ↦ (1 / 2 : ℂ) *
        ((H2 z + 2 * H4 z) * (2 * H2 z + H4 z) * (H4 z - H2 z))) atImInfty (𝓝 1) := by
      simpa using ((h1.mul h2).mul h3).const_mul (1 / 2 : ℂ)
    exact hm.congr fun z ↦ by simp [R]
  have hne : ∀ᶠ z : ℍ in atImInfty, (ModularForm.E₆ z : ℂ) + R z ≠ 0 := by
    have hsum_lim : Tendsto (fun z : ℍ ↦ (ModularForm.E₆ z : ℂ) + R z) atImInfty (𝓝 2) := by
      simpa [one_add_one_eq_two] using hlim_E6.add hlim_R
    exact hsum_lim.eventually_ne (by norm_num)
  have hzero_atTop : ∀ᶠ t : ℝ in atTop,
      ∃ ht : 0 < t, ((ModularForm.E₆ : ℍ → ℂ) - R) (imagAxis t ht) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_imagAxis_atImInfty.eventually hne] with t ht hsum_ne
    simp only [ht, ↓reduceDIte] at hsum_ne
    refine ⟨ht, ?_⟩
    have h0 : ((ModularForm.E₆ (imagAxis t ht) : ℂ) - R (imagAxis t ht)) *
        ((ModularForm.E₆ (imagAxis t ht) : ℂ) + R (imagAxis t ht)) = 0 := by
      linear_combination hsq (imagAxis t ht)
    exact (mul_eq_zero.mp h0).resolve_right hsum_ne
  have hR_md : MDiff R :=
    (((mdifferentiable_H2.add (mdifferentiable_H4.const_smul (2 : ℂ))).mul
      ((mdifferentiable_H2.const_smul (2 : ℂ)).add mdifferentiable_H4)).mul
      (mdifferentiable_H4.sub mdifferentiable_H2)).const_smul (1 / 2 : ℂ)
  exact sub_eq_zero.mp
    (eq_zero_of_mdiff_of_imagAxis_atTop (ModularForm.E₆.holo'.sub hR_md) hzero_atTop)

/-- Symmetric expression `E₆ = (1 / 2) (H₂ + H₃) (H₃ + H₄) (H₄ - H₂)`. -/
theorem E6_eq_H2_H3_H4 :
    (ModularForm.E₆ : ℍ → ℂ) =
      (1 / 2 : ℂ) • ((H2 + H3) * (H3 + H4) * (H4 - H2)) := by
  rw [E6_eq_H2_H4, jacobi_theta_fourth_identity]
  ext z
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Lemniscatic special value `E₄(i) = 3 Γ(1/4)⁸ / (64 π⁶)`. -/
theorem E4_I_eq :
    (ModularForm.E₄ UpperHalfPlane.I : ℂ) =
      ((3 * Real.Gamma (1 / 4) ^ 8 / (64 * Real.pi ^ 6) : ℝ) : ℂ) := by
  have h3_re : H3 UpperHalfPlane.I = ((Real.jacobiTheta₃ 1 ^ 4 : ℝ) : ℂ) := by
    rw [H3_def, theta3_eq_jacobiTheta, UpperHalfPlane.coe_I, ← mul_one Complex.I,
      ← Complex.ofReal_one, ← Real.ofReal_jacobiTheta₃ one_pos, Complex.ofReal_pow]
  have h4_re : H4 UpperHalfPlane.I = ((Real.jacobiTheta₄ 1 ^ 4 : ℝ) : ℂ) := by
    have harg : (UpperHalfPlane.I : ℂ) + 1 = 1 + Complex.I * ((1 : ℝ) : ℂ) := by
      simp [UpperHalfPlane.coe_I, add_comm]
    rw [H4_def, theta4_eq_jacobiTheta_add_one, harg, ← Real.ofReal_jacobiTheta₄ 1,
      Complex.ofReal_pow]
  have hjac := congrFun jacobi_theta_fourth_identity UpperHalfPlane.I
  rw [Pi.add_apply, h3_re, h4_re] at hjac
  have h2_re : H2 UpperHalfPlane.I =
      ((Real.jacobiTheta₃ 1 ^ 4 - Real.jacobiTheta₄ 1 ^ 4 : ℝ) : ℂ) := by
    push_cast at hjac ⊢; linear_combination -hjac
  have hrel4 : Real.jacobiTheta₃ 1 ^ 4 = 2 * Real.jacobiTheta₄ 1 ^ 4 := by
    rw [show Real.jacobiTheta₃ 1 ^ 4 = (Real.jacobiTheta₃ 1 ^ 2) ^ 2 by ring,
      Real.jacobiTheta₃_one_sq_eq_sqrt_two_mul_jacobiTheta₄_one_sq, mul_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  have hpi_pow8 : (Real.pi ^ ((3 : ℝ) / 4)) ^ 8 = Real.pi ^ 6 := by
    rw [← Real.rpow_natCast (Real.pi ^ ((3 : ℝ) / 4)) 8, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hsqrt2_8 : (Real.sqrt 2) ^ 8 = 16 := by
    rw [show (Real.sqrt 2) ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hth3_8 : Real.jacobiTheta₃ 1 ^ 8 = Real.Gamma (1 / 4) ^ 8 / (16 * Real.pi ^ 6) := by
    rw [Real.jacobiTheta₃_one_eq_Gamma_one_fourth, div_pow, mul_pow, hsqrt2_8, hpi_pow8]
  have hth4_4 : Real.jacobiTheta₄ 1 ^ 4 = (1 / 2 : ℝ) * Real.jacobiTheta₃ 1 ^ 4 := by linarith
  rw [congrFun E4_eq_H2_H3_H4 UpperHalfPlane.I]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.pow_apply, smul_eq_mul, h2_re, h3_re, h4_re]
  have hreal_alg :
      (1 / 2 : ℝ) * ((Real.jacobiTheta₃ 1 ^ 4 - Real.jacobiTheta₄ 1 ^ 4) ^ 2 +
        (Real.jacobiTheta₃ 1 ^ 4) ^ 2 + (Real.jacobiTheta₄ 1 ^ 4) ^ 2) =
        3 * Real.Gamma (1 / 4) ^ 8 / (64 * Real.pi ^ 6) := by
    rw [hth4_4]; linear_combination (3 / 4 : ℝ) * hth3_8
  rw [← hreal_alg]; push_cast; ring

private lemma serreDerivative_pow_two (a : ℕ) {F : ℍ → ℂ} (hF : MDiff F) :
    serreDerivative (2 * (a : ℂ)) (F ^ a) =
      (a : ℂ) • (F ^ (a - 1) * serreDerivative 2 F) := by
  induction a with
  | zero =>
    rw [pow_zero, show (1 : ℍ → ℂ) = fun _ ↦ 1 from rfl]
    ext z; simp [serreDerivative_apply, normalizedDerivOfComplex_const]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, show 2 * ((n : ℂ) + 1) = 2 * (n : ℂ) + 2 by ring,
      pow_succ, serreDerivative_mul (2 * (n : ℂ)) 2 (hF.pow n) hF, ih]
    rcases n with _ | m
    · ext z; simp
    · ext z
      simp only [Nat.add_sub_cancel, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul, pow_succ, Nat.cast_add, Nat.cast_one]
      ring

private lemma serreDerivative_H2_and_H4_aux :
    serreDerivative 2 H2 = (1 / 6 : ℂ) • (H2 ^ 2 + (2 : ℂ) • (H2 * H4)) ∧
      serreDerivative 2 H4 = -(1 / 6 : ℂ) • ((2 : ℂ) • (H2 * H4) + H4 ^ 2) := by
  have him : ∀ t : ℝ, ∀ ht : 0 < t, H4 (imagAxis t ht) - H2 (imagAxis t ht) ≠ 0 →
      serreDerivative 2 H2 (imagAxis t ht) =
        (1 / 6 : ℂ) * (H2 (imagAxis t ht) ^ 2 + 2 * (H2 (imagAxis t ht) * H4 (imagAxis t ht))) ∧
      serreDerivative 2 H4 (imagAxis t ht) =
        -(1 / 6 : ℂ) *
          (2 * (H2 (imagAxis t ht) * H4 (imagAxis t ht)) + H4 (imagAxis t ht) ^ 2) := by
    intro t ht hdiff_ne
    set z := imagAxis t ht
    obtain ⟨x2, hx2p, hx2⟩ := isImagAxisPos_H2 t ht
    obtain ⟨x4, hx4p, hx4⟩ := isImagAxisPos_H4 t ht
    have h3_ne : H2 z + H4 z ≠ 0 := by
      have h := H3_ne_zero z; rwa [jacobi_theta_fourth_identity, Pi.add_apply] at h
    have h21_ne : 2 * H2 z + H4 z ≠ 0 := by
      rw [show H2 z = x2 from hx2, show H4 z = x4 from hx4]
      exact_mod_cast (by linarith : (2 * x2 + x4 : ℝ) ≠ 0)
    have h12_ne : H2 z + 2 * H4 z ≠ 0 := by
      rw [show H2 z = x2 from hx2, show H4 z = x4 from hx4]
      exact_mod_cast (by linarith : (x2 + 2 * x4 : ℝ) ≠ 0)
    have hE4_der : serreDerivative 4 (H2 ^ 2 + H2 * H4 + H4 ^ 2) z =
        (-3⁻¹ : ℂ) * ModularForm.E₆ z := by rw [← E4_eq_H2_H4, serreDerivative_E₄]; rfl
    have hH2_sq : serreDerivative 4 (H2 ^ 2) = (2 : ℂ) • (H2 * serreDerivative 2 H2) := by
      rw [show (4 : ℂ) = 2 * (2 : ℕ) by norm_num, serreDerivative_pow_two 2 mdifferentiable_H2,
        Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    have hH4_sq : serreDerivative 4 (H4 ^ 2) = (2 : ℂ) • (H4 * serreDerivative 2 H4) := by
      rw [show (4 : ℂ) = 2 * (2 : ℕ) by norm_num, serreDerivative_pow_two 2 mdifferentiable_H4,
        Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    have hH2H4 : serreDerivative 4 (H2 * H4) =
        serreDerivative 2 H2 * H4 + H2 * serreDerivative 2 H4 := by
      rw [show (4 : ℂ) = 2 + 2 by norm_num]
      exact serreDerivative_mul 2 2 mdifferentiable_H2 mdifferentiable_H4
    rw [serreDerivative_add 4 ((mdifferentiable_H2.pow 2).add
          (mdifferentiable_H2.mul mdifferentiable_H4)) (mdifferentiable_H4.pow 2),
        serreDerivative_add 4 (mdifferentiable_H2.pow 2)
          (mdifferentiable_H2.mul mdifferentiable_H4),
        hH2_sq, hH2H4, hH4_sq, E6_eq_H2_H4] at hE4_der
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul] at hE4_der
    let P : ℍ → ℂ := H2 * (H2 + H4) * H4
    have hP_md : MDiff P :=
      (mdifferentiable_H2.mul (mdifferentiable_H2.add mdifferentiable_H4)).mul mdifferentiable_H4
    have hdisc_P : ModularForm.discriminant = (1 / 256 : ℂ) • P ^ 2 := by
      rw [discriminant_eq_H2_H4]
      ext w; simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, P]; ring
    have hΔ_der : serreDerivative 12 ((1 / 256 : ℂ) • P ^ 2) z = 0 := by
      rw [← hdisc_P, serreDerivative_discriminant]; rfl
    rw [serreDerivative_smul 12 _ (hP_md.pow 2), show (12 : ℂ) = 6 + 6 by norm_num, pow_two,
      serreDerivative_mul 6 6 hP_md hP_md] at hΔ_der
    simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul] at hΔ_der
    have hP_ne : P z ≠ 0 := mul_ne_zero (mul_ne_zero (H2_ne_zero z) h3_ne) (H4_ne_zero z)
    have hP_der0 : serreDerivative 6 P z = 0 := by
      have h2P : (1 / 128 : ℂ) * P z * serreDerivative 6 P z = 0 := by linear_combination hΔ_der
      exact (mul_eq_zero.mp h2P).resolve_left (mul_ne_zero (by norm_num) hP_ne)
    have hP_expand : serreDerivative 6 P =
        (serreDerivative 2 H2 * (H2 + H4) + H2 * (serreDerivative 2 H2 + serreDerivative 2 H4)) *
          H4 + H2 * (H2 + H4) * serreDerivative 2 H4 := by
      dsimp only [P]
      rw [show (6 : ℂ) = 4 + 2 by norm_num, serreDerivative_mul 4 2
          (mdifferentiable_H2.mul (mdifferentiable_H2.add mdifferentiable_H4)) mdifferentiable_H4,
        show (4 : ℂ) = 2 + 2 by norm_num,
        serreDerivative_mul 2 2 mdifferentiable_H2 (mdifferentiable_H2.add mdifferentiable_H4),
        serreDerivative_add 2 mdifferentiable_H2 mdifferentiable_H4]
    rw [hP_expand] at hP_der0
    simp only [Pi.add_apply, Pi.mul_apply] at hP_der0
    have helim2 : (2 * H2 z + H4 z) * (H4 z - H2 z) *
        (serreDerivative 2 H2 z - (1 / 6 : ℂ) * (H2 z ^ 2 + 2 * (H2 z * H4 z))) = 0 := by
      linear_combination hP_der0 - H2 z * hE4_der
    have helim4 : (H2 z + 2 * H4 z) * (H4 z - H2 z) *
        (serreDerivative 2 H4 z - (-(1 / 6 : ℂ) * (2 * (H2 z * H4 z) + H4 z ^ 2))) = 0 := by
      linear_combination H4 z * hE4_der - hP_der0
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp helim2).resolve_left (mul_ne_zero h21_ne hdiff_ne)),
      sub_eq_zero.mp ((mul_eq_zero.mp helim4).resolve_left (mul_ne_zero h12_ne hdiff_ne))⟩
  have hdiff_lim : Tendsto (fun z : ℍ ↦ H4 z - H2 z) atImInfty (𝓝 1) := by
    simpa using tendsto_H4_atImInfty.sub tendsto_H2_atImInfty
  have hev_ne : ∀ᶠ t : ℝ in atTop,
      ∀ ht : 0 < t, H4 (imagAxis t ht) - H2 (imagAxis t ht) ≠ 0 := by
    filter_upwards [tendsto_imagAxis_atImInfty.eventually
      (hdiff_lim.eventually_ne one_ne_zero)] with t ht_ev ht
    simpa [ht] using ht_ev
  have hmd2 : MDiff (serreDerivative 2 H2 - (1 / 6 : ℂ) • (H2 ^ 2 + (2 : ℂ) • (H2 * H4))) :=
    (serreDerivative_mdifferentiable 2 mdifferentiable_H2).sub
      (((mdifferentiable_H2.pow 2).add
        ((mdifferentiable_H2.mul mdifferentiable_H4).const_smul 2)).const_smul _)
  have hmd4 : MDiff (serreDerivative 2 H4 - -(1 / 6 : ℂ) • ((2 : ℂ) • (H2 * H4) + H4 ^ 2)) :=
    (serreDerivative_mdifferentiable 2 mdifferentiable_H4).sub
      ((((mdifferentiable_H2.mul mdifferentiable_H4).const_smul 2).add
        (mdifferentiable_H4.pow 2)).const_smul _)
  constructor
  · refine sub_eq_zero.mp (eq_zero_of_mdiff_of_imagAxis_atTop hmd2 ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ne] with t ht hne
    exact ⟨ht, sub_eq_zero.mpr (him t ht (hne ht)).1⟩
  · refine sub_eq_zero.mp (eq_zero_of_mdiff_of_imagAxis_atTop hmd4 ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ne] with t ht hne
    exact ⟨ht, sub_eq_zero.mpr (him t ht (hne ht)).2⟩

/-- Weight-`2` Serre derivative of `H₂`: `∂₂ H₂ = (1 / 6) (H₂² + 2 H₂ H₄)`. -/
theorem serreDerivative_H2 :
    serreDerivative 2 H2 = (1 / 6 : ℂ) • (H2 ^ 2 + (2 : ℂ) • (H2 * H4)) :=
  serreDerivative_H2_and_H4_aux.1

/-- Weight-`2` Serre derivative of `H₄`: `∂₂ H₄ = -(1 / 6) (2 H₂ H₄ + H₄²)`. -/
theorem serreDerivative_H4 :
    serreDerivative 2 H4 = -(1 / 6 : ℂ) • ((2 : ℂ) • (H2 * H4) + H4 ^ 2) :=
  serreDerivative_H2_and_H4_aux.2

/-- Weight-`2` Serre derivative of `H₃`: `∂₂ H₃ = (1 / 6) (H₂² - H₄²)`. -/
theorem serreDerivative_H3 :
    serreDerivative 2 H3 = (1 / 6 : ℂ) • (H2 ^ 2 - H4 ^ 2) := by
  rw [jacobi_theta_fourth_identity, serreDerivative_add 2 mdifferentiable_H2 mdifferentiable_H4,
    serreDerivative_H2, serreDerivative_H4]; ext z
  simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Serre derivative of theta monomials `H₂ᵃ H₄ᵇ`:
`∂_{2a + 2b} (H₂ᵃ H₄ᵇ) = (1 / 6) H₂ᵃ H₄ᵇ ((a - 2b) H₂ + (2a - b) H₄)`. -/
theorem serreDerivative_H2_pow_mul_H4_pow (a b : ℕ) :
    serreDerivative (2 * (a : ℂ) + 2 * (b : ℂ)) (H2 ^ a * H4 ^ b) =
      (1 / 6 : ℂ) • (H2 ^ a * H4 ^ b *
        (((a : ℂ) - 2 * (b : ℂ)) • H2 + (2 * (a : ℂ) - (b : ℂ)) • H4)) := by
  rw [serreDerivative_mul (2 * (a : ℂ)) (2 * (b : ℂ))
      (mdifferentiable_H2.pow a) (mdifferentiable_H4.pow b),
    serreDerivative_pow_two a mdifferentiable_H2, serreDerivative_pow_two b mdifferentiable_H4,
    serreDerivative_H2, serreDerivative_H4]; ext z
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  rcases a with _ | a' <;> rcases b with _ | b'
  · simp
  all_goals
    simp only [Nat.add_sub_cancel, pow_zero, pow_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    ring

private noncomputable def thetaEntryPair (a b c d : ZMod 2) : (ℍ → ℂ) × (ℍ → ℂ) :=
  if a = 1 then
    if b = 0 then (if c = 0 then (H2, H4) else (H3, -H4))
    else (if c = 0 then (-H2, H3) else (H4, -H3))
  else
    if d = 0 then (-H4, -H2) else (-H3, H2)

private noncomputable def thetaMod2Pair (A : SL(2, ZMod 2)) : (ℍ → ℂ) × (ℍ → ℂ) :=
  thetaEntryPair (A 0 0) (A 0 1) (A 1 0) (A 1 1)

private lemma mul_entry_eq (A B : SL(2, ZMod 2)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.1 * B.1) i j = _; rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma thetaMod2Pair_slash_gen {g : SL(2, ℤ)} (hg : g = ModularGroup.S ∨ g = ModularGroup.T)
    (A : SL(2, ZMod 2)) :
    let φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 2))
    ((thetaMod2Pair A).1 ∣[(2 : ℤ)] g, (thetaMod2Pair A).2 ∣[(2 : ℤ)] g) =
      thetaMod2Pair (A * φ g) := by
  dsimp only [thetaMod2Pair]
  set φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 2))
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.prop
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hg with rfl | rfl
  · have hs : (φ ModularGroup.S) 0 0 = 0 ∧ (φ ModularGroup.S) 0 1 = 1 ∧
        (φ ModularGroup.S) 1 0 = 1 ∧ (φ ModularGroup.S) 1 1 = 0 := by decide
    simp only [mul_entry_eq, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, mul_zero, mul_one, zero_add,
      add_zero]
    generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d at hdet ⊢
    rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
      rcases hZ2 c with rfl | rfl <;> rcases hZ2 d with rfl | rfl
    all_goals first | (exfalso; revert hdet; decide) |
      simp [thetaEntryPair, H2_slash_S, H3_slash_S, H4_slash_S, SlashAction.neg_slash]
  · have ht : (φ ModularGroup.T) 0 0 = 1 ∧ (φ ModularGroup.T) 0 1 = 1 ∧
        (φ ModularGroup.T) 1 0 = 0 ∧ (φ ModularGroup.T) 1 1 = 1 := by decide
    simp only [mul_entry_eq, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, mul_zero, mul_one, add_zero]
    generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d at hdet ⊢
    rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
      rcases hZ2 c with rfl | rfl <;> rcases hZ2 d with rfl | rfl
    all_goals first | (exfalso; revert hdet; decide) |
      simp [thetaEntryPair, h11, H2_slash_T, H3_slash_T, H4_slash_T, SlashAction.neg_slash]

private lemma thetaMod2Pair_eq_slash (γ : SL(2, ℤ)) :
    let φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 2))
    (H2 ∣[(2 : ℤ)] γ, H4 ∣[(2 : ℤ)] γ) = thetaMod2Pair (φ γ) := by
  dsimp only
  set φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 2))
  have hgen : ∀ g : SL(2, ℤ), ∀ A : SL(2, ZMod 2),
      ((thetaMod2Pair A).1 ∣[(2 : ℤ)] g, (thetaMod2Pair A).2 ∣[(2 : ℤ)] g) =
        thetaMod2Pair (A * φ g) := by
    intro g
    have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · exact fun _ hx A ↦ thetaMod2Pair_slash_gen hx A
    · exact fun A ↦ by simp [SlashAction.slash_one]
    · intro x y _ _ ihx ihy A
      rw [SlashAction.slash_mul, SlashAction.slash_mul,
        show (thetaMod2Pair A).1 ∣[(2 : ℤ)] x = (thetaMod2Pair (A * φ x)).1 from
          congrArg Prod.fst (ihx A),
        show (thetaMod2Pair A).2 ∣[(2 : ℤ)] x = (thetaMod2Pair (A * φ x)).2 from
          congrArg Prod.snd (ihx A),
        ihy (A * φ x), map_mul, mul_assoc]
    · intro x _ ih A
      have h1 := ih (A * φ x⁻¹)
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h1
      rw [← h1]; dsimp only
      rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, mul_inv_cancel,
        SlashAction.slash_one, SlashAction.slash_one]
  have h := hgen γ 1
  rwa [one_mul, show thetaMod2Pair 1 = (H2, H4) by simp [thetaMod2Pair, thetaEntryPair]] at h

private lemma isBoundedAtImInfty_slash_two (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (H2 ∣[(2 : ℤ)] γ) ∧
      IsBoundedAtImInfty (H3 ∣[(2 : ℤ)] γ) ∧
      IsBoundedAtImInfty (H4 ∣[(2 : ℤ)] γ) := by
  have hp := thetaMod2Pair_eq_slash γ
  have h2 : H2 ∣[(2 : ℤ)] γ = (thetaMod2Pair _).1 := congrArg Prod.fst hp
  have h4 : H4 ∣[(2 : ℤ)] γ = (thetaMod2Pair _).2 := congrArg Prod.snd hp
  dsimp only [thetaMod2Pair, thetaEntryPair] at h2 h4
  have hpair : IsBoundedAtImInfty (H2 ∣[(2 : ℤ)] γ) ∧
      IsBoundedAtImInfty (H4 ∣[(2 : ℤ)] γ) ∧
      IsBoundedAtImInfty (H2 ∣[(2 : ℤ)] γ + H4 ∣[(2 : ℤ)] γ) := by
    rw [h2, h4]
    have h24 : H2 + H4 = H3 := jacobi_theta_fourth_identity.symm
    have h34 : H3 + -H4 = H2 := by rw [jacobi_theta_fourth_identity]; abel
    have h23 : -H2 + H3 = H4 := by rw [jacobi_theta_fourth_identity]; abel
    have h43 : H4 + -H3 = -H2 := by rw [jacobi_theta_fourth_identity]; abel
    have hm42 : -H4 + -H2 = -H3 := by rw [jacobi_theta_fourth_identity]; abel
    have hm32 : -H3 + H2 = -H4 := by rw [jacobi_theta_fourth_identity]; abel
    split_ifs
    · exact ⟨isBoundedAtImInfty_H2, isBoundedAtImInfty_H4, h24 ▸ isBoundedAtImInfty_H3⟩
    · exact ⟨isBoundedAtImInfty_H3, isBoundedAtImInfty_H4.neg, h34 ▸ isBoundedAtImInfty_H2⟩
    · exact ⟨isBoundedAtImInfty_H2.neg, isBoundedAtImInfty_H3, h23 ▸ isBoundedAtImInfty_H4⟩
    · exact ⟨isBoundedAtImInfty_H4, isBoundedAtImInfty_H3.neg, h43 ▸ isBoundedAtImInfty_H2.neg⟩
    · exact ⟨isBoundedAtImInfty_H4.neg, isBoundedAtImInfty_H2.neg, hm42 ▸ isBoundedAtImInfty_H3.neg⟩
    · exact ⟨isBoundedAtImInfty_H3.neg, isBoundedAtImInfty_H2, hm32 ▸ isBoundedAtImInfty_H4.neg⟩
  refine ⟨hpair.1, ?_, hpair.2.1⟩
  rw [jacobi_theta_fourth_identity, SlashAction.add_slash]
  exact hpair.2.2

/-- Weight-`2` slash invariance of `H₂, H₃, H₄` under `Γ(2)`. -/
theorem H2_H3_H4_slash_of_mem_Gamma_two {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 2) :
    H2 ∣[(2 : ℤ)] γ = H2 ∧ H3 ∣[(2 : ℤ)] γ = H3 ∧ H4 ∣[(2 : ℤ)] γ = H4 := by
  have hker : Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 2)) γ = 1 :=
    CongruenceSubgroup.Gamma_mem'.mp hγ
  have hp := thetaMod2Pair_eq_slash γ
  dsimp only at hp
  rw [hker, show thetaMod2Pair 1 = (H2, H4) by simp [thetaMod2Pair, thetaEntryPair]] at hp
  have h2 := congrArg Prod.fst hp
  have h4 := congrArg Prod.snd hp
  dsimp only at h2 h4
  refine ⟨h2, ?_, h4⟩
  rw [jacobi_theta_fourth_identity, SlashAction.add_slash, h2, h4]

/-- `H₂` as a weight-`2` modular form on `Γ(2)`. -/
@[nolint defsWithUnderscore]
noncomputable def H2ModularForm :
    ModularForm ((CongruenceSubgroup.Gamma 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 where
  toFun := H2
  slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact (H2_H3_H4_slash_of_mem_Gamma_two hγ).1
  holo' := mdifferentiable_H2
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)]
    exact fun γ _ ↦ (isBoundedAtImInfty_slash_two γ).1

/-- `H₃` as a weight-`2` modular form on `Γ(2)`. -/
@[nolint defsWithUnderscore]
noncomputable def H3ModularForm :
    ModularForm ((CongruenceSubgroup.Gamma 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 where
  toFun := H3
  slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact (H2_H3_H4_slash_of_mem_Gamma_two hγ).2.1
  holo' := mdifferentiable_H3
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)]
    exact fun γ _ ↦ (isBoundedAtImInfty_slash_two γ).2.1

/-- `H₄` as a weight-`2` modular form on `Γ(2)`. -/
@[nolint defsWithUnderscore]
noncomputable def H4ModularForm :
    ModularForm ((CongruenceSubgroup.Gamma 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 where
  toFun := H4
  slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact (H2_H3_H4_slash_of_mem_Gamma_two hγ).2.2
  holo' := mdifferentiable_H4
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)]
    exact fun γ _ ↦ (isBoundedAtImInfty_slash_two γ).2.2

@[simp]
theorem coe_H2ModularForm : (H2ModularForm : ℍ → ℂ) = H2 := (rfl)

theorem H2ModularForm_apply (z : ℍ) : H2ModularForm z = H2 z := (rfl)

@[simp]
theorem coe_H3ModularForm : (H3ModularForm : ℍ → ℂ) = H3 := (rfl)

theorem H3ModularForm_apply (z : ℍ) : H3ModularForm z = H3 z := (rfl)

@[simp]
theorem coe_H4ModularForm : (H4ModularForm : ℍ → ℂ) = H4 := (rfl)

theorem H4ModularForm_apply (z : ℍ) : H4ModularForm z = H4 z := (rfl)

/-- Membership `H₂ ∈ QM₂⁰(Γ(2))`. -/
theorem H2_mem_quasiModularSubmodule :
    H2 ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 2 0 :=
  ModularForm.mem_quasiModularSubmodule_zero_iff.mpr ⟨H2ModularForm, rfl⟩

/-- Membership `H₃ ∈ QM₂⁰(Γ(2))`. -/
theorem H3_mem_quasiModularSubmodule :
    H3 ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 2 0 :=
  ModularForm.mem_quasiModularSubmodule_zero_iff.mpr ⟨H3ModularForm, rfl⟩

/-- Membership `H₄ ∈ QM₂⁰(Γ(2))`. -/
theorem H4_mem_quasiModularSubmodule :
    H4 ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma 2) 2 0 :=
  ModularForm.mem_quasiModularSubmodule_zero_iff.mpr ⟨H4ModularForm, rfl⟩

end JacobiThetaIdentities

end Papers.arxiv_2406_14659
