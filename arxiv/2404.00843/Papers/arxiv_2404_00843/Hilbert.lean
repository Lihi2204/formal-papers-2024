module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Landau's converse to
   H\" older's inequality", arXiv:2404.00843, https://arxiv.org/abs/2404.00843. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SequenceSpace.HolderConverse
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Hilbert's Inequality, the Hardy–Hilbert Inequality, and the Converse Problem

This module formalizes Appendix B of Melvyn B. Nathanson's *Landau's converse to Hölder's
inequality* (`arXiv:2404.00843`), together with a negative resolution to the converse problem
posed at the end of Appendix B, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_00843.sin_pi_div_eq_sin_pi_div_conj`: Symmetry
  `sin (π / p) = sin (π / q)` for Hölder conjugate exponents `p, q`.
* `Papers.arxiv_2404_00843.integral_one_div_one_add_mul_rpow`: Evaluation of the Mellin-type
  kernel integral `∫ t in (0, ∞), 1 / ((1 + t) * t ^ (p * λ)) = π / sin (π * p * λ)` for
  `0 < λ < 1 / p`.
* `Papers.arxiv_2404_00843.hardy_hilbert_summable`,
  `Papers.arxiv_2404_00843.hardy_hilbert_inequality_le`,
  `Papers.arxiv_2404_00843.norm_hardy_hilbert_inequality_le`,
  `Papers.arxiv_2404_00843.hardy_hilbert_inequality`,
  `Papers.arxiv_2404_00843.hardy_hilbert_inequality_strict`,
  `Papers.arxiv_2404_00843.hardy_hilbert_constant_sharp`:
  The discrete Hardy–Hilbert inequality, its repaired strict form on nonzero sequences, and
  sharpness of the constant `π / sin (π / p)`.
* `Papers.arxiv_2404_00843.hilbert_inequality_le`,
  `Papers.arxiv_2404_00843.norm_hilbert_inequality_le`,
  `Papers.arxiv_2404_00843.hilbert_inequality`,
  `Papers.arxiv_2404_00843.hilbert_constant_sharp`:
  Hilbert's inequality for `ℓ^2` sequences, its repaired strict form on nonzero sequences, and
  sharpness of the constant `π`.
* `Papers.arxiv_2404_00843.hilbert_converse_counterexample` and
  `Papers.arxiv_2404_00843.hilbert_converse_false`:
  Negative resolution showing that convergence of the Hilbert bilinear series against all
  `b ∈ ℓ^q` does not imply `a ∈ ℓ^p`, witnessed by the dyadic indicator sequence.
* `Papers.arxiv_2404_00843.hilbert_nonvacuity_witness`:
  Concrete nonzero `lp` and dyadic witness verifying joint satisfiability of the main hypotheses.

## Source correspondence

* Appendix B of `arXiv:2404.00843`:
  - Kernel identities: `sin_pi_div_eq_sin_pi_div_conj`, `integral_one_div_one_add_mul_rpow`.
  - Hardy–Hilbert inequality and sharpness: `hardy_hilbert_summable`,
    `hardy_hilbert_inequality_le`, `norm_hardy_hilbert_inequality_le`,
    `hardy_hilbert_inequality`, `hardy_hilbert_inequality_strict`, `hardy_hilbert_constant_sharp`.
  - Hilbert's inequality and sharpness: `hilbert_inequality_le`, `norm_hilbert_inequality_le`,
    `hilbert_inequality`, `hilbert_constant_sharp`.
  - Open converse problem (resolved negatively): `hilbert_converse_counterexample`,
    `hilbert_converse_false`.
-/

public section

namespace Papers.arxiv_2404_00843

open Filter Topology
open scoped ENNReal BigOperators

/-! ### Kernel identities -/

/-- Symmetry of the sine factor for Hölder conjugate exponents: `sin (π / p) = sin (π / q)`
whenever `1 / p + 1 / q = 1` with `p, q > 1`. -/
theorem sin_pi_div_eq_sin_pi_div_conj {p q : ℝ} (hpq : p.HolderConjugate q) :
    Real.sin (Real.pi / p) = Real.sin (Real.pi / q) := by
  have hpip : Real.pi / p = Real.pi - Real.pi / q := by
    calc Real.pi / p = Real.pi * p⁻¹ := div_eq_mul_inv _ _
      _ = Real.pi * (1 - q⁻¹) := by rw [← hpq.symm.one_sub_inv]
      _ = Real.pi - Real.pi / q := by ring
  rw [hpip, Real.sin_pi_sub]

/-- Evaluation of the Hilbert-kernel integral
`∫ t in (0, ∞), 1 / ((1 + t) * t ^ (p * lam)) = π / sin (π * (p * lam))`
for `p > 0` and `0 < lam < 1 / p`. -/
theorem integral_one_div_one_add_mul_rpow {p lam : ℝ} (hp : 0 < p) (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / p) :
    ∫ t in Set.Ioi (0 : ℝ), 1 / ((1 + t) * t ^ (p * lam)) =
      Real.pi / Real.sin (Real.pi * (p * lam)) := by
  have hplam0 : 0 < p * lam := mul_pos hp hlam0
  have hplam1 : p * lam < 1 := by
    calc p * lam < p * (1 / p) := mul_lt_mul_of_pos_left hlam1 hp
      _ = 1 := mul_one_div_cancel hp.ne'
  let s : ℝ := 1 - p * lam
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have heq : Set.EqOn (fun t : ℝ ↦ 1 / ((1 + t) * t ^ (p * lam)))
      (fun t : ℝ ↦ t ^ (s - 1) / (t + 1)) (Set.Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hpow : t ^ (s - 1) = (t ^ (p * lam))⁻¹ := by
      rw [show s - 1 = -(p * lam) by dsimp [s]; ring, Real.rpow_neg ht_pos.le]
    dsimp only
    rw [hpow]
    field_simp [(Real.rpow_pos_of_pos ht_pos (p * lam)).ne', (add_pos one_pos ht_pos).ne']
    rw [add_comm t 1]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
    TauCeti.integral_rpow_div_add s 1 hs0 hs1 one_pos, Real.one_rpow, one_mul,
    show Real.pi * s = Real.pi - Real.pi * (p * lam) by dsimp [s]; ring, Real.sin_pi_sub]

/-! ### Hardy–Hilbert inequality -/

private lemma lp_norm_eq_tsum_rpow_real {p : ℝ} (hp : 0 < p)
    (a : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p))
    (ha_nonneg : ∀ m, 0 ≤ a m) :
    ‖a‖ = (∑' m : ℕ+, a m ^ p) ^ (1 / p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := hp_toReal.symm ▸ hp
  rw [lp.norm_eq_tsum_rpow hp_pos, hp_toReal]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [Real.norm_of_nonneg (ha_nonneg m)]

/-- Unconditional double summability of the Hardy–Hilbert series
`‖a m‖ * ‖b n‖ / (m + n)` over `ℕ+ × ℕ+` for Hölder conjugate exponents `p, q`. -/
theorem hardy_hilbert_summable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    Summable fun mn : ℕ+ × ℕ+ ↦ ‖a mn.1‖ * ‖b mn.2‖ / ((mn.1 : ℝ) + mn.2) :=
  SequenceSpace.summable_hardyHilbert hpq a b

/-- Non-strict discrete Hardy–Hilbert inequality over an `RCLike` scalar field:
`∑' m, ∑' n, ‖a m‖ * ‖b n‖ / (m + n) ≤ (π / sin (π / p)) * ‖a‖ * ‖b‖`. -/
theorem hardy_hilbert_inequality_le {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + n)) ≤
      (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ :=
  SequenceSpace.tsum_hardyHilbert_le hpq a b

/-- Scalar bilinear norm form of the discrete Hardy–Hilbert inequality over an `RCLike` field:
`‖∑' m, ∑' n, a m * b n / (m + n)‖ ≤ (π / sin (π / p)) * ‖a‖ * ‖b‖`. -/
theorem norm_hardy_hilbert_inequality_le {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    ‖∑' m : ℕ+, ∑' n : ℕ+, a m * b n / (((m : ℝ) + n : ℝ) : 𝕜)‖ ≤
      (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ :=
  SequenceSpace.norm_tsum_hardyHilbert_le hpq a b

/-- Strict discrete Hardy–Hilbert inequality for nonzero nonnegative real sequences
`a ∈ ℓ^p(ℕ_+)` and `b ∈ ℓ^q(ℕ_+)`. -/
theorem hardy_hilbert_inequality {p q : ℝ} (hpq : p.HolderConjugate q)
    {a : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p)}
    {b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q)}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha_nonneg : ∀ m, 0 ≤ a m) (hb_nonneg : ∀ n, 0 ≤ b n) :
    (∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n)) <
      (Real.pi / Real.sin (Real.pi / p)) * (∑' m : ℕ+, a m ^ p) ^ (1 / p) *
        (∑' n : ℕ+, b n ^ q) ^ (1 / q) := by
  have hlt := SequenceSpace.tsum_hardyHilbert_lt hpq ha0 hb0
  have ha_norm : ‖a‖ = (∑' m : ℕ+, a m ^ p) ^ (1 / p) :=
    lp_norm_eq_tsum_rpow_real hpq.pos a ha_nonneg
  have hb_norm : ‖b‖ = (∑' n : ℕ+, b n ^ q) ^ (1 / q) :=
    lp_norm_eq_tsum_rpow_real hpq.symm.pos b hb_nonneg
  have hterm (m n : ℕ+) : ‖a m‖ * ‖b n‖ / ((m : ℝ) + n) = a m * b n / ((m : ℝ) + n) := by
    rw [Real.norm_of_nonneg (ha_nonneg m), Real.norm_of_nonneg (hb_nonneg n)]
  simp_rw [hterm] at hlt
  rwa [ha_norm, hb_norm] at hlt

/-- Strict discrete Hardy–Hilbert inequality over an `RCLike` scalar field for nonzero
sequences `a ∈ ℓ^p(ℕ_+, 𝕜)` and `b ∈ ℓ^q(ℕ_+, 𝕜)`. -/
theorem hardy_hilbert_inequality_strict {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    {a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)}
    {b : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + n)) <
      (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ * ‖b‖ :=
  SequenceSpace.tsum_hardyHilbert_lt hpq ha0 hb0

/-- Sharpness of the Hardy–Hilbert constant `π / sin (π / p)` on nonzero nonnegative real
sequences in `ℓ^p(ℕ_+) × ℓ^q(ℕ_+)`. -/
theorem hardy_hilbert_constant_sharp {p q C : ℝ} (hpq : p.HolderConjugate q)
    (hC : C < Real.pi / Real.sin (Real.pi / p)) :
    ∃ (a : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p))
      (b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q)),
      a ≠ 0 ∧ b ≠ 0 ∧ (∀ m, 0 ≤ a m) ∧ (∀ n, 0 ≤ b n) ∧
        C * (∑' m : ℕ+, a m ^ p) ^ (1 / p) * (∑' n : ℕ+, b n ^ q) ^ (1 / q) <
          ∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n) := by
  obtain ⟨a₀, b₀, ha₀_ne, hb₀_ne, hlt⟩ := SequenceSpace.tsum_hardyHilbert_constant_sharp hpq hC
  let a : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p) :=
    ⟨fun m ↦ ‖a₀ m‖, (lp.memℓp a₀).mono' fun m ↦ (norm_norm (a₀ m)).le⟩
  let b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q) :=
    ⟨fun n ↦ ‖b₀ n‖, (lp.memℓp b₀).mono' fun n ↦ (norm_norm (b₀ n)).le⟩
  have ha_nonneg : ∀ m, 0 ≤ a m := fun m ↦ norm_nonneg (a₀ m)
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n ↦ norm_nonneg (b₀ n)
  have ha_ne : a ≠ 0 := by
    intro h0
    apply ha₀_ne
    ext m
    have hm : ‖a₀ m‖ = 0 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p) ↦ f m) h0
    exact norm_eq_zero.mp hm
  have hb_ne : b ≠ 0 := by
    intro h0
    apply hb₀_ne
    ext n
    have hn : ‖b₀ n‖ = 0 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q) ↦ f n) h0
    exact norm_eq_zero.mp hn
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hpq.nonneg
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.nonneg
  have ha_norm : (∑' m : ℕ+, a m ^ p) ^ (1 / p) = ‖a₀‖ := by
    have h := lp.norm_eq_tsum_rpow (hp_toReal.symm ▸ hpq.pos) a₀
    rw [hp_toReal] at h
    exact h.symm
  have hb_norm : (∑' n : ℕ+, b n ^ q) ^ (1 / q) = ‖b₀‖ := by
    have h := lp.norm_eq_tsum_rpow (hq_toReal.symm ▸ hpq.symm.pos) b₀
    rw [hq_toReal] at h
    exact h.symm
  refine ⟨a, b, ha_ne, hb_ne, ha_nonneg, hb_nonneg, ?_⟩
  simpa only [ha_norm, hb_norm] using hlt

/-! ### Hilbert's inequality -/

private noncomputable def lpTwoToOfReal {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (a : lp (fun _ : ℕ+ ↦ 𝕜) 2) : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal 2) where
  val := a
  property := by
    have hp2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    exact hp2 ▸ lp.memℓp a

private noncomputable def lpOfRealTwoToTwo {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal 2)) : lp (fun _ : ℕ+ ↦ 𝕜) 2 where
  val := a
  property := by
    have hp2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    exact hp2.symm ▸ lp.memℓp a

private lemma norm_lpTwoToOfReal {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (a : lp (fun _ : ℕ+ ↦ 𝕜) 2) : ‖lpTwoToOfReal a‖ = ‖a‖ := by
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2_ofReal : (ENNReal.ofReal 2).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow (by rw [h2_ofReal]; norm_num),
    lp.norm_eq_tsum_rpow (by rw [h2_toReal]; norm_num), h2_ofReal, h2_toReal]
  rfl

private lemma lpTwoToOfReal_ne_zero {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {a : lp (fun _ : ℕ+ ↦ 𝕜) 2} (ha : a ≠ 0) : lpTwoToOfReal a ≠ 0 := by
  intro h0
  apply ha
  ext m
  exact congrArg (fun f : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal 2) ↦ f m) h0

/-- Non-strict Hilbert inequality over an `RCLike` scalar field:
`∑' m, ∑' n, ‖a m‖ * ‖b n‖ / (m + n) ≤ π * ‖a‖ * ‖b‖`. -/
theorem hilbert_inequality_le {𝕜 : Type*} [RCLike 𝕜]
    (a b : lp (fun _ : ℕ+ ↦ 𝕜) 2) :
    (∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + n)) ≤ Real.pi * ‖a‖ * ‖b‖ := by
  have h := hardy_hilbert_inequality_le Real.HolderConjugate.two_two
    (lpTwoToOfReal a) (lpTwoToOfReal b)
  rw [Real.sin_pi_div_two, div_one, norm_lpTwoToOfReal, norm_lpTwoToOfReal] at h
  exact h

/-- Scalar bilinear norm form of Hilbert's inequality over an `RCLike` field:
`‖∑' m, ∑' n, a m * b n / (m + n)‖ ≤ π * ‖a‖ * ‖b‖`. -/
theorem norm_hilbert_inequality_le {𝕜 : Type*} [RCLike 𝕜]
    (a b : lp (fun _ : ℕ+ ↦ 𝕜) 2) :
    ‖∑' m : ℕ+, ∑' n : ℕ+, a m * b n / (((m : ℝ) + n : ℝ) : 𝕜)‖ ≤ Real.pi * ‖a‖ * ‖b‖ := by
  have h := norm_hardy_hilbert_inequality_le Real.HolderConjugate.two_two
    (lpTwoToOfReal a) (lpTwoToOfReal b)
  rw [Real.sin_pi_div_two, div_one, norm_lpTwoToOfReal, norm_lpTwoToOfReal] at h
  exact h

/-- Strict Hilbert inequality for nonzero real sequences `a, b ∈ ℓ^2(ℕ_+)`. -/
theorem hilbert_inequality {a b : lp (fun _ : ℕ+ ↦ ℝ) 2} (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n)) <
      Real.pi * (∑' m : ℕ+, a m ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) *
        (∑' n : ℕ+, b n ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
  have habs_prod : Summable fun mn : ℕ+ × ℕ+ ↦ ‖a mn.1‖ * ‖b mn.2‖ / ((mn.1 : ℝ) + mn.2) :=
    hardy_hilbert_summable Real.HolderConjugate.two_two (lpTwoToOfReal a) (lpTwoToOfReal b)
  have hnorm_prod : Summable fun mn : ℕ+ × ℕ+ ↦ ‖a mn.1 * b mn.2 / ((mn.1 : ℝ) + mn.2)‖ := by
    refine habs_prod.congr fun mn ↦ ?_
    have hpos : (0 : ℝ) < (mn.1 : ℝ) + mn.2 :=
      add_pos (Nat.cast_pos.mpr mn.1.pos) (Nat.cast_pos.mpr mn.2.pos)
    rw [norm_div, norm_mul, Real.norm_of_nonneg hpos.le]
  have hprod : Summable fun mn : ℕ+ × ℕ+ ↦ a mn.1 * b mn.2 / ((mn.1 : ℝ) + mn.2) :=
    hnorm_prod.of_norm
  have hle_abs :
      (∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n)) ≤
        ∑' m : ℕ+, ∑' n : ℕ+, ‖a m‖ * ‖b n‖ / ((m : ℝ) + n) := by
    refine hprod.prod.tsum_le_tsum (fun m ↦ ?_) habs_prod.prod
    refine (hprod.prod_factor m).tsum_le_tsum (fun n ↦ ?_) (habs_prod.prod_factor m)
    have hpos : (0 : ℝ) < (m : ℝ) + n :=
      add_pos (Nat.cast_pos.mpr m.pos) (Nat.cast_pos.mpr n.pos)
    refine div_le_div_of_nonneg_right ?_ hpos.le
    calc a m * b n ≤ |a m * b n| := le_abs_self _
      _ = ‖a m‖ * ‖b n‖ := by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hlt := hardy_hilbert_inequality_strict Real.HolderConjugate.two_two
    (lpTwoToOfReal_ne_zero ha0) (lpTwoToOfReal_ne_zero hb0)
  rw [Real.sin_pi_div_two, div_one, norm_lpTwoToOfReal, norm_lpTwoToOfReal] at hlt
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hnorm_sq (x : lp (fun _ : ℕ+ ↦ ℝ) 2) :
      ‖x‖ = (∑' m : ℕ+, x m ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
    rw [lp.norm_eq_tsum_rpow (by rw [h2_toReal]; norm_num), h2_toReal]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hnorm_sq a, hnorm_sq b] at hlt
  exact hle_abs.trans_lt hlt

/-- Sharpness of Hilbert's constant `π` on nonzero nonnegative real sequences in `ℓ^2(ℕ_+)`. -/
theorem hilbert_constant_sharp {C : ℝ} (hC : C < Real.pi) :
    ∃ (a b : lp (fun _ : ℕ+ ↦ ℝ) 2),
      a ≠ 0 ∧ b ≠ 0 ∧ (∀ m, 0 ≤ a m) ∧ (∀ n, 0 ≤ b n) ∧
        C * (∑' m : ℕ+, a m ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) *
          (∑' n : ℕ+, b n ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) <
            ∑' m : ℕ+, ∑' n : ℕ+, a m * b n / ((m : ℝ) + n) := by
  have hC' : C < Real.pi / Real.sin (Real.pi / 2) := by rwa [Real.sin_pi_div_two, div_one]
  obtain ⟨a₀, b₀, ha₀, hb₀, ha_nn, hb_nn, hlt⟩ :=
    hardy_hilbert_constant_sharp Real.HolderConjugate.two_two hC'
  let a : lp (fun _ : ℕ+ ↦ ℝ) 2 := lpOfRealTwoToTwo a₀
  let b : lp (fun _ : ℕ+ ↦ ℝ) 2 := lpOfRealTwoToTwo b₀
  have ha : a ≠ 0 := by
    intro h0
    apply ha₀
    ext m
    exact congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) 2 ↦ f m) h0
  have hb : b ≠ 0 := by
    intro h0
    apply hb₀
    ext n
    exact congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) 2 ↦ f n) h0
  refine ⟨a, b, ha, hb, ha_nn, hb_nn, ?_⟩
  have h2 (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [h2] at hlt
  exact hlt

/-! ### Negative resolution to the converse problem -/

/-- Counterexample resolving the converse problem for Hilbert's inequality negatively: for any
Hölder conjugate exponents `p, q`, the dyadic indicator sequence `a` is not in `ℓ^p(ℕ_+)`,
yet the bilinear Hilbert series converges unconditionally for every `b ∈ ℓ^q(ℕ_+)`. -/
theorem hilbert_converse_counterexample {p q : ℝ} (hpq : p.HolderConjugate q) :
    let a : ℕ+ → ℝ :=
      fun m ↦ @ite ℝ (∃ k : ℕ, (m : ℕ) = 2 ^ k) (Classical.propDecidable _) 1 0
    ¬ Memℓp a (ENNReal.ofReal p) ∧
      ∀ b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q),
        Summable fun mn : ℕ+ × ℕ+ ↦ ‖a mn.1 * b mn.2 / ((mn.1 : ℝ) + mn.2)‖ := by
  intro a
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hpq.nonneg
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.nonneg
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := hp_toReal.symm ▸ hpq.pos
  let e : ℕ → ℕ+ := fun k ↦ ⟨2 ^ k, Nat.two_pow_pos k⟩
  have he_inj : Function.Injective e := by
    intro j k hjk
    have hval : 2 ^ j = 2 ^ k := congrArg PNat.val hjk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact absurd hval (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt).ne
    · rfl
    · exact absurd hval.symm (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hgt).ne
  refine ⟨?_, ?_⟩
  · intro ha_mem
    rw [memℓp_gen_iff hp_pos, hp_toReal] at ha_mem
    have hcomp : Summable fun k : ℕ ↦ ‖a (e k)‖ ^ p := ha_mem.comp_injective he_inj
    have hconst : (fun k : ℕ ↦ ‖a (e k)‖ ^ p) = fun _ ↦ (1 : ℝ) := by
      ext k
      have hk : ∃ k' : ℕ, ((e k : ℕ+) : ℕ) = 2 ^ k' := ⟨k, rfl⟩
      have ha_ek : a (e k) = 1 := by
        dsimp only [a]
        split_ifs
        rfl
      simp [ha_ek]
    rw [hconst] at hcomp
    have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hcomp.tendsto_atTop_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  · intro b
    let θ : ℝ := (1 + 1 / p) / 2
    have h1p_lt : 1 / p < 1 := div_lt_one hpq.pos |>.mpr hpq.lt
    have hθ_gt : 1 / p < θ := by dsimp [θ]; linarith
    have hθ_lt : θ < 1 := by dsimp [θ]; linarith
    have hθ_pos : 0 < θ := lt_trans (one_div_pos.mpr hpq.pos) hθ_gt
    have h1θ_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt.le
    let f : ℕ+ → ℝ := fun m ↦ a m * (m : ℝ) ^ (θ - 1)
    let h : ℕ+ → ℝ := fun n ↦ ‖b n‖ * (n : ℝ) ^ (-θ)
    have ha_nonneg (m : ℕ+) : 0 ≤ a m := by
      dsimp only [a]
      split_ifs <;> norm_num
    have hf_nonneg (m : ℕ+) : 0 ≤ f m :=
      mul_nonneg (ha_nonneg m) (Real.rpow_nonneg (Nat.cast_pos.mpr m.pos).le _)
    have hh_nonneg (n : ℕ+) : 0 ≤ h n :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_pos.mpr n.pos).le _)
    let g : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ (θ - 1)) ^ k
    have hg_sum : Summable g := by
      refine summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) ?_
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
    have hf_eq : f = Function.extend e g 0 := by
      ext m
      by_cases hm : m ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hm
        rw [he_inj.extend_apply]
        have hk : ∃ k' : ℕ, ((e k : ℕ+) : ℕ) = 2 ^ k' := ⟨k, rfl⟩
        have ha_ek : a (e k) = 1 := by
          dsimp only [a]
          split_ifs
          rfl
        dsimp only [f, g, e]
        rw [ha_ek, one_mul]
        change ((2 ^ k : ℕ) : ℝ) ^ (θ - 1) = ((2 : ℝ) ^ (θ - 1)) ^ k
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ (θ - 1)) k,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (θ - 1)]
      · rw [Function.extend_apply' _ _ _ hm, Pi.zero_apply]
        have hnot : ¬ ∃ k : ℕ, (m : ℕ) = 2 ^ k := by
          rintro ⟨k, hk⟩
          exact hm ⟨k, Subtype.ext hk.symm⟩
        have ha_m : a m = 0 := by
          dsimp only [a]
          split_ifs
          rfl
        simp [f, ha_m]
    have hf_sum : Summable f := by
      rw [hf_eq]
      exact (summable_extend_zero he_inj).mpr hg_sum
    let wFun : ℕ+ → ℝ := fun n ↦ (n : ℝ) ^ (-θ)
    have hpθ : 1 < p * θ := by
      calc (1 : ℝ) < (p + 1) / 2 := by linarith [hpq.lt]
        _ = p * θ := by dsimp [θ]; field_simp [hpq.ne_zero]
    have hw_mem : Memℓp wFun (ENNReal.ofReal p) := by
      rw [memℓp_gen_iff hp_pos, hp_toReal]
      have hnat : Summable fun k : ℕ ↦ (k : ℝ) ^ (-(p * θ)) := by
        simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] using
          (Real.summable_nat_rpow_inv.mpr hpθ)
      have hpnat : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (-(p * θ)) :=
        hnat.comp_injective PNat.coe_injective
      refine hpnat.congr fun n ↦ ?_
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      dsimp only [wFun]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le]
      congr 1
      ring
    let w : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p) := ⟨wFun, hw_mem⟩
    have hpq' : (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal q).toReal := by
      simpa only [hp_toReal, hq_toReal] using hpq
    have hh_sum : Summable h := by
      simpa only [h, w, wFun, mul_comm (‖b _‖), Real.norm_of_nonneg
        (Real.rpow_nonneg (Nat.cast_pos.mpr (_ : ℕ+).pos).le _)] using lp.summable_mul hpq' w b
    have houter_sum : Summable fun m : ℕ+ ↦ ∑' n : ℕ+, f m * h n := by
      simp_rw [tsum_mul_left]
      exact hf_sum.mul_right (∑' n : ℕ+, h n)
    have hprod_sum : Summable fun mn : ℕ+ × ℕ+ ↦ f mn.1 * h mn.2 :=
      (summable_prod_of_nonneg fun mn ↦ mul_nonneg (hf_nonneg mn.1) (hh_nonneg mn.2)).mpr
        ⟨fun m ↦ hh_sum.mul_left (f m), houter_sum⟩
    refine hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun mn ↦ ?_
    have hm : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr mn.1.pos
    have hn : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr mn.2.pos
    have hmn : (0 : ℝ) < (mn.1 : ℝ) + mn.2 := add_pos hm hn
    have hpow_le : (mn.1 : ℝ) ^ (1 - θ) * (mn.2 : ℝ) ^ θ ≤ (mn.1 : ℝ) + mn.2 := by
      have hm_le : (mn.1 : ℝ) ^ (1 - θ) ≤ ((mn.1 : ℝ) + mn.2) ^ (1 - θ) :=
        Real.rpow_le_rpow hm.le (by linarith) h1θ_nonneg
      have hn_le : (mn.2 : ℝ) ^ θ ≤ ((mn.1 : ℝ) + mn.2) ^ θ :=
        Real.rpow_le_rpow hn.le (by linarith) hθ_pos.le
      calc (mn.1 : ℝ) ^ (1 - θ) * (mn.2 : ℝ) ^ θ
          ≤ ((mn.1 : ℝ) + mn.2) ^ (1 - θ) * ((mn.1 : ℝ) + mn.2) ^ θ :=
            mul_le_mul hm_le hn_le (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hmn.le _)
        _ = (mn.1 : ℝ) + mn.2 := by
            rw [← Real.rpow_add hmn, sub_add_cancel, Real.rpow_one]
    have hinv_le : 1 / ((mn.1 : ℝ) + mn.2) ≤ (mn.1 : ℝ) ^ (θ - 1) * (mn.2 : ℝ) ^ (-θ) := by
      have hpos_prod : 0 < (mn.1 : ℝ) ^ (1 - θ) * (mn.2 : ℝ) ^ θ :=
        mul_pos (Real.rpow_pos_of_pos hm _) (Real.rpow_pos_of_pos hn _)
      calc 1 / ((mn.1 : ℝ) + mn.2)
          ≤ 1 / ((mn.1 : ℝ) ^ (1 - θ) * (mn.2 : ℝ) ^ θ) :=
            one_div_le_one_div_of_le hpos_prod hpow_le
        _ = (mn.1 : ℝ) ^ (θ - 1) * (mn.2 : ℝ) ^ (-θ) := by
            rw [one_div, mul_inv, ← Real.rpow_neg hm.le, ← Real.rpow_neg hn.le, neg_sub]
    have hnorm_term :
        ‖a mn.1 * b mn.2 / ((mn.1 : ℝ) + mn.2)‖ =
          (a mn.1 * ‖b mn.2‖) * (1 / ((mn.1 : ℝ) + mn.2)) := by
      rw [norm_div, norm_mul, Real.norm_of_nonneg (ha_nonneg mn.1), Real.norm_of_nonneg hmn.le]
      ring
    rw [hnorm_term]
    calc (a mn.1 * ‖b mn.2‖) * (1 / ((mn.1 : ℝ) + mn.2))
        ≤ (a mn.1 * ‖b mn.2‖) * ((mn.1 : ℝ) ^ (θ - 1) * (mn.2 : ℝ) ^ (-θ)) :=
          mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (ha_nonneg mn.1) (norm_nonneg _))
      _ = f mn.1 * h mn.2 := by dsimp only [f, h]; ring

/-- Direct negative answer to the converse question for Hilbert's inequality: convergence of the
iterated Hilbert series `∑' m, ∑' n, a m * b n / (m + n)` for all `b ∈ ℓ^q(ℕ_+)` does not
imply `a ∈ ℓ^p(ℕ_+)`. -/
theorem hilbert_converse_false {p q : ℝ} (hpq : p.HolderConjugate q) :
    ¬ ∀ a : ℕ+ → ℝ,
      (∀ b : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q),
        (∀ m : ℕ+, Summable fun n : ℕ+ ↦ a m * b n / ((m : ℝ) + n)) ∧
          Summable fun m : ℕ+ ↦ ∑' n : ℕ+, a m * b n / ((m : ℝ) + n)) →
        Memℓp a (ENNReal.ofReal p) := by
  intro hall
  obtain ⟨ha_nmem, ha_conv⟩ := hilbert_converse_counterexample hpq
  apply ha_nmem
  refine hall _ fun b ↦ ?_
  have hprod := (ha_conv b).of_norm
  exact ⟨fun m ↦ hprod.prod_factor m, hprod.prod⟩

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity witness verifying joint satisfiability of `hilbert_inequality`,
`hardy_hilbert_inequality` at `p = 3, q = 3 / 2`, and `hilbert_converse_counterexample` on
nonzero `lp` sequences and the dyadic indicator, with `1 / 2 < π`. -/
theorem hilbert_nonvacuity_witness :
    let a₂ : lp (fun _ : ℕ+ ↦ ℝ) 2 := lp.single 2 1 1
    let a₃ : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 3) := lp.single (ENNReal.ofReal 3) 1 1
    let b₃ : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal (3 / 2)) :=
      lp.single (ENNReal.ofReal (3 / 2)) 1 1
    let aDyadic : ℕ+ → ℝ :=
      fun m ↦ @ite ℝ (∃ k : ℕ, (m : ℕ) = 2 ^ k) (Classical.propDecidable _) 1 0
    a₂ ≠ 0 ∧
      (∑' m : ℕ+, ∑' n : ℕ+, a₂ m * a₂ n / ((m : ℝ) + n)) = 1 / 2 ∧
      Real.pi * (∑' m : ℕ+, a₂ m ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) *
        (∑' n : ℕ+, a₂ n ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = Real.pi ∧
      (1 : ℝ) / 2 < Real.pi ∧
      (3 : ℝ).HolderConjugate (3 / 2) ∧
      a₃ ≠ 0 ∧ b₃ ≠ 0 ∧ (∀ m, 0 ≤ a₃ m) ∧ (∀ n, 0 ≤ b₃ n) ∧
      (∑' m : ℕ+, ∑' n : ℕ+, a₃ m * b₃ n / ((m : ℝ) + n)) = 1 / 2 ∧
      (∑' m : ℕ+, a₃ m ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) = 1 ∧
      (∑' n : ℕ+, b₃ n ^ ((3 / 2 : ℝ))) ^ (1 / (3 / 2 : ℝ)) = 1 ∧
      (∑' m : ℕ+, ∑' n : ℕ+, a₃ m * b₃ n / ((m : ℝ) + n)) <
        (Real.pi / Real.sin (Real.pi / 3)) * (∑' m : ℕ+, a₃ m ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) *
          (∑' n : ℕ+, b₃ n ^ ((3 / 2 : ℝ))) ^ (1 / (3 / 2 : ℝ)) ∧
      ¬ Memℓp aDyadic (ENNReal.ofReal 2) ∧
      Summable fun mn : ℕ+ × ℕ+ ↦
        ‖aDyadic mn.1 * a₂ mn.2 / ((mn.1 : ℝ) + mn.2)‖ := by
  intro a₂ a₃ b₃ aDyadic
  have ha₂_ne : a₂ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) 2 ↦ f 1) h0
    simp [a₂] at h1
  have ha₂_eval : (∑' m : ℕ+, ∑' n : ℕ+, a₂ m * a₂ n / ((m : ℝ) + n)) = 1 / 2 := by
    have hinner (m : ℕ+) :
        (∑' n : ℕ+, a₂ m * a₂ n / ((m : ℝ) + n)) = a₂ m * 1 / ((m : ℝ) + 1) := by
      rw [tsum_eq_single (1 : ℕ+)]
      · simp [a₂]
      · intro n hn
        simp [a₂, lp.single_apply, hn]
    simp_rw [hinner]
    rw [tsum_eq_single (1 : ℕ+)]
    · simp only [a₂, lp.coeFn_single, Pi.single_eq_same]
      norm_num
    · intro m hm
      simp [a₂, lp.single_apply, hm]
  have ha₂_norm : (∑' m : ℕ+, a₂ m ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = 1 := by
    rw [tsum_eq_single (1 : ℕ+)]
    · simp [a₂]
    · intro m hm
      simp [a₂, lp.single_apply, hm]
  have hrhs₂ :
      Real.pi * (∑' m : ℕ+, a₂ m ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) *
        (∑' n : ℕ+, a₂ n ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = Real.pi := by
    rw [ha₂_norm]
    ring
  have hlt₂ : (1 : ℝ) / 2 < Real.pi := by
    have h := hilbert_inequality ha₂_ne ha₂_ne
    rwa [ha₂_eval, hrhs₂] at h
  have hpq3 : (3 : ℝ).HolderConjugate (3 / 2) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have ha₃_ne : a₃ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal 3) ↦ f 1) h0
    simp [a₃] at h1
  have hb₃_ne : b₃ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal (3 / 2)) ↦ f 1) h0
    simp [b₃] at h1
  have ha₃_nn : ∀ m, 0 ≤ a₃ m := fun m ↦ by
    by_cases hm : m = 1 <;> simp [a₃, hm]
  have hb₃_nn : ∀ n, 0 ≤ b₃ n := fun n ↦ by
    by_cases hn : n = 1 <;> simp [b₃, hn]
  have ha₃b₃_eval : (∑' m : ℕ+, ∑' n : ℕ+, a₃ m * b₃ n / ((m : ℝ) + n)) = 1 / 2 := by
    have hinner (m : ℕ+) :
        (∑' n : ℕ+, a₃ m * b₃ n / ((m : ℝ) + n)) = a₃ m * 1 / ((m : ℝ) + 1) := by
      rw [tsum_eq_single (1 : ℕ+)]
      · simp [b₃]
      · intro n hn
        simp [b₃, lp.single_apply, hn]
    simp_rw [hinner]
    rw [tsum_eq_single (1 : ℕ+)]
    · simp only [a₃, lp.coeFn_single, Pi.single_eq_same]
      norm_num
    · intro m hm
      simp [a₃, lp.single_apply, hm]
  have ha₃_norm : (∑' m : ℕ+, a₃ m ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) = 1 := by
    rw [tsum_eq_single (1 : ℕ+)]
    · simp [a₃]
    · intro m hm
      simp [a₃, lp.single_apply, hm]
  have hb₃_norm : (∑' n : ℕ+, b₃ n ^ ((3 / 2 : ℝ))) ^ (1 / (3 / 2 : ℝ)) = 1 := by
    rw [tsum_eq_single (1 : ℕ+)]
    · simp [b₃]
    · intro n hn
      simp [b₃, lp.single_apply, hn]
  have hlt₃ := hardy_hilbert_inequality hpq3 ha₃_ne hb₃_ne ha₃_nn hb₃_nn
  obtain ⟨hconv1, hconv2⟩ := hilbert_converse_counterexample Real.HolderConjugate.two_two
  refine ⟨ha₂_ne, ha₂_eval, hrhs₂, hlt₂, hpq3, ha₃_ne, hb₃_ne, ha₃_nn, hb₃_nn,
    ha₃b₃_eval, ha₃_norm, hb₃_norm, hlt₃, hconv1, hconv2 (lpTwoToOfReal a₂)⟩

end Papers.arxiv_2404_00843
