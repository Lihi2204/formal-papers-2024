module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Somyung (David) Oh,
   Youyou Wang, Bekir Tevfik Akgun, Jianer Chen, "Projective Holder-Minkowski Colors:
   A Generalized Set of Commutative & Associative Operations with Inverse Elements for
   Representing and Manipulating Colors", arXiv:2402.10934, https://arxiv.org/abs/2402.10934.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10934.HolderMinkowskiOps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity

/-!
# Qualitative Similarity, Identity Elements, and Hölder–Minkowski Inverses

Formalizes Sections 9.7 and 10 of Akleman et al. (`arXiv:2402.10934`), covering qualitative
proportionality `F_y ∝_+ F_x` (Forbus et al.), positive-exponent power monotonicity, qualitative
similarity between `F_p` and the weighted arithmetic mean `F_1` for all `p ≠ 0`, the additive
identity `(0, 0)`, and the `p`-fold Hölder–Minkowski complex inverses `hmInv`.

## Main declarations

- `Papers.arxiv_2402_10934.QualitativelyProportionalOn`: qualitative proportionality predicate
  between two real-valued functions on a domain `S`.
- `Papers.arxiv_2402_10934.qualitativelyProportionalOn_iff_ratio_nonneg`: equivalence with
  level-set compatibility and nonnegative difference quotients.
- `Papers.arxiv_2402_10934.rpow_qualitativelyProportionalOn_id`: positive-exponent power
  functions are qualitatively proportional to the identity on `[0, ∞)`.
- `Papers.arxiv_2402_10934.hpProjFun`, `Papers.arxiv_2402_10934.arithProjFun`,
  `Papers.arxiv_2402_10934.hpProjFun_qualitativelyProportionalOn_arith`: qualitative similarity
  between `F_p` and `F_1` for every `p ≠ 0` on `(0, ∞)`.
- `Papers.arxiv_2402_10934.hpReal_zero_right`,
  `Papers.arxiv_2402_10934.hpReal_zero_left`,
  `Papers.arxiv_2402_10934.hpComplex_zero_right_of_arg`,
  `Papers.arxiv_2402_10934.hpComplex_zero_left_of_arg`: `(0, 0)` as identity on nonnegative
  reals (`0 < p`) and on the branch-compatible complex sector (`p > 0`).
- `Papers.arxiv_2402_10934.hmInv`,
  `Papers.arxiv_2402_10934.hpComplex_hmInv_eq_zero_of_nat`,
  `Papers.arxiv_2402_10934.hmInv_injOn_range`,
  `Papers.arxiv_2402_10934.hpReal_odd_inv`,
  `Papers.arxiv_2402_10934.hpReal_even_no_inv`: complex and real Hölder–Minkowski inverses.

## Source correspondence

- Section 9.7: `QualitativelyProportionalOn`,
  `rpow_qualitativelyProportionalOn_id`, `hpProjFun_qualitativelyProportionalOn_arith`.
- Section 10 (`sec_minkinverse`): `hpReal_zero_right`,
  `hpComplex_zero_right_of_arg`, `hpComplex_zero_left_of_arg`, `hmInv`,
  `hpComplex_hmInv_eq_zero_of_nat`, `hmInv_injOn_range`, `hpReal_odd_inv`, `hpReal_even_no_inv`.

## Formalization Notes

- `rpow_qualitativelyProportionalOn_id` is restricted to `0 < γ` (on `γ < 0`, `z ↦ z^γ` is
  strictly decreasing; see `README.md#formalization-notes`).
- Under standard `Complex.cpow` / `Real.rpow` without `0 ^ (negative) = 0` totalization, both
  `(0, 0)`-identity and `hmInv` require `0 < p` (for
  `p < 0`, `0^p` in Theorem 10.1 (`them5`) and `0^{1/p}` in Theorem 10.2 (`them6`) are singular;
  moreover `(0, 0)` is an identity for `hpComplex p` on all of `HMColor ℂ` at `p = 1` and on
  `-π < p * arg ≤ π` for `p > 0`, and `hmInv` requires positive integer `p ≥ 1` — see
  `README.md#formalization-notes` and `Errata.lean`).
-/

public section

namespace Papers.arxiv_2402_10934

section QualitativeSimilarity

/-- Two real-valued functions `Fx, Fy : D → ℝ` are qualitatively proportional on `S : Set D`
(`Fy ∝_+ Fx`) if there exists a function `f : ℝ → ℝ` monotone on `Fx '' S` such that
`Fy z = f (Fx z)` for all `z ∈ S`. -/
@[expose] def QualitativelyProportionalOn {D : Type*} (S : Set D) (Fx Fy : D → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, MonotoneOn f (Fx '' S) ∧ ∀ z ∈ S, Fy z = f (Fx z)

/-- Characterization of qualitative proportionality on `S` via order-preservation, and equivalence
with level-set compatibility plus nonnegative difference quotients. -/
theorem qualitativelyProportionalOn_iff_mono {D : Type*} {S : Set D} {Fx Fy : D → ℝ} :
    QualitativelyProportionalOn S Fx Fy ↔
      ∀ z₀ ∈ S, ∀ z₁ ∈ S, Fx z₀ ≤ Fx z₁ → Fy z₀ ≤ Fy z₁ := by
  classical
  constructor
  · rintro ⟨f, hf, hEq⟩ z₀ hz₀ z₁ hz₁ hle
    rw [hEq z₀ hz₀, hEq z₁ hz₁]
    exact hf ⟨z₀, hz₀, rfl⟩ ⟨z₁, hz₁, rfl⟩ hle
  · intro hmono
    let f : ℝ → ℝ := fun y ↦
      if hy : y ∈ Fx '' S then Fy (Classical.choose hy) else 0
    refine ⟨f, ?_, ?_⟩
    · rintro y₀ ⟨z₀, hz₀, rfl⟩ y₁ ⟨z₁, hz₁, rfl⟩ hle
      have hy₀ : Fx z₀ ∈ Fx '' S := ⟨z₀, hz₀, rfl⟩
      have hy₁ : Fx z₁ ∈ Fx '' S := ⟨z₁, hz₁, rfl⟩
      have hc₀ := Classical.choose_spec hy₀
      have hc₁ := Classical.choose_spec hy₁
      dsimp only [f]
      split_ifs
      refine hmono _ hc₀.1 _ hc₁.1 ?_
      rw [hc₀.2, hc₁.2]
      exact hle
    · intro z hz
      have hy : Fx z ∈ Fx '' S := ⟨z, hz, rfl⟩
      have hc := Classical.choose_spec hy
      dsimp only [f]
      split_ifs
      exact le_antisymm
        (hmono z hz _ hc.1 (le_of_eq hc.2.symm))
        (hmono _ hc.1 z hz (le_of_eq hc.2))

/-- Difference-quotient characterization of qualitative proportionality on `S`: `Fy ∝_+ Fx` on `S`
if and only if `Fx z₀ = Fx z₁ → Fy z₀ = Fy z₁` and `(Fy z₁ - Fy z₀) / (Fx z₁ - Fx z₀) ≥ 0`
for all `z₀, z₁ ∈ S`. -/
theorem qualitativelyProportionalOn_iff_ratio_nonneg {D : Type*} {S : Set D} {Fx Fy : D → ℝ} :
    QualitativelyProportionalOn S Fx Fy ↔
      (∀ z₀ ∈ S, ∀ z₁ ∈ S, Fx z₀ = Fx z₁ → Fy z₀ = Fy z₁) ∧
        (∀ z₀ ∈ S, ∀ z₁ ∈ S, 0 ≤ (Fy z₁ - Fy z₀) / (Fx z₁ - Fx z₀)) := by
  rw [qualitativelyProportionalOn_iff_mono]
  constructor
  · intro h
    refine ⟨fun z₀ hz₀ z₁ hz₁ heq ↦
      le_antisymm (h z₀ hz₀ z₁ hz₁ heq.le) (h z₁ hz₁ z₀ hz₀ heq.symm.le), ?_⟩
    intro z₀ hz₀ z₁ hz₁
    rcases lt_trichotomy (Fx z₀) (Fx z₁) with hlt | heq | hgt
    · exact div_nonneg (sub_nonneg.mpr (h z₀ hz₀ z₁ hz₁ hlt.le)) (sub_nonneg.mpr hlt.le)
    · simp [heq]
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (h z₁ hz₁ z₀ hz₀ hgt.le))
        (sub_nonpos.mpr hgt.le)
  · rintro ⟨heq, hdiv⟩ z₀ hz₀ z₁ hz₁ hle
    rcases eq_or_lt_of_le hle with h | hlt
    · exact (heq z₀ hz₀ z₁ hz₁ h).le
    · have hden : 0 < Fx z₁ - Fx z₀ := sub_pos.mpr hlt
      have hq := hdiv z₀ hz₀ z₁ hz₁
      have hnum : 0 ≤ Fy z₁ - Fy z₀ := by
        have := mul_nonneg hq hden.le
        rwa [div_mul_cancel₀ _ hden.ne'] at this
      linarith

/-- Repaired power-function qualitative similarity: for every positive exponent `γ > 0`,
`z ↦ z ^ γ` is qualitatively proportional to `z ↦ z` on `[0, ∞)`. -/
theorem rpow_qualitativelyProportionalOn_id {γ : ℝ} (hγ : 0 < γ) :
    QualitativelyProportionalOn (Set.Ici (0 : ℝ)) (fun z ↦ z) (fun z ↦ z ^ γ) := by
  refine ⟨fun y ↦ y ^ γ, ?_, fun z _ ↦ rfl⟩
  rintro y₀ ⟨z₀, hz₀, rfl⟩ y₁ ⟨z₁, hz₁, rfl⟩ hle
  exact Real.rpow_le_rpow hz₀ hle hγ.le

/-- Weighted Hölder projection function `F_p(z) = ((a₀^p x₀^p + a₁^p z^p) / (a₀^p + a₁^p))^(1/p)`
with fixed `a₀, a₁, x₀`. -/
@[expose] noncomputable def hpProjFun (p a₀ a₁ x₀ z : ℝ) : ℝ :=
  (hpReal p ⟨a₀ * x₀, a₀⟩ ⟨a₁ * z, a₁⟩).proj

/-- Weighted arithmetic projection function `F₁(z) = (a₀ x₀ + a₁ z) / (a₀ + a₁)` with fixed
`a₀, a₁, x₀`. -/
@[expose] noncomputable def arithProjFun (a₀ a₁ x₀ z : ℝ) : ℝ :=
  (a₀ * x₀ + a₁ * z) / (a₀ + a₁)

/-- Unfolding lemma for `hpProjFun`. -/
theorem hpProjFun_eq (p a₀ a₁ x₀ z : ℝ) :
    hpProjFun p a₀ a₁ x₀ z =
      ((a₀ * x₀) ^ p + (a₁ * z) ^ p) ^ (1 / p) / (a₀ ^ p + a₁ ^ p) ^ (1 / p) := rfl

/-- Unfolding lemma for `arithProjFun`. -/
theorem arithProjFun_eq (a₀ a₁ x₀ z : ℝ) :
    arithProjFun a₀ a₁ x₀ z = (a₀ * x₀ + a₁ * z) / (a₀ + a₁) := rfl

/-- Monotonicity of `hpProjFun p a₀ a₁ x₀` on `(0, ∞)` for every `p ≠ 0` and positive
`a₀, a₁, x₀`. -/
theorem hpProjFun_monoOn {p a₀ a₁ x₀ : ℝ} (hp : p ≠ 0) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hx₀ : 0 < x₀) :
    MonotoneOn (hpProjFun p a₀ a₁ x₀) (Set.Ioi 0) := by
  intro z₀ hz₀ z₁ hz₁ hle
  have hz₀' : 0 < z₀ := hz₀
  have hz₁' : 0 < z₁ := hz₁
  have hden_pos : 0 < (a₀ ^ p + a₁ ^ p) ^ (1 / p) := by positivity
  rw [hpProjFun_eq, hpProjFun_eq]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · have hpow : (a₁ * z₁) ^ p ≤ (a₁ * z₀) ^ p :=
      Real.rpow_le_rpow_of_nonpos (mul_pos ha₁ hz₀')
        (mul_le_mul_of_nonneg_left hle ha₁.le) hp_neg.le
    have hsum : (a₀ * x₀) ^ p + (a₁ * z₁) ^ p ≤ (a₀ * x₀) ^ p + (a₁ * z₀) ^ p := by linarith
    have h1p : 1 / p ≤ 0 := (one_div_neg.mpr hp_neg).le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hsum h1p
  · have hpow : (a₁ * z₀) ^ p ≤ (a₁ * z₁) ^ p :=
      Real.rpow_le_rpow (mul_pos ha₁ hz₀').le
        (mul_le_mul_of_nonneg_left hle ha₁.le) hp_pos.le
    have hsum : (a₀ * x₀) ^ p + (a₁ * z₀) ^ p ≤ (a₀ * x₀) ^ p + (a₁ * z₁) ^ p := by linarith
    have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp_pos).le
    exact Real.rpow_le_rpow (by positivity) hsum h1p

/-- Qualitative similarity between `F_p` and `F₁`: for every `p ≠ 0` and positive `a₀, a₁, x₀`,
`hpProjFun p a₀ a₁ x₀` is qualitatively proportional to `arithProjFun a₀ a₁ x₀` on `(0, ∞)`. -/
theorem hpProjFun_qualitativelyProportionalOn_arith {p a₀ a₁ x₀ : ℝ} (hp : p ≠ 0)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hx₀ : 0 < x₀) :
    QualitativelyProportionalOn (Set.Ioi 0)
      (arithProjFun a₀ a₁ x₀) (hpProjFun p a₀ a₁ x₀) := by
  rw [qualitativelyProportionalOn_iff_mono]
  intro z₀ hz₀ z₁ hz₁ hle
  have hsum : 0 < a₀ + a₁ := by positivity
  rw [arithProjFun_eq, arithProjFun_eq, div_le_div_iff_of_pos_right hsum] at hle
  have hz_le : z₀ ≤ z₁ := (mul_le_mul_iff_right₀ ha₁).mp (by linarith)
  exact hpProjFun_monoOn hp ha₀ ha₁ hx₀ hz₀ hz₁ hz_le

end QualitativeSimilarity

section IdentityAndInverse

/-- On nonnegative homogeneous real colors, `(0, 0)` is a right identity for `hpReal p` whenever
`0 < p`. -/
theorem hpReal_zero_right {p : ℝ} (hp : 0 < p) {v : HMColor ℝ}
    (hx : 0 ≤ v.x) (ha : 0 ≤ v.a) :
    hpReal p v 0 = v := by
  ext
  · simp only [hpReal_x, HMColor.zero_x, Real.zero_rpow hp.ne', add_zero]
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]
  · simp only [hpReal_a, HMColor.zero_a, Real.zero_rpow hp.ne', add_zero]
    rw [← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- On nonnegative homogeneous real colors, `(0, 0)` is a left identity for `hpReal p` whenever
`0 < p`. -/
theorem hpReal_zero_left {p : ℝ} (hp : 0 < p) {v : HMColor ℝ}
    (hx : 0 ≤ v.x) (ha : 0 ≤ v.a) :
    hpReal p 0 v = v := by
  rw [hpReal_comm, hpReal_zero_right hp hx ha]

/-- For `p = 1`, `(0, 0)` is a two-sided identity for `hpComplex 1` on all of `HMColor ℂ`. -/
theorem hpComplex_one_zero_right (v : HMColor ℂ) : hpComplex 1 v 0 = v := by
  rw [hpComplex_one, add_zero]

/-- For `p = 1`, `(0, 0)` is a left identity for `hpComplex 1` on all of `HMColor ℂ`. -/
theorem hpComplex_one_zero_left (v : HMColor ℂ) : hpComplex 1 0 v = v := by
  rw [hpComplex_one, zero_add]

private lemma cpow_cpow_inv_of_arg {p : ℝ} (hp : 0 < p) {z : ℂ}
    (h1 : -Real.pi < p * z.arg) (h2 : p * z.arg ≤ Real.pi) :
    (z ^ (p : ℂ)) ^ (p : ℂ)⁻¹ = z := by
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow hp0, Complex.zero_cpow (inv_ne_zero hp0)]
  · have him1 : -Real.pi < (Complex.log z * (p : ℂ)).im := by
      simpa [Complex.mul_im, Complex.log_im, mul_comm] using h1
    have him2 : (Complex.log z * (p : ℂ)).im ≤ Real.pi := by
      simpa [Complex.mul_im, Complex.log_im, mul_comm] using h2
    rw [← Complex.cpow_mul (p : ℂ)⁻¹ him1 him2, mul_inv_cancel₀ hp0, Complex.cpow_one]

/-- On the branch-compatible complex sector `|arg| < π / p` (or `-π / p < arg ≤ π / p`),
`(0, 0)` acts as an identity for `hpComplex p` (`p > 0`). -/
theorem hpComplex_zero_right_of_arg {p : ℝ} (hp : 0 < p) {v : HMColor ℂ}
    (hx₁ : -Real.pi < p * v.x.arg) (hx₂ : p * v.x.arg ≤ Real.pi)
    (ha₁ : -Real.pi < p * v.a.arg) (ha₂ : p * v.a.arg ≤ Real.pi) :
    hpComplex p v 0 = v := by
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  ext
  · simp only [hpComplex_x, HMColor.zero_x, Complex.zero_cpow hp0, add_zero]
    exact cpow_cpow_inv_of_arg hp hx₁ hx₂
  · simp only [hpComplex_a, HMColor.zero_a, Complex.zero_cpow hp0, add_zero]
    exact cpow_cpow_inv_of_arg hp ha₁ ha₂

/-- Left-identity counterpart of `hpComplex_zero_right_of_arg` on the branch-compatible sector
`-π < p * arg ≤ π` (`p > 0`). -/
theorem hpComplex_zero_left_of_arg {p : ℝ} (hp : 0 < p) {v : HMColor ℂ}
    (hx₁ : -Real.pi < p * v.x.arg) (hx₂ : p * v.x.arg ≤ Real.pi)
    (ha₁ : -Real.pi < p * v.a.arg) (ha₂ : p * v.a.arg ≤ Real.pi) :
    hpComplex p 0 v = v := by
  rw [hpComplex_comm, hpComplex_zero_right_of_arg hp hx₁ hx₂ ha₁ ha₂]

/-- The `n`-th Hölder–Minkowski inverse candidate `(x * exp(i(2n+1)π/p), a * exp(i(2n+1)π/p))`
of a homogeneous complex color `(x, a)`. -/
@[expose] noncomputable def hmInv (p : ℝ) (n : ℕ) (v : HMColor ℂ) : HMColor ℂ :=
  Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * Real.pi / p) • v

@[simp]
theorem hmInv_x (p : ℝ) (n : ℕ) (v : HMColor ℂ) :
    (hmInv p n v).x = Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * Real.pi / p) * v.x := rfl

@[simp]
theorem hmInv_a (p : ℝ) (n : ℕ) (v : HMColor ℂ) :
    (hmInv p n v).a = Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * Real.pi / p) * v.a := rfl

private lemma exp_hmInv_pow {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * Real.pi / (p : ℂ))) ^ p = -1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [← Complex.exp_nat_mul]
  have hmul : (p : ℂ) * (Complex.I * (2 * (n : ℂ) + 1) * Real.pi / (p : ℂ)) =
      ((2 * (n : ℂ) + 1) * Real.pi) * Complex.I := by
    field_simp [hp0]
  rw [hmul, add_mul, one_mul, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have h2n : Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I) = 1 := by
    have h : 2 * (n : ℂ) * Real.pi * Complex.I = (n : ℕ) * (2 * Real.pi * Complex.I) := by ring
    rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [h2n, one_mul]

/-- For every positive integer `p ≥ 1`, every `n : ℕ`, and every `v : HMColor ℂ`, `hmInv p n v`
is an exact right (and left) inverse of `v` under `hpComplex p`. -/
theorem hpComplex_hmInv_eq_zero_of_nat {p : ℕ} (hp : 0 < p) (n : ℕ) (v : HMColor ℂ) :
    hpComplex (p : ℝ) v (hmInv (p : ℝ) n v) = 0 := by
  have hp0 : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hp).ne'
  have hpow_neg := exp_hmInv_pow hp n
  have hc : ∀ z : ℂ, z ^ ((p : ℝ) : ℂ) +
      (Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * Real.pi / (p : ℝ)) * z) ^ ((p : ℝ) : ℂ) =
      0 := by
    intro z
    have hcast : ((p : ℝ) : ℂ) = (p : ℂ) := by norm_cast
    rw [hcast, Complex.cpow_natCast, Complex.cpow_natCast, mul_pow]
    simpa [hcast] using show z ^ p +
        (Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * Real.pi / (p : ℂ))) ^ p * z ^ p = 0 by
      rw [hpow_neg, neg_one_mul, add_neg_cancel]
  ext
  · simp only [hpComplex_x, hmInv_x, HMColor.zero_x]
    convert Complex.zero_cpow (inv_ne_zero hp0) using 2
    exact hc v.x
  · simp only [hpComplex_a, hmInv_a, HMColor.zero_a]
    convert Complex.zero_cpow (inv_ne_zero hp0) using 2
    exact hc v.a

/-- For a positive integer `p ≥ 1` and a nonzero homogeneous color `v ≠ 0`, the `p` inverse
candidates `hmInv p n v` for `n ∈ {0, ..., p - 1}` are pairwise distinct. -/
theorem hmInv_injOn_range {p : ℕ} (hp : 0 < p) {v : HMColor ℂ} (hv : v ≠ 0) :
    Set.InjOn (fun n : ℕ ↦ hmInv (p : ℝ) n v) ↑(Finset.range p) := by
  intro n hn m hm heq
  rw [Finset.mem_coe, Finset.mem_range] at hn hm
  have hcoeff :
      Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * Real.pi / p) =
        Complex.exp (Complex.I * (2 * (m : ℂ) + 1) * Real.pi / p) := by
    by_cases hx : v.x ≠ 0
    · have h := congrArg HMColor.x heq
      simp only [hmInv_x] at h
      exact mul_right_cancel₀ hx h
    · have ha : v.a ≠ 0 := by
        intro ha0
        apply hv
        ext <;> simp [not_ne_iff.mp hx, ha0]
      have h := congrArg HMColor.a heq
      simp only [hmInv_a] at h
      exact mul_right_cancel₀ ha h
  rw [Complex.exp_eq_exp_iff_exists_int] at hcoeff
  rcases hcoeff with ⟨k, hk⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ z * (p : ℂ)) hk
  field_simp [hp0] at hmul
  have h1 : 2 * (n : ℂ) + 1 = 2 * (m : ℂ) + 1 + 2 * (k : ℂ) * (p : ℂ) := by
    linear_combination hmul
  have h2 : (n : ℂ) = (m : ℂ) + (k : ℂ) * (p : ℂ) := by
    linear_combination h1 / 2
  have hz : (n : ℤ) = (m : ℤ) + k * (p : ℤ) := by
    exact_mod_cast h2
  have hdiff : ((n : ℤ) - (m : ℤ)) = k * (p : ℤ) := by linarith
  have hk0 : k = 0 := by
    by_contra hkne
    have habs : (p : ℤ) ≤ |k * (p : ℤ)| := by
      rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hp)]
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      nlinarith
    have hlt : |(n : ℤ) - (m : ℤ)| < (p : ℤ) := by
      rw [abs_lt]
      omega
    rw [hdiff] at hlt
    linarith
  subst hk0
  omega

/-- For odd positive integers `p = 2 * k + 1`, `-v` is an exact real Hölder–Minkowski inverse
of every `v : HMColor ℝ` under `hpReal (2 * k + 1)`. -/
theorem hpReal_odd_inv (k : ℕ) (v : HMColor ℝ) :
    hpReal ((2 * k + 1 : ℕ) : ℝ) v (-v) = 0 := by
  have hp_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h1p : (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := (one_div_pos.mpr hp_pos).ne'
  have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
  ext
  · simp only [hpReal_x, HMColor.neg_x, HMColor.zero_x, Real.rpow_natCast, hodd.neg_pow,
      add_neg_cancel, Real.zero_rpow h1p]
  · simp only [hpReal_a, HMColor.neg_a, HMColor.zero_a, Real.rpow_natCast, hodd.neg_pow,
      add_neg_cancel, Real.zero_rpow h1p]

/-- For even positive integers `p = 2 * k` (`k > 0`), no nonzero real element `v₀ : HMColor ℝ`
admits a real Hölder–Minkowski inverse under `hpReal (2 * k)`. -/
theorem hpReal_even_no_inv {k : ℕ} (hk : 0 < k) {v₀ v₁ : HMColor ℝ}
    (h : hpReal ((2 * k : ℕ) : ℝ) v₀ v₁ = 0) :
    v₀ = 0 ∧ v₁ = 0 := by
  have hp_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  have h1p : (0 : ℝ) < 1 / ((2 * k : ℕ) : ℝ) := one_div_pos.mpr hp_pos
  have heven : Even (2 * k) := ⟨k, by ring⟩
  have hzero : ∀ a b : ℝ, (a ^ ((2 * k : ℕ) : ℝ) + b ^ ((2 * k : ℕ) : ℝ)) ^
      (1 / ((2 * k : ℕ) : ℝ)) = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    rw [Real.rpow_natCast, Real.rpow_natCast] at hab
    have ha_nonneg : 0 ≤ a ^ (2 * k) := heven.pow_nonneg a
    have hb_nonneg : 0 ≤ b ^ (2 * k) := heven.pow_nonneg b
    have hsum_zero : a ^ (2 * k) + b ^ (2 * k) = 0 :=
      (Real.rpow_eq_zero (add_nonneg ha_nonneg hb_nonneg) h1p.ne').mp hab
    exact (pow_add_pow_eq_zero_iff_of_even (by omega) heven a b).mp hsum_zero
  have hx := hzero v₀.x v₁.x (congrArg HMColor.x h)
  have ha := hzero v₀.a v₁.a (congrArg HMColor.a h)
  exact ⟨by ext <;> [exact hx.1; exact ha.1], by ext <;> [exact hx.2; exact ha.2]⟩

end IdentityAndInverse

end Papers.arxiv_2402_10934
