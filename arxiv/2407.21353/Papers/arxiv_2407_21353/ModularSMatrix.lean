module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahilo Tanaka, Yu Nakayama, "Infinitely
   many new renormalization group flows between Virasoro minimal models from non-invertible
   symmetries", arXiv:2407.21353 (v1), https://arxiv.org/abs/2407.21353. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21353.KacTable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Modular $S$-Matrix and Orthogonality $S^2 = I$ of $\mathcal{M}(p, q)$

Formalizes the Virasoro minimal model modular $S$-matrix (`modularS`, `Primary.sMatrix`),
its Kac-reflection invariance, symmetry, nonvanishing on the vacuum row, and orthogonality
$S^2 = I$ on identified primaries `Primary p q`.

## Main declarations

- `Papers.arxiv_2407_21353.Primary.ind`: induction principle onto `Primary.mk`.
- `Papers.arxiv_2407_21353.modularS`, `Papers.arxiv_2407_21353.Primary.sMatrix`.
- `Papers.arxiv_2407_21353.Primary.sMatrix_symm`,
  `Papers.arxiv_2407_21353.Primary.sMatrix_vac_ne_zero`,
  `Papers.arxiv_2407_21353.Primary.sMatrix_orthog`.

## Source correspondence

- `minimalmodelRGflow.tex`
  (`arXiv:2407.21353v1`):
  - Eq. (6) (`minimalmodelRGflow.tex:183`): `modularS`, `Primary.sMatrix`, `Primary.sMatrix_symm`.
  - Section 2.1 / Eq. `\label{Verlinde}` orthogonality prerequisite: `Primary.sMatrix_orthog`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_21353

/-- Induction principle for `Primary p q` reducing directly to `Primary.mk x`. -/
theorem Primary.ind {p q : ℕ} {motive : Primary p q → Prop}
    (h : ∀ x : KacIdx p q, motive (Primary.mk x)) (u : Primary p q) : motive u :=
  Quotient.inductionOn u h

/-! ### Trigonometric Parity and Roots-of-Unity Helpers -/

theorem neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases Nat.even_or_odd b with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hm : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hn : (-1 : ℝ) ^ (n + n) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hm, hn]
  · omega
  · omega
  · have hm : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have hn : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hm, hn]

theorem sin_nat_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.sin ((n : ℝ) * Real.pi - x) = -((-1 : ℝ) ^ n) * Real.sin x := by
  induction n with
  | zero => simp [Real.sin_neg]
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) * Real.pi - x = ((n : ℝ) * Real.pi - x) + Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_pi, ih, pow_succ]
    ring

theorem sin_pi_mul_coprime_ne_zero {p q r : ℕ} (hpq : Nat.Coprime p q)
    (hr1 : 1 ≤ r) (hrq : r < q) :
    Real.sin (Real.pi * (p : ℝ) / q * r) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨n, hn⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * q = p * r := by
    have h1 : (n : ℝ) = (p : ℝ) * r / q := mul_left_cancel₀ Real.pi_ne_zero <| by
      calc Real.pi * (n : ℝ)
          = (n : ℝ) * Real.pi := mul_comm _ _
        _ = Real.pi * (p : ℝ) / q * r := hn
        _ = Real.pi * ((p : ℝ) * r / q) := by ring
    exact (eq_div_iff hq0).mp h1
  have hZ : n * (q : ℤ) = (p : ℤ) * r := by exact_mod_cast hmul
  have hdvd : q ∣ p * r := by
    have hZdvd : (q : ℤ) ∣ ((p * r : ℕ) : ℤ) := ⟨n, by push_cast; linarith⟩
    exact Int.natCast_dvd_natCast.mp hZdvd
  have hqr : q ∣ r := hpq.symm.dvd_of_dvd_mul_left hdvd
  exact absurd (Nat.le_of_dvd hr1 hqr) (not_le_of_gt hrq)

private lemma cos_odd_mul_pi_sub (m : ℤ) (x : ℝ) (hm : ¬ (2 : ℤ) ∣ m) :
    Real.cos ((m : ℝ) * Real.pi - x) = -Real.cos x := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact absurd ⟨k, by omega⟩ hm
  · have h : ((2 * k + 1 : ℤ) : ℝ) * Real.pi - x =
        (-x + Real.pi) + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg]

private lemma sum_Ico_cos_pi_mul_div (q : ℕ) (hq : 0 < q) (M : ℤ) :
    ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M : ℝ) * (k : ℝ) / (q : ℝ)) =
      if (2 * (q : ℤ) : ℤ) ∣ M then (q : ℝ) - 1
      else if (2 : ℤ) ∣ M then -1 else 0 := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  by_cases h2q : (2 * (q : ℤ) : ℤ) ∣ M
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2q hn)]
    rcases h2q with ⟨t, rfl⟩
    have hterm : ∀ k ∈ Finset.Ico 1 q,
        Real.cos (Real.pi * ((2 * (q : ℤ) * t : ℤ) : ℝ) * (k : ℝ) / (q : ℝ)) = 1 := by
      intro k _
      have harg :
          Real.pi * ((2 * (q : ℤ) * t : ℤ) : ℝ) * (k : ℝ) / (q : ℝ) =
            ((t * (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hqR]
      rw [harg, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub hq, Nat.cast_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2q)]
    by_cases h2 : (2 : ℤ) ∣ M
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
      rcases h2 with ⟨d, rfl⟩
      have hqd : ¬ (q : ℤ) ∣ d := fun ⟨t, ht⟩ ↦ h2q ⟨t, by linarith⟩
      let z : ℂ := Complex.exp (2 * Real.pi * (d : ℂ) / (q : ℂ) * Complex.I)
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hz_ne : z ≠ 1 := by
        intro hz1
        rw [Complex.exp_eq_one_iff] at hz1
        rcases hz1 with ⟨n, hn⟩
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
        have hdiv : (d : ℂ) / (q : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI <| by
          calc (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (q : ℂ))
              = 2 * Real.pi * (d : ℂ) / (q : ℂ) * Complex.I := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
        have hdq : d = n * (q : ℤ) := by exact_mod_cast (div_eq_iff hqC).mp hdiv
        exact hqd ⟨n, by linarith⟩
      have hzq : z ^ q = 1 := by
        change Complex.exp (2 * Real.pi * (d : ℂ) / (q : ℂ) * Complex.I) ^ q = 1
        rw [← Complex.exp_nat_mul]
        have harg : (q : ℂ) * (2 * Real.pi * (d : ℂ) / (q : ℂ) * Complex.I) =
            (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hqC]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hre : (∑ k ∈ Finset.range q, z ^ k).re = 0 := by
        rw [geom_sum_eq hz_ne, hzq, sub_self, zero_div]; rfl
      rw [Complex.re_sum] at hre
      have hsum_range :
          ∑ k ∈ Finset.range q,
              Real.cos (Real.pi * ((2 * d : ℤ) : ℝ) * (k : ℝ) / (q : ℝ)) = 0 := by
        convert hre using 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change Real.cos (Real.pi * ((2 * d : ℤ) : ℝ) * (k : ℝ) / (q : ℝ)) =
          (Complex.exp (2 * Real.pi * (d : ℂ) / (q : ℂ) * Complex.I) ^ k).re
        rw [← Complex.exp_nat_mul]
        have harg :
            (k : ℂ) * (2 * Real.pi * (d : ℂ) / (q : ℂ) * Complex.I) =
              (((Real.pi * ((2 * d : ℤ) : ℝ) * (k : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
      have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at hsum_range
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at hsum_range
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      have hneg : ∀ k ∈ Finset.Ico 1 q,
          Real.cos (Real.pi * (M : ℝ) * ((q - k : ℕ) : ℝ) / (q : ℝ)) =
            -Real.cos (Real.pi * (M : ℝ) * (k : ℝ) / (q : ℝ)) := by
        intro k hk
        rw [Nat.cast_sub (Finset.mem_Ico.mp hk).2.le]
        have harg :
            Real.pi * (M : ℝ) * ((q : ℝ) - (k : ℝ)) / (q : ℝ) =
              (M : ℝ) * Real.pi - Real.pi * (M : ℝ) * (k : ℝ) / (q : ℝ) := by
          field_simp [hqR]
        rw [harg, cos_odd_mul_pi_sub M _ h2]
      have hsum_eq :
          ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M : ℝ) * (k : ℝ) / (q : ℝ)) =
            -(∑ k ∈ Finset.Ico 1 q,
              Real.cos (Real.pi * (M : ℝ) * (k : ℝ) / (q : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ ↦ q - k) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
          (fun k hk ↦ ?_) (fun k hk ↦ by linarith [hneg k hk])
        · rw [Finset.mem_Ico] at hk ⊢; omega
        · rw [Finset.mem_Ico] at ha hb; omega
        · rw [Finset.mem_Ico] at hk
          exact ⟨q - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      linarith

/-! ### Modular $S$-Matrix on `KacIdx` and `Primary` -/

/-- Explicit modular $S$-matrix entry $S_{(r, s), (\rho, \sigma)}$ of $\mathcal{M}(p, q)$ on
Kac table coordinates (Section 2.1). -/
@[expose]
noncomputable def modularS (p q : ℕ) (a b : KacIdx p q) : ℝ :=
  2 * Real.sqrt (2 / ((p : ℝ) * q)) * (-1 : ℝ) ^ (1 + a.s * b.r + a.r * b.s) *
    Real.sin (Real.pi * (p : ℝ) / q * a.r * b.r) *
    Real.sin (Real.pi * (q : ℝ) / p * a.s * b.s)

lemma modularS_def (p q : ℕ) (a b : KacIdx p q) :
    modularS p q a b =
      2 * Real.sqrt (2 / ((p : ℝ) * q)) * (-1 : ℝ) ^ (1 + a.s * b.r + a.r * b.s) *
        Real.sin (Real.pi * (p : ℝ) / q * a.r * b.r) *
        Real.sin (Real.pi * (q : ℝ) / p * a.s * b.s) := rfl

theorem modularS_symm (p q : ℕ) (a b : KacIdx p q) :
    modularS p q a b = modularS p q b a := by
  simp only [modularS_def]
  have h1 : 1 + a.s * b.r + a.r * b.s = 1 + b.s * a.r + b.r * a.s := by ring
  rw [h1]
  ring

theorem modularS_flip_left {p q : ℕ} (a b : KacIdx p q) :
    modularS p q a.flip b = modularS p q a b := by
  simp only [modularS_def, KacIdx.flip_r, KacIdx.flip_s]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.hs_pos; have := a.hs_lt; omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.hr_pos; have := a.hr_lt; omega)
  rw [Nat.cast_sub a.hr_lt.le, Nat.cast_sub a.hs_lt.le]
  have harg1 :
      Real.pi * (p : ℝ) / q * ((q : ℝ) - a.r) * b.r =
        ((p * b.r : ℕ) : ℝ) * Real.pi - Real.pi * (p : ℝ) / q * a.r * b.r := by
    push_cast; field_simp [hq0]
  have harg2 :
      Real.pi * (q : ℝ) / p * ((p : ℝ) - a.s) * b.s =
        ((q * b.s : ℕ) : ℝ) * Real.pi - Real.pi * (q : ℝ) / p * a.s * b.s := by
    push_cast; field_simp [hp0]
  rw [harg1, harg2, sin_nat_mul_pi_sub, sin_nat_mul_pi_sub]
  have hpow :
      (-1 : ℝ) ^ (1 + (p - a.s) * b.r + (q - a.r) * b.s) *
          (-((-1 : ℝ) ^ (p * b.r))) * (-((-1 : ℝ) ^ (q * b.s))) =
        (-1 : ℝ) ^ (1 + a.s * b.r + a.r * b.s) := by
    have hmul :
        (-1 : ℝ) ^ (1 + (p - a.s) * b.r + (q - a.r) * b.s) *
            (-((-1 : ℝ) ^ (p * b.r))) * (-((-1 : ℝ) ^ (q * b.s))) =
          (-1 : ℝ) ^ (1 + (p - a.s) * b.r + (q - a.r) * b.s + p * b.r + q * b.s) := by
      simp only [pow_add]; ring
    rw [hmul]
    apply neg_one_pow_eq_of_mod_two_eq
    have hr := a.hr_lt.le
    have hs := a.hs_lt.le
    have hsum :
        (p - a.s) * b.r + a.s * b.r = p * b.r ∧
        (q - a.r) * b.s + a.r * b.s = q * b.s := by
      constructor <;> [rw [← Nat.add_mul, Nat.sub_add_cancel hs];
        rw [← Nat.add_mul, Nat.sub_add_cancel hr]]
    omega
  calc
    2 * Real.sqrt (2 / ((p : ℝ) * q)) * (-1 : ℝ) ^ (1 + (p - a.s) * b.r + (q - a.r) * b.s) *
        (-((-1 : ℝ) ^ (p * b.r)) * Real.sin (Real.pi * (p : ℝ) / q * a.r * b.r)) *
        (-((-1 : ℝ) ^ (q * b.s)) * Real.sin (Real.pi * (q : ℝ) / p * a.s * b.s))
      = 2 * Real.sqrt (2 / ((p : ℝ) * q)) *
          ((-1 : ℝ) ^ (1 + (p - a.s) * b.r + (q - a.r) * b.s) *
            (-((-1 : ℝ) ^ (p * b.r))) * (-((-1 : ℝ) ^ (q * b.s)))) *
          Real.sin (Real.pi * (p : ℝ) / q * a.r * b.r) *
          Real.sin (Real.pi * (q : ℝ) / p * a.s * b.s) := by ring
    _ = 2 * Real.sqrt (2 / ((p : ℝ) * q)) * (-1 : ℝ) ^ (1 + a.s * b.r + a.r * b.s) *
          Real.sin (Real.pi * (p : ℝ) / q * a.r * b.r) *
          Real.sin (Real.pi * (q : ℝ) / p * a.s * b.s) := by rw [hpow]

theorem modularS_flip_right {p q : ℕ} (a b : KacIdx p q) :
    modularS p q a b.flip = modularS p q a b := by
  rw [modularS_symm, modularS_flip_left, modularS_symm]

theorem modularS_vac_ne_zero {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (b : KacIdx p q) : modularS p q (KacIdx.vac hp hq) b ≠ 0 := by
  simp only [modularS_def, KacIdx.vac_r, KacIdx.vac_s, Nat.cast_one, mul_one]
  have h1 : (2 : ℝ) * Real.sqrt (2 / ((p : ℝ) * q)) ≠ 0 := by
    have hpR : (0 : ℝ) < p := by positivity
    have hqR : (0 : ℝ) < q := by positivity
    positivity
  have h2 : (-1 : ℝ) ^ (1 + 1 * b.r + 1 * b.s) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : Real.sin (Real.pi * (p : ℝ) / q * b.r) ≠ 0 :=
    sin_pi_mul_coprime_ne_zero hpq b.hr_pos b.hr_lt
  have h4 : Real.sin (Real.pi * (q : ℝ) / p * b.s) ≠ 0 :=
    sin_pi_mul_coprime_ne_zero hpq.symm b.hs_pos b.hs_lt
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

/-- The modular $S$-matrix descended to identified primaries `Primary p q`. -/
noncomputable def Primary.sMatrix {p q : ℕ} : Primary p q → Primary p q → ℝ :=
  Quotient.lift₂ (modularS p q) (by
    intro a₁ b₁ a₂ b₂ ha hb
    have h1 : modularS p q a₁ b₁ = modularS p q a₂ b₁ := by
      rcases ha with rfl | rfl
      · rfl
      · exact modularS_flip_left a₂ b₁
    have h2 : modularS p q a₂ b₁ = modularS p q a₂ b₂ := by
      rcases hb with rfl | rfl
      · rfl
      · exact modularS_flip_right a₂ b₂
    exact h1.trans h2)

@[simp]
theorem Primary.sMatrix_mk {p q : ℕ} (a b : KacIdx p q) :
    (Primary.mk a).sMatrix (Primary.mk b) = modularS p q a b := by
  unfold Primary.sMatrix
  rw [Primary.mk_def, Primary.mk_def, Quotient.lift₂_mk]

/-- Symmetry `S_{uv} = S_{vu}` of the modular $S$-matrix on `Primary p q`. -/
theorem Primary.sMatrix_symm {p q : ℕ} (u v : Primary p q) :
    u.sMatrix v = v.sMatrix u := by
  induction u using Primary.ind with | h a =>
  induction v using Primary.ind with | h b =>
  simp only [Primary.sMatrix_mk]
  exact modularS_symm p q a b

/-- Nonvanishing of the vacuum row `S_{0u} ≠ 0` of the modular $S$-matrix for coprime `(p, q)`. -/
theorem Primary.sMatrix_vac_ne_zero {p q : ℕ} (hpq : Nat.Coprime p q)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (u : Primary p q) :
    (Primary.vac hp hq).sMatrix u ≠ 0 := by
  induction u using Primary.ind with | h b =>
  rw [Primary.vac_eq_mk, Primary.sMatrix_mk]
  exact modularS_vac_ne_zero hpq hp hq b

/-! ### Orthogonality $S^2 = I$ -/

private lemma sum_Ico_sin_mul_sin_parity {p q r m : ℕ} (hpq : Nat.Coprime p q)
    (hr1 : 1 ≤ r) (hrq : r < q) (hm1 : 1 ≤ m) (hmq : m < q) (ε : ℕ)
    (hpar : (2 : ℤ) ∣ (p : ℤ) * ((r : ℤ) - m) + ((ε % 2 : ℕ) : ℤ) * q) :
    ∑ k ∈ Finset.Ico 1 q,
        (-1 : ℝ) ^ (ε * k) * Real.sin (Real.pi * (p : ℝ) / q * r * k) *
          Real.sin (Real.pi * (p : ℝ) / q * m * k) =
      if r = m ∧ ε % 2 = 0 then (q : ℝ) / 2
      else if r + m = q ∧ (p + ε) % 2 = 0 then -((q : ℝ) / 2)
      else 0 := by
  have hq0 : 0 < q := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  let e : ℕ := ε % 2
  let M1 : ℤ := (p : ℤ) * ((r : ℤ) - m) + (e : ℤ) * q
  let M2 : ℤ := (p : ℤ) * ((r : ℤ) + m) + (e : ℤ) * q
  have hpar' : (2 : ℤ) ∣ M1 := hpar
  have hM2_even : (2 : ℤ) ∣ M2 := by
    have hdiff : M2 = M1 + 2 * (p : ℤ) * m := by dsimp [M1, M2]; ring
    rw [hdiff]
    rcases hpar' with ⟨t, ht⟩
    exact ⟨t + p * m, by linarith⟩
  have hstep :
      2 * ∑ k ∈ Finset.Ico 1 q,
          (-1 : ℝ) ^ (ε * k) * Real.sin (Real.pi * (p : ℝ) / q * r * k) *
            Real.sin (Real.pi * (p : ℝ) / q * m * k) =
        ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M1 : ℝ) * (k : ℝ) / q) -
          ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M2 : ℝ) * (k : ℝ) / q) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign : (-1 : ℝ) ^ (ε * k) = (-1 : ℝ) ^ (e * k) := by
      apply neg_one_pow_eq_of_mod_two_eq
      dsimp [e]; simp [Nat.mul_mod]
    have hM1R : (M1 : ℝ) = (p : ℝ) * ((r : ℝ) - m) + (e : ℝ) * q := by
      dsimp [M1]; push_cast; ring
    have hM2R : (M2 : ℝ) = (p : ℝ) * ((r : ℝ) + m) + (e : ℝ) * q := by
      dsimp [M2]; push_cast; ring
    have hcos1 :
        Real.cos (Real.pi * (M1 : ℝ) * (k : ℝ) / q) =
          (-1 : ℝ) ^ (e * k) *
            Real.cos (Real.pi * (p : ℝ) / q * ((r : ℝ) - m) * k) := by
      have harg : Real.pi * (M1 : ℝ) * (k : ℝ) / q =
          Real.pi * (p : ℝ) / q * ((r : ℝ) - m) * k +
            ((e * k : ℕ) : ℝ) * Real.pi := by
        rw [hM1R]; push_cast; field_simp [hqR]
      rw [harg, Real.cos_add_nat_mul_pi]
    have hcos2 :
        Real.cos (Real.pi * (M2 : ℝ) * (k : ℝ) / q) =
          (-1 : ℝ) ^ (e * k) *
            Real.cos (Real.pi * (p : ℝ) / q * ((r : ℝ) + m) * k) := by
      have harg : Real.pi * (M2 : ℝ) * (k : ℝ) / q =
          Real.pi * (p : ℝ) / q * ((r : ℝ) + m) * k +
            ((e * k : ℕ) : ℝ) * Real.pi := by
        rw [hM2R]; push_cast; field_simp [hqR]
      rw [harg, Real.cos_add_nat_mul_pi]
    have hA :
        Real.pi * (p : ℝ) / q * ((r : ℝ) - m) * k =
          Real.pi * (p : ℝ) / q * r * k - Real.pi * (p : ℝ) / q * m * k := by ring
    have hB :
        Real.pi * (p : ℝ) / q * ((r : ℝ) + m) * k =
          Real.pi * (p : ℝ) / q * r * k + Real.pi * (p : ℝ) / q * m * k := by ring
    rw [hcos1, hcos2, hA, hB, Real.cos_sub, Real.cos_add, hsign]
    ring
  have hdvd1 : (2 * (q : ℤ) : ℤ) ∣ M1 ↔ r = m ∧ ε % 2 = 0 := by
    constructor
    · rintro ⟨t, ht⟩
      have hqd : (q : ℤ) ∣ (p : ℤ) * ((r : ℤ) - m) := by
        refine ⟨2 * t - (e : ℤ), ?_⟩
        dsimp [M1] at ht; linarith
      have hnat : q ∣ p * Int.natAbs ((r : ℤ) - m) := by
        have hd := Int.natAbs_dvd_natAbs.mpr hqd
        simpa [Int.natAbs_mul] using hd
      have hqr : q ∣ Int.natAbs ((r : ℤ) - m) := hpq.symm.dvd_of_dvd_mul_left hnat
      have hzero : Int.natAbs ((r : ℤ) - m) = 0 := by
        by_contra hne
        have hpos : 0 < Int.natAbs ((r : ℤ) - m) := Nat.pos_of_ne_zero hne
        have hle := Nat.le_of_dvd hpos hqr
        omega
      have hrm : r = m := by omega
      subst hrm
      have hmod : ε % 2 = 0 := by
        dsimp [M1] at ht
        have h0 : (e : ℤ) * q = (2 * t) * q := by linarith
        have h1 : (e : ℤ) = 2 * t := mul_right_cancel₀ (by positivity) h0
        dsimp [e] at h1; omega
      exact ⟨rfl, hmod⟩
    · rintro ⟨rfl, hε0⟩
      refine ⟨0, ?_⟩
      have he0 : e = 0 := hε0
      dsimp [M1]
      rw [he0]
      simp
  have hdvd2 : (2 * (q : ℤ) : ℤ) ∣ M2 ↔ r + m = q ∧ (p + ε) % 2 = 0 := by
    constructor
    · rintro ⟨t, ht⟩
      have hqd : (q : ℤ) ∣ (p : ℤ) * ((r : ℤ) + m) := by
        refine ⟨2 * t - (e : ℤ), ?_⟩
        dsimp [M2] at ht; linarith
      have hnat : q ∣ p * (r + m) := by
        rw [← Int.natCast_dvd_natCast]
        simpa using hqd
      have hqr : q ∣ r + m := hpq.symm.dvd_of_dvd_mul_left hnat
      rcases hqr with ⟨s, hs⟩
      have hs1 : s = 1 := by
        have h1 : 0 < q * s := by omega
        have h2 : q * s < 2 * q := by omega
        nlinarith
      have hrm : r + m = q := by rw [hs, hs1, mul_one]
      have hpe : (p + ε) % 2 = 0 := by
        dsimp [M2] at ht
        have hrZ : (r : ℤ) + m = q := by exact_mod_cast hrm
        rw [hrZ] at ht
        have h0 : ((p : ℤ) + (e : ℤ)) * q = (2 * t) * q := by linarith
        have h1 : (p : ℤ) + (e : ℤ) = 2 * t := mul_right_cancel₀ (by positivity) h0
        dsimp [e] at h1; omega
      exact ⟨hrm, hpe⟩
    · rintro ⟨hrm, hpe⟩
      refine ⟨((p : ℤ) + (e : ℤ)) / 2, ?_⟩
      have h2 : (2 : ℤ) ∣ (p : ℤ) + (e : ℤ) := by dsimp [e]; omega
      rcases h2 with ⟨w, hw⟩
      dsimp [M2]
      have hrmZ : (r : ℤ) + m = q := by exact_mod_cast hrm
      rw [hrmZ, show (p : ℤ) * q + (e : ℤ) * q = ((p : ℤ) + (e : ℤ)) * q by ring, hw,
        Int.mul_ediv_cancel_left _ (by omega)]
      ring
  have h1 :
      ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M1 : ℝ) * (k : ℝ) / q) =
        if r = m ∧ ε % 2 = 0 then (q : ℝ) - 1 else -1 := by
    rw [sum_Ico_cos_pi_mul_div q hq0 M1, ite_eq_left_iff.mpr (fun hn ↦ absurd hpar' hn)]
    by_cases h1a : (2 * (q : ℤ) : ℤ) ∣ M1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1a hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hdvd1.mp h1a) hn)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1a),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hdvd1.mpr h) h1a)]
  have h2 :
      ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M2 : ℝ) * (k : ℝ) / q) =
        if r + m = q ∧ (p + ε) % 2 = 0 then (q : ℝ) - 1 else -1 := by
    rw [sum_Ico_cos_pi_mul_div q hq0 M2, ite_eq_left_iff.mpr (fun hn ↦ absurd hM2_even hn)]
    by_cases h2a : (2 * (q : ℤ) : ℤ) ∣ M2
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2a hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hdvd2.mp h2a) hn)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2a),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hdvd2.mpr h) h2a)]
  have himp : ¬ ((r = m ∧ ε % 2 = 0) ∧ (r + m = q ∧ (p + ε) % 2 = 0)) := by
    rintro ⟨⟨rfl, hε0⟩, hrm, hpe⟩
    have hq2 : 2 ∣ q := by omega
    have hp2 : 2 ∣ p := by omega
    exact Nat.not_coprime_of_dvd_of_dvd (by decide) hp2 hq2 hpq
  rw [h1, h2] at hstep
  by_cases hA : r = m ∧ ε % 2 = 0
  · have hB : ¬ (r + m = q ∧ (p + ε) % 2 = 0) := fun hb ↦ himp ⟨hA, hb⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hA hn),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hB)] at hstep
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hA hn)]
    linarith
  · by_cases hB : r + m = q ∧ (p + ε) % 2 = 0
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hB hn)] at hstep
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hB hn)]
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hB)] at hstep
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hB)]
      linarith

private lemma sum_Ico_sin_mul_sin_odd_parity {p q r m : ℕ} (hq : 0 < q) (ε : ℕ)
    (hodd : ¬ (2 : ℤ) ∣ (p : ℤ) * ((r : ℤ) - m) + ((ε % 2 : ℕ) : ℤ) * q) :
    ∑ k ∈ Finset.Ico 1 q,
        (-1 : ℝ) ^ (ε * k) * Real.sin (Real.pi * (p : ℝ) / q * r * k) *
          Real.sin (Real.pi * (p : ℝ) / q * m * k) = 0 := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let e : ℕ := ε % 2
  let M1 : ℤ := (p : ℤ) * ((r : ℤ) - m) + (e : ℤ) * q
  let M2 : ℤ := (p : ℤ) * ((r : ℤ) + m) + (e : ℤ) * q
  have hodd' : ¬ (2 : ℤ) ∣ M1 := hodd
  have hodd2 : ¬ (2 : ℤ) ∣ M2 := by
    have hdiff : M2 = M1 + 2 * (p : ℤ) * m := by dsimp [M1, M2]; ring
    rw [hdiff]
    intro ⟨t, ht⟩
    exact hodd' ⟨t - p * m, by linarith⟩
  have hstep :
      2 * ∑ k ∈ Finset.Ico 1 q,
          (-1 : ℝ) ^ (ε * k) * Real.sin (Real.pi * (p : ℝ) / q * r * k) *
            Real.sin (Real.pi * (p : ℝ) / q * m * k) =
        ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M1 : ℝ) * (k : ℝ) / q) -
          ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M2 : ℝ) * (k : ℝ) / q) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign : (-1 : ℝ) ^ (ε * k) = (-1 : ℝ) ^ (e * k) := by
      apply neg_one_pow_eq_of_mod_two_eq
      dsimp [e]; simp [Nat.mul_mod]
    have hM1R : (M1 : ℝ) = (p : ℝ) * ((r : ℝ) - m) + (e : ℝ) * q := by
      dsimp [M1]; push_cast; ring
    have hM2R : (M2 : ℝ) = (p : ℝ) * ((r : ℝ) + m) + (e : ℝ) * q := by
      dsimp [M2]; push_cast; ring
    have hcos1 :
        Real.cos (Real.pi * (M1 : ℝ) * (k : ℝ) / q) =
          (-1 : ℝ) ^ (e * k) *
            Real.cos (Real.pi * (p : ℝ) / q * ((r : ℝ) - m) * k) := by
      have harg : Real.pi * (M1 : ℝ) * (k : ℝ) / q =
          Real.pi * (p : ℝ) / q * ((r : ℝ) - m) * k +
            ((e * k : ℕ) : ℝ) * Real.pi := by
        rw [hM1R]; push_cast; field_simp [hqR]
      rw [harg, Real.cos_add_nat_mul_pi]
    have hcos2 :
        Real.cos (Real.pi * (M2 : ℝ) * (k : ℝ) / q) =
          (-1 : ℝ) ^ (e * k) *
            Real.cos (Real.pi * (p : ℝ) / q * ((r : ℝ) + m) * k) := by
      have harg : Real.pi * (M2 : ℝ) * (k : ℝ) / q =
          Real.pi * (p : ℝ) / q * ((r : ℝ) + m) * k +
            ((e * k : ℕ) : ℝ) * Real.pi := by
        rw [hM2R]; push_cast; field_simp [hqR]
      rw [harg, Real.cos_add_nat_mul_pi]
    have hA :
        Real.pi * (p : ℝ) / q * ((r : ℝ) - m) * k =
          Real.pi * (p : ℝ) / q * r * k - Real.pi * (p : ℝ) / q * m * k := by ring
    have hB :
        Real.pi * (p : ℝ) / q * ((r : ℝ) + m) * k =
          Real.pi * (p : ℝ) / q * r * k + Real.pi * (p : ℝ) / q * m * k := by ring
    rw [hcos1, hcos2, hA, hB, Real.cos_sub, Real.cos_add, hsign]
    ring
  have h1 : ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M1 : ℝ) * (k : ℝ) / q) = 0 := by
    rw [sum_Ico_cos_pi_mul_div q hq M1]
    have h2q : ¬ (2 * (q : ℤ) : ℤ) ∣ M1 := fun ⟨t, ht⟩ ↦ hodd' ⟨(q : ℤ) * t, by linarith⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2q), ite_eq_right_iff.mpr (fun h ↦ absurd h hodd')]
  have h2 : ∑ k ∈ Finset.Ico 1 q, Real.cos (Real.pi * (M2 : ℝ) * (k : ℝ) / q) = 0 := by
    rw [sum_Ico_cos_pi_mul_div q hq M2]
    have h2q : ¬ (2 * (q : ℤ) : ℤ) ∣ M2 := fun ⟨t, ht⟩ ↦ hodd2 ⟨(q : ℤ) * t, by linarith⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2q), ite_eq_right_iff.mpr (fun h ↦ absurd h hodd2)]
  rw [h1, h2, sub_zero] at hstep
  linarith

theorem modularS_orthog_kacIdx {p q : ℕ} (hpq : Nat.Coprime p q) (a b : KacIdx p q) :
    ∑ d : KacIdx p q, modularS p q a d * modularS p q b d =
      if a = b ∨ a = b.flip then 2 else 0 := by
  have hp0 : 0 < p := by have := a.hs_pos; have := a.hs_lt; omega
  have hq0 : 0 < q := by have := a.hr_pos; have := a.hr_lt; omega
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have hsqrt : Real.sqrt (2 / ((p : ℝ) * q)) * Real.sqrt (2 / ((p : ℝ) * q)) =
      2 / ((p : ℝ) * q) :=
    Real.mul_self_sqrt (by positivity)
  have hfactor :
      ∑ d : KacIdx p q, modularS p q a d * modularS p q b d =
        (8 / ((p : ℝ) * q)) *
          (∑ k ∈ Finset.Ico 1 q, (-1 : ℝ) ^ ((a.s + b.s) * k) *
            Real.sin (Real.pi * (p : ℝ) / q * a.r * k) *
            Real.sin (Real.pi * (p : ℝ) / q * b.r * k)) *
          (∑ l ∈ Finset.Ico 1 p, (-1 : ℝ) ^ ((a.r + b.r) * l) *
            Real.sin (Real.pi * (q : ℝ) / p * a.s * l) *
            Real.sin (Real.pi * (q : ℝ) / p * b.s * l)) := by
    rw [← Equiv.sum_comp (KacIdx.equivFinProd p q).symm]
    rw [Fintype.sum_prod_type]
    have hbij1 : ∀ f : ℕ → ℝ,
        ∑ x : Fin (q - 1), f (x.1 + 1) = ∑ k ∈ Finset.Ico 1 q, f k := by
      intro f
      refine Finset.sum_bij (fun x _ ↦ x.1 + 1)
        (fun x _ ↦ by rw [Finset.mem_Ico]; have := x.2; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _,
          by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    have hbij2 : ∀ f : ℕ → ℝ,
        ∑ y : Fin (p - 1), f (y.1 + 1) = ∑ l ∈ Finset.Ico 1 p, f l := by
      intro f
      refine Finset.sum_bij (fun y _ ↦ y.1 + 1)
        (fun y _ ↦ by rw [Finset.mem_Ico]; have := y.2; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun l hl ↦ by rw [Finset.mem_Ico] at hl; exact ⟨⟨l - 1, by omega⟩, Finset.mem_univ _,
          by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    calc
      ∑ x : Fin (q - 1), ∑ y : Fin (p - 1),
          modularS p q a ((KacIdx.equivFinProd p q).symm (x, y)) *
            modularS p q b ((KacIdx.equivFinProd p q).symm (x, y))
        = ∑ x : Fin (q - 1), ∑ y : Fin (p - 1),
            (8 / ((p : ℝ) * q)) *
              ((-1 : ℝ) ^ ((a.s + b.s) * (x.1 + 1)) *
                Real.sin (Real.pi * (p : ℝ) / q * a.r * (x.1 + 1 : ℕ)) *
                Real.sin (Real.pi * (p : ℝ) / q * b.r * (x.1 + 1 : ℕ))) *
              ((-1 : ℝ) ^ ((a.r + b.r) * (y.1 + 1)) *
                Real.sin (Real.pi * (q : ℝ) / p * a.s * (y.1 + 1 : ℕ)) *
                Real.sin (Real.pi * (q : ℝ) / p * b.s * (y.1 + 1 : ℕ))) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [modularS_def, KacIdx.equivFinProd_symm_r, KacIdx.equivFinProd_symm_s]
          have hpow :
              (-1 : ℝ) ^ (1 + a.s * (x.1 + 1) + a.r * (y.1 + 1)) *
                  (-1 : ℝ) ^ (1 + b.s * (x.1 + 1) + b.r * (y.1 + 1)) =
                (-1 : ℝ) ^ ((a.s + b.s) * (x.1 + 1)) *
                  (-1 : ℝ) ^ ((a.r + b.r) * (y.1 + 1)) := by
            rw [← pow_add, ← pow_add]
            apply neg_one_pow_eq_of_mod_two_eq
            ring_nf
            omega
          calc
            (2 * Real.sqrt (2 / ((p : ℝ) * q)) *
                (-1 : ℝ) ^ (1 + a.s * (x.1 + 1) + a.r * (y.1 + 1)) *
                Real.sin (Real.pi * (p : ℝ) / q * a.r * ↑(x.1 + 1)) *
                Real.sin (Real.pi * (q : ℝ) / p * a.s * ↑(y.1 + 1))) *
              (2 * Real.sqrt (2 / ((p : ℝ) * q)) *
                (-1 : ℝ) ^ (1 + b.s * (x.1 + 1) + b.r * (y.1 + 1)) *
                Real.sin (Real.pi * (p : ℝ) / q * b.r * ↑(x.1 + 1)) *
                Real.sin (Real.pi * (q : ℝ) / p * b.s * ↑(y.1 + 1)))
              = 4 * (Real.sqrt (2 / ((p : ℝ) * q)) * Real.sqrt (2 / ((p : ℝ) * q))) *
                  ((-1 : ℝ) ^ (1 + a.s * (x.1 + 1) + a.r * (y.1 + 1)) *
                    (-1 : ℝ) ^ (1 + b.s * (x.1 + 1) + b.r * (y.1 + 1))) *
                  (Real.sin (Real.pi * (p : ℝ) / q * a.r * ↑(x.1 + 1)) *
                    Real.sin (Real.pi * (p : ℝ) / q * b.r * ↑(x.1 + 1))) *
                  (Real.sin (Real.pi * (q : ℝ) / p * a.s * ↑(y.1 + 1)) *
                    Real.sin (Real.pi * (q : ℝ) / p * b.s * ↑(y.1 + 1))) := by ring
            _ = (8 / ((p : ℝ) * q)) *
                  ((-1 : ℝ) ^ ((a.s + b.s) * (x.1 + 1)) *
                    Real.sin (Real.pi * (p : ℝ) / q * a.r * ↑(x.1 + 1)) *
                    Real.sin (Real.pi * (p : ℝ) / q * b.r * ↑(x.1 + 1))) *
                  ((-1 : ℝ) ^ ((a.r + b.r) * (y.1 + 1)) *
                    Real.sin (Real.pi * (q : ℝ) / p * a.s * ↑(y.1 + 1)) *
                    Real.sin (Real.pi * (q : ℝ) / p * b.s * ↑(y.1 + 1))) := by
                rw [hsqrt, hpow]; ring
      _ = (8 / ((p : ℝ) * q)) *
            (∑ x : Fin (q - 1),
              (-1 : ℝ) ^ ((a.s + b.s) * (x.1 + 1)) *
                Real.sin (Real.pi * (p : ℝ) / q * a.r * ↑(x.1 + 1)) *
                Real.sin (Real.pi * (p : ℝ) / q * b.r * ↑(x.1 + 1))) *
            (∑ y : Fin (p - 1),
              (-1 : ℝ) ^ ((a.r + b.r) * (y.1 + 1)) *
                Real.sin (Real.pi * (q : ℝ) / p * a.s * ↑(y.1 + 1)) *
                Real.sin (Real.pi * (q : ℝ) / p * b.s * ↑(y.1 + 1))) := by
          have hpull : ∀ (c : ℝ) (f : Fin (q - 1) → ℝ) (g : Fin (p - 1) → ℝ),
              ∑ x : Fin (q - 1), ∑ y : Fin (p - 1), c * f x * g y =
                c * (∑ x : Fin (q - 1), f x) * (∑ y : Fin (p - 1), g y) := by
            intro c f g
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          exact hpull _ _ _
      _ = _ := by
          rw [hbij1 (fun k ↦ (-1 : ℝ) ^ ((a.s + b.s) * k) *
              Real.sin (Real.pi * (p : ℝ) / q * a.r * k) *
              Real.sin (Real.pi * (p : ℝ) / q * b.r * k)),
            hbij2 (fun l ↦ (-1 : ℝ) ^ ((a.r + b.r) * l) *
              Real.sin (Real.pi * (q : ℝ) / p * a.s * l) *
              Real.sin (Real.pi * (q : ℝ) / p * b.s * l))]
  rw [hfactor]
  have hparEquiv :
      ((2 : ℤ) ∣ (p : ℤ) * ((a.r : ℤ) - b.r) + (((a.s + b.s) % 2 : ℕ) : ℤ) * q) ↔
        ((2 : ℤ) ∣ (q : ℤ) * ((a.s : ℤ) - b.s) + (((a.r + b.r) % 2 : ℕ) : ℤ) * p) := by
    have hsum_even :
        (2 : ℤ) ∣ ((p : ℤ) * ((a.r : ℤ) - b.r) + (((a.s + b.s) % 2 : ℕ) : ℤ) * q) +
          ((q : ℤ) * ((a.s : ℤ) - b.s) + (((a.r + b.r) % 2 : ℕ) : ℤ) * p) := by
      have hr : (2 : ℤ) ∣ ((a.r : ℤ) - b.r + (((a.r + b.r) % 2 : ℕ) : ℤ)) := by omega
      have hs : (2 : ℤ) ∣ ((a.s : ℤ) - b.s + (((a.s + b.s) % 2 : ℕ) : ℤ)) := by omega
      rcases hr with ⟨u, hu⟩; rcases hs with ⟨v, hv⟩
      refine ⟨(p : ℤ) * u + (q : ℤ) * v, ?_⟩
      calc
        (p : ℤ) * ((a.r : ℤ) - b.r) + (((a.s + b.s) % 2 : ℕ) : ℤ) * q +
            ((q : ℤ) * ((a.s : ℤ) - b.s) + (((a.r + b.r) % 2 : ℕ) : ℤ) * p)
          = (p : ℤ) * ((a.r : ℤ) - b.r + (((a.r + b.r) % 2 : ℕ) : ℤ)) +
              (q : ℤ) * ((a.s : ℤ) - b.s + (((a.s + b.s) % 2 : ℕ) : ℤ)) := by ring
        _ = 2 * ((p : ℤ) * u + (q : ℤ) * v) := by rw [hu, hv]; ring
    rcases hsum_even with ⟨w, hw⟩
    constructor <;> rintro ⟨t, ht⟩ <;> [refine ⟨w - t, by linarith⟩; refine ⟨w - t, by linarith⟩]
  by_cases hpar : (2 : ℤ) ∣ (p : ℤ) * ((a.r : ℤ) - b.r) + (((a.s + b.s) % 2 : ℕ) : ℤ) * q
  · have hpar2 := hparEquiv.mp hpar
    rw [sum_Ico_sin_mul_sin_parity hpq a.hr_pos a.hr_lt b.hr_pos b.hr_lt (a.s + b.s) hpar,
      sum_Ico_sin_mul_sin_parity hpq.symm a.hs_pos a.hs_lt b.hs_pos b.hs_lt (a.r + b.r) hpar2]
    have hab1 : (a = b) ↔ (a.r = b.r ∧ (a.s + b.s) % 2 = 0) ∧
        (a.s = b.s ∧ (a.r + b.r) % 2 = 0) := by
      constructor
      · rintro rfl; exact ⟨⟨rfl, by omega⟩, ⟨rfl, by omega⟩⟩
      · rintro ⟨⟨hr, _⟩, ⟨hs, _⟩⟩; exact KacIdx.ext hr hs
    have hab2 : (a = b.flip) ↔
        (a.r + b.r = q ∧ (p + (a.s + b.s)) % 2 = 0) ∧
        (a.s + b.s = p ∧ (q + (a.r + b.r)) % 2 = 0) := by
      constructor
      · intro h
        have hr : a.r = q - b.r := congrArg KacIdx.r h
        have hs : a.s = p - b.s := congrArg KacIdx.s h
        have hbr := b.hr_lt.le
        have hbs := b.hs_lt.le
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · rintro ⟨⟨hr, _⟩, ⟨hs, _⟩⟩
        ext <;> simp <;> omega
    have hcross1 : ¬ ((a.r = b.r ∧ (a.s + b.s) % 2 = 0) ∧
        (a.s + b.s = p ∧ (q + (a.r + b.r)) % 2 = 0)) := by
      rintro ⟨⟨hr, hse⟩, hs, hqe⟩
      have hp2 : 2 ∣ p := by omega
      have hq2 : 2 ∣ q := by omega
      exact Nat.not_coprime_of_dvd_of_dvd (by decide) hp2 hq2 hpq
    have hcross2 : ¬ ((a.r + b.r = q ∧ (p + (a.s + b.s)) % 2 = 0) ∧
        (a.s = b.s ∧ (a.r + b.r) % 2 = 0)) := by
      rintro ⟨⟨hr, hpe⟩, hs, hre⟩
      have hp2 : 2 ∣ p := by omega
      have hq2 : 2 ∣ q := by omega
      exact Nat.not_coprime_of_dvd_of_dvd (by decide) hp2 hq2 hpq
    by_cases hA1 : a.r = b.r ∧ (a.s + b.s) % 2 = 0
    · by_cases hB1 : a.s = b.s ∧ (a.r + b.r) % 2 = 0
      · have hab : a = b ∨ a = b.flip := Or.inl (hab1.mpr ⟨hA1, hB1⟩)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hA1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hB1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hab hn)]
        field_simp [hpR, hqR]
        ring
      · by_cases hB2 : a.s + b.s = p ∧ (q + (a.r + b.r)) % 2 = 0
        · exact absurd ⟨hA1, hB2⟩ hcross1
        · have hne : ¬ (a = b ∨ a = b.flip) := by
            rintro (h | h)
            · exact hB1 (hab1.mp h).2
            · exact hcross1 ⟨hA1, (hab2.mp h).2⟩
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hA1 hn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hB1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hB2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          ring
    · by_cases hA2 : a.r + b.r = q ∧ (p + (a.s + b.s)) % 2 = 0
      · by_cases hB1 : a.s = b.s ∧ (a.r + b.r) % 2 = 0
        · exact absurd ⟨hA2, hB1⟩ hcross2
        · by_cases hB2 : a.s + b.s = p ∧ (q + (a.r + b.r)) % 2 = 0
          · have habf : a = b ∨ a = b.flip := Or.inr (hab2.mpr ⟨hA2, hB2⟩)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA1),
              ite_eq_left_iff.mpr (fun hn ↦ absurd hA2 hn),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hB1),
              ite_eq_left_iff.mpr (fun hn ↦ absurd hB2 hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd habf hn)]
            field_simp [hpR, hqR]
            ring
          · have hne : ¬ (a = b ∨ a = b.flip) := by
              rintro (h | h)
              · exact hA1 (hab1.mp h).1
              · exact hB2 (hab2.mp h).2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA1),
              ite_eq_left_iff.mpr (fun hn ↦ absurd hA2 hn),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hB1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hB2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
            ring
      · have hne : ¬ (a = b ∨ a = b.flip) := by
          rintro (h | h)
          · exact hA1 (hab1.mp h).1
          · exact hA2 (hab2.mp h).1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hA2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        ring
  · have hpar2 :
        ¬ (2 : ℤ) ∣ (q : ℤ) * ((a.s : ℤ) - b.s) + (((a.r + b.r) % 2 : ℕ) : ℤ) * p :=
      fun h ↦ hpar (hparEquiv.mpr h)
    rw [sum_Ico_sin_mul_sin_odd_parity hq0 (a.s + b.s) hpar,
      sum_Ico_sin_mul_sin_odd_parity hp0 (a.r + b.r) hpar2]
    have hne : ¬ (a = b ∨ a = b.flip) := by
      rintro (rfl | h)
      · apply hpar
        refine ⟨0, ?_⟩
        rw [show (a.s + a.s) % 2 = 0 by omega]
        simp
      · have hr : a.r = q - b.r := congrArg KacIdx.r h
        have hs : a.s = p - b.s := congrArg KacIdx.s h
        have hbr := b.hr_lt.le
        have hbs := b.hs_lt.le
        have hrZ : (a.r : ℤ) - b.r = (q : ℤ) - 2 * b.r := by omega
        have hp_even : (2 : ℤ) ∣ (p : ℤ) + (((a.s + b.s) % 2 : ℕ) : ℤ) := by omega
        rcases hp_even with ⟨u, hu⟩
        apply hpar
        refine ⟨u * q - (p : ℤ) * b.r, ?_⟩
        rw [hrZ]
        nlinarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    ring

/-- Orthogonality $S^2 = I$ of the modular $S$-matrix on identified primaries `Primary p q`. -/
theorem Primary.sMatrix_orthog {p q : ℕ} (hpq : Nat.Coprime p q) (u v : Primary p q) :
    ∑ d : Primary p q, u.sMatrix d * v.sMatrix d = if u = v then 1 else 0 := by
  induction u using Primary.ind with | h a =>
  induction v using Primary.ind with | h b =>
  let g : KacIdx p q → ℝ := fun d ↦ modularS p q a d * modularS p q b d
  have hfd :
      ∑ d : Primary p q, (Primary.mk a).sMatrix d * (Primary.mk b).sMatrix d =
        ∑ x : FundDomain p q, g x.1 := by
    rw [← Equiv.sum_comp (fundDomainEquivPrimary hpq)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [fundDomainEquivPrimary_apply, Primary.sMatrix_mk, Primary.sMatrix_mk]
  have hhalf :
      2 * ∑ x : FundDomain p q, g x.1 = ∑ d : KacIdx p q, g d := by
    classical
    have huniv :
        ∑ d : KacIdx p q, g d =
          (∑ d ∈ Finset.univ.filter (IsFundDomain p q), g d) +
            ∑ d ∈ Finset.univ.filter (fun x : KacIdx p q ↦ ¬ IsFundDomain p q x), g d := by
      have hdisj : Disjoint
          (Finset.univ.filter (IsFundDomain p q))
          (Finset.univ.filter (fun x : KacIdx p q ↦ ¬ IsFundDomain p q x)) :=
        Finset.disjoint_filter.mpr fun _ _ h h' ↦ h' h
      have hunion :
          Finset.univ.filter (IsFundDomain p q) ∪
            Finset.univ.filter (fun x : KacIdx p q ↦ ¬ IsFundDomain p q x) = Finset.univ := by
        ext x; simp [em]
      calc ∑ d : KacIdx p q, g d
          = ∑ d ∈ (Finset.univ.filter (IsFundDomain p q) ∪
              Finset.univ.filter (fun x : KacIdx p q ↦ ¬ IsFundDomain p q x)), g d := by
            rw [hunion]
        _ = _ := Finset.sum_union hdisj
    have hpos :
        ∑ x : FundDomain p q, g x.1 =
          ∑ d ∈ Finset.univ.filter (IsFundDomain p q), g d := by
      rw [← Finset.sum_subtype (Finset.univ.filter (IsFundDomain p q))
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g]
    have hneg :
        ∑ d ∈ Finset.univ.filter (fun x : KacIdx p q ↦ ¬ IsFundDomain p q x), g d =
          ∑ d ∈ Finset.univ.filter (IsFundDomain p q), g d := by
      refine Finset.sum_bij (fun x _ ↦ x.flip) (fun x hx ↦ ?_)
        (fun x _ y _ h ↦ KacIdx.flip_injective p q h) (fun y hy ↦ ?_) (fun x _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (isFundDomain_flip_iff hpq x).mpr hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨y.flip, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h ↦ (isFundDomain_flip_iff hpq y).mp h hy⟩, by simp⟩
      · dsimp [g]; rw [modularS_flip_right, modularS_flip_right]
    rw [huniv, hneg, hpos]; ring
  rw [hfd]
  have horth := modularS_orthog_kacIdx hpq a b
  change ∑ d : KacIdx p q, g d = _ at horth
  rw [← hhalf] at horth
  by_cases huv : Primary.mk a = Primary.mk b
  · have hEq : a = b ∨ a = b.flip := (Primary.mk_eq_iff a b).mp huv
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hEq hn)] at horth
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd huv hn)]
    linarith
  · have hNe : ¬ (a = b ∨ a = b.flip) := fun h ↦ huv ((Primary.mk_eq_iff a b).mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hNe)] at horth
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
    linarith

end Papers.arxiv_2407_21353
