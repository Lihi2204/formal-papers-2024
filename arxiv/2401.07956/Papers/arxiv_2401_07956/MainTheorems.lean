module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, "Vanishing coefficients in
   two $q$-series related to Legendre-signed partitions", arXiv:2401.07956,
   https://arxiv.org/abs/2401.07956, DOI: https://doi.org/10.1007/s40993-024-00566-x. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07956.Defs
public import Papers.arxiv_2401_07956.FiveDissection

import Papers.arxiv_2401_07956.Dissections

/-!
# Main Vanishing and Parity Theorems (`arXiv:2401.07956`)

Formalization of Sections 4 and 5 and the two main theorems of Taylor Daniels, *Vanishing
coefficients in two $q$-series related to Legendre-signed partitions* (`arXiv:2401.07956`),
together with non-vacuity witnesses and counterexamples documenting minor typos in the source
preprint. All results in this module are proved under standard Lean axioms.

## Main declarations

* Scaled type-10 components: `frakX`, `frakY`, `frakX_mul_phi50_pow_five`,
  `frakY_mul_phi50_pow_five`, `frakX_eq_type10Comp`, `frakY_eq_type10Comp`.
* Section 4 and Theorem 1.1: `frakX_two_mul_rogersR10Inv_sq`, `frakX_two_eq_zero`,
  `frakY_six_mul_rogersR10Inv_pow_four`, `frakY_six_eq_zero`, `type10Comp_p5Series_two`,
  `type10Comp_p5DagSeries_six`, `p5_ten_mul_add_two`, `p5Dag_ten_mul_add_six`, `theorem_X2Y6`.
* Section 5 and Theorem 1.2: `frakX_zero_sub_frakY_zero_eq`, `frakX_zero_eq_frakY_zero`,
  `frakX_eight_add_frakY_eight_eq`, `frakX_eight_add_frakY_eight_eq_zero`,
  `type10Comp_p5DagSeries_zero`, `type10Comp_p5DagSeries_eight`, `p5Dag_ten_mul`,
  `p5Dag_ten_mul_add_eight`, `theorem_XY8_XY0`.
* Non-vacuity and source-discrepancy counterexamples: `mainTheorems_nonvacuous`,
  `erratum_type10Comp_p5DagSeries_two_ne_zero`, `erratum_u1_repeated_exponent_ne_uSeries`,
  `erratum_sec5_XY0_symbolic_factor_ne`.
-/

public section

namespace Papers.arxiv_2401_07956

open scoped PowerSeries

/-! ### Scaled type-10 components `frakX` and `frakY` -/

/-- Scaled type-10 component `\mathfrak{X}_{[r]} = [\varphi_{10}^9 / (X \varphi_{50}^5)]_{[r]}`
as a formal power series in `ℤ⟦X⟧`. -/
noncomputable def frakX (r : ℕ) : ℤ⟦X⟧ :=
  type10Comp r (p5Series * phiSeries 10 ^ 9 * PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1)

theorem frakX_def (r : ℕ) :
    frakX r =
      type10Comp r (p5Series * phiSeries 10 ^ 9 * PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1) := by
  rfl

/-- Scaled type-10 component `\mathfrak{Y}_{[r]} = [\varphi_{10}^9 / (Y \varphi_{50}^5)]_{[r]}`
as a formal power series in `ℤ⟦X⟧`. -/
noncomputable def frakY (r : ℕ) : ℤ⟦X⟧ :=
  type10Comp r (p5DagSeries * phiSeries 10 ^ 9 * PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1)

theorem frakY_def (r : ℕ) :
    frakY r =
      type10Comp r
        (p5DagSeries * phiSeries 10 ^ 9 * PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1) := by
  rfl

private lemma constantCoeff_phiSeries_pow (m k : ℕ) (hm : 0 < m) :
    PowerSeries.constantCoeff (phiSeries m ^ k) = 1 := by
  rw [map_pow, constantCoeff_phiSeries hm, one_pow]

private lemma phi50_pow_five_mul_inv :
    phiSeries 50 ^ 5 * PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1 = 1 :=
  PowerSeries.mul_invOfUnit (phiSeries 50 ^ 5) 1
    (by simp [constantCoeff_phiSeries_pow 50 5 (by decide)])

private lemma inv_phi50_pow_five_eq_expand10 :
    PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1 =
      PowerSeries.expand 10 (by decide) (PowerSeries.invOfUnit (phiSeries 5 ^ 5) 1) := by
  have h50 : phiSeries 50 ^ 5 = PowerSeries.expand 10 (by decide) (phiSeries 5 ^ 5) := by
    rw [map_pow, phiSeries_expand (by decide) (by decide)]
  have h5 : phiSeries 5 ^ 5 * PowerSeries.invOfUnit (phiSeries 5 ^ 5) 1 = 1 :=
    PowerSeries.mul_invOfUnit (phiSeries 5 ^ 5) 1
      (by simp [constantCoeff_phiSeries_pow 5 5 (by decide)])
  have hmul : phiSeries 50 ^ 5 *
      PowerSeries.expand 10 (by decide) (PowerSeries.invOfUnit (phiSeries 5 ^ 5) 1) = 1 := by
    rw [h50, ← map_mul, h5, map_one]
  exact ((isUnit_phiSeries (m := 50) (by decide)).pow 5).mul_left_cancel
    (phi50_pow_five_mul_inv.trans hmul.symm)

private lemma phi10_pow_nine_eq_expand10 :
    phiSeries 10 ^ 9 = PowerSeries.expand 10 (by decide) (phiSeries 1 ^ 9) := by
  rw [map_pow, phiSeries_expand (by decide) (by decide)]

/-- Relation `\mathfrak{X}_{[r]} \varphi_{50}^5 = \varphi_{10}^9 [X^{-1}]_{[r]}` for `r < 10`. -/
theorem frakX_mul_phi50_pow_five {r : ℕ} (hr : r < 10) :
    frakX r * phiSeries 50 ^ 5 = phiSeries 10 ^ 9 * type10Comp r p5Series := by
  rw [frakX_def, inv_phi50_pow_five_eq_expand10, phi10_pow_nine_eq_expand10,
    type10Comp_mul_expand10 hr, type10Comp_mul_expand10 hr, ← inv_phi50_pow_five_eq_expand10,
    ← phi10_pow_nine_eq_expand10]
  calc type10Comp r p5Series * phiSeries 10 ^ 9 *
          PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1 * phiSeries 50 ^ 5
      = phiSeries 10 ^ 9 * type10Comp r p5Series *
          (phiSeries 50 ^ 5 * PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1) := by ring
    _ = phiSeries 10 ^ 9 * type10Comp r p5Series := by rw [phi50_pow_five_mul_inv, mul_one]

/-- Relation `\mathfrak{Y}_{[r]} \varphi_{50}^5 = \varphi_{10}^9 [Y^{-1}]_{[r]}` for `r < 10`. -/
theorem frakY_mul_phi50_pow_five {r : ℕ} (hr : r < 10) :
    frakY r * phiSeries 50 ^ 5 = phiSeries 10 ^ 9 * type10Comp r p5DagSeries := by
  rw [frakY_def, inv_phi50_pow_five_eq_expand10, phi10_pow_nine_eq_expand10,
    type10Comp_mul_expand10 hr, type10Comp_mul_expand10 hr, ← inv_phi50_pow_five_eq_expand10,
    ← phi10_pow_nine_eq_expand10]
  calc type10Comp r p5DagSeries * phiSeries 10 ^ 9 *
          PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1 * phiSeries 50 ^ 5
      = phiSeries 10 ^ 9 * type10Comp r p5DagSeries *
          (phiSeries 50 ^ 5 * PowerSeries.invOfUnit (phiSeries 50 ^ 5) 1) := by ring
    _ = phiSeries 10 ^ 9 * type10Comp r p5DagSeries := by rw [phi50_pow_five_mul_inv, mul_one]

/-- Expresses `\mathfrak{X}_{[r]}` as the type-10 component of the dissected product
`u_1^\dagger u_2 u_3 u_4^\dagger` times the 10-dissection factor of `1 / \varphi_2`. -/
theorem frakX_eq_type10Comp (r : ℕ) :
    frakX r =
      type10Comp r
        (uDagSeries 1 * uSeries 2 * uSeries 3 * uDagSeries 4 * invPhi2DissectFactor) := by
  rw [frakX_def, p5Series_mul_phi10_pow_nine, mul_assoc, phi50_pow_five_mul_inv, mul_one]

/-- Expresses `\mathfrak{Y}_{[r]}` as the type-10 component of the dissected product
`u_1 u_2^\dagger u_3^\dagger u_4` times the 10-dissection factor of `1 / \varphi_2`. -/
theorem frakY_eq_type10Comp (r : ℕ) :
    frakY r =
      type10Comp r
        (uSeries 1 * uDagSeries 2 * uDagSeries 3 * uSeries 4 * invPhi2DissectFactor) := by
  rw [frakY_def, p5DagSeries_mul_phi10_pow_nine, mul_assoc, phi50_pow_five_mul_inv, mul_one]

/-! ### Even-power 10-dissection extraction helpers -/

private def isExpand10 (f : ℤ⟦X⟧) : Prop :=
  ∃ g : ℤ⟦X⟧, f = PowerSeries.expand 10 (by decide) g

private lemma isExpand10_zero : isExpand10 0 := ⟨0, by simp⟩
private lemma isExpand10_one : isExpand10 1 := ⟨1, by simp⟩
private lemma isExpand10_ofNat (n : ℕ) : isExpand10 (n : ℤ⟦X⟧) := ⟨n, by simp⟩

private lemma isExpand10_add {f g : ℤ⟦X⟧} (hf : isExpand10 f) (hg : isExpand10 g) :
    isExpand10 (f + g) := by
  rcases hf with ⟨a, rfl⟩; rcases hg with ⟨b, rfl⟩; exact ⟨a + b, by simp⟩

private lemma isExpand10_sub {f g : ℤ⟦X⟧} (hf : isExpand10 f) (hg : isExpand10 g) :
    isExpand10 (f - g) := by
  rcases hf with ⟨a, rfl⟩; rcases hg with ⟨b, rfl⟩; exact ⟨a - b, by simp⟩

private lemma isExpand10_neg {f : ℤ⟦X⟧} (hf : isExpand10 f) : isExpand10 (-f) := by
  rcases hf with ⟨a, rfl⟩; exact ⟨-a, by simp⟩

private lemma isExpand10_mul {f g : ℤ⟦X⟧} (hf : isExpand10 f) (hg : isExpand10 g) :
    isExpand10 (f * g) := by
  rcases hf with ⟨a, rfl⟩; rcases hg with ⟨b, rfl⟩; exact ⟨a * b, by simp⟩

private lemma isExpand10_pow {f : ℤ⟦X⟧} (hf : isExpand10 f) (n : ℕ) : isExpand10 (f ^ n) := by
  rcases hf with ⟨a, rfl⟩; exact ⟨a ^ n, by simp⟩

private lemma isExpand10_X10 : isExpand10 ((PowerSeries.X : ℤ⟦X⟧) ^ 10) :=
  ⟨PowerSeries.X, by simp [PowerSeries.expand_X]⟩

private lemma isExpand10_USeries (k : ℕ) : isExpand10 (USeries k) :=
  ⟨uSeries k, USeries_def k⟩

private lemma isExpand10_phiFactor : isExpand10 phiFactor := by
  rw [← USeries_zero_eq_phiFactor]; exact isExpand10_USeries 0

private lemma isExpand10_rogersR10 : isExpand10 rogersR10 :=
  ⟨rogersR, rogersR10_def⟩

private lemma rescale_neg_X :
    PowerSeries.rescale (-1 : ℤ) (PowerSeries.X : ℤ⟦X⟧) = -PowerSeries.X := by
  ext n; rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

private lemma rescale_neg_of_isExpand10 {f : ℤ⟦X⟧} (hf : isExpand10 f) :
    PowerSeries.rescale (-1 : ℤ) f = f := by
  rcases hf with ⟨g, rfl⟩
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    rw [show 10 * k = 2 * (5 * k) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  · simp

private lemma type10Comp_even_of_rescale_neg {r : ℕ} (he : Even r) {h : ℤ⟦X⟧}
    (hh : PowerSeries.rescale (-1 : ℤ) h = -h) : type10Comp r h = 0 := by
  rw [type10Comp_eq_zero_iff]
  intro j
  have hcoeff := congrArg (PowerSeries.coeff (10 * j + r)) hh
  rw [PowerSeries.coeff_rescale, map_neg] at hcoeff
  rcases he with ⟨k, rfl⟩
  have hev : Even (10 * j + (k + k)) := ⟨5 * j + k, by ring⟩
  rw [hev.neg_one_pow, one_mul] at hcoeff
  omega

private noncomputable def even10 (c0 c2 c4 c6 c8 : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  c0 + PowerSeries.X ^ 2 * c2 + PowerSeries.X ^ 4 * c4 +
    PowerSeries.X ^ 6 * c6 + PowerSeries.X ^ 8 * c8

private lemma even10_mul_even10 (a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 : ℤ⟦X⟧) :
    even10 a0 a2 a4 a6 a8 * even10 b0 b2 b4 b6 b8 =
      even10
        (a0 * b0 + PowerSeries.X ^ 10 * (a2 * b8 + a4 * b6 + a6 * b4 + a8 * b2))
        (a0 * b2 + a2 * b0 + PowerSeries.X ^ 10 * (a4 * b8 + a6 * b6 + a8 * b4))
        (a0 * b4 + a2 * b2 + a4 * b0 + PowerSeries.X ^ 10 * (a6 * b8 + a8 * b6))
        (a0 * b6 + a2 * b4 + a4 * b2 + a6 * b0 + PowerSeries.X ^ 10 * (a8 * b8))
        (a0 * b8 + a2 * b6 + a4 * b4 + a6 * b2 + a8 * b0) := by
  simp only [even10]; ring

private lemma rescale_neg_even10 {c0 c2 c4 c6 c8 : ℤ⟦X⟧}
    (h0 : isExpand10 c0) (h2 : isExpand10 c2) (h4 : isExpand10 c4)
    (h6 : isExpand10 c6) (h8 : isExpand10 c8) :
    PowerSeries.rescale (-1 : ℤ) (even10 c0 c2 c4 c6 c8) = even10 c0 c2 c4 c6 c8 := by
  simp only [even10, map_add, map_mul, map_pow, rescale_neg_X,
    rescale_neg_of_isExpand10 h0, rescale_neg_of_isExpand10 h2,
    rescale_neg_of_isExpand10 h4, rescale_neg_of_isExpand10 h6,
    rescale_neg_of_isExpand10 h8]
  ring

private lemma type10Comp_even10 {r : ℕ} (hr : r < 10) {c0 c2 c4 c6 c8 : ℤ⟦X⟧}
    (h0 : isExpand10 c0) (h2 : isExpand10 c2) (h4 : isExpand10 c4)
    (h6 : isExpand10 c6) (h8 : isExpand10 c8) :
    type10Comp r (even10 c0 c2 c4 c6 c8) =
      (if r = 0 then c0 else 0) + (if r = 2 then c2 else 0) +
      (if r = 4 then c4 else 0) + (if r = 6 then c6 else 0) +
      (if r = 8 then c8 else 0) := by
  rcases h0 with ⟨g0, rfl⟩; rcases h2 with ⟨g2, rfl⟩; rcases h4 with ⟨g4, rfl⟩
  rcases h6 with ⟨g6, rfl⟩; rcases h8 with ⟨g8, rfl⟩
  simp only [even10, type10Comp_add]
  have h0' : type10Comp r (PowerSeries.expand 10 (by decide) g0) =
      if r = 0 then PowerSeries.expand 10 (by decide) g0 else 0 := by
    simpa only [pow_zero, one_mul] using
      type10Comp_X_pow_mul_expand10 hr (k := 0) (by decide) g0
  rw [h0',
    type10Comp_X_pow_mul_expand10 hr (k := 2) (by decide) g2,
    type10Comp_X_pow_mul_expand10 hr (k := 4) (by decide) g4,
    type10Comp_X_pow_mul_expand10 hr (k := 6) (by decide) g6,
    type10Comp_X_pow_mul_expand10 hr (k := 8) (by decide) g8]

private lemma isExpand10_even10_mul_coeffs {a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 : ℤ⟦X⟧}
    (ha0 : isExpand10 a0) (ha2 : isExpand10 a2) (ha4 : isExpand10 a4)
    (ha6 : isExpand10 a6) (ha8 : isExpand10 a8)
    (hb0 : isExpand10 b0) (hb2 : isExpand10 b2) (hb4 : isExpand10 b4)
    (hb6 : isExpand10 b6) (hb8 : isExpand10 b8) :
    isExpand10 (a0 * b0 + PowerSeries.X ^ 10 * (a2 * b8 + a4 * b6 + a6 * b4 + a8 * b2)) ∧
    isExpand10 (a0 * b2 + a2 * b0 + PowerSeries.X ^ 10 * (a4 * b8 + a6 * b6 + a8 * b4)) ∧
    isExpand10 (a0 * b4 + a2 * b2 + a4 * b0 + PowerSeries.X ^ 10 * (a6 * b8 + a8 * b6)) ∧
    isExpand10 (a0 * b6 + a2 * b4 + a4 * b2 + a6 * b0 + PowerSeries.X ^ 10 * (a8 * b8)) ∧
    isExpand10 (a0 * b8 + a2 * b6 + a4 * b4 + a6 * b2 + a8 * b0) :=
  ⟨isExpand10_add (isExpand10_mul ha0 hb0) (isExpand10_mul isExpand10_X10
      (isExpand10_add (isExpand10_add (isExpand10_add (isExpand10_mul ha2 hb8)
        (isExpand10_mul ha4 hb6)) (isExpand10_mul ha6 hb4)) (isExpand10_mul ha8 hb2))),
    isExpand10_add (isExpand10_add (isExpand10_mul ha0 hb2) (isExpand10_mul ha2 hb0))
      (isExpand10_mul isExpand10_X10 (isExpand10_add (isExpand10_add
        (isExpand10_mul ha4 hb8) (isExpand10_mul ha6 hb6)) (isExpand10_mul ha8 hb4))),
    isExpand10_add (isExpand10_add (isExpand10_add (isExpand10_mul ha0 hb4)
      (isExpand10_mul ha2 hb2)) (isExpand10_mul ha4 hb0))
      (isExpand10_mul isExpand10_X10 (isExpand10_add
        (isExpand10_mul ha6 hb8) (isExpand10_mul ha8 hb6))),
    isExpand10_add (isExpand10_add (isExpand10_add (isExpand10_add
      (isExpand10_mul ha0 hb6) (isExpand10_mul ha2 hb4)) (isExpand10_mul ha4 hb2))
      (isExpand10_mul ha6 hb0)) (isExpand10_mul isExpand10_X10 (isExpand10_mul ha8 hb8)),
    isExpand10_add (isExpand10_add (isExpand10_add (isExpand10_add
      (isExpand10_mul ha0 hb8) (isExpand10_mul ha2 hb6)) (isExpand10_mul ha4 hb4))
      (isExpand10_mul ha6 hb2)) (isExpand10_mul ha8 hb0)⟩

private lemma type10Comp_even10_triple {r : ℕ} (hr : r < 10)
    {a0 a2 a4 a6 a8 b0 b2 b4 b6 b8 c0 c2 c4 c6 c8 : ℤ⟦X⟧}
    (ha0 : isExpand10 a0) (ha2 : isExpand10 a2) (ha4 : isExpand10 a4)
    (ha6 : isExpand10 a6) (ha8 : isExpand10 a8)
    (hb0 : isExpand10 b0) (hb2 : isExpand10 b2) (hb4 : isExpand10 b4)
    (hb6 : isExpand10 b6) (hb8 : isExpand10 b8)
    (hc0 : isExpand10 c0) (hc2 : isExpand10 c2) (hc4 : isExpand10 c4)
    (hc6 : isExpand10 c6) (hc8 : isExpand10 c8) :
    let d0 := a0 * b0 + PowerSeries.X ^ 10 * (a2 * b8 + a4 * b6 + a6 * b4 + a8 * b2)
    let d2 := a0 * b2 + a2 * b0 + PowerSeries.X ^ 10 * (a4 * b8 + a6 * b6 + a8 * b4)
    let d4 := a0 * b4 + a2 * b2 + a4 * b0 + PowerSeries.X ^ 10 * (a6 * b8 + a8 * b6)
    let d6 := a0 * b6 + a2 * b4 + a4 * b2 + a6 * b0 + PowerSeries.X ^ 10 * (a8 * b8)
    let d8 := a0 * b8 + a2 * b6 + a4 * b4 + a6 * b2 + a8 * b0
    type10Comp r (even10 a0 a2 a4 a6 a8 * even10 b0 b2 b4 b6 b8 * even10 c0 c2 c4 c6 c8) =
      (if r = 0 then d0 * c0 + PowerSeries.X ^ 10 * (d2 * c8 + d4 * c6 + d6 * c4 + d8 * c2)
        else 0) +
      (if r = 2 then d0 * c2 + d2 * c0 + PowerSeries.X ^ 10 * (d4 * c8 + d6 * c6 + d8 * c4)
        else 0) +
      (if r = 4 then d0 * c4 + d2 * c2 + d4 * c0 + PowerSeries.X ^ 10 * (d6 * c8 + d8 * c6)
        else 0) +
      (if r = 6 then d0 * c6 + d2 * c4 + d4 * c2 + d6 * c0 + PowerSeries.X ^ 10 * (d8 * c8)
        else 0) +
      (if r = 8 then d0 * c8 + d2 * c6 + d4 * c4 + d6 * c2 + d8 * c0 else 0) := by
  intro d0 d2 d4 d6 d8
  have ⟨hd0, hd2, hd4, hd6, hd8⟩ :=
    isExpand10_even10_mul_coeffs ha0 ha2 ha4 ha6 ha8 hb0 hb2 hb4 hb6 hb8
  have ⟨he0, he2, he4, he6, he8⟩ :=
    isExpand10_even10_mul_coeffs hd0 hd2 hd4 hd6 hd8 hc0 hc2 hc4 hc6 hc8
  rw [even10_mul_even10, even10_mul_even10]
  exact type10Comp_even10 hr he0 he2 he4 he6 he8

private noncomputable def oddPartU24 : ℤ⟦X⟧ :=
  PowerSeries.X * USeries 2 * phiFactor - PowerSeries.X ^ 3 * USeries 2 ^ 2 -
    PowerSeries.X ^ 15 * USeries 4 ^ 2 - PowerSeries.X ^ 7 * USeries 4 * phiFactor +
    PowerSeries.X ^ 9 * USeries 2 * USeries 4

private lemma rescale_neg_oddPartU24 :
    PowerSeries.rescale (-1 : ℤ) oddPartU24 = -oddPartU24 := by
  simp only [oddPartU24, map_add, map_sub, map_mul, map_pow, rescale_neg_X,
    rescale_neg_of_isExpand10 (isExpand10_USeries _),
    rescale_neg_of_isExpand10 isExpand10_phiFactor]
  ring

private noncomputable def evenPartU24 : ℤ⟦X⟧ :=
  even10 (USeries 1 ^ 2) 0 (-(USeries 1 * USeries 3)) 0 (-(USeries 3 ^ 2))

private lemma u2_mul_u4Dag_split :
    uSeries 2 * uDagSeries 4 = evenPartU24 + oddPartU24 := by
  rw [u2_mul_u4Dag]; simp only [evenPartU24, oddPartU24, even10]; ring

private lemma u2Dag_mul_u4_split :
    uDagSeries 2 * uSeries 4 = evenPartU24 - oddPartU24 := by
  rw [u2Dag_mul_u4]; simp only [evenPartU24, oddPartU24, even10]; ring

private lemma rogersR10_mul_pow_inv (k : ℕ) :
    rogersR10 ^ k * rogersR10Inv ^ k = 1 := by
  rw [← mul_pow, rogersR10_mul_rogersR10Inv, one_pow]

private lemma rogersR10Inv_mul_U1_U4 :
    rogersR10Inv * (USeries 1 * USeries 4) = USeries 2 * USeries 3 := by
  rw [← rogersR10_mul_U2_U3, ← mul_assoc, rogersR10Inv_mul_rogersR10, one_mul]

private lemma rogersR10_pow_mul_U23 (k : ℕ) :
    rogersR10 ^ k * (USeries 2 ^ k * USeries 3 ^ k) = USeries 1 ^ k * USeries 4 ^ k := by
  rw [← mul_pow, ← mul_pow, ← mul_pow, rogersR10_mul_U2_U3]

private lemma rogersR10Inv_pow_mul_U14 (k : ℕ) :
    rogersR10Inv ^ k * (USeries 1 ^ k * USeries 4 ^ k) = USeries 2 ^ k * USeries 3 ^ k := by
  rw [← mul_pow, ← mul_pow, ← mul_pow, rogersR10Inv_mul_U1_U4]

private lemma invPhi2DissectFactor_mul_R4 :
    invPhi2DissectFactor * rogersR10 ^ 4 =
      even10
        (1 - 3 * PowerSeries.X ^ 10 * rogersR10 ^ 5)
        (rogersR10 + 2 * PowerSeries.X ^ 10 * rogersR10 ^ 6)
        (2 * rogersR10 ^ 2 - PowerSeries.X ^ 10 * rogersR10 ^ 7)
        (3 * rogersR10 ^ 3 + PowerSeries.X ^ 10 * rogersR10 ^ 8)
        (5 * rogersR10 ^ 4) := by
  rw [invPhi2DissectFactor_def]; simp only [even10]
  linear_combination
    rogersR10_mul_pow_inv 4 + PowerSeries.X ^ 2 * rogersR10 * rogersR10_mul_pow_inv 3 +
      2 * PowerSeries.X ^ 4 * rogersR10 ^ 2 * rogersR10_mul_pow_inv 2 +
      3 * PowerSeries.X ^ 6 * rogersR10 ^ 3 * rogersR10_mul_pow_inv 1

private lemma u1Dag_mul_u3_mul_R :
    uDagSeries 1 * uSeries 3 * rogersR10 =
      even10
        (USeries 1 * phiFactor * rogersR10)
        (-(USeries 3 * phiFactor))
        (USeries 3 * phiFactor * rogersR10)
        0
        (-(2 * USeries 1 * USeries 4 * rogersR10)) := by
  rw [u1Dag_mul_u3_expanded]; simp only [even10]
  linear_combination -PowerSeries.X ^ 2 * USeries 3 * phiFactor * rogersR10Inv_mul_rogersR10

private lemma u1_mul_u3Dag_even10 :
    uSeries 1 * uDagSeries 3 =
      even10
        (USeries 1 * phiFactor)
        (USeries 1 * rogersR10 * phiFactor)
        (-(USeries 3 * phiFactor))
        (-(2 * USeries 2 * USeries 3))
        0 := by
  rw [u1_mul_u3Dag_expanded]; simp only [even10]; ring

private lemma isExpand10_evenPartU24 :
    isExpand10 (USeries 1 ^ 2) ∧ isExpand10 (0 : ℤ⟦X⟧) ∧
    isExpand10 (-(USeries 1 * USeries 3)) ∧ isExpand10 (0 : ℤ⟦X⟧) ∧
    isExpand10 (-(USeries 3 ^ 2)) :=
  ⟨isExpand10_pow (isExpand10_USeries 1) 2, isExpand10_zero,
    isExpand10_neg (isExpand10_mul (isExpand10_USeries 1) (isExpand10_USeries 3)),
    isExpand10_zero, isExpand10_neg (isExpand10_pow (isExpand10_USeries 3) 2)⟩

private lemma isExpand10_C_R4 :
    isExpand10 (1 - 3 * PowerSeries.X ^ 10 * rogersR10 ^ 5) ∧
    isExpand10 (rogersR10 + 2 * PowerSeries.X ^ 10 * rogersR10 ^ 6) ∧
    isExpand10 (2 * rogersR10 ^ 2 - PowerSeries.X ^ 10 * rogersR10 ^ 7) ∧
    isExpand10 (3 * rogersR10 ^ 3 + PowerSeries.X ^ 10 * rogersR10 ^ 8) ∧
    isExpand10 (5 * rogersR10 ^ 4) :=
  ⟨isExpand10_sub isExpand10_one (isExpand10_mul
      (isExpand10_mul (isExpand10_ofNat 3) isExpand10_X10)
      (isExpand10_pow isExpand10_rogersR10 5)),
    isExpand10_add isExpand10_rogersR10 (isExpand10_mul
      (isExpand10_mul (isExpand10_ofNat 2) isExpand10_X10)
      (isExpand10_pow isExpand10_rogersR10 6)),
    isExpand10_sub (isExpand10_mul (isExpand10_ofNat 2)
      (isExpand10_pow isExpand10_rogersR10 2))
      (isExpand10_mul isExpand10_X10 (isExpand10_pow isExpand10_rogersR10 7)),
    isExpand10_add (isExpand10_mul (isExpand10_ofNat 3)
      (isExpand10_pow isExpand10_rogersR10 3))
      (isExpand10_mul isExpand10_X10 (isExpand10_pow isExpand10_rogersR10 8)),
    isExpand10_mul (isExpand10_ofNat 5) (isExpand10_pow isExpand10_rogersR10 4)⟩

private lemma isExpand10_AX_R :
    isExpand10 (USeries 1 * phiFactor * rogersR10) ∧
    isExpand10 (-(USeries 3 * phiFactor)) ∧
    isExpand10 (USeries 3 * phiFactor * rogersR10) ∧
    isExpand10 (0 : ℤ⟦X⟧) ∧
    isExpand10 (-(2 * USeries 1 * USeries 4 * rogersR10)) :=
  ⟨isExpand10_mul (isExpand10_mul (isExpand10_USeries 1) isExpand10_phiFactor)
      isExpand10_rogersR10,
    isExpand10_neg (isExpand10_mul (isExpand10_USeries 3) isExpand10_phiFactor),
    isExpand10_mul (isExpand10_mul (isExpand10_USeries 3) isExpand10_phiFactor)
      isExpand10_rogersR10,
    isExpand10_zero,
    isExpand10_neg (isExpand10_mul (isExpand10_mul (isExpand10_mul (isExpand10_ofNat 2)
      (isExpand10_USeries 1)) (isExpand10_USeries 4)) isExpand10_rogersR10)⟩

private lemma isExpand10_AY :
    isExpand10 (USeries 1 * phiFactor) ∧
    isExpand10 (USeries 1 * rogersR10 * phiFactor) ∧
    isExpand10 (-(USeries 3 * phiFactor)) ∧
    isExpand10 (-(2 * USeries 2 * USeries 3)) ∧
    isExpand10 (0 : ℤ⟦X⟧) :=
  ⟨isExpand10_mul (isExpand10_USeries 1) isExpand10_phiFactor,
    isExpand10_mul (isExpand10_mul (isExpand10_USeries 1) isExpand10_rogersR10)
      isExpand10_phiFactor,
    isExpand10_neg (isExpand10_mul (isExpand10_USeries 3) isExpand10_phiFactor),
    isExpand10_neg (isExpand10_mul (isExpand10_mul (isExpand10_ofNat 2) (isExpand10_USeries 2))
      (isExpand10_USeries 3)),
    isExpand10_zero⟩

private lemma type10Comp_frakX_mul_R5 {r : ℕ} (hr : r < 10) (he : Even r) :
    frakX r * rogersR10 ^ 5 =
      type10Comp r
        (even10 (USeries 1 * phiFactor * rogersR10) (-(USeries 3 * phiFactor))
            (USeries 3 * phiFactor * rogersR10) 0 (-(2 * USeries 1 * USeries 4 * rogersR10)) *
          evenPartU24 *
          even10 (1 - 3 * PowerSeries.X ^ 10 * rogersR10 ^ 5)
            (rogersR10 + 2 * PowerSeries.X ^ 10 * rogersR10 ^ 6)
            (2 * rogersR10 ^ 2 - PowerSeries.X ^ 10 * rogersR10 ^ 7)
            (3 * rogersR10 ^ 3 + PowerSeries.X ^ 10 * rogersR10 ^ 8)
            (5 * rogersR10 ^ 4)) := by
  have hR5 : rogersR10 ^ 5 = PowerSeries.expand 10 (by decide) (rogersR ^ 5) := by
    rw [map_pow, rogersR10_def]
  rw [frakX_eq_type10Comp, hR5, ← type10Comp_mul_expand10 hr, ← hR5]
  have hprod :
      uDagSeries 1 * uSeries 2 * uSeries 3 * uDagSeries 4 * invPhi2DissectFactor *
          rogersR10 ^ 5 =
        (uDagSeries 1 * uSeries 3 * rogersR10) * (uSeries 2 * uDagSeries 4) *
          (invPhi2DissectFactor * rogersR10 ^ 4) := by ring
  rw [hprod, u1Dag_mul_u3_mul_R, u2_mul_u4Dag_split, invPhi2DissectFactor_mul_R4,
    mul_add, add_mul, type10Comp_add]
  have ⟨ha0, ha2, ha4, ha6, ha8⟩ := isExpand10_AX_R
  have ⟨hc0, hc2, hc4, hc6, hc8⟩ := isExpand10_C_R4
  rw [add_eq_left]
  apply type10Comp_even_of_rescale_neg he
  rw [map_mul, map_mul, rescale_neg_even10 ha0 ha2 ha4 ha6 ha8,
    rescale_neg_oddPartU24, rescale_neg_even10 hc0 hc2 hc4 hc6 hc8]
  ring

private lemma type10Comp_frakY_mul_R4 {r : ℕ} (hr : r < 10) (he : Even r) :
    frakY r * rogersR10 ^ 4 =
      type10Comp r
        (even10 (USeries 1 * phiFactor) (USeries 1 * rogersR10 * phiFactor)
            (-(USeries 3 * phiFactor)) (-(2 * USeries 2 * USeries 3)) 0 *
          evenPartU24 *
          even10 (1 - 3 * PowerSeries.X ^ 10 * rogersR10 ^ 5)
            (rogersR10 + 2 * PowerSeries.X ^ 10 * rogersR10 ^ 6)
            (2 * rogersR10 ^ 2 - PowerSeries.X ^ 10 * rogersR10 ^ 7)
            (3 * rogersR10 ^ 3 + PowerSeries.X ^ 10 * rogersR10 ^ 8)
            (5 * rogersR10 ^ 4)) := by
  have hR4 : rogersR10 ^ 4 = PowerSeries.expand 10 (by decide) (rogersR ^ 4) := by
    rw [map_pow, rogersR10_def]
  rw [frakY_eq_type10Comp, hR4, ← type10Comp_mul_expand10 hr, ← hR4]
  have hprod :
      uSeries 1 * uDagSeries 2 * uDagSeries 3 * uSeries 4 * invPhi2DissectFactor *
          rogersR10 ^ 4 =
        (uSeries 1 * uDagSeries 3) * (uDagSeries 2 * uSeries 4) *
          (invPhi2DissectFactor * rogersR10 ^ 4) := by ring
  rw [hprod, u1_mul_u3Dag_even10, u2Dag_mul_u4_split, invPhi2DissectFactor_mul_R4,
    mul_sub, sub_mul, type10Comp_sub]
  have ⟨ha0, ha2, ha4, ha6, ha8⟩ := isExpand10_AY
  have ⟨hc0, hc2, hc4, hc6, hc8⟩ := isExpand10_C_R4
  rw [sub_eq_self]
  apply type10Comp_even_of_rescale_neg he
  rw [map_mul, map_mul, rescale_neg_even10 ha0 ha2 ha4 ha6 ha8,
    rescale_neg_oddPartU24, rescale_neg_even10 hc0 hc2 hc4 hc6 hc8]
  ring

/-! ### Section 4: Proof of Theorem 1.1 (`thm:X2Y6`) -/

/-- Expansion of `\mathfrak{X}_{[2]} \mathcal{R}^{-2}` in terms of
`U_1, U_3, U_4, \Phi, \mathcal{R}`. -/
theorem frakX_two_mul_rogersR10Inv_sq :
    frakX 2 * rogersR10Inv ^ 2 =
      2 * PowerSeries.X ^ 10 * USeries 1 ^ 2 * USeries 3 * USeries 4 * rogersR10Inv ^ 6 -
        4 * PowerSeries.X ^ 10 * USeries 1 ^ 3 * USeries 4 * rogersR10Inv ^ 4 +
        6 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 * USeries 3 ^ 2 * USeries 4 * rogersR10Inv ^ 3 -
        6 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 ^ 2 * USeries 3 * USeries 4 * rogersR10Inv +
        2 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 ^ 3 * USeries 4 * rogersR10 +
        2 * (PowerSeries.X ^ 10) ^ 3 * USeries 1 * USeries 3 ^ 2 * USeries 4 * rogersR10 ^ 2 +
        USeries 1 ^ 3 * phiFactor * rogersR10Inv ^ 5 +
        2 * PowerSeries.X ^ 10 * USeries 1 ^ 3 * phiFactor +
        3 * (PowerSeries.X ^ 10) ^ 2 * USeries 3 ^ 2 * (USeries 1 * phiFactor * rogersR10) +
        (-(USeries 1 ^ 2 * rogersR10Inv ^ 6) -
          PowerSeries.X ^ 10 * USeries 1 * USeries 3 * rogersR10Inv ^ 3 +
          3 * PowerSeries.X ^ 10 * USeries 1 ^ 2 * rogersR10Inv +
          5 * (PowerSeries.X ^ 10) ^ 2 * USeries 3 ^ 2) *
          (USeries 3 * phiFactor * rogersR10Inv) := by
  have hX2 := type10Comp_frakX_mul_R5 (r := 2) (by decide) (by decide)
  have ⟨ha0, ha2, ha4, ha6, ha8⟩ := isExpand10_AX_R
  have ⟨hb0, hb2, hb4, hb6, hb8⟩ := isExpand10_evenPartU24
  have ⟨hc0, hc2, hc4, hc6, hc8⟩ := isExpand10_C_R4
  rw [evenPartU24, type10Comp_even10_triple (by decide)
    ha0 ha2 ha4 ha6 ha8 hb0 hb2 hb4 hb6 hb8 hc0 hc2 hc4 hc6 hc8] at hX2
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 4 by decide,
    show (2 : ℕ) ≠ 6 by decide, show (2 : ℕ) ≠ 8 by decide, ite_false, ite_true,
    zero_add, add_zero] at hX2
  apply (isUnit_rogersR10.pow 7).mul_right_cancel
  have hlhs : frakX 2 * rogersR10Inv ^ 2 * rogersR10 ^ 7 = frakX 2 * rogersR10 ^ 5 := by
    linear_combination frakX 2 * rogersR10 ^ 5 * rogersR10_mul_pow_inv 2
  rw [hlhs, hX2]
  let α := USeries 1; let γ := USeries 3; let δ := USeries 4
  let R := rogersR10; let Φ := phiFactor; let q10 : ℤ⟦X⟧ := PowerSeries.X ^ 10
  linear_combination
    -(2 * q10 * α ^ 2 * γ * δ * R * rogersR10_mul_pow_inv 6) +
      4 * q10 * α ^ 3 * δ * R ^ 3 * rogersR10_mul_pow_inv 4 -
      6 * q10 ^ 2 * α * γ ^ 2 * δ * R ^ 4 * rogersR10_mul_pow_inv 3 +
      6 * q10 ^ 2 * α ^ 2 * γ * δ * R ^ 6 * rogersR10_mul_pow_inv 1 -
      α ^ 3 * Φ * R ^ 2 * rogersR10_mul_pow_inv 5 +
      α ^ 2 * γ * Φ * rogersR10_mul_pow_inv 7 +
      q10 * α * γ ^ 2 * Φ * R ^ 3 * rogersR10_mul_pow_inv 4 -
      3 * q10 * α ^ 2 * γ * Φ * R ^ 5 * rogersR10_mul_pow_inv 2 -
      5 * q10 ^ 2 * γ ^ 3 * Φ * R ^ 6 * rogersR10_mul_pow_inv 1

/-- Vanishing of `\mathfrak{X}_{[2]}` via elimination of `\Phi` and `\mathcal{R}` and
`U_fundamental_relation`. -/
theorem frakX_two_eq_zero : frakX 2 = 0 := by
  let α := USeries 1; let β := USeries 2; let γ := USeries 3; let δ := USeries 4
  let R := rogersR10; let Φ := phiFactor; let q10 : ℤ⟦X⟧ := PowerSeries.X ^ 10
  have h1 : frakX 2 * R ^ 4 =
      -4 * q10 * α ^ 3 * δ * R ^ 2 - q10 * α ^ 2 * β * γ * R ^ 3 +
        5 * q10 ^ 2 * α * γ ^ 2 * δ * R ^ 3 + 5 * q10 * α ^ 3 * β * R ^ 5 -
        5 * q10 ^ 2 * α ^ 2 * γ * δ * R ^ 5 + 8 * q10 ^ 2 * α * β * γ ^ 2 * R ^ 6 +
        2 * q10 ^ 3 * γ ^ 3 * δ * R ^ 6 + 2 * q10 ^ 2 * α ^ 3 * δ * R ^ 7 +
        2 * q10 ^ 3 * α * γ ^ 2 * δ * R ^ 8 := by
    have hmul := congrArg (· * R ^ 6) frakX_two_mul_rogersR10Inv_sq
    rw [U1_mul_phiFactor_mul_rogersR10, U3_mul_phiFactor_mul_rogersR10Inv] at hmul
    linear_combination hmul - frakX 2 * R ^ 4 * rogersR10_mul_pow_inv 2 +
      2 * q10 * α ^ 2 * γ * δ * rogersR10_mul_pow_inv 6 -
      4 * q10 * α ^ 3 * δ * R ^ 2 * rogersR10_mul_pow_inv 4 +
      6 * q10 ^ 2 * α * γ ^ 2 * δ * R ^ 3 * rogersR10_mul_pow_inv 3 -
      6 * q10 ^ 2 * α ^ 2 * γ * δ * R ^ 5 * rogersR10_mul_pow_inv 1 +
      α ^ 3 * Φ * R * rogersR10_mul_pow_inv 5 +
      (α ^ 2 + 2 * q10 * α ^ 2 * R ^ 5) * U1_mul_phiFactor_mul_rogersR10 -
      α ^ 2 * (α * β + q10 * γ * δ) * rogersR10_mul_pow_inv 6 -
      q10 * α * γ * R ^ 3 * (α * β + q10 * γ * δ) * rogersR10_mul_pow_inv 3 +
      3 * q10 * α ^ 2 * R ^ 5 * (α * β + q10 * γ * δ) * rogersR10_mul_pow_inv 1
  have h2 : frakX 2 * R ^ 4 * (β ^ 8 * γ ^ 7) =
      (α ^ 3 * δ ^ 2 * (α * β + q10 * γ * δ) - β ^ 2 * γ ^ 3 * (α * β - q10 * γ * δ)) *
        (5 * q10 * α ^ 4 * δ ^ 3 * β ^ 3 * γ ^ 2 + 2 * q10 ^ 2 * α ^ 6 * δ ^ 6) := by
    have hmul := congrArg (· * (β ^ 8 * γ ^ 7)) h1
    linear_combination hmul -
      4 * q10 * α ^ 3 * δ * β ^ 6 * γ ^ 5 * rogersR10_pow_mul_U23 2 -
      q10 * α ^ 2 * β ^ 6 * γ ^ 5 * rogersR10_pow_mul_U23 3 +
      5 * q10 ^ 2 * α * δ * β ^ 5 * γ ^ 6 * rogersR10_pow_mul_U23 3 +
      5 * q10 * α ^ 3 * β ^ 4 * γ ^ 2 * rogersR10_pow_mul_U23 5 -
      5 * q10 ^ 2 * α ^ 2 * δ * β ^ 3 * γ ^ 3 * rogersR10_pow_mul_U23 5 +
      8 * q10 ^ 2 * α * β ^ 3 * γ ^ 3 * rogersR10_pow_mul_U23 6 +
      2 * q10 ^ 3 * δ * β ^ 2 * γ ^ 4 * rogersR10_pow_mul_U23 6 +
      2 * q10 ^ 2 * α ^ 3 * δ * β * rogersR10_pow_mul_U23 7 +
      2 * q10 ^ 3 * α * δ * γ * rogersR10_pow_mul_U23 8
  rw [U_fundamental_relation, zero_mul] at h2
  have hu : IsUnit (R ^ 4 * (β ^ 8 * γ ^ 7)) :=
    (isUnit_rogersR10.pow 4).mul ((isUnit_USeries_two.pow 8).mul (isUnit_USeries_three.pow 7))
  rw [mul_assoc] at h2
  exact hu.mul_left_eq_zero.mp h2

/-- Expansion of `\mathfrak{Y}_{[6]} \mathcal{R}^{-4}` in terms of
`U_1, U_2, U_3, \Phi, \mathcal{R}`. -/
theorem frakY_six_mul_rogersR10Inv_pow_four :
    frakY 6 * rogersR10Inv ^ 4 =
      -2 * USeries 1 ^ 2 * USeries 2 * USeries 3 * rogersR10Inv ^ 8 +
        2 * PowerSeries.X ^ 10 * USeries 2 * USeries 3 ^ 3 * rogersR10Inv ^ 7 +
        6 * PowerSeries.X ^ 10 * USeries 1 * USeries 2 * USeries 3 ^ 2 * rogersR10Inv ^ 5 +
        6 * PowerSeries.X ^ 10 * USeries 1 ^ 2 * USeries 2 * USeries 3 * rogersR10Inv ^ 3 +
        4 * (PowerSeries.X ^ 10) ^ 2 * USeries 2 * USeries 3 ^ 3 * rogersR10Inv ^ 2 +
        2 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 * USeries 2 * USeries 3 ^ 2 +
        5 * USeries 1 ^ 3 * phiFactor * rogersR10Inv ^ 5 -
        (PowerSeries.X ^ 10) ^ 2 * USeries 3 ^ 2 * (USeries 1 * phiFactor * rogersR10) +
        (-3 * USeries 1 ^ 2 * rogersR10Inv ^ 6 +
          2 * PowerSeries.X ^ 10 * USeries 3 ^ 2 * rogersR10Inv ^ 5 -
          3 * PowerSeries.X ^ 10 * USeries 1 * USeries 3 * rogersR10Inv ^ 3 -
          PowerSeries.X ^ 10 * USeries 1 ^ 2 * rogersR10Inv -
          (PowerSeries.X ^ 10) ^ 2 * USeries 3 ^ 2) *
          (USeries 3 * phiFactor * rogersR10Inv) := by
  have hY6 := type10Comp_frakY_mul_R4 (r := 6) (by decide) (by decide)
  have ⟨ha0, ha2, ha4, ha6, ha8⟩ := isExpand10_AY
  have ⟨hb0, hb2, hb4, hb6, hb8⟩ := isExpand10_evenPartU24
  have ⟨hc0, hc2, hc4, hc6, hc8⟩ := isExpand10_C_R4
  rw [evenPartU24, type10Comp_even10_triple (by decide)
    ha0 ha2 ha4 ha6 ha8 hb0 hb2 hb4 hb6 hb8 hc0 hc2 hc4 hc6 hc8] at hY6
  simp only [show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 2 by decide,
    show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 8 by decide, ite_false, ite_true,
    zero_add, add_zero] at hY6
  apply (isUnit_rogersR10.pow 8).mul_right_cancel
  have hlhs : frakY 6 * rogersR10Inv ^ 4 * rogersR10 ^ 8 = frakY 6 * rogersR10 ^ 4 := by
    linear_combination frakY 6 * rogersR10 ^ 4 * rogersR10_mul_pow_inv 4
  rw [hlhs, hY6]
  let α := USeries 1; let β := USeries 2; let γ := USeries 3
  let R := rogersR10; let Φ := phiFactor; let q10 : ℤ⟦X⟧ := PowerSeries.X ^ 10
  linear_combination
    2 * α ^ 2 * β * γ * rogersR10_mul_pow_inv 8 -
      2 * q10 * β * γ ^ 3 * R * rogersR10_mul_pow_inv 7 -
      6 * q10 * α * β * γ ^ 2 * R ^ 3 * rogersR10_mul_pow_inv 5 -
      6 * q10 * α ^ 2 * β * γ * R ^ 5 * rogersR10_mul_pow_inv 3 -
      4 * q10 ^ 2 * β * γ ^ 3 * R ^ 6 * rogersR10_mul_pow_inv 2 -
      5 * α ^ 3 * Φ * R ^ 3 * rogersR10_mul_pow_inv 5 +
      3 * α ^ 2 * γ * Φ * R * rogersR10_mul_pow_inv 7 -
      2 * q10 * γ ^ 3 * Φ * R ^ 2 * rogersR10_mul_pow_inv 6 +
      3 * q10 * α * γ ^ 2 * Φ * R ^ 4 * rogersR10_mul_pow_inv 4 +
      q10 * α ^ 2 * γ * Φ * R ^ 6 * rogersR10_mul_pow_inv 2 +
      q10 ^ 2 * γ ^ 3 * Φ * R ^ 7 * rogersR10_mul_pow_inv 1

/-- Vanishing of `\mathfrak{Y}_{[6]}` via elimination of `\Phi` and `\mathcal{R}` and
`U_fundamental_relation`. -/
theorem frakY_six_eq_zero : frakY 6 = 0 := by
  let α := USeries 1; let β := USeries 2; let γ := USeries 3; let δ := USeries 4
  let R := rogersR10; let Ri := rogersR10Inv; let Φ := phiFactor
  let q10 : ℤ⟦X⟧ := PowerSeries.X ^ 10
  have h1 : frakY 6 * R ^ 2 =
      -2 * α ^ 2 * β * γ * Ri ^ 2 + 2 * q10 * β * γ ^ 3 * Ri + 2 * α ^ 3 * β -
        8 * q10 * α ^ 2 * γ * δ + 8 * q10 * α * β * γ ^ 2 * R + 2 * q10 ^ 2 * γ ^ 3 * δ * R +
        3 * q10 * α ^ 2 * β * γ * R ^ 3 - 3 * q10 ^ 2 * α * γ ^ 2 * δ * R ^ 3 +
        4 * q10 ^ 2 * β * γ ^ 3 * R ^ 4 - q10 * α ^ 3 * β * R ^ 5 -
        q10 ^ 2 * α ^ 2 * γ * δ * R ^ 5 := by
    have hmul := congrArg (· * R ^ 6) frakY_six_mul_rogersR10Inv_pow_four
    rw [U1_mul_phiFactor_mul_rogersR10, U3_mul_phiFactor_mul_rogersR10Inv] at hmul
    linear_combination hmul - frakY 6 * R ^ 2 * rogersR10_mul_pow_inv 4 -
      2 * α ^ 2 * β * γ * Ri ^ 2 * rogersR10_mul_pow_inv 6 +
      2 * q10 * β * γ ^ 3 * Ri * rogersR10_mul_pow_inv 6 +
      6 * q10 * α * β * γ ^ 2 * R * rogersR10_mul_pow_inv 5 +
      6 * q10 * α ^ 2 * β * γ * R ^ 3 * rogersR10_mul_pow_inv 3 +
      4 * q10 ^ 2 * β * γ ^ 3 * R ^ 4 * rogersR10_mul_pow_inv 2 +
      5 * α ^ 3 * Φ * R * rogersR10_mul_pow_inv 5 +
      5 * α ^ 2 * U1_mul_phiFactor_mul_rogersR10 -
      3 * α ^ 2 * (α * β + q10 * γ * δ) * rogersR10_mul_pow_inv 6 +
      2 * q10 * γ ^ 2 * R * (α * β + q10 * γ * δ) * rogersR10_mul_pow_inv 5 -
      3 * q10 * α * γ * R ^ 3 * (α * β + q10 * γ * δ) * rogersR10_mul_pow_inv 3 -
      q10 * α ^ 2 * R ^ 5 * (α * β + q10 * γ * δ) * rogersR10_mul_pow_inv 1
  have h2 : frakY 6 * R ^ 2 * (α * δ ^ 2 * β ^ 5 * γ ^ 5) =
      (α ^ 3 * δ ^ 2 * (α * β + q10 * γ * δ) - β ^ 2 * γ ^ 3 * (α * β - q10 * γ * δ)) *
        (2 * β ^ 5 * γ ^ 5 + 2 * q10 * α ^ 2 * δ ^ 3 * β ^ 2 * γ ^ 3 -
          q10 * α ^ 5 * δ ^ 5) := by
    have hmul := congrArg (· * (α * δ ^ 2 * β ^ 5 * γ ^ 5)) h1
    linear_combination hmul -
      2 * α * β ^ 6 * γ ^ 6 * rogersR10Inv_pow_mul_U14 2 +
      2 * q10 * δ * β ^ 6 * γ ^ 8 * rogersR10Inv_pow_mul_U14 1 +
      8 * q10 * α ^ 2 * δ ^ 2 * β ^ 5 * γ ^ 6 * rogersR10_pow_mul_U23 1 +
      2 * q10 ^ 2 * α * δ ^ 3 * β ^ 4 * γ ^ 7 * rogersR10_pow_mul_U23 1 +
      3 * q10 * α ^ 3 * δ ^ 2 * β ^ 3 * γ ^ 3 * rogersR10_pow_mul_U23 3 -
      3 * q10 ^ 2 * α ^ 2 * δ ^ 3 * β ^ 2 * γ ^ 4 * rogersR10_pow_mul_U23 3 +
      4 * q10 ^ 2 * α * δ ^ 2 * β ^ 2 * γ ^ 4 * rogersR10_pow_mul_U23 4 -
      q10 * α ^ 4 * δ ^ 2 * β * rogersR10_pow_mul_U23 5 -
      q10 ^ 2 * α ^ 3 * δ ^ 3 * γ * rogersR10_pow_mul_U23 5
  rw [U_fundamental_relation, zero_mul] at h2
  have hu : IsUnit (R ^ 2 * (α * δ ^ 2 * β ^ 5 * γ ^ 5)) :=
    (isUnit_rogersR10.pow 2).mul
      (((isUnit_USeries_one.mul (isUnit_USeries_four.pow 2)).mul
        (isUnit_USeries_two.pow 5)).mul (isUnit_USeries_three.pow 5))
  rw [mul_assoc] at h2
  exact hu.mul_left_eq_zero.mp h2

/-- Type-10 component `[X^{-1}]_{[2]} = 0`. -/
theorem type10Comp_p5Series_two : type10Comp 2 p5Series = 0 := by
  have h := frakX_mul_phi50_pow_five (r := 2) (by decide)
  rw [frakX_two_eq_zero, zero_mul] at h
  exact ((isUnit_phiSeries (m := 10) (by decide)).pow 9).mul_right_eq_zero.mp h.symm

/-- Type-10 component `[Y^{-1}]_{[6]} = 0`. -/
theorem type10Comp_p5DagSeries_six : type10Comp 6 p5DagSeries = 0 := by
  have h := frakY_mul_phi50_pow_five (r := 6) (by decide)
  rw [frakY_six_eq_zero, zero_mul] at h
  exact ((isUnit_phiSeries (m := 10) (by decide)).pow 9).mul_right_eq_zero.mp h.symm

/-- Vanishing of `p_5(10 j + 2)` for all `j ≥ 0`. -/
theorem p5_ten_mul_add_two (j : ℕ) : p5 (10 * j + 2) = 0 := by
  have h := (type10Comp_eq_zero_iff 2 p5Series).mp type10Comp_p5Series_two j
  simpa only [coeff_p5Series] using h

/-- Vanishing of `p_5^\dagger(10 j + 6)` for all `j ≥ 0`. -/
theorem p5Dag_ten_mul_add_six (j : ℕ) : p5Dag (10 * j + 6) = 0 := by
  have h := (type10Comp_eq_zero_iff 6 p5DagSeries).mp type10Comp_p5DagSeries_six j
  simpa only [coeff_p5DagSeries] using h

/-- For all `j ≥ 0`, `p_5(10 j + 2) = 0` and `p_5^\dagger(10 j + 6) = 0`. -/
theorem theorem_X2Y6 (j : ℕ) : p5 (10 * j + 2) = 0 ∧ p5Dag (10 * j + 6) = 0 :=
  ⟨p5_ten_mul_add_two j, p5Dag_ten_mul_add_six j⟩

/-! ### Section 5: Proof of Theorem 1.2 (`thm:XY8-XY0`) -/

/-- Expansion of `\mathfrak{X}_{[0]} - \mathfrak{Y}_{[0]}` in terms of
`U_1, U_2, U_3, U_4, \Phi, \mathcal{R}`. -/
theorem frakX_zero_sub_frakY_zero_eq :
    frakX 0 - frakY 0 =
      -2 * PowerSeries.X ^ 10 * USeries 1 * USeries 2 * USeries 3 ^ 2 * rogersR10Inv ^ 4 -
        2 * PowerSeries.X ^ 10 * USeries 1 ^ 3 * USeries 4 * rogersR10Inv ^ 3 +
        4 * PowerSeries.X ^ 10 * USeries 1 ^ 2 * USeries 2 * USeries 3 * rogersR10Inv ^ 2 +
        4 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 * USeries 3 ^ 2 * USeries 4 * rogersR10Inv ^ 2 -
        6 * (PowerSeries.X ^ 10) ^ 2 * USeries 2 * USeries 3 ^ 3 * rogersR10Inv +
        10 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 ^ 2 * USeries 3 * USeries 4 +
        6 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 * USeries 2 * USeries 3 ^ 2 * rogersR10 -
        4 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 ^ 3 * USeries 4 * rogersR10 ^ 2 -
        2 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 ^ 2 * USeries 2 * USeries 3 * rogersR10 ^ 3 -
        2 * (PowerSeries.X ^ 10) ^ 3 * USeries 1 * USeries 3 ^ 2 * USeries 4 * rogersR10 ^ 3 -
        2 * (PowerSeries.X ^ 10) ^ 3 * USeries 2 * USeries 3 ^ 3 * rogersR10 ^ 4 +
        (PowerSeries.X ^ 10 * USeries 3 ^ 2 * rogersR10Inv ^ 4 +
          PowerSeries.X ^ 10 * USeries 1 * USeries 3 * rogersR10Inv ^ 2 +
          3 * PowerSeries.X ^ 10 * USeries 1 ^ 2) *
          (USeries 3 * phiFactor * rogersR10Inv) -
        13 * (PowerSeries.X ^ 10) ^ 2 * USeries 3 ^ 3 * phiFactor -
        (5 * PowerSeries.X ^ 10 * USeries 1 ^ 2 +
          8 * (PowerSeries.X ^ 10) ^ 2 * USeries 3 ^ 2 * rogersR10 -
          (PowerSeries.X ^ 10) ^ 2 * USeries 1 * USeries 3 * rogersR10 ^ 3) *
          (USeries 1 * phiFactor * rogersR10) := by
  have hX0 := type10Comp_frakX_mul_R5 (r := 0) (by decide) (by decide)
  have hY0 := type10Comp_frakY_mul_R4 (r := 0) (by decide) (by decide)
  have ⟨hax0, hax2, hax4, hax6, hax8⟩ := isExpand10_AX_R
  have ⟨hay0, hay2, hay4, hay6, hay8⟩ := isExpand10_AY
  have ⟨hb0, hb2, hb4, hb6, hb8⟩ := isExpand10_evenPartU24
  have ⟨hc0, hc2, hc4, hc6, hc8⟩ := isExpand10_C_R4
  rw [evenPartU24, type10Comp_even10_triple (by decide)
    hax0 hax2 hax4 hax6 hax8 hb0 hb2 hb4 hb6 hb8 hc0 hc2 hc4 hc6 hc8] at hX0
  rw [evenPartU24, type10Comp_even10_triple (by decide)
    hay0 hay2 hay4 hay6 hay8 hb0 hb2 hb4 hb6 hb8 hc0 hc2 hc4 hc6 hc8] at hY0
  simp only [show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 4 by decide,
    show (0 : ℕ) ≠ 6 by decide, show (0 : ℕ) ≠ 8 by decide, ite_false, ite_true,
    add_zero] at hX0 hY0
  apply (isUnit_rogersR10.pow 5).mul_right_cancel
  have hlhs : (frakX 0 - frakY 0) * rogersR10 ^ 5 =
      frakX 0 * rogersR10 ^ 5 - frakY 0 * rogersR10 ^ 4 * rogersR10 := by ring
  rw [hlhs, hX0, hY0]
  let α := USeries 1; let β := USeries 2; let γ := USeries 3; let δ := USeries 4
  let R := rogersR10; let Φ := phiFactor; let q10 : ℤ⟦X⟧ := PowerSeries.X ^ 10
  linear_combination
    2 * q10 * α * β * γ ^ 2 * R * rogersR10_mul_pow_inv 4 +
      2 * q10 * α ^ 3 * δ * R ^ 2 * rogersR10_mul_pow_inv 3 -
      4 * q10 * α ^ 2 * β * γ * R ^ 3 * rogersR10_mul_pow_inv 2 -
      4 * q10 ^ 2 * α * γ ^ 2 * δ * R ^ 3 * rogersR10_mul_pow_inv 2 +
      6 * q10 ^ 2 * β * γ ^ 3 * R ^ 4 * rogersR10_mul_pow_inv 1 -
      q10 * γ ^ 3 * Φ * rogersR10_mul_pow_inv 5 -
      q10 * α * γ ^ 2 * Φ * R ^ 2 * rogersR10_mul_pow_inv 3 -
      3 * q10 * α ^ 2 * γ * Φ * R ^ 4 * rogersR10_mul_pow_inv 1

/-- Equality `\mathfrak{X}_{[0]} = \mathfrak{Y}_{[0]}` via elimination of `\Phi` and
`\mathcal{R}` and `U_fundamental_relation`. -/
theorem frakX_zero_eq_frakY_zero : frakX 0 = frakY 0 := by
  let α := USeries 1; let β := USeries 2; let γ := USeries 3; let δ := USeries 4
  let R := rogersR10; let Ri := rogersR10Inv; let q10 : ℤ⟦X⟧ := PowerSeries.X ^ 10
  have h1 : (frakX 0 - frakY 0) * Ri * (α ^ 5 * δ ^ 5 * β ^ 2 * γ) =
      q10 *
        (α ^ 3 * δ ^ 2 * (α * β + q10 * γ * δ) - β ^ 2 * γ ^ 3 * (α * β - q10 * γ * δ)) *
        (β ^ 5 * γ ^ 5 - 5 * q10 * α ^ 5 * δ ^ 5 - 2 * α ^ 3 * δ ^ 2 * β ^ 3 * γ ^ 2) := by
    have hmul := congrArg (· * Ri) frakX_zero_sub_frakY_zero_eq
    rw [U1_mul_phiFactor_mul_rogersR10, U3_mul_phiFactor_mul_rogersR10Inv] at hmul
    have hstep1 : (frakX 0 - frakY 0) * Ri =
        -2 * q10 * α * β * γ ^ 2 * Ri ^ 5 - 2 * q10 * α ^ 3 * δ * Ri ^ 4 +
          4 * q10 * α ^ 2 * β * γ * Ri ^ 3 + 4 * q10 ^ 2 * α * γ ^ 2 * δ * Ri ^ 3 -
          6 * q10 ^ 2 * β * γ ^ 3 * Ri ^ 2 + 10 * q10 ^ 2 * α ^ 2 * γ * δ * Ri +
          6 * q10 ^ 2 * α * β * γ ^ 2 - 4 * q10 ^ 2 * α ^ 3 * δ * R -
          2 * q10 ^ 2 * α ^ 2 * β * γ * R ^ 2 - 2 * q10 ^ 3 * α * γ ^ 2 * δ * R ^ 2 -
          2 * q10 ^ 3 * β * γ ^ 3 * R ^ 3 +
          (q10 * γ ^ 2 * Ri ^ 5 + q10 * α * γ * Ri ^ 3 + 3 * q10 * α ^ 2 * Ri -
            13 * q10 ^ 2 * γ ^ 2) * (α * β + q10 * γ * δ) -
          (5 * q10 * α ^ 2 * Ri + 8 * q10 ^ 2 * γ ^ 2 - q10 ^ 2 * α * γ * R ^ 2) *
            (α * β - q10 * γ * δ) := by
      linear_combination hmul +
        6 * q10 ^ 2 * α * β * γ ^ 2 * rogersR10_mul_rogersR10Inv -
        4 * q10 ^ 2 * α ^ 3 * δ * R * rogersR10_mul_rogersR10Inv -
        2 * q10 ^ 2 * α ^ 2 * β * γ * R ^ 2 * rogersR10_mul_rogersR10Inv -
        2 * q10 ^ 3 * α * γ ^ 2 * δ * R ^ 2 * rogersR10_mul_rogersR10Inv -
        2 * q10 ^ 3 * β * γ ^ 3 * R ^ 3 * rogersR10_mul_rogersR10Inv -
        13 * q10 ^ 2 * γ ^ 2 * U3_mul_phiFactor_mul_rogersR10Inv -
        8 * q10 ^ 2 * γ ^ 2 * (α * β - q10 * γ * δ) * rogersR10_mul_rogersR10Inv +
        q10 ^ 2 * α * γ * R ^ 2 * (α * β - q10 * γ * δ) * rogersR10_mul_rogersR10Inv
    have hmul2 := congrArg (· * (α ^ 5 * δ ^ 5 * β ^ 2 * γ)) hstep1
    linear_combination hmul2 -
      2 * q10 * α * β ^ 3 * γ ^ 3 * rogersR10Inv_pow_mul_U14 5 -
      2 * q10 * α ^ 4 * δ ^ 2 * β ^ 2 * γ * rogersR10Inv_pow_mul_U14 4 +
      4 * q10 * α ^ 4 * δ ^ 2 * β ^ 3 * γ ^ 2 * rogersR10Inv_pow_mul_U14 3 +
      4 * q10 ^ 2 * α ^ 3 * δ ^ 3 * β ^ 2 * γ ^ 3 * rogersR10Inv_pow_mul_U14 3 -
      6 * q10 ^ 2 * α ^ 3 * δ ^ 3 * β ^ 3 * γ ^ 4 * rogersR10Inv_pow_mul_U14 2 +
      10 * q10 ^ 2 * α ^ 6 * δ ^ 5 * β ^ 2 * γ ^ 2 * rogersR10Inv_pow_mul_U14 1 -
      4 * q10 ^ 2 * α ^ 8 * δ ^ 6 * β * rogersR10_pow_mul_U23 1 -
      2 * q10 ^ 2 * α ^ 7 * δ ^ 5 * β * rogersR10_pow_mul_U23 2 -
      2 * q10 ^ 3 * α ^ 6 * δ ^ 6 * γ * rogersR10_pow_mul_U23 2 -
      2 * q10 ^ 3 * α ^ 5 * δ ^ 5 * γ * rogersR10_pow_mul_U23 3 +
      q10 * β ^ 2 * γ ^ 3 * (α * β + q10 * γ * δ) * rogersR10Inv_pow_mul_U14 5 +
      q10 * α ^ 3 * δ ^ 2 * β ^ 2 * γ ^ 2 * (α * β + q10 * γ * δ) *
        rogersR10Inv_pow_mul_U14 3 +
      3 * q10 * α ^ 6 * δ ^ 4 * β ^ 2 * γ * (α * β + q10 * γ * δ) *
        rogersR10Inv_pow_mul_U14 1 -
      5 * q10 * α ^ 6 * δ ^ 4 * β ^ 2 * γ * (α * β - q10 * γ * δ) *
        rogersR10Inv_pow_mul_U14 1 +
      q10 ^ 2 * α ^ 6 * δ ^ 5 * (α * β - q10 * γ * δ) * rogersR10_pow_mul_U23 2
  rw [U_fundamental_relation, mul_zero, zero_mul] at h1
  have hu : IsUnit (Ri * (α ^ 5 * δ ^ 5 * β ^ 2 * γ)) :=
    isUnit_rogersR10Inv.mul
      ((((isUnit_USeries_one.pow 5).mul (isUnit_USeries_four.pow 5)).mul
        (isUnit_USeries_two.pow 2)).mul isUnit_USeries_three)
  rw [mul_assoc] at h1
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp h1)

/-- Expansion of `\mathfrak{X}_{[8]} + \mathfrak{Y}_{[8]}` in terms of
`U_1, U_2, U_3, U_4, \Phi, \mathcal{R}`. -/
theorem frakX_eight_add_frakY_eight_eq :
    frakX 8 + frakY 8 =
      -2 * USeries 1 ^ 3 * USeries 4 * rogersR10Inv ^ 4 -
        2 * USeries 1 ^ 2 * USeries 2 * USeries 3 * rogersR10Inv ^ 3 +
        2 * PowerSeries.X ^ 10 * USeries 1 * USeries 3 ^ 2 * USeries 4 * rogersR10Inv ^ 3 +
        4 * PowerSeries.X ^ 10 * USeries 2 * USeries 3 ^ 3 * rogersR10Inv ^ 2 +
        6 * PowerSeries.X ^ 10 * USeries 1 ^ 2 * USeries 3 * USeries 4 * rogersR10Inv +
        10 * PowerSeries.X ^ 10 * USeries 1 * USeries 2 * USeries 3 ^ 2 +
        6 * PowerSeries.X ^ 10 * USeries 1 ^ 3 * USeries 4 * rogersR10 -
        4 * PowerSeries.X ^ 10 * USeries 1 ^ 2 * USeries 2 * USeries 3 * rogersR10 ^ 2 +
        4 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 * USeries 3 ^ 2 * USeries 4 * rogersR10 ^ 2 -
        2 * (PowerSeries.X ^ 10) ^ 2 * USeries 2 * USeries 3 ^ 3 * rogersR10 ^ 3 +
        2 * (PowerSeries.X ^ 10) ^ 2 * USeries 1 ^ 2 * USeries 3 * USeries 4 * rogersR10 ^ 4 -
        (USeries 1 * USeries 3 * rogersR10Inv ^ 3 + 8 * USeries 1 ^ 2 * rogersR10Inv -
          5 * PowerSeries.X ^ 10 * USeries 3 ^ 2) *
          (USeries 3 * phiFactor * rogersR10Inv) +
        13 * USeries 1 ^ 3 * phiFactor +
        (3 * PowerSeries.X ^ 10 * USeries 3 ^ 2 -
          PowerSeries.X ^ 10 * USeries 1 * USeries 3 * rogersR10 ^ 2 +
          PowerSeries.X ^ 10 * USeries 1 ^ 2 * rogersR10 ^ 4) *
          (USeries 1 * phiFactor * rogersR10) := by
  have hX8 := type10Comp_frakX_mul_R5 (r := 8) (by decide) (by decide)
  have hY8 := type10Comp_frakY_mul_R4 (r := 8) (by decide) (by decide)
  have ⟨hax0, hax2, hax4, hax6, hax8⟩ := isExpand10_AX_R
  have ⟨hay0, hay2, hay4, hay6, hay8⟩ := isExpand10_AY
  have ⟨hb0, hb2, hb4, hb6, hb8⟩ := isExpand10_evenPartU24
  have ⟨hc0, hc2, hc4, hc6, hc8⟩ := isExpand10_C_R4
  rw [evenPartU24, type10Comp_even10_triple (by decide)
    hax0 hax2 hax4 hax6 hax8 hb0 hb2 hb4 hb6 hb8 hc0 hc2 hc4 hc6 hc8] at hX8
  rw [evenPartU24, type10Comp_even10_triple (by decide)
    hay0 hay2 hay4 hay6 hay8 hb0 hb2 hb4 hb6 hb8 hc0 hc2 hc4 hc6 hc8] at hY8
  simp only [show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 2 by decide,
    show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 6 by decide, ite_false, ite_true,
    zero_add] at hX8 hY8
  apply (isUnit_rogersR10.pow 5).mul_right_cancel
  have hlhs : (frakX 8 + frakY 8) * rogersR10 ^ 5 =
      frakX 8 * rogersR10 ^ 5 + frakY 8 * rogersR10 ^ 4 * rogersR10 := by ring
  rw [hlhs, hX8, hY8]
  let α := USeries 1; let β := USeries 2; let γ := USeries 3; let δ := USeries 4
  let R := rogersR10; let Φ := phiFactor; let q10 : ℤ⟦X⟧ := PowerSeries.X ^ 10
  linear_combination
    2 * α ^ 3 * δ * R * rogersR10_mul_pow_inv 4 +
      2 * α ^ 2 * β * γ * R ^ 2 * rogersR10_mul_pow_inv 3 -
      2 * q10 * α * γ ^ 2 * δ * R ^ 2 * rogersR10_mul_pow_inv 3 -
      4 * q10 * β * γ ^ 3 * R ^ 3 * rogersR10_mul_pow_inv 2 -
      6 * q10 * α ^ 2 * γ * δ * R ^ 4 * rogersR10_mul_pow_inv 1 +
      α * γ ^ 2 * Φ * R * rogersR10_mul_pow_inv 4 +
      8 * α ^ 2 * γ * Φ * R ^ 3 * rogersR10_mul_pow_inv 2 -
      5 * q10 * γ ^ 3 * Φ * R ^ 4 * rogersR10_mul_pow_inv 1

/-- Vanishing of `\mathfrak{X}_{[8]} + \mathfrak{Y}_{[8]}` via elimination of `\Phi` and
`\mathcal{R}` and `U_fundamental_relation`. -/
theorem frakX_eight_add_frakY_eight_eq_zero : frakX 8 + frakY 8 = 0 := by
  let α := USeries 1; let β := USeries 2; let γ := USeries 3; let δ := USeries 4
  let R := rogersR10; let Ri := rogersR10Inv; let q10 : ℤ⟦X⟧ := PowerSeries.X ^ 10
  have h1 : (frakX 8 + frakY 8) * R * (α * δ ^ 2 * β ^ 5 * γ ^ 5) =
      (α ^ 3 * δ ^ 2 * (α * β + q10 * γ * δ) - β ^ 2 * γ ^ 3 * (α * β - q10 * γ * δ)) *
        (5 * β ^ 5 * γ ^ 5 + 2 * q10 * α ^ 2 * δ ^ 3 * β ^ 2 * γ ^ 3 +
          q10 * α ^ 5 * δ ^ 5) := by
    have hmul := congrArg (· * R) frakX_eight_add_frakY_eight_eq
    rw [U1_mul_phiFactor_mul_rogersR10, U3_mul_phiFactor_mul_rogersR10Inv] at hmul
    have hstep1 : (frakX 8 + frakY 8) * R =
        -2 * α ^ 3 * δ * Ri ^ 3 - 2 * α ^ 2 * β * γ * Ri ^ 2 +
          2 * q10 * α * γ ^ 2 * δ * Ri ^ 2 + 4 * q10 * β * γ ^ 3 * Ri +
          6 * q10 * α ^ 2 * γ * δ + 10 * q10 * α * β * γ ^ 2 * R +
          6 * q10 * α ^ 3 * δ * R ^ 2 - 4 * q10 * α ^ 2 * β * γ * R ^ 3 +
          4 * q10 ^ 2 * α * γ ^ 2 * δ * R ^ 3 - 2 * q10 ^ 2 * β * γ ^ 3 * R ^ 4 +
          2 * q10 ^ 2 * α ^ 2 * γ * δ * R ^ 5 -
          (α * γ * Ri ^ 2 + 8 * α ^ 2 - 5 * q10 * γ ^ 2 * R) * (α * β + q10 * γ * δ) +
          (13 * α ^ 2 + 3 * q10 * γ ^ 2 * R - q10 * α * γ * R ^ 3 + q10 * α ^ 2 * R ^ 5) *
            (α * β - q10 * γ * δ) := by
      linear_combination hmul -
        2 * α ^ 3 * δ * Ri ^ 3 * rogersR10_mul_rogersR10Inv -
        2 * α ^ 2 * β * γ * Ri ^ 2 * rogersR10_mul_rogersR10Inv +
        2 * q10 * α * γ ^ 2 * δ * Ri ^ 2 * rogersR10_mul_rogersR10Inv +
        4 * q10 * β * γ ^ 3 * Ri * rogersR10_mul_rogersR10Inv +
        6 * q10 * α ^ 2 * γ * δ * rogersR10_mul_rogersR10Inv -
        α * γ * Ri ^ 2 * (α * β + q10 * γ * δ) * rogersR10_mul_rogersR10Inv -
        8 * α ^ 2 * (α * β + q10 * γ * δ) * rogersR10_mul_rogersR10Inv +
        13 * α ^ 2 * U1_mul_phiFactor_mul_rogersR10
    have hmul2 := congrArg (· * (α * δ ^ 2 * β ^ 5 * γ ^ 5)) hstep1
    linear_combination hmul2 -
      2 * α * β ^ 5 * γ ^ 5 * rogersR10Inv_pow_mul_U14 3 -
      2 * α * β ^ 6 * γ ^ 6 * rogersR10Inv_pow_mul_U14 2 +
      2 * q10 * δ * β ^ 5 * γ ^ 7 * rogersR10Inv_pow_mul_U14 2 +
      4 * q10 * δ * β ^ 6 * γ ^ 8 * rogersR10Inv_pow_mul_U14 1 +
      10 * q10 * α ^ 2 * δ ^ 2 * β ^ 5 * γ ^ 6 * rogersR10_pow_mul_U23 1 +
      6 * q10 * α ^ 4 * δ ^ 3 * β ^ 3 * γ ^ 3 * rogersR10_pow_mul_U23 2 -
      4 * q10 * α ^ 3 * δ ^ 2 * β ^ 3 * γ ^ 3 * rogersR10_pow_mul_U23 3 +
      4 * q10 ^ 2 * α ^ 2 * δ ^ 3 * β ^ 2 * γ ^ 4 * rogersR10_pow_mul_U23 3 -
      2 * q10 ^ 2 * α * δ ^ 2 * β ^ 2 * γ ^ 4 * rogersR10_pow_mul_U23 4 +
      2 * q10 ^ 2 * α ^ 3 * δ ^ 3 * γ * rogersR10_pow_mul_U23 5 -
      β ^ 5 * γ ^ 6 * (α * β + q10 * γ * δ) * rogersR10Inv_pow_mul_U14 2 +
      5 * q10 * α * δ ^ 2 * β ^ 4 * γ ^ 6 * (α * β + q10 * γ * δ) *
        rogersR10_pow_mul_U23 1 +
      3 * q10 * α * δ ^ 2 * β ^ 4 * γ ^ 6 * (α * β - q10 * γ * δ) *
        rogersR10_pow_mul_U23 1 -
      q10 * α ^ 2 * δ ^ 2 * β ^ 2 * γ ^ 3 * (α * β - q10 * γ * δ) *
        rogersR10_pow_mul_U23 3 +
      q10 * α ^ 3 * δ ^ 2 * (α * β - q10 * γ * δ) * rogersR10_pow_mul_U23 5
  rw [U_fundamental_relation, zero_mul] at h1
  have hu : IsUnit (R * (α * δ ^ 2 * β ^ 5 * γ ^ 5)) :=
    isUnit_rogersR10.mul
      (((isUnit_USeries_one.mul (isUnit_USeries_four.pow 2)).mul
        (isUnit_USeries_two.pow 5)).mul (isUnit_USeries_three.pow 5))
  rw [mul_assoc] at h1
  exact hu.mul_left_eq_zero.mp h1

/-- Type-10 component identity `[Y^{-1}]_{[0]} = [X^{-1}]_{[0]}`. -/
theorem type10Comp_p5DagSeries_zero : type10Comp 0 p5DagSeries = type10Comp 0 p5Series := by
  have hx := frakX_mul_phi50_pow_five (r := 0) (by decide)
  have hy := frakY_mul_phi50_pow_five (r := 0) (by decide)
  rw [frakX_zero_eq_frakY_zero] at hx
  exact ((isUnit_phiSeries (m := 10) (by decide)).pow 9).mul_left_cancel (hy.symm.trans hx)

/-- Type-10 component identity `[Y^{-1}]_{[8]} = -[X^{-1}]_{[8]}`. -/
theorem type10Comp_p5DagSeries_eight : type10Comp 8 p5DagSeries = -type10Comp 8 p5Series := by
  have hx := frakX_mul_phi50_pow_five (r := 8) (by decide)
  have hy := frakY_mul_phi50_pow_five (r := 8) (by decide)
  have hsum : phiSeries 10 ^ 9 * (type10Comp 8 p5Series + type10Comp 8 p5DagSeries) = 0 := by
    rw [mul_add, ← hx, ← hy, ← add_mul, frakX_eight_add_frakY_eight_eq_zero, zero_mul]
  have h0 := ((isUnit_phiSeries (m := 10) (by decide)).pow 9).mul_right_eq_zero.mp hsum
  exact eq_neg_of_add_eq_zero_right h0

/-- Parity identity `p_5^\dagger(10 j) = p_5(10 j)` for all `j ≥ 0`. -/
theorem p5Dag_ten_mul (j : ℕ) : p5Dag (10 * j) = p5 (10 * j) := by
  have h := (type10Comp_eq_iff 0 p5DagSeries p5Series).mp type10Comp_p5DagSeries_zero j
  simpa only [add_zero, coeff_p5DagSeries, coeff_p5Series] using h

/-- Sign-flip identity `p_5^\dagger(10 j + 8) = -p_5(10 j + 8)` for all `j ≥ 0`. -/
theorem p5Dag_ten_mul_add_eight (j : ℕ) : p5Dag (10 * j + 8) = -p5 (10 * j + 8) := by
  have h := congrArg (PowerSeries.coeff (10 * j)) type10Comp_p5DagSeries_eight
  rw [map_neg, coeff_type10Comp_mul, coeff_type10Comp_mul, coeff_p5DagSeries, coeff_p5Series] at h
  exact h

/-- For all `j ≥ 0`, `p_5^\dagger(10 j) = p_5(10 j)` and
`p_5^\dagger(10 j + 8) = -p_5(10 j + 8)`. -/
theorem theorem_XY8_XY0 (j : ℕ) :
    p5Dag (10 * j) = p5 (10 * j) ∧ p5Dag (10 * j + 8) = -p5 (10 * j + 8) :=
  ⟨p5Dag_ten_mul j, p5Dag_ten_mul_add_eight j⟩

/-! ### Non-vacuity and source-discrepancy counterexamples -/

/-- Non-vacuity witness confirming concrete values of `p_5` and `p_5^\dagger` on small integers. -/
theorem mainTheorems_nonvacuous :
    p5 0 = 1 ∧ p5Dag 0 = 1 ∧ p5 1 = 1 ∧ p5Dag 1 = -1 ∧ p5 2 = 0 ∧ p5Dag 2 = 2 ∧ p5Dag 6 = 0 :=
  ⟨p5_zero, p5Dag_zero, p5_one, p5Dag_one, p5_two, p5Dag_two,
    by simpa using p5Dag_ten_mul_add_six 0⟩

/-- Counterexample showing `[Y^{-1}]_{[2]} ≠ 0`: its constant term is `p_5^\dagger(2) = 2 ≠ 0`
(the vanishing component is `[Y^{-1}]_{[6]} = 0`). -/
theorem erratum_type10Comp_p5DagSeries_two_ne_zero : type10Comp 2 p5DagSeries ≠ 0 := by
  intro h
  have h0 := congrArg (PowerSeries.coeff 0) h
  have hc : PowerSeries.coeff 0 (type10Comp 2 p5DagSeries) = 2 := by
    rw [show (0 : ℕ) = 10 * 0 by rfl, coeff_type10Comp_mul, coeff_p5DagSeries]
    exact p5Dag_two
  rw [hc, map_zero] at h0
  omega

private lemma coeff_mul_one_sub_of_lt (f : ℤ⟦X⟧) (c : ℤ) {k m : ℕ} (h : k < m) :
    (f * (1 - PowerSeries.C c * PowerSeries.X ^ m)).coeff k = f.coeff k := by
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm f, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr (by omega), mul_zero, sub_zero]

/-- Counterexample showing `(q^4, q^4, q^{10}; q^{10})_\infty ≠ u_1(q)`: cancelling the units
`(q^4; q^{10})_\infty` and `(q^{10}; q^{10})_\infty` would equate `(q^4; q^{10})_\infty` with
`(q^6; q^{10})_\infty`, whereas their `q^4`-coefficients are `-1` and `0`. -/
theorem erratum_u1_repeated_exponent_ne_uSeries :
    qPochSeries 1 4 10 * qPochSeries 1 4 10 * phiSeries 10 ≠ uSeries 1 := by
  intro h
  rw [uSeries_def] at h
  have h46 : qPochSeries 1 4 10 = qPochSeries 1 6 10 := by
    have h1 : qPochSeries 1 4 10 * qPochSeries 1 4 10 =
        qPochSeries 1 4 10 * qPochSeries 1 6 10 :=
      (isUnit_phiSeries (m := 10) (by decide)).mul_right_cancel h
    exact (isUnit_qPochSeries 1 (a := 4) (d := 10) (by decide) (by decide)).mul_left_cancel h1
  have hc4 : (qPochSeries 1 4 10).coeff 4 = -1 := by
    rw [coeff_qPochSeries, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul,
      coeff_mul_one_sub_of_lt _ 1 (by decide), coeff_mul_one_sub_of_lt _ 1 (by decide),
      coeff_mul_one_sub_of_lt _ 1 (by decide), coeff_mul_one_sub_of_lt _ 1 (by decide)]
    simp [PowerSeries.coeff_one]
  have hc6 : (qPochSeries 1 6 10).coeff 4 = 0 := by
    rw [coeff_qPochSeries, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero,
      coeff_mul_one_sub_of_lt _ 1 (by decide), coeff_mul_one_sub_of_lt _ 1 (by decide),
      coeff_mul_one_sub_of_lt _ 1 (by decide), coeff_mul_one_sub_of_lt _ 1 (by decide),
      coeff_mul_one_sub_of_lt _ 1 (by decide)]
    simp [PowerSeries.coeff_one]
  have hceq := congrArg (PowerSeries.coeff 4) h46
  rw [hc4, hc6] at hceq
  omega

/-- Counterexample showing that the unscaled rational-function factorization for
`(\mathfrak{X}_{[0]} - \mathfrak{Y}_{[0]}) \mathcal{R}^{-1}` without a leading factor of `q^{10}`
fails as an algebraic identity over `ℚ`: at `q^{10} = 2, \alpha = \beta = \gamma = \delta = 1`,
the symbolic left-hand side after eliminating `\Phi` and `\mathcal{R}` evaluates to `-88`, whereas
the unscaled right-hand side evaluates to `-44`. -/
theorem erratum_sec5_XY0_symbolic_factor_ne :
    ¬ ∀ q10 α β γ δ : ℚ, α ≠ 0 → β ≠ 0 → γ ≠ 0 → δ ≠ 0 →
      let R := α * δ / (β * γ);
      let Ri := β * γ / (α * δ);
      -2 * q10 * α * β * γ ^ 2 * Ri ^ 5 - 2 * q10 * α ^ 3 * δ * Ri ^ 4 +
          4 * q10 * α ^ 2 * β * γ * Ri ^ 3 + 4 * q10 ^ 2 * α * γ ^ 2 * δ * Ri ^ 3 -
          6 * q10 ^ 2 * β * γ ^ 3 * Ri ^ 2 + 10 * q10 ^ 2 * α ^ 2 * γ * δ * Ri +
          6 * q10 ^ 2 * α * β * γ ^ 2 - 4 * q10 ^ 2 * α ^ 3 * δ * R -
          2 * q10 ^ 2 * α ^ 2 * β * γ * R ^ 2 - 2 * q10 ^ 3 * α * γ ^ 2 * δ * R ^ 2 -
          2 * q10 ^ 3 * β * γ ^ 3 * R ^ 3 +
          (q10 * γ ^ 2 * Ri ^ 5 + q10 * α * γ * Ri ^ 3 + 3 * q10 * α ^ 2 * Ri -
            13 * q10 ^ 2 * γ ^ 2) * (α * β + q10 * γ * δ) -
          (5 * q10 * α ^ 2 * Ri + 8 * q10 ^ 2 * γ ^ 2 - q10 ^ 2 * α * γ * R ^ 2) *
            (α * β - q10 * γ * δ) =
        (α ^ 3 * δ ^ 2 * (α * β + q10 * γ * δ) - β ^ 2 * γ ^ 3 * (α * β - q10 * γ * δ)) *
          (β ^ 3 * γ ^ 4 / (α ^ 5 * δ ^ 5) - 5 * q10 / (β ^ 2 * γ) -
            2 * β * γ / (α ^ 2 * δ ^ 3)) := by
  intro h
  have hval := h 2 1 1 1 1 one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  norm_num at hval

end Papers.arxiv_2401_07956
