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

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.QuintupleProduct
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Ramanujan's 5-Dissection and 10-Dissection of $1/\varphi(q)$ and $1/\varphi_2(q)$

Formalization of Section 3 of Taylor Daniels, *Vanishing coefficients in two $q$-series related
to Legendre-signed partitions* (`arXiv:2401.07956`): Ramanujan's 5-dissection of $\varphi(q)$
and $1/\varphi(q)$ (eq. (3.2), citing Hirschhorn's *The Power of $q$*, eq. (8.4.4)), the
10-dissection of $1/\varphi_2(q)$ (eq. (3.3)), and the cleared-denominator generating-function
identities connecting $p_5$, $p_5^\dagger$, $u_k$, $u_k^\dagger$, and the 10-dissection factor
in `ℤ⟦X⟧`. All results are proved under standard Lean axioms.

## Main declarations

* Formal series definitions and algebraic relations: `rogersR5`, `rogersR5Inv`,
  `rogersR5_mul_rogersR5Inv`, `rogersR5Inv_mul_rogersR5`, `invPhiDissectFactor`,
  `invPhi2DissectFactor`, `expand_two_invPhiDissectFactor`.
* Analytic 5-dissections on the open unit disk: `phiC_five_dissection`, `phiC_five_pow_six`,
  `inv_phiC_five_dissection`, `inv_phiC_two_ten_dissection`.
* Formal power series identities in `ℤ⟦X⟧`: `phiSeries_five_dissection`,
  `phiSeries_five_pow_six`, `phiSeries_one_five_dissection_inv`,
  `phiSeries_two_ten_dissection_inv`, `p5Series_mul_phi10_pow_nine`,
  `p5DagSeries_mul_phi10_pow_nine`.
-/

public section

namespace Papers.arxiv_2401_07956

open scoped PowerSeries

/-! ### Formal 5-expanded Rogers–Ramanujan series and dissection factors -/

/-- The 5-expanded Rogers–Ramanujan continued fraction `R(q^5)` in `ℤ⟦X⟧`. -/
noncomputable def rogersR5 : ℤ⟦X⟧ := PowerSeries.expand 5 (by decide) rogersR

/-- Definition lemma for `rogersR5`. -/
theorem rogersR5_def : rogersR5 = PowerSeries.expand 5 (by decide) rogersR := by rfl

/-- The reciprocal 5-expanded continued fraction `R(q^5)^{-1}` in `ℤ⟦X⟧`. -/
noncomputable def rogersR5Inv : ℤ⟦X⟧ := PowerSeries.expand 5 (by decide) rogersRInv

/-- Definition lemma for `rogersR5Inv`. -/
theorem rogersR5Inv_def : rogersR5Inv = PowerSeries.expand 5 (by decide) rogersRInv := by rfl

@[simp]
theorem rogersR5_mul_rogersR5Inv : rogersR5 * rogersR5Inv = 1 := by
  rw [rogersR5_def, rogersR5Inv_def, ← map_mul, rogersR_mul_rogersRInv, map_one]

@[simp]
theorem rogersR5Inv_mul_rogersR5 : rogersR5Inv * rogersR5 = 1 := by
  rw [mul_comm, rogersR5_mul_rogersR5Inv]

/-- The 5-dissection polynomial factor in `R(q^5)` and `R(q^5)^{-1}` appearing in the
5-dissection of `1 / \varphi(q)`. -/
noncomputable def invPhiDissectFactor : ℤ⟦X⟧ :=
  rogersR5Inv ^ 4 + PowerSeries.X * rogersR5Inv ^ 3 +
    2 * PowerSeries.X ^ 2 * rogersR5Inv ^ 2 + 3 * PowerSeries.X ^ 3 * rogersR5Inv +
    5 * PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 * rogersR5 +
    2 * PowerSeries.X ^ 6 * rogersR5 ^ 2 - PowerSeries.X ^ 7 * rogersR5 ^ 3 +
    PowerSeries.X ^ 8 * rogersR5 ^ 4

/-- Definition lemma for `invPhiDissectFactor`. -/
theorem invPhiDissectFactor_def :
    invPhiDissectFactor =
      rogersR5Inv ^ 4 + PowerSeries.X * rogersR5Inv ^ 3 +
        2 * PowerSeries.X ^ 2 * rogersR5Inv ^ 2 + 3 * PowerSeries.X ^ 3 * rogersR5Inv +
        5 * PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 * rogersR5 +
        2 * PowerSeries.X ^ 6 * rogersR5 ^ 2 - PowerSeries.X ^ 7 * rogersR5 ^ 3 +
        PowerSeries.X ^ 8 * rogersR5 ^ 4 := by rfl

/-- The 10-dissection factor in `R(q^{10})` and `R(q^{10})^{-1}` appearing in the
10-dissection of `1 / \varphi_2(q)`. -/
noncomputable def invPhi2DissectFactor : ℤ⟦X⟧ :=
  rogersR10Inv ^ 4 + PowerSeries.X ^ 2 * rogersR10Inv ^ 3 +
    2 * PowerSeries.X ^ 4 * rogersR10Inv ^ 2 + 3 * PowerSeries.X ^ 6 * rogersR10Inv +
    5 * PowerSeries.X ^ 8 - 3 * PowerSeries.X ^ 10 * rogersR10 +
    2 * PowerSeries.X ^ 12 * rogersR10 ^ 2 - PowerSeries.X ^ 14 * rogersR10 ^ 3 +
    PowerSeries.X ^ 16 * rogersR10 ^ 4

/-- Definition lemma for `invPhi2DissectFactor`. -/
theorem invPhi2DissectFactor_def :
    invPhi2DissectFactor =
      rogersR10Inv ^ 4 + PowerSeries.X ^ 2 * rogersR10Inv ^ 3 +
        2 * PowerSeries.X ^ 4 * rogersR10Inv ^ 2 + 3 * PowerSeries.X ^ 6 * rogersR10Inv +
        5 * PowerSeries.X ^ 8 - 3 * PowerSeries.X ^ 10 * rogersR10 +
        2 * PowerSeries.X ^ 12 * rogersR10 ^ 2 - PowerSeries.X ^ 14 * rogersR10 ^ 3 +
        PowerSeries.X ^ 16 * rogersR10 ^ 4 := by rfl

/-- Substituting `q^2` for `q` transforms `invPhiDissectFactor` into `invPhi2DissectFactor`. -/
theorem expand_two_invPhiDissectFactor :
    PowerSeries.expand 2 (by decide) invPhiDissectFactor = invPhi2DissectFactor := by
  have hR : PowerSeries.expand 2 (by decide) rogersR5 = rogersR10 := by
    rw [rogersR5_def, rogersR10_def, ← PowerSeries.expand_mul]
  have hRi : PowerSeries.expand 2 (by decide) rogersR5Inv = rogersR10Inv := by
    rw [rogersR5Inv_def, rogersR10Inv_def, ← PowerSeries.expand_mul]
  rw [invPhiDissectFactor_def, invPhi2DissectFactor_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.expand_X, hR, hRi]
  ring

/-! ### Step A: Analytic 5-dissection of `\varphi(q)` via Watson's quintuple product -/

private lemma norm_pow_lt_one_local {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma qPochInf_ne_zero_pow_local {q : ℂ} (hq : ‖q‖ < 1) {a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) :
    TauCeti.qPochhammerInf (q ^ a) (q ^ d) ≠ 0 ∧
      TauCeti.qPochhammerInf (-q ^ a) (q ^ d) ≠ 0 :=
  ⟨TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_local hq hd.ne')
      (norm_pow_lt_one_local hq ha.ne'),
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_local hq hd.ne')
      (by simpa [norm_neg] using norm_pow_lt_one_local hq ha.ne')⟩

private lemma quintupleProduct_q5_q25 {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    QCalculus.quintupleProduct (q ^ 5) (q ^ 25) = phiC 25 q * (rogersRC (q ^ 5))⁻¹ := by
  have hq25 : ‖q ^ 25‖ < 1 := norm_pow_lt_one_local hq (by decide)
  have h10ne : TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) ≠ 0 :=
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1
  have h15ne : TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) ≠ 0 :=
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1
  have h5ne : TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) ≠ 0 :=
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1
  have h20ne : TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) ≠ 0 :=
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1
  have hs5 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 5) hq25
  have hs20 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 20) hq25
  have he10 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 10) hq25
  have he15 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 15) hq25
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 25) ^ 2 = q ^ 50 by ring] at hs5
  rw [show (q ^ 20) ^ 2 = q ^ 40 by ring, show (q ^ 25) ^ 2 = q ^ 50 by ring] at hs20
  rw [show (q ^ 25) ^ 2 = q ^ 50 by ring, show q ^ 10 * q ^ 25 = q ^ 35 by ring] at he10
  rw [show (q ^ 25) ^ 2 = q ^ 50 by ring, show q ^ 15 * q ^ 25 = q ^ 40 by ring] at he15
  have hqp :
      QCalculus.quintupleProduct (q ^ 5) (q ^ 25) *
        (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 20) (q ^ 25)) =
      phiC 25 q *
        (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 25)) := by
    rw [QCalculus.quintupleProduct_def, phiC_def]
    rw [show -q ^ 25 / q ^ 5 = -(q ^ 20) by field_simp [hq0]]
    rw [show q ^ 25 / (q ^ 5) ^ 2 = q ^ 15 by field_simp [hq0]]
    rw [show q ^ 25 * (q ^ 5) ^ 2 = q ^ 35 by ring]
    rw [show (q ^ 25) ^ 2 = q ^ 50 by ring]
    calc
      TauCeti.qPochhammerInf (-q ^ 20) (q ^ 25) * TauCeti.qPochhammerInf (-q ^ 5) (q ^ 25) *
            TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 50) *
            TauCeti.qPochhammerInf (q ^ 35) (q ^ 50) *
          (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 20) (q ^ 25))
          = TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
              ((TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) *
                TauCeti.qPochhammerInf (-q ^ 5) (q ^ 25)) *
                TauCeti.qPochhammerInf (q ^ 35) (q ^ 50)) *
              (TauCeti.qPochhammerInf (q ^ 15) (q ^ 50) *
                (TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) *
                  TauCeti.qPochhammerInf (-q ^ 20) (q ^ 25))) := by ring
      _ = TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
            (TauCeti.qPochhammerInf (q ^ 10) (q ^ 50) *
              TauCeti.qPochhammerInf (q ^ 35) (q ^ 50)) *
            (TauCeti.qPochhammerInf (q ^ 15) (q ^ 50) *
              TauCeti.qPochhammerInf (q ^ 40) (q ^ 50)) := by rw [← hs5, ← hs20]
      _ = TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
            (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) *
              TauCeti.qPochhammerInf (q ^ 15) (q ^ 25)) := by rw [← he10, ← he15]; ring
  rw [rogersRC_def, inv_div]
  rw [show (q ^ 5) ^ 5 = q ^ 25 by ring, show (q ^ 5) ^ 2 = q ^ 10 by ring,
    show (q ^ 5) ^ 3 = q ^ 15 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring]
  apply mul_right_cancel₀ (mul_ne_zero h5ne h20ne)
  calc
    QCalculus.quintupleProduct (q ^ 5) (q ^ 25) *
        (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 20) (q ^ 25))
        = phiC 25 q *
            (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) *
              TauCeti.qPochhammerInf (q ^ 15) (q ^ 25)) := hqp
    _ = phiC 25 q *
          (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) /
            (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) *
              TauCeti.qPochhammerInf (q ^ 20) (q ^ 25))) *
          (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) *
            TauCeti.qPochhammerInf (q ^ 20) (q ^ 25)) := by
          field_simp [h5ne, h20ne]

private lemma quintupleProduct_q10_q25 {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    QCalculus.quintupleProduct (q ^ 10) (q ^ 25) = phiC 25 q * rogersRC (q ^ 5) := by
  have hq25 : ‖q ^ 25‖ < 1 := norm_pow_lt_one_local hq (by decide)
  have h10ne : TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) ≠ 0 :=
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1
  have h15ne : TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) ≠ 0 :=
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1
  have hs10 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 10) hq25
  have hs15 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 15) hq25
  have he5 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 5) hq25
  have he20 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 20) hq25
  rw [show (q ^ 10) ^ 2 = q ^ 20 by ring, show (q ^ 25) ^ 2 = q ^ 50 by ring] at hs10
  rw [show (q ^ 15) ^ 2 = q ^ 30 by ring, show (q ^ 25) ^ 2 = q ^ 50 by ring] at hs15
  rw [show (q ^ 25) ^ 2 = q ^ 50 by ring, show q ^ 5 * q ^ 25 = q ^ 30 by ring] at he5
  rw [show (q ^ 25) ^ 2 = q ^ 50 by ring, show q ^ 20 * q ^ 25 = q ^ 45 by ring] at he20
  have hqp :
      QCalculus.quintupleProduct (q ^ 10) (q ^ 25) *
        (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 25)) =
      phiC 25 q *
        (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 20) (q ^ 25)) := by
    rw [QCalculus.quintupleProduct_def, phiC_def]
    rw [show -q ^ 25 / q ^ 10 = -(q ^ 15) by field_simp [hq0]]
    rw [show q ^ 25 / (q ^ 10) ^ 2 = q ^ 5 by field_simp [hq0]]
    rw [show q ^ 25 * (q ^ 10) ^ 2 = q ^ 45 by ring]
    rw [show (q ^ 25) ^ 2 = q ^ 50 by ring]
    calc
      TauCeti.qPochhammerInf (-q ^ 15) (q ^ 25) * TauCeti.qPochhammerInf (-q ^ 10) (q ^ 25) *
            TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 50) *
            TauCeti.qPochhammerInf (q ^ 45) (q ^ 50) *
          (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 25))
          = TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
              (TauCeti.qPochhammerInf (q ^ 5) (q ^ 50) *
                (TauCeti.qPochhammerInf (q ^ 15) (q ^ 25) *
                  TauCeti.qPochhammerInf (-q ^ 15) (q ^ 25))) *
              ((TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) *
                TauCeti.qPochhammerInf (-q ^ 10) (q ^ 25)) *
                TauCeti.qPochhammerInf (q ^ 45) (q ^ 50)) := by ring
      _ = TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
            (TauCeti.qPochhammerInf (q ^ 5) (q ^ 50) *
              TauCeti.qPochhammerInf (q ^ 30) (q ^ 50)) *
            (TauCeti.qPochhammerInf (q ^ 20) (q ^ 50) *
              TauCeti.qPochhammerInf (q ^ 45) (q ^ 50)) := by rw [← hs15, ← hs10]
      _ = TauCeti.qPochhammerInf (q ^ 25) (q ^ 25) *
            (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) *
              TauCeti.qPochhammerInf (q ^ 20) (q ^ 25)) := by rw [← he5, ← he20]; ring
  rw [rogersRC_def]
  rw [show (q ^ 5) ^ 5 = q ^ 25 by ring, show (q ^ 5) ^ 2 = q ^ 10 by ring,
    show (q ^ 5) ^ 3 = q ^ 15 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring]
  apply mul_right_cancel₀ (mul_ne_zero h10ne h15ne)
  calc
    QCalculus.quintupleProduct (q ^ 10) (q ^ 25) *
        (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 25))
        = phiC 25 q *
            (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) *
              TauCeti.qPochhammerInf (q ^ 20) (q ^ 25)) := hqp
    _ = phiC 25 q *
          (TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 20) (q ^ 25) /
            (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) *
              TauCeti.qPochhammerInf (q ^ 15) (q ^ 25))) *
          (TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) *
            TauCeti.qPochhammerInf (q ^ 15) (q ^ 25)) := by
          field_simp [h10ne, h15ne]

private lemma two_dvd_pentagonal_z (k : ℤ) : 2 ∣ k * (3 * k - 1) := by
  rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
  exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)

private lemma pentagonal_five_mul_add_one (k : ℤ) :
    (5 * k + 1) * (3 * (5 * k + 1) - 1) / 2 = 25 * ((-k) * (3 * (-k) - 1) / 2) + 1 := by
  obtain ⟨a, ha⟩ := two_dvd_pentagonal_z (5 * k + 1)
  obtain ⟨b, hb⟩ := two_dvd_pentagonal_z (-k)
  rw [show (5 * k + 1) * (3 * (5 * k + 1) - 1) / 2 = a by omega,
    show (-k) * (3 * (-k) - 1) / 2 = b by omega]
  have : 2 * a = 2 * (25 * b + 1) := by linear_combination -ha + 25 * hb
  omega

private lemma pentagonal_five_mul_zero (k : ℤ) :
    (5 * (-k)) * (3 * (5 * (-k)) - 1) / 2 = 25 * (k * (3 * k - 1) / 2) + 5 * (3 * k) := by
  obtain ⟨a, ha⟩ := two_dvd_pentagonal_z (5 * (-k))
  obtain ⟨b, hb⟩ := two_dvd_pentagonal_z k
  rw [show (5 * (-k)) * (3 * (5 * (-k)) - 1) / 2 = a by omega,
    show k * (3 * k - 1) / 2 = b by omega]
  have : 2 * a = 2 * (25 * b + 5 * (3 * k)) := by linear_combination -ha + 25 * hb
  omega

private lemma pentagonal_five_mul_add_two (k : ℤ) :
    (5 * (-k) + 2) * (3 * (5 * (-k) + 2) - 1) / 2 =
      25 * (k * (3 * k - 1) / 2) + 5 * (1 - 3 * k) := by
  obtain ⟨a, ha⟩ := two_dvd_pentagonal_z (5 * (-k) + 2)
  obtain ⟨b, hb⟩ := two_dvd_pentagonal_z k
  rw [show (5 * (-k) + 2) * (3 * (5 * (-k) + 2) - 1) / 2 = a by omega,
    show k * (3 * k - 1) / 2 = b by omega]
  have : 2 * a = 2 * (25 * b + 5 * (1 - 3 * k)) := by linear_combination -ha + 25 * hb
  omega

private lemma pentagonal_five_mul_add_four (k : ℤ) :
    (5 * (-k - 1) + 4) * (3 * (5 * (-k - 1) + 4) - 1) / 2 =
      25 * (k * (3 * k - 1) / 2) + 10 * (3 * k) + 2 := by
  obtain ⟨a, ha⟩ := two_dvd_pentagonal_z (5 * (-k - 1) + 4)
  obtain ⟨b, hb⟩ := two_dvd_pentagonal_z k
  rw [show (5 * (-k - 1) + 4) * (3 * (5 * (-k - 1) + 4) - 1) / 2 = a by omega,
    show k * (3 * k - 1) / 2 = b by omega]
  have : 2 * a = 2 * (25 * b + 10 * (3 * k) + 2) := by linear_combination -ha + 25 * hb
  omega

private lemma pentagonal_five_mul_add_three (k : ℤ) :
    (5 * (-k) + 3) * (3 * (5 * (-k) + 3) - 1) / 2 =
      25 * (k * (3 * k - 1) / 2) + 10 * (1 - 3 * k) + 2 := by
  obtain ⟨a, ha⟩ := two_dvd_pentagonal_z (5 * (-k) + 3)
  obtain ⟨b, hb⟩ := two_dvd_pentagonal_z k
  rw [show (5 * (-k) + 3) * (3 * (5 * (-k) + 3) - 1) / 2 = a by omega,
    show k * (3 * k - 1) / 2 = b by omega]
  have : 2 * a = 2 * (25 * b + 10 * (1 - 3 * k) + 2) := by linear_combination -ha + 25 * hb
  omega

private lemma summable_pentagonal_norm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2)‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    have hpos : 0 < n * (3 * n - 1) / 2 := by
      have : 2 ≤ n * (3 * n - 1) := by rcases lt_or_gt_of_ne hn0 with h | h <;> nlinarith
      omega
    rw [zero_zpow _ hpos.ne', mul_zero, norm_zero]
  · have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_local hq (by decide)
    refine (QCalculus.summable_norm_jacobi_triple_product hq3 hq0).congr fun n ↦ ?_
    have hexp : 3 * (n * (n - 1) / 2) + n = n * (3 * n - 1) / 2 := by
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
      rw [show n * (n - 1) / 2 = m by omega,
        show n * (3 * n - 1) = 2 * (3 * m + n) by linear_combination 3 * hm,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [mul_assoc, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, hexp]

private lemma neg_one_zpow_shift_parity (a b : ℤ) :
    (-1 : ℂ) ^ (5 * a + b) = (-1 : ℂ) ^ b * (-1 : ℂ) ^ a := by
  rw [zpow_add₀ (by norm_num), zpow_mul,
    show (-1 : ℂ) ^ (5 : ℤ) = -1 by norm_num, mul_comm]

/-- Ramanujan's analytic 5-dissection of `\varphi(q)` on the open unit disk:
`\varphi(q) = \varphi_{25}(q) (R(q^5)^{-1} - q - q^2 R(q^5))`. -/
theorem phiC_five_dissection {q : ℂ} (hq : ‖q‖ < 1) :
    phiC 1 q = phiC 25 q * ((rogersRC (q ^ 5))⁻¹ - q - q ^ 2 * rogersRC (q ^ 5)) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [phiC_def, rogersRC_def]
  · have hsum : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2) :=
      (summable_pentagonal_norm hq).of_norm
    have hsplit := TauCeti.tsum_int_eq_sum_fin_tsum hsum 5
    have hphi1 : phiC 1 q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2) := by
      rw [phiC_def, pow_one, QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
    have hr : ∀ r : Fin 5,
        Summable fun k : ℤ ↦ (-1 : ℂ) ^ (k * 5 + (r : ℤ)) *
          q ^ ((k * 5 + (r : ℤ)) * (3 * (k * 5 + (r : ℤ)) - 1) / 2) := fun r ↦
      hsum.comp_injective fun a b hab ↦ by omega
    have hneg_pow : ∀ k : ℤ, (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := fun k ↦ by
      simp only [neg_one_zpow_eq_ite, even_neg]
    have h0' : (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (0 : ℤ)) *
          q ^ ((k * 5 + (0 : ℤ)) * (3 * (k * 5 + (0 : ℤ)) - 1) / 2)) =
        ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 5) ^ (3 * k) := by
      rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun k ↦ ?_
      change (-1 : ℂ) ^ (-k * 5 + (0 : ℤ)) *
          q ^ ((-k * 5 + (0 : ℤ)) * (3 * (-k * 5 + (0 : ℤ)) - 1) / 2) = _
      have hpent := pentagonal_five_mul_zero k
      rw [show -k * 5 + (0 : ℤ) = 5 * (-k) + 0 by omega,
        show (5 * (-k) + 0) * (3 * (5 * (-k) + 0) - 1) / 2 =
          25 * (k * (3 * k - 1) / 2) + 5 * (3 * k) by
            simpa only [add_zero] using hpent,
        zpow_add₀ hq0, neg_one_zpow_shift_parity,
        show (-1 : ℂ) ^ (0 : ℤ) = 1 by norm_num, one_mul, hneg_pow k]
      simp only [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
      ring
    have h1' : (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (1 : ℤ)) *
          q ^ ((k * 5 + (1 : ℤ)) * (3 * (k * 5 + (1 : ℤ)) - 1) / 2)) =
        -q * phiC 25 q := by
      have hq25 : ‖q ^ 25‖ < 1 := norm_pow_lt_one_local hq (by decide)
      rw [phiC_def, ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq25, ← tsum_mul_left,
        ← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun k ↦ ?_
      change (-1 : ℂ) ^ (-k * 5 + (1 : ℤ)) *
          q ^ ((-k * 5 + (1 : ℤ)) * (3 * (-k * 5 + (1 : ℤ)) - 1) / 2) = _
      have hpent := pentagonal_five_mul_add_one (-k)
      rw [neg_neg] at hpent
      rw [show -k * 5 + (1 : ℤ) = 5 * (-k) + 1 by omega, hpent,
        zpow_add₀ hq0, zpow_one, neg_one_zpow_shift_parity,
        show (-1 : ℂ) ^ (1 : ℤ) = -1 by norm_num, hneg_pow k]
      simp only [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
      ring
    have h2' : (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (2 : ℤ)) *
          q ^ ((k * 5 + (2 : ℤ)) * (3 * (k * 5 + (2 : ℤ)) - 1) / 2)) =
        ∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 5) ^ (1 - 3 * k) := by
      rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun k ↦ ?_
      change (-1 : ℂ) ^ (-k * 5 + (2 : ℤ)) *
          q ^ ((-k * 5 + (2 : ℤ)) * (3 * (-k * 5 + (2 : ℤ)) - 1) / 2) = _
      rw [show -k * 5 + (2 : ℤ) = 5 * (-k) + 2 by omega, pentagonal_five_mul_add_two k,
        zpow_add₀ hq0, neg_one_zpow_shift_parity,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_mul, hneg_pow k]
      simp only [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
      ring
    have h3' : (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (3 : ℤ)) *
          q ^ ((k * 5 + (3 : ℤ)) * (3 * (k * 5 + (3 : ℤ)) - 1) / 2)) =
        -q ^ 2 * ∑' k : ℤ,
          (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 10) ^ (1 - 3 * k) := by
      rw [← tsum_mul_left, ← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun k ↦ ?_
      change (-1 : ℂ) ^ (-k * 5 + (3 : ℤ)) *
          q ^ ((-k * 5 + (3 : ℤ)) * (3 * (-k * 5 + (3 : ℤ)) - 1) / 2) = _
      rw [show -k * 5 + (3 : ℤ) = 5 * (-k) + 3 by omega, pentagonal_five_mul_add_three k,
        zpow_add₀ hq0, zpow_add₀ hq0, neg_one_zpow_shift_parity,
        show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num, hneg_pow k,
        show (q : ℂ) ^ (2 : ℤ) = q ^ 2 by norm_num]
      simp only [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
      ring
    have h4' : (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (4 : ℤ)) *
          q ^ ((k * 5 + (4 : ℤ)) * (3 * (k * 5 + (4 : ℤ)) - 1) / 2)) =
        -q ^ 2 * ∑' k : ℤ,
          (-1 : ℂ) ^ k * (q ^ 25) ^ (k * (3 * k - 1) / 2) * (q ^ 10) ^ (3 * k) := by
      rw [← tsum_mul_left, ← Equiv.tsum_eq ((Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ)))]
      refine tsum_congr fun k ↦ ?_
      change (-1 : ℂ) ^ ((-k - 1) * 5 + (4 : ℤ)) *
          q ^ (((-k - 1) * 5 + (4 : ℤ)) * (3 * ((-k - 1) * 5 + (4 : ℤ)) - 1) / 2) = _
      rw [show (-k - 1) * 5 + (4 : ℤ) = 5 * (-k - 1) + 4 by omega, pentagonal_five_mul_add_four k,
        zpow_add₀ hq0, zpow_add₀ hq0, neg_one_zpow_shift_parity,
        show (-1 : ℂ) ^ (4 : ℤ) = 1 by norm_num, one_mul,
        show (-1 : ℂ) ^ (-k - 1) = -(-1 : ℂ) ^ k by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num), hneg_pow k]; norm_num,
        show (q : ℂ) ^ (2 : ℤ) = q ^ 2 by norm_num]
      simp only [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
      ring
    have hq25 : ‖q ^ 25‖ < 1 := norm_pow_lt_one_local hq (by decide)
    have hq5_ne : q ^ 5 ≠ 0 := pow_ne_zero 5 hq0
    have hq10_ne : q ^ 10 ≠ 0 := pow_ne_zero 10 hq0
    have hQ5' := QCalculus.tsum_quintuple_product (x := q ^ 5) (q := q ^ 25) hq25 hq5_ne
    have hQ10' := QCalculus.tsum_quintuple_product (x := q ^ 10) (q := q ^ 25) hq25 hq10_ne
    have h02 : (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (0 : ℤ)) *
          q ^ ((k * 5 + (0 : ℤ)) * (3 * (k * 5 + (0 : ℤ)) - 1) / 2)) +
        (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (2 : ℤ)) *
          q ^ ((k * 5 + (2 : ℤ)) * (3 * (k * 5 + (2 : ℤ)) - 1) / 2)) =
        QCalculus.quintupleProduct (q ^ 5) (q ^ 25) := by
      have hsA := (QCalculus.summable_norm_quintuple_product_left hq25 hq5_ne).of_norm
      have hsB := (QCalculus.summable_norm_quintuple_product_inv_branch hq25 hq5_ne).of_norm
      rw [h0', h2', ← hsA.tsum_add hsB, ← hQ5']
      exact tsum_congr fun k ↦ (mul_add _ _ _).symm
    have h34 : (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (4 : ℤ)) *
          q ^ ((k * 5 + (4 : ℤ)) * (3 * (k * 5 + (4 : ℤ)) - 1) / 2)) +
        (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (3 : ℤ)) *
          q ^ ((k * 5 + (3 : ℤ)) * (3 * (k * 5 + (3 : ℤ)) - 1) / 2)) =
        -q ^ 2 * QCalculus.quintupleProduct (q ^ 10) (q ^ 25) := by
      have hsA := (QCalculus.summable_norm_quintuple_product_left hq25 hq10_ne).of_norm
      have hsB := (QCalculus.summable_norm_quintuple_product_inv_branch hq25 hq10_ne).of_norm
      rw [h4', h3', ← mul_add, ← hsA.tsum_add hsB, ← hQ10']
      congr 1
      exact tsum_congr fun k ↦ (mul_add _ _ _).symm
    rw [hphi1, hsplit, Fin.sum_univ_five]
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
      Nat.cast_ofNat]
    have hsum_reorder :
        (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (0 : ℤ)) *
            q ^ ((k * 5 + (0 : ℤ)) * (3 * (k * 5 + (0 : ℤ)) - 1) / 2)) +
          (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (1 : ℤ)) *
            q ^ ((k * 5 + (1 : ℤ)) * (3 * (k * 5 + (1 : ℤ)) - 1) / 2)) +
          (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (2 : ℤ)) *
            q ^ ((k * 5 + (2 : ℤ)) * (3 * (k * 5 + (2 : ℤ)) - 1) / 2)) +
          (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + ((3 : Fin 5) : ℤ)) *
            q ^ ((k * 5 + ((3 : Fin 5) : ℤ)) * (3 * (k * 5 + ((3 : Fin 5) : ℤ)) - 1) / 2)) +
          (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + ((4 : Fin 5) : ℤ)) *
            q ^ ((k * 5 + ((4 : Fin 5) : ℤ)) * (3 * (k * 5 + ((4 : Fin 5) : ℤ)) - 1) / 2)) =
        ((∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (0 : ℤ)) *
            q ^ ((k * 5 + (0 : ℤ)) * (3 * (k * 5 + (0 : ℤ)) - 1) / 2)) +
          (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (2 : ℤ)) *
            q ^ ((k * 5 + (2 : ℤ)) * (3 * (k * 5 + (2 : ℤ)) - 1) / 2))) +
          (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (1 : ℤ)) *
            q ^ ((k * 5 + (1 : ℤ)) * (3 * (k * 5 + (1 : ℤ)) - 1) / 2)) +
          ((∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (4 : ℤ)) *
            q ^ ((k * 5 + (4 : ℤ)) * (3 * (k * 5 + (4 : ℤ)) - 1) / 2)) +
          (∑' k : ℤ, (-1 : ℂ) ^ (k * 5 + (3 : ℤ)) *
            q ^ ((k * 5 + (3 : ℤ)) * (3 * (k * 5 + (3 : ℤ)) - 1) / 2))) := by
      have h3v : ((3 : Fin 5) : ℤ) = 3 := rfl
      have h4v : ((4 : Fin 5) : ℤ) = 4 := rfl
      rw [h3v, h4v]; ring
    rw [hsum_reorder, h02, h1', h34, quintupleProduct_q5_q25 hq hq0,
      quintupleProduct_q10_q25 hq hq0]
    ring

/-! ### Step B: Product over 5th roots of unity -/

private noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  rw [zeta5, ← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * Real.pi * Complex.I / 5) = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma zeta5_ne_one : zeta5 ≠ 1 := by
  intro h
  rw [zeta5, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hdiv : (1 / 5 : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ hpi
    linear_combination hn
  have him : (1 / 5 : ℝ) = (n : ℝ) := by
    have := congrArg Complex.re hdiv
    simpa using this
  have : (5 : ℝ) * (n : ℝ) = 1 := by linarith
  have hn5 : 5 * n = 1 := by exact_mod_cast this
  omega

private lemma zeta5_norm : ‖zeta5‖ = 1 := by
  rw [zeta5, show (2 * Real.pi * Complex.I / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma zeta5_cyclotomic : zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1 = 0 := by
  have hmul : (zeta5 - 1) * (zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1) = zeta5 ^ 5 - 1 := by
    ring
  rw [zeta5_pow_five, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

private lemma prod_root_one_sub_eq {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 = 0) (x : R) :
    (∏ k ∈ Finset.range 5, (1 - ω ^ k * x)) = 1 - x ^ 5 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero]
  linear_combination
    (-x + x ^ 5 + ω * x ^ 2 - ω * x ^ 5 + ω ^ 3 * x ^ 2 - ω ^ 3 * x ^ 3 -
      ω ^ 5 * x ^ 3 + ω ^ 5 * x ^ 5 + ω ^ 6 * x ^ 4 - ω ^ 6 * x ^ 5) * hω

private lemma prod_zeta5_one_sub_pow {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 = 0) (m : ℕ) (w : R) :
    (∏ k ∈ Finset.range 5, (1 - ω ^ (k * m) * w)) =
      if 5 ∣ m then (1 - w) ^ 5 else 1 - w ^ 5 := by
  have hω5 : ω ^ 5 = 1 := by linear_combination (ω - 1) * hω
  split_ifs with hm
  · obtain ⟨t, rfl⟩ := hm
    have h1 : ∀ k : ℕ, ω ^ (k * (5 * t)) = 1 := fun k ↦ by
      rw [show k * (5 * t) = 5 * (k * t) by ring, pow_mul, hω5, one_pow]
    simp [h1, Finset.prod_const, Finset.card_range]
  · have hpow : ∀ k : ℕ, ω ^ (k * m) = (ω ^ m) ^ k := fun k ↦ by rw [mul_comm, pow_mul]
    simp_rw [hpow]
    have hprim : (ω ^ m) ^ 4 + (ω ^ m) ^ 3 + (ω ^ m) ^ 2 + ω ^ m + 1 = 0 := by
      have hm5 : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      have hmod : ω ^ m = ω ^ (m % 5) := by
        conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, hω5, one_pow, one_mul]
      rw [hmod]
      rcases hm5 with h | h | h | h <;> rw [h]
      · simpa only [pow_one] using hω
      · linear_combination (1 - ω + ω ^ 2 - ω ^ 3 + ω ^ 4) * hω
      · linear_combination (1 - ω + ω ^ 3 - ω ^ 4 + ω ^ 5 - ω ^ 7 + ω ^ 8) * hω
      · linear_combination (1 - ω + ω ^ 4 - ω ^ 6 + ω ^ 8 - ω ^ 11 + ω ^ 12) * hω
    exact prod_root_one_sub_eq hprim w

private lemma qPochhammerInf_self_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  have hshift := TauCeti.tprod_one_sub_pow_mul_eq hq (1 : ℂ)
  simp only [mul_one] at hshift
  rw [TauCeti.qPochhammerInf_def]
  exact hshift.symm

private lemma prod_zeta5_phiC_aux {q : ℂ} (hq : ‖q‖ < 1) :
    (∏ k ∈ Finset.range 5, phiC 1 (zeta5 ^ k * q)) * phiC 25 q = phiC 5 q ^ 6 := by
  have hkq : ∀ k : ℕ, ‖zeta5 ^ k * q‖ < 1 := fun k ↦ by
    rw [norm_mul, norm_pow, zeta5_norm, one_pow, one_mul]; exact hq
  have hmult : ∀ k ∈ Finset.range 5,
      Multipliable fun n : ℕ ↦ 1 - (zeta5 ^ k * q) ^ (n + 1) := fun k _ ↦ by
    simpa [mul_one] using TauCeti.multipliable_one_sub_pow_mul (hkq k) (1 : ℂ)
  have hphi_prod : ∀ k ∈ Finset.range 5,
      phiC 1 (zeta5 ^ k * q) = ∏' n : ℕ, (1 - (zeta5 ^ k * q) ^ (n + 1)) := fun k _ ↦ by
    rw [phiC_def, pow_one, qPochhammerInf_self_eq_tprod (hkq k)]
  have hP : Multipliable fun n : ℕ ↦ ∏ k ∈ Finset.range 5, (1 - (zeta5 ^ k * q) ^ (n + 1)) :=
    (hasProd_prod fun k hk ↦ (hmult k hk).hasProd).multipliable
  have hterm : ∀ n : ℕ, ∀ r : Fin 5,
      (∏ k ∈ Finset.range 5, (1 - (zeta5 ^ k * q) ^ (n * 5 + (r : ℕ) + 1))) =
        if (r : ℕ) = 4 then (1 - (q ^ 5) ^ (n + 1)) ^ 5
        else 1 - (q ^ 5) ^ (n * 5 + (r : ℕ) + 1) := by
    intro n r
    have hpow : ∀ k : ℕ, (zeta5 ^ k * q) ^ (n * 5 + (r : ℕ) + 1) =
        zeta5 ^ (k * (n * 5 + (r : ℕ) + 1)) * q ^ (n * 5 + (r : ℕ) + 1) :=
      fun k ↦ by rw [mul_pow, ← pow_mul]
    simp_rw [hpow]
    rw [prod_zeta5_one_sub_pow zeta5_cyclotomic (n * 5 + (r : ℕ) + 1)
      (q ^ (n * 5 + (r : ℕ) + 1))]
    have hdvd : 5 ∣ (n * 5 + (r : ℕ) + 1) ↔ (r : ℕ) = 4 := by
      have hr : (r : ℕ) < 5 := r.isLt
      omega
    simp only [hdvd]
    split_ifs with hr4
    · rw [← pow_mul, show 5 * (n + 1) = n * 5 + (r : ℕ) + 1 by omega]
    · rw [← pow_mul, ← pow_mul, mul_comm 5 (n * 5 + (r : ℕ) + 1)]
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_local hq (by decide)
  have hq25 : ‖q ^ 25‖ < 1 := norm_pow_lt_one_local hq (by decide)
  have hm5 : Multipliable fun n : ℕ ↦ 1 - (q ^ 5) ^ (n + 1) := by
    simpa [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq5 (1 : ℂ)
  have hm25 : Multipliable fun n : ℕ ↦ 1 - (q ^ 25) ^ (n + 1) := by
    simpa [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq25 (1 : ℂ)
  have hm5_pow := hm5.hasProd.pow 5
  have hm25_has : HasProd (fun n : ℕ ↦ 1 - (q ^ 5) ^ (n * 5 + 4 + 1)) (phiC 25 q) := by
    rw [phiC_def, qPochhammerInf_self_eq_tprod hq25]
    refine hm25.hasProd.congr_fun fun n ↦ ?_
    rw [← pow_mul, ← pow_mul, show 5 * (n * 5 + 4 + 1) = 25 * (n + 1) by ring]
  have hP_block_has :
      HasProd
        (fun n : ℕ ↦ (∏ r : Fin 5, (1 - (q ^ 5) ^ (n * 5 + (r : ℕ) + 1))) *
          (1 - (q ^ 5) ^ (n + 1)) ^ 5)
        ((∏ k ∈ Finset.range 5, phiC 1 (zeta5 ^ k * q)) * phiC 25 q) := by
    have hP_tprod :
        (∏' b : ℕ, ∏ k ∈ Finset.range 5, (1 - (zeta5 ^ k * q) ^ (b + 1))) =
          ∏ k ∈ Finset.range 5, phiC 1 (zeta5 ^ k * q) := by
      rw [Multipliable.tprod_finsetProd hmult]
      exact Finset.prod_congr rfl fun k hk ↦ (hphi_prod k hk).symm
    have hP_eq_has :
        HasProd
          (fun n : ℕ ↦ ∏ r : Fin 5,
            (if (r : ℕ) = 4 then (1 - (q ^ 5) ^ (n + 1)) ^ 5
             else 1 - (q ^ 5) ^ (n * 5 + (r : ℕ) + 1)))
          (∏ k ∈ Finset.range 5, phiC 1 (zeta5 ^ k * q)) := by
      have hhas := (hP.hasProd.prod_fin_mul_add_nat 5).congr_fun fun n ↦ by
        refine Finset.prod_congr rfl fun r _ ↦ (hterm n r).symm
      rwa [hP_tprod] at hhas
    refine (hP_eq_has.mul hm25_has).congr_fun fun n ↦ ?_
    simp only [Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    simp only [h3, h4]
    norm_num
    ring
  have hphi5_pow_has :
      HasProd
        (fun n : ℕ ↦ (∏ r : Fin 5, (1 - (q ^ 5) ^ (n * 5 + (r : ℕ) + 1))) *
          (1 - (q ^ 5) ^ (n + 1)) ^ 5)
        (phiC 5 q ^ 6) := by
    have hphi5 : phiC 5 q = ∏' n : ℕ, (1 - (q ^ 5) ^ (n + 1)) := by
      rw [phiC_def, qPochhammerInf_self_eq_tprod hq5]
    rw [show phiC 5 q ^ 6 = phiC 5 q * phiC 5 q ^ 5 by ring, hphi5]
    exact (hm5.hasProd.prod_fin_mul_add_nat 5).mul hm5_pow
  exact hP_block_has.unique hphi5_pow_has

private lemma prod_zeta5_quad_eq {R : Type*} [CommRing R] {ω a b q : R}
    (hω : ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 = 0) (hab : a * b = 1) :
    (∏ k ∈ Finset.range 5, (a - ω ^ k * q - ω ^ (2 * k) * q ^ 2 * b)) =
      a ^ 5 - 11 * q ^ 5 - q ^ 10 * b ^ 5 := by
  have hω5 : ω ^ 5 = 1 := by linear_combination (ω - 1) * hω
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_zero,
    pow_one]
  let c1 : R := ω + ω ^ 4
  let c2 : R := ω ^ 2 + ω ^ 3
  let A : R := a ^ 2 + q ^ 2 + q ^ 4 * b ^ 2
  let B : R := q ^ 3 * b - a * q
  let C : R := -(a * q ^ 2 * b)
  have h14 : (a - ω * q - ω ^ (2 * 1) * q ^ 2 * b) *
      (a - ω ^ 4 * q - ω ^ (2 * 4) * q ^ 2 * b) = A + B * c1 + C * c2 := by
    dsimp only [A, B, C, c1, c2]
    linear_combination
      (q ^ 2 + b ^ 2 * q ^ 4 + ω * b * q ^ 3 - ω ^ 3 * a * b * q ^ 2 +
        ω ^ 4 * b * q ^ 3 + ω ^ 5 * b ^ 2 * q ^ 4) * hω5
  have h23 : (a - ω ^ 2 * q - ω ^ (2 * 2) * q ^ 2 * b) *
      (a - ω ^ 3 * q - ω ^ (2 * 3) * q ^ 2 * b) = A + B * c2 + C * c1 := by
    dsimp only [A, B, C, c1, c2]
    linear_combination
      (q ^ 2 + b ^ 2 * q ^ 4 - ω * a * b * q ^ 2 + ω ^ 2 * b * q ^ 3 +
        ω ^ 3 * b * q ^ 3 + ω ^ 5 * b ^ 2 * q ^ 4) * hω5
  have hc_sum : c1 + c2 = -1 := by
    dsimp only [c1, c2]; linear_combination hω
  have hc_prod : c1 * c2 = -1 := by
    dsimp only [c1, c2]; linear_combination (1 - ω + ω ^ 3) * hω
  have hsym : (A + B * c1 + C * c2) * (A + B * c2 + C * c1) =
      A ^ 2 - A * (B + C) + 3 * (B * C) - (B ^ 2 + C ^ 2) := by
    have hsq : c1 ^ 2 + c2 ^ 2 = 3 := by
      linear_combination (c1 + c2 - 1) * hc_sum - 2 * hc_prod
    linear_combination (A * B + A * C) * hc_sum +
      (B ^ 2 + C ^ 2) * hc_prod + (B * C) * hsq
  calc
    (a - q - q ^ 2 * b) * (a - ω * q - ω ^ (2 * 1) * q ^ 2 * b) *
          (a - ω ^ 2 * q - ω ^ (2 * 2) * q ^ 2 * b) *
          (a - ω ^ 3 * q - ω ^ (2 * 3) * q ^ 2 * b) *
          (a - ω ^ 4 * q - ω ^ (2 * 4) * q ^ 2 * b)
        = (a - q - q ^ 2 * b) *
            ((a - ω * q - ω ^ (2 * 1) * q ^ 2 * b) *
              (a - ω ^ 4 * q - ω ^ (2 * 4) * q ^ 2 * b)) *
            ((a - ω ^ 2 * q - ω ^ (2 * 2) * q ^ 2 * b) *
              (a - ω ^ 3 * q - ω ^ (2 * 3) * q ^ 2 * b)) := by ring
    _ = (a - q - q ^ 2 * b) * ((A + B * c1 + C * c2) * (A + B * c2 + C * c1)) := by
          rw [h14, h23]; ring
    _ = (a - q - q ^ 2 * b) * (A ^ 2 - A * (B + C) + 3 * (B * C) - (B ^ 2 + C ^ 2)) := by
          rw [hsym]
    _ = a ^ 5 - 11 * q ^ 5 - q ^ 10 * b ^ 5 := by
          dsimp only [A, B, C]
          linear_combination -(5 * q ^ 5 * (a * b + 2)) * hab

/-- Analytic power-6 identity
`(φ_5(q) / φ_{25}(q))^6 = R(q^5)^{-5} - 11 q^5 - q^{10} R(q^5)^5`
on the open unit disk (cleared-denominator form). -/
theorem phiC_five_pow_six {q : ℂ} (hq : ‖q‖ < 1) :
    phiC 5 q ^ 6 =
      phiC 25 q ^ 6 *
        ((rogersRC (q ^ 5))⁻¹ ^ 5 - 11 * q ^ 5 - q ^ 10 * (rogersRC (q ^ 5)) ^ 5) := by
  have hprod_phi := prod_zeta5_phiC_aux hq
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_local hq (by decide)
  have hRne : rogersRC (q ^ 5) ≠ 0 := rogersRC_ne_zero hq5
  have hprod_rhs :
      (∏ k ∈ Finset.range 5, phiC 1 (zeta5 ^ k * q)) =
        phiC 25 q ^ 5 *
          ((rogersRC (q ^ 5))⁻¹ ^ 5 - 11 * q ^ 5 - q ^ 10 * (rogersRC (q ^ 5)) ^ 5) := by
    have hfac : ∀ k ∈ Finset.range 5,
        phiC 1 (zeta5 ^ k * q) =
          phiC 25 q * ((rogersRC (q ^ 5))⁻¹ - zeta5 ^ k * q -
            zeta5 ^ (2 * k) * q ^ 2 * rogersRC (q ^ 5)) := fun k _ ↦ by
      have hkq : ‖zeta5 ^ k * q‖ < 1 := by
        rw [norm_mul, norm_pow, zeta5_norm, one_pow, one_mul]; exact hq
      have hz5k : (zeta5 ^ k * q) ^ 5 = q ^ 5 := by
        rw [mul_pow, ← pow_mul, mul_comm k 5, pow_mul, zeta5_pow_five, one_pow, one_mul]
      have hz25k : (zeta5 ^ k * q) ^ 25 = q ^ 25 := by
        rw [show (25 : ℕ) = 5 * 5 by decide, pow_mul, hz5k, ← pow_mul]
      have hphi25 : phiC 25 (zeta5 ^ k * q) = phiC 25 q := by
        simp only [phiC_def, hz25k]
      rw [phiC_five_dissection hkq, hphi25, hz5k, mul_pow, ← pow_mul, mul_comm k 2]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_zeta5_quad_eq zeta5_cyclotomic (inv_mul_cancel₀ hRne)]
  calc
    phiC 5 q ^ 6 = (∏ k ∈ Finset.range 5, phiC 1 (zeta5 ^ k * q)) * phiC 25 q := hprod_phi.symm
    _ = phiC 25 q ^ 5 *
          ((rogersRC (q ^ 5))⁻¹ ^ 5 - 11 * q ^ 5 - q ^ 10 * (rogersRC (q ^ 5)) ^ 5) *
          phiC 25 q := by rw [hprod_rhs]
    _ = phiC 25 q ^ 6 *
          ((rogersRC (q ^ 5))⁻¹ ^ 5 - 11 * q ^ 5 - q ^ 10 * (rogersRC (q ^ 5)) ^ 5) := by ring

/-! ### Step C: Analytic 5-dissection of `1/\varphi(q)` and 10-dissection of `1/\varphi_2(q)` -/

private lemma dissectFactor_poly_identity {R : Type*} [CommRing R] {a b q : R}
    (hab : a * b = 1) :
    (a - q - q ^ 2 * b) *
        (a ^ 4 + q * a ^ 3 + 2 * q ^ 2 * a ^ 2 + 3 * q ^ 3 * a + 5 * q ^ 4 -
          3 * q ^ 5 * b + 2 * q ^ 6 * b ^ 2 - q ^ 7 * b ^ 3 + q ^ 8 * b ^ 4) =
      a ^ 5 - 11 * q ^ 5 - q ^ 10 * b ^ 5 := by
  linear_combination
    (-a ^ 3 * q ^ 2 - a ^ 2 * q ^ 3 - 2 * a * q ^ 4 - 6 * q ^ 5 + 2 * q ^ 6 * b -
      q ^ 7 * b ^ 2 + q ^ 8 * b ^ 3) * hab

/-- Analytic 5-dissection of `1 / \varphi(q)` on the open unit disk:
`\varphi_5(q)^6 = \varphi(q) \varphi_{25}(q)^5 (R(q^5)^{-4} + \cdots + q^8 R(q^5)^4)`. -/
theorem inv_phiC_five_dissection {q : ℂ} (hq : ‖q‖ < 1) :
    phiC 5 q ^ 6 =
      phiC 1 q * phiC 25 q ^ 5 *
        ((rogersRC (q ^ 5))⁻¹ ^ 4 + q * (rogersRC (q ^ 5))⁻¹ ^ 3 +
          2 * q ^ 2 * (rogersRC (q ^ 5))⁻¹ ^ 2 + 3 * q ^ 3 * (rogersRC (q ^ 5))⁻¹ +
          5 * q ^ 4 - 3 * q ^ 5 * rogersRC (q ^ 5) + 2 * q ^ 6 * (rogersRC (q ^ 5)) ^ 2 -
          q ^ 7 * (rogersRC (q ^ 5)) ^ 3 + q ^ 8 * (rogersRC (q ^ 5)) ^ 4) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_local hq (by decide)
  have hRne : rogersRC (q ^ 5) ≠ 0 := rogersRC_ne_zero hq5
  rw [phiC_five_pow_six hq, phiC_five_dissection hq,
    ← dissectFactor_poly_identity (inv_mul_cancel₀ hRne)]
  ring

/-- Analytic 10-dissection of `1 / \varphi_2(q)` on the open unit disk:
`\varphi_{10}(q)^6 = \varphi_2(q) \varphi_{50}(q)^5 (R(q^{10})^{-4} + \cdots + q^{16} R(q^{10})^4)`.
-/
theorem inv_phiC_two_ten_dissection {q : ℂ} (hq : ‖q‖ < 1) :
    phiC 10 q ^ 6 =
      phiC 2 q * phiC 50 q ^ 5 *
        ((rogersRC (q ^ 10))⁻¹ ^ 4 + q ^ 2 * (rogersRC (q ^ 10))⁻¹ ^ 3 +
          2 * q ^ 4 * (rogersRC (q ^ 10))⁻¹ ^ 2 + 3 * q ^ 6 * (rogersRC (q ^ 10))⁻¹ +
          5 * q ^ 8 - 3 * q ^ 10 * rogersRC (q ^ 10) + 2 * q ^ 12 * (rogersRC (q ^ 10)) ^ 2 -
          q ^ 14 * (rogersRC (q ^ 10)) ^ 3 + q ^ 16 * (rogersRC (q ^ 10)) ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_local hq (by decide)
  have h := inv_phiC_five_dissection hq2
  have hp5 : phiC 5 (q ^ 2) = phiC 10 q := by
    simp only [phiC_def, ← pow_mul]
  have hp1 : phiC 1 (q ^ 2) = phiC 2 q := by
    simp only [phiC_def, pow_one]
  have hp25 : phiC 25 (q ^ 2) = phiC 50 q := by
    simp only [phiC_def, ← pow_mul]
  have hq5 : (q ^ 2) ^ 5 = q ^ 10 := by ring
  rw [hp5, hp1, hp25, hq5] at h
  simpa only [← pow_mul] using h

/-! ### Step D: Transfer to formal power series `ℤ⟦X⟧` -/

private noncomputable def numer5 : ℤ⟦X⟧ := qPochSeries 1 5 25 * qPochSeries 1 20 25

private noncomputable def denom5 : ℤ⟦X⟧ := qPochSeries 1 10 25 * qPochSeries 1 15 25

private noncomputable def numer5C (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (q ^ 5) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 20) (q ^ 25)

private noncomputable def denom5C (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (q ^ 10) (q ^ 25) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 25)

private lemma numer5C_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : numer5C q ≠ 0 :=
  mul_ne_zero
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1

private lemma denom5C_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : denom5C q ≠ 0 :=
  mul_ne_zero
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1
    (qPochInf_ne_zero_pow_local hq (by decide) (by decide)).1

private lemma rogersRC_q5_eq (q : ℂ) :
    rogersRC (q ^ 5) = numer5C q / denom5C q := by
  rw [rogersRC_def, numer5C, denom5C]
  simp only [← pow_mul]

private lemma rogersR5_mul_denom5 : rogersR5 * denom5 = numer5 := by
  have h := congrArg (PowerSeries.expand 5 (by decide)) rogersR_mul_denom
  rw [map_mul, ← rogersR5_def, map_mul, map_mul,
    qPochSeries_expand 1 2 (by decide) (by decide),
    qPochSeries_expand 1 3 (by decide) (by decide),
    qPochSeries_expand 1 1 (by decide) (by decide),
    qPochSeries_expand 1 4 (by decide) (by decide)] at h
  norm_num at h
  exact h

private lemma rogersR5Inv_mul_numer5 : rogersR5Inv * numer5 = denom5 := by
  have h := congrArg (PowerSeries.expand 5 (by decide)) rogersRInv_mul_denom
  rw [map_mul, ← rogersR5Inv_def, map_mul, map_mul,
    qPochSeries_expand 1 1 (by decide) (by decide),
    qPochSeries_expand 1 4 (by decide) (by decide),
    qPochSeries_expand 1 2 (by decide) (by decide),
    qPochSeries_expand 1 3 (by decide) (by decide)] at h
  norm_num at h
  exact h

private lemma isUnit_numer5 : IsUnit numer5 :=
  (isUnit_qPochSeries 1 (by decide) (by decide)).mul (isUnit_qPochSeries 1 (by decide) (by decide))

private lemma isUnit_denom5 : IsUnit denom5 :=
  (isUnit_qPochSeries 1 (by decide) (by decide)).mul (isUnit_qPochSeries 1 (by decide) (by decide))

private lemma summable_norm_numer5 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(numer5.coeff n : ℂ) * q ^ n‖ :=
  summable_norm_mul_series
    (summable_norm_qPochSeries 1 5 (by decide) hq)
    (summable_norm_qPochSeries 1 20 (by decide) hq)

private lemma summable_norm_denom5 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(denom5.coeff n : ℂ) * q ^ n‖ :=
  summable_norm_mul_series
    (summable_norm_qPochSeries 1 10 (by decide) hq)
    (summable_norm_qPochSeries 1 15 (by decide) hq)

private lemma hasSum_numer5 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (numer5.coeff n : ℂ) * q ^ n) (numer5C q) := by
  simpa [numer5, numer5C] using hasSum_mul_series
    (summable_norm_qPochSeries 1 5 (by decide) hq)
    (summable_norm_qPochSeries 1 20 (by decide) hq)
    (hasSum_qPochSeries 1 5 (by decide) hq)
    (hasSum_qPochSeries 1 20 (by decide) hq)

private lemma hasSum_denom5 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (denom5.coeff n : ℂ) * q ^ n) (denom5C q) := by
  simpa [denom5, denom5C] using hasSum_mul_series
    (summable_norm_qPochSeries 1 10 (by decide) hq)
    (summable_norm_qPochSeries 1 15 (by decide) hq)
    (hasSum_qPochSeries 1 10 (by decide) hq)
    (hasSum_qPochSeries 1 15 (by decide) hq)

private lemma summable_norm_pow_series {F : ℤ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖) (k : ℕ) :
    Summable fun n : ℕ ↦ ‖((F ^ k).coeff n : ℂ) * q ^ n‖ := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [PowerSeries.coeff_one, hn0]
  | succ k ih =>
    rw [pow_succ]
    exact summable_norm_mul_series ih hF

private lemma hasSum_pow_series {F : ℤ⟦X⟧} {q a : ℂ}
    (hFn : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖)
    (hF : HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * q ^ n) a) (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((F ^ k).coeff n : ℂ) * q ^ n) (a ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have hfun : (fun n : ℕ ↦ (((1 : ℤ⟦X⟧).coeff n : ℂ) * q ^ n)) =
        fun n ↦ if n = 0 then (1 : ℂ) else 0 := by
      funext n; rw [PowerSeries.coeff_one]; split_ifs <;> simp [*]
    rw [hfun]; exact hasSum_ite_eq 0 (1 : ℂ)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact hasSum_mul_series (summable_norm_pow_series hFn k) hFn ih hF

private lemma summable_norm_X_pow_mul {F : ℤ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖) (k : ℕ) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.X ^ k * F).coeff n : ℂ) * q ^ n‖ := by
  have hX : Summable fun n : ℕ ↦ ‖(((PowerSeries.X : ℤ⟦X⟧) ^ k).coeff n : ℂ) * q ^ n‖ := by
    refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
    have hnk : n ≠ k := by simpa using hn
    simp [PowerSeries.coeff_X_pow, hnk]
  exact summable_norm_mul_series hX hF

private lemma hasSum_X_pow_mul {F : ℤ⟦X⟧} {q a : ℂ}
    (hFn : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖)
    (hF : HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * q ^ n) a) (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.X ^ k * F).coeff n : ℂ) * q ^ n) (q ^ k * a) := by
  have hXn : Summable fun n : ℕ ↦ ‖(((PowerSeries.X : ℤ⟦X⟧) ^ k).coeff n : ℂ) * q ^ n‖ := by
    refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
    have hnk : n ≠ k := by simpa using hn
    simp [PowerSeries.coeff_X_pow, hnk]
  have hX : HasSum (fun n : ℕ ↦ (((PowerSeries.X : ℤ⟦X⟧) ^ k).coeff n : ℂ) * q ^ n) (q ^ k) := by
    have hfun : (fun n : ℕ ↦ (((PowerSeries.X : ℤ⟦X⟧) ^ k).coeff n : ℂ) * q ^ n) =
        fun n ↦ if n = k then q ^ k else 0 := by
      funext n; rw [PowerSeries.coeff_X_pow]; split_ifs <;> simp [*]
    rw [hfun]; exact hasSum_ite_eq k (q ^ k)
  exact hasSum_mul_series hXn hFn hX hF

private lemma summable_norm_int_smul_series (c : ℤ) {F : ℤ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.C c * F).coeff n : ℂ) * q ^ n‖ := by
  refine (hF.mul_left ‖(c : ℂ)‖).congr fun n ↦ ?_
  simp only [PowerSeries.coeff_C_mul, Int.cast_mul, mul_assoc, norm_mul]

private lemma hasSum_int_smul_series (c : ℤ) {F : ℤ⟦X⟧} {q a : ℂ}
    (hF : HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * q ^ n) a) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.C c * F).coeff n : ℂ) * q ^ n) ((c : ℂ) * a) := by
  have h := hF.mul_left (c : ℂ)
  refine h.congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_C_mul, Int.cast_mul, mul_assoc]

private lemma summable_norm_sub_series {F G : ℤ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖)
    (hG : Summable fun n : ℕ ↦ ‖(G.coeff n : ℂ) * q ^ n‖) :
    Summable fun n : ℕ ↦ ‖((F - G).coeff n : ℂ) * q ^ n‖ := by
  refine (hF.add hG).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [map_sub, Int.cast_sub, sub_mul]
  exact norm_sub_le _ _

private lemma hasSum_sub_series {F G : ℤ⟦X⟧} {q a b : ℂ}
    (hF : HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * q ^ n) a)
    (hG : HasSum (fun n : ℕ ↦ (G.coeff n : ℂ) * q ^ n) b) :
    HasSum (fun n : ℕ ↦ ((F - G).coeff n : ℂ) * q ^ n) (a - b) := by
  refine (hF.sub hG).congr_fun fun n ↦ ?_
  rw [map_sub, Int.cast_sub, sub_mul]

/-- Ramanujan's formal 5-dissection of `\varphi(q)` in `ℤ⟦X⟧`:
`\varphi(q) = \varphi_{25}(q) (R(q^5)^{-1} - q - q^2 R(q^5))`. -/
theorem phiSeries_five_dissection :
    phiSeries 1 = phiSeries 25 * (rogersR5Inv - PowerSeries.X - PowerSeries.X ^ 2 * rogersR5) := by
  have hd : IsUnit (numer5 * denom5) := isUnit_numer5.mul isUnit_denom5
  apply mul_right_cancel₀ hd.ne_zero
  let RHS : ℤ⟦X⟧ := phiSeries 25 *
    (denom5 * denom5 - PowerSeries.X * numer5 * denom5 - PowerSeries.X ^ 2 * numer5 * numer5)
  have hRHS_eq : phiSeries 25 * (rogersR5Inv - PowerSeries.X - PowerSeries.X ^ 2 * rogersR5) *
      (numer5 * denom5) = RHS := by
    calc
      phiSeries 25 * (rogersR5Inv - PowerSeries.X - PowerSeries.X ^ 2 * rogersR5) *
          (numer5 * denom5)
          = phiSeries 25 *
              ((rogersR5Inv * numer5) * denom5 - PowerSeries.X * numer5 * denom5 -
                PowerSeries.X ^ 2 * numer5 * (rogersR5 * denom5)) := by ring
      _ = RHS := by rw [rogersR5Inv_mul_numer5, rogersR5_mul_denom5]
  rw [hRHS_eq]
  refine eq_of_hasSum_eq_on_ball
    (f := fun q ↦ phiC 1 q * (numer5C q * denom5C q))
    (g := fun q ↦ phiC 25 q *
      (denom5C q * denom5C q - q * (numer5C q * denom5C q) - q ^ 2 * (numer5C q * numer5C q)))
    zero_lt_one ?_ ?_ ?_
  · intro q hq
    exact hasSum_mul_series (summable_norm_phiSeries (by decide) hq)
      (summable_norm_mul_series (summable_norm_numer5 hq) (summable_norm_denom5 hq))
      (hasSum_phiSeries (by decide) hq)
      (hasSum_mul_series (summable_norm_numer5 hq) (summable_norm_denom5 hq)
        (hasSum_numer5 hq) (hasSum_denom5 hq))
  · intro q hq
    have sn := summable_norm_numer5 hq
    have sd := summable_norm_denom5 hq
    have sdd := summable_norm_mul_series sd sd
    have snd := summable_norm_mul_series sn sd
    have sXnd := summable_norm_X_pow_mul snd 1
    have snn := summable_norm_mul_series sn sn
    have sX2nn := summable_norm_X_pow_mul snn 2
    have hdd := hasSum_mul_series sd sd (hasSum_denom5 hq) (hasSum_denom5 hq)
    have hnd := hasSum_mul_series sn sd (hasSum_numer5 hq) (hasSum_denom5 hq)
    have hXnd : HasSum (fun n : ℕ ↦ ((PowerSeries.X * numer5 * denom5).coeff n : ℂ) * q ^ n)
        (q * (numer5C q * denom5C q)) := by
      simpa only [pow_one, mul_assoc] using hasSum_X_pow_mul snd hnd 1
    have hnn := hasSum_mul_series sn sn (hasSum_numer5 hq) (hasSum_numer5 hq)
    have hX2nn : HasSum
        (fun n : ℕ ↦ ((PowerSeries.X ^ 2 * numer5 * numer5).coeff n : ℂ) * q ^ n)
        (q ^ 2 * (numer5C q * numer5C q)) := by
      simpa only [mul_assoc] using hasSum_X_pow_mul snn hnn 2
    have sXnd' : Summable fun n : ℕ ↦
        ‖((PowerSeries.X * numer5 * denom5).coeff n : ℂ) * q ^ n‖ := by
      simpa only [pow_one, mul_assoc] using sXnd
    have sX2nn' : Summable fun n : ℕ ↦
        ‖((PowerSeries.X ^ 2 * numer5 * numer5).coeff n : ℂ) * q ^ n‖ := by
      simpa only [mul_assoc] using sX2nn
    exact hasSum_mul_series (summable_norm_phiSeries (by decide) hq)
      (summable_norm_sub_series (summable_norm_sub_series sdd sXnd') sX2nn')
      (hasSum_phiSeries (by decide) hq)
      (hasSum_sub_series (hasSum_sub_series hdd hXnd) hX2nn)
  · intro q hq
    have h := phiC_five_dissection hq
    rw [rogersRC_q5_eq q, inv_div] at h
    have hnn := numer5C_ne_zero hq
    have hdn := denom5C_ne_zero hq
    rw [h]
    field_simp [hnn, hdn]

/-- Formal power-6 identity in `ℤ⟦X⟧`:
`\varphi_5^6 = \varphi_{25}^6 (R(q^5)^{-5} - 11 q^5 - q^{10} R(q^5)^5)`. -/
theorem phiSeries_five_pow_six :
    phiSeries 5 ^ 6 =
      phiSeries 25 ^ 6 *
        (rogersR5Inv ^ 5 - 11 * PowerSeries.X ^ 5 - PowerSeries.X ^ 10 * rogersR5 ^ 5) := by
  have hd : IsUnit (numer5 ^ 5 * denom5 ^ 5) :=
    (isUnit_numer5.pow 5).mul (isUnit_denom5.pow 5)
  apply mul_right_cancel₀ hd.ne_zero
  let RHS : ℤ⟦X⟧ := phiSeries 25 ^ 6 *
    (denom5 ^ 5 * denom5 ^ 5 -
      PowerSeries.C 11 * PowerSeries.X ^ 5 * numer5 ^ 5 * denom5 ^ 5 -
      PowerSeries.X ^ 10 * numer5 ^ 5 * numer5 ^ 5)
  have hRHS_eq : phiSeries 25 ^ 6 *
      (rogersR5Inv ^ 5 - 11 * PowerSeries.X ^ 5 - PowerSeries.X ^ 10 * rogersR5 ^ 5) *
      (numer5 ^ 5 * denom5 ^ 5) = RHS := by
    have h11 : (11 : ℤ⟦X⟧) = PowerSeries.C 11 := by simp
    calc
      phiSeries 25 ^ 6 *
          (rogersR5Inv ^ 5 - 11 * PowerSeries.X ^ 5 - PowerSeries.X ^ 10 * rogersR5 ^ 5) *
          (numer5 ^ 5 * denom5 ^ 5)
          = phiSeries 25 ^ 6 *
              ((rogersR5Inv * numer5) ^ 5 * denom5 ^ 5 -
                PowerSeries.C 11 * PowerSeries.X ^ 5 * numer5 ^ 5 * denom5 ^ 5 -
                PowerSeries.X ^ 10 * numer5 ^ 5 * (rogersR5 * denom5) ^ 5) := by
              rw [h11]; ring
      _ = RHS := by rw [rogersR5Inv_mul_numer5, rogersR5_mul_denom5]
  rw [hRHS_eq]
  refine eq_of_hasSum_eq_on_ball
    (f := fun q ↦ phiC 5 q ^ 6 * (numer5C q ^ 5 * denom5C q ^ 5))
    (g := fun q ↦ phiC 25 q ^ 6 *
      (denom5C q ^ 5 * denom5C q ^ 5 -
        (11 : ℂ) * (q ^ 5 * (numer5C q ^ 5 * denom5C q ^ 5)) -
        q ^ 10 * (numer5C q ^ 5 * numer5C q ^ 5)))
    zero_lt_one ?_ ?_ ?_
  · intro q hq
    exact hasSum_mul_series
      (summable_norm_pow_series (summable_norm_phiSeries (by decide) hq) 6)
      (summable_norm_mul_series
        (summable_norm_pow_series (summable_norm_numer5 hq) 5)
        (summable_norm_pow_series (summable_norm_denom5 hq) 5))
      (hasSum_pow_series (summable_norm_phiSeries (by decide) hq)
        (hasSum_phiSeries (by decide) hq) 6)
      (hasSum_mul_series
        (summable_norm_pow_series (summable_norm_numer5 hq) 5)
        (summable_norm_pow_series (summable_norm_denom5 hq) 5)
        (hasSum_pow_series (summable_norm_numer5 hq) (hasSum_numer5 hq) 5)
        (hasSum_pow_series (summable_norm_denom5 hq) (hasSum_denom5 hq) 5))
  · intro q hq
    have sn5 := summable_norm_pow_series (summable_norm_numer5 hq) 5
    have sd5 := summable_norm_pow_series (summable_norm_denom5 hq) 5
    have hn5 := hasSum_pow_series (summable_norm_numer5 hq) (hasSum_numer5 hq) 5
    have hd5 := hasSum_pow_series (summable_norm_denom5 hq) (hasSum_denom5 hq) 5
    have sdd := summable_norm_mul_series sd5 sd5
    have snd := summable_norm_mul_series sn5 sd5
    have sX5nd := summable_norm_int_smul_series 11 (summable_norm_X_pow_mul snd 5)
    have snn := summable_norm_mul_series sn5 sn5
    have sX10nn := summable_norm_X_pow_mul snn 10
    have hdd := hasSum_mul_series sd5 sd5 hd5 hd5
    have hnd := hasSum_mul_series sn5 sd5 hn5 hd5
    have hX5nd : HasSum
        (fun n : ℕ ↦
          ((PowerSeries.C 11 * PowerSeries.X ^ 5 * numer5 ^ 5 * denom5 ^ 5).coeff n : ℂ) *
            q ^ n)
        ((11 : ℂ) * (q ^ 5 * (numer5C q ^ 5 * denom5C q ^ 5))) := by
      have htmp := hasSum_int_smul_series 11 (hasSum_X_pow_mul snd hnd 5)
      simpa only [mul_assoc, Int.cast_ofNat] using htmp
    have hnn := hasSum_mul_series sn5 sn5 hn5 hn5
    have hX10nn : HasSum
        (fun n : ℕ ↦ ((PowerSeries.X ^ 10 * numer5 ^ 5 * numer5 ^ 5).coeff n : ℂ) * q ^ n)
        (q ^ 10 * (numer5C q ^ 5 * numer5C q ^ 5)) := by
      simpa only [mul_assoc] using hasSum_X_pow_mul snn hnn 10
    have sX5nd' : Summable fun n : ℕ ↦
        ‖((PowerSeries.C 11 * PowerSeries.X ^ 5 * numer5 ^ 5 * denom5 ^ 5).coeff n : ℂ) *
          q ^ n‖ := by
      simpa only [mul_assoc] using sX5nd
    have sX10nn' : Summable fun n : ℕ ↦
        ‖((PowerSeries.X ^ 10 * numer5 ^ 5 * numer5 ^ 5).coeff n : ℂ) * q ^ n‖ := by
      simpa only [mul_assoc] using sX10nn
    exact hasSum_mul_series
      (summable_norm_pow_series (summable_norm_phiSeries (by decide) hq) 6)
      (summable_norm_sub_series (summable_norm_sub_series sdd sX5nd') sX10nn')
      (hasSum_pow_series (summable_norm_phiSeries (by decide) hq)
        (hasSum_phiSeries (by decide) hq) 6)
      (hasSum_sub_series (hasSum_sub_series hdd hX5nd) hX10nn)
  · intro q hq
    have h := phiC_five_pow_six hq
    rw [rogersRC_q5_eq q, inv_div] at h
    have hnn := numer5C_ne_zero hq
    have hdn := denom5C_ne_zero hq
    rw [h]
    field_simp [hnn, hdn]

/-- Formal 5-dissection of `1 / \varphi(q)` in `ℤ⟦X⟧`:
`\varphi_5^6 = \varphi_1 \varphi_{25}^5 invPhiDissectFactor`. -/
theorem phiSeries_one_five_dissection_inv :
    phiSeries 5 ^ 6 = phiSeries 1 * phiSeries 25 ^ 5 * invPhiDissectFactor := by
  rw [phiSeries_five_pow_six, phiSeries_five_dissection, invPhiDissectFactor_def]
  have hpol := dissectFactor_poly_identity (q := (PowerSeries.X : ℤ⟦X⟧)) rogersR5Inv_mul_rogersR5
  calc
    phiSeries 25 ^ 6 *
        (rogersR5Inv ^ 5 - 11 * PowerSeries.X ^ 5 - PowerSeries.X ^ 10 * rogersR5 ^ 5)
        = phiSeries 25 ^ 6 *
            ((rogersR5Inv - PowerSeries.X - PowerSeries.X ^ 2 * rogersR5) *
              (rogersR5Inv ^ 4 + PowerSeries.X * rogersR5Inv ^ 3 +
                2 * PowerSeries.X ^ 2 * rogersR5Inv ^ 2 +
                3 * PowerSeries.X ^ 3 * rogersR5Inv +
                5 * PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 * rogersR5 +
                2 * PowerSeries.X ^ 6 * rogersR5 ^ 2 -
                PowerSeries.X ^ 7 * rogersR5 ^ 3 +
                PowerSeries.X ^ 8 * rogersR5 ^ 4)) := by
          rw [← hpol]
    _ = phiSeries 25 * (rogersR5Inv - PowerSeries.X - PowerSeries.X ^ 2 * rogersR5) *
          phiSeries 25 ^ 5 *
          (rogersR5Inv ^ 4 + PowerSeries.X * rogersR5Inv ^ 3 +
            2 * PowerSeries.X ^ 2 * rogersR5Inv ^ 2 + 3 * PowerSeries.X ^ 3 * rogersR5Inv +
            5 * PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 * rogersR5 +
            2 * PowerSeries.X ^ 6 * rogersR5 ^ 2 - PowerSeries.X ^ 7 * rogersR5 ^ 3 +
            PowerSeries.X ^ 8 * rogersR5 ^ 4) := by ring

/-- Formal 10-dissection of `1 / \varphi_2(q)` in `ℤ⟦X⟧`:
`\varphi_{10}^6 = \varphi_2 \varphi_{50}^5 invPhi2DissectFactor`. -/
theorem phiSeries_two_ten_dissection_inv :
    phiSeries 10 ^ 6 = phiSeries 2 * phiSeries 50 ^ 5 * invPhi2DissectFactor := by
  have h := congrArg (PowerSeries.expand 2 (by decide)) phiSeries_one_five_dissection_inv
  simp only [map_mul, map_pow, expand_two_invPhiDissectFactor] at h
  rw [phiSeries_expand (m := 5) (k := 2) (by decide) (by decide),
    phiSeries_expand (m := 1) (k := 2) (by decide) (by decide),
    phiSeries_expand (m := 25) (k := 2) (by decide) (by decide)] at h
  rw [show (2 * 5 : ℕ) = 10 by decide, show (2 * 1 : ℕ) = 2 by decide,
    show (2 * 25 : ℕ) = 50 by decide] at h
  exact h

/-- Cleared-denominator 10-dissection generating-function identity for `p_5(n)` in `ℤ⟦X⟧`:
`p5Series * \varphi_{10}^9 = u_1^\dagger u_2 u_3 u_4^\dagger * invPhi2DissectFactor *
\varphi_{50}^5`. -/
theorem p5Series_mul_phi10_pow_nine :
    p5Series * phiSeries 10 ^ 9 =
      uDagSeries 1 * uSeries 2 * uSeries 3 * uDagSeries 4 *
        invPhi2DissectFactor * phiSeries 50 ^ 5 := by
  apply mul_right_cancel₀ (isUnit_phiSeries (m := 2) (by decide)).ne_zero
  calc
    p5Series * phiSeries 10 ^ 9 * phiSeries 2
        = (p5Series * phiSeries 2) * phiSeries 10 ^ 9 := by ring
    _ = (seriesY * phiSeries 10) * phiSeries 10 ^ 9 := by rw [p5Series_mul_phi2]
    _ = (seriesY * phiSeries 10 ^ 4) * phiSeries 10 ^ 6 := by ring
    _ = (uDagSeries 1 * uSeries 2 * uSeries 3 * uDagSeries 4) *
          (phiSeries 2 * phiSeries 50 ^ 5 * invPhi2DissectFactor) := by
          rw [seriesY_mul_phi10_pow_four, phiSeries_two_ten_dissection_inv]
    _ = uDagSeries 1 * uSeries 2 * uSeries 3 * uDagSeries 4 *
          invPhi2DissectFactor * phiSeries 50 ^ 5 * phiSeries 2 := by ring

/-- Cleared-denominator 10-dissection generating-function identity for `p_5^\dagger(n)` in
`ℤ⟦X⟧`:
`p5DagSeries * \varphi_{10}^9 = u_1 u_2^\dagger u_3^\dagger u_4 * invPhi2DissectFactor *
\varphi_{50}^5`. -/
theorem p5DagSeries_mul_phi10_pow_nine :
    p5DagSeries * phiSeries 10 ^ 9 =
      uSeries 1 * uDagSeries 2 * uDagSeries 3 * uSeries 4 *
        invPhi2DissectFactor * phiSeries 50 ^ 5 := by
  apply mul_right_cancel₀ (isUnit_phiSeries (m := 2) (by decide)).ne_zero
  calc
    p5DagSeries * phiSeries 10 ^ 9 * phiSeries 2
        = (p5DagSeries * phiSeries 2) * phiSeries 10 ^ 9 := by ring
    _ = (seriesX * phiSeries 10) * phiSeries 10 ^ 9 := by rw [p5DagSeries_mul_phi2]
    _ = (seriesX * phiSeries 10 ^ 4) * phiSeries 10 ^ 6 := by ring
    _ = (uSeries 1 * uDagSeries 2 * uDagSeries 3 * uSeries 4) *
          (phiSeries 2 * phiSeries 50 ^ 5 * invPhi2DissectFactor) := by
          rw [seriesX_mul_phi10_pow_four, phiSeries_two_ten_dissection_inv]
    _ = uSeries 1 * uDagSeries 2 * uDagSeries 3 * uSeries 4 *
          invPhi2DissectFactor * phiSeries 50 ^ 5 * phiSeries 2 := by ring

end Papers.arxiv_2401_07956
