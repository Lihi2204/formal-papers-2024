module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.AnalyticSigma
public import Papers.arxiv_2409_00406.DualQRTBiHamiltonian
public import TauCeti.Analysis.SpecialFunctions.Elliptic.WeierstrassZeta

import Papers.arxiv_2409_00406.LaurentProperty
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Analytic Somos-5 Initial Value Problem and Volterra–Weierstrass Zeta Identities

Complete formalization under standard Lean axioms of the Volterra–Weierstrass zeta identity
(`\label{zetaexpress}`, `S5shadows.tex:631–640`), the Somos-5 invariant evaluation
`somos5InvariantJ_analyticSomos5Seq`, and the initial value problem inverse of Theorem 3.1
(`\label{SomosSolutionTheorem}`, `S5shadows.tex:376–446`) of Harrow and Hone, *Casting more
light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `weierstrassZeta_add_sub_eq`, `weierstrassZeta_two_mul_sub`: Frobenius–Stickelberger addition
  and duplication identities for `PeriodPair.weierstrassZeta`.
* `volterraSub_analyticSomos5Seq_eq_sigma`, `volterraSub_analyticSomos5Seq_eq_weierstrassZeta`:
  the sigma-ratio and telescopic Weierstrass zeta expressions for the
  Volterra ratios `w_n`.
* `somos5InvariantJ_analyticSomos5Seq`: evaluation `J = 6 \wp(\kappa)^2 - g_2 / 2` along
  `analyticSomos5Seq`.
* `exists_analyticSomos5Seq_of_isSomos5`, `exists_analyticSomos5Seq_baseSomos5Seq`: complete IVP
  inverse of Theorem 3.1 for any non-vanishing complex Somos-5
  sequence with generic elliptic discriminant, instantiated unconditionally on `baseSomos5Seq`.

## Source correspondence

* `S5shadows.tex` `\label{SomosSolutionTheorem}`,
  `\label{zetaexpress}`.

## Formalization Notes

* In `S5shadows.tex:398` (`\label{g23}`, `arXiv:2409.00406v1`), the formula for `g_2` is printed
  as `g_2 = 12 \tilde{\lambda} - 2 J`, omitting the square on `\tilde{\lambda}`; the exact
  relation proved in `exists_analyticSomos5Seq_of_isSomos5` is `g_2 = 12 \tilde{\lambda}^2 - 2 J`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_00406

open Complex Filter PeriodPair Topology

/-! ### 1. Frobenius–Stickelberger zeta identity and Volterra ratios -/

private lemma weierstrassZeta_add_add_sub_eq (L : PeriodPair) {a b : ℂ}
    (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab_p : a + b ∉ L.lattice) (hab_m : a - b ∉ L.lattice) :
    ℘[L] a ≠ ℘[L] b ∧
      L.weierstrassZeta (a + b) + L.weierstrassZeta (a - b) - 2 * L.weierstrassZeta a =
        ℘'[L] a / (℘[L] a - ℘[L] b) := by
  have hσa : L.weierstrassSigma a ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff a).mp ha
  have hσb : L.weierstrassSigma b ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff b).mp hb
  have hσp : L.weierstrassSigma (a + b) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hab_p
  have hσm : L.weierstrassSigma (a - b) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hab_m
  have hdiff_eq := L.weierstrassP_sub_eq_weierstrassSigma ha hb
  have hp_ne : ℘[L] a - ℘[L] b ≠ 0 := by
    rw [hdiff_eq]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hσp hσm))
      (mul_ne_zero (pow_ne_zero 2 hσa) (pow_ne_zero 2 hσb))
  refine ⟨sub_ne_zero.mp hp_ne, ?_⟩
  let g : ℂ → ℂ := fun u ↦
    -(L.weierstrassSigma (u + b) * L.weierstrassSigma (u - b)) /
      (L.weierstrassSigma u ^ 2 * L.weierstrassSigma b ^ 2)
  have hev : g =ᶠ[𝓝 a] fun u ↦ ℘[L] u - ℘[L] b := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds ha] with u hu
    exact (L.weierstrassP_sub_eq_weierstrassSigma hu hb).symm
  have hd_lhs : HasDerivAt (fun u ↦ ℘[L] u - ℘[L] b) (℘'[L] a) a :=
    (L.hasDerivAt_weierstrassP ha).sub_const (℘[L] b)
  have hd_p : HasDerivAt (fun u ↦ L.weierstrassSigma (u + b))
      (L.weierstrassZeta (a + b) * L.weierstrassSigma (a + b)) a :=
    (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hab_p).comp_add_const a b
  have hd_m : HasDerivAt (fun u ↦ L.weierstrassSigma (u - b))
      (L.weierstrassZeta (a - b) * L.weierstrassSigma (a - b)) a := by
    simpa [sub_eq_add_neg] using
      (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hab_m).comp_add_const a (-b)
  have hd_sq : HasDerivAt (fun u ↦ L.weierstrassSigma u ^ 2 * L.weierstrassSigma b ^ 2)
      (2 * L.weierstrassSigma a ^ (2 - 1) * (L.weierstrassZeta a * L.weierstrassSigma a) *
        L.weierstrassSigma b ^ 2) a :=
    ((L.hasDerivAt_weierstrassSigma_of_notMem_lattice ha).pow 2).mul_const
      (L.weierstrassSigma b ^ 2)
  have hd_rhs : HasDerivAt g _ a := ((hd_p.mul hd_m).neg).div hd_sq
    (mul_ne_zero (pow_ne_zero 2 hσa) (pow_ne_zero 2 hσb))
  have heq := (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs
  simp only [Pi.neg_apply, Pi.mul_apply] at heq
  rw [heq, hdiff_eq]
  field_simp [hσa, hσb, hσp, hσm]
  ring

/-- Frobenius–Stickelberger addition identity for `PeriodPair.weierstrassZeta`. -/
theorem weierstrassZeta_add_sub_eq (L : PeriodPair) {a b : ℂ}
    (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab_p : a + b ∉ L.lattice) (hab_m : a - b ∉ L.lattice) :
    L.weierstrassZeta (a + b) - L.weierstrassZeta a - L.weierstrassZeta b =
      (℘'[L] a - ℘'[L] b) / (2 * (℘[L] a - ℘[L] b)) := by
  have hba_m : b - a ∉ L.lattice := fun h ↦ hab_m (by simpa using L.lattice.neg_mem h)
  obtain ⟨hp_ne, h1⟩ := weierstrassZeta_add_add_sub_eq L ha hb hab_p hab_m
  obtain ⟨_, h2⟩ := weierstrassZeta_add_add_sub_eq L hb ha (add_comm a b ▸ hab_p) hba_m
  rw [add_comm b a, show b - a = -(a - b) by ring, L.weierstrassZeta_neg] at h2
  have hne : ℘[L] a - ℘[L] b ≠ 0 := sub_ne_zero.mpr hp_ne
  have hne' : ℘[L] b - ℘[L] a ≠ 0 := sub_ne_zero.mpr hp_ne.symm
  field_simp [hne, hne'] at h1 h2 ⊢
  linear_combination h1 - h2

/-- Duplication identity `\zeta_L(2\kappa) - 2 \zeta_L(\kappa) =
\wp''_L(\kappa) / (2 \wp'_L(\kappa))`. -/
theorem weierstrassZeta_two_mul_sub (L : PeriodPair) {κ : ℂ} (h2κ : 2 * κ ∉ L.lattice) :
    L.weierstrassZeta (2 * κ) - 2 * L.weierstrassZeta κ =
      (6 * (℘[L] κ) ^ 2 - L.g₂ / 2) / (2 * ℘'[L] κ) := by
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  have hσ2κ : L.weierstrassSigma (2 * κ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2κ
  let g : ℂ → ℂ := fun u ↦ -L.weierstrassSigma (2 * u) / L.weierstrassSigma u ^ 4
  have hev : g =ᶠ[𝓝 κ] ℘'[L] := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hκ] with u hu
    exact (L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hu).symm
  have hd2 : HasDerivAt (fun u ↦ L.weierstrassSigma (2 * u))
      ((L.weierstrassZeta (2 * κ) * L.weierstrassSigma (2 * κ)) * (2 * 1)) κ :=
    (L.hasDerivAt_weierstrassSigma_of_notMem_lattice h2κ).comp κ
      ((hasDerivAt_id κ).const_mul (2 : ℂ))
  have hd4 : HasDerivAt (fun u ↦ L.weierstrassSigma u ^ 4)
      (4 * L.weierstrassSigma κ ^ (4 - 1) * (L.weierstrassZeta κ * L.weierstrassSigma κ)) κ :=
    (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hκ).pow 4
  have hd_rhs : HasDerivAt g _ κ := hd2.neg.div hd4 (pow_ne_zero 4 hσκ)
  have heq := ((L.hasDerivAt_derivWeierstrassP hκ).congr_of_eventuallyEq hev).unique hd_rhs
  simp only [Pi.neg_apply] at heq
  have hp' := L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hκ
  rw [heq, hp']
  field_simp [hσκ, hσ2κ]
  ring

/-- **First equality of `\label{zetaexpress}` (`S5shadows.tex:633`)**: for non-zero parameters
`Aplus, Aminus, Bminus`, the Volterra ratio `volterraSub (analyticSomos5Seq ...) n` cancels all
scaling constants `(A_±, B_±, μ)` to give the pure Weierstrass sigma ratio. -/
theorem volterraSub_analyticSomos5Seq_eq_sigma (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (n : ℤ)
    (hz₀ : (n : ℂ) * κ + z₀ ∉ L.lattice)
    (hz₁ : ((n + 1 : ℤ) : ℂ) * κ + z₀ ∉ L.lattice) :
    volterraSub (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) n =
      L.weierstrassSigma (((n - 1 : ℤ) : ℂ) * κ + z₀) *
        L.weierstrassSigma (((n + 2 : ℤ) : ℂ) * κ + z₀) /
        (L.weierstrassSigma κ ^ 4 *
          L.weierstrassSigma ((n : ℂ) * κ + z₀) *
          L.weierstrassSigma (((n + 1 : ℤ) : ℂ) * κ + z₀)) := by
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  have hs0 : L.weierstrassSigma ((n : ℂ) * κ + z₀) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hz₀
  have hs1 : L.weierstrassSigma (((n + 1 : ℤ) : ℂ) * κ + z₀) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hz₁
  rw [volterraSub_apply, Ring.inverse_eq_inv, ← div_eq_mul_inv]
  simp only [analyticSomos5Seq_apply]
  set s4 : ℂ := L.weierstrassSigma κ ^ 4
  have hs4 : s4 ≠ 0 := pow_ne_zero 4 hσκ
  set μ : ℂ := -s4⁻¹
  have hμ : μ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hs4)
  have hμ2 : μ ^ (2 : ℤ) = (s4 ^ 2)⁻¹ := by
    dsimp [μ]
    rw [zpow_ofNat, neg_sq, inv_pow]
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : m + m = 2 * m := by ring
    rw [hm2] at hs0 hs1 ⊢
    obtain ⟨em1, dm1⟩ := ediv_emod_two_odd (m - 1)
    obtain ⟨e0, d0⟩ := ediv_emod_two_even m
    obtain ⟨e1, d1⟩ := ediv_emod_two_odd m
    obtain ⟨e2, d2⟩ := ediv_emod_two_even (m + 1)
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by ring, show 2 * m + 2 = 2 * (m + 1) by ring,
      em1, dm1, e0, d0, e1, d1, e2, d2]
    simp only [↓reduceIte, one_ne_zero]
    have hBp : (s4 * Bminus) ^ (m + 1) = (s4 * Bminus) ^ m * (s4 * Bminus) :=
      zpow_add_one₀ (mul_ne_zero hs4 hBm) m
    have hBm' : Bminus ^ m = Bminus ^ (m - 1) * Bminus := by simpa using zpow_add_one₀ hBm (m - 1)
    have hμ_exp : μ ^ ((m + 1) ^ 2) * μ ^ ((m - 1) ^ 2) =
        μ ^ (m ^ 2) * μ ^ (m ^ 2) * (s4 ^ 2)⁻¹ := by
      rw [← zpow_add₀ hμ, ← zpow_add₀ hμ, ← hμ2, ← zpow_add₀ hμ]; congr 1; ring
    have hs4_inv : s4 * (s4 ^ 2)⁻¹ = s4⁻¹ := by field_simp [hs4]
    rw [hBp, hBm']
    have hnum : (Aplus * ((s4 * Bminus) ^ m * (s4 * Bminus)) * μ ^ ((m + 1) ^ 2) *
          L.weierstrassSigma (((2 * (m + 1) : ℤ) : ℂ) * κ + z₀)) *
        (Aminus * Bminus ^ (m - 1) * μ ^ ((m - 1) ^ 2) *
          L.weierstrassSigma (((2 * (m - 1) + 1 : ℤ) : ℂ) * κ + z₀)) =
        (Aplus * Aminus * (s4 * Bminus) ^ m * (Bminus ^ (m - 1) * Bminus) *
          (μ ^ (m ^ 2) * μ ^ (m ^ 2)) * s4⁻¹) *
        (L.weierstrassSigma (((2 * (m - 1) + 1 : ℤ) : ℂ) * κ + z₀) *
          L.weierstrassSigma (((2 * (m + 1) : ℤ) : ℂ) * κ + z₀)) := by
      linear_combination Aplus * Aminus * (s4 * Bminus) ^ m * (Bminus ^ (m - 1) * Bminus) *
        (L.weierstrassSigma (((2 * (m - 1) + 1 : ℤ) : ℂ) * κ + z₀) *
          L.weierstrassSigma (((2 * (m + 1) : ℤ) : ℂ) * κ + z₀)) *
        (s4 * hμ_exp + μ ^ (m ^ 2) * μ ^ (m ^ 2) * hs4_inv)
    rw [hnum]
    have hbm_ne : Bminus ^ (m - 1) ≠ 0 := zpow_ne_zero _ hBm
    have hbp_ne : (s4 * Bminus) ^ m ≠ 0 := zpow_ne_zero _ (mul_ne_zero hs4 hBm)
    have hμm_ne : μ ^ (m ^ 2) ≠ 0 := zpow_ne_zero _ hμ
    field_simp [hAp, hAm, hBm, hs4, hs0, hs1, hbm_ne, hbp_ne, hμm_ne]
  · obtain ⟨em1, dm1⟩ := ediv_emod_two_even m
    obtain ⟨e0, d0⟩ := ediv_emod_two_odd m
    obtain ⟨e1, d1⟩ := ediv_emod_two_even (m + 1)
    obtain ⟨e2, d2⟩ := ediv_emod_two_odd (m + 1)
    rw [show 2 * m + 1 - 1 = 2 * m by ring, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, em1, dm1, e0, d0, e1, d1, e2, d2]
    simp only [↓reduceIte, one_ne_zero]
    rw [zpow_add_one₀ (mul_ne_zero hs4 hBm) m, zpow_add_one₀ hBm m]
    have hbm_ne : Bminus ^ m ≠ 0 := zpow_ne_zero _ hBm
    have hbp_ne : (s4 * Bminus) ^ m ≠ 0 := zpow_ne_zero _ (mul_ne_zero hs4 hBm)
    have hμm_ne : μ ^ (m ^ 2) ≠ 0 := zpow_ne_zero _ hμ
    have hμm1_ne : μ ^ ((m + 1) ^ 2) ≠ 0 := zpow_ne_zero _ hμ
    have hs1' : L.weierstrassSigma (((2 * (m + 1) : ℤ) : ℂ) * κ + z₀) ≠ 0 := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]; exact hs1
    field_simp [hAp, hAm, hBm, hs4, hs0, hs1', hbm_ne, hbp_ne, hμm_ne, hμm1_ne]

/-- Core elliptic identity expressing the sigma ratio in `\label{zetaexpress}` both rationally in
`(℘(z), ℘'(z), ℘(κ), ℘'(κ))` and telescopically in `PeriodPair.weierstrassZeta`. -/
private lemma sigma_volterra_ratio_eq_rational_and_zeta (L : PeriodPair) {z κ : ℂ}
    (h2κ : 2 * κ ∉ L.lattice)
    (hzm1 : z - κ ∉ L.lattice) (hz : z ∉ L.lattice) (hzp1 : z + κ ∉ L.lattice) :
    let tla := ℘[L] κ
    let tmu := ℘'[L] κ
    let J := 6 * tla ^ 2 - L.g₂ / 2
    ℘[L] z ≠ tla ∧
      L.weierstrassSigma (z - κ) * L.weierstrassSigma (z + 2 * κ) /
          (L.weierstrassSigma κ ^ 4 * L.weierstrassSigma z * L.weierstrassSigma (z + κ)) =
        J / 2 + tmu * (tmu - ℘'[L] z) / (2 * (℘[L] z - tla)) ∧
      L.weierstrassSigma (z - κ) * L.weierstrassSigma (z + 2 * κ) /
          (L.weierstrassSigma κ ^ 4 * L.weierstrassSigma z * L.weierstrassSigma (z + κ)) =
        (L.weierstrassSigma (2 * κ) / L.weierstrassSigma κ ^ 4) *
          (L.weierstrassZeta (z + κ) - L.weierstrassZeta z +
            (L.weierstrassZeta κ - L.weierstrassZeta (2 * κ))) := by
  intro tla tmu J
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσp1 : L.weierstrassSigma (z + κ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hzp1
  obtain ⟨hp_ne, _⟩ := weierstrassZeta_add_add_sub_eq L hz hκ hzp1 hzm1
  obtain ⟨htmu, _, _⟩ := weierstrassP_two_mul_and_deriv L h2κ
  have hp1 := L.weierstrassP_sub_eq_weierstrassSigma hz hκ
  have hp2 := L.weierstrassP_sub_eq_weierstrassSigma hzp1 hκ
  rw [show z + κ + κ = z + 2 * κ by ring, add_sub_cancel_right] at hp2
  have hprod : L.weierstrassSigma (z - κ) * L.weierstrassSigma (z + 2 * κ) /
        (L.weierstrassSigma κ ^ 4 * L.weierstrassSigma z * L.weierstrassSigma (z + κ)) =
      (℘[L] (z + κ) - ℘[L] κ) * (℘[L] z - ℘[L] κ) := by
    rw [hp1, hp2]; field_simp [hσκ, hσz, hσp1]
  have hne : ℘[L] z - ℘[L] κ ≠ 0 := sub_ne_zero.mpr hp_ne
  have hcz := weierstrassG3_eq_weierstrassP L hz
  have hcκ := weierstrassG3_eq_weierstrassP L hκ
  have hrat : (℘[L] (z + κ) - ℘[L] κ) * (℘[L] z - ℘[L] κ) =
      (6 * (℘[L] κ) ^ 2 - L.g₂ / 2) / 2 +
        ℘'[L] κ * (℘'[L] κ - ℘'[L] z) / (2 * (℘[L] z - ℘[L] κ)) := by
    rw [L.weierstrassP_add hz hκ hp_ne]; field_simp [hne]; linear_combination 4 * (hcz - hcκ)
  have hfs := weierstrassZeta_add_sub_eq L hz hκ hzp1 hzm1
  have hdup := weierstrassZeta_two_mul_sub L h2κ
  have hC : L.weierstrassSigma (2 * κ) / L.weierstrassSigma κ ^ 4 = -℘'[L] κ := by
    rw [L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hκ]; ring
  dsimp only [tla, tmu, J] at htmu ⊢
  refine ⟨hp_ne, hprod.trans hrat, (hprod.trans hrat).trans ?_⟩
  rw [hC, show L.weierstrassZeta (z + κ) - L.weierstrassZeta z +
      (L.weierstrassZeta κ - L.weierstrassZeta (2 * κ)) =
    (L.weierstrassZeta (z + κ) - L.weierstrassZeta z - L.weierstrassZeta κ) -
      (L.weierstrassZeta (2 * κ) - 2 * L.weierstrassZeta κ) by ring, hfs, hdup]
  field_simp [hne, htmu]; ring

/-- **Second equality of `\label{zetaexpress}` (`S5shadows.tex:633–636`)**: telescopic Weierstrass
zeta representation of `volterraSub (analyticSomos5Seq ...) n`. -/
theorem volterraSub_analyticSomos5Seq_eq_weierstrassZeta (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (n : ℤ)
    (hzm1 : ((n - 1 : ℤ) : ℂ) * κ + z₀ ∉ L.lattice)
    (hz₀ : (n : ℂ) * κ + z₀ ∉ L.lattice)
    (hz₁ : ((n + 1 : ℤ) : ℂ) * κ + z₀ ∉ L.lattice) :
    volterraSub (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) n =
      (L.weierstrassSigma (2 * κ) / L.weierstrassSigma κ ^ 4) *
        (L.weierstrassZeta (z₀ + ((n + 1 : ℤ) : ℂ) * κ) -
          L.weierstrassZeta (z₀ + (n : ℂ) * κ) +
          (L.weierstrassZeta κ - L.weierstrassZeta (2 * κ))) := by
  rw [volterraSub_analyticSomos5Seq_eq_sigma L hAp hAm hBm h2κ n hz₀ hz₁]
  set z := z₀ + (n : ℂ) * κ
  have ha1 : ((n - 1 : ℤ) : ℂ) * κ + z₀ = z - κ := by dsimp [z]; push_cast; ring
  have ha2 : ((n + 2 : ℤ) : ℂ) * κ + z₀ = z + 2 * κ := by dsimp [z]; push_cast; ring
  have ha0 : (n : ℂ) * κ + z₀ = z := by dsimp [z]; ring
  have hap1 : ((n + 1 : ℤ) : ℂ) * κ + z₀ = z + κ := by dsimp [z]; push_cast; ring
  have hap1' : z₀ + ((n + 1 : ℤ) : ℂ) * κ = z + κ := by dsimp [z]; push_cast; ring
  rw [ha1, ha2, ha0, hap1, hap1']
  exact (sigma_volterra_ratio_eq_rational_and_zeta L h2κ
    (ha1 ▸ hzm1) (ha0 ▸ hz₀) (hap1 ▸ hz₁)).2.2

/-- Value of the Somos-5 invariant `somos5InvariantJ` on `analyticSomos5Seq`: at any window `n`
whose five entries are non-zero, `J = 6 * (℘[L] κ) ^ 2 - L.g₂ / 2`. -/
theorem somos5InvariantJ_analyticSomos5Seq (L : PeriodPair)
    {Aplus Aminus Bminus κ z₀ : ℂ} (hAp : Aplus ≠ 0) (hAm : Aminus ≠ 0) (hBm : Bminus ≠ 0)
    (h2κ : 2 * κ ∉ L.lattice) (n : ℤ)
    (hw : ∀ j : Fin 5, ((n + j : ℤ) : ℂ) * κ + z₀ ∉ L.lattice) :
    somos5InvariantJ (sigmaAlpha L κ) (sigmaBeta L κ)
      (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) n =
      6 * (℘[L] κ) ^ 2 - L.g₂ / 2 := by
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  set x := analyticSomos5Seq L Aplus Aminus Bminus κ z₀
  have hx_ne : ∀ j : Fin 5, x (n + j) ≠ 0 := fun j ↦ by
    dsimp [x]; rw [analyticSomos5Seq_apply]
    have hA : (if (n + j) % 2 = 0 then Aplus else Aminus) ≠ 0 := by split_ifs <;> assumption
    have hB' : (if (n + j) % 2 = 0 then L.weierstrassSigma κ ^ 4 * Bminus else Bminus) ≠ 0 := by
      split_ifs <;> [exact mul_ne_zero (pow_ne_zero 4 hσκ) hBm; exact hBm]
    have hμ : -(L.weierstrassSigma κ ^ 4)⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 4 hσκ))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA (zpow_ne_zero _ hB')) (zpow_ne_zero _ hμ))
      (mt (L.weierstrassSigma_eq_zero_iff _).mp (hw j))
  have hl1 : ((n + 1 : ℤ) : ℂ) * κ + z₀ ∉ L.lattice := hw 1
  have hl2 : ((n + 2 : ℤ) : ℂ) * κ + z₀ ∉ L.lattice := hw 2
  have hl3 : ((n + 3 : ℤ) : ℂ) * κ + z₀ ∉ L.lattice := hw 3
  set z := ((n + 2 : ℤ) : ℂ) * κ + z₀
  have hzm1 : z - κ ∉ L.lattice := by
    rwa [show z - κ = ((n + 1 : ℤ) : ℂ) * κ + z₀ by dsimp [z]; push_cast; ring]
  have hzp1 : z + κ ∉ L.lattice := by
    rwa [show z + κ = ((n + 3 : ℤ) : ℂ) * κ + z₀ by dsimp [z]; push_cast; ring]
  have hx0 : x n ≠ 0 := by simpa using hx_ne 0
  have hx1 : x (n + 1) ≠ 0 := hx_ne 1
  have hx2 : x (n + 2) ≠ 0 := hx_ne 2
  have hx3 : x (n + 3) ≠ 0 := hx_ne 3
  have hx4 : x (n + 4) ≠ 0 := hx_ne 4
  set w₁ := volterraSub x (n + 1)
  set w₂ := volterraSub x (n + 2)
  have hw₁_ne : w₁ ≠ 0 := by
    dsimp [w₁]; rw [volterraSub_apply, Ring.inverse_eq_inv, show n + 1 + 2 = n + 3 by ring,
      show n + 1 - 1 = n by ring, show n + 1 + 1 = n + 2 by ring]
    exact mul_ne_zero (mul_ne_zero hx3 hx0) (inv_ne_zero (mul_ne_zero hx2 hx1))
  have hw₂_ne : w₂ ≠ 0 := by
    dsimp [w₂]; rw [volterraSub_apply, Ring.inverse_eq_inv, show n + 2 + 2 = n + 4 by ring,
      show n + 2 - 1 = n + 1 by ring, show n + 2 + 1 = n + 3 by ring]
    exact mul_ne_zero (mul_ne_zero hx4 hx1) (inv_ne_zero (mul_ne_zero hx3 hx2))
  have hw₂_eq : w₂ = (6 * (℘[L] κ) ^ 2 - L.g₂ / 2) / 2 +
      ℘'[L] κ * (℘'[L] κ - ℘'[L] z) / (2 * (℘[L] z - ℘[L] κ)) := by
    dsimp [w₂, x]
    rw [volterraSub_analyticSomos5Seq_eq_sigma L hAp hAm hBm h2κ (n + 2) hl2
      (by rw [show n + 2 + 1 = n + 3 by ring]; exact hl3),
      show ((n + 2 - 1 : ℤ) : ℂ) * κ + z₀ = z - κ by dsimp [z]; push_cast; ring,
      show ((n + 2 + 2 : ℤ) : ℂ) * κ + z₀ = z + 2 * κ by dsimp [z]; push_cast; ring,
      show ((n + 2 + 1 : ℤ) : ℂ) * κ + z₀ = z + κ by dsimp [z]; push_cast; ring]
    exact (sigma_volterra_ratio_eq_rational_and_zeta L h2κ hzm1 hl2 hzp1).2.1
  have hneg2κ : 2 * (-κ) ∉ L.lattice := fun h ↦ h2κ (by simpa using L.lattice.neg_mem h)
  have hw₁_eq : w₁ = (6 * (℘[L] κ) ^ 2 - L.g₂ / 2) / 2 +
      ℘'[L] κ * (℘'[L] κ + ℘'[L] z) / (2 * (℘[L] z - ℘[L] κ)) := by
    dsimp [w₁, x]
    rw [volterraSub_analyticSomos5Seq_eq_sigma L hAp hAm hBm h2κ (n + 1) hl1
      (by rw [show n + 1 + 1 = n + 2 by ring]; exact hl2),
      show ((n + 1 - 1 : ℤ) : ℂ) * κ + z₀ = z + 2 * (-κ) by dsimp [z]; push_cast; ring,
      show ((n + 1 + 2 : ℤ) : ℂ) * κ + z₀ = z - (-κ) by dsimp [z]; push_cast; ring,
      show ((n + 1 : ℤ) : ℂ) * κ + z₀ = z + (-κ) by dsimp [z]; push_cast; ring,
      show ((n + 1 + 1 : ℤ) : ℂ) * κ + z₀ = z by dsimp [z]; push_cast; ring]
    have hrat_neg := (sigma_volterra_ratio_eq_rational_and_zeta L hneg2κ
      (by simpa [sub_neg_eq_add] using hzp1) hl2 (by simpa [← sub_eq_add_neg] using hzm1)).2.1
    rw [L.weierstrassP_neg, L.derivWeierstrassP_neg, L.weierstrassSigma_neg] at hrat_neg
    calc L.weierstrassSigma (z + 2 * (-κ)) * L.weierstrassSigma (z - (-κ)) /
          (L.weierstrassSigma κ ^ 4 * L.weierstrassSigma (z + (-κ)) * L.weierstrassSigma z)
        = L.weierstrassSigma (z - (-κ)) * L.weierstrassSigma (z + 2 * (-κ)) /
          ((-L.weierstrassSigma κ) ^ 4 * L.weierstrassSigma z *
            L.weierstrassSigma (z + (-κ))) := by ring
      _ = _ := by rw [hrat_neg]; ring
  have hJ_qrt : somos5InvariantJ (sigmaAlpha L κ) (sigmaBeta L κ) x n =
      qrtInvariantJ (sigmaAlpha L κ) (sigmaBeta L κ) (w₁, w₂) := by
    rw [somos5InvariantJ_def, qrtInvariantJ_apply, invariantJNum_def, fiveProd_def]
    dsimp [w₁, w₂]
    simp only [volterraSub_apply, Ring.inverse_eq_inv,
      show n + 1 + 2 = n + 3 by ring, show n + 1 - 1 = n by ring,
      show n + 1 + 1 = n + 2 by ring, show n + 2 + 2 = n + 4 by ring,
      show n + 2 - 1 = n + 1 by ring, show n + 2 + 1 = n + 3 by ring]
    field_simp [hx0, hx1, hx2, hx3, hx4]
  rw [hJ_qrt, qrtInvariantJ_apply, Ring.inverse_eq_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  dsimp only
  obtain ⟨hp_ne, _, _⟩ := sigma_volterra_ratio_eq_rational_and_zeta L h2κ hzm1 hl2 hzp1
  set tla := ℘[L] κ; set tmu := ℘'[L] κ; set J := 6 * tla ^ 2 - L.g₂ / 2; set d := ℘[L] z - tla
  have hd : d ≠ 0 := sub_ne_zero.mpr hp_ne
  have hcz := weierstrassG3_eq_weierstrassP L hl2
  have hcκ := weierstrassG3_eq_weierstrassP L hκ
  have hα := sigmaAlpha_eq_weierstrassP L h2κ
  have hβ := sigmaBeta_add_sigmaAlpha_mul_eq_pow_four L h2κ
  dsimp only at hα hβ
  have hw₁' : 2 * d * w₁ = J * d + tmu ^ 2 + tmu * ℘'[L] z := by
    rw [hw₁_eq]; dsimp [tla, tmu, J, d] at hd ⊢; field_simp [hd]; ring
  have hw₂' : 2 * d * w₂ = J * d + tmu ^ 2 - tmu * ℘'[L] z := by
    rw [hw₂_eq]; dsimp [tla, tmu, J, d] at hd ⊢; field_simp [hd]; ring
  have hsum' : d * (w₁ + w₂ - J) = tmu ^ 2 := by linear_combination (hw₁' + hw₂') / 2
  have hprod : w₁ * w₂ = -sigmaAlpha L κ - tmu ^ 2 * d := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hd))
    have hmul : (2 * d) * w₁ * ((2 * d) * w₂) =
        (J * d + tmu ^ 2 + tmu * ℘'[L] z) * (J * d + tmu ^ 2 - tmu * ℘'[L] z) := by rw [hw₁', hw₂']
    dsimp [tla, tmu, J, d] at hmul hα ⊢
    linear_combination hmul - (℘'[L] κ) ^ 2 * (hcz - hcκ) + 4 * (℘[L] z - ℘[L] κ) ^ 2 * hα
  have hbiquad : (J - w₁ - w₂) * (w₁ * w₂) = sigmaAlpha L κ * (w₁ + w₂) + sigmaBeta L κ := by
    dsimp only [tla, tmu, J] at hsum' hprod hβ ⊢
    linear_combination (6 * (℘[L] κ) ^ 2 - L.g₂ / 2 - w₁ - w₂) * hprod +
      (℘'[L] κ) ^ 2 * hsum' - hβ
  dsimp only [tla, J] at hbiquad
  field_simp [hw₁_ne, hw₂_ne]; linear_combination -hbiquad

/-! ### 2. Complete Initial Value Problem Inverse (Theorem 3.1) and `baseSomos5Seq` -/

private lemma exists_notMem_lattice_weierstrassP_and_deriv (L : PeriodPair) {x y : ℂ}
    (hcurve : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃) :
    ∃ z ∉ L.lattice, ℘[L] z = x ∧ ℘'[L] z = y := by
  have heq : L.weierstrassCurve.toAffine.Equation x (y / 2) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃,
      L.weierstrassCurve_a₄, L.weierstrassCurve_a₆]
    linear_combination hcurve / 4
  have hns := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
  obtain ⟨z, hz_pt⟩ := L.weierstrassPoint_surjective (.some x (y / 2) hns)
  have hz : z ∉ L.lattice := fun hmem ↦ by
    rw [L.weierstrassPoint_of_mem hmem] at hz_pt
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns hz_pt.symm
  rw [L.weierstrassPoint_of_notMem hz, WeierstrassCurve.Affine.Point.some.injEq] at hz_pt
  exact ⟨z, hz, hz_pt.1, by linear_combination 2 * hz_pt.2⟩

/-- **Complete Initial Value Problem Inverse (`\label{SomosSolutionTheorem}`, Theorem 3.1)**:
for any complex sequence `x : ℤ → ℂ` with non-zero entries satisfying `IsSomos5 α β x` whose
conserved invariant `J = somos5InvariantJ α β x 0` satisfies the generic elliptic conditions
`β + α * J ≠ 0` and `g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0` (for any fourth root `tmu` of `β + α * J`,
`tla = (J ^ 2 / 4 + α) / (3 * tmu ^ 2)`, `g₂ = 12 * tla ^ 2 - 2 * J`,
`g₃ = 4 * tla ^ 3 - g₂ * tla - tmu ^ 2`), there exist a period pair `L` and non-zero parameters
`(Aplus, Aminus, Bminus, κ, z₀)` realizing `x` globally on `ℤ` via `analyticSomos5Seq`. -/
theorem exists_analyticSomos5Seq_of_isSomos5 {α β : ℂ} {x : ℤ → ℂ}
    (hx : IsSomos5 α β x) (hne : ∀ n : ℤ, x n ≠ 0)
    {tmu : ℂ} (htmu4 : tmu ^ 4 = β + α * somos5InvariantJ α β x 0) (htmu : tmu ≠ 0)
    (hΔ : let J := somos5InvariantJ α β x 0
          let tla := (J ^ 2 / 4 + α) / (3 * tmu ^ 2)
          let g₂ := 12 * tla ^ 2 - 2 * J
          let g₃ := 4 * tla ^ 3 - g₂ * tla - tmu ^ 2
          g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    let J := somos5InvariantJ α β x 0
    let tla := (J ^ 2 / 4 + α) / (3 * tmu ^ 2)
    let g₂ := 12 * tla ^ 2 - 2 * J
    let g₃ := 4 * tla ^ 3 - g₂ * tla - tmu ^ 2
    ∃ (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ),
      L.g₂ = g₂ ∧ L.g₃ = g₃ ∧
      Aplus ≠ 0 ∧ Aminus ≠ 0 ∧ Bminus ≠ 0 ∧
      2 * κ ∉ L.lattice ∧ (∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) ∧
      ℘[L] κ = tla ∧ ℘'[L] κ = tmu ∧
      sigmaAlpha L κ = α ∧ sigmaBeta L κ = β ∧
      ∀ n : ℤ, x n = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n := by
  set J := somos5InvariantJ α β x 0
  set tla := (J ^ 2 / 4 + α) / (3 * tmu ^ 2)
  set g₂ := 12 * tla ^ 2 - 2 * J
  set g₃ := 4 * tla ^ 3 - g₂ * tla - tmu ^ 2
  have hg₂_rel : g₂ = 12 * tla ^ 2 - 2 * J := rfl
  have hg₃_rel : g₃ = 4 * tla ^ 3 - g₂ * tla - tmu ^ 2 := rfl
  obtain ⟨L, hLg₂, hLg₃⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  change L.g₂ = g₂ at hLg₂; change L.g₃ = g₃ at hLg₃
  have hκ_curve : tmu ^ 2 = 4 * tla ^ 3 - L.g₂ * tla - L.g₃ := by rw [hLg₂, hLg₃, hg₃_rel]; ring
  obtain ⟨κ, hκ, hpκ, hdpκ⟩ := exists_notMem_lattice_weierstrassP_and_deriv L hκ_curve
  have h2κ : 2 * κ ∉ L.lattice := fun hmem ↦ by
    have hd := L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hκ
    rw [hdpκ, (L.weierstrassSigma_eq_zero_iff _).mpr hmem, neg_zero, zero_div] at hd
    exact htmu hd
  have hJ_ell : 6 * (℘[L] κ) ^ 2 - L.g₂ / 2 = J := by rw [hpκ, hLg₂, hg₂_rel]; ring
  have hα_rel : 3 * tla * tmu ^ 2 - J ^ 2 / 4 = α := by dsimp [tla]; field_simp [htmu]; ring
  have hαL : sigmaAlpha L κ = α := by
    have h := sigmaAlpha_eq_weierstrassP L h2κ; dsimp only at h
    rw [hJ_ell, hpκ, hdpκ] at h; exact h.trans hα_rel
  have hβL : sigmaBeta L κ = β := by
    have h := sigmaBeta_add_sigmaAlpha_mul_eq_pow_four L h2κ; dsimp only at h
    rw [hJ_ell, hdpκ, hαL, htmu4] at h; linear_combination h
  have hu : ∀ m : ℤ, IsUnit (x m) := fun m ↦ (hne m).isUnit
  set wm1 := volterraSub x (-1); set w0 := volterraSub x 0
  have hwm1 : wm1 ≠ 0 := (isUnit_volterraSub hu (-1)).ne_zero
  have hw0 : w0 ≠ 0 := (isUnit_volterraSub hu 0).ne_zero
  have hbiq_J : qrtInvariantJ α β (wm1, w0) = J := by
    have hq := qrtInvariantJ_volterraSub_somos5 hx hu 0
    rw [zero_sub] at hq; exact hq.trans (somos5InvariantJ_eq hx hu (-1) 0)
  have hbiq_poly : (J - wm1 - w0) * (wm1 * w0) = α * (wm1 + w0) + β := by
    rw [qrtInvariantJ_apply, Ring.inverse_eq_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
      at hbiq_J
    dsimp only at hbiq_J; field_simp [hwm1, hw0] at hbiq_J; linear_combination -hbiq_J
  set s := wm1 + w0 - J
  have hdenom : s ≠ 0 := fun h0 ↦ by
    have hsum : wm1 + w0 = J := sub_eq_zero.mp h0
    have h0' : wm1 + w0 - J = 0 := h0
    have hzero : α * J + β = 0 := by
      rw [← hsum, ← hbiq_poly]; linear_combination -(wm1 * w0) * h0'
    exact pow_ne_zero 4 htmu (by rw [htmu4]; linear_combination hzero)
  set d := tmu ^ 2 / s
  have hd_rel : d * s = tmu ^ 2 := div_mul_cancel₀ _ hdenom
  set x₀_c := tla + d; set y₀_c := tmu * (wm1 - w0) / s
  have hy₀_rel : y₀_c * s = tmu * (wm1 - w0) := div_mul_cancel₀ _ hdenom
  have hs_def : wm1 + w0 = s + J := by dsimp [s]; ring
  have hprod_w : wm1 * w0 = -α - tmu ^ 2 * d := by
    apply mul_left_cancel₀ hdenom
    have hs' : s = wm1 + w0 - J := rfl
    linear_combination -hbiq_poly + tmu ^ 2 * hd_rel + htmu4 + (wm1 * w0 + α) * hs'
  have hz₀_curve : y₀_c ^ 2 = 4 * x₀_c ^ 3 - L.g₂ * x₀_c - L.g₃ := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hdenom)
    have hx_def : x₀_c = tla + d := rfl
    rw [hLg₂, hLg₃, hx_def, hg₃_rel, hg₂_rel]
    linear_combination
      (y₀_c * s + tmu * (wm1 - w0)) * hy₀_rel +
        2 * tmu ^ 2 * (wm1 + w0 + s + J) * hs_def -
        4 * tmu ^ 2 * hprod_w - 4 * tmu ^ 2 * hα_rel -
        (2 * J * s + 12 * tla * (tmu ^ 2 + d * s) + 4 * d * (tmu ^ 2 + d * s)) * hd_rel
  obtain ⟨z₀, hz₀, hpz₀, hdpz₀⟩ := exists_notMem_lattice_weierstrassP_and_deriv L hz₀_curve
  have hp_diff : ℘[L] z₀ - tla ≠ 0 := by
    rw [hpz₀]; change tla + d - tla ≠ 0; rw [add_sub_cancel_left]
    exact div_ne_zero (pow_ne_zero 2 htmu) hdenom
  have hz_pm1 : z₀ + κ ∉ L.lattice ∧ z₀ - κ ∉ L.lattice := by
    have hsub := L.weierstrassP_sub_eq_weierstrassSigma hz₀ hκ; rw [hpκ] at hsub
    refine ⟨fun hp ↦ hp_diff ?_, fun hm ↦ hp_diff ?_⟩
    · rw [hsub, (L.weierstrassSigma_eq_zero_iff _).mpr hp, zero_mul, neg_zero, zero_div]
    · rw [hsub, (L.weierstrassSigma_eq_zero_iff _).mpr hm, mul_zero, neg_zero, zero_div]
  obtain ⟨hzp1, hzm1⟩ := hz_pm1
  have hrat0 := (sigma_volterra_ratio_eq_rational_and_zeta L h2κ hzm1 hz₀ hzp1).2.1
  rw [hJ_ell, hpκ, hdpκ, hpz₀, hdpz₀] at hrat0
  have hrat0_val : J / 2 + tmu * (tmu - y₀_c) / (2 * (x₀_c - tla)) = w0 := by
    have hx_sub : x₀_c - tla = tmu ^ 2 / s := add_sub_cancel_left tla d
    have hy_def : y₀_c = tmu * (wm1 - w0) / s := rfl
    rw [hx_sub, hy_def]; field_simp [htmu, hdenom]; dsimp [s]; ring
  rw [hrat0_val] at hrat0
  have hneg2κ : 2 * (-κ) ∉ L.lattice := fun h ↦ h2κ (by simpa using L.lattice.neg_mem h)
  have hratm1 := (sigma_volterra_ratio_eq_rational_and_zeta L hneg2κ
    (by simpa [sub_neg_eq_add] using hzp1) hz₀ (by simpa [← sub_eq_add_neg] using hzm1)).2.1
  rw [L.weierstrassP_neg, L.derivWeierstrassP_neg, L.weierstrassSigma_neg, hJ_ell, hpκ, hdpκ,
    hpz₀, hdpz₀, sub_neg_eq_add, show z₀ + 2 * -κ = z₀ - 2 * κ by ring] at hratm1
  have hratm1_val : J / 2 + -tmu * (-tmu - y₀_c) / (2 * (x₀_c - tla)) = wm1 := by
    have hx_sub : x₀_c - tla = tmu ^ 2 / s := add_sub_cancel_left tla d
    have hy_def : y₀_c = tmu * (wm1 - w0) / s := rfl
    rw [hx_sub, hy_def]; field_simp [htmu, hdenom]; dsimp [s]; ring
  rw [hratm1_val] at hratm1
  have hs0 : L.weierstrassSigma ((0 : ℂ) * κ + z₀) ≠ 0 := by
    simpa using mt (L.weierstrassSigma_eq_zero_iff z₀).mp hz₀
  have hs1 : L.weierstrassSigma ((1 : ℂ) * κ + z₀) ≠ 0 := by
    simpa [add_comm] using mt (L.weierstrassSigma_eq_zero_iff _).mp hzp1
  have hsm1 : L.weierstrassSigma (((-1 : ℤ) : ℂ) * κ + z₀) ≠ 0 := by
    simpa [show -κ + z₀ = z₀ - κ by ring] using mt (L.weierstrassSigma_eq_zero_iff _).mp hzm1
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  set μ := -(L.weierstrassSigma κ ^ 4)⁻¹
  have hμ : μ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 4 hσκ))
  set Aplus := x 0 / L.weierstrassSigma ((0 : ℂ) * κ + z₀)
  set Aminus := x 1 / L.weierstrassSigma ((1 : ℂ) * κ + z₀)
  set Bminus := Aminus * μ * L.weierstrassSigma (((-1 : ℤ) : ℂ) * κ + z₀) / x (-1)
  have hAp : Aplus ≠ 0 := div_ne_zero (hne 0) hs0
  have hAm : Aminus ≠ 0 := div_ne_zero (hne 1) hs1
  have hBm : Bminus ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hAm hμ) hsm1) (hne (-1))
  set y := analyticSomos5Seq L Aplus Aminus Bminus κ z₀
  have hy0 : y 0 = x 0 := by
    dsimp [y, Aplus]; rw [analyticSomos5Seq_apply]
    simp only [Int.zero_emod, ↓reduceIte, Int.zero_ediv, sq, mul_zero, zpow_zero, mul_one,
      Int.cast_zero]
    exact div_mul_cancel₀ (x 0) hs0
  have hy1 : y 1 = x 1 := by
    dsimp [y, Aminus]; rw [analyticSomos5Seq_apply]
    simp only [show (1 : ℤ) % 2 ≠ 0 by decide, ↓reduceIte, show (1 : ℤ) / 2 = 0 by decide, sq,
      mul_zero, zpow_zero, mul_one, Int.cast_one]
    exact div_mul_cancel₀ (x 1) hs1
  have hym1 : y (-1) = x (-1) := by
    dsimp [y]; rw [analyticSomos5Seq_apply]
    simp only [show (-1 : ℤ) % 2 ≠ 0 by decide, ↓reduceIte, show (-1 : ℤ) / 2 = -1 by decide,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, zpow_neg_one, zpow_one]
    change Aminus * Bminus⁻¹ * μ * L.weierstrassSigma (((-1 : ℤ) : ℂ) * κ + z₀) = x (-1)
    dsimp [Bminus]; have hxm1 : x (-1) ≠ 0 := hne (-1); field_simp [hAm, hμ, hsm1, hxm1]
  have hwy0 : volterraSub y 0 = w0 := by
    dsimp [y]
    rw [volterraSub_analyticSomos5Seq_eq_sigma L hAp hAm hBm h2κ 0
      (by simpa using hz₀) (by simpa [add_comm] using hzp1)]
    simpa only [Int.cast_zero, zero_sub, Int.cast_neg, Int.cast_one, zero_add, Int.cast_ofNat,
      one_mul, show -(1 : ℂ) * κ + z₀ = z₀ - κ by ring,
      show (2 : ℂ) * κ + z₀ = z₀ + 2 * κ by ring,
      zero_mul, show κ + z₀ = z₀ + κ by ring] using hrat0
  have hwym1 : volterraSub y (-1) = wm1 := by
    dsimp [y]
    rw [volterraSub_analyticSomos5Seq_eq_sigma L hAp hAm hBm h2κ (-1)
      (by simpa [show -κ + z₀ = z₀ - κ by ring] using hzm1) (by simpa using hz₀),
      show ((-1 - 1 : ℤ) : ℂ) * κ + z₀ = z₀ - 2 * κ by push_cast; ring,
      show ((-1 + 2 : ℤ) : ℂ) * κ + z₀ = z₀ + κ by push_cast; ring,
      show ((-1 : ℤ) : ℂ) * κ + z₀ = z₀ + -κ by push_cast; ring,
      show ((-1 + 1 : ℤ) : ℂ) * κ + z₀ = z₀ by push_cast; ring]
    calc L.weierstrassSigma (z₀ - 2 * κ) * L.weierstrassSigma (z₀ + κ) /
          (L.weierstrassSigma κ ^ 4 * L.weierstrassSigma (z₀ + -κ) * L.weierstrassSigma z₀)
        = L.weierstrassSigma (z₀ + κ) * L.weierstrassSigma (z₀ - 2 * κ) /
          ((-L.weierstrassSigma κ) ^ 4 * L.weierstrassSigma z₀ *
            L.weierstrassSigma (z₀ + -κ)) := by ring
      _ = wm1 := hratm1
  have hy2 : y 2 = x 2 := by
    have heq : volterraSub y 0 = volterraSub x 0 := hwy0
    rw [volterraSub_apply, volterraSub_apply, Ring.inverse_eq_inv, Ring.inverse_eq_inv] at heq
    simp only [zero_add, zero_sub, hy1, hy0, hym1] at heq
    exact mul_right_cancel₀
      (mul_ne_zero (hne (-1)) (inv_ne_zero (mul_ne_zero (hne 1) (hne 0))))
      (by linear_combination heq)
  have hym2 : y (-2) = x (-2) := by
    have heq : volterraSub y (-1) = volterraSub x (-1) := hwym1
    rw [volterraSub_apply, volterraSub_apply, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
      show (-1 : ℤ) + 2 = 1 by norm_num, show (-1 : ℤ) - 1 = -2 by norm_num,
      show (-1 : ℤ) + 1 = 0 by norm_num, hy1, hy0, hym1] at heq
    exact mul_left_cancel₀ (hne 1) (mul_right_cancel₀
      (inv_ne_zero (mul_ne_zero (hne 0) (hne (-1)))) (by linear_combination heq))
  have hy_somos : IsSomos5 α β y := hαL ▸ hβL ▸ isSomos5_analyticSomos5Seq L hBm h2κ
  have hshift : ∀ {u : ℤ → ℂ}, IsSomos5 α β u → IsSomos5 α β (fun n ↦ u (n - 2)) :=
    fun hu_s ↦ isSomos5_iff.mpr fun n ↦ by
      have hn := isSomos5_iff.mp hu_s (n - 2)
      simpa only [show n - 2 + 5 = n + 3 by ring, show n + 5 - 2 = n + 3 by ring,
        show n - 2 + 1 = n - 1 by ring, show n + 1 - 2 = n - 1 by ring,
        show n - 2 + 4 = n + 2 by ring, show n + 4 - 2 = n + 2 by ring,
        show n - 2 + 2 = n by ring, show n + 2 - 2 = n by ring,
        show n - 2 + 3 = n + 1 by ring, show n + 3 - 2 = n + 1 by ring] using hn
  have hinit : ∀ j : Fin 5, y ((j : ℤ) - 2) = x ((j : ℤ) - 2) := fun j ↦ by
    fin_cases j
    · simpa using hym2
    · simpa using hym1
    · simpa using hy0
    · simpa using hy1
    · simpa using hy2
  have hall_eq : ∀ n : ℤ, x n = y n := fun n ↦ by
    have heq := eq_of_isSomos5_of_mem_nonZeroDivisors (hshift hx) (hshift hy_somos) hinit
      (fun m ↦ mem_nonZeroDivisors_of_ne_zero (hne (m - 2))) (n + 2)
    simpa only [add_sub_cancel_right] using heq.symm
  have hall_lat : ∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice := fun n hmem ↦ hne n <| by
    rw [hall_eq n]; dsimp [y]
    rw [analyticSomos5Seq_apply, (L.weierstrassSigma_eq_zero_iff _).mpr hmem, mul_zero]
  exact ⟨L, Aplus, Aminus, Bminus, κ, z₀, hLg₂, hLg₃, hAp, hAm, hBm, h2κ, hall_lat,
    hpκ, hdpκ, hαL, hβL, hall_eq⟩

/-- **Global Weierstrass sigma uniformization of `baseSomos5Seq` (OEIS A006721)**:
instantiates Theorem 3.1 unconditionally on the classical Somos-5 sequence (`α = β = 1`, `J = 5`,
`g₂ = 121 / 72`, `Δ = 17 / 6 ≠ 0`). -/
theorem exists_analyticSomos5Seq_baseSomos5Seq :
    ∃ (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ),
      L.g₂ = 121 / 72 ∧ L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 17 / 6 ∧
      Aplus ≠ 0 ∧ Aminus ≠ 0 ∧ Bminus ≠ 0 ∧
      2 * κ ∉ L.lattice ∧ (∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) ∧
      sigmaAlpha L κ = 1 ∧ sigmaBeta L κ = 1 ∧
      ∀ n : ℤ, (baseSomos5Seq n : ℂ) = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n := by
  set x : ℤ → ℂ := fun n ↦ (baseSomos5Seq n : ℂ)
  have hx : IsSomos5 (1 : ℂ) (1 : ℂ) x := isSomos5_iff.mpr fun n ↦ by
    dsimp [x]; exact_mod_cast isSomos5_iff.mp isSomos5_baseSomos5Seq n
  have hne : ∀ n : ℤ, x n ≠ 0 := fun n ↦ Int.cast_ne_zero.mpr (ne_of_gt (baseSomos5Seq_pos n))
  have h0 : x 0 = 1 := by dsimp [x]; exact_mod_cast baseSomos5Seq_init ⟨0, by decide⟩
  have h1 : x 1 = 1 := by dsimp [x]; exact_mod_cast baseSomos5Seq_init ⟨1, by decide⟩
  have h2 : x 2 = 1 := by dsimp [x]; exact_mod_cast baseSomos5Seq_init ⟨2, by decide⟩
  have h3 : x 3 = 1 := by dsimp [x]; exact_mod_cast baseSomos5Seq_init ⟨3, by decide⟩
  have h4 : x 4 = 1 := by dsimp [x]; exact_mod_cast baseSomos5Seq_init ⟨4, by decide⟩
  have hJ : somos5InvariantJ (1 : ℂ) (1 : ℂ) x 0 = 5 := by
    rw [somos5InvariantJ_def, invariantJNum_def, fiveProd_def]
    simp only [zero_add, h0, h1, h2, h3, h4, Ring.inverse_eq_inv]; norm_num
  set tmu : ℂ := cexp (Complex.log 6 / 4)
  have htmu : tmu ≠ 0 := Complex.exp_ne_zero _
  have htmu4_6 : tmu ^ 4 = 6 := by
    dsimp [tmu]; rw [← Complex.exp_nat_mul, show (4 : ℕ) * (Complex.log 6 / 4) = Complex.log 6
      by ring]
    exact Complex.exp_log (by norm_num)
  have htmu4 : tmu ^ 4 = (1 : ℂ) + (1 : ℂ) * somos5InvariantJ (1 : ℂ) (1 : ℂ) x 0 := by
    rw [htmu4_6, hJ]; norm_num
  set J := somos5InvariantJ (1 : ℂ) (1 : ℂ) x 0
  set tla := (J ^ 2 / 4 + (1 : ℂ)) / (3 * tmu ^ 2)
  set g₂ := 12 * tla ^ 2 - 2 * J
  set g₃ := 4 * tla ^ 3 - g₂ * tla - tmu ^ 2
  have htla_mul : tla * tmu ^ 2 = 29 / 12 := by
    dsimp [tla]; rw [show J = 5 from hJ]; field_simp [htmu]; norm_num
  have htla_sq : tla ^ 2 = 841 / 864 := mul_right_cancel₀ (pow_ne_zero 4 htmu) <| by
    calc tla ^ 2 * tmu ^ 4 = (tla * tmu ^ 2) ^ 2 := by ring
      _ = (29 / 12 : ℂ) ^ 2 := by rw [htla_mul]
      _ = 841 / 864 * (6 : ℂ) := by norm_num
      _ = 841 / 864 * tmu ^ 4 := by rw [htmu4_6]
  have hg₂_val : g₂ = 121 / 72 := by
    change 12 * tla ^ 2 - 2 * J = 121 / 72; rw [htla_sq, show J = 5 from hJ]; norm_num
  have hg₃_mul : g₃ * tmu ^ 2 = -845 / 1296 := by
    rw [show g₃ * tmu ^ 2 = (4 * tla ^ 2 - g₂) * (tla * tmu ^ 2) - tmu ^ 4 by dsimp [g₃]; ring,
      htla_sq, hg₂_val, htla_mul, htmu4_6]
    norm_num
  have hg₃_sq : g₃ ^ 2 = 714025 / 10077696 := mul_right_cancel₀ (pow_ne_zero 4 htmu) <| by
    calc g₃ ^ 2 * tmu ^ 4 = (g₃ * tmu ^ 2) ^ 2 := by ring
      _ = (-845 / 1296 : ℂ) ^ 2 := by rw [hg₃_mul]
      _ = 714025 / 10077696 * (6 : ℂ) := by norm_num
      _ = 714025 / 10077696 * tmu ^ 4 := by rw [htmu4_6]
  have hΔ_val : g₂ ^ 3 - 27 * g₃ ^ 2 = 17 / 6 := by rw [hg₂_val, hg₃_sq]; norm_num
  have hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := by rw [hΔ_val]; norm_num
  obtain ⟨L, Aplus, Aminus, Bminus, κ, z₀, hLg₂, hLg₃, hAp, hAm, hBm, h2κ, hlat,
    _, _, hα, hβ, hall⟩ := exists_analyticSomos5Seq_of_isSomos5 hx hne htmu4 htmu hΔ
  exact ⟨L, Aplus, Aminus, Bminus, κ, z₀, hLg₂.trans hg₂_val,
    by rw [hLg₂, hLg₃]; exact hΔ_val, hAp, hAm, hBm, h2κ, hlat, hα, hβ, hall⟩

end Papers.arxiv_2409_00406

end
