module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v2), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19503.LevelRestrictedKostka
public import Papers.arxiv_2412_19503.WarnaarBranching

/-!
# Complex Analytic Spinon Identities and Affine $\widehat{\mathfrak{sl}}_2$ Characters

Formalization of the complex analytic (`‖q‖ < 1`) spinon and character specializations of
Appendix B (`\label{secB}`, `\eqref{eq:2025jun20_1}`, `\eqref{eq:2025jun20_2}`, lines
1745–1816) of Taichiro Takagi, *A polynomial bosonic form of statistical configuration sums and
the odd/even minimal excludant in integer partitions* (`arXiv:2412.19503v2`,
`takagi2024_2_revised_eps.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_19503.warnaarStringC13Complex`,
  `Papers.arxiv_2412_19503.branchingLambda0Complex`,
  `Papers.arxiv_2412_19503.branchingLambda1Complex`,
  `Papers.arxiv_2412_19503.branchingLambda0Complex_eq`,
  `Papers.arxiv_2412_19503.branchingLambda1Complex_eq`: complex analytic level-1 Warnaar
  string functions and branching functions on $\mathbb{C}$.
- `Papers.arxiv_2412_19503.branchingLambda0Complex_eq_tsum_spinon_pos`,
  `Papers.arxiv_2412_19503.branchingLambda0Complex_eq_tsum_spinon`,
  `Papers.arxiv_2412_19503.branchingLambda1Complex_eq_tsum_spinon`: convergent (`‖q‖ < 1`)
  spinon character identities for $b^{V(\Lambda_0)}_{2r\overline{\Lambda}_1}(q)$ and
  $b^{V(\Lambda_1)}_{(2r + 1)\overline{\Lambda}_1}(q)$.
- `Papers.arxiv_2412_19503.warnaarChiComplex`,
  `Papers.arxiv_2412_19503.eval₂_sl2Char_eq_div`,
  `Papers.arxiv_2412_19503.summable_warnaarStringC13Complex_mul_zpow`,
  `Papers.arxiv_2412_19503.hasSum_warnaarStringC13Complex_chi0`,
  `Papers.arxiv_2412_19503.hasSum_warnaarStringC13Complex_chi1`,
  `Papers.arxiv_2412_19503.hasSum_chi0Complex`,
  `Papers.arxiv_2412_19503.chi0Complex_eq_tsum_branching`,
  `Papers.arxiv_2412_19503.hasSum_chi1Complex`,
  `Papers.arxiv_2412_19503.chi1Complex_eq_tsum_branching`: complex analytic
  $\widehat{\mathfrak{sl}}_2$ level-1 character expansions for $\chi_0^{(1, 3)}(z, q)$ and
  $\chi_1^{(1, 3)}(z, q)$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v2`,
  Appendix B `\label{secB}`):
  - Complex spinon character identities (`\eqref{eq:2025jun20_1}`, `\eqref{eq:2025jun20_2}`,
    lines 1745–1757 and 1808–1816): `branchingLambda0Complex_eq_tsum_spinon_pos`,
    `branchingLambda0Complex_eq_tsum_spinon`, `branchingLambda1Complex_eq_tsum_spinon`.
  - Complex Warnaar characters and branching expansions (lines 1788–1806):
    `warnaarStringC13Complex`, `branchingLambda0Complex`, `branchingLambda1Complex`,
    `warnaarChiComplex`, `eval₂_sl2Char_eq_div`, `summable_warnaarStringC13Complex_mul_zpow`,
    `hasSum_warnaarStringC13Complex_chi0`, `hasSum_warnaarStringC13Complex_chi1`,
    `hasSum_chi0Complex`, `chi0Complex_eq_tsum_branching`, `hasSum_chi1Complex`,
    `chi1Complex_eq_tsum_branching`.

## Formalization Notes

- Appendix B (`\label{secB}`, `\eqref{eq:2025jun20_1}`):
  `branchingLambda0Complex_eq_tsum_spinon_pos` holds verbatim for $r \ge 1$; for all $r \ge 0$
  (`branchingLambda0Complex_eq_tsum_spinon`), the $n = 0$ factor uses level $0$
  (`spinon_odd_zero_counterexample` in `LevelRestrictedKostka.lean`).
-/

public section

namespace Papers.arxiv_2412_19503

open QAnalogue TauCeti
open scoped Finset Polynomial

/-! ### 1. Complex Analytic (`‖q‖ < 1`) Spinon and Character Specializations -/

section ComplexAffineCharacters

/-- Complex analytic Warnaar level-1 string function $C^{(1, 3)}_{m, \ell}(q) =
q^{(m^2 - \ell^2)/4} / (q; q)_\infty$ for $m + \ell \equiv 0 \pmod 2$ (and $0$ otherwise) on
$\mathbb{C}$ (Appendix B, lines 1793–1796). -/
noncomputable def warnaarStringC13Complex (q : ℂ) (m : ℤ) (ℓ : ℕ) : ℂ :=
  if (m + ℓ) % 2 = 0 ∧ (ℓ : ℤ) ^ 2 ≤ m ^ 2 then
    q ^ Int.toNat ((m ^ 2 - (ℓ : ℤ) ^ 2) / 4) / TauCeti.qPochhammerInf q q
  else 0
theorem warnaarStringC13Complex_def (q : ℂ) (m : ℤ) (ℓ : ℕ) :
    warnaarStringC13Complex q m ℓ = if (m + ℓ) % 2 = 0 ∧ (ℓ : ℤ) ^ 2 ≤ m ^ 2 then
      q ^ Int.toNat ((m ^ 2 - (ℓ : ℤ) ^ 2) / 4) / TauCeti.qPochhammerInf q q
    else 0 := by rfl
@[simp, grind =] theorem warnaarStringC13Complex_neg (q : ℂ) (m : ℤ) (ℓ : ℕ) :
    warnaarStringC13Complex q (-m) ℓ = warnaarStringC13Complex q m ℓ := by
  rw [warnaarStringC13Complex_def, warnaarStringC13Complex_def]
  have hpar : (-m + (ℓ : ℤ)) % 2 = 0 ↔ (m + (ℓ : ℤ)) % 2 = 0 := by omega
  simp only [neg_sq, hpar]

private lemma warnaarStringC13Complex_eq_zero_of_mod_ne (q : ℂ) {m : ℤ} {ℓ : ℕ}
    (h : (m + ℓ) % 2 ≠ 0) : warnaarStringC13Complex q m ℓ = 0 := by
  rw [warnaarStringC13Complex_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 h)]

private lemma warnaarStringC13Complex_even_zero (q : ℂ) (r : ℕ) :
    warnaarStringC13Complex q (2 * (r : ℤ)) 0 = q ^ (r ^ 2) / TauCeti.qPochhammerInf q q := by
  have hp := (four_dvd_and_sq_le_of_level_le_one (m := 2 * (r : ℤ)) (ℓ := 0) (by decide)
    (by omega)).2
  rw [warnaarStringC13Complex_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hp⟩ h),
    warnaarExp_even_zero]

private lemma warnaarStringC13Complex_odd_one (q : ℂ) (r : ℕ) :
    warnaarStringC13Complex q (2 * (r : ℤ) + 1) 1 =
      q ^ (r * (r + 1)) / TauCeti.qPochhammerInf q q := by
  have hp := (four_dvd_and_sq_le_of_level_le_one (m := 2 * (r : ℤ) + 1) (ℓ := 1) le_rfl
    (by omega)).2
  rw [warnaarStringC13Complex_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hp⟩ h),
    warnaarExp_odd_one]

/-- Complex analytic branching function $b^{V(\Lambda_0)}_{2r \overline{\Lambda}_1}(q) =
C^{(1, 3)}_{2r, 0}(q) - C^{(1, 3)}_{2r + 2, 0}(q)$ on $\mathbb{C}$ (Appendix B, line 1808). -/
noncomputable def branchingLambda0Complex (q : ℂ) (r : ℕ) : ℂ :=
  warnaarStringC13Complex q (2 * r) 0 - warnaarStringC13Complex q (2 * r + 2) 0
theorem branchingLambda0Complex_def (q : ℂ) (r : ℕ) :
    branchingLambda0Complex q r =
      warnaarStringC13Complex q (2 * r) 0 - warnaarStringC13Complex q (2 * r + 2) 0 := by rfl

/-- Complex analytic branching function $b^{V(\Lambda_1)}_{(2r + 1) \overline{\Lambda}_1}(q) =
C^{(1, 3)}_{2r + 1, 1}(q) - C^{(1, 3)}_{2r + 3, 1}(q)$ on $\mathbb{C}$ (Appendix B, line 1810). -/
noncomputable def branchingLambda1Complex (q : ℂ) (r : ℕ) : ℂ :=
  warnaarStringC13Complex q (2 * r + 1) 1 - warnaarStringC13Complex q (2 * r + 3) 1
theorem branchingLambda1Complex_def (q : ℂ) (r : ℕ) :
    branchingLambda1Complex q r =
      warnaarStringC13Complex q (2 * r + 1) 1 - warnaarStringC13Complex q (2 * r + 3) 1 := by rfl

theorem branchingLambda0Complex_eq (q : ℂ) (r : ℕ) :
    branchingLambda0Complex q r =
      q ^ (r ^ 2) * (1 - q ^ (2 * r + 1)) / TauCeti.qPochhammerInf q q := by
  rw [branchingLambda0Complex_def,
    show (2 * (r : ℤ) + 2) = 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
    warnaarStringC13Complex_even_zero, warnaarStringC13Complex_even_zero, ← sub_div,
    show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add, mul_one_sub]

theorem branchingLambda1Complex_eq (q : ℂ) (r : ℕ) :
    branchingLambda1Complex q r =
      q ^ (r ^ 2 + r) * (1 - q ^ (2 * r + 2)) / TauCeti.qPochhammerInf q q := by
  rw [branchingLambda1Complex_def,
    show (2 * (r : ℤ) + 3) = 2 * ((r + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
    warnaarStringC13Complex_odd_one, warnaarStringC13Complex_odd_one, ← sub_div,
    show (r + 1) * (r + 1 + 1) = (r ^ 2 + r) + (2 * r + 2) by ring,
    show r * (r + 1) = r ^ 2 + r by ring, pow_add]; ring

/-- **Complex analytic spinon identity for $b^{V(\Lambda_0)}_{2r \overline{\Lambda}_1}(q)$ with
$r \ge 1$** (`‖q‖ < 1`, verbatim `\eqref{eq:2025jun20_1}`). -/
theorem branchingLambda0Complex_eq_tsum_spinon_pos {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 1 ≤ r) :
    branchingLambda0Complex q r =
      ∑' n : ℕ,
        Polynomial.eval₂ (Int.castRingHom ℂ) q
          (twoColKostkaOnes n 0 r * levelKostka (2 * n) n 1 (by omega)) /
        TauCeti.qPochhammer q q (2 * n) := by
  rw [branchingLambda0Complex_eq, ← tsum_bosonicZ_zero_complex hq r]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hne
  · rw [twoColKostkaOnes_eq_bosonicZ, bosonicZ_eq_zero_of_lt Polynomial.X hr,
      bosonicZ_eq_zero_of_lt q hr]
    simp
  · rw [(unique_bitSeqZeroMax_even_one (by omega : 1 ≤ n)).2.2.2.2,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, eval₂_twoColKostkaOnes,
      mul_comm (bosonicZ q n 0 r)]

/-- **Repaired complex analytic spinon identity for $b^{V(\Lambda_0)}_{2r \overline{\Lambda}_1}(q)$
for all $r \in \mathbb{N}$** (`‖q‖ < 1`, `\eqref{eq:2025jun20_1}` with level $0$ at $n = 0$ and
level $1$ for $n \ge 1$). -/
theorem branchingLambda0Complex_eq_tsum_spinon {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    branchingLambda0Complex q r =
      ∑' n : ℕ,
        Polynomial.eval₂ (Int.castRingHom ℂ) q
          (twoColKostkaOnes n 0 r *
            levelKostka (2 * n) n (if n = 0 then 0 else 1) (by omega)) /
        TauCeti.qPochhammer q q (2 * n) := by
  rw [branchingLambda0Complex_eq, ← tsum_bosonicZ_zero_complex hq r]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hne
  · simp only [↓reduceIte, Nat.mul_zero, levelKostka_zero_zero_zero, mul_one,
      eval₂_twoColKostkaOnes, sq, pow_zero, one_mul]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [(unique_bitSeqZeroMax_even_one (by omega : 1 ≤ n)).2.2.2.2,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, eval₂_twoColKostkaOnes,
      mul_comm (bosonicZ q n 0 r)]

/-- **Complex analytic spinon identity for $b^{V(\Lambda_1)}_{(2r + 1) \overline{\Lambda}_1}(q)$
for all $r \in \mathbb{N}$** (`‖q‖ < 1`, verbatim `\eqref{eq:2025jun20_2}`). -/
theorem branchingLambda1Complex_eq_tsum_spinon {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    branchingLambda1Complex q r =
      ∑' n : ℕ,
        Polynomial.eval₂ (Int.castRingHom ℂ) q
          (twoColKostkaOnes n 1 r * levelKostka (2 * n + 1) n 1 (by omega)) /
        TauCeti.qPochhammer q q (2 * n + 1) := by
  rw [branchingLambda1Complex_eq, ← tsum_bosonicZ_one_complex hq r]
  refine tsum_congr fun n ↦ ?_
  rw [(unique_bitSeqZeroMax_odd_one n).2.2.2.2,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, eval₂_twoColKostkaOnes,
    mul_comm (bosonicZ q n 1 r)]

/-- Warnaar level-1 character $\chi_\ell^{(1, 3)}(z, q) = q^{\frac{1}{8} - \frac{(\ell + 1)^2}{12}}
\sum_{m \in \mathbb{Z}} C^{(1, 3)}_{m, \ell}(q) w^{-m}$ for $w = z^{1/2} \in \mathbb{C}^\times$
(Appendix B, line 1789). -/
noncomputable def warnaarChiComplex (q : ℂ) (w : ℂˣ) (ℓ : ℕ) : ℂ :=
  q ^ (warnaarPrefactorExp ℓ : ℂ) *
    ∑' m : ℤ, warnaarStringC13Complex q m ℓ * (w ^ (-m)).val
theorem warnaarChiComplex_def (q : ℂ) (w : ℂˣ) (ℓ : ℕ) :
    warnaarChiComplex q w ℓ =
      q ^ (warnaarPrefactorExp ℓ : ℂ) *
        ∑' m : ℤ, warnaarStringC13Complex q m ℓ * (w ^ (-m)).val := by rfl

/-- Complex Weyl character formula $\mathrm{ch}_{d/2}(w^2) = \frac{w^{d + 1} - w^{-(d + 1)}}{w -
w^{-1}}$ for $w \in \mathbb{C}^\times$ with $w - w^{-1} \ne 0$ (Appendix B, line 1804). -/
theorem eval₂_sl2Char_eq_div (d : ℕ) {w : ℂˣ} (hw : (w : ℂ) - (w⁻¹ : ℂˣ).val ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ d) =
      ((w ^ ((d : ℤ) + 1)).val - (w ^ (-((d : ℤ) + 1))).val) / ((w : ℂ) - (w⁻¹ : ℂˣ).val) := by
  have hmul := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w) (mul_sl2Char_eq_sub ℤ d)
  simp only [map_mul, map_sub, LaurentPolynomial.eval₂_T, zpow_one, zpow_neg_one] at hmul
  exact eq_div_of_mul_eq hw (by rw [mul_comm]; exact hmul)

private lemma summable_norm_pow_sq_mul_const {q : ℂ} (hq : ‖q‖ < 1) {B : ℝ} (hB : 0 < B) :
    Summable fun r : ℕ ↦ ‖q‖ ^ (r ^ 2) * B ^ r := by
  have hj := QCalculus.summable_norm_jacobi_triple_product (q := q) (z := ((max 1 B : ℝ) : ℂ)) hq
    (by exact_mod_cast (show 0 < max 1 B by positivity).ne')
  have hnat : Summable fun r : ℕ ↦
      ‖(-1 : ℂ) ^ (r : ℤ) * q ^ ((r : ℤ) * ((r : ℤ) - 1) / 2) *
        ((max 1 B : ℝ) : ℂ) ^ (r : ℤ)‖ :=
    hj.comp_injective Int.ofNat_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hnat
  have hexp : ((r : ℤ) * ((r : ℤ) - 1) / 2) = (((r * (r - 1) / 2 : ℕ) : ℤ)) := by
    cases r with | zero => simp | succ r => simp
  rw [zpow_natCast, zpow_natCast, hexp, zpow_natCast, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ max 1 B by positivity)]
  have hqle : ‖q‖ ^ (r ^ 2) ≤ ‖q‖ ^ (r * (r - 1) / 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le
      ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left r (Nat.sub_le r 1) |>.trans_eq (sq r).symm))
  have hBle : B ^ r ≤ (max 1 B) ^ r := pow_le_pow_left₀ hB.le (le_max_right 1 B) r
  exact mul_le_mul hqle hBle (by positivity) (by positivity)

private lemma norm_units_zpow_le (w : ℂˣ) (m : ℤ) :
    ‖(w ^ m).val‖ ≤ (max ‖(w : ℂ)‖ ‖(w⁻¹ : ℂˣ).val‖ + 1) ^ m.natAbs := by
  set C := max ‖(w : ℂ)‖ ‖(w⁻¹ : ℂˣ).val‖ + 1
  have hCw : ‖(w : ℂ)‖ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCi : ‖(w⁻¹ : ℂˣ).val‖ ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, norm_pow,
      Int.natAbs_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) hCw n
  | negSucc n =>
    rw [Int.negSucc_eq, show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, norm_pow,
      Int.natAbs_neg, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) hCi (n + 1)

private lemma norm_eval₂_sl2Char_le (w : ℂˣ) (d : ℕ) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ d)‖ ≤
      (d + 1 : ℝ) * (max ‖(w : ℂ)‖ ‖(w⁻¹ : ℂˣ).val‖ + 1) ^ d := by
  set C := max ‖(w : ℂ)‖ ‖(w⁻¹ : ℂˣ).val‖ + 1
  have hC1 : 1 ≤ C := le_add_of_nonneg_left (le_trans (norm_nonneg _) (le_max_left _ _))
  rw [sl2Char_def, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range (d + 1),
        ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (LaurentPolynomial.T ((d : ℤ) - 2 * k))‖
      ≤ ∑ _ ∈ Finset.range (d + 1), C ^ d := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [LaurentPolynomial.eval₂_T]
        have hnat : ((d : ℤ) - 2 * (k : ℤ)).natAbs ≤ d := by
          have := Finset.mem_range.mp hk; omega
        exact (norm_units_zpow_le w _).trans (pow_le_pow_right₀ hC1 hnat)
    _ = (d + 1 : ℝ) * C ^ d := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma two_mul_add_two_le_two_mul_four_pow : ∀ r : ℕ, 2 * r + 2 ≤ 2 * 4 ^ r
  | 0 => by norm_num
  | r + 1 => by have := two_mul_add_two_le_two_mul_four_pow r; rw [pow_succ]; omega

private lemma summable_norm_warnaar_even (q : ℂ) (hq : ‖q‖ < 1) (w : ℂˣ) :
    Summable fun r : ℕ ↦
      ‖warnaarStringC13Complex q (2 * (r : ℤ)) 0 * (w ^ (-(2 * (r : ℤ)))).val‖ := by
  set C := max ‖(w : ℂ)‖ ‖(w⁻¹ : ℂˣ).val‖ + 1
  have hs := (summable_norm_pow_sq_mul_const hq (B := C ^ 2) (by positivity)).div_const
    ‖TauCeti.qPochhammerInf q q‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hs
  rw [warnaarStringC13Complex_even_zero, norm_mul, norm_div, norm_pow]
  have hwn : ‖(w ^ (-(2 * (r : ℤ)))).val‖ ≤ (C ^ 2) ^ r := by
    have ha : (-(2 * (r : ℤ))).natAbs = 2 * r := by omega
    rw [← pow_mul, ← ha]; exact norm_units_zpow_le w _
  calc ‖q‖ ^ (r ^ 2) / ‖TauCeti.qPochhammerInf q q‖ * ‖(w ^ (-(2 * (r : ℤ)))).val‖
      ≤ ‖q‖ ^ (r ^ 2) / ‖TauCeti.qPochhammerInf q q‖ * (C ^ 2) ^ r := by gcongr
    _ = ‖q‖ ^ (r ^ 2) * (C ^ 2) ^ r / ‖TauCeti.qPochhammerInf q q‖ := by ring

private lemma summable_norm_warnaar_odd (q : ℂ) (hq : ‖q‖ < 1) (w : ℂˣ) :
    Summable fun r : ℕ ↦
      ‖warnaarStringC13Complex q (2 * (r : ℤ) + 1) 1 * (w ^ (-(2 * (r : ℤ) + 1))).val‖ := by
  set C := max ‖(w : ℂ)‖ ‖(w⁻¹ : ℂˣ).val‖ + 1
  have hs := ((summable_norm_pow_sq_mul_const hq (B := C ^ 2) (by positivity)).mul_left C).div_const
    ‖TauCeti.qPochhammerInf q q‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hs
  rw [warnaarStringC13Complex_odd_one, norm_mul, norm_div, norm_pow]
  have hwn : ‖(w ^ (-(2 * (r : ℤ) + 1))).val‖ ≤ C * (C ^ 2) ^ r := by
    have ha : (-(2 * (r : ℤ) + 1)).natAbs = 2 * r + 1 := by omega
    rw [← pow_mul, mul_comm C, ← pow_succ, ← ha]; exact norm_units_zpow_le w _
  have hqp : ‖q‖ ^ (r * (r + 1)) ≤ ‖q‖ ^ (r ^ 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  calc ‖q‖ ^ (r * (r + 1)) / ‖TauCeti.qPochhammerInf q q‖ * ‖(w ^ (-(2 * (r : ℤ) + 1))).val‖
      ≤ ‖q‖ ^ (r ^ 2) / ‖TauCeti.qPochhammerInf q q‖ * (C * (C ^ 2) ^ r) := by gcongr
    _ = C * (‖q‖ ^ (r ^ 2) * (C ^ 2) ^ r) / ‖TauCeti.qPochhammerInf q q‖ := by ring

private lemma summable_int_of_even_odd {f : ℤ → ℂ}
    (he0 : Summable fun r : ℕ ↦ f (2 * (r : ℤ)))
    (ho0 : Summable fun r : ℕ ↦ f (2 * (r : ℤ) + 1))
    (he1 : Summable fun r : ℕ ↦ f (-(2 * (r : ℤ))))
    (ho1 : Summable fun r : ℕ ↦ f (-(2 * (r : ℤ) + 1))) : Summable f := by
  have hnat : ∀ (g : ℕ → ℂ), (Summable fun r ↦ g (2 * r)) → (Summable fun r ↦ g (2 * r + 1)) →
      Summable g := fun g hg0 hg1 ↦ by
    let e : ℕ ⊕ ℕ ≃ ℕ :=
      { toFun := Sum.elim (fun r ↦ 2 * r) (fun r ↦ 2 * r + 1)
        invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
        left_inv := by
          rintro (r | r)
          · simp
          · dsimp only
            rw [Sum.elim_inr, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
            congr 1; omega
        right_inv := fun n ↦ by dsimp only; split_ifs <;> dsimp <;> omega }
    rw [← e.summable_iff]
    have hcomp : g ∘ ⇑e = Sum.elim (fun r ↦ g (2 * r)) (fun r ↦ g (2 * r + 1)) := by
      ext (r | r) <;> rfl
    rw [hcomp]
    exact Summable.sum (Sum.elim (fun r ↦ g (2 * r)) (fun r ↦ g (2 * r + 1))) hg0 hg1
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat _ (by simpa using he0) (by simpa using ho0),
    hnat _ (by simpa using he1) (by simpa using ho1)⟩

/-- Summability of the Warnaar string-function character series $\sum_{m \in \mathbb{Z}}
C^{(1, 3)}_{m, \ell}(q) w^{-m}$ for $\lVert q \rVert < 1$, $w \in \mathbb{C}^\times$, and
$\ell \le 1$. -/
theorem summable_warnaarStringC13Complex_mul_zpow {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) {ℓ : ℕ}
    (hℓ : ℓ ≤ 1) :
    Summable fun m : ℤ ↦ warnaarStringC13Complex q m ℓ * (w ^ (-m)).val := by
  interval_cases ℓ
  · refine summable_int_of_even_odd ?_ ?_ ?_ ?_
    · exact (summable_norm_warnaar_even q hq w).of_norm
    · exact (summable_zero (α := ℂ)).congr fun r ↦ by
        rw [warnaarStringC13Complex_eq_zero_of_mod_ne q (by omega), zero_mul]
    · exact (summable_norm_warnaar_even q hq w⁻¹).of_norm.congr fun r ↦ by
        rw [warnaarStringC13Complex_neg, neg_neg]; simp
    · exact (summable_zero (α := ℂ)).congr fun r ↦ by
        rw [warnaarStringC13Complex_eq_zero_of_mod_ne q (by omega), zero_mul]
  · refine summable_int_of_even_odd ?_ ?_ ?_ ?_
    · exact (summable_zero (α := ℂ)).congr fun r ↦ by
        rw [warnaarStringC13Complex_eq_zero_of_mod_ne q (by omega), zero_mul]
    · exact (summable_norm_warnaar_odd q hq w).of_norm
    · exact (summable_zero (α := ℂ)).congr fun r ↦ by
        rw [warnaarStringC13Complex_eq_zero_of_mod_ne q (by omega), zero_mul]
    · exact (summable_norm_warnaar_odd q hq w⁻¹).of_norm.congr fun r ↦ by
        rw [warnaarStringC13Complex_neg, neg_neg]; simp

private lemma summable_branching_and_rem_even {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) :
    Summable (fun r : ℕ ↦ branchingLambda0Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r))) ∧
      Filter.Tendsto (fun N : ℕ ↦ warnaarStringC13Complex q (2 * N + 2) 0 *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N)))
        Filter.atTop (nhds 0) := by
  set C := max ‖(w : ℂ)‖ ‖(w⁻¹ : ℂˣ).val‖ + 1
  have hbase : Summable fun r : ℕ ↦ ‖q‖ ^ (r ^ 2) * (4 * C ^ 2) ^ r :=
    summable_norm_pow_sq_mul_const hq (B := 4 * C ^ 2) (by positivity)
  have hs_rem : Summable fun N : ℕ ↦ warnaarStringC13Complex q (2 * N + 2) 0 *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N)) := by
    refine Summable.of_norm_bounded (hbase.mul_left (2 / ‖TauCeti.qPochhammerInf q q‖)) fun N ↦ ?_
    rw [show (2 * (N : ℤ) + 2) = 2 * ((N + 1 : ℕ) : ℤ) by push_cast; ring,
      warnaarStringC13Complex_even_zero, norm_mul, norm_div, norm_pow]
    have hqle : ‖q‖ ^ ((N + 1) ^ 2) ≤ ‖q‖ ^ (N ^ 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.pow_le_pow_left (Nat.le_succ N) 2)
    have hch := norm_eval₂_sl2Char_le w (2 * N)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hch
    have h4 : (2 * (N : ℝ) + 1) ≤ 2 * 4 ^ N := by
      exact_mod_cast
        (by have := two_mul_add_two_le_two_mul_four_pow N; omega : 2 * N + 1 ≤ 2 * 4 ^ N)
    calc ‖q‖ ^ ((N + 1) ^ 2) / ‖TauCeti.qPochhammerInf q q‖ *
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N))‖
        ≤ ‖q‖ ^ (N ^ 2) / ‖TauCeti.qPochhammerInf q q‖ * ((2 * 4 ^ N) * (C ^ 2) ^ N) := by
          gcongr; exact hch.trans (by rw [← pow_mul]; gcongr)
      _ = 2 / ‖TauCeti.qPochhammerInf q q‖ * (‖q‖ ^ (N ^ 2) * (4 * C ^ 2) ^ N) := by
          rw [mul_pow]; ring
  have hs_main : Summable fun r : ℕ ↦ branchingLambda0Complex q r *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r)) := by
    refine Summable.of_norm_bounded (hbase.mul_left (4 / ‖TauCeti.qPochhammerInf q q‖)) fun r ↦ ?_
    rw [norm_mul, branchingLambda0Complex_def,
      show (2 * (r : ℤ) + 2) = 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
      warnaarStringC13Complex_even_zero, warnaarStringC13Complex_even_zero]
    have hq1 : ‖q‖ ^ ((r + 1) ^ 2) ≤ ‖q‖ ^ (r ^ 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.pow_le_pow_left (Nat.le_succ r) 2)
    have hbn : ‖q ^ (r ^ 2) / TauCeti.qPochhammerInf q q -
        q ^ ((r + 1) ^ 2) / TauCeti.qPochhammerInf q q‖ ≤
        2 * (‖q‖ ^ (r ^ 2) / ‖TauCeti.qPochhammerInf q q‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, norm_pow, norm_pow]; linarith [div_le_div_of_nonneg_right hq1
        (norm_nonneg (TauCeti.qPochhammerInf q q))]
    have hch := norm_eval₂_sl2Char_le w (2 * r)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hch
    have h4 : (2 * (r : ℝ) + 1) ≤ 2 * 4 ^ r := by
      exact_mod_cast
        (by have := two_mul_add_two_le_two_mul_four_pow r; omega : 2 * r + 1 ≤ 2 * 4 ^ r)
    calc ‖q ^ (r ^ 2) / TauCeti.qPochhammerInf q q -
          q ^ ((r + 1) ^ 2) / TauCeti.qPochhammerInf q q‖ *
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r))‖
        ≤ (2 * (‖q‖ ^ (r ^ 2) / ‖TauCeti.qPochhammerInf q q‖)) * ((2 * 4 ^ r) * (C ^ 2) ^ r) := by
          gcongr; exact hch.trans (by rw [← pow_mul]; gcongr)
      _ = 4 / ‖TauCeti.qPochhammerInf q q‖ * (‖q‖ ^ (r ^ 2) * (4 * C ^ 2) ^ r) := by
          rw [mul_pow]; ring
  exact ⟨hs_main, hs_rem.tendsto_atTop_zero⟩

private lemma summable_branching_and_rem_odd {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) :
    Summable (fun r : ℕ ↦ branchingLambda1Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1))) ∧
      Filter.Tendsto (fun N : ℕ ↦ warnaarStringC13Complex q (2 * N + 3) 1 *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N + 1)))
        Filter.atTop (nhds 0) := by
  set C := max ‖(w : ℂ)‖ ‖(w⁻¹ : ℂˣ).val‖ + 1
  have hbase : Summable fun r : ℕ ↦ ‖q‖ ^ (r ^ 2) * (4 * C ^ 2) ^ r :=
    summable_norm_pow_sq_mul_const hq (B := 4 * C ^ 2) (by positivity)
  have hs_rem : Summable fun N : ℕ ↦ warnaarStringC13Complex q (2 * N + 3) 1 *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N + 1)) := by
    refine Summable.of_norm_bounded (hbase.mul_left (2 * C / ‖TauCeti.qPochhammerInf q q‖))
      fun N ↦ ?_
    rw [show (2 * (N : ℤ) + 3) = 2 * ((N + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      warnaarStringC13Complex_odd_one, norm_mul, norm_div, norm_pow]
    have hqle : ‖q‖ ^ ((N + 1) * (N + 1 + 1)) ≤ ‖q‖ ^ (N ^ 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    have hch := norm_eval₂_sl2Char_le w (2 * N + 1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hch
    have h4 : (2 * (N : ℝ) + 1 + 1) ≤ 2 * 4 ^ N := by
      exact_mod_cast (by have := two_mul_add_two_le_two_mul_four_pow N; omega :
        2 * N + 1 + 1 ≤ 2 * 4 ^ N)
    calc ‖q‖ ^ ((N + 1) * (N + 1 + 1)) / ‖TauCeti.qPochhammerInf q q‖ *
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N + 1))‖
        ≤ ‖q‖ ^ (N ^ 2) / ‖TauCeti.qPochhammerInf q q‖ * ((2 * 4 ^ N) * (C * (C ^ 2) ^ N)) := by
          gcongr; refine hch.trans ?_
          rw [pow_add C (2 * N) 1, pow_one, mul_comm _ C, ← pow_mul C 2 N]; gcongr
      _ = 2 * C / ‖TauCeti.qPochhammerInf q q‖ * (‖q‖ ^ (N ^ 2) * (4 * C ^ 2) ^ N) := by
          rw [mul_pow]; ring
  have hs_main : Summable fun r : ℕ ↦ branchingLambda1Complex q r *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1)) := by
    refine Summable.of_norm_bounded (hbase.mul_left (4 * C / ‖TauCeti.qPochhammerInf q q‖))
      fun r ↦ ?_
    rw [norm_mul, branchingLambda1Complex_def,
      show (2 * (r : ℤ) + 3) = 2 * ((r + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      warnaarStringC13Complex_odd_one, warnaarStringC13Complex_odd_one]
    have hq0 : ‖q‖ ^ (r * (r + 1)) ≤ ‖q‖ ^ (r ^ 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    have hq1 : ‖q‖ ^ ((r + 1) * (r + 1 + 1)) ≤ ‖q‖ ^ (r ^ 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    have hbn : ‖q ^ (r * (r + 1)) / TauCeti.qPochhammerInf q q -
        q ^ ((r + 1) * (r + 1 + 1)) / TauCeti.qPochhammerInf q q‖ ≤
        2 * (‖q‖ ^ (r ^ 2) / ‖TauCeti.qPochhammerInf q q‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, norm_pow, norm_pow]
      linarith [div_le_div_of_nonneg_right hq0 (norm_nonneg (TauCeti.qPochhammerInf q q)),
        div_le_div_of_nonneg_right hq1 (norm_nonneg (TauCeti.qPochhammerInf q q))]
    have hch := norm_eval₂_sl2Char_le w (2 * r + 1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hch
    have h4 : (2 * (r : ℝ) + 1 + 1) ≤ 2 * 4 ^ r := by
      exact_mod_cast (by have := two_mul_add_two_le_two_mul_four_pow r; omega :
        2 * r + 1 + 1 ≤ 2 * 4 ^ r)
    calc ‖q ^ (r * (r + 1)) / TauCeti.qPochhammerInf q q -
          q ^ ((r + 1) * (r + 1 + 1)) / TauCeti.qPochhammerInf q q‖ *
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1))‖
        ≤ (2 * (‖q‖ ^ (r ^ 2) / ‖TauCeti.qPochhammerInf q q‖)) *
          ((2 * 4 ^ r) * (C * (C ^ 2) ^ r)) := by
          gcongr; refine hch.trans ?_
          rw [pow_add C (2 * r) 1, pow_one, mul_comm _ C, ← pow_mul C 2 r]; gcongr
      _ = 4 * C / ‖TauCeti.qPochhammerInf q q‖ * (‖q‖ ^ (r ^ 2) * (4 * C ^ 2) ^ r) := by
          rw [mul_pow]; ring
  exact ⟨hs_main, hs_rem.tendsto_atTop_zero⟩

private lemma tendsto_sum_Icc_of_summable {g : ℤ → ℂ} (hg : Summable g) (a : ℤ) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(2 * (N : ℤ) + a)) (2 * N + a), g m)
      Filter.atTop (nhds (∑' m : ℤ, g m)) := by
  refine hg.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ?_)
  refine ⟨s.sup Int.natAbs + Int.natAbs a, fun N hN m hm ↦ Finset.mem_Icc.mpr ?_⟩
  have hle := Finset.le_sup (f := Int.natAbs) hm
  omega

private lemma eval₂_sl2Char_intCast_eq (w : ℂˣ) (d : ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ d) =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) w (sl2Char ℂ d) := by
  simp only [sl2Char_def, map_sum, LaurentPolynomial.eval₂_T]

/-- Complex analytic $V(\Lambda_0)$ character expansion without the modular prefactor
$q^{1/24}$ for $\lVert q \rVert < 1$ and $w \in \mathbb{C}^\times$. -/
theorem hasSum_warnaarStringC13Complex_chi0 {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) :
    HasSum
      (fun r : ℕ ↦ branchingLambda0Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r)))
      (∑' m : ℤ, warnaarStringC13Complex q m 0 * (w ^ (-m)).val) := by
  obtain ⟨hs_main, hrem⟩ := summable_branching_and_rem_even hq w
  have hs_int := summable_warnaarStringC13Complex_mul_zpow hq w (ℓ := 0) (by decide)
  have hB := tendsto_sum_Icc_of_summable hs_int 0
  have hA : Filter.Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (N + 1), branchingLambda0Complex q r *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r)))
      Filter.atTop (nhds (∑' r : ℕ, branchingLambda0Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r)))) :=
    hs_main.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hBR : Filter.Tendsto (fun N : ℕ ↦
      (∑ m ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        warnaarStringC13Complex q m 0 * (w ^ (-m)).val) -
      warnaarStringC13Complex q (2 * N + 2) 0 *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N)))
      Filter.atTop (nhds (∑' m : ℤ, warnaarStringC13Complex q m 0 * (w ^ (-m)).val)) := by
    simpa only [add_zero, sub_zero] using hB.sub hrem
  have heq : ∀ N : ℕ,
      (∑ r ∈ Finset.range (N + 1), branchingLambda0Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r))) =
      (∑ m ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        warnaarStringC13Complex q m 0 * (w ^ (-m)).val) -
      warnaarStringC13Complex q (2 * N + 2) 0 *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N)) := fun N ↦ by
    have hpol := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) w)
      (sum_branching_mul_sl2Char_even_gen (fun m ↦ warnaarStringC13Complex q m 0)
        (fun m ↦ warnaarStringC13Complex_neg q m 0)
        (fun m h ↦ warnaarStringC13Complex_eq_zero_of_mod_ne q h) N)
    simpa only [map_sum, map_sub, map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
      LaurentPolynomial.eval₂_T, branchingLambda0Complex_def, eval₂_sl2Char_intCast_eq] using hpol
  have hts : (∑' r : ℕ, branchingLambda0Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r))) =
      ∑' m : ℤ, warnaarStringC13Complex q m 0 * (w ^ (-m)).val :=
    tendsto_nhds_unique (hA.congr heq) hBR
  exact hts ▸ hs_main.hasSum

/-- Complex analytic $V(\Lambda_1)$ character expansion without the modular prefactor
$q^{-5/24}$ for $\lVert q \rVert < 1$ and $w \in \mathbb{C}^\times$. -/
theorem hasSum_warnaarStringC13Complex_chi1 {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) :
    HasSum
      (fun r : ℕ ↦ branchingLambda1Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1)))
      (∑' m : ℤ, warnaarStringC13Complex q m 1 * (w ^ (-m)).val) := by
  obtain ⟨hs_main, hrem⟩ := summable_branching_and_rem_odd hq w
  have hs_int := summable_warnaarStringC13Complex_mul_zpow hq w (ℓ := 1) le_rfl
  have hB := tendsto_sum_Icc_of_summable hs_int 1
  have hA : Filter.Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (N + 1), branchingLambda1Complex q r *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1)))
      Filter.atTop (nhds (∑' r : ℕ, branchingLambda1Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1)))) :=
    hs_main.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hBR : Filter.Tendsto (fun N : ℕ ↦
      (∑ m ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * N + 1),
        warnaarStringC13Complex q m 1 * (w ^ (-m)).val) -
      warnaarStringC13Complex q (2 * N + 3) 1 *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N + 1)))
      Filter.atTop (nhds (∑' m : ℤ, warnaarStringC13Complex q m 1 * (w ^ (-m)).val)) := by
    simpa only [sub_zero] using hB.sub hrem
  have heq : ∀ N : ℕ,
      (∑ r ∈ Finset.range (N + 1), branchingLambda1Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1))) =
      (∑ m ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * N + 1),
        warnaarStringC13Complex q m 1 * (w ^ (-m)).val) -
      warnaarStringC13Complex q (2 * N + 3) 1 *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * N + 1)) := fun N ↦ by
    have hpol := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) w)
      (sum_branching_mul_sl2Char_odd_gen (fun m ↦ warnaarStringC13Complex q m 1)
        (fun m ↦ warnaarStringC13Complex_neg q m 1)
        (fun m h ↦ warnaarStringC13Complex_eq_zero_of_mod_ne q h) N)
    simpa only [map_sum, map_sub, map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
      LaurentPolynomial.eval₂_T, branchingLambda1Complex_def, eval₂_sl2Char_intCast_eq] using hpol
  have hts : (∑' r : ℕ, branchingLambda1Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1))) =
      ∑' m : ℤ, warnaarStringC13Complex q m 1 * (w ^ (-m)).val :=
    tendsto_nhds_unique (hA.congr heq) hBR
  exact hts ▸ hs_main.hasSum

/-- **Complex $V(\Lambda_0)$ character expansion** (`HasSum` form) for $\lVert q \rVert < 1$ and
$w \in \mathbb{C}^\times$ (Appendix B, line 1799). -/
theorem hasSum_chi0Complex {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) :
    HasSum
      (fun r : ℕ ↦ q ^ (1 / 24 : ℂ) * (branchingLambda0Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r))))
      (warnaarChiComplex q w 0) := by
  have hpref : (warnaarPrefactorExp 0 : ℂ) = 1 / 24 := by
    rw [warnaarPrefactorExp_zero_and_one.1]; norm_num
  rw [warnaarChiComplex_def, hpref]
  exact (hasSum_warnaarStringC13Complex_chi0 hq w).mul_left (q ^ (1 / 24 : ℂ))

/-- **Complex $V(\Lambda_0)$ character expansion** (`tsum` form) for $\lVert q \rVert < 1$ and
$w \in \mathbb{C}^\times$ (Appendix B, line 1799). -/
theorem chi0Complex_eq_tsum_branching {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) :
    warnaarChiComplex q w 0 = q ^ (1 / 24 : ℂ) *
      ∑' r : ℕ, branchingLambda0Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r)) := by
  rw [← (hasSum_chi0Complex hq w).tsum_eq, tsum_mul_left]

/-- **Complex $V(\Lambda_1)$ character expansion** (`HasSum` form) for $\lVert q \rVert < 1$ and
$w \in \mathbb{C}^\times$ (Appendix B, line 1801). -/
theorem hasSum_chi1Complex {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) :
    HasSum
      (fun r : ℕ ↦ q ^ (-5 / 24 : ℂ) * (branchingLambda1Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1))))
      (warnaarChiComplex q w 1) := by
  have hpref : (warnaarPrefactorExp 1 : ℂ) = -5 / 24 := by
    rw [warnaarPrefactorExp_zero_and_one.2]; norm_num
  rw [warnaarChiComplex_def, hpref]
  exact (hasSum_warnaarStringC13Complex_chi1 hq w).mul_left (q ^ (-5 / 24 : ℂ))

/-- **Complex $V(\Lambda_1)$ character expansion** (`tsum` form) for $\lVert q \rVert < 1$ and
$w \in \mathbb{C}^\times$ (Appendix B, line 1801). -/
theorem chi1Complex_eq_tsum_branching {q : ℂ} (hq : ‖q‖ < 1) (w : ℂˣ) :
    warnaarChiComplex q w 1 = q ^ (-5 / 24 : ℂ) *
      ∑' r : ℕ, branchingLambda1Complex q r *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) w (sl2Char ℤ (2 * r + 1)) := by
  rw [← (hasSum_chi1Complex hq w).tsum_eq, tsum_mul_left]

end ComplexAffineCharacters

end Papers.arxiv_2412_19503
