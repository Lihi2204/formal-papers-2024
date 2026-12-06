module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "New
   harmonic number series", arXiv:2411.11849, https://arxiv.org/abs/2411.11849. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11849.TwoFactorSeries
public import Papers.arxiv_2411_11849.ThreeFactorSeries

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Section 4 Four-Factor Denominator Series (Lemma 5, Eq. (65), and Theorems 14–17)

Formalization of Section 4 of Adegoke–Frontczak (`arXiv:2411.11849v1`, lines 580–684):
- Lemma 5 (`Eq. (64)`, lines 580–588): `hasSum_one_div_fourFactor_mul_gammaChoose`,
  `tsum_one_div_fourFactor_mul_gammaChoose` on $\mathrm{Re}(z) > -3$, $z \neq -1, -2$.
- Eq. (65) (line 596): `hasSum_one_div_mul_add_three_mul_gammaChoose`,
  `tsum_one_div_mul_add_three_mul_gammaChoose` on $\mathrm{Re}(z) > -1$.
- Theorem 14 (lines 601–616): `hasSum_centralBinom_fourFactor`, `tsum_centralBinom_fourFactor`,
  and specializations `tsum_centralBinom_fourFactor_{zero,one,two}` ($m' = 0, 1, 2$).
- Theorem 15 (`Eqs. (70)–(72)`, lines 621–644):
  `hasSum_harmonicDiff_div_fourFactor_mul_gammaChoose`,
  `tsum_harmonicDiff_div_fourFactor_mul_gammaChoose`,
  `hasSum_genHarmonic_div_fourFactor_mul_gammaChoose`,
  `tsum_genHarmonic_div_fourFactor_mul_gammaChoose`, and `tsum_harmonic_div_fourFactor` ($z = 0$).
- Theorem 16 (lines 646–661): `hasSum_centralBinom_oddHarmonic_fourFactor`,
  `tsum_centralBinom_oddHarmonic_fourFactor`, and specializations ($m' = 0, 1$).
- Theorem 17 (lines 666–680): `hasSum_secondHarmonic_div_fourFactor_mul_gammaChoose`,
  `tsum_secondHarmonic_div_fourFactor_mul_gammaChoose`, and specializations at $z = 0$ and
  $z = -1/2$.

## Formalization Notes

In `arXiv:2411.11849v1` (lines 581, 622, 667), Lemma 5, Theorem 15, and Theorem 17 are stated
for $z \in \mathbb{C} \setminus \mathbb{Z}^-$,
whereas the four-factor reciprocal binomial series converge on $\mathrm{Re}(z) > -3$ with
$z \neq -1$ and $z \neq -2$ (and Eq. (65) converges on
$\mathrm{Re}(z) > -1$).
-/

public section

namespace Papers.arxiv_2411_11849

open Complex Filter Finset Set
open scoped Topology

/-! ### Telescoping Tail Estimate and Sums on $\mathrm{Re}(z) > -1$ -/

private lemma nonpole_of_neg_three_lt_re {z : ℂ} (hz : -3 < z.re) (hz1 : z ≠ -1)
    (hz2 : z ≠ -2) (k : ℕ) : z + (k : ℂ) + 1 ≠ 0 := by
  rcases k with _ | _ | k
  · intro h; apply hz1; linear_combination h
  · intro h; apply hz2; push_cast at h; linear_combination h
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma forall_neg_three_lt_re_of_step {P : ℂ → Prop}
    (hbase : ∀ {z : ℂ}, -1 < z.re → P z)
    (hstep : ∀ {w : ℂ}, -3 < (w - 1).re → w ≠ 0 →
      (∀ k : ℕ, w + (k : ℂ) + 1 ≠ 0) → P w → P (w - 1))
    {z : ℂ} (hz : -3 < z.re) (hz1 : z ≠ -1) (hz2 : z ≠ -2) : P z := by
  by_cases h1 : -1 < z.re
  · exact hbase h1
  · let w : ℂ := z + 1
    have hw0 : w ≠ 0 := fun h ↦ hz1 (by linear_combination h)
    have hw1 : w ≠ -1 := fun h ↦ hz2 (by linear_combination h)
    have hw2 : w ≠ -2 := fun h ↦ by
      have hre := congrArg Complex.re h; dsimp [w] at hre; linarith
    have hw_np : ∀ k : ℕ, w + (k : ℂ) + 1 ≠ 0 :=
      nonpole_of_neg_three_lt_re
        (by simp only [w, Complex.add_re, Complex.one_re]; linarith) hw1 hw2
    have hw_sub : -3 < (w - 1).re := by
      simp only [w, Complex.sub_re, Complex.add_re, Complex.one_re]; linarith
    by_cases h2 : -2 < z.re
    · have hw_re : -1 < w.re := by simp only [w, Complex.add_re, Complex.one_re]; linarith
      simpa [w] using hstep hw_sub hw0 hw_np (hbase hw_re)
    · let u : ℂ := w + 1
      have hu_re : -1 < u.re := by simp only [u, w, Complex.add_re, Complex.one_re]; linarith
      have hu0 : u ≠ 0 := fun h ↦ hw1 (by linear_combination h)
      have hu_sub : -3 < (u - 1).re := by
        simp only [u, w, Complex.sub_re, Complex.add_re, Complex.one_re]; linarith
      have hPw : P w := by
        simpa [u] using hstep hu_sub hu0 (not_neg_natCast_of_neg_one_lt_re hu_re) (hbase hu_re)
      simpa [w] using hstep hw_sub hw0 hw_np hPw

private lemma norm_inv_fourFactor_le (m : ℕ) :
    ‖(1 : ℂ) /
        (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ))‖ ≤
      1 / (((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast, Complex.norm_natCast]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])

private lemma inv_gammaChoose_succ_eq (m : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    (gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))⁻¹ =
      ((m : ℂ) + 1) / (z + (m : ℂ) + 1) * (gammaChoose ((m : ℂ) + z) (m : ℂ))⁻¹ := by
  simpa only [one_div] using inv_gammaChoose_natCast_add_succ m hz

private lemma summable_norm_div_gammaChoose_of_le {z : ℂ} {f g : ℕ → ℂ}
    (hg : Summable (fun m ↦
      ‖g m / gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)‖))
    (hfg : ∀ m : ℕ, ‖f m‖ ≤ ‖g m‖) :
    Summable (fun m ↦ ‖f m / gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hg
  rw [norm_div, norm_div]
  exact div_le_div_of_nonneg_right (hfg m) (norm_nonneg _)

/-- **Lemma 5** on $\mathrm{Re}(z) > -1$:
$$\sum_{n=1}^\infty \frac{1}{n(n + 1)(n + 2)(n + 3)\binom{n + z}{n}} =
\frac{1}{12}z(z + 1)(z + 2)\left(H_z^{(2)} - \zeta(2)\right) + \frac{z^2}{12} + \frac{5z}{24} +
\frac{1}{18}.$$ -/
theorem hasSum_one_div_fourFactor_mul_gammaChoose_of_neg_one_lt_re {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((1 / 12 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 2 z - riemannZeta 2) +
        z ^ 2 / 12 + 5 * z / 24 + 1 / 18) := by
  have hnonpole := not_neg_natCast_of_neg_one_lt_re hz
  let c : ℕ → ℂ := fun k ↦
    1 / (((k + 2 : ℕ) : ℂ) * ((k + 3 : ℕ) : ℂ) * gammaChoose ((k : ℂ) + z) (k : ℂ))
  have hc0_val : c 0 = 1 / 6 := by
    dsimp [c]; rw [← one_div_mul_one_div, inv_gammaChoose_natCast_add_zero hnonpole]; norm_num
  have hstep : ∀ m : ℕ, c m - c (m + 1) =
      (z + 2) * (1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) -
      6 * (1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) := by
    intro m; dsimp [c]
    have hm1' : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    have hm2' : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    have hm3' : ((m + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 3 ≠ 0)
    have hm4' : ((m + 4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 4 ≠ 0)
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [inv_gammaChoose_succ_eq m hnonpole]
    rw [← one_div ((m + 1 : ℕ) : ℂ), ← one_div ((m + 2 : ℕ) : ℂ),
      ← one_div ((m + 3 : ℕ) : ℂ), ← one_div ((m + 4 : ℕ) : ℂ)]
    field_simp [hm1', hm2', hm3', hm4', hnonpole m]
    push_cast; ring
  have htele : HasSum (fun m : ℕ ↦ c m - c (m + 1)) (1 / 6 : ℂ) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart (N : ℕ) : (∑ m ∈ Finset.range N, (c m - c (m + 1))) = 1 / 6 - c N := by
        rw [Finset.sum_range_sub' c N, hc0_val]
      simp_rw [hpart]
      have hc0 : Tendsto c atTop (𝓝 0) := by
        have hrew : c = fun N : ℕ ↦
            (((N + 1 : ℕ) : ℂ) / (((N + 2 : ℕ) : ℂ) * ((N + 3 : ℕ) : ℂ))) *
              (1 / (((N + 1 : ℕ) : ℂ) * gammaChoose ((N : ℂ) + z) (N : ℂ))) := by
          ext N; dsimp [c]
          have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
          have hN2 : (N : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : N + 2 ≠ 0)
          have hN3 : (N : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : N + 3 ≠ 0)
          push_cast; field_simp [hN1, hN2, hN3]
        rw [hrew]
        have hrat : Tendsto (fun N : ℕ ↦
            ((N + 1 : ℕ) : ℂ) / (((N + 2 : ℕ) : ℂ) * ((N + 3 : ℕ) : ℂ))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm : (fun N : ℕ ↦
              ‖((N + 1 : ℕ) : ℂ) / (((N + 2 : ℕ) : ℂ) * ((N + 3 : ℕ) : ℂ))‖) =
              fun N : ℕ ↦ ((N : ℝ) + 1) / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
            ext N
            rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
              Complex.norm_natCast]
            push_cast; rfl
          rw [hnorm]
          refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_)
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop))
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        simpa using hrat.mul (tendsto_one_div_succ_mul_gammaChoose_zero hz)
      simpa using (tendsto_const_nhds (x := (1 / 6 : ℂ))).sub hc0
    · have hs3 := hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re hz
      have hs1 := (hs3.mul_left (z + 2)).summable.norm
      have hs2 := summable_norm_div_gammaChoose_of_le (z := z)
        (f := fun m ↦ 6 /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ)))
        (g := fun m ↦ 6 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)))
        ((hs3.mul_left 6).summable.norm.congr fun m ↦ by simp only [mul_one_div, div_div])
        fun m ↦ by
          simp only [norm_div, norm_mul, Complex.norm_natCast, norm_ofNat]
          have h123 : (0 : ℝ) <
              (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by positivity
          have hle := one_div_le_one_div_of_le h123 (show
              (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) ≤
                (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) *
                  ((m + 4 : ℕ) : ℝ)) by
            have hm4 : (1 : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
            nlinarith)
          simp only [one_div] at hle
          exact mul_le_mul_of_nonneg_left hle (by norm_num)
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ by rw [hstep m, sub_eq_add_neg]; exact (norm_add_le _ _).trans (by rw [norm_neg]))
        (hs1.add (hs2.congr fun m ↦ by simp only [div_div, mul_one_div]))
  have hsub :=
    (((hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re hz).mul_left (z + 2)).sub
      htele).mul_left (1 / 6 : ℂ)
  rw [show (1 / 6 : ℂ) * ((z + 2) *
      ((1 / 2 : ℂ) * z * (z + 1) * (genHarmonic 2 z - riemannZeta 2) + z / 2 + 1 / 4) - 1 / 6) =
      (1 / 12 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 2 z - riemannZeta 2) +
        z ^ 2 / 12 + 5 * z / 24 + 1 / 18 by ring] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  rw [hstep m]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-! ### Shift Extension to $\mathrm{Re}(z) > -3, z \neq -1, -2$, Lemma 5, and Eq. (63) -/

private lemma inv_gammaChoose_sub_one_eq (n : ℕ) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ∀ k : ℕ, w + (k : ℂ) + 1 ≠ 0) :
    (gammaChoose ((n : ℂ) + (w - 1)) (n : ℂ))⁻¹ =
      (1 + (n : ℂ) / w) * (gammaChoose ((n : ℂ) + w) (n : ℂ))⁻¹ := by
  have hw_sub : ∀ k : ℕ, (w - 1) + (k : ℂ) + 1 ≠ 0 := by
    intro k; rcases k with _ | k
    · rw [Nat.cast_zero, add_zero, sub_add_cancel]; exact hw0
    · intro h; apply hw k; push_cast at h ⊢; linear_combination h
  simp only [← one_div]
  rw [inv_gammaChoose_natCast_add_eq_factorial_div_prod n hw_sub,
    inv_gammaChoose_natCast_add_eq_factorial_div_prod n hw]
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp : m + 1 ∉ Finset.Icc 1 m),
      Finset.prod_insert (by simp : m + 1 ∉ Finset.Icc 1 m), Nat.factorial_succ]
    have hwm : w + ((m : ℂ) + 1) ≠ 0 := fun h0 ↦ by
      have h := hw m; exact h (by linear_combination h0)
    have hwm0 : w + (m : ℂ) ≠ 0 := by
      intro h; apply hw_sub m; linear_combination h
    have hp2 : (∏ k ∈ Finset.Icc 1 m, (w + (k : ℂ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro k hk; rw [Finset.mem_Icc] at hk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      intro h; apply hw r; push_cast at h ⊢; linear_combination h
    push_cast
    rw [← div_mul_div_comm, ih]
    field_simp [hw0, hwm, hwm0, hp2]; ring

/-- **Lemma 5 (`Eq. (64)` of `arXiv:2411.11849v1`, lines 584–585)** in `HasSum` form on
its maximal domain $\mathrm{Re}(z) > -3$ with $z \neq -1$ and $z \neq -2$:
$$\sum_{n=1}^\infty \frac{1}{n(n + 1)(n + 2)(n + 3)\binom{n + z}{n}} =
\frac{1}{12}z(z + 1)(z + 2)\left(H_z^{(2)} - \zeta(2)\right) + \frac{z^2}{12} + \frac{5z}{24} +
\frac{1}{18}.$$ -/
theorem hasSum_one_div_fourFactor_mul_gammaChoose {z : ℂ} (hz : -3 < z.re) (hz1 : z ≠ -1)
    (hz2 : z ≠ -2) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((1 / 12 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 2 z - riemannZeta 2) +
        z ^ 2 / 12 + 5 * z / 24 + 1 / 18) := by
  refine forall_neg_three_lt_re_of_step
    (fun h ↦ hasSum_one_div_fourFactor_mul_gammaChoose_of_neg_one_lt_re h)
    (fun {w} hw_sub hw0 hw h4 ↦ ?_) hz hz1 hz2
  have hw_re : -2 < w.re := by rw [Complex.sub_re, Complex.one_re] at hw_sub; linarith
  have hw1 : w ≠ -1 := fun h ↦ by apply hw 0; linear_combination h
  have hh2 : genHarmonic 2 w = genHarmonic 2 (w - 1) + 1 / w ^ 2 := by
    have h := genHarmonic_eq_sub_one_add 2 fun j ↦ by
      rcases j with _ | j
      · rw [Nat.cast_zero, add_zero]; exact hw0
      · intro h; apply hw j; push_cast at h ⊢; linear_combination h
    rwa [show w ^ (2 : ℂ) = w ^ 2 by norm_cast] at h
  have hcomb := (h4.mul_left (1 - 3 / w)).add
    ((hasSum_one_div_threeFactor_mul_gammaChoose hw_re hw1).mul_left (1 / w))
  rw [show (1 - 3 / w) *
      ((1 / 12 : ℂ) * w * (w + 1) * (w + 2) * (genHarmonic 2 w - riemannZeta 2) +
        w ^ 2 / 12 + 5 * w / 24 + 1 / 18) +
      (1 / w) * ((1 / 2 : ℂ) * w * (w + 1) * (genHarmonic 2 w - riemannZeta 2) + w / 2 + 1 / 4) =
      (1 / 12 : ℂ) * (w - 1) * (w - 1 + 1) * (w - 1 + 2) *
        (genHarmonic 2 (w - 1) - riemannZeta 2) +
        (w - 1) ^ 2 / 12 + 5 * (w - 1) / 24 + 1 / 18 by
    rw [hh2]; field_simp [hw0]; ring] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hm3 : (m : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : m + 3 ≠ 0)
  have hm4 : (m : ℂ) + 4 ≠ 0 := by exact_mod_cast (by omega : m + 4 ≠ 0)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_gammaChoose_sub_one_eq (m + 1) hw0 hw]
  push_cast; field_simp [hw0, hm1, hm2, hm3, hm4]; ring

/-- **Lemma 5 (`Eq. (64)` of `arXiv:2411.11849v1`, lines 584–585)** in `tsum` form. -/
theorem tsum_one_div_fourFactor_mul_gammaChoose {z : ℂ} (hz : -3 < z.re) (hz1 : z ≠ -1)
    (hz2 : z ≠ -2) :
    (∑' m : ℕ,
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      (1 / 12 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 2 z - riemannZeta 2) +
        z ^ 2 / 12 + 5 * z / 24 + 1 / 18 :=
  (hasSum_one_div_fourFactor_mul_gammaChoose hz hz1 hz2).tsum_eq

/-- Auxiliary identity **Eq. (65) (line 596 of `arXiv:2411.11849v1`)** in
`HasSum` form for $\mathrm{Re}(z) > -1$:
$$\sum_{n=1}^\infty \frac{1}{n(n + 3)\binom{n + z}{n}} =
\frac{1}{6}z(z - 1)(z - 2)\left(H_z^{(2)} - \zeta(2)\right) + \frac{1}{6}z^2 - \frac{7}{12}z +
\frac{11}{18}.$$ -/
theorem hasSum_one_div_mul_add_three_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((1 / 6 : ℂ) * z * (z - 1) * (z - 2) * (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z ^ 2 - 7 / 12 * z + 11 / 18) := by
  have hcomb := ((hasSum_one_div_mul_add_one_gammaChoose hz).sub
    ((hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re hz).mul_left 2)).add
    ((hasSum_one_div_fourFactor_mul_gammaChoose_of_neg_one_lt_re hz).mul_left 2)
  rw [show z * (genHarmonic 2 z - riemannZeta 2) + 1 -
      2 * ((1 / 2 : ℂ) * z * (z + 1) * (genHarmonic 2 z - riemannZeta 2) + z / 2 + 1 / 4) +
      2 * ((1 / 12 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 2 z - riemannZeta 2) +
        z ^ 2 / 12 + 5 * z / 24 + 1 / 18) =
      (1 / 6 : ℂ) * z * (z - 1) * (z - 2) * (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z ^ 2 - 7 / 12 * z + 11 / 18 by ring] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hm3 : (m : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : m + 3 ≠ 0)
  have hm4 : (m : ℂ) + 4 ≠ 0 := by exact_mod_cast (by omega : m + 4 ≠ 0)
  simp only [div_eq_mul_inv, mul_inv_rev]; push_cast; field_simp [hm1, hm2, hm3, hm4]; ring

/-- Auxiliary identity **Eq. (65) (line 596)** in `tsum` form. -/
theorem tsum_one_div_mul_add_three_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      (1 / 6 : ℂ) * z * (z - 1) * (z - 2) * (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z ^ 2 - 7 / 12 * z + 11 / 18 :=
  (hasSum_one_div_mul_add_three_mul_gammaChoose hz).tsum_eq

/-! ### Theorem 14 and Half-Integer Specializations ($m' = 0, 1, 2$) -/

/-- **Theorem 14 of `arXiv:2411.11849v1` (lines 605–607)** in `HasSum` form: for
$m' \in \mathbb{N}$,
$$\sum_{n=1}^\infty \frac{2^{2n}}{n(n + 1)(n + 2)(n + 3)\binom{2(n + m')}{n + m'}\binom{n + m'}{m'}}
= \frac{1}{12\binom{2m'}{m'}}\left(m' - \frac{1}{2}\right)\left(m' + \frac{1}{2}\right)
\left(m' + \frac{3}{2}\right)\left(4 O_{m'}^{(2)} - 3\zeta(2)\right) +
\frac{1}{4\binom{2m'}{m'}}\left(\frac{m'^2}{3} + \frac{m'}{2} - \frac{1}{9}\right).$$ -/
theorem hasSum_centralBinom_fourFactor (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ)))
      ((1 / (12 * (Nat.centralBinom m' : ℂ))) *
          ((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2) * ((m' : ℂ) + 3 / 2) *
          (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) +
        (1 / (4 * (Nat.centralBinom m' : ℂ))) *
          ((m' : ℂ) ^ 2 / 3 + (m' : ℂ) / 2 - 1 / 9)) := by
  have hz : -1 < ((m' : ℂ) - 1 / 2).re := by
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) m']
  have hcb_ne : (Nat.centralBinom m' : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m').ne'
  have h := (hasSum_one_div_fourFactor_mul_gammaChoose_of_neg_one_lt_re hz).mul_left
    ((Nat.centralBinom m' : ℂ)⁻¹)
  have hh2 : genHarmonic 2 ((m' : ℂ) - 1 / 2) =
      -2 * riemannZeta 2 + 4 * oddGenHarmonic 2 (m' : ℂ) := by
    simpa using genHarmonic_two_intCast_sub_half (m' : ℤ)
  rw [show ((Nat.centralBinom m' : ℂ)⁻¹ *
      ((1 / 12 : ℂ) * ((m' : ℂ) - 1 / 2) * ((m' : ℂ) - 1 / 2 + 1) * ((m' : ℂ) - 1 / 2 + 2) *
        (genHarmonic 2 ((m' : ℂ) - 1 / 2) - riemannZeta 2) +
        ((m' : ℂ) - 1 / 2) ^ 2 / 12 + 5 * ((m' : ℂ) - 1 / 2) / 24 + 1 / 18)) =
      (1 / (12 * (Nat.centralBinom m' : ℂ))) *
        ((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2) * ((m' : ℂ) + 3 / 2) *
        (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) +
      (1 / (4 * (Nat.centralBinom m' : ℂ))) * ((m' : ℂ) ^ 2 / 3 + (m' : ℂ) / 2 - 1 / 9) by
    rw [hh2]; field_simp [hcb_ne]; ring] at h
  refine h.congr_fun fun m ↦ ?_
  rw [← one_div_mul_one_div, inv_gammaChoose_natCast_add_natCast_sub_half (m + 1) m']
  field_simp [hcb_ne]

/-- **Theorem 14 of `arXiv:2411.11849v1`** in `tsum` form. -/
theorem tsum_centralBinom_fourFactor (m' : ℕ) :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ))) =
      (1 / (12 * (Nat.centralBinom m' : ℂ))) *
          ((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2) * ((m' : ℂ) + 3 / 2) *
          (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) +
        (1 / (4 * (Nat.centralBinom m' : ℂ))) *
          ((m' : ℂ) ^ 2 / 3 + (m' : ℂ) / 2 - 1 / 9) :=
  (hasSum_centralBinom_fourFactor m').tsum_eq

/-- First specialization of Theorem 14 ($m' = 0$, line 612):
$$\sum_{n=1}^\infty \frac{2^{2n}}{n(n + 1)(n + 2)(n + 3)\binom{2n}{n}} =
\frac{\pi^2}{64} - \frac{1}{36}.$$ -/
theorem tsum_centralBinom_fourFactor_zero :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1) : ℂ))) =
      (Real.pi : ℂ) ^ 2 / 64 - 1 / 36 := by
  have h := tsum_centralBinom_fourFactor 0
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.centralBinom_zero,
    Nat.cast_zero, oddGenHarmonic_zero_right] at h
  rw [h, riemannZeta_two]; ring

/-- Second specialization of Theorem 14 ($m' = 1$, line 613):
$$\sum_{n=1}^\infty \frac{2^{2n}}{n(n + 1)^2(n + 2)(n + 3)\binom{2(n + 1)}{n + 1}} =
\frac{29}{72} - \frac{5\pi^2}{128}.$$ -/
theorem tsum_centralBinom_fourFactor_one :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 2) : ℂ))) =
      29 / 72 - 5 * (Real.pi : ℂ) ^ 2 / 128 := by
  have h := tsum_centralBinom_fourFactor 1
  rw [show (∑' m : ℕ,
      (2 : ℂ) ^ (2 * (m + 1)) /
        (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          (Nat.centralBinom (m + 1 + 1) : ℂ) * (((m + 1 + 1).choose 1) : ℂ))) =
    ∑' m : ℕ,
      (2 : ℂ) ^ (2 * (m + 1)) /
        (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          (Nat.centralBinom (m + 2) : ℂ)) by
    refine tsum_congr fun m ↦ ?_; rw [show (m + 1 + 1).choose 1 = m + 2 by simp]; push_cast; ring,
    show oddGenHarmonic 2 ((1 : ℕ) : ℂ) = 1 by rw [oddGenHarmonic_natCast]; norm_num,
    show (Nat.centralBinom 1 : ℂ) = 2 by exact_mod_cast (by decide : Nat.centralBinom 1 = 2),
    Nat.cast_one, riemannZeta_two] at h
  linear_combination h

/-- Third specialization of Theorem 14 ($m' = 2$, line 614, with numerator $2^{2n + 1}$):
$$\sum_{n=1}^\infty \frac{2^{2n + 1}}{n(n + 1)^2(n + 2)^2(n + 3)\binom{2(n + 2)}{n + 2}} =
\frac{65}{72} - \frac{35\pi^2}{384}.$$ -/
theorem tsum_centralBinom_fourFactor_two :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1) + 1) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) ^ 2 *
            ((m + 4 : ℕ) : ℂ) * (Nat.centralBinom (m + 3) : ℂ))) =
      65 / 72 - 35 * (Real.pi : ℂ) ^ 2 / 384 := by
  have h := tsum_centralBinom_fourFactor 2
  have hodd2 : oddGenHarmonic 2 ((2 : ℕ) : ℂ) = 10 / 9 := by
    have h2 := oddGenHarmonic_natCast 2 2
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h2
    norm_num at h2; exact h2
  rw [show (∑' m : ℕ,
      (2 : ℂ) ^ (2 * (m + 1)) /
        (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          (Nat.centralBinom (m + 1 + 2) : ℂ) * (((m + 1 + 2).choose 2) : ℂ))) =
    ∑' m : ℕ,
      (2 : ℂ) ^ (2 * (m + 1) + 1) /
        (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) ^ 2 *
          ((m + 4 : ℕ) : ℂ) * (Nat.centralBinom (m + 3) : ℂ)) by
    refine tsum_congr fun m ↦ ?_
    simp only [Nat.add_assoc, Nat.reduceAdd]
    have hchNat : 2 * (m + 3).choose 2 = (m + 2) * (m + 3) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 3)).two_dvd]
      have : m + 3 - 1 = m + 2 := by omega
      rw [this, mul_comm]
    have hchC : (2 : ℂ) * (((m + 3).choose 2 : ℕ) : ℂ) =
        ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) := by exact_mod_cast hchNat
    have hcb_ne : (Nat.centralBinom (m + 3) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos _).ne'
    have hch' : (((m + 3).choose 2 : ℕ) : ℂ) =
        ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) / 2 := by
      rw [← hchC]; ring
    rw [pow_succ', hch']
    field_simp [hcb_ne,
      Nat.cast_ne_zero.mpr (by omega : m + 1 ≠ 0), Nat.cast_ne_zero.mpr (by omega : m + 2 ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : m + 3 ≠ 0), Nat.cast_ne_zero.mpr (by omega : m + 4 ≠ 0)],
    hodd2, show (Nat.centralBinom 2 : ℂ) = 6 by exact_mod_cast (by decide : Nat.centralBinom 2 = 6),
    Nat.cast_ofNat, riemannZeta_two] at h
  linear_combination h

/-! ### Theorem 15 (`Eqs. (70) and (72)`) and Theorem 16 -/

private lemma hasDerivAt_genHarmonic_sub_zeta (r : ℕ) (hr : 1 ≤ r) {z : ℂ} (hz : -1 < z.re) :
    HasDerivAt (fun w : ℂ ↦ genHarmonic (r : ℂ) w - riemannZeta (r : ℂ))
      ((r : ℂ) * (riemannZeta ((r : ℂ) + 1) - genHarmonic ((r : ℂ) + 1) z)) z := by
  have hd := (hasDerivAt_genHarmonic (z := z) hr fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using
      not_neg_natCast_of_neg_one_lt_re hz j).sub_const (riemannZeta (r : ℂ))
  rwa [Nat.cast_add, Nat.cast_one] at hd

private lemma hasSum_harmonicDiff_fourFactor_of_neg_one_lt_re {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (-(z * (z + 2) / 4 + 1 / 6) * (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 3 z - riemannZeta 3) -
        z / 6 - 5 / 24) := by
  let a : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) * ((n : ℂ) + 3))
  let F : ℂ → ℂ := fun w ↦
    (1 / 12 : ℂ) * w * (w + 1) * (w + 2) * (genHarmonic 2 w - riemannZeta 2) +
      w ^ 2 / 12 + 5 * w / 24 + 1 / 18
  have ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := fun m ↦ by
    convert norm_inv_fourFactor_le m using 2; dsimp [a]; push_cast; ring
  have hF : ∀ w : ℂ, -1 < w.re →
      HasSum (fun m : ℕ ↦
        a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)) (F w) :=
    fun w hw ↦ (hasSum_one_div_fourFactor_mul_gammaChoose_of_neg_one_lt_re hw).congr_fun fun m ↦ by
      dsimp [a]; push_cast; rw [div_div]; ring
  have hd_poly : HasDerivAt (fun w : ℂ ↦ (1 / 12 : ℂ) * w * (w + 1) * (w + 2))
      (z * (z + 2) / 4 + 1 / 6) z :=
    (((((hasDerivAt_id' z).const_mul (1 / 12 : ℂ)).mul
      ((hasDerivAt_id' z).add_const 1)).mul
      ((hasDerivAt_id' z).add_const 2))).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hd_h2 := hasDerivAt_genHarmonic_sub_zeta 2 (by decide) hz
  have hd_F : HasDerivAt F
      (-(-(z * (z + 2) / 4 + 1 / 6) * (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 3 z - riemannZeta 3) -
        z / 6 - 5 / 24)) z :=
    ((((hd_poly.mul hd_h2).add ((hasDerivAt_pow 2 z).div_const (12 : ℂ))).add
      (((hasDerivAt_id' z).const_mul (5 : ℂ)).div_const (24 : ℂ))).add_const
      (1 / 18 : ℂ)).congr_deriv
      (by simp only [Nat.cast_ofNat]; norm_num; ring)
  have hd_series := (hasSum_deriv_tsum_div_gammaChoose zero_le_one ha hF hz).neg
  rw [hd_F.deriv, neg_neg] at hd_series
  refine hd_series.congr_fun fun m ↦ ?_
  dsimp [a]; push_cast; simp only [neg_neg, div_eq_mul_inv, mul_inv_rev]; ring

/-- Intermediate identity **Eq. (72) (lines 639–640 of `arXiv:2411.11849v1`)** in
`HasSum` form on $\mathrm{Re}(z) > -3$ with $z \neq -1, -2$:
$$\sum_{n=1}^\infty \frac{H_{n + z} - H_z}{n(n + 1)(n + 2)(n + 3)\binom{n + z}{n}} =
-\left(\frac{z(z + 2)}{4} + \frac{1}{6}\right)\left(H_z^{(2)} - \zeta(2)\right) +
\frac{1}{6}z(z + 1)(z + 2)\left(H_z^{(3)} - \zeta(3)\right) - \frac{z}{6} - \frac{5}{24}.$$ -/
theorem hasSum_harmonicDiff_div_fourFactor_mul_gammaChoose {z : ℂ} (hz : -3 < z.re)
    (hz1 : z ≠ -1) (hz2 : z ≠ -2) :
    HasSum
      (fun m : ℕ ↦
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (-(z * (z + 2) / 4 + 1 / 6) * (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 3 z - riemannZeta 3) -
        z / 6 - 5 / 24) := by
  refine forall_neg_three_lt_re_of_step
    (fun h ↦ hasSum_harmonicDiff_fourFactor_of_neg_one_lt_re h)
    (fun {w} hw_sub hw0 hw hd4 ↦ ?_) hz hz1 hz2
  have hw_re : -2 < w.re := by rw [Complex.sub_re, Complex.one_re] at hw_sub; linarith
  have hw1 : w ≠ -1 := fun h ↦ by apply hw 0; linear_combination h
  have hw2 : w ≠ -2 := fun h ↦ by apply hw 1; push_cast at h ⊢; linear_combination h
  have hw_nonpole : ∀ j : ℕ, w + (j : ℂ) ≠ 0 := fun j ↦ by
    rcases j with _ | j
    · rw [Nat.cast_zero, add_zero]; exact hw0
    · intro h; apply hw j; push_cast at h ⊢; linear_combination h
  have hh2 : genHarmonic 2 w = genHarmonic 2 (w - 1) + 1 / w ^ 2 := by
    have h := genHarmonic_eq_sub_one_add 2 hw_nonpole
    rwa [show w ^ (2 : ℂ) = w ^ 2 by norm_cast] at h
  have hh3 : genHarmonic 3 w = genHarmonic 3 (w - 1) + 1 / w ^ 3 := by
    have h := genHarmonic_eq_sub_one_add 3 hw_nonpole
    rwa [show w ^ (3 : ℂ) = w ^ 3 by norm_cast] at h
  have hcomb := (((hd4.mul_left (1 - 3 / w)).add
    ((hasSum_harmonicDiff_div_threeFactor_mul_gammaChoose hw_re hw1).mul_left (1 / w))).add
    ((hasSum_one_div_fourFactor_mul_gammaChoose (by linarith : -3 < w.re) hw1 hw2).mul_left
      (-3 / w ^ 2))).add
    ((hasSum_one_div_threeFactor_mul_gammaChoose hw_re hw1).mul_left (1 / w ^ 2))
  convert hcomb using 1
  · ext m
    have hhw1 : genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) =
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + (w - 1)) + 1 / (((m + 1 : ℕ) : ℂ) + w) := by
      have h := genHarmonic_eq_sub_one_add (z := ((m + 1 : ℕ) : ℂ) + w) 1 fun j h0 ↦ by
        have h' := hw (m + j); push_cast at h0 h'; exact h' (by linear_combination h0)
      rw [Complex.cpow_one] at h
      rwa [show ((m + 1 : ℕ) : ℂ) + w - 1 = ((m + 1 : ℕ) : ℂ) + (w - 1) by ring] at h
    have hhw0 : genHarmonic 1 w = genHarmonic 1 (w - 1) + 1 / w := by
      have h := genHarmonic_eq_sub_one_add (z := w) 1 hw_nonpole; simpa using h
    have hmw : ((m + 1 : ℕ) : ℂ) + w ≠ 0 := fun h0 ↦ by
      have h' := hw m; push_cast at h0 h'; exact h' (by linear_combination h0)
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 3 ≠ 0)
    have hm4 : ((m + 4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 4 ≠ 0)
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [inv_gammaChoose_sub_one_eq (m + 1) hw0 hw]
    simp only [← one_div]
    rw [hhw1, hhw0]
    field_simp [hw0, hmw, hm1, hm2, hm3, hm4]
    push_cast; ring
  · rw [hh2, hh3]; field_simp [hw0]; ring

/-- Intermediate identity **Eq. (72) (lines 639–640)** in `tsum` form. -/
theorem tsum_harmonicDiff_div_fourFactor_mul_gammaChoose {z : ℂ} (hz : -3 < z.re)
    (hz1 : z ≠ -1) (hz2 : z ≠ -2) :
    (∑' m : ℕ,
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      -(z * (z + 2) / 4 + 1 / 6) * (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 3 z - riemannZeta 3) -
        z / 6 - 5 / 24 :=
  (hasSum_harmonicDiff_div_fourFactor_mul_gammaChoose hz hz1 hz2).tsum_eq

/-- **Theorem 15 (`Eq. (70)` of `arXiv:2411.11849v1`, lines 625–627)** in `HasSum` form on
its maximal domain $\mathrm{Re}(z) > -3$ with $z \neq -1$ and $z \neq -2$:
$$\sum_{n=1}^\infty \frac{H_{n + z}}{n(n + 1)(n + 2)(n + 3)\binom{n + z}{n}} =
\left(\frac{1}{12}z(z + 1)(z + 2)H_z - \frac{z(z + 2)}{4} - \frac{1}{6}\right)
\left(H_z^{(2)} - \zeta(2)\right) +
\frac{1}{6}z(z + 1)(z + 2)\left(H_z^{(3)} - \zeta(3)\right) +
\left(\frac{z^2}{12} + \frac{5z}{24} + \frac{1}{18}\right)H_z - \frac{z}{6} - \frac{5}{24}.$$ -/
theorem hasSum_genHarmonic_div_fourFactor_mul_gammaChoose {z : ℂ} (hz : -3 < z.re)
    (hz1 : z ≠ -1) (hz2 : z ≠ -2) :
    HasSum
      (fun m : ℕ ↦
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (((1 / 12 : ℂ) * z * (z + 1) * (z + 2) * genHarmonic 1 z - z * (z + 2) / 4 - 1 / 6) *
          (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 3 z - riemannZeta 3) +
        (z ^ 2 / 12 + 5 * z / 24 + 1 / 18) * genHarmonic 1 z - z / 6 - 5 / 24) := by
  have hadd := (hasSum_harmonicDiff_div_fourFactor_mul_gammaChoose hz hz1 hz2).add
    ((hasSum_one_div_fourFactor_mul_gammaChoose hz hz1 hz2).mul_left (genHarmonic 1 z))
  convert hadd using 1 <;> (try ext m) <;> ring

/-- **Theorem 15 (`Eq. (70)` of `arXiv:2411.11849v1`, lines 625–627)** in `tsum` form. -/
theorem tsum_genHarmonic_div_fourFactor_mul_gammaChoose {z : ℂ} (hz : -3 < z.re)
    (hz1 : z ≠ -1) (hz2 : z ≠ -2) :
    (∑' m : ℕ,
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      (((1 / 12 : ℂ) * z * (z + 1) * (z + 2) * genHarmonic 1 z - z * (z + 2) / 4 - 1 / 6) *
          (genHarmonic 2 z - riemannZeta 2) +
        (1 / 6 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 3 z - riemannZeta 3) +
        (z ^ 2 / 12 + 5 * z / 24 + 1 / 18) * genHarmonic 1 z - z / 6 - 5 / 24) :=
  (hasSum_genHarmonic_div_fourFactor_mul_gammaChoose hz hz1 hz2).tsum_eq

/-- Specialization of Theorem 15 ($z = 0$, line 632 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{H_n}{n(n + 1)(n + 2)(n + 3)} = \frac{\pi^2}{36} - \frac{5}{24}.$$ -/
theorem tsum_harmonic_div_fourFactor :
    (∑' m : ℕ,
        (harmonic (m + 1) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ))) =
      (Real.pi : ℂ) ^ 2 / 36 - 5 / 24 := by
  have h := tsum_genHarmonic_div_fourFactor_mul_gammaChoose (z := 0) (by norm_num) (by norm_num)
    (by norm_num)
  have hchoose_self : ∀ m : ℕ, gammaChoose ((m + 1 : ℕ) : ℂ) ((m + 1 : ℕ) : ℂ) = 1 := fun m ↦ by
    simpa using gammaChoose_natCast (m + 1) (m + 1)
  simp only [add_zero, genHarmonic_one_natCast, hchoose_self, mul_one, genHarmonic_zero_right,
    zero_mul, mul_zero] at h
  rw [h, riemannZeta_two]; ring

/-- **Theorem 16 of `arXiv:2411.11849v1` (lines 650–653)** in `HasSum` form: for
$m' \in \mathbb{N}$,
$$\sum_{n=1}^\infty \frac{2^{2n} O_{n + m'}}
{n(n + 1)(n + 2)(n + 3)\binom{2(n + m')}{n + m'}\binom{n + m'}{m'}} =
\frac{1}{2\binom{2m'}{m'}}\left(\frac{1}{6}\left(m' - \frac{1}{2}\right)
\left(m' + \frac{1}{2}\right)\left(m' + \frac{3}{2}\right)O_{m'} - \frac{m'^2}{4} -
\frac{m'}{4} + \frac{1}{48}\right)\left(4 O_{m'}^{(2)} - 3\zeta(2)\right) +
\frac{1}{12\binom{2m'}{m'}}\left(m' - \frac{1}{2}\right)\left(m' + \frac{1}{2}\right)
\left(m' + \frac{3}{2}\right)\left(8 O_{m'}^{(3)} - 7\zeta(3)\right) +
\frac{1}{2\binom{2m'}{m'}}\left(\frac{1}{36}\left(6m'^2 + 9m' - 2\right)O_{m'} - \frac{m'}{6} -
\frac{1}{8}\right).$$ -/
theorem hasSum_centralBinom_oddHarmonic_fourFactor (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 1 + m' : ℕ) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ)))
      ((1 / (2 * (Nat.centralBinom m' : ℂ))) *
          ((1 / 6 : ℂ) * ((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2) * ((m' : ℂ) + 3 / 2) *
            oddGenHarmonic 1 (m' : ℂ) - (m' : ℂ) ^ 2 / 4 - (m' : ℂ) / 4 + 1 / 48) *
          (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) +
        (1 / (12 * (Nat.centralBinom m' : ℂ))) *
          ((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2) * ((m' : ℂ) + 3 / 2) *
          (8 * oddGenHarmonic 3 (m' : ℂ) - 7 * riemannZeta 3) +
        (1 / (2 * (Nat.centralBinom m' : ℂ))) *
          ((1 / 36 : ℂ) * (6 * (m' : ℂ) ^ 2 + 9 * (m' : ℂ) - 2) * oddGenHarmonic 1 (m' : ℂ) -
            (m' : ℂ) / 6 - 1 / 8)) := by
  have hz : -1 < ((m' : ℂ) - 1 / 2).re := by
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) m']
  have hcb_ne : (Nat.centralBinom m' : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m').ne'
  have hh2 : genHarmonic 2 ((m' : ℂ) - 1 / 2) =
      -2 * riemannZeta 2 + 4 * oddGenHarmonic 2 (m' : ℂ) := by
    simpa using genHarmonic_two_intCast_sub_half (m' : ℤ)
  have hh3 : genHarmonic 3 ((m' : ℂ) - 1 / 2) =
      -6 * riemannZeta 3 + 8 * oddGenHarmonic 3 (m' : ℂ) := by
    have h3 := genHarmonic_succ_intCast_sub_half 2 (m' : ℤ)
    rw [Nat.cast_ofNat, show (2 : ℂ) + 1 = 3 by norm_num,
      show (2 : ℂ) ^ (2 + 1) = 8 by norm_num, genHarmonic_three_neg_one_half] at h3
    linear_combination h3
  have hdiff' :
      HasSum
        (fun m : ℕ ↦
          (2 : ℂ) ^ (2 * (m + 1)) *
            (oddGenHarmonic 1 ((m + 1 + m' : ℕ) : ℂ) - oddGenHarmonic 1 (m' : ℂ)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
              (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ)))
        ((1 / (2 * (Nat.centralBinom m' : ℂ))) *
          (-((((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 3 / 2)) / 4 + 1 / 6) *
              (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) +
            (1 / 6 : ℂ) * ((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2) * ((m' : ℂ) + 3 / 2) *
              (8 * oddGenHarmonic 3 (m' : ℂ) - 7 * riemannZeta 3) -
            ((m' : ℂ) - 1 / 2) / 6 - 5 / 24)) := by
    have hmul := (hasSum_harmonicDiff_fourFactor_of_neg_one_lt_re hz).mul_left
      ((2 * (Nat.centralBinom m' : ℂ))⁻¹)
    convert hmul using 1
    · ext m
      have hh1_m : genHarmonic 1 ((m' : ℂ) - 1 / 2) =
          2 * oddGenHarmonic 1 (m' : ℂ) - 2 * (Real.log 2 : ℂ) := by
        simpa using genHarmonic_one_intCast_sub_half (m' : ℤ)
      rw [show (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) -
              genHarmonic 1 ((m' : ℂ) - 1 / 2)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
              gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ)) =
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) -
              genHarmonic 1 ((m' : ℂ) - 1 / 2)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ))) *
            (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ)) by ring,
        inv_gammaChoose_natCast_add_natCast_sub_half (m + 1) m',
        show ((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2) =
          (((m + 1 + m' : ℕ) : ℤ) : ℂ) - 1 / 2 by push_cast; ring,
        genHarmonic_one_intCast_sub_half ((m + 1 + m' : ℕ) : ℤ), Int.cast_natCast (m + 1 + m'),
        hh1_m]
      field_simp [hcb_ne]; ring
    · rw [hh2, hh3]; field_simp [hcb_ne]; ring
  have hsum := hdiff'.add ((hasSum_centralBinom_fourFactor m').mul_left (oddGenHarmonic 1 (m' : ℂ)))
  convert hsum using 1
  · ext m; ring
  · field_simp [hcb_ne]; ring

/-- **Theorem 16 of `arXiv:2411.11849v1`** in `tsum` form. -/
theorem tsum_centralBinom_oddHarmonic_fourFactor (m' : ℕ) :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 1 + m' : ℕ) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m') : ℂ))) =
      (1 / (2 * (Nat.centralBinom m' : ℂ))) *
          ((1 / 6 : ℂ) * ((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2) * ((m' : ℂ) + 3 / 2) *
            oddGenHarmonic 1 (m' : ℂ) - (m' : ℂ) ^ 2 / 4 - (m' : ℂ) / 4 + 1 / 48) *
          (4 * oddGenHarmonic 2 (m' : ℂ) - 3 * riemannZeta 2) +
        (1 / (12 * (Nat.centralBinom m' : ℂ))) *
          ((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2) * ((m' : ℂ) + 3 / 2) *
          (8 * oddGenHarmonic 3 (m' : ℂ) - 7 * riemannZeta 3) +
        (1 / (2 * (Nat.centralBinom m' : ℂ))) *
          ((1 / 36 : ℂ) * (6 * (m' : ℂ) ^ 2 + 9 * (m' : ℂ) - 2) * oddGenHarmonic 1 (m' : ℂ) -
            (m' : ℂ) / 6 - 1 / 8) :=
  (hasSum_centralBinom_oddHarmonic_fourFactor m').tsum_eq

/-- First specialization of Theorem 16 ($m' = 0$, line 658):
$$\sum_{n=1}^\infty \frac{2^{2n} O_n}{n(n + 1)(n + 2)(n + 3)\binom{2n}{n}} =
\frac{7}{32}\,\zeta(3) - \frac{\pi^2}{192} - \frac{1}{16}.$$ -/
theorem tsum_centralBinom_oddHarmonic_fourFactor_zero :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1) : ℂ))) =
      7 / 32 * riemannZeta 3 - (Real.pi : ℂ) ^ 2 / 192 - 1 / 16 := by
  have h := tsum_centralBinom_oddHarmonic_fourFactor 0
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.centralBinom_zero,
    Nat.cast_zero, oddGenHarmonic_zero_right] at h
  rw [h, riemannZeta_two]; ring

/-- Second specialization of Theorem 16 ($m' = 1$, line 659):
$$\sum_{n=1}^\infty \frac{2^{2n} O_{n + 1}}{n(n + 1)^2(n + 2)(n + 3)\binom{2(n + 1)}{n + 1}} =
\frac{137}{288} + \frac{\pi^2}{48} - \frac{35}{64}\,\zeta(3).$$ -/
theorem tsum_centralBinom_oddHarmonic_fourFactor_one :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 2 : ℕ) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 2) : ℂ))) =
      137 / 288 + (Real.pi : ℂ) ^ 2 / 48 - 35 / 64 * riemannZeta 3 := by
  have h := tsum_centralBinom_oddHarmonic_fourFactor 1
  rw [show (∑' m : ℕ,
      (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 1 + 1 : ℕ) : ℂ) /
        (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          (Nat.centralBinom (m + 1 + 1) : ℂ) * (((m + 1 + 1).choose 1) : ℂ))) =
    ∑' m : ℕ,
      (2 : ℂ) ^ (2 * (m + 1)) * oddGenHarmonic 1 ((m + 2 : ℕ) : ℂ) /
        (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
          (Nat.centralBinom (m + 2) : ℂ)) by
    refine tsum_congr fun m ↦ ?_
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [show (m + 2).choose 1 = m + 2 by simp]; push_cast; ring,
    show oddGenHarmonic 1 ((1 : ℕ) : ℂ) = 1 by rw [oddGenHarmonic_natCast]; norm_num,
    show oddGenHarmonic 2 ((1 : ℕ) : ℂ) = 1 by rw [oddGenHarmonic_natCast]; norm_num,
    show oddGenHarmonic 3 ((1 : ℕ) : ℂ) = 1 by rw [oddGenHarmonic_natCast]; norm_num,
    show (Nat.centralBinom 1 : ℂ) = 2 by exact_mod_cast (by decide : Nat.centralBinom 1 = 2),
    Nat.cast_one, riemannZeta_two] at h
  linear_combination h

/-! ### Theorem 17 and Specializations ($z = 0$ and $z = -1/2$) -/

private noncomputable def fourFactorHarmonicDiffRhs (w : ℂ) : ℂ :=
  (-1 : ℂ) * (w * (w + 2) / 4 + 1 / 6) * (genHarmonic 2 w - riemannZeta 2) +
    (1 / 6 : ℂ) * w * (w + 1) * (w + 2) * (genHarmonic 3 w - riemannZeta 3) +
    (-1 : ℂ) * w / 6 - 5 / 24

private lemma hasDerivAt_secondHarmonic_fourFactor_rhs {z : ℂ} (hz : -1 < z.re) :
    HasDerivAt fourFactorHarmonicDiffRhs
      (-((1 / 2 : ℂ) * (z + 1) * (genHarmonic 2 z - riemannZeta 2) -
        (z * (z + 2) + 2 / 3) * (genHarmonic 3 z - riemannZeta 3) +
        (1 / 2 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 4 z - riemannZeta 4) + 1 / 6)) z := by
  have hd_h2 := hasDerivAt_genHarmonic_sub_zeta 2 (by decide) hz
  have hd_h3 := hasDerivAt_genHarmonic_sub_zeta 3 (by decide) hz
  have hd_c2 : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) * (w * (w + 2) / 4 + 1 / 6))
      (-(z + 1) / 2) z :=
    (((((hasDerivAt_id' z).mul ((hasDerivAt_id' z).add_const 2)).div_const
      (4 : ℂ)).add_const (1 / 6 : ℂ)).const_mul (-1 : ℂ)).congr_deriv (by ring)
  have hd_c3 : HasDerivAt (fun w : ℂ ↦ (1 / 6 : ℂ) * w * (w + 1) * (w + 2))
      (z * (z + 2) / 2 + 1 / 3) z :=
    (((((hasDerivAt_id' z).const_mul (1 / 6 : ℂ)).mul
      ((hasDerivAt_id' z).add_const 1)).mul
      ((hasDerivAt_id' z).add_const 2))).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hd_lin : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) * w / 6 - 5 / 24) (-1 / 6 : ℂ) z :=
    ((((hasDerivAt_id' z).const_mul (-1 : ℂ)).div_const (6 : ℂ)).sub_const
      (5 / 24 : ℂ)).congr_deriv (by ring)
  have hd_eq :
      ((((fun w : ℂ ↦ (-1 : ℂ) * (w * (w + 2) / 4 + 1 / 6)) *
            fun w : ℂ ↦ genHarmonic 2 w - riemannZeta 2) +
          (fun w : ℂ ↦ (1 / 6 : ℂ) * w * (w + 1) * (w + 2)) *
            fun w : ℂ ↦ genHarmonic 3 w - riemannZeta 3) +
        fun w : ℂ ↦ (-1 : ℂ) * w / 6 - 5 / 24) = fourFactorHarmonicDiffRhs := by
    ext w; dsimp [fourFactorHarmonicDiffRhs]; ring
  rw [← hd_eq]
  exact (((hd_c2.mul hd_h2).add (hd_c3.mul hd_h3)).add hd_lin).congr_deriv
    (by simp only [Nat.cast_ofNat]; norm_num; ring)

private lemma hasSum_secondHarmonic_fourFactor_of_neg_one_lt_re {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((1 / 2 : ℂ) * (z + 1) * (genHarmonic 2 z - riemannZeta 2) -
        (z * (z + 2) + 2 / 3) * (genHarmonic 3 z - riemannZeta 3) +
        (1 / 2 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 4 z - riemannZeta 4) + 1 / 6) := by
  let a : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) * ((n : ℂ) + 3))
  have ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := fun m ↦ by
    convert norm_inv_fourFactor_le m using 2; dsimp [a]; push_cast; ring
  have hG : ∀ w : ℂ, -1 < w.re →
      HasSum (fun m : ℕ ↦
        a (m + 1) * ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
          gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)))
        (fourFactorHarmonicDiffRhs w) := fun w hw ↦ by
    convert hasSum_harmonicDiff_fourFactor_of_neg_one_lt_re hw using 1
    · ext m; dsimp [a]; push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    · dsimp [fourFactorHarmonicDiffRhs]; ring
  have hd_series := hasSum_second_deriv_tsum_div_gammaChoose zero_le_one ha hG hz
  rw [(hasDerivAt_secondHarmonic_fourFactor_rhs hz).deriv, neg_neg] at hd_series
  refine hd_series.congr_fun fun m ↦ ?_
  dsimp [a]; push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma hasSum_secondHarmonic_threeFactor_nat_of_neg_two_lt_re {z : ℂ} (hz : -2 < z.re)
    (hz1 : z ≠ -1) :
    HasSum
      (fun m : ℕ ↦
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (genHarmonic 2 z - riemannZeta 2 - 2 * (2 * z + 1) * (genHarmonic 3 z - riemannZeta 3) +
        3 * z * (z + 1) * (genHarmonic 4 z - riemannZeta 4)) := by
  refine (hasSum_secondHarmonic_div_threeFactor_mul_gammaChoose hz hz1).congr_fun fun m ↦ ?_
  rw [gammaChoose_natCast_add_natCast (m + 1) z]

/-- **Theorem 17 of `arXiv:2411.11849v1` (lines 670–672)** in `HasSum` form on its maximal
domain $\mathrm{Re}(z) > -3$ with $z \neq -1$ and $z \neq -2$:
$$\sum_{n=1}^\infty \frac{(H_{n + z} - H_z)^2 + H_{n + z}^{(2)} - H_z^{(2)}}
{n(n + 1)(n + 2)(n + 3)\binom{n + z}{z}} =
\frac{1}{2}(z + 1)\left(H_z^{(2)} - \zeta(2)\right) -
\left(z(z + 2) + \frac{2}{3}\right)\left(H_z^{(3)} - \zeta(3)\right) +
\frac{1}{2}z(z + 1)(z + 2)\left(H_z^{(4)} - \zeta(4)\right) + \frac{1}{6}.$$ -/
theorem hasSum_secondHarmonic_div_fourFactor_mul_gammaChoose {z : ℂ} (hz : -3 < z.re)
    (hz1 : z ≠ -1) (hz2 : z ≠ -2) :
    HasSum
      (fun m : ℕ ↦
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) z))
      ((1 / 2 : ℂ) * (z + 1) * (genHarmonic 2 z - riemannZeta 2) -
        (z * (z + 2) + 2 / 3) * (genHarmonic 3 z - riemannZeta 3) +
        (1 / 2 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 4 z - riemannZeta 4) + 1 / 6) := by
  suffices h :
      HasSum
        (fun m : ℕ ↦
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
              (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
            (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
              gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
        ((1 / 2 : ℂ) * (z + 1) * (genHarmonic 2 z - riemannZeta 2) -
          (z * (z + 2) + 2 / 3) * (genHarmonic 3 z - riemannZeta 3) +
          (1 / 2 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 4 z - riemannZeta 4) + 1 / 6) by
    refine h.congr_fun fun m ↦ ?_; rw [gammaChoose_natCast_add_natCast (m + 1) z]
  refine forall_neg_three_lt_re_of_step
    (fun h ↦ hasSum_secondHarmonic_fourFactor_of_neg_one_lt_re h)
    (fun {w} hw_sub hw0 hw h2_4 ↦ ?_) hz hz1 hz2
  have hw_re : -2 < w.re := by rw [Complex.sub_re, Complex.one_re] at hw_sub; linarith
  have hw1 : w ≠ -1 := fun h ↦ by apply hw 0; linear_combination h
  have hw2 : w ≠ -2 := fun h ↦ by apply hw 1; push_cast at h ⊢; linear_combination h
  have hw_np : ∀ j : ℕ, w + (j : ℂ) ≠ 0 := fun j ↦ by
    rcases j with _ | j
    · rw [Nat.cast_zero, add_zero]; exact hw0
    · intro h; apply hw j; push_cast at h ⊢; linear_combination h
  have hh2 : genHarmonic 2 w = genHarmonic 2 (w - 1) + 1 / w ^ 2 := by
    have h := genHarmonic_eq_sub_one_add 2 hw_np
    rwa [show w ^ (2 : ℂ) = w ^ 2 by norm_cast] at h
  have hh3 : genHarmonic 3 w = genHarmonic 3 (w - 1) + 1 / w ^ 3 := by
    have h := genHarmonic_eq_sub_one_add 3 hw_np
    rwa [show w ^ (3 : ℂ) = w ^ 3 by norm_cast] at h
  have hh4 : genHarmonic 4 w = genHarmonic 4 (w - 1) + 1 / w ^ 4 := by
    have h := genHarmonic_eq_sub_one_add 4 hw_np
    rwa [show w ^ (4 : ℂ) = w ^ 4 by norm_cast] at h
  have hcomb := (((((h2_4.mul_left (1 - 3 / w)).add
    ((hasSum_secondHarmonic_threeFactor_nat_of_neg_two_lt_re hw_re hw1).mul_left (1 / w))).add
    ((hasSum_harmonicDiff_div_fourFactor_mul_gammaChoose
      (by linarith : -3 < w.re) hw1 hw2).mul_left (-6 / w ^ 2))).add
    ((hasSum_harmonicDiff_div_threeFactor_mul_gammaChoose hw_re hw1).mul_left (2 / w ^ 2))).add
    ((hasSum_one_div_fourFactor_mul_gammaChoose
      (by linarith : -3 < w.re) hw1 hw2).mul_left (-6 / w ^ 3))).add
    ((hasSum_one_div_threeFactor_mul_gammaChoose hw_re hw1).mul_left (2 / w ^ 3))
  convert hcomb using 1
  · ext m
    have hmw_np : ∀ j : ℕ, (((m + 1 : ℕ) : ℂ) + w) + (j : ℂ) ≠ 0 := fun j h0 ↦ by
      have h' := hw (m + j); push_cast at h0 h'; exact h' (by linear_combination h0)
    have h1_nm := genHarmonic_eq_sub_one_add (z := ((m + 1 : ℕ) : ℂ) + w) 1 hmw_np
    have h1_0 := genHarmonic_eq_sub_one_add (z := w) 1 hw_np
    have h2_nm : genHarmonic 2 (((m + 1 : ℕ) : ℂ) + w) =
        genHarmonic 2 (((m + 1 : ℕ) : ℂ) + w - 1) + 1 / (((m + 1 : ℕ) : ℂ) + w) ^ 2 := by
      have h := genHarmonic_eq_sub_one_add (z := ((m + 1 : ℕ) : ℂ) + w) 2 hmw_np
      rwa [show (((m + 1 : ℕ) : ℂ) + w) ^ (2 : ℂ) = (((m + 1 : ℕ) : ℂ) + w) ^ 2 by
        norm_cast] at h
    have h2_0 : genHarmonic 2 w = genHarmonic 2 (w - 1) + 1 / w ^ 2 := by
      have h := genHarmonic_eq_sub_one_add (z := w) 2 hw_np
      rwa [show w ^ (2 : ℂ) = w ^ 2 by norm_cast] at h
    rw [Complex.cpow_one] at h1_nm h1_0
    have harg : ((m + 1 : ℕ) : ℂ) + w - 1 = ((m + 1 : ℕ) : ℂ) + (w - 1) := by ring
    rw [harg] at h1_nm h2_nm
    have hmw : ((m + 1 : ℕ) : ℂ) + w ≠ 0 := fun h0 ↦ by
      have h' := hw m; push_cast at h0 h'; exact h' (by linear_combination h0)
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 3 ≠ 0)
    have hm4 : ((m + 4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 4 ≠ 0)
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [inv_gammaChoose_sub_one_eq (m + 1) hw0 hw]
    simp only [← one_div]
    rw [h1_nm, h1_0, h2_nm, h2_0]
    field_simp [hw0, hmw, pow_ne_zero 2 hmw, hm1, hm2, hm3, hm4]
    push_cast; ring
  · rw [hh2, hh3, hh4]; field_simp [hw0]; ring

/-- **Theorem 17 of `arXiv:2411.11849v1` (lines 670–672)** in `tsum` form. -/
theorem tsum_secondHarmonic_div_fourFactor_mul_gammaChoose {z : ℂ} (hz : -3 < z.re)
    (hz1 : z ≠ -1) (hz2 : z ≠ -2) :
    (∑' m : ℕ,
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) z)) =
      (1 / 2 : ℂ) * (z + 1) * (genHarmonic 2 z - riemannZeta 2) -
        (z * (z + 2) + 2 / 3) * (genHarmonic 3 z - riemannZeta 3) +
        (1 / 2 : ℂ) * z * (z + 1) * (z + 2) * (genHarmonic 4 z - riemannZeta 4) + 1 / 6 :=
  (hasSum_secondHarmonic_div_fourFactor_mul_gammaChoose hz hz1 hz2).tsum_eq

/-- First specialization of Theorem 17 ($z = 0$, line 677 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{H_n^2 + H_n^{(2)}}{n(n + 1)(n + 2)(n + 3)} =
\frac{2}{3}\,\zeta(3) - \frac{\pi^2}{12} + \frac{1}{6}.$$ -/
theorem tsum_harmonic_sq_add_two_div_fourFactor :
    (∑' m : ℕ,
        ((harmonic (m + 1) : ℂ) ^ 2 + genHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ))) =
      2 / 3 * riemannZeta 3 - (Real.pi : ℂ) ^ 2 / 12 + 1 / 6 := by
  have h := tsum_secondHarmonic_div_fourFactor_mul_gammaChoose (z := 0) (by norm_num) (by norm_num)
    (by norm_num)
  have hchoose_zero : ∀ m : ℕ, gammaChoose ((m + 1 : ℕ) : ℂ) 0 = 1 := fun m ↦ by
    simpa [Nat.cast_zero] using gammaChoose_natCast (m + 1) 0
  simp only [add_zero, genHarmonic_one_natCast, genHarmonic_zero_right, sub_zero,
    hchoose_zero, mul_one, mul_zero, zero_mul] at h
  rw [h, riemannZeta_two]; ring

/-- Second specialization of Theorem 17 ($z = -1/2$, line 678 of `arXiv:2411.11849v1`):
$$\sum_{n=1}^\infty \frac{2^{2n}\left(O_n^2 + O_n^{(2)}\right)}
{n(n + 1)(n + 2)(n + 3)\binom{2n}{n}} =
\frac{\pi^4}{128} - \frac{\pi^2}{32} - \frac{7}{48}\,\zeta(3) + \frac{1}{24}.$$ -/
theorem tsum_centralBinom_oddHarmonic_sq_add_two_fourFactor :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) *
            (oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ) ^ 2 + oddGenHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1) : ℂ))) =
      (Real.pi : ℂ) ^ 4 / 128 - (Real.pi : ℂ) ^ 2 / 32 - 7 / 48 * riemannZeta 3 + 1 / 24 := by
  have h := congrArg ((1 / 4 : ℂ) * ·)
    (tsum_secondHarmonic_div_fourFactor_mul_gammaChoose (z := -1 / 2) (by norm_num) (by norm_num)
      (by norm_num))
  rw [show (1 / 4 : ℂ) *
      (∑' m : ℕ,
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + (-1 / 2)) - genHarmonic 1 (-1 / 2)) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + (-1 / 2)) - genHarmonic 2 (-1 / 2))) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + (-1 / 2)) (-1 / 2))) =
    ∑' m : ℕ,
      (2 : ℂ) ^ (2 * (m + 1)) *
        (oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ) ^ 2 + oddGenHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
        (Nat.centralBinom (m + 1) : ℂ)) by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    have hh1 : genHarmonic 1 (((m + 1 : ℕ) : ℂ) - 1 / 2) - genHarmonic 1 (-1 / 2) =
        2 * oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ) := by
      simpa using genHarmonic_sub_half_sub 1 ((m + 1 : ℕ) : ℂ)
    have hh2 : genHarmonic 2 (((m + 1 : ℕ) : ℂ) - 1 / 2) - genHarmonic 2 (-1 / 2) =
        4 * oddGenHarmonic 2 ((m + 1 : ℕ) : ℂ) := by
      have h2 := genHarmonic_sub_half_sub 2 ((m + 1 : ℕ) : ℂ)
      rw [show (2 : ℂ) ^ 2 = 4 by norm_num] at h2; exact h2
    rw [← gammaChoose_natCast_add_natCast (m + 1) (-1 / 2 : ℂ),
      show ((m + 1 : ℕ) : ℂ) + (-1 / 2) = ((m + 1 : ℕ) : ℂ) - 1 / 2 by ring,
      hh1, hh2,
      show ((2 * oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ)) ^ 2 +
            4 * oddGenHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) - 1 / 2) ((m + 1 : ℕ) : ℂ)) =
        (((2 * oddGenHarmonic 1 ((m + 1 : ℕ) : ℂ)) ^ 2 +
            4 * oddGenHarmonic 2 ((m + 1 : ℕ) : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) * ((m + 4 : ℕ) : ℂ))) *
          (1 / gammaChoose (((m + 1 : ℕ) : ℂ) - 1 / 2) ((m + 1 : ℕ) : ℂ)) by ring,
      inv_gammaChoose_natCast_sub_half (m + 1)]
    ring,
    (by have h2 := genHarmonic_neg_one_half (r := 2) (by decide)
        rw [Nat.cast_ofNat, show (2 - (2 : ℂ) ^ 2) = -2 by norm_num] at h2
        exact h2 : genHarmonic 2 (-1 / 2) = -2 * riemannZeta 2),
    genHarmonic_three_neg_one_half,
    genHarmonic_four_neg_one_half, riemannZeta_two, riemannZeta_four] at h
  rw [h]; ring
end Papers.arxiv_2411_11849
