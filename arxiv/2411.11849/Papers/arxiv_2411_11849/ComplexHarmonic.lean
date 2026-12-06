module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
"New harmonic number series", arXiv:2411.11849 (v1), https://arxiv.org/abs/2411.11849.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.LSeries.ComplexHurwitz
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.NumberTheory.LSeries.DirichletEta.Series
public import PaperLib.NumberTheory.Harmonic.OddHarmonic

/-!
# Complex Generalized Harmonic Numbers, Polygamma Relations, and Dirichlet Series

This module defines complex generalized harmonic numbers $H_z^{(m)}$ (`genHarmonic`) and complex odd
generalized harmonic numbers $O_z^{(m)}$ (`oddGenHarmonic`) of complex order $m \in \mathbb{C}$
following Section 1 of Adegoke–Frontczak (`arXiv:2411.11849v1`), and proves their series
representations on $\mathrm{Re}(m) > 0$, summability, reality on $\mathbb{R}$ at integer orders,
shift recurrences for all $m \in \mathbb{C}$, bridges to real harmonic numbers, digamma and
polygamma identities, complex analyticity and derivatives, and Dirichlet series and alternating
Dirichlet eta representations for the Riemann zeta function.

## Main declarations

- `genHarmonic`, `oddGenHarmonic`: complex generalized harmonic and odd generalized harmonic
  numbers of complex order $m \in \mathbb{C}$, with `_def_zero` / `_def_one` / `_def_succ` /
  `_eq_tsum` unfolding lemmas, unconditional summability on $\mathrm{Re}(m) > 0$
  (`summable_genHarmonicTerm`, `summable_oddGenHarmonicTerm`), reality on $\mathbb{R}$, origin
  vanishing, shift recurrences for all $m \in \mathbb{C}$, and bridges to `Harmonic.genHarmonic`,
  `Harmonic.oddHarmonic`, and `harmonic`.
- `genHarmonic_one_eq_digamma`, `hasSum_riemannZeta_sub_genHarmonic`,
  `tsum_one_div_nat_add_cpow_eq_riemannZeta_sub_genHarmonic`,
  `genHarmonic_eq_riemannZeta_add_polygamma`: digamma, Hurwitz zeta, and polygamma connections.
- `analyticAt_genHarmonic`, `differentiableAt_genHarmonic`, `hasDerivAt_genHarmonic`,
  `deriv_genHarmonic`: complex analyticity and derivatives of $z \mapsto H_z^{(r)}$ for $r \ge 1$.
- `riemannZeta_eq_tsum_one_div_nat_add_one_cpow`,
  `tendsto_sum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta`,
  `tendsto_sum_dirichletEtaTerm_eq_dirichletEta`,
  `tendsto_inv_one_sub_two_cpow_mul_sum_dirichletEtaTerm_riemannZeta`: Dirichlet series and
  alternating Dirichlet eta analytic continuation for $\zeta(s)$.

## Source correspondence

* `arXiv:2411.11849v1`:
  - Section 1: `genHarmonic`, `oddGenHarmonic`,
    `genHarmonic_eq_sub_one_add`, `genHarmonic_add_one`, `genHarmonic_natCast`,
    `oddGenHarmonic_natCast`, `genHarmonic_one_eq_digamma`,
    `genHarmonic_eq_riemannZeta_add_polygamma`, `riemannZeta_eq_tsum_one_div_nat_add_one_cpow`,
    `tendsto_inv_one_sub_two_cpow_mul_sum_dirichletEtaTerm_riemannZeta`.
  - Section 4: `genHarmonic_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11849

open Complex Filter Finset PaperLib.DirichletEta
open scoped Topology

/-! ### Complex Generalized and Odd Generalized Harmonic Numbers -/

/-- Complex generalized harmonic number $H_z^{(m)}$ of complex order $m \in \mathbb{C}$ at
$z \in \mathbb{C}$, defined by $\sum_{j=0}^\infty \bigl((j + 1)^{-1} - (j + z + 1)^{-1}\bigr)$
at $m = 1$ and $\zeta(m) - \zeta(m, z + 1)$ (`HurwitzZeta.complexHurwitzZeta`) for $m \ne 1$.
This agrees with $\sum_{j=0}^\infty \bigl((j + 1)^{-m} - (j + z + 1)^{-m}\bigr)$ whenever
$\mathrm{Re}(m) > 0$, evaluates to $z$ at $m = 0$, satisfies $H_0^{(m)} = 0$ and the shift
recurrence $H_z^{(m)} = H_{z - 1}^{(m)} + z^{-m}$ for all $m \in \mathbb{C}$ and
$z \in \mathbb{C} \setminus -\mathbb{N}$, and equals $\sum_{j=1}^n j^{-m}$ at $z = n \in
\mathbb{N}$. -/
noncomputable def genHarmonic (m z : ℂ) : ℂ :=
  if m = 1 then
    ∑' j : ℕ, (1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + z + 1))
  else
    riemannZeta m - HurwitzZeta.complexHurwitzZeta m (z + 1)

/-- Complex odd generalized harmonic number $O_z^{(m)}$ of complex order $m \in \mathbb{C}$ at
$z \in \mathbb{C}$, defined by
$O_z^{(m)} = 2^{-m}\bigl(H_{z - 1/2}^{(m)} - H_{-1/2}^{(m)}\bigr)$. This agrees with
$\sum_{j=0}^\infty \bigl((2j + 1)^{-m} - (2(j + z) + 1)^{-m}\bigr)$ whenever $\mathrm{Re}(m) > 0$,
evaluates to $z$ at $m = 0$, satisfies $O_0^{(m)} = 0$ and the shift recurrence
$O_z^{(m)} = O_{z - 1}^{(m)} + (2z - 1)^{-m}$, and equals $\sum_{j=1}^n (2j - 1)^{-m}$ at
$z = n \in \mathbb{N}$. -/
noncomputable def oddGenHarmonic (m z : ℂ) : ℂ :=
  (2 : ℂ) ^ (-m) * (genHarmonic m (z - 1 / 2) - genHarmonic m (-1 / 2))

/-- Definitional relation `O_z^{(m)} = 2^{-m} (H_{z - 1/2}^{(m)} - H_{-1/2}^{(m)})`. -/
theorem oddGenHarmonic_eq_two_cpow_neg_mul (m z : ℂ) :
    oddGenHarmonic m z = (2 : ℂ) ^ (-m) * (genHarmonic m (z - 1 / 2) - genHarmonic m (-1 / 2)) := by
  rw [oddGenHarmonic]

/-- Evaluation of `genHarmonic` at order `0`: `H_z^{(0)} = z`. -/
theorem genHarmonic_def_zero (z : ℂ) : genHarmonic 0 z = z := by
  simp only [genHarmonic, zero_ne_one, ↓reduceIte, riemannZeta_zero,
    HurwitzZeta.complexHurwitzZeta_zero_left]
  ring

/-- Definitional unfolding of `genHarmonic` at order `1`. -/
theorem genHarmonic_def_one (z : ℂ) :
    genHarmonic 1 z = ∑' j : ℕ, (1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + z + 1)) := by
  simp only [genHarmonic, ↓reduceIte]

/-- Evaluation of `oddGenHarmonic` at order `0`: `O_z^{(0)} = z`. -/
theorem oddGenHarmonic_def_zero (z : ℂ) : oddGenHarmonic 0 z = z := by
  rw [oddGenHarmonic, neg_zero, Complex.cpow_zero, one_mul,
    genHarmonic_def_zero, genHarmonic_def_zero]
  ring

private lemma two_mul_cpow (m w : ℂ) : ((2 : ℂ) * w) ^ m = (2 : ℂ) ^ m * w ^ m :=
  Complex.mul_cpow
    (by simpa [Complex.arg_ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] using
      Complex.arg_mem_Ioc w) m

private lemma two_cpow_neg_mul_inv_cpow (m w : ℂ) :
    (2 : ℂ) ^ (-m) * (1 / w ^ m) = 1 / ((2 : ℂ) * w) ^ m := by
  rw [two_mul_cpow m w, Complex.cpow_neg]
  ring

private lemma summable_one_div_nat_add_one_cpow {r : ℕ} (hr : 2 ≤ r) :
    Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + 1) ^ r) := by
  refine Summable.of_norm ?_
  refine (Harmonic.summable_one_div_nat_add_one_pow hr).congr fun j ↦ ?_
  have hcast : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_div, norm_one, norm_pow, hcast, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma summable_one_div_nat_add_cpow {r : ℕ} (hr : 2 ≤ r) (z : ℂ) :
    Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + z + 1) ^ r) := by
  refine Summable.of_norm ?_
  have hm : 1 ≤ r - 1 := by omega
  have hs := (summable_norm_polygamma_series hm (z + 1)).mul_left (((r - 1).factorial : ℝ)⁻¹)
  refine hs.congr fun j ↦ ?_
  have hr_eq : r - 1 + 1 = r := by omega
  have hden : (z + 1) + (j : ℂ) = (j : ℂ) + z + 1 := by ring
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    hr_eq, hden, norm_div, norm_one]
  have hne : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private lemma succPNat_injective : Function.Injective Nat.succPNat :=
  fun _ _ h ↦ Nat.succ.inj (Subtype.ext_iff.mp h)

/-- For every complex order `m` with `0 < m.re` and every `z : ℂ`, the paired series
`∑ (1 / (j + 1)^m - 1 / (j + z + 1)^m)` is summable. -/
theorem summable_genHarmonicTerm {m : ℂ} (hm : 0 < m.re) (z : ℂ) :
    Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + 1) ^ m - 1 / ((j : ℂ) + z + 1) ^ m) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · refine (summable_gaussSeries (z + 1)).congr fun j ↦ ?_
    simp only [Complex.cpow_one]
    congr 2; ring
  · have hrem := (HurwitzZeta.summable_complexHurwitzRem (M := 1)
      (by simp only [Nat.cast_one]; linarith) z).neg
    refine (hrem.comp_injective succPNat_injective).congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [Nat.succPNat_coe, Ring.choose_zero_right, pow_zero, mul_one, one_mul,
      Nat.cast_zero, sub_zero, Complex.cpow_neg, one_div]
    push_cast
    rw [show (j : ℂ) + 1 + z = (j : ℂ) + z + 1 by ring]
    ring

private lemma tendsto_nat_add_one_cpow_neg {m : ℂ} (hm : 0 < m.re) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ) + 1) ^ (-m)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ N : ℕ, ‖((N : ℂ) + 1) ^ (-m)‖ = ((N : ℝ) + 1) ^ (-m.re) := fun N ↦ by
    have hcast : (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  simp_rw [hnorm]
  have ht : Tendsto (fun x : ℝ ↦ x ^ (-m.re)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hm
  exact ht.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- For every complex order `m` with `0 < m.re` and every `z : ℂ`, `genHarmonic m z` equals the
convergent series `∑' j, (1 / (j + 1)^m - 1 / (j + z + 1)^m)`. -/
theorem genHarmonic_eq_tsum {m : ℂ} (hm : 0 < m.re) (z : ℂ) :
    genHarmonic m z =
      ∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ m - 1 / ((j : ℂ) + z + 1) ^ m) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [genHarmonic_def_one]
    refine tsum_congr fun j ↦ ?_
    simp only [Complex.cpow_one]
  · rw [genHarmonic]
    simp only [hm1, ↓reduceIte]
    have hhurw := HurwitzZeta.complexHurwitzZeta_eq_of_one_lt_re_add (M := 1)
      (by simp only [Nat.cast_one]; linarith) (z + 1)
    simp only [Finset.range_one, Finset.sum_singleton, HurwitzZeta.hurwitzBinomCoeff_zero,
      pow_zero, mul_one, Ring.choose_zero_right, Nat.cast_zero, sub_zero, one_mul] at hhurw
    have hs_rem := HurwitzZeta.summable_complexHurwitzRem (M := 1)
      (by simp only [Nat.cast_one]; linarith) (z + 1)
    have hts_neg :
        (∑' n : ℕ+, ((((n : ℕ) : ℂ) + (z + 1)) ^ (-m) - ((n : ℕ) : ℂ) ^ (-m))) =
          -(∑' n : ℕ+, (((n : ℕ) : ℂ) ^ (-m) - (((n : ℕ) : ℂ) + (z + 1)) ^ (-m))) := by
      rw [← tsum_neg]
      refine tsum_congr fun n ↦ by ring
    have h1 : riemannZeta m - HurwitzZeta.complexHurwitzZeta m (z + 1) =
        -(z + 1) ^ (-m) +
          ∑' n : ℕ+, (((n : ℕ) : ℂ) ^ (-m) - (((n : ℕ) : ℂ) + (z + 1)) ^ (-m)) := by
      rw [hhurw, hts_neg]
      ring
    rw [h1]
    have hts_eq :
        (∑' n : ℕ+, (((n : ℕ) : ℂ) ^ (-m) - (((n : ℕ) : ℂ) + (z + 1)) ^ (-m))) =
          ∑' j : ℕ, ((((j + 1 : ℕ) : ℂ) ^ (-m) - (((j + 1 : ℕ) : ℂ) + (z + 1)) ^ (-m))) := by
      let e : ℕ ≃ ℕ+ :=
        { toFun := Nat.succPNat
          invFun := fun n ↦ n - 1
          left_inv := fun j ↦ by simp
          right_inv := fun n ↦ PNat.eq (Nat.sub_add_cancel n.pos) }
      simpa [e] using (e.tsum_eq (fun n : ℕ+ ↦
        (((n : ℕ) : ℂ) ^ (-m) - (((n : ℕ) : ℂ) + (z + 1)) ^ (-m)))).symm
    rw [hts_eq]
    have hsumm_rem : Summable
        (fun j : ℕ ↦ (((j + 1 : ℕ) : ℂ) ^ (-m) - (((j + 1 : ℕ) : ℂ) + (z + 1)) ^ (-m))) := by
      refine (hs_rem.neg.comp_injective succPNat_injective).congr fun j ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Finset.range_one, Finset.sum_singleton]
      simp only [Nat.succPNat_coe, Ring.choose_zero_right, pow_zero, mul_one, one_mul,
        Nat.cast_zero, sub_zero]
      ring
    have hpart (N : ℕ) :
        (∑ j ∈ Finset.range (N + 1),
            (1 / ((j : ℂ) + 1) ^ m - 1 / ((j : ℂ) + z + 1) ^ m)) =
          -(z + 1) ^ (-m) +
            (∑ j ∈ Finset.range N,
              (((j + 1 : ℕ) : ℂ) ^ (-m) - (((j + 1 : ℕ) : ℂ) + (z + 1)) ^ (-m))) +
            ((N : ℂ) + 1) ^ (-m) := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ',
        Finset.sum_sub_distrib]
      simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one, Complex.cpow_neg, one_div]
      have hcong :
          (∑ x ∈ Finset.range N, (((x : ℂ) + 1 + (z + 1)) ^ m)⁻¹) =
            ∑ x ∈ Finset.range N, (((x : ℂ) + 1 + z + 1) ^ m)⁻¹ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring_nf
      rw [← hcong]
      ring
    have ht_lhs : Tendsto
        (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1),
          (1 / ((j : ℂ) + 1) ^ m - 1 / ((j : ℂ) + z + 1) ^ m))
        atTop (𝓝 (∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ m - 1 / ((j : ℂ) + z + 1) ^ m))) :=
      (summable_genHarmonicTerm hm z).hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)
    have ht_rhs : Tendsto
        (fun N : ℕ ↦ -(z + 1) ^ (-m) +
          (∑ j ∈ Finset.range N,
            (((j + 1 : ℕ) : ℂ) ^ (-m) - (((j + 1 : ℕ) : ℂ) + (z + 1)) ^ (-m))) +
          ((N : ℂ) + 1) ^ (-m))
        atTop
        (𝓝 (-(z + 1) ^ (-m) +
          (∑' j : ℕ, (((j + 1 : ℕ) : ℂ) ^ (-m) - (((j + 1 : ℕ) : ℂ) + (z + 1)) ^ (-m))) +
          0)) :=
      ((tendsto_const_nhds.add hsumm_rem.hasSum.tendsto_sum_nat).add
        (tendsto_nat_add_one_cpow_neg hm))
    simp_rw [← hpart] at ht_rhs
    simpa only [add_zero] using (tendsto_nhds_unique ht_lhs ht_rhs).symm

/-- Definitional unfolding of `genHarmonic` at successor integer order `r + 1`. -/
theorem genHarmonic_def_succ (r : ℕ) (z : ℂ) :
    genHarmonic ((r + 1 : ℕ) : ℂ) z =
      ∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ (r + 1) - 1 / ((j : ℂ) + z + 1) ^ (r + 1)) := by
  have hm : (0 : ℝ) < ((r + 1 : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast Nat.succ_pos r
  rw [genHarmonic_eq_tsum hm z]
  refine tsum_congr fun j ↦ ?_
  simp only [Complex.cpow_natCast]

/-- For every complex order `m` with `0 < m.re` and every `z : ℂ`, the paired series defining
`oddGenHarmonic m z` is summable. -/
theorem summable_oddGenHarmonicTerm {m : ℂ} (hm : 0 < m.re) (z : ℂ) :
    Summable (fun j : ℕ ↦ 1 / (2 * (j : ℂ) + 1) ^ m - 1 / (2 * ((j : ℂ) + z) + 1) ^ m) := by
  have hs := ((summable_genHarmonicTerm hm (z - 1 / 2)).sub
    (summable_genHarmonicTerm hm (-1 / 2))).mul_left ((2 : ℂ) ^ (-m))
  refine hs.congr fun j ↦ ?_
  have h1 : (j : ℂ) + (-1 / 2 : ℂ) + 1 = (j : ℂ) + 1 / 2 := by ring
  have h2 : (j : ℂ) + (z - 1 / 2) + 1 = (j : ℂ) + z + 1 / 2 := by ring
  have h3 : 2 * (j : ℂ) + 1 = 2 * ((j : ℂ) + 1 / 2) := by ring
  have h4 : 2 * ((j : ℂ) + z) + 1 = 2 * ((j : ℂ) + z + 1 / 2) := by ring
  rw [h1, h2, h3, h4, ← two_cpow_neg_mul_inv_cpow m ((j : ℂ) + 1 / 2),
    ← two_cpow_neg_mul_inv_cpow m ((j : ℂ) + z + 1 / 2)]
  ring

/-- For every complex order `m` with `0 < m.re` and every `z : ℂ`, `oddGenHarmonic m z` equals
the convergent series `∑' j, (1 / (2j + 1)^m - 1 / (2(j + z) + 1)^m)`. -/
theorem oddGenHarmonic_eq_tsum {m : ℂ} (hm : 0 < m.re) (z : ℂ) :
    oddGenHarmonic m z =
      ∑' j : ℕ, (1 / (2 * (j : ℂ) + 1) ^ m - 1 / (2 * ((j : ℂ) + z) + 1) ^ m) := by
  rw [oddGenHarmonic, genHarmonic_eq_tsum hm (z - 1 / 2), genHarmonic_eq_tsum hm (-1 / 2),
    ← (summable_genHarmonicTerm hm (z - 1 / 2)).tsum_sub (summable_genHarmonicTerm hm (-1 / 2)),
    ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have h1 : (j : ℂ) + (-1 / 2 : ℂ) + 1 = (j : ℂ) + 1 / 2 := by ring
  have h2 : (j : ℂ) + (z - 1 / 2) + 1 = (j : ℂ) + z + 1 / 2 := by ring
  have h3 : 2 * (j : ℂ) + 1 = 2 * ((j : ℂ) + 1 / 2) := by ring
  have h4 : 2 * ((j : ℂ) + z) + 1 = 2 * ((j : ℂ) + z + 1 / 2) := by ring
  rw [h1, h2, h3, h4, ← two_cpow_neg_mul_inv_cpow m ((j : ℂ) + 1 / 2),
    ← two_cpow_neg_mul_inv_cpow m ((j : ℂ) + z + 1 / 2)]
  ring

/-- Definitional unfolding of `oddGenHarmonic` at successor integer order `r + 1`. -/
theorem oddGenHarmonic_def_succ (r : ℕ) (z : ℂ) :
    oddGenHarmonic ((r + 1 : ℕ) : ℂ) z =
      ∑' j : ℕ, (1 / (2 * (j : ℂ) + 1) ^ (r + 1) - 1 / (2 * ((j : ℂ) + z) + 1) ^ (r + 1)) := by
  have hm : (0 : ℝ) < ((r + 1 : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast Nat.succ_pos r
  rw [oddGenHarmonic_eq_tsum hm z]
  refine tsum_congr fun j ↦ ?_
  simp only [Complex.cpow_natCast]

/-- For every `r : ℕ` and `x : ℝ`, `genHarmonic (r : ℂ) (x : ℂ)` equals the coercion of its real
part. -/
theorem coe_re_genHarmonic_ofReal (r : ℕ) (x : ℝ) :
    (((genHarmonic (r : ℂ) (x : ℂ)).re : ℝ) : ℂ) = genHarmonic (r : ℂ) (x : ℂ) := by
  cases r with
  | zero => simp [genHarmonic_def_zero]
  | succ r =>
    have hcast : (fun j : ℕ ↦ 1 / ((j : ℂ) + 1) ^ (r + 1) -
        1 / ((j : ℂ) + (x : ℂ) + 1) ^ (r + 1)) =
        fun j : ℕ ↦ ((1 / ((j : ℝ) + 1) ^ (r + 1) -
          1 / ((j : ℝ) + x + 1) ^ (r + 1) : ℝ) : ℂ) := by
      ext j; push_cast; rfl
    rw [genHarmonic_def_succ, hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- For every `r : ℕ` and `x : ℝ`, `genHarmonic (r : ℂ) (x : ℂ)` has zero imaginary part. -/
theorem genHarmonic_ofReal_im (r : ℕ) (x : ℝ) : (genHarmonic (r : ℂ) (x : ℂ)).im = 0 := by
  rw [← coe_re_genHarmonic_ofReal r x, Complex.ofReal_im]

/-- For every `r : ℕ` and `x : ℝ`, `oddGenHarmonic (r : ℂ) (x : ℂ)` equals the coercion of its
real part. -/
theorem coe_re_oddGenHarmonic_ofReal (r : ℕ) (x : ℝ) :
    (((oddGenHarmonic (r : ℂ) (x : ℂ)).re : ℝ) : ℂ) = oddGenHarmonic (r : ℂ) (x : ℂ) := by
  cases r with
  | zero => simp [oddGenHarmonic_def_zero]
  | succ r =>
    have hcast : (fun j : ℕ ↦ 1 / (2 * (j : ℂ) + 1) ^ (r + 1) -
        1 / (2 * ((j : ℂ) + (x : ℂ)) + 1) ^ (r + 1)) =
        fun j : ℕ ↦ ((1 / (2 * (j : ℝ) + 1) ^ (r + 1) -
          1 / (2 * ((j : ℝ) + x) + 1) ^ (r + 1) : ℝ) : ℂ) := by
      ext j; push_cast; rfl
    rw [oddGenHarmonic_def_succ, hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- For every `r : ℕ` and `x : ℝ`, `oddGenHarmonic (r : ℂ) (x : ℂ)` has zero imaginary part. -/
theorem oddGenHarmonic_ofReal_im (r : ℕ) (x : ℝ) : (oddGenHarmonic (r : ℂ) (x : ℂ)).im = 0 := by
  rw [← coe_re_oddGenHarmonic_ofReal r x, Complex.ofReal_im]

/-- At `z = 0`, `genHarmonic m 0 = 0` for every order `m : ℂ`. -/
@[simp, grind =]
theorem genHarmonic_zero_right (m : ℂ) : genHarmonic m 0 = 0 := by
  by_cases hm : m = 1
  · subst hm; simp [genHarmonic_def_one]
  · rw [genHarmonic]
    simp only [hm, ↓reduceIte, zero_add, HurwitzZeta.complexHurwitzZeta_one_right, sub_self]

/-- At `z = 0`, `oddGenHarmonic m 0 = 0` for every order `m : ℂ`. -/
@[simp, grind =]
theorem oddGenHarmonic_zero_right (m : ℂ) : oddGenHarmonic m 0 = 0 := by
  rw [oddGenHarmonic, zero_sub, neg_div, sub_self, mul_zero]

private lemma tendsto_one_div_add_nat_pow (w : ℂ) (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun N : ℕ ↦ 1 / (w + (N : ℂ)) ^ r) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : Tendsto (fun N : ℕ ↦ ‖w + (N : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun N : ℕ ↦ ?_)
      (tendsto_atTop_add_const_right atTop (-‖w‖) tendsto_natCast_atTop_atTop)
    simpa only [add_comm, Complex.norm_natCast, sub_eq_add_neg] using
      norm_sub_le_norm_add (N : ℂ) w
  have hpow : Tendsto (fun N : ℕ ↦ ‖w + (N : ℂ)‖ ^ r) atTop atTop :=
    (tendsto_pow_atTop (by omega : r ≠ 0)).comp hnorm
  simpa only [norm_div, norm_one, norm_pow] using tendsto_const_nhds.div_atTop hpow

private lemma tsum_telescope_inv_one {w : ℂ} (_hw : w ≠ 0) :
    (∑' j : ℕ, (1 / (w + (j : ℂ)) - 1 / (w + ((j + 1 : ℕ) : ℂ)))) = 1 / w := by
  have ht : Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.range N, (1 / (w + (j : ℂ)) - 1 / (w + ((j + 1 : ℕ) : ℂ))))
      atTop (𝓝 (1 / w)) := by
    have hpart (N : ℕ) :
        (∑ j ∈ Finset.range N, (1 / (w + (j : ℂ)) - 1 / (w + ((j + 1 : ℕ) : ℂ)))) =
          1 / w - 1 / (w + (N : ℂ)) := by
      simpa using Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (w + (j : ℂ))) N
    simp_rw [hpart, one_div]
    have hlim := (tendsto_const_nhds (x := w⁻¹)).sub
      (by simpa [pow_one, one_div] using tendsto_one_div_add_nat_pow w 1 (le_refl 1))
    rwa [sub_zero] at hlim
  have hsumm : Summable
      (fun j : ℕ ↦ 1 / (w + (j : ℂ)) - 1 / (w + ((j + 1 : ℕ) : ℂ))) := by
    have hs := (summable_genHarmonicTerm (m := 1) (by simp) w).sub
      (summable_genHarmonicTerm (m := 1) (by simp) (w - 1))
    refine hs.congr fun j ↦ ?_
    have h1 : (j : ℂ) + (w - 1) + 1 = w + (j : ℂ) := by ring
    have h2 : (j : ℂ) + w + 1 = w + ((j + 1 : ℕ) : ℂ) := by push_cast; ring
    simp only [Complex.cpow_one]
    rw [h1, h2]; ring
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat ht

/-- Backward shift recurrence `H_z^{(m)} = H_{z - 1}^{(m)} + 1 / z^m` for all `m : ℂ` and
`z ∉ -ℕ`. -/
theorem genHarmonic_eq_sub_one_add (m : ℂ) {z : ℂ} (hz : ∀ j : ℕ, z + (j : ℂ) ≠ 0) :
    genHarmonic m z = genHarmonic m (z - 1) + 1 / z ^ m := by
  by_cases hm : m = 1
  · subst hm
    have hz0 : z ≠ 0 := by simpa using hz 0
    have hsub := (summable_genHarmonicTerm (m := 1) (by simp) z).tsum_sub
      (summable_genHarmonicTerm (m := 1) (by simp) (z - 1))
    have hterm : (fun j : ℕ ↦
        (1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + z + 1)) -
        (1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + (z - 1) + 1))) =
        fun j : ℕ ↦ 1 / (z + (j : ℂ)) - 1 / (z + ((j + 1 : ℕ) : ℂ)) := by
      ext j
      have h1 : (j : ℂ) + (z - 1) + 1 = z + (j : ℂ) := by ring
      have h2 : (j : ℂ) + z + 1 = z + ((j + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h1, h2]; ring
    simp only [Complex.cpow_one] at hsub ⊢
    rw [genHarmonic_def_one, genHarmonic_def_one, ← sub_eq_iff_eq_add', ← hsub, hterm,
      tsum_telescope_inv_one hz0]
  · simp only [genHarmonic, hm, ↓reduceIte, sub_add_cancel]
    have ha : ∀ n : ℕ, (n : ℂ) + z ≠ 0 := fun n ↦ by
      simpa [add_comm] using hz n
    rw [HurwitzZeta.complexHurwitzZeta_add_one ha m, Complex.cpow_neg, one_div]
    ring

/-- Forward shift recurrence `H_{z + 1}^{(m)} = H_z^{(m)} + 1 / (z + 1)^m` for all `m : ℂ` and
`z + 1 ∉ -ℕ`. -/
theorem genHarmonic_add_one (m : ℂ) {z : ℂ} (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) :
    genHarmonic m (z + 1) = genHarmonic m z + 1 / (z + 1) ^ m := by
  have hz' : ∀ j : ℕ, (z + 1) + (j : ℂ) ≠ 0 := fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hz j
  simpa [add_sub_cancel_right] using genHarmonic_eq_sub_one_add m hz'

/-- Iterated shift identity
`H_{n + z}^{(m)} - H_z^{(m)} = ∑_{k < n} 1 / (k + 1 + z)^m` for all `m : ℂ` and
`z + 1 ∉ -ℕ`. -/
theorem genHarmonic_nat_add_sub (m : ℂ) (n : ℕ) {z : ℂ} (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) :
    genHarmonic m ((n : ℂ) + z) - genHarmonic m z =
      ∑ k ∈ Finset.range n, 1 / ((k : ℂ) + 1 + z) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : ∀ j : ℕ, ((n : ℂ) + z) + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
      have hj := hz (n + j)
      push_cast at hj ⊢
      simpa [add_assoc, add_left_comm, add_comm] using hj
    have hstep : ((n + 1 : ℕ) : ℂ) + z = ((n : ℂ) + z) + 1 := by push_cast; ring
    rw [hstep, genHarmonic_add_one m hzn, Finset.sum_range_succ, ← ih]
    have hden : ((n : ℂ) + z) + 1 = (n : ℂ) + 1 + z := by ring
    rw [hden]; ring

/-- Backward shift recurrence `O_z^{(m)} = O_{z - 1}^{(m)} + 1 / (2z - 1)^m` for all `m : ℂ`. -/
theorem oddGenHarmonic_eq_sub_one_add (m : ℂ) {z : ℂ}
    (hz : ∀ j : ℕ, 2 * (z + (j : ℂ)) - 1 ≠ 0) :
    oddGenHarmonic m z = oddGenHarmonic m (z - 1) + 1 / (2 * z - 1) ^ m := by
  have hz' : ∀ j : ℕ, (z - 1 / 2) + (j : ℂ) ≠ 0 := fun j h ↦
    hz j (by linear_combination 2 * h)
  have hshift := genHarmonic_eq_sub_one_add m hz'
  rw [oddGenHarmonic, oddGenHarmonic, show z - 1 - 1 / 2 = z - 1 / 2 - 1 by ring, hshift]
  have hmul : (2 : ℂ) ^ (-m) * (1 / (z - 1 / 2) ^ m) = 1 / (2 * z - 1) ^ m := by
    rw [two_cpow_neg_mul_inv_cpow]
    congr 2; ring
  rw [show genHarmonic m (z - 1 / 2 - 1) + 1 / (z - 1 / 2) ^ m - genHarmonic m (-1 / 2) =
    (genHarmonic m (z - 1 / 2 - 1) - genHarmonic m (-1 / 2)) + 1 / (z - 1 / 2) ^ m by ring,
    mul_add, hmul]

/-- Forward shift recurrence `O_{z + 1}^{(m)} = O_z^{(m)} + 1 / (2z + 1)^m` for all `m : ℂ`. -/
theorem oddGenHarmonic_add_one (m : ℂ) {z : ℂ} (hz : ∀ j : ℕ, 2 * (z + (j : ℂ)) + 1 ≠ 0) :
    oddGenHarmonic m (z + 1) = oddGenHarmonic m z + 1 / (2 * z + 1) ^ m := by
  have hz' : ∀ j : ℕ, 2 * ((z + 1) + (j : ℂ)) - 1 ≠ 0 := fun j ↦ by
    simpa [show 2 * ((z + 1) + (j : ℂ)) - 1 = 2 * (z + (j : ℂ)) + 1 by ring] using hz j
  have h := oddGenHarmonic_eq_sub_one_add m hz'
  rw [add_sub_cancel_right, show 2 * (z + 1) - 1 = 2 * z + 1 by ring] at h
  exact h

/-- Iterated shift identity
`O_{n + z}^{(m)} - O_z^{(m)} = ∑_{k < n} 1 / (2(k + z) + 1)^m` for all `m : ℂ`. -/
theorem oddGenHarmonic_nat_add_sub (m : ℂ) (n : ℕ) {z : ℂ}
    (hz : ∀ j : ℕ, 2 * (z + (j : ℂ)) + 1 ≠ 0) :
    oddGenHarmonic m ((n : ℂ) + z) - oddGenHarmonic m z =
      ∑ k ∈ Finset.range n, 1 / (2 * ((k : ℂ) + z) + 1) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : ∀ j : ℕ, 2 * (((n : ℂ) + z) + (j : ℂ)) + 1 ≠ 0 := fun j ↦ by
      have hj := hz (n + j)
      push_cast at hj ⊢
      simpa [add_assoc, add_left_comm, add_comm] using hj
    have hstep : ((n + 1 : ℕ) : ℂ) + z = ((n : ℂ) + z) + 1 := by push_cast; ring
    rw [hstep, oddGenHarmonic_add_one m hzn, Finset.sum_range_succ, ← ih]
    ring

/-- At a non-negative integer `n : ℕ` and any complex order `m : ℂ`,
`genHarmonic m (n : ℂ) = ∑ j ∈ Icc 1 n, 1 / j^m`. -/
theorem genHarmonic_natCast (m : ℂ) (n : ℕ) :
    genHarmonic m (n : ℂ) = ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℂ) ^ m := by
  have hz : ∀ j : ℕ, (0 : ℂ) + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
    rw [zero_add]; exact_mod_cast Nat.succ_ne_zero j
  have h := genHarmonic_nat_add_sub m n hz
  rw [add_zero, genHarmonic_zero_right, sub_zero] at h
  rw [h]
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    push_cast; simp only [add_zero]

/-- Bridge from `genHarmonic` at `n : ℕ` to `Harmonic.genHarmonic`. -/
@[simp, grind =]
theorem genHarmonic_natCast_eq_real (r n : ℕ) :
    genHarmonic (r : ℂ) (n : ℂ) = (Harmonic.genHarmonic n (r : ℝ) : ℂ) := by
  rw [genHarmonic_natCast, Harmonic.genHarmonic_natCast]
  push_cast
  simp only [Complex.cpow_natCast]

/-- At order `1` and `n : ℕ`, `genHarmonic 1 (n : ℂ)` equals `(harmonic n : ℂ)`. -/
theorem genHarmonic_one_natCast (n : ℕ) :
    genHarmonic 1 (n : ℂ) = (harmonic n : ℂ) := by
  rw [← Nat.cast_one, genHarmonic_natCast_eq_real, Nat.cast_one, Harmonic.genHarmonic_one,
    Complex.ofReal_ratCast]

/-- At a non-negative integer `n : ℕ` and any complex order `m : ℂ`,
`oddGenHarmonic m (n : ℂ) = ∑ j ∈ Icc 1 n, 1 / (2j - 1)^m`. -/
theorem oddGenHarmonic_natCast (m : ℂ) (n : ℕ) :
    oddGenHarmonic m (n : ℂ) = ∑ j ∈ Finset.Icc 1 n, 1 / (2 * (j : ℂ) - 1) ^ m := by
  have hz : ∀ j : ℕ, 2 * ((0 : ℂ) + (j : ℂ)) + 1 ≠ 0 := fun j ↦ by
    rw [zero_add]; exact_mod_cast Nat.succ_ne_zero (2 * j)
  have h := oddGenHarmonic_nat_add_sub m n hz
  rw [add_zero, oddGenHarmonic_zero_right, sub_zero] at h
  rw [h]
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    push_cast; ring_nf

/-- Bridge from `oddGenHarmonic` at `n : ℕ` to `Harmonic.oddHarmonic`. -/
@[simp, grind =]
theorem oddGenHarmonic_natCast_eq_real (r n : ℕ) :
    oddGenHarmonic (r : ℂ) (n : ℂ) = (Harmonic.oddHarmonic n (r : ℝ) : ℂ) := by
  rw [oddGenHarmonic_natCast, Harmonic.oddHarmonic_natCast]
  push_cast
  simp only [Complex.cpow_natCast]

/-! ### Digamma, Polygamma, and Analyticity of `genHarmonic` -/

/-- Digamma representation `H_z^{(1)} = ψ(z + 1) + γ` for `z + 1 ∉ -ℕ`. -/
theorem genHarmonic_one_eq_digamma {z : ℂ} (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) :
    genHarmonic 1 z = digamma (z + 1) + (Real.eulerMascheroniConstant : ℂ) := by
  have hz1 : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := fun m hm ↦
    hz m (by linear_combination hm)
  rw [digamma_eq_gaussSeries hz1, genHarmonic_def_one]
  have htsum : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + 1 + (n : ℂ)))) =
      ∑' j : ℕ, (1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + z + 1)) := by
    refine tsum_congr fun j ↦ ?_
    ring_nf
  rw [htsum]; ring

/-- For `r ≥ 2` and `z + 1 ∉ -ℕ`, the shifted Hurwitz series `∑_{j=0}^∞ 1 / (j + z + 1)^r`
has sum `ζ(r) - H_z^{(r)}`. -/
theorem hasSum_riemannZeta_sub_genHarmonic {r : ℕ} (hr : 2 ≤ r) {z : ℂ}
    (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) :
    HasSum (fun j : ℕ ↦ 1 / ((j : ℂ) + z + 1) ^ r)
      (riemannZeta (r : ℂ) - genHarmonic (r : ℂ) z) := by
  have hm : 1 ≤ r - 1 := by omega
  have hz1 : ∀ k : ℕ, (z + 1) + (k : ℂ) ≠ 0 := fun k ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (k : ℂ)] using hz k
  have hpoly := hasSum_polygamma hm hz1
  have hsumm : Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + z + 1) ^ r) := by
    refine (hpoly.summable.mul_left (((-1 : ℂ) ^ r * ((r - 1).factorial : ℂ))⁻¹)).congr
      fun j ↦ ?_
    have hr_eq : r - 1 + 1 = r := by omega
    have hden : z + 1 + (j : ℂ) = (j : ℂ) + z + 1 := by ring
    have hfac1 : ((r - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsgn : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hr_eq, hden]
    field_simp [hfac1, hsgn]
  have hre : 1 < (r : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < r)
  have hzeta : (∑' j : ℕ, 1 / ((j : ℂ) + 1) ^ r) = riemannZeta (r : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    exact tsum_congr fun j ↦ by rw [Complex.cpow_natCast]
  have hr_eq : r = (r - 1) + 1 := by omega
  have hsub := (summable_one_div_nat_add_one_cpow hr).tsum_sub hsumm
  have hgen : genHarmonic (r : ℂ) z =
      ∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ r - 1 / ((j : ℂ) + z + 1) ^ r) := by
    conv_lhs => rw [hr_eq, genHarmonic_def_succ]
    simp_rw [← hr_eq]
  rw [hgen, hsub, hzeta]
  simpa using hsumm.hasSum

/-- Value of the shifted Hurwitz series `∑_{j=0}^∞ 1 / (j + z + 1)^r = ζ(r) - H_z^{(r)}` for
`r ≥ 2`. -/
theorem tsum_one_div_nat_add_cpow_eq_riemannZeta_sub_genHarmonic {r : ℕ} (hr : 2 ≤ r) {z : ℂ}
    (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) :
    (∑' j : ℕ, 1 / ((j : ℂ) + z + 1) ^ r) = riemannZeta (r : ℂ) - genHarmonic (r : ℂ) z :=
  (hasSum_riemannZeta_sub_genHarmonic hr hz).tsum_eq

/-- Polygamma representation
`H_z^{(r)} = ζ(r) + ((-1)^(r - 1) / (r - 1)!) ψ^{(r - 1)}(z + 1)` for `r ≥ 2` and
`z + 1 ∉ -ℕ`. -/
theorem genHarmonic_eq_riemannZeta_add_polygamma {r : ℕ} (hr : 2 ≤ r) {z : ℂ}
    (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) :
    genHarmonic (r : ℂ) z = riemannZeta (r : ℂ) +
      ((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * polygamma (r - 1) (z + 1) := by
  have hm : 1 ≤ r - 1 := by omega
  have hz1 : ∀ k : ℕ, (z + 1) + (k : ℂ) ≠ 0 := fun k ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (k : ℂ)] using hz k
  have hpoly := (hasSum_polygamma hm hz1).mul_left
    ((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ))
  have hneg : HasSum (fun j : ℕ ↦ -(1 / ((j : ℂ) + z + 1) ^ r))
      (((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * polygamma (r - 1) (z + 1)) := by
    refine hpoly.congr_fun fun j ↦ ?_
    have hr_eq : r - 1 + 1 = r := by omega
    have hfac : ((r - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden : z + 1 + (j : ℂ) = (j : ℂ) + z + 1 := by ring
    have hsgn : (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ r = -1 := by
      have h2r : (r - 1) + r = 2 * (r - 1) + 1 := by omega
      rw [← pow_add, h2r, pow_succ, pow_mul]; norm_num
    rw [hr_eq, hden]
    have hcalc :
        ((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) *
            ((-1 : ℂ) ^ r * ((r - 1).factorial : ℂ) / ((j : ℂ) + z + 1) ^ r) =
          -(1 / ((j : ℂ) + z + 1) ^ r) := by
      calc
        ((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) *
            ((-1 : ℂ) ^ r * ((r - 1).factorial : ℂ) / ((j : ℂ) + z + 1) ^ r) =
            ((-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ r) *
              (((r - 1).factorial : ℂ) / ((r - 1).factorial : ℂ)) / ((j : ℂ) + z + 1) ^ r := by
            ring
        _ = -(1 / ((j : ℂ) + z + 1) ^ r) := by rw [hsgn, div_self hfac]; ring
    exact hcalc.symm
  have hsub := (hasSum_riemannZeta_sub_genHarmonic hr hz).neg
  have heq := hneg.unique hsub
  linear_combination -heq

private lemma isOpen_add_one_nonpole : IsOpen {w : ℂ | ∀ j : ℕ, w + ((j : ℂ) + 1) ≠ 0} := by
  have heq : {w : ℂ | ∀ j : ℕ, w + ((j : ℂ) + 1) ≠ 0} =
      (fun w : ℂ ↦ w + 1) ⁻¹' {u : ℂ | ∀ j : ℕ, u + (j : ℂ) ≠ 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor <;> intro h j <;> simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using h j
  rw [heq]
  exact isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)

/-- For `r ≥ 1`, `genHarmonic (r : ℂ)` is complex analytic at every `z` with `z + 1 ∉ -ℕ`. -/
@[fun_prop]
theorem analyticAt_genHarmonic {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) : AnalyticAt ℂ (genHarmonic (r : ℂ)) z := by
  have hz1 : ∀ j : ℕ, (z + 1) + (j : ℂ) ≠ 0 := fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hz j
  have hadd : AnalyticAt ℂ (fun w : ℂ ↦ w + 1) z := analyticAt_id.add analyticAt_const
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hdig : AnalyticAt ℂ
        (fun w : ℂ ↦ digamma (w + 1) + (Real.eulerMascheroniConstant : ℂ)) z := by
      have hp : AnalyticAt ℂ (polygamma 0) (z + 1) := analyticAt_polygamma 0 hz1
      have h0 : (fun w : ℂ ↦ digamma (w + 1) + (Real.eulerMascheroniConstant : ℂ)) =
          fun w : ℂ ↦ polygamma 0 (w + 1) + (Real.eulerMascheroniConstant : ℂ) := by
        ext w; rw [polygamma_zero]
      rw [h0]
      exact (AnalyticAt.comp (g := polygamma 0) (f := fun w : ℂ ↦ w + 1) hp hadd).add
        analyticAt_const
    refine hdig.congr ?_
    filter_upwards [isOpen_add_one_nonpole.mem_nhds hz] with w hw
    simpa only [Nat.cast_one] using (genHarmonic_one_eq_digamma hw).symm
  · have hpoly : AnalyticAt ℂ
        (fun w : ℂ ↦ riemannZeta (r : ℂ) +
          ((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * polygamma (r - 1) (w + 1)) z := by
      have hp : AnalyticAt ℂ (polygamma (r - 1)) (z + 1) := analyticAt_polygamma (r - 1) hz1
      exact analyticAt_const.add
        (analyticAt_const.mul (AnalyticAt.comp (g := polygamma (r - 1)) (f := fun w : ℂ ↦ w + 1)
          hp hadd))
    refine hpoly.congr ?_
    filter_upwards [isOpen_add_one_nonpole.mem_nhds hz] with w hw
    exact (genHarmonic_eq_riemannZeta_add_polygamma hr2 hw).symm

/-- For `r ≥ 1`, `genHarmonic (r : ℂ)` is complex differentiable at every `z` with
`z + 1 ∉ -ℕ`. -/
@[fun_prop]
theorem differentiableAt_genHarmonic {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) : DifferentiableAt ℂ (genHarmonic (r : ℂ)) z :=
  (analyticAt_genHarmonic hr hz).differentiableAt

/-- Complex derivative of `genHarmonic (r : ℂ)` for `r ≥ 1` and `z + 1 ∉ -ℕ`:
`(d/dz) H_z^{(r)} = r (ζ(r + 1) - H_z^{(r + 1)})`. -/
theorem hasDerivAt_genHarmonic {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) :
    HasDerivAt (genHarmonic (r : ℂ))
      ((r : ℂ) * (riemannZeta ((r + 1 : ℕ) : ℂ) - genHarmonic ((r + 1 : ℕ) : ℂ) z)) z := by
  have hz1 : ∀ j : ℕ, (z + 1) + (j : ℂ) ≠ 0 := fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hz j
  have hadd : HasDerivAt (fun w : ℂ ↦ w + 1) 1 z := by
    simpa using (hasDerivAt_id' z).add_const (1 : ℂ)
  have hr1 : genHarmonic ((r + 1 : ℕ) : ℂ) z = riemannZeta ((r + 1 : ℕ) : ℂ) +
      ((-1 : ℂ) ^ r / (r.factorial : ℂ)) * polygamma r (z + 1) := by
    simpa [Nat.add_sub_cancel] using
      genHarmonic_eq_riemannZeta_add_polygamma (r := r + 1) (by omega) hz
  have hd_poly : HasDerivAt (fun w : ℂ ↦ polygamma (r - 1) (w + 1))
      (polygamma r (z + 1)) z := by
    have hcomp := (differentiableAt_polygamma (r - 1) hz1).hasDerivAt.comp z hadd
    rw [mul_one, ← polygamma_succ, show r - 1 + 1 = r by omega] at hcomp
    exact hcomp
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hdig : HasDerivAt
        (fun w : ℂ ↦ digamma (w + 1) + (Real.eulerMascheroniConstant : ℂ))
        (polygamma 1 (z + 1)) z := by
      have h0 : (fun w : ℂ ↦ digamma (w + 1) + (Real.eulerMascheroniConstant : ℂ)) =
          fun w : ℂ ↦ polygamma 0 (w + 1) + (Real.eulerMascheroniConstant : ℂ) := by
        ext w; rw [polygamma_zero]
      rw [h0]
      simpa using hd_poly.add_const (Real.eulerMascheroniConstant : ℂ)
    have hcongr := hdig.congr_of_eventuallyEq <| by
      filter_upwards [isOpen_add_one_nonpole.mem_nhds hz] with w hw
      simpa only [Nat.cast_one] using genHarmonic_one_eq_digamma hw
    rw [Nat.cast_one]
    refine hcongr.congr_deriv ?_
    rw [hr1]; norm_num [Nat.factorial]
  · have hpoly : HasDerivAt
        (fun w : ℂ ↦ riemannZeta (r : ℂ) +
          ((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * polygamma (r - 1) (w + 1))
        (((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * polygamma r (z + 1)) z := by
      simpa using (hd_poly.const_mul ((-1 : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ))).const_add
        (riemannZeta (r : ℂ))
    have hcongr := hpoly.congr_of_eventuallyEq <| by
      filter_upwards [isOpen_add_one_nonpole.mem_nhds hz] with w hw
      exact genHarmonic_eq_riemannZeta_add_polygamma hr2 hw
    refine hcongr.congr_deriv ?_
    rw [hr1]
    have hfac : r.factorial = r * (r - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hr]
    have hsgn : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
      ring
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac0 : ((r - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, hsgn]; push_cast
    field_simp [hr0, hfac0]; ring

/-- Formula for `deriv (genHarmonic (r : ℂ)) z` when `r ≥ 1` and `z + 1 ∉ -ℕ`. -/
theorem deriv_genHarmonic {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0) :
    deriv (genHarmonic (r : ℂ)) z =
      (r : ℂ) * (riemannZeta ((r + 1 : ℕ) : ℂ) - genHarmonic ((r + 1 : ℕ) : ℂ) z) :=
  (hasDerivAt_genHarmonic hr hz).deriv

/-! ### Riemann Zeta Series and Alternating Dirichlet Eta Continuation -/

/-- Dirichlet series representation `ζ(s) = ∑_{n=0}^∞ 1 / (n + 1)^s` for `Re(s) > 1`. -/
theorem riemannZeta_eq_tsum_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

/-- On `Re(s) > 0` with `s ≠ 1`, the partial sums of the alternating Dirichlet series
`∑_{n < N} (-1)^n / (n + 1)^s` converge to `(1 - 2^(1 - s)) ζ(s)`. -/
theorem tendsto_sum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
  simpa only [dirichletEtaTerm_def] using tendsto_sum_dirichletEtaTerm_of_ne_one hs hs1

/-- On `Re(s) > 0`, the partial sums of `dirichletEtaTerm s` converge to `dirichletEta s`. -/
theorem tendsto_sum_dirichletEtaTerm_eq_dirichletEta {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, dirichletEtaTerm s n) atTop
      (𝓝 (dirichletEta s)) := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [dirichletEta_one]
    exact tendsto_sum_dirichletEtaTerm_one
  · rw [dirichletEta_eq_of_ne_one hs1]
    exact tendsto_sum_dirichletEtaTerm_of_ne_one hs hs1

/-- Analytic continuation of `ζ(s)` via the alternating Dirichlet eta series on `Re(s) > 0` when
`1 - 2^(1 - s) ≠ 0` (excluding `s = 1 + 2π i k / log 2`). -/
theorem tendsto_inv_one_sub_two_cpow_mul_sum_dirichletEtaTerm_riemannZeta {s : ℂ} (hs : 0 < s.re)
    (h2 : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    Tendsto (fun N : ℕ ↦
        (1 - (2 : ℂ) ^ (1 - s))⁻¹ * ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 (riemannZeta s)) := by
  simpa only [one_div, dirichletEtaTerm_def] using
    tendsto_div_one_sub_two_cpow_mul_sum_dirichletEtaTerm hs h2

end Papers.arxiv_2411_11849
