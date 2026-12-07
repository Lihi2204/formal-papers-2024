module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Discrete Fourier Coefficient Extraction, Euclidean Matrix Norms, and Carathéodory Counterexample

Discrete root-of-unity Fourier extraction, coefficient uniqueness and positivity for diagonal and
double power-series kernels, Euclidean matrix operator-norm lemmas for Carathéodory block matrices,
and a Szegő counterexample separating literal block positivity from contractivity for McCullough
and Tsikalas, *"The complete Pick property for pairs of kernels and Shimorin's factorization"*
(`arXiv:2405.16319v3`).

## Main declarations
* `IsDiagHolomorphicKernelOn.posSemidef`, `IsDiagHolomorphicKernelOn.diag_pos`,
  `IsNormalizedDiagHolomorphicKernelOn.eval_zero_left`,
  `IsNormalizedDiagHolomorphicKernelOn.eval_zero_right`.
* `rootGrid`, `rootWeight`, `sum_star_rootWeight_mul_monomial`,
  `tendsto_fourierCross_diagSeriesKernel`, `norm_tsum_sub_finset_sum_le`,
  `IsDiagHolomorphicKernelOn.coeff_unique`, `nonneg_coeff_of_posSemidef_diagSeries`,
  `posSemidef_coeff_of_posSemidef_doubleSeries`.
* `matrix_opNorm_le_one_iff_posSemidef`, `opNorm_le_one_of_submatrix`, `opNorm_reindex_eq`,
  `errata_ccdef_literal_positivity_counterexample`.

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Eq. (1.4) (serexp): `IsDiagHolomorphicKernelOn.coeff_unique`,
  `nonneg_coeff_of_posSemidef_diagSeries`, `posSemidef_coeff_of_posSemidef_doubleSeries`.
* Definition 2.14 (CCdef), Eq. (2.4) (data1): `matrix_opNorm_le_one_iff_posSemidef`,
  `opNorm_le_one_of_submatrix`, `opNorm_reindex_eq`,
  `errata_ccdef_literal_positivity_counterexample`.

## Formalization Notes
* In Definition 2.14 (CCdef) (`arXiv:2405.16319v3`, line 723), the text literally writes
  "positivity of the block upper-triangular matrix $C$"; as in the Introduction (line 328) and
  Proposition 2.15 (d:ccp) (line 744), the intended condition is contractivity `‖C‖ ≤ 1`,
  witnessed on the Szegő kernel by `errata_ccdef_literal_positivity_counterexample`.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder

section FourierExtraction
variable {g : ℕ}

/-- Every diagonal holomorphic kernel on `Ω` is positive semidefinite on `Ω`. -/
theorem IsDiagHolomorphicKernelOn.posSemidef {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) : Matrix.PosSemidef (fun x y : Ω ↦ k x.1 y.1) :=
  hk.isHolomorphicKernelOn.posSemidef

/-- On a diagonal holomorphic kernel `k`, the diagonal `k z z` has strictly positive real part
(and in particular `k z z ≠ 0`) for every `z ∈ Ω`. -/
theorem IsDiagHolomorphicKernelOn.diag_pos {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) {z : Fin g → ℂ} (hz : z ∈ Ω) :
    0 < (k z z).re ∧ k z z ≠ 0 := by
  have hhas : HasSum (fun a : Fin g → ℕ ↦ kc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j)) (k z z).re :=
    (Complex.reCLM.hasSum (hk.hasSum hz hz)).congr_fun fun a ↦ by
      have hp : (∏ j : Fin g, (z j * starRingEnd ℂ (z j)) ^ a j) =
          ((∏ j : Fin g, ‖z j‖ ^ (2 * a j) : ℝ) : ℂ) := by
        push_cast; refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; rfl
      symm; rw [Complex.reCLM_apply, hp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hle : kc 0 ≤ (k z z).re := hhas.tsum_eq ▸ by
    simpa using hhas.summable.le_tsum (0 : Fin g → ℕ) fun a _ ↦
      mul_nonneg (hk.coeff_pos a).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hre_pos : 0 < (k z z).re := lt_of_lt_of_le (hk.coeff_pos 0) hle
  exact ⟨hre_pos, fun h0 ↦ by simp [h0] at hre_pos⟩

/-- A normalized diagonal holomorphic kernel satisfies `k 0 w = 1` for all `w ∈ Ω`. -/
theorem IsNormalizedDiagHolomorphicKernelOn.eval_zero_left {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) {w : Fin g → ℂ} (hw : w ∈ Ω) :
    k 0 w = 1 := by
  rw [hk.isDiagHolomorphicKernelOn.eq_diagSeriesKernel hk.isDiagHolomorphicKernelOn.zero_mem hw,
    Complex.diagSeriesKernel_def, tsum_eq_single (0 : Fin g → ℕ)]
  · simp [hk.coeff_zero]
  · intro a ha; obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]

/-- A normalized diagonal holomorphic kernel satisfies `k z 0 = 1` for all `z ∈ Ω`. -/
theorem IsNormalizedDiagHolomorphicKernelOn.eval_zero_right {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) {z : Fin g → ℂ} (hz : z ∈ Ω) :
    k z 0 = 1 := by
  rw [hk.isDiagHolomorphicKernelOn.eq_diagSeriesKernel hz hk.isDiagHolomorphicKernelOn.zero_mem,
    Complex.diagSeriesKernel_def, tsum_eq_single (0 : Fin g → ℕ)]
  · simp [hk.coeff_zero]
  · intro a ha; obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]

private lemma sum_pow_rootOfUnity {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ∑ k : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ m then (M : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ))
  have hterm (k : Fin M) :
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) = ω ^ (k : ℕ) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (f := fun n ↦ ω ^ n)]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hdvd : (M : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]; obtain ⟨q, rfl⟩ := hdvd
    have hω : ω = 1 := by
      dsimp only [ω]; rw [show 2 * Real.pi * Complex.I * ((M : ℤ) * q : ℤ) / (M : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hMne]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hω]
  · simp only [hdvd, ↓reduceIte]
    have hω_ne : ω ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h' : 2 * Real.pi * Complex.I * (m : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := by
        have := congrArg (· * (M : ℂ)) hq; rwa [div_mul_cancel₀ _ hMne] at this
      have hqm : (m : ℂ) = (q : ℂ) * (M : ℂ) := mul_left_cancel₀ hpi (by linear_combination h')
      exact hdvd ⟨q, by exact_mod_cast (show (m : ℂ) = ((M : ℤ) * q : ℤ) by
        push_cast; linear_combination hqm)⟩
    have hωM : ω ^ M = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul, show (M : ℂ) *
        (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by
          field_simp [hMne]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hgeom := geom_sum_mul ω M; rw [hωM, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hω_ne)

private lemma norm_exp_two_pi_I_div (M k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ) =
    ((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_two_pi_I_div (M k a : ℕ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))) := by
  rw [RCLike.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring

private lemma not_dvd_sub_of_lt {M a b : ℕ} (ha : a < M) (hb : b < M) (hne : a ≠ b) :
    ¬ (M : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
  rintro ⟨q, hq⟩; have hq0 : q = 0 := by nlinarith
  subst hq0; omega

private lemma tendsto_tsum_sub_sum_zero {ι κ : Type*} {l : Filter κ} {g : ι → ℝ}
    (hg : Summable g) {S : κ → Finset ι} (hS : Tendsto S l atTop) :
    Tendsto (fun k ↦ (∑' i : ι, g i) - ∑ i ∈ S k, g i) l (𝓝 0) := by
  have hsub := (tendsto_const_nhds (x := ∑' i : ι, g i)).sub (hg.hasSum.comp hS)
  rwa [sub_self] at hsub

/-- Tail norm bound for a complex series dominated by a summable real majorant. -/
theorem norm_tsum_sub_finset_sum_le {ι : Type*} {f : ι → ℂ} {g : ι → ℝ} (hg : Summable g)
    (hfg : ∀ i, ‖f i‖ ≤ g i) (S : Finset ι) :
    ‖(∑' i : ι, f i) - ∑ i ∈ S, f i‖ ≤ (∑' i : ι, g i) - ∑ i ∈ S, g i := by
  have hf : Summable f := Summable.of_norm_bounded hg hfg
  have h1 : (∑' i : ι, f i) - ∑ i ∈ S, f i = ∑' i : ((S : Set ι)ᶜ : Set ι), f i.1 := by
    have := hf.sum_add_tsum_compl (s := S); linear_combination -this
  have h2 : (∑' i : ι, g i) - ∑ i ∈ S, g i = ∑' i : ((S : Set ι)ᶜ : Set ι), g i.1 := by
    have := hg.sum_add_tsum_compl (s := S); linarith
  rw [h1, h2]; exact (norm_tsum_le_tsum_norm (hf.norm.subtype _)).trans
    ((hf.norm.subtype _).tsum_le_tsum (fun i ↦ hfg i.1) (hg.subtype _))

/-- The `M`-th root-of-unity grid of radius `ρ` in `Fin g → ℂ`. -/
def rootGrid (ρ : ℝ) (M : ℕ) (m : Fin g → Fin M) : Fin g → ℂ :=
  fun j ↦ (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) / (M : ℂ))

/-- Definitional unfolding of `rootGrid`. -/
theorem rootGrid_def (ρ : ℝ) (M : ℕ) (m : Fin g → Fin M) : rootGrid ρ M m =
    fun j ↦ (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) / (M : ℂ)) := by rfl

/-- Every point of `rootGrid ρ M` lies in `Metric.ball 0 r` whenever `0 ≤ ρ < r`. -/
theorem rootGrid_mem_ball {ρ : ℝ} (r : ℝ) (hρ0 : 0 ≤ ρ) (hρr : ρ < r) (M : ℕ)
    (m : Fin g → Fin M) : rootGrid ρ M m ∈ ball (0 : Fin g → ℂ) r := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff (hρ0.trans_lt hρr)]; intro j
  rwa [rootGrid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, norm_exp_two_pi_I_div,
    mul_one]

/-- Discrete Fourier weight associated with multi-index `a` on the `M`-th root-of-unity grid. -/
def rootWeight (M : ℕ) (a : Fin g → ℕ) (m : Fin g → Fin M) : ℂ :=
  ((M : ℂ) ^ g)⁻¹ *
    ∏ j : Fin g, Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (a j : ℂ) / (M : ℂ))

/-- Definitional unfolding of `rootWeight`. -/
theorem rootWeight_def (M : ℕ) (a : Fin g → ℕ) (m : Fin g → Fin M) : rootWeight M a m =
    ((M : ℂ) ^ g)⁻¹ *
      ∏ j : Fin g, Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (a j : ℂ) / (M : ℂ)) := by rfl

/-- Orthogonality of discrete Fourier weights against monomials evaluated on `rootGrid`. -/
theorem sum_star_rootWeight_mul_monomial {ρ : ℝ} {M : ℕ} (hM : 0 < M) (a b : Fin g → ℕ) :
    ∑ m : Fin g → Fin M, star (rootWeight M a m) * ∏ j : Fin g, (rootGrid ρ M m j) ^ b j =
      if ∀ j : Fin g, (M : ℤ) ∣ ((b j : ℤ) - (a j : ℤ)) then ∏ j : Fin g, (ρ : ℂ) ^ b j else 0 := by
  have hterm (m : Fin g → Fin M) :
      star (rootWeight M a m) * ∏ j : Fin g, (rootGrid ρ M m j) ^ b j =
        (∏ j : Fin g, (ρ : ℂ) ^ b j) * ((M : ℂ) ^ g)⁻¹ * ∏ j : Fin g,
          Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) *
            (((b j : ℤ) - (a j : ℤ) : ℤ) : ℂ) / (M : ℂ)) := by
    simp only [rootWeight, rootGrid, star_mul', star_inv₀, star_pow, star_prod,
      star_exp_two_pi_I_div, mul_pow, Finset.prod_mul_distrib]
    have hMstar : star (M : ℂ) = (M : ℂ) := by rw [Complex.star_def, map_natCast]
    rw [hMstar, show ((M : ℂ) ^ g)⁻¹ * (∏ j : Fin g,
          Complex.exp (-(2 * Real.pi * Complex.I * (m j : ℂ) * (a j : ℂ) / (M : ℂ)))) *
        ((∏ j : Fin g, (ρ : ℂ) ^ b j) * ∏ j : Fin g,
          Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) / (M : ℂ)) ^ b j) =
        (∏ j : Fin g, (ρ : ℂ) ^ b j) * ((M : ℂ) ^ g)⁻¹ *
          ∏ j : Fin g, (Complex.exp (-(2 * Real.pi * Complex.I * (m j : ℂ) * (a j : ℂ) / (M : ℂ)))
            * Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) / (M : ℂ)) ^ b j) by
      rw [Finset.prod_mul_distrib]; ring]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm]; rw [← Finset.mul_sum, ← Fintype.prod_sum (f := fun j (k : Fin M) ↦
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
      (((b j : ℤ) - (a j : ℤ) : ℤ) : ℂ) / (M : ℂ)))]
  simp_rw [sum_pow_rootOfUnity hM]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hall : ∀ j : Fin g, (M : ℤ) ∣ ((b j : ℤ) - (a j : ℤ))
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim,
      show (∏ j : Fin g, if (M : ℤ) ∣ ((b j : ℤ) - (a j : ℤ)) then (M : ℂ) else 0) =
        (M : ℂ) ^ g by simp [hall], mul_assoc, inv_mul_cancel₀ (pow_ne_zero g hMne), mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]; push Not at hall; obtain ⟨j, hj⟩ := hall
    have hprod : (∏ i : Fin g, if (M : ℤ) ∣ ((b i : ℤ) - (a i : ℤ)) then (M : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ (hj h).elim)
    rw [hprod, mul_zero]

/-- Discrete Fourier cross-moment extraction for `Complex.diagSeriesKernel c` on `rootGrid ρ M`
as `M → ∞`. -/
theorem tendsto_fourierCross_diagSeriesKernel {c : (Fin g → ℕ) → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρD : (fun _ : Fin g ↦ (ρ : ℂ)) ∈ Complex.diagConvDomain c) (a₁ a₂ : Fin g → ℕ) :
    Tendsto (fun M : ℕ ↦ ∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, star (rootWeight M a₁ m₁) *
        Complex.diagSeriesKernel c (rootGrid ρ M m₁) (rootGrid ρ M m₂) * rootWeight M a₂ m₂)
      atTop (𝓝 (if a₁ = a₂ then (c a₁ : ℂ) * ∏ j : Fin g, (ρ : ℂ) ^ (2 * a₁ j) else 0)) := by
  have hgrid_mem (M : ℕ) (m : Fin g → Fin M) : rootGrid ρ M m ∈ Complex.diagConvDomain c :=
    Complex.isCompleteReinhardt_iff.mp (Complex.isCompleteReinhardt_diagConvDomain c) hρD fun j ↦ by
      rw [rootGrid, norm_mul, norm_exp_two_pi_I_div, mul_one]
  have hsum_abs : Summable fun b : Fin g → ℕ ↦ |c b| * ∏ j : Fin g, ρ ^ (2 * b j) := by
    obtain ⟨r, hr, hball⟩ := (Complex.diagConvDomain_eq_setOf_exists_ball_summable c ▸ hρD)
    exact (hball _ (mem_ball_self hr)).congr fun b ↦ by
      simp [Complex.norm_real, Real.norm_of_nonneg hρ0]
  let box (M : ℕ) : Finset (Fin g → ℕ) := Fintype.piFinset fun _ : Fin g ↦ Finset.range M
  have hbox_lim := tendsto_tsum_sub_sum_zero hsum_abs (S := box) <|
    Filter.tendsto_atTop_atTop.mpr fun S ↦ ⟨S.sup multiLen + 1, fun M hM b hb ↦ by
      simp only [box, Fintype.mem_piFinset, Finset.mem_range]; intro j
      have := apply_le_multiLen b j; have := Finset.le_sup (f := multiLen) hb; omega⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hbox_lim) ε hε
  refine ⟨max N₀ (max (multiLen a₁) (multiLen a₂) + 1), fun M hM ↦ ?_⟩
  have hMpos : 0 < M := by omega
  let f (b : Fin g → ℕ) : ℂ :=
    if (∀ j, (M : ℤ) ∣ ((b j : ℤ) - (a₁ j : ℤ))) ∧ (∀ j, (M : ℤ) ∣ ((b j : ℤ) - (a₂ j : ℤ)))
    then (c b : ℂ) * ∏ j : Fin g, (ρ : ℂ) ^ (2 * b j) else 0
  have hquad_eq : (∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, star (rootWeight M a₁ m₁) *
        Complex.diagSeriesKernel c (rootGrid ρ M m₁) (rootGrid ρ M m₂) * rootWeight M a₂ m₂) =
      ∑' b : Fin g → ℕ, f b := by
    have hsm (m₁ m₂ : Fin g → Fin M) :=
      ((Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (hgrid_mem M m₁)
        (hgrid_mem M m₂)).mul_left (star (rootWeight M a₁ m₁))).mul_right (rootWeight M a₂ m₂)
    simp_rw [Complex.diagSeriesKernel_def]
    have h1 (m₁ : Fin g → Fin M) : (∑ m₂ : Fin g → Fin M, star (rootWeight M a₁ m₁) *
        (∑' b : Fin g → ℕ, (c b : ℂ) *
          ∏ j : Fin g, (rootGrid ρ M m₁ j * starRingEnd ℂ (rootGrid ρ M m₂ j)) ^ b j) *
          rootWeight M a₂ m₂) = ∑' b : Fin g → ℕ, ∑ m₂ : Fin g → Fin M, star (rootWeight M a₁ m₁) *
        ((c b : ℂ) * ∏ j : Fin g, (rootGrid ρ M m₁ j * starRingEnd ℂ (rootGrid ρ M m₂ j)) ^ b j) *
          rootWeight M a₂ m₂ := by
      simp_rw [← tsum_mul_left, ← tsum_mul_right]
      exact (Summable.tsum_finsetSum fun m₂ _ ↦ hsm m₁ m₂).symm
    simp_rw [h1]; rw [← Summable.tsum_finsetSum fun m₁ _ ↦ summable_sum fun m₂ _ ↦ hsm m₁ m₂]
    refine tsum_congr fun b ↦ ?_
    have hfac : (∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, star (rootWeight M a₁ m₁) *
          ((c b : ℂ) * ∏ j : Fin g, (rootGrid ρ M m₁ j * starRingEnd ℂ (rootGrid ρ M m₂ j)) ^ b j) *
          rootWeight M a₂ m₂) = (c b : ℂ) * (∑ m₁ : Fin g → Fin M, star (rootWeight M a₁ m₁) *
            ∏ j : Fin g, (rootGrid ρ M m₁ j) ^ b j) *
          star (∑ m₂ : Fin g → Fin M, star (rootWeight M a₂ m₂) *
            ∏ j : Fin g, (rootGrid ρ M m₂ j) ^ b j) := by
      rw [star_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      simp only [star_mul', star_prod, star_pow, mul_pow, Finset.prod_mul_distrib,
        Complex.star_def, starRingEnd_self_apply]; ring
    rw [hfac, sum_star_rootWeight_mul_monomial hMpos a₁ b,
      sum_star_rootWeight_mul_monomial hMpos a₂ b]
    dsimp only [f]; split_ifs
    · rw [star_prod]; simp only [star_pow, Complex.star_def, Complex.conj_ofReal]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, two_mul]
    all_goals simp_all
  rw [hquad_eq, dist_eq_norm]
  have ha_box {a : Fin g → ℕ} (ha : multiLen a < M) : a ∈ box M := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_range]; intro j
    have := apply_le_multiLen a j; omega
  have ha₁_box : a₁ ∈ box M := ha_box (by omega)
  have ha₂_box : a₂ ∈ box M := ha_box (by omega)
  have hbox_eq : ∑ b ∈ box M, f b =
      if a₁ = a₂ then (c a₁ : ℂ) * ∏ j : Fin g, (ρ : ℂ) ^ (2 * a₁ j) else 0 := by
    by_cases h12 : a₁ = a₂
    · subst h12; rw [Finset.sum_eq_single a₁]
      · simp [f]
      · intro b hb hba; dsimp only [f]
        refine ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ (hba (funext fun j ↦ by_contra fun hne ↦
          not_dvd_sub_of_lt (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hb) j))
            (Finset.mem_range.mp ((Fintype.mem_piFinset.mp ha₁_box) j)) hne (h1 j))).elim
      · intro hna; exact (hna ha₁_box).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (h12 h).elim]
      refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ ?_
      have hb1 : b = a₁ := funext fun j ↦ by_contra fun hne ↦
        not_dvd_sub_of_lt (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hb) j))
          (Finset.mem_range.mp ((Fintype.mem_piFinset.mp ha₁_box) j)) hne (h1 j)
      have hb2 : b = a₂ := funext fun j ↦ by_contra fun hne ↦
        not_dvd_sub_of_lt (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hb) j))
          (Finset.mem_range.mp ((Fintype.mem_piFinset.mp ha₂_box) j)) hne (h2 j)
      exact (h12 (hb1.symm.trans hb2)).elim
  have hf_bound (b : Fin g → ℕ) : ‖f b‖ ≤ |c b| * ∏ j : Fin g, ρ ^ (2 * b j) := by
    dsimp only [f]; split_ifs
    · simp [norm_prod, Complex.norm_real, Real.norm_of_nonneg hρ0]
    · simp [mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0 _)]
  have hdist := hN₀ M (le_trans (le_max_left _ _) hM)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hsum_abs.sum_le_tsum (box M) fun _ _ ↦
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0 _)))] at hdist
  exact (hbox_eq ▸ norm_tsum_sub_finset_sum_le hsum_abs hf_bound (box M)).trans_lt hdist

/-- Uniqueness of the coefficient sequence of a diagonal holomorphic kernel on `Ω`. -/
theorem IsDiagHolomorphicKernelOn.coeff_unique {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc₁ kc₂ : (Fin g → ℕ) → ℝ}
    (hk₁ : IsDiagHolomorphicKernelOn Ω k kc₁) (hk₂ : IsDiagHolomorphicKernelOn Ω k kc₂) :
    kc₁ = kc₂ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hk₁.isOpen 0 hk₁.zero_mem
  set ρ : ℝ := r / 2; have ⟨hρpos, hρr⟩ : 0 < ρ ∧ ρ < r := ⟨half_pos hr, half_lt_self hr⟩
  have hρΩ : (fun _ : Fin g ↦ (ρ : ℂ)) ∈ Ω := hball <| by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]; intro _
    rwa [Complex.norm_real, Real.norm_of_nonneg hρpos.le]
  funext a
  have hlim₁ := tendsto_fourierCross_diagSeriesKernel hρpos.le (hk₁.subset_diagConvDomain hρΩ) a a
  have hlim₂ := tendsto_fourierCross_diagSeriesKernel hρpos.le (hk₂.subset_diagConvDomain hρΩ) a a
  have hfun_eq : (fun M : ℕ ↦ ∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, star (rootWeight M a m₁) *
        Complex.diagSeriesKernel kc₁ (rootGrid ρ M m₁) (rootGrid ρ M m₂) * rootWeight M a m₂) =
      fun M : ℕ ↦ ∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, star (rootWeight M a m₁) *
        Complex.diagSeriesKernel kc₂ (rootGrid ρ M m₁) (rootGrid ρ M m₂) * rootWeight M a m₂ := by
    funext M; refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [← hk₁.eq_diagSeriesKernel (hball (rootGrid_mem_ball r hρpos.le hρr M m₁))
          (hball (rootGrid_mem_ball r hρpos.le hρr M m₂)),
        hk₂.eq_diagSeriesKernel (hball (rootGrid_mem_ball r hρpos.le hρr M m₁))
          (hball (rootGrid_mem_ball r hρpos.le hρr M m₂))]
  rw [hfun_eq] at hlim₁
  have heq_prod := tendsto_nhds_unique hlim₁ hlim₂; simp only [↓reduceIte] at heq_prod
  exact Complex.ofReal_injective (mul_right_cancel₀
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρpos.ne'))
    heq_prod)

/-- If `c : (Fin g → ℕ) → ℝ` converges on an open ball `Metric.ball 0 r` (`0 < r`) and
`Complex.diagSeriesKernel c` is positive semidefinite on `Metric.ball 0 r`, then `0 ≤ c a` for
every multi-index `a : Fin g → ℕ`. -/
theorem nonneg_coeff_of_posSemidef_diagSeries {c : (Fin g → ℕ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hsub : ball (0 : Fin g → ℂ) r ⊆ Complex.diagConvDomain c)
    (hpsd : Matrix.PosSemidef fun z w : ball (0 : Fin g → ℂ) r ↦
      Complex.diagSeriesKernel c z.1 w.1) : ∀ a : Fin g → ℕ, 0 ≤ c a := by
  intro a; set ρ : ℝ := r / 2
  have ⟨hρpos, hρr⟩ : 0 < ρ ∧ ρ < r := ⟨half_pos hr, half_lt_self hr⟩
  have hρD : (fun _ : Fin g ↦ (ρ : ℂ)) ∈ Complex.diagConvDomain c := hsub <| by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]; intro _
    rwa [Complex.norm_real, Real.norm_of_nonneg hρpos.le]
  have hlim_re := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_fourierCross_diagSeriesKernel hρpos.le hρD a a)
  have hnonneg (M : ℕ) : 0 ≤ (∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, star (rootWeight M a m₁) *
      Complex.diagSeriesKernel c (rootGrid ρ M m₁) (rootGrid ρ M m₂) * rootWeight M a m₂).re := by
    let p : (Fin g → Fin M) → ball (0 : Fin g → ℂ) r :=
      fun m ↦ ⟨rootGrid ρ M m, rootGrid_mem_ball r hρpos.le hρr M m⟩
    have hq := (hpsd.submatrix p).re_dotProduct_nonneg (rootWeight M a)
    rwa [show star (rootWeight M a) ⬝ᵥ (Matrix.submatrix (fun z w : ball (0 : Fin g → ℂ) r ↦
          Complex.diagSeriesKernel c z.1 w.1) p p).mulVec (rootWeight M a) =
        ∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, star (rootWeight M a m₁) *
          Complex.diagSeriesKernel c (rootGrid ρ M m₁) (rootGrid ρ M m₂) * rootWeight M a m₂ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]; rfl] at hq
  have hlim_nonneg := ge_of_tendsto hlim_re (Eventually.of_forall hnonneg)
  simp only [↓reduceIte] at hlim_nonneg
  rw [show (c a : ℂ) * ∏ j : Fin g, (ρ : ℂ) ^ (2 * a j) =
    ((c a * ∏ j : Fin g, ρ ^ (2 * a j) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    at hlim_nonneg
  exact nonneg_of_mul_nonneg_left hlim_nonneg (Finset.prod_pos fun _ _ ↦ pow_pos hρpos _)

private lemma isHermitian_of_im_quad_eq_zero {N : ℕ} (Mat : Matrix (Fin N) (Fin N) ℂ)
    (him : ∀ x : Fin N → ℂ, (star x ⬝ᵥ Mat.mulVec x).im = 0) : Mat.IsHermitian := by
  classical
  ext i j; simp only [Matrix.conjTranspose_apply, Complex.star_def]
  have him_diag (k : Fin N) : (Mat k k).im = 0 := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using him (Pi.single k (1 : ℂ))
  have hquad_pair (c : ℂ) :
      star (Pi.single i (1 : ℂ) + Pi.single j c) ⬝ᵥ Mat.mulVec (Pi.single i 1 + Pi.single j c) =
        Mat i i + c * Mat i j + starRingEnd ℂ c * Mat j i + starRingEnd ℂ c * c * Mat j j := by
    have hsc (k : Fin N) (z : ℂ) :
        star (Pi.single k z : Fin N → ℂ) = Pi.single k (starRingEnd ℂ z) := by
      ext l; simp only [Pi.star_apply, Pi.single_apply, Complex.star_def]; split_ifs <;> simp
    rw [star_add, hsc i 1, hsc j c, map_one]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib,
      add_mul, mul_add, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, one_mul, mul_one]; ring
  have h1 := him (Pi.single i 1 + Pi.single j 1); rw [hquad_pair 1, map_one] at h1
  have hI := him (Pi.single i 1 + Pi.single j Complex.I)
  rw [hquad_pair Complex.I, Complex.conj_I,
    show -Complex.I * Complex.I = (1 : ℂ) by linear_combination -Complex.I_sq] at hI
  simp only [one_mul, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, him_diag i, him_diag j] at h1 hI
  exact Complex.ext (by simp; linarith) (by simp; linarith)

/-- If a double power series `∑' p : ℕ × ℕ, A p.1 p.2 * z ^ p.1 * conj (w ^ p.2)` converges on
`Metric.ball (0 : ℂ) r` (`0 < r`) and defines a positive-semidefinite kernel on `Metric.ball 0 r`,
then for every `N : ℕ`, its leading `N × N` coefficient matrix is positive semidefinite. -/
theorem posSemidef_coeff_of_posSemidef_doubleSeries {A : ℕ → ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      Summable fun p : ℕ × ℕ ↦ A p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2))
    (hpsd : Matrix.PosSemidef fun z w : ball (0 : ℂ) r ↦
      ∑' p : ℕ × ℕ, A p.1 p.2 * z.1 ^ p.1 * starRingEnd ℂ (w.1 ^ p.2))
    (N : ℕ) : (Matrix.of fun i j : Fin N ↦ A i.1 j.1).PosSemidef := by
  classical
  let Mat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j : Fin N ↦ A i.1 j.1
  set ρ : ℝ := r / 2 with hρ_def; set R : ℝ := 3 * r / 4 with hR_def
  have ⟨hρpos, hρ_lt⟩ : 0 < ρ ∧ ρ < r := ⟨half_pos hr, half_lt_self hr⟩
  have hRmem : (R : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity), hR_def]; linarith
  obtain ⟨B, hB⟩ :=
    (hsum (R : ℂ) hRmem (R : ℂ) hRmem).norm.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨(0, 0), rfl⟩)
  have hterm_bound (p : ℕ × ℕ) :
      ‖A p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2 ≤ B * (2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2 := by
    have hR0 : 0 < R := by positivity
    have h2 : ‖A p.1 p.2‖ * R ^ p.1 * R ^ p.2 ≤ B := by
      simpa only [norm_mul, norm_pow, map_pow, Complex.conj_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hR0.le] using hB ⟨p, rfl⟩
    rw [show ρ = (2 / 3 : ℝ) * R by rw [hρ_def, hR_def]; ring, mul_pow, mul_pow]
    calc ‖A p.1 p.2‖ * ((2 / 3 : ℝ) ^ p.1 * R ^ p.1) * ((2 / 3 : ℝ) ^ p.2 * R ^ p.2)
        = (‖A p.1 p.2‖ * R ^ p.1 * R ^ p.2) * (2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2 := by ring
      _ ≤ B * (2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2 := by gcongr
  have hgeom_sum : Summable fun p : ℕ × ℕ ↦ B * (2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2 := by
    have hs := summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    exact ((hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left B).congr
      fun _ ↦ by ring
  have hquad_nonneg (x : Fin N → ℂ) :
      0 ≤ (star x ⬝ᵥ Mat.mulVec x).re ∧ (star x ⬝ᵥ Mat.mulVec x).im = 0 := by
    let y : Fin N → ℂ := fun i ↦ x i / (ρ : ℂ) ^ (i : ℕ)
    let C_y : ℝ := ∑ i : Fin N, ‖y i‖
    let ζ (M : ℕ) (m : Fin M) : ℂ :=
      (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ))
    have hζ_mem (M : ℕ) (m : Fin M) : ζ M m ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le,
        norm_exp_two_pi_I_div, mul_one]; exact hρ_lt
    let w (M : ℕ) (m : Fin M) : ℂ := (M : ℂ)⁻¹ * ∑ i : Fin N, y i *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (i : ℂ) / (M : ℂ))
    have hsum_w (M : ℕ) (hM : 0 < M) (q : ℕ) : ∑ m : Fin M, star (w M m) * (ζ M m) ^ q =
        (ρ : ℂ) ^ q * ∑ i : Fin N, if (M : ℤ) ∣ ((q : ℤ) - (i : ℤ)) then star (y i) else 0 := by
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hMstar : star (M : ℂ) = (M : ℂ) := by rw [Complex.star_def, map_natCast]
      have hstep : (∑ m : Fin M, star (w M m) * (ζ M m) ^ q) = (ρ : ℂ) ^ q * ∑ i : Fin N,
          star (y i) * ((M : ℂ)⁻¹ * ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (((q : ℤ) - (i : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
        simp_rw [w, ζ, star_mul', star_inv₀, hMstar, star_sum, star_mul', star_exp_two_pi_I_div,
          mul_pow, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Complex.exp_nat_mul, ← (show Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
            (i : ℂ) / (M : ℂ))) * Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) /
            (M : ℂ))) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (((q : ℤ) - (i : ℤ) : ℤ) : ℂ) / (M : ℂ)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring)]; ring
      rw [hstep]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_pow_rootOfUnity hM]; split_ifs <;> simp [inv_mul_cancel₀ hMne]
    let Q (M : ℕ) : ℂ := ∑ m₁ : Fin M, ∑ m₂ : Fin M, star (w M m₁) *
      (∑' p : ℕ × ℕ, A p.1 p.2 * (ζ M m₁) ^ p.1 * starRingEnd ℂ ((ζ M m₂) ^ p.2)) * w M m₂
    have hQ_eq (M : ℕ) (hM : 0 < M) : Q M = ∑' p : ℕ × ℕ, A p.1 p.2 * (ρ : ℂ) ^ p.1 *
        (ρ : ℂ) ^ p.2 * (∑ i : Fin N, if (M : ℤ) ∣ ((p.1 : ℤ) - (i : ℤ)) then star (y i) else 0) *
        (∑ j : Fin N, if (M : ℤ) ∣ ((p.2 : ℤ) - (j : ℤ)) then y j else 0) := by
      have hsm (m₁ m₂ : Fin M) := ((hsum _ (hζ_mem M m₁) _ (hζ_mem M m₂)).mul_left
        (star (w M m₁))).mul_right (w M m₂)
      dsimp only [Q]
      have h1 (m₁ : Fin M) : (∑ m₂ : Fin M, star (w M m₁) * (∑' p : ℕ × ℕ, A p.1 p.2 *
          (ζ M m₁) ^ p.1 * starRingEnd ℂ ((ζ M m₂) ^ p.2)) * w M m₂) = ∑' p : ℕ × ℕ, ∑ m₂ : Fin M,
          star (w M m₁) * (A p.1 p.2 * (ζ M m₁) ^ p.1 * starRingEnd ℂ ((ζ M m₂) ^ p.2)) * w M m₂ :=
        by simp_rw [← tsum_mul_left, ← tsum_mul_right]
           exact (Summable.tsum_finsetSum fun m₂ _ ↦ hsm m₁ m₂).symm
      simp_rw [h1]; rw [← Summable.tsum_finsetSum fun m₁ _ ↦ summable_sum fun m₂ _ ↦ hsm m₁ m₂]
      refine tsum_congr fun p ↦ ?_
      have hfac : (∑ m₁ : Fin M, ∑ m₂ : Fin M, star (w M m₁) * (A p.1 p.2 * (ζ M m₁) ^ p.1 *
          starRingEnd ℂ ((ζ M m₂) ^ p.2)) * w M m₂) = A p.1 p.2 *
          (∑ m₁ : Fin M, star (w M m₁) * (ζ M m₁) ^ p.1) *
          star (∑ m₂ : Fin M, star (w M m₂) * (ζ M m₂) ^ p.2) := by
        rw [star_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦
          by simp only [star_mul', Complex.star_def, starRingEnd_self_apply]; ring
      have hρstar : star (ρ : ℂ) = (ρ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      rw [hfac, hsum_w M hM p.1, hsum_w M hM p.2, star_mul', star_pow, hρstar, star_sum,
        show (∑ j : Fin N, star (if (M : ℤ) ∣ ((p.2 : ℤ) - (j : ℤ)) then star (y j) else 0)) =
          ∑ j : Fin N, if (M : ℤ) ∣ ((p.2 : ℤ) - (j : ℤ)) then y j else 0 from
          Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp]; ring
    have hQ_lim : Tendsto Q atTop (𝓝 (star x ⬝ᵥ Mat.mulVec x)) := by
      let box (M : ℕ) : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
      have hdom_sum := hgeom_sum.mul_left (C_y ^ 2)
      have hbox_lim := tendsto_tsum_sub_sum_zero hdom_sum (S := box) <|
        Filter.tendsto_atTop_atTop.mpr fun S ↦ ⟨S.sup (fun p ↦ max p.1 p.2) + 1, fun M hM p hp ↦ by
          have := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hp
          simp only [box, Finset.mem_product, Finset.mem_range]; omega⟩
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hbox_lim) ε hε
      refine ⟨max N₀ (N + 1), fun M hM ↦ ?_⟩
      have ⟨hMpos, hMN⟩ : 0 < M ∧ N < M := ⟨by omega, by omega⟩
      rw [hQ_eq M hMpos, dist_eq_norm]
      let gM (p : ℕ × ℕ) : ℂ := A p.1 p.2 * (ρ : ℂ) ^ p.1 * (ρ : ℂ) ^ p.2 *
        (∑ i : Fin N, if (M : ℤ) ∣ ((p.1 : ℤ) - (i : ℤ)) then star (y i) else 0) *
        (∑ j : Fin N, if (M : ℤ) ∣ ((p.2 : ℤ) - (j : ℤ)) then y j else 0)
      have hgM_bound (p : ℕ × ℕ) :
          ‖gM p‖ ≤ C_y ^ 2 * (B * (2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2) := by
        have hs1 :
            ‖∑ i : Fin N, if (M : ℤ) ∣ ((p.1 : ℤ) - (i : ℤ)) then star (y i) else 0‖ ≤ C_y :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
        have hs2 : ‖∑ j : Fin N, if (M : ℤ) ∣ ((p.2 : ℤ) - (j : ℤ)) then y j else 0‖ ≤ C_y :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
        have hC0 : 0 ≤ C_y := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hnn : 0 ≤ B * (2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2 := by positivity
        calc ‖gM p‖ = (‖A p.1 p.2‖ * ρ ^ p.1 * ρ ^ p.2) *
              ‖∑ i : Fin N, if (M : ℤ) ∣ ((p.1 : ℤ) - (i : ℤ)) then star (y i) else 0‖ *
              ‖∑ j : Fin N, if (M : ℤ) ∣ ((p.2 : ℤ) - (j : ℤ)) then y j else 0‖ := by
              simp only [gM, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
          _ ≤ (B * (2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2) * C_y * C_y :=
              mul_le_mul (mul_le_mul (hterm_bound p) hs1 (norm_nonneg _) hnn) hs2 (norm_nonneg _)
                (mul_nonneg hnn hC0)
          _ = C_y ^ 2 * (B * (2 / 3 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2) := by ring
      have hbox_eq : ∑ p ∈ box M, gM p = star x ⬝ᵥ Mat.mulVec x := by
        have hsub_box : ∑ p ∈ box M, gM p = ∑ p ∈ Finset.range N ×ˢ Finset.range N, gM p := by
          refine (Finset.sum_subset (Finset.product_subset_product
            (Finset.range_mono hMN.le) (Finset.range_mono hMN.le)) fun p hpM hpN ↦ ?_).symm
          simp only [Finset.mem_product, Finset.mem_range] at hpM hpN; dsimp only [gM]
          by_cases h1 : p.1 < N
          · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hd ↦
              (not_dvd_sub_of_lt hpM.2 (j.2.trans hMN) (by omega) hd).elim, mul_zero]
          · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hd ↦
              (not_dvd_sub_of_lt hpM.1 (i.2.trans hMN) (by omega) hd).elim, mul_zero, zero_mul]
        rw [hsub_box, Finset.sum_product]; simp_rw [← Fin.sum_univ_eq_sum_range]
        simp only [dotProduct, Matrix.mulVec, Mat, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsi : (∑ k : Fin N, if (M : ℤ) ∣ ((i.1 : ℤ) - (k.1 : ℤ)) then star (y k) else 0) =
            star (y i) := Finset.sum_eq_single i (fun k _ hki ↦ ite_eq_right_iff.mpr fun hd ↦
          (not_dvd_sub_of_lt (i.2.trans hMN) (k.2.trans hMN) (fun h ↦ hki (Fin.ext h.symm))
            hd).elim) (by simp) |>.trans (by simp)
        have hsj : (∑ k : Fin N, if (M : ℤ) ∣ ((j.1 : ℤ) - (k.1 : ℤ)) then y k else 0) = y j :=
          Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right_iff.mpr fun hd ↦
            (not_dvd_sub_of_lt (j.2.trans hMN) (k.2.trans hMN) (fun h ↦ hkj (Fin.ext h.symm))
              hd).elim) (by simp) |>.trans (by simp)
        have hρi : (ρ : ℂ) ^ i.1 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρpos.ne')
        have hρj : (ρ : ℂ) ^ j.1 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρpos.ne')
        have hρstar : star (ρ : ℂ) = (ρ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
        dsimp only [gM]; rw [hsi, hsj]; simp only [y, star_div₀, star_pow, hρstar]
        field_simp [hρi, hρj]
      have hdist := hN₀ M (le_trans (le_max_left _ _) hM)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hdom_sum.sum_le_tsum (box M)
        fun _ _ ↦ by positivity))] at hdist
      exact (hbox_eq ▸ norm_tsum_sub_finset_sum_le hdom_sum hgM_bound (box M)).trans_lt hdist
    have hQ_psd (M : ℕ) : 0 ≤ (Q M).re ∧ (Q M).im = 0 := by
      let p : Fin M → ball (0 : ℂ) r := fun m ↦ ⟨ζ M m, hζ_mem M m⟩
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd.submatrix p)).2 (w M)
      rw [show Q M = star (w M) ⬝ᵥ (Matrix.submatrix (fun z w : ball (0 : ℂ) r ↦
          ∑' q : ℕ × ℕ, A q.1 q.2 * z.1 ^ q.1 * starRingEnd ℂ (w.1 ^ q.2)) p p).mulVec (w M) by
        simp only [Q, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]; rfl]
      exact RCLike.nonneg_iff.mp hq
    exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hQ_lim)
        (Eventually.of_forall fun M ↦ (hQ_psd M).1),
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hQ_lim)
        (tendsto_const_nhds.congr fun M ↦ (hQ_psd M).2.symm)⟩
  exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_im_quad_eq_zero Mat fun x ↦ (hquad_nonneg x).2,
      fun x ↦ RCLike.nonneg_iff.mpr (hquad_nonneg x)⟩

end FourierExtraction

section MatrixNormHelpers

/-- A finite complex matrix `M` has Euclidean operator norm at most `1` if and only if
`1 - Mᴴ * M` is positive semidefinite. -/
theorem matrix_opNorm_le_one_iff_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℂ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ↔ (1 - Mᴴ * M).PosSemidef := by
  classical
  have hquad (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
      ⟪x, A.toEuclideanLin x⟫_ℂ = star x.ofLp ⬝ᵥ A.mulVec x.ofLp := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, dotProduct,
      Pi.star_apply, Complex.star_def, mul_comm]
  have hnorm_sq (x : EuclideanSpace ℂ n) : ‖M.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 =
      (star x.ofLp ⬝ᵥ (Mᴴ * M).mulVec x.ofLp).re := by
    rw [← RCLike.re_eq_complex_re, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change RCLike.re ⟪M.toEuclideanLin x, M.toEuclideanLin x⟫_ℂ = _
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hquad, RCLike.re_eq_complex_re]
  have hx_sq (x : EuclideanSpace ℂ n) :
      ‖x‖ ^ 2 = (star x.ofLp ⬝ᵥ (1 : Matrix n n ℂ).mulVec x.ofLp).re := by
    rw [← RCLike.re_eq_complex_re, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simpa [Matrix.toLpLin_one] using congrArg Complex.re (hquad 1 x)
  have hherm : (1 - Mᴴ * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  constructor
  · intro h; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun v ↦ RCLike.nonneg_iff.mpr ⟨?_, ?_⟩⟩
    · let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
      have hle : ‖M.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (by simpa using M.toEuclideanLin.toContinuousLinearMap.le_of_opNorm_le h x) 2
      rw [hnorm_sq x, hx_sq x] at hle; rw [Matrix.sub_mulVec, dotProduct_sub]
      change 0 ≤ (star v ⬝ᵥ (1 : Matrix n n ℂ).mulVec v - star v ⬝ᵥ (Mᴴ * M).mulVec v).re
      rw [Complex.sub_re]; linarith
    · let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
      change (star x.ofLp ⬝ᵥ (1 - Mᴴ * M).mulVec x.ofLp).im = 0; rw [← hquad]
      have hself : ⟪(1 - Mᴴ * M).toEuclideanLin x, x⟫_ℂ = ⟪x, (1 - Mᴴ * M).toEuclideanLin x⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hherm.eq]
      rw [← inner_conj_symm] at hself; exact Complex.conj_eq_iff_im.mp hself
  · intro hpsd; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq x, hx_sq x]
    have hq := (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x.ofLp)).1
    rw [Matrix.sub_mulVec, dotProduct_sub] at hq
    change 0 ≤ (star x.ofLp ⬝ᵥ (1 : Matrix n n ℂ).mulVec x.ofLp -
      star x.ofLp ⬝ᵥ (Mᴴ * M).mulVec x.ofLp).re at hq
    rw [Complex.sub_re] at hq; linarith

/-- Every injective submatrix of a contractive finite complex matrix is again a contraction. -/
theorem opNorm_le_one_of_submatrix {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {M : Matrix m₂ n₂ ℂ} (hM : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 1)
    {e₁ : m₁ → m₂} {e₂ : n₁ → n₂} (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) :
    ‖(M.submatrix e₁ e₂).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let xExt : EuclideanSpace ℂ n₂ :=
    WithLp.toLp 2 fun j ↦ if h : ∃ i : n₁, e₂ i = j then x.ofLp h.choose else 0
  have hx_at (i : n₁) : xExt.ofLp (e₂ i) = x.ofLp i := by
    have hex : ∃ k : n₁, e₂ k = e₂ i := ⟨i, rfl⟩; simp [xExt, hex, he₂ hex.choose_spec]
  have hxExt_norm : ‖xExt‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e₂)) fun j _ hj ↦ by
        simp [xExt, show ¬ ∃ i : n₁, e₂ i = j from fun ⟨i, hi⟩ ↦
          hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)],
      Finset.sum_image fun _ _ _ _ h ↦ he₂ h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx_at i]
  have hmul (i : m₁) : ((M.submatrix e₁ e₂).mulVec x.ofLp) i = (M.mulVec xExt.ofLp) (e₁ i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e₂)) fun j _ hj ↦ by
      simp [xExt, show ¬ ∃ k : n₁, e₂ k = j from fun ⟨k, hk⟩ ↦
        hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)],
      Finset.sum_image fun _ _ _ _ h ↦ he₂ h]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hx_at k]
  have hle_out : ‖(M.submatrix e₁ e₂).toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤
      ‖M.toEuclideanLin.toContinuousLinearMap xExt‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : m₁, ‖((M.submatrix e₁ e₂).mulVec x.ofLp) i‖ ^ 2 =
        ∑ j ∈ Finset.univ.image e₁, ‖(M.mulVec xExt.ofLp) j‖ ^ 2 := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ he₁ h]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hmul i]
    exact h1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact hle_out.trans ((pow_le_pow_left₀ (norm_nonneg _)
    (by simpa using M.toEuclideanLin.toContinuousLinearMap.le_of_opNorm_le hM xExt) 2).trans_eq
    hxExt_norm)

/-- Reindexing a finite complex matrix preserves its Euclidean operator norm. -/
theorem opNorm_reindex_eq {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (M : Matrix m₁ n₁ ℂ) :
    ‖(Matrix.reindex e₁ e₂ M).toEuclideanLin.toContinuousLinearMap‖ =
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  have h1 (x : EuclideanSpace ℂ n₁) : ‖(Matrix.reindex e₁ e₂ M).toEuclideanLin.toContinuousLinearMap
      (WithLp.toLp 2 (x.ofLp ∘ e₂.symm))‖ = ‖M.toEuclideanLin.toContinuousLinearMap x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv e₁.symm _ _ fun i ↦ ?_; congr 2
    change ((Matrix.reindex e₁ e₂ M).mulVec (x.ofLp ∘ e₂.symm)) i = (M.mulVec x.ofLp) (e₁.symm i)
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e₂.symm _ _ fun _ ↦ by simp
  have hnorm_eq (x : EuclideanSpace ℂ n₁) :
      ‖(WithLp.toLp 2 (x.ofLp ∘ e₂.symm) : EuclideanSpace ℂ n₂)‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]; exact Fintype.sum_equiv e₂.symm _ _ fun _ ↦ rfl
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · let x : EuclideanSpace ℂ n₁ := WithLp.toLp 2 (y.ofLp ∘ e₂)
    have hy : y = WithLp.toLp 2 (x.ofLp ∘ e₂.symm) := by ext j; simp [x]
    rw [hy, h1 x, hnorm_eq x]
    exact ContinuousLinearMap.le_opNorm (M.toEuclideanLin.toContinuousLinearMap) x
  · rw [← h1 x, ← hnorm_eq x]
    exact ContinuousLinearMap.le_opNorm
      ((Matrix.reindex e₁ e₂ M).toEuclideanLin.toContinuousLinearMap) _

end MatrixNormHelpers

section ErrataCounterexample

/-- On the normalized one-variable Szegő kernel `s = Complex.diagSeriesKernel (fun _ ↦ 1)` over the
open unit disc `Metric.ball (0 : Fin 1 → ℂ) 1` with co-invariant singleton index set `F = {0}` and
block size `J = 1`, positive semidefiniteness of `caratheodoryBlockMatrix` is neither necessary nor
sufficient for the existence of a contractive multiplier extension:
1. For `c = -1`, the constant function `Φ(z) = -1` extends `c` from `F` as a contractive multiplier
   of `(s, s)` with `‖C‖ ≤ 1`, whereas `C = [-1]` is not positive semidefinite.
2. For `c' = 2`, the block matrix `C' = [2]` is positive semidefinite, whereas `1 < ‖C'‖` and no
   contractive multiplier extension `cExt` agreeing with `c'` on `F` exists. -/
theorem errata_ccdef_literal_positivity_counterexample :
    let Ω : Set (Fin 1 → ℂ) := ball (0 : Fin 1 → ℂ) 1
    let kc : (Fin 1 → ℕ) → ℝ := fun _ ↦ 1
    let s : (Fin 1 → ℂ) → (Fin 1 → ℂ) → ℂ := Complex.diagSeriesKernel kc
    let F : Finset (Fin 1 → ℕ) := {0}
    let cNeg : (Fin 1 → ℕ) → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ -1
    let cPos : (Fin 1 → ℕ) → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 2
    IsNormalizedDiagHolomorphicKernelOn Ω s kc ∧ IsCoinvariant (F : Set (Fin 1 → ℕ)) ∧
      (∃ cExt : (Fin 1 → ℕ) → Matrix (Fin 1) (Fin 1) ℂ, (∀ a ∈ F, cExt a = cNeg a) ∧
        (∀ z ∈ Ω, Summable fun a : Fin 1 → ℕ ↦ (∏ j : Fin 1, z j ^ a j) • (cExt a)ᴴ) ∧
        (matrixMultiplierDefect (fun z w : Ω ↦ s z.1 w.1) (fun z w : Ω ↦ s z.1 w.1)
          (fun z ↦ ∑' a : Fin 1 → ℕ, (∏ j : Fin 1, z.1 j ^ a j) • (cExt a)ᴴ)).PosSemidef) ∧
      ‖(caratheodoryBlockMatrix kc kc (F := F) cNeg).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ∧
      ¬ (caratheodoryBlockMatrix kc kc (F := F) cNeg).PosSemidef ∧
      (caratheodoryBlockMatrix kc kc (F := F) cPos).PosSemidef ∧
      1 < ‖(caratheodoryBlockMatrix kc kc (F := F) cPos).toEuclideanLin.toContinuousLinearMap‖ ∧
      ¬ ∃ cExt : (Fin 1 → ℕ) → Matrix (Fin 1) (Fin 1) ℂ, (∀ a ∈ F, cExt a = cPos a) ∧
        (∀ z ∈ Ω, Summable fun a : Fin 1 → ℕ ↦ (∏ j : Fin 1, z j ^ a j) • (cExt a)ᴴ) ∧
        (matrixMultiplierDefect (fun z w : Ω ↦ s z.1 w.1) (fun z w : Ω ↦ s z.1 w.1)
          (fun z ↦ ∑' a : Fin 1 → ℕ, (∏ j : Fin 1, z.1 j ^ a j) • (cExt a)ᴴ)).PosSemidef := by
  classical
  intro Ω kc s F cNeg cPos
  have hs_norm : IsNormalizedDiagHolomorphicKernelOn Ω s kc :=
    isNormalizedDiagHolomorphicKernelOn_iff.mpr ⟨isDiagHolomorphicKernelOn_iff_diagConvDomain.mpr
      ⟨isOpen_ball, (convex_ball 0 1).isPreconnected, mem_ball_self zero_lt_one,
        fun _ ↦ zero_lt_one, Complex.diagConvDomain_const_one_finOne.symm.subset,
        fun _ _ _ _ ↦ rfl⟩, rfl⟩
  have hF : IsCoinvariant (F : Set (Fin 1 → ℕ)) := isCoinvariant_iff.mpr
    ⟨⟨0, by simp [F]⟩, fun b hb a hab ↦ by
      simp only [F, Finset.coe_singleton, mem_singleton_iff] at hb ⊢
      subst hb; exact le_antisymm hab fun _ ↦ Nat.zero_le _⟩
  let p₀ : F × Fin 1 := (⟨0, Finset.mem_singleton_self 0⟩, 0)
  have huniq : (Finset.univ : Finset (F × Fin 1)) = {p₀} := by
    ext ⟨⟨a, ha⟩, i⟩; simp [p₀, Finset.mem_singleton.mp ha, Fin.eq_zero i]
  have h200 : (2 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 2 := rfl
  have hentry_neg (p q : F × Fin 1) : caratheodoryBlockMatrix kc kc (F := F) cNeg p q = -1 := by
    rcases Finset.mem_singleton.mp (huniq ▸ Finset.mem_univ p) with rfl
    rcases Finset.mem_singleton.mp (huniq ▸ Finset.mem_univ q) with rfl
    simp [caratheodoryBlockMatrix_apply, p₀, kc, cNeg]
  have hentry_pos (p q : F × Fin 1) : caratheodoryBlockMatrix kc kc (F := F) cPos p q = 2 := by
    rcases Finset.mem_singleton.mp (huniq ▸ Finset.mem_univ p) with rfl
    rcases Finset.mem_singleton.mp (huniq ▸ Finset.mem_univ q) with rfl
    simp [caratheodoryBlockMatrix_apply, p₀, kc, cPos, h200]
  refine ⟨hs_norm, hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a ↦ if a = 0 then -1 else 0,
      fun a ha ↦ by simp [Finset.mem_singleton.mp ha, cNeg],
      fun z _ ↦ summable_of_ne_finset_zero (s := {0}) fun a ha ↦
        by simp [show a ≠ 0 from fun h0 ↦ ha (Finset.mem_singleton.mpr h0)], ?_⟩
    have hdef_zero : matrixMultiplierDefect (fun z w : Ω ↦ s z.1 w.1) (fun z w : Ω ↦ s z.1 w.1)
        (fun z ↦ ∑' a : Fin 1 → ℕ, (∏ j : Fin 1, z.1 j ^ a j) •
          (if a = 0 then (-1 : Matrix (Fin 1) (Fin 1) ℂ) else 0)ᴴ) = 0 := by
      ext ⟨z, i⟩ ⟨w, j⟩
      have htsum (u : Ω) : (∑' a : Fin 1 → ℕ, (∏ r : Fin 1, u.1 r ^ a r) •
          (if a = 0 then (-1 : Matrix (Fin 1) (Fin 1) ℂ) else 0)ᴴ) = -1 :=
        (tsum_eq_single 0 fun a ha ↦ by simp [ha]).trans (by simp)
      rw [matrixMultiplierDefect_apply, htsum z, htsum w, Fin.eq_zero i, Fin.eq_zero j]; simp
    rw [hdef_zero]; exact Matrix.PosSemidef.zero
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, huniq, Finset.sum_singleton, Finset.sum_singleton]
    have hmv : ((caratheodoryBlockMatrix kc kc (F := F) cNeg).mulVec x.ofLp) p₀ = -x.ofLp p₀ := by
      simp [Matrix.mulVec, dotProduct, huniq, hentry_neg]
    change ‖((caratheodoryBlockMatrix kc kc (F := F) cNeg).mulVec x.ofLp) p₀‖ ^ 2 ≤ _
    rw [hmv, norm_neg]
  · intro hpsd; have hd := (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := p₀))).1
    rw [hentry_neg] at hd; norm_num at hd
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext p q; simp [hentry_pos], fun v ↦ RCLike.nonneg_iff.mpr ?_⟩
    have hq : star v ⬝ᵥ (caratheodoryBlockMatrix kc kc (F := F) cPos).mulVec v =
        ((2 * Complex.normSq (v p₀) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, huniq, Finset.sum_singleton, Pi.star_apply, hentry_pos]
      rw [Complex.star_def, show starRingEnd ℂ (v p₀) * (2 * v p₀) =
        2 * (v p₀ * starRingEnd ℂ (v p₀)) by ring, Complex.mul_conj]; push_cast; rfl
    rw [hq, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg zero_le_two (Complex.normSq_nonneg _), rfl⟩
  · let v : EuclideanSpace ℂ (F × Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    have hv : ‖v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq, huniq]
      simp [v]
    have hCv : ‖(caratheodoryBlockMatrix kc kc (F := F) cPos).toEuclideanLin.toContinuousLinearMap
        v‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, huniq,
        Finset.sum_singleton]
      change ‖((caratheodoryBlockMatrix kc kc (F := F) cPos).mulVec v.ofLp) p₀‖ ^ 2 = 2 ^ 2
      simp [Matrix.mulVec, dotProduct, huniq, hentry_pos, v]
    have hle := ContinuousLinearMap.le_opNorm
      (caratheodoryBlockMatrix kc kc (F := F) cPos).toEuclideanLin.toContinuousLinearMap v
    rw [hCv, hv, mul_one] at hle; linarith
  · rintro ⟨cExt, hagree, _, hpsd⟩
    let z₀ : Ω := ⟨0, mem_ball_self zero_lt_one⟩
    have hs00 : s z₀.1 z₀.1 = 1 := hs_norm.eval_zero_left z₀.2
    have hΦ0 : (∑' a : Fin 1 → ℕ, (∏ j : Fin 1, z₀.1 j ^ a j) • (cExt a)ᴴ) = 2 := by
      rw [tsum_eq_single 0]
      · simp [hagree 0 (Finset.mem_singleton_self 0), cPos]
      · intro a ha
        have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun j ↦ by fin_cases j; exact h0)
        simp [z₀, zero_pow ha0]
    have hd := (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := (z₀, (0 : Fin 1))))).1
    rw [matrixMultiplierDefect_apply, hs00, hΦ0] at hd
    have hmul : ((2 : Matrix (Fin 1) (Fin 1) ℂ) * (2 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) 0 0 = 4 := by
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, h200]; norm_num
    rw [hmul] at hd; norm_num at hd

end ErrataCounterexample
end Papers.arxiv_2405_16319
