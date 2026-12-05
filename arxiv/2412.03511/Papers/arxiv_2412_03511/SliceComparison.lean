module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.Defs

import PaperLib.Probability.GenericChaining.FerniqueTalagrand
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Hypercube Slice Gaussian Comparison and Soft-OGP Threshold Gaps

Gaussian comparison, slice-maximum concentration, planted/null slice tail bounds, and pure
$p$-spin Mills-ratio threshold asymptotics (under standard Lean axioms) for Ahmed El Alaoui,
*Near-optimal shattering in the Ising pure $p$-spin and rarity of solutions returned by stable
algorithms* (`arXiv:2412.03511`).

## Main declarations

- `Papers.arxiv_2412_03511.overlapSlice`,
  `Papers.arxiv_2412_03511.overlapSlice_nonempty`:
  Hamming sphere $\{\sigma' \in \{-1, +1\}^N : d_H(\sigma_0, \sigma') = k\}$ at overlap
  $q = 1 - 2k/N$ and its nonemptiness for $k \le N$.
- `Papers.arxiv_2412_03511.integral_abs_add_gaussianReal`,
  `Papers.arxiv_2412_03511.integral_sup'_hamiltonian_overlapSlice_le`,
  `Papers.arxiv_2412_03511.integral_sup'_hamiltonian_overlapSlice_zero`:
  shifted folded-normal expectation $\mathbb{E}|g_1 + h| = h(2\Phi(h) - 1) + 2\varphi(h)$ and
  the Sudakov–Fernique Gaussian width bound on the slice maximum of $H_N$.
- `Papers.arxiv_2412_03511.lipschitzWith_sup'_hamiltonian`,
  `Papers.arxiv_2412_03511.measureReal_exists_overlapSlice_hamiltonian_ge_le`,
  `Papers.arxiv_2412_03511.measureReal_exists_overlapSlice_zero_hamiltonian_ge_le`:
  $\sqrt{N\xi(1)}$-Lipschitz regularity and Gaussian concentration tail bounds on slice maxima.
- `Papers.arxiv_2412_03511.plantedMeasure_real_exists_slice_le`,
  `Papers.arxiv_2412_03511.measureReal_exists_superLevel_overlap_ge_le`:
  exponentially small planted slice probability across $[\underline{q}, \overline{q}]$ and
  unplanted ($\tau = 1$) super-level overlap tail above $\underline{q}$.
- `Papers.arxiv_2412_03511.exists_interval_gap_of_gt_upperDynThreshold`,
  `Papers.arxiv_2412_03511.exists_purePSpin_soft_ogp_params`,
  `Papers.arxiv_2412_03511.upperDynThreshold_purePSpin_le_asymptotic`:
  strict uniform gap above $\bar{\beta}_d$ for general mixtures and quantitative Mills-ratio
  parameter control and threshold upper bound for the pure $p$-spin model.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`), Section 3:
  - Equations (3.2)–(3.5), lines 319–341: `lipschitzWith_sup'_hamiltonian`,
    `measureReal_exists_overlapSlice_hamiltonian_ge_le`,
    `plantedMeasure_real_exists_slice_le`, `measureReal_exists_superLevel_overlap_ge_le`.
  - Equations (3.6)–(3.10), lines 342–361: `overlapSlice`, `overlapSlice_nonempty`,
    `integral_abs_add_gaussianReal`, `integral_sup'_hamiltonian_overlapSlice_le`.
  - Equations (3.11)–(3.14), lines 362–399: `exists_interval_gap_of_gt_upperDynThreshold`,
    `exists_purePSpin_soft_ogp_params`, `upperDynThreshold_purePSpin_le_asymptotic`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Hypercube overlap slice and Sudakov–Fernique Gaussian width bound -/

/-- Hamming sphere $\{\sigma' \in \{-1, +1\}^N : d_H(\sigma_0, \sigma') = k\}$ around $\sigma_0$,
corresponding for $N \ge 1$ to normalized overlap $q = 1 - 2k/N$. -/
def overlapSlice {N : ℕ} (σ₀ : Fin N → Bool) (k : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun σ' ↦ hammingDist σ₀ σ' = k

lemma overlapSlice_def {N : ℕ} (σ₀ : Fin N → Bool) (k : ℕ) :
    overlapSlice σ₀ k = Finset.univ.filter fun σ' ↦ hammingDist σ₀ σ' = k := by rfl

@[simp, grind =] lemma mem_overlapSlice_iff {N : ℕ} {σ₀ σ' : Fin N → Bool} {k : ℕ} :
    σ' ∈ overlapSlice σ₀ k ↔ hammingDist σ₀ σ' = k := by
  simp [overlapSlice_def]

@[simp, grind =] theorem overlapSlice_zero {N : ℕ} (σ₀ : Fin N → Bool) :
    overlapSlice σ₀ 0 = {σ₀} := by
  ext σ'; simp [eq_comm]

theorem pSpinOverlap_of_mem_overlapSlice {N : ℕ} (hN : 1 ≤ N) {σ₀ σ' : Fin N → Bool} {k : ℕ}
    (h : σ' ∈ overlapSlice σ₀ k) :
    pSpinOverlap σ₀ σ' = 1 - 2 * (k : ℝ) / (N : ℝ) := by
  rw [pSpinOverlap_eq_one_sub_two_normHammingDist hN, normHammingDist_def,
    mem_overlapSlice_iff.mp h, mul_div_assoc]

private lemma pSpinOverlap_mem_Icc_of_pos {N : ℕ} (hN : 1 ≤ N) (σ₁ σ₂ : Fin N → Bool) :
    pSpinOverlap σ₁ σ₂ ∈ Icc (-1 : ℝ) 1 := by
  rw [pSpinOverlap_eq_one_sub_two_normHammingDist hN, normHammingDist_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : (hammingDist σ₁ σ₂ : ℝ) ≤ N := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (hammingDist_le_card_fintype (x := σ₁) (y := σ₂))
  exact ⟨by linarith [(div_le_one hNpos).mpr hle],
    by linarith [div_nonneg (Nat.cast_nonneg (hammingDist σ₁ σ₂)) hNpos.le]⟩

/-- For every $\sigma_0 \in \{-1, +1\}^N$ and $k \le N$, the Hamming sphere of radius $k$ around
$\sigma_0$ is nonempty. -/
theorem overlapSlice_nonempty {N : ℕ} (σ₀ : Fin N → Bool) {k : ℕ} (hk : k ≤ N) :
    (overlapSlice σ₀ k).Nonempty := by
  let σ' : Fin N → Bool := fun i ↦ if i.1 < k then !(σ₀ i) else σ₀ i
  refine ⟨σ', mem_overlapSlice_iff.mpr ?_⟩
  rw [hammingDist]
  have hfilter : (Finset.univ.filter fun i : Fin N ↦ σ₀ i ≠ σ' i) =
      Finset.univ.filter fun i : Fin N ↦ i.1 < k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ']
    split_ifs with hi <;> cases σ₀ i <;> simp [hi]
  rw [hfilter]
  have hbij : (Finset.univ.filter fun i : Fin N ↦ i.1 < k).card =
      (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij
      (fun (i : Fin N) (hi : i ∈ Finset.univ.filter fun i : Fin N ↦ i.1 < k) ↦
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (congr_arg (Fin.val (n := k)) heq))
      (fun j _ ↦ ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  simpa using hbij

/-- Shifted folded-normal expectation $\mathbb{E}|Z + h| = h(2\Phi(h) - 1) + 2\varphi(h)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
theorem integral_abs_add_gaussianReal (h : ℝ) :
    ∫ z : ℝ, |z + h| ∂gaussianReal 0 1 =
      h * (2 * stdNormalCDF h - 1) + 2 * gaussianPDFReal 0 1 h := by
  have hpt : (fun z : ℝ ↦ |z + h|) =
      fun z : ℝ ↦ 2 * (Ioi (-h)).indicator (fun u : ℝ ↦ u + h) z - (z + h) := by
    ext z
    by_cases hz : -h < z
    · rw [Set.indicator_of_mem hz, abs_of_pos (by linarith)]; ring
    · rw [Set.indicator_of_notMem hz, abs_of_nonpos (by linarith)]; ring
  have hint_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' measurable_id.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by simp)
  have hint_lin : Integrable (fun z : ℝ ↦ z + h) (gaussianReal 0 1) :=
    hint_id.add (integrable_const h)
  have hint_ind : Integrable ((Ioi (-h)).indicator fun u : ℝ ↦ u + h) (gaussianReal 0 1) :=
    hint_lin.indicator measurableSet_Ioi
  have hmean : ∫ z : ℝ, (z + h) ∂gaussianReal 0 1 = h := by
    rw [integral_add hint_id (integrable_const h), integral_id_gaussianReal, integral_const]
    simp
  have hint_pdf_z : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
    simpa [smul_eq_mul, mul_comm] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero (g := fun z : ℝ ↦ z)).mp hint_id
  have hint_pdf_one : Integrable (gaussianPDFReal 0 1) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)
  have hIoi_dens : ∫ z : ℝ, (Ioi (-h)).indicator (fun u : ℝ ↦ u + h) z ∂gaussianReal 0 1 =
      ∫ z : ℝ in Ioi (-h), (z * gaussianPDFReal 0 1 z + h * gaussianPDFReal 0 1 z) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hind_eq : (fun z : ℝ ↦ gaussianPDFReal 0 1 z •
        (Ioi (-h)).indicator (fun u : ℝ ↦ u + h) z) =
        (Ioi (-h)).indicator fun z : ℝ ↦ z * gaussianPDFReal 0 1 z + h * gaussianPDFReal 0 1 z := by
      ext z; by_cases hz : z ∈ Ioi (-h) <;> simp [hz, smul_eq_mul]; ring
    rw [hind_eq, integral_indicator measurableSet_Ioi]
  have htend_pdf : Tendsto (fun z : ℝ ↦ -gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
        atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const two_pos)))
    rw [mul_zero] at h1
    simpa using (h1.neg).congr fun z ↦ by rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hderiv_pdf : ∀ x ∈ Ici (-h),
      HasDerivAt (fun z : ℝ ↦ -gaussianPDFReal 0 1 z) (x * gaussianPDFReal 0 1 x) x := by
    intro x _
    convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg using 1
    simp
  have hIoi_z : ∫ z : ℝ in Ioi (-h), z * gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 h := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_pdf hint_pdf_z.integrableOn htend_pdf]
    simp [TauCeti.Probability.gaussianPDFReal_zero_neg]
  have hIoi_const : ∫ z : ℝ in Ioi (-h), h * gaussianPDFReal 0 1 z = h * stdNormalCDF h := by
    rw [integral_const_mul, ← gaussianQ_eq_integral_gaussianPDFReal, gaussianQ_neg,
      stdNormalCDF_def]
  rw [hpt, integral_sub (hint_ind.const_mul 2) hint_lin, integral_const_mul, hmean, hIoi_dens,
    integral_add hint_pdf_z.integrableOn (hint_pdf_one.const_mul h).integrableOn, hIoi_z,
    hIoi_const]
  ring

private lemma finset_sup'_inner_eq_univ {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset α} (hS : S.Nonempty) (f : α → E) (g : E) :
    S.sup' hS (fun a ↦ ⟪f a, g⟫) =
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hS)))
        (fun i : Fin S.card ↦ ⟪f (S.equivFin.symm i).1, g⟫) := by
  let e := S.equivFin.symm
  have hne : (Finset.univ : Finset (Fin S.card)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hS))
  refine le_antisymm (Finset.sup'_le hS _ fun a ha ↦ ?_)
    (Finset.sup'_le hne _ fun i _ ↦ Finset.le_sup' (fun b ↦ ⟪f b, g⟫) (e i).2)
  have hi : (e (e.symm ⟨a, ha⟩)).1 = a := congr_arg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
  exact hi ▸ Finset.le_sup' (fun j : Fin S.card ↦ ⟪f (e j).1, g⟫) (Finset.mem_univ _)

private lemma sudakov_fernique_finset_le {α E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {S : Finset α} (hS : S.Nonempty) (x : α → E₁) (y : α → E₂)
    (hcomp : ∀ a ∈ S, ∀ b ∈ S, ‖x a - x b‖ ≤ ‖y a - y b‖) :
    ∫ g, S.sup' hS (fun a ↦ ⟪x a, g⟫) ∂stdGaussian E₁ ≤
      ∫ g, S.sup' hS (fun a ↦ ⟪y a, g⟫) ∂stdGaussian E₂ := by
  have hm : NeZero S.card := ⟨Finset.card_ne_zero.mpr hS⟩
  simp_rw [finset_sup'_inner_eq_univ hS]
  exact sudakov_fernique_le (fun i ↦ x (S.equivFin.symm i).1) (fun i ↦ y (S.equivFin.symm i).1)
    fun i j ↦ hcomp _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2

private lemma lipschitzWith_sup'_inner {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset α} (hS : S.Nonempty) (x : α → E) {C : ℝ≥0} (hC : ∀ a ∈ S, ‖x a‖ ≤ C) :
    LipschitzWith C (fun g : E ↦ S.sup' hS (fun a ↦ ⟪x a, g⟫)) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [Real.dist_eq, abs_le]
  have hdir : ∀ u v : E,
      S.sup' hS (fun a ↦ ⟪x a, u⟫) - S.sup' hS (fun a ↦ ⟪x a, v⟫) ≤ (C : ℝ) * dist u v := by
    intro u v
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le hS _ fun a ha ↦ ?_
    have h1 : ⟪x a, u⟫ - ⟪x a, v⟫ ≤ (C : ℝ) * dist u v := by
      rw [← inner_sub_right, dist_eq_norm]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC a ha) (norm_nonneg _)))
    linarith [Finset.le_sup' (fun b ↦ ⟪x b, v⟫) ha]
  have h21 := hdir g₂ g₁
  rw [dist_comm] at h21
  exact ⟨by linarith, hdir g₁ g₂⟩

private lemma integral_sup'_spinVec_overlapSlice_le {N : ℕ} (hN : 1 ≤ N)
    (σ₀ : Fin N → Bool) {k : ℕ} (hk : k ≤ N) (h : ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin N),
      (overlapSlice σ₀ k).sup' (overlapSlice_nonempty σ₀ hk) (fun σ' ↦ ⟪spinVec σ', g⟫)
        ∂stdGaussian (EuclideanSpace ℝ (Fin N)) ≤
      (N : ℝ) * (h * (2 * stdNormalCDF h - 1 - (1 - 2 * (k : ℝ) / (N : ℝ))) +
        2 * gaussianPDFReal 0 1 h) := by
  set q : ℝ := 1 - 2 * (k : ℝ) / (N : ℝ)
  have hne := overlapSlice_nonempty σ₀ hk
  have hpt : ∀ g : EuclideanSpace ℝ (Fin N),
      (overlapSlice σ₀ k).sup' hne (fun σ' ↦ ⟪spinVec σ', g⟫) ≤
        (∑ i : Fin N, |isingSpin (σ₀ i) * g i + h|) - (N : ℝ) * h * q := by
    intro g
    refine Finset.sup'_le hne _ fun σ' hσ' ↦ ?_
    have hov : ⟪spinVec σ', spinVec σ₀⟫ = (N : ℝ) * q := by
      rw [real_inner_comm, inner_spinVec_eq_mul_overlap, pSpinOverlap_of_mem_overlapSlice hN hσ']
    have h1 : ⟪spinVec σ', g + h • spinVec σ₀⟫ = ⟪spinVec σ', g⟫ + h * ((N : ℝ) * q) := by
      rw [inner_add_right, inner_smul_right, hov]
    have h2 : ⟪spinVec σ', g + h • spinVec σ₀⟫ =
        ∑ i : Fin N, isingSpin (σ' i) * (g i + h * isingSpin (σ₀ i)) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
    have hident : ⟪spinVec σ', g⟫ =
        (∑ i : Fin N, isingSpin (σ' i) * (g i + h * isingSpin (σ₀ i))) - (N : ℝ) * h * q := by
      linarith
    rw [hident]
    refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) _
    have habs1 : isingSpin (σ' i) * (g i + h * isingSpin (σ₀ i)) ≤
        |g i + h * isingSpin (σ₀ i)| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_isingSpin, one_mul])
    have habs2 : |g i + h * isingSpin (σ₀ i)| = |isingSpin (σ₀ i) * g i + h| := by
      cases σ₀ i
      · simp only [isingSpin_false, mul_neg, mul_one, neg_mul, one_mul]
        rw [← abs_neg]; ring_nf
      · simp only [isingSpin_true, mul_one, one_mul]
    exact habs1.trans_eq habs2
  have hcoord : ∀ i : Fin N,
      Integrable (fun g : EuclideanSpace ℝ (Fin N) ↦ |isingSpin (σ₀ i) * g i + h|)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) ∧
      ∫ g : EuclideanSpace ℝ (Fin N), |isingSpin (σ₀ i) * g i + h|
        ∂stdGaussian (EuclideanSpace ℝ (Fin N)) =
        h * (2 * stdNormalCDF h - 1) + 2 * gaussianPDFReal 0 1 h := by
    intro i
    let v : EuclideanSpace ℝ (Fin N) := isingSpin (σ₀ i) • EuclideanSpace.single i 1
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) := innerSL ℝ v
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_isingSpin, one_mul,
        PiLp.norm_single (p := 2) (fun _ : Fin N ↦ ℝ) i (1 : ℝ), norm_one]
    have hL_apply : ∀ g : EuclideanSpace ℝ (Fin N), L g = isingSpin (σ₀ i) * g i := fun g ↦ by
      change ⟪v, g⟫ = _; simp [v, inner_smul_left, EuclideanSpace.inner_single_left]
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin N))).map L = gaussianReal 0 1 := by
      rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
        variance_dual_stdGaussian, innerSL_apply_norm]
      congr 1; ext; simp [hv_norm]
    have hf_int : Integrable (fun z : ℝ ↦ |z + h|) (gaussianReal 0 1) := by
      have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
          measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ by simp)
      exact (hid.add (integrable_const h)).abs
    have hcomp_int : Integrable (fun g : EuclideanSpace ℝ (Fin N) ↦ |L g + h|)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
      rw [← hmap] at hf_int; exact hf_int.comp_measurable L.continuous.measurable
    have hcomp_eq : ∫ g : EuclideanSpace ℝ (Fin N), |L g + h|
        ∂stdGaussian (EuclideanSpace ℝ (Fin N)) = ∫ z : ℝ, |z + h| ∂gaussianReal 0 1 := by
      rw [← hmap, integral_map L.continuous.measurable.aemeasurable
        (by fun_prop : Continuous fun z : ℝ ↦ |z + h|).aestronglyMeasurable]
    simp_rw [hL_apply] at hcomp_int hcomp_eq
    exact ⟨hcomp_int, hcomp_eq.trans (integral_abs_add_gaussianReal h)⟩
  have hlhs_int : Integrable
      (fun g : EuclideanSpace ℝ (Fin N) ↦ (overlapSlice σ₀ k).sup' hne (fun σ' ↦ ⟪spinVec σ', g⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
    integrable_of_lipschitzWith_stdGaussian
      (lipschitzWith_sup'_inner hne spinVec
        (C := (⟨Real.sqrt N, Real.sqrt_nonneg _⟩ : ℝ≥0)) fun σ' _ ↦ (norm_spinVec σ').le)
  have hsum_int := integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).1
  refine (integral_mono hlhs_int (hsum_int.sub (integrable_const _)) hpt).trans_eq ?_
  change ∫ g : EuclideanSpace ℝ (Fin N),
      ((fun a : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, |isingSpin (σ₀ i) * a i + h|) g -
        (fun _ ↦ (N : ℝ) * h * q) g) ∂stdGaussian (EuclideanSpace ℝ (Fin N)) = _
  rw [integral_sub hsum_int (integrable_const _),
    integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1, integral_const]
  simp_rw [(hcoord _).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Sudakov–Fernique upper bound on the expected maximum of $H_N(\sigma'; \mathbf{G})$ over the
Hamming sphere of radius $k$ with normalized overlap $q = 1 - 2k/N \in (-1, 1)$:
$\mathbb{E} \max_{\sigma' \in \mathrm{Slice}(\sigma_0, k)} H_N(\sigma'; \mathbf{G}) \le
2\sqrt{\xi'(1)}\, N\, \varphi(\Phi^{-1}((1 + q)/2))$. -/
theorem integral_sup'_hamiltonian_overlapSlice_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (σ₀ : Fin N → Bool) {k : ℕ} (hk : k ≤ N)
    (hq : 1 - 2 * (k : ℝ) / (N : ℝ) ∈ Ioo (-1 : ℝ) 1) :
    ∫ G : DisorderSpace N P,
      (overlapSlice σ₀ k).sup' (overlapSlice_nonempty σ₀ hk) (fun σ' ↦ hamiltonian γ G σ')
        ∂stdGaussian (DisorderSpace N P) ≤
      2 * Real.sqrt (pSpinCovDeriv γ 1) * (N : ℝ) *
        gaussianPDFReal 0 1 (stdNormalQuantile ((1 + (1 - 2 * (k : ℝ) / (N : ℝ))) / 2)) := by
  set q : ℝ := 1 - 2 * (k : ℝ) / (N : ℝ)
  set c : ℝ := Real.sqrt (pSpinCovDeriv γ 1)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hne := overlapSlice_nonempty σ₀ hk
  have hcomp : ∀ σ₁ ∈ overlapSlice σ₀ k, ∀ σ₂ ∈ overlapSlice σ₀ k,
      ‖spinFeature (P := P) γ σ₁ - spinFeature (P := P) γ σ₂‖ ≤
        ‖c • spinVec σ₁ - c • spinVec σ₂‖ := by
    intro σ₁ _ σ₂ _
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_spinFeature_sub_sq hN hγ,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hc_nn, mul_pow,
      Real.sq_sqrt hγ.covDeriv_one_pos.le, norm_spinVec_sub_sq]
    have hinc := hγ.covSeries_one_sub_le_covDeriv_one_mul (pSpinOverlap_mem_Icc_of_pos hN σ₁ σ₂)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hsf := sudakov_fernique_finset_le hne (spinFeature (P := P) γ) (fun σ' ↦ c • spinVec σ')
    hcomp
  simp_rw [← hamiltonian_eq_inner_spinFeature] at hsf
  have hrhs_scale : (fun g : EuclideanSpace ℝ (Fin N) ↦
      (overlapSlice σ₀ k).sup' hne (fun σ' ↦ ⟪c • spinVec σ', g⟫)) =
      fun g ↦ c * (overlapSlice σ₀ k).sup' hne (fun σ' ↦ ⟪spinVec σ', g⟫) := by
    ext g; simp_rw [inner_smul_left, RCLike.conj_to_real]
    exact (Finset.apply_sup'_eq_sup'_comp hne _ (fun a b ↦ mul_max_of_nonneg a b hc_nn)).symm
  rw [hrhs_scale, integral_const_mul] at hsf
  set h : ℝ := stdNormalQuantile ((1 + q) / 2)
  have hp_mem : (1 + q) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hvec' : ∫ g : EuclideanSpace ℝ (Fin N),
      (overlapSlice σ₀ k).sup' hne (fun σ' ↦ ⟪spinVec σ', g⟫)
        ∂stdGaussian (EuclideanSpace ℝ (Fin N)) ≤
      2 * (N : ℝ) * gaussianPDFReal 0 1 h := by
    refine (integral_sup'_spinVec_overlapSlice_le hN σ₀ hk h).trans_eq ?_
    change (N : ℝ) * (h * (2 * stdNormalCDF h - 1 - q) + 2 * gaussianPDFReal 0 1 h) = _
    rw [stdNormalCDF_stdNormalQuantile hp_mem]; ring
  exact (hsf.trans (mul_le_mul_of_nonneg_left hvec' hc_nn)).trans_eq (by ring)

/-- At radius $k = 0$, the overlap slice is the singleton $\{\sigma_0\}$ and its expected maximum
under standard Gaussian disorder vanishes. -/
theorem integral_sup'_hamiltonian_overlapSlice_zero {N P : ℕ} (γ : ℕ → ℝ) (σ₀ : Fin N → Bool) :
    ∫ G : DisorderSpace N P,
      (overlapSlice σ₀ 0).sup' (overlapSlice_nonempty σ₀ (Nat.zero_le N))
        (fun σ' ↦ hamiltonian γ G σ') ∂stdGaussian (DisorderSpace N P) = 0 := by
  have hpt : (fun G : DisorderSpace N P ↦
      (overlapSlice σ₀ 0).sup' (overlapSlice_nonempty σ₀ (Nat.zero_le N))
        (fun σ' ↦ hamiltonian γ G σ')) = fun G ↦ ⟪spinFeature (P := P) γ σ₀, G⟫ := by
    ext G; simp [hamiltonian_eq_inner_spinFeature]
  rw [hpt]
  simpa using integral_strongDual_stdGaussian (innerSL ℝ (spinFeature (P := P) γ σ₀))

/-! ### Gaussian concentration tail bounds on slice maxima -/

/-- For any nonempty subset $S \subseteq \{-1, +1\}^N$, the disorder map
$\mathbf{G} \mapsto \max_{\sigma' \in S} H_N(\sigma'; \mathbf{G})$ is
$\sqrt{N\xi(1)}$-Lipschitz on $\mathbb{R}^M$. -/
theorem lipschitzWith_sup'_hamiltonian {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {S : Finset (Fin N → Bool)} (hS : S.Nonempty) :
    LipschitzWith ⟨Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1), Real.sqrt_nonneg _⟩
      (fun G : DisorderSpace N P ↦ S.sup' hS (fun σ' ↦ hamiltonian γ G σ')) := by
  simp_rw [hamiltonian_eq_inner_spinFeature]
  exact lipschitzWith_sup'_inner hS (spinFeature (P := P) γ) fun σ' _ ↦
    (norm_spinFeature hN hγ σ').le

private lemma measureReal_sup'_hamiltonian_ge_le {N P : ℕ} (hN : 1 ≤ N)
    {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) (σ₀ : Fin N → Bool) {k : ℕ} (hk : k ≤ N)
    {m θ : ℝ} (hθ : m ≤ θ)
    (hexp : ∫ G : DisorderSpace N P,
      (overlapSlice σ₀ k).sup' (overlapSlice_nonempty σ₀ hk) (hamiltonian γ G)
        ∂stdGaussian (DisorderSpace N P) ≤ m * (N : ℝ)) :
    (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P | ∃ σ' ∈ overlapSlice σ₀ k, θ * (N : ℝ) ≤ hamiltonian γ G σ'} ≤
      Real.exp (-(N : ℝ) * (θ - m) ^ 2 / (2 * pSpinCovSeries γ 1)) := by
  have hne := overlapSlice_nonempty σ₀ hk
  set f : DisorderSpace N P → ℝ := fun G ↦ (overlapSlice σ₀ k).sup' hne (hamiltonian γ G)
  have hsub : {G : DisorderSpace N P | ∃ σ' ∈ overlapSlice σ₀ k, θ * (N : ℝ) ≤ hamiltonian γ G σ'}
      ⊆ {G : DisorderSpace N P |
          (θ - m) * (N : ℝ) ≤ f G - ∫ G', f G' ∂stdGaussian (DisorderSpace N P)} := by
    rintro G ⟨σ', hσ', hle⟩
    have hfG : θ * (N : ℝ) ≤ f G := hle.trans (Finset.le_sup' (hamiltonian γ G) hσ')
    change (θ - m) * (N : ℝ) ≤ f G - ∫ G', f G' ∂stdGaussian (DisorderSpace N P); linarith
  have ht_nn : 0 ≤ (θ - m) * (N : ℝ) := mul_nonneg (sub_nonneg.mpr hθ) (Nat.cast_nonneg N)
  have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    (lipschitzWith_sup'_hamiltonian hN hγ hne) ht_nn
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans_eq ?_)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hξ0 : pSpinCovSeries γ 1 ≠ 0 := hγ.covSeries_one_pos.ne'
  have hK :
      ((⟨Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1), Real.sqrt_nonneg _⟩ : ℝ≥0) : ℝ) ^ 2 =
        (N : ℝ) * pSpinCovSeries γ 1 :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hγ.covSeries_one_pos.le)
  change Real.exp (-((θ - m) * (N : ℝ)) ^ 2 /
      (2 * ((⟨Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1), Real.sqrt_nonneg _⟩ : ℝ≥0) : ℝ) ^ 2)) = _
  rw [hK]; field_simp [hN0, hξ0]

/-- Gaussian concentration tail bound on the slice maximum of $H_N(\sigma'; \mathbf{G})$ at radius
$k \le N$ with normalized overlap $q = 1 - 2k/N \in (-1, 1)$. -/
theorem measureReal_exists_overlapSlice_hamiltonian_ge_le {N P : ℕ} (hN : 1 ≤ N)
    {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) (σ₀ : Fin N → Bool) {k : ℕ} (hk : k ≤ N)
    (hq : 1 - 2 * (k : ℝ) / (N : ℝ) ∈ Ioo (-1 : ℝ) 1) {θ : ℝ}
    (hθ : 2 * Real.sqrt (pSpinCovDeriv γ 1) *
      gaussianPDFReal 0 1 (stdNormalQuantile ((1 + (1 - 2 * (k : ℝ) / (N : ℝ))) / 2)) ≤ θ) :
    (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P | ∃ σ' ∈ overlapSlice σ₀ k, θ * (N : ℝ) ≤ hamiltonian γ G σ'} ≤
      Real.exp (-(N : ℝ) *
        (θ - 2 * Real.sqrt (pSpinCovDeriv γ 1) *
          gaussianPDFReal 0 1
            (stdNormalQuantile ((1 + (1 - 2 * (k : ℝ) / (N : ℝ))) / 2))) ^ 2 /
        (2 * pSpinCovSeries γ 1)) := by
  refine measureReal_sup'_hamiltonian_ge_le hN hγ σ₀ hk hθ ?_
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    integral_sup'_hamiltonian_overlapSlice_le hN hγ σ₀ hk hq

/-- Gaussian concentration tail bound on the singleton slice $k = 0$ ($q = 1$). -/
theorem measureReal_exists_overlapSlice_zero_hamiltonian_ge_le {N P : ℕ} (hN : 1 ≤ N)
    {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) (σ₀ : Fin N → Bool) {θ : ℝ} (hθ : 0 ≤ θ) :
    (stdGaussian (DisorderSpace N P)).real
      {G : DisorderSpace N P | ∃ σ' ∈ overlapSlice σ₀ 0, θ * (N : ℝ) ≤ hamiltonian γ G σ'} ≤
      Real.exp (-(N : ℝ) * θ ^ 2 / (2 * pSpinCovSeries γ 1)) := by
  simpa using measureReal_sup'_hamiltonian_ge_le hN hγ σ₀ (Nat.zero_le N) hθ
    (by rw [integral_sup'_hamiltonian_overlapSlice_zero, zero_mul])

/-! ### Planted and unplanted ($\tau = 1$) slice tail bounds -/

private lemma measureReal_map_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  simp [Measure.real_def, Measure.map_apply hf hs]

private lemma measureReal_prod_le_of_fiber_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (hfib : ∀ a : α, ν.real (Prod.mk a ⁻¹' S) ≤ B) :
    (μ.prod ν).real S ≤ B := by
  have hle : (μ.prod ν) S ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ a, ν (Prod.mk a ⁻¹' S) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal B ∂μ := lintegral_mono fun a ↦ by
            rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hfib a)
      _ = ENNReal.ofReal B := by simp
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

/-- Antitonicity of $q \mapsto \varphi(\Phi^{-1}((1 + q)/2))$ on $(0, 1)$. -/
theorem antitoneOn_gaussianPDFReal_stdNormalQuantile :
    AntitoneOn (fun q : ℝ ↦ gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)))
      (Ioo (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hle
  have hp₁ : (1 + q₁) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩
  have hp₂ : (1 + q₂) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩
  exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
    (stdNormalQuantile_pos_of_gt_half (by linarith [hq₁.1]) hp₁.2).le
    (stdNormalQuantile_pos_of_gt_half (by linarith [hq₂.1]) hp₂.2).le
    (strictMonoOn_stdNormalQuantile.monotoneOn hp₁ hp₂ (by linarith))

/-- Under the planted ensemble $\nu_{\mathrm{pl}}$, if the uniform slice-gap condition holds on
$[\underline{q}, \overline{q}] \subset (0, 1)$ with margin $\Delta > 0$, the probability of
observing a configuration $\sigma' \in S_{(1 - \varepsilon)\beta}(\mathbf{G}_\tau)$ with overlap
$\langle \sigma, \sigma'\rangle / N \in [\underline{q}, \overline{q}]$ is at most
$(N + 1) \exp(-N \Delta^2 / (2\xi(1)))$. -/
theorem plantedMeasure_real_exists_slice_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β τ lbq ubq ε Δ : ℝ} (hβ : 0 ≤ β)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hlbq : 0 < lbq) (hubq : ubq < 1) (hΔ : 0 < Δ)
    (hgap : ∀ q ∈ Icc lbq ubq,
      2 * Real.sqrt (pSpinCovDeriv γ 1) *
        gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) + Δ ≤
        (1 - ε) * β * pSpinCovSeries γ 1 - β * pSpinCovSeries γ q) :
    (plantedMeasure γ β τ).real
      {t : TripleSpace N P |
        ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) t.2.1,
          lbq ≤ pSpinOverlap t.2.2 σ' ∧ pSpinOverlap t.2.2 σ' ≤ ubq} ≤
      ((N + 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) := by
  let E : Set (TripleSpace N P) :=
    {t : TripleSpace N P |
      ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) t.2.1,
        lbq ≤ pSpinOverlap t.2.2 σ' ∧ pSpinOverlap t.2.2 σ' ≤ ubq}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ σ' : Fin N → Bool,
        ({t : TripleSpace N P |
            (1 - ε) * β * pSpinCovSeries γ 1 * (N : ℝ) ≤ hamiltonian γ t.2.1 σ'} ∩
          ((fun t : TripleSpace N P ↦ t.2.2) ⁻¹'
            {σ : Fin N → Bool | lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq})) := by
      ext t; simp [E]
    rw [heq]
    refine MeasurableSet.iUnion fun σ' ↦ MeasurableSet.inter ?_ ?_
    · simp_rw [hamiltonian_eq_inner_spinFeature]
      exact measurableSet_le measurable_const
        ((continuous_const.inner (continuous_fst.comp continuous_snd)).measurable)
    · exact (measurable_snd.comp measurable_snd)
        (MeasurableSet.of_discrete :
          MeasurableSet {σ : Fin N → Bool | lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq})
  let Ψ : (Fin N → Bool) × (DisorderSpace N P × DisorderSpace N P) → TripleSpace N P :=
    fun s ↦
      let G := β • spinFeature (P := P) γ s.1 + s.2.1
      (G, gaussianCorrInterp τ G s.2.2, s.1)
  have hΨ_meas : Measurable Ψ := by
    have hfeat_cont : Continuous (fun σ : Fin N → Bool ↦ β • spinFeature (P := P) γ σ) :=
      continuous_of_discreteTopology
    have hG : Continuous (fun s : (Fin N → Bool) × (DisorderSpace N P × DisorderSpace N P) ↦
        β • spinFeature (P := P) γ s.1 + s.2.1) :=
      (hfeat_cont.comp continuous_fst).add (continuous_fst.comp continuous_snd)
    exact (hG.prodMk (((continuous_gaussianCorrInterp τ).comp
      (hG.prodMk (continuous_snd.comp continuous_snd))).prodMk continuous_fst)).measurable
  rw [plantedMeasure_def, measureReal_map_of_measurable _ hΨ_meas hE_meas]
  set B : ℝ := ((N + 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1))
  refine measureReal_prod_le_of_fiber_le _ _ (hE_meas.preimage hΨ_meas) (by positivity) fun σ ↦ ?_
  let K : Finset ℕ := (Finset.range (N + 1)).filter
    fun k ↦ 1 - 2 * (k : ℝ) / (N : ℝ) ∈ Icc lbq ubq
  let θ : ℕ → ℝ := fun k ↦
    (1 - ε) * β * pSpinCovSeries γ 1 - β * pSpinCovSeries γ (1 - 2 * (k : ℝ) / (N : ℝ))
  let U : Set (DisorderSpace N P) :=
    ⋃ k ∈ K, {G : DisorderSpace N P | ∃ σ' ∈ overlapSlice σ k, θ k * (N : ℝ) ≤ hamiltonian γ G σ'}
  have hU_meas : MeasurableSet U := by
    refine K.measurableSet_biUnion fun k _ ↦ ?_
    have heq : {G : DisorderSpace N P |
        ∃ σ' ∈ overlapSlice σ k, θ k * (N : ℝ) ≤ hamiltonian γ G σ'} =
        ⋃ σ' ∈ overlapSlice σ k,
          {G : DisorderSpace N P | θ k * (N : ℝ) ≤ ⟪spinFeature (P := P) γ σ', G⟫} := by
      ext G; simp [hamiltonian_eq_inner_spinFeature]
    rw [heq]
    exact (overlapSlice σ k).measurableSet_biUnion fun σ' _ ↦
      measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable
  have hfib_sub : Prod.mk σ ⁻¹' (Ψ ⁻¹' E) ⊆
      (fun p : DisorderSpace N P × DisorderSpace N P ↦ gaussianCorrInterp τ p.1 p.2) ⁻¹' U := by
    rintro ⟨G₁, G₂⟩ ⟨σ', hsup, hlo, hhi⟩
    set k := hammingDist σ σ'
    have hk_le : k ≤ N := by simpa [k] using hammingDist_le_card_fintype (x := σ) (y := σ')
    have hmem_slice : σ' ∈ overlapSlice σ k := mem_overlapSlice_iff.mpr rfl
    have hov := pSpinOverlap_of_mem_overlapSlice hN hmem_slice
    have hq_mem : 1 - 2 * (k : ℝ) / (N : ℝ) ∈ Icc lbq ubq := ⟨hov ▸ hlo, hov ▸ hhi⟩
    have hk_K : k ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hq_mem⟩
    have hinterp : gaussianCorrInterp τ (β • spinFeature (P := P) γ σ + G₁) G₂ =
        (β * (1 - τ)) • spinFeature (P := P) γ σ + gaussianCorrInterp τ G₁ G₂ := by
      rw [gaussianCorrInterp_def, gaussianCorrInterp_def, smul_add, smul_smul, add_assoc]
      congr 1; rw [mul_comm]
    have hsup' : (1 - ε) * β * pSpinCovSeries γ 1 * (N : ℝ) ≤
        β * (1 - τ) * ((N : ℝ) * pSpinCovSeries γ (1 - 2 * (k : ℝ) / (N : ℝ))) +
          hamiltonian γ (gaussianCorrInterp τ G₁ G₂) σ' := by
      have h := mem_energySuperLevelSet_iff.mp hsup
      dsimp [Ψ] at h
      rwa [hinterp, hamiltonian_add, hamiltonian_smul, hamiltonian_eq_inner_spinFeature,
        real_inner_comm, inner_spinFeature_eq hN hγ, hov] at h
    have hτ_le : β * (1 - τ) * ((N : ℝ) * pSpinCovSeries γ (1 - 2 * (k : ℝ) / (N : ℝ))) ≤
        β * ((N : ℝ) * pSpinCovSeries γ (1 - 2 * (k : ℝ) / (N : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hβ (by linarith [hτ.1]))
        (mul_nonneg (Nat.cast_nonneg N) (hγ.covSeries_nonneg (hlbq.le.trans hq_mem.1)))
    exact Set.mem_biUnion hk_K ⟨σ', hmem_slice, by dsimp [θ]; linarith⟩
  refine (measureReal_mono hfib_sub (measure_ne_top _ _)).trans ?_
  rw [← measureReal_map_of_measurable _ (measurable_gaussianCorrInterp τ) hU_meas,
    map_gaussianCorrInterp_stdGaussian hτ]
  refine (measureReal_biUnion_finset_le K _).trans ?_
  have hterm : ∀ k ∈ K,
      (stdGaussian (DisorderSpace N P)).real
        {G : DisorderSpace N P | ∃ σ' ∈ overlapSlice σ k, θ k * (N : ℝ) ≤ hamiltonian γ G σ'} ≤
        Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) := by
    intro k hk
    obtain ⟨hk_lt, hq_Icc⟩ := Finset.mem_filter.mp hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_lt)
    set q := 1 - 2 * (k : ℝ) / (N : ℝ)
    have hq_Ioo : q ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hlbq, hq_Icc.1], lt_of_le_of_lt hq_Icc.2 hubq⟩
    have hgap_k := hgap q hq_Icc
    refine (measureReal_exists_overlapSlice_hamiltonian_ge_le hN hγ σ hk_le hq_Ioo
      (by dsimp [θ, q] at hgap_k ⊢; linarith)).trans (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right ?_ (mul_nonneg zero_le_two hγ.covSeries_one_pos.le)))
    have hsq := pow_le_pow_left₀ hΔ.le
      (show Δ ≤ θ k - 2 * Real.sqrt (pSpinCovDeriv γ 1) *
        gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) by
        dsimp [θ, q] at hgap_k ⊢; linarith) 2
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  calc ∑ k ∈ K, (stdGaussian (DisorderSpace N P)).real
          {G : DisorderSpace N P | ∃ σ' ∈ overlapSlice σ k, θ k * (N : ℝ) ≤ hamiltonian γ G σ'}
      ≤ ∑ _ ∈ K, Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) := Finset.sum_le_sum hterm
    _ = (K.card : ℝ) * Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) := by
        simp [nsmul_eq_mul]
    _ ≤ B := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N + 1)))
        (Real.exp_pos _).le

/-- Unplanted ($\tau = 1$) slice tail bound: if $\underline{q} \in (0, 1)$ and
$2\sqrt{\xi'(1)}\,\varphi(\Phi^{-1}((1 + \underline{q})/2)) + \Delta \le \beta' \xi(1)$ with
$\Delta > 0$, then for every fixed $\sigma_0 \in \{-1, +1\}^N$, the probability under standard
Gaussian disorder $\mathbf{G}'$ that $S_{\beta'}(\mathbf{G}')$ intersects
$\{\sigma' : \langle \sigma_0, \sigma'\rangle / N \ge \underline{q}\}$ is at most
$(N + 1) \exp(-N \Delta^2 / (2\xi(1)))$. -/
theorem measureReal_exists_superLevel_overlap_ge_le {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β' lbq Δ : ℝ} (hlbq : lbq ∈ Ioo (0 : ℝ) 1) (hΔ : 0 < Δ)
    (hgap : 2 * Real.sqrt (pSpinCovDeriv γ 1) *
      gaussianPDFReal 0 1 (stdNormalQuantile ((1 + lbq) / 2)) + Δ ≤ β' * pSpinCovSeries γ 1)
    (σ₀ : Fin N → Bool) :
    (stdGaussian (DisorderSpace N P)).real
      {G' : DisorderSpace N P |
        ∃ σ' ∈ energySuperLevelSet γ β' G', lbq ≤ pSpinOverlap σ₀ σ'} ≤
      ((N + 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) := by
  set θ : ℝ := β' * pSpinCovSeries γ 1
  let K : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ lbq ≤ 1 - 2 * (k : ℝ) / (N : ℝ)
  have hsub : {G' : DisorderSpace N P |
      ∃ σ' ∈ energySuperLevelSet γ β' G', lbq ≤ pSpinOverlap σ₀ σ'} ⊆
      ⋃ k ∈ K, {G' : DisorderSpace N P |
        ∃ σ' ∈ overlapSlice σ₀ k, θ * (N : ℝ) ≤ hamiltonian γ G' σ'} := by
    rintro G' ⟨σ', hsup, hov_ge⟩
    set k := hammingDist σ₀ σ'
    have hk_le : k ≤ N := by simpa [k] using hammingDist_le_card_fintype (x := σ₀) (y := σ')
    have hslice : σ' ∈ overlapSlice σ₀ k := mem_overlapSlice_iff.mpr rfl
    have hov := pSpinOverlap_of_mem_overlapSlice hN hslice
    exact Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hov ▸ hov_ge⟩)
      ⟨σ', hslice, mem_energySuperLevelSet_iff.mp hsup⟩
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le K _)).trans ?_
  have hterm : ∀ k ∈ K,
      (stdGaussian (DisorderSpace N P)).real
        {G' : DisorderSpace N P |
          ∃ σ' ∈ overlapSlice σ₀ k, θ * (N : ℝ) ≤ hamiltonian γ G' σ'} ≤
        Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) := by
    intro k hk
    obtain ⟨hk_lt, hq_ge⟩ := Finset.mem_filter.mp hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_lt)
    have hm_nn : 0 ≤ 2 * Real.sqrt (pSpinCovDeriv γ 1) *
        gaussianPDFReal 0 1 (stdNormalQuantile ((1 + lbq) / 2)) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (gaussianPDFReal_nonneg 0 1 _)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hΔ_le_θ : Δ ≤ θ := by linarith
      refine (measureReal_exists_overlapSlice_zero_hamiltonian_ge_le hN hγ σ₀
        (hΔ.le.trans hΔ_le_θ)).trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
          (mul_nonneg zero_le_two hγ.covSeries_one_pos.le)))
      have hsq : Δ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hΔ.le hΔ_le_θ 2
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · set q := 1 - 2 * (k : ℝ) / (N : ℝ)
      have hdiv_pos : 0 < 2 * (k : ℝ) / (N : ℝ) :=
        div_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hk_pos)) (Nat.cast_pos.mpr hN)
      have hq_Ioo01 : q ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hlbq.1 hq_ge, by dsimp [q]; linarith⟩
      have hanti := antitoneOn_gaussianPDFReal_stdNormalQuantile hlbq hq_Ioo01 hq_ge
      have hgap_q : 2 * Real.sqrt (pSpinCovDeriv γ 1) *
          gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) + Δ ≤ θ := by
        linarith [mul_le_mul_of_nonneg_left hanti
          (mul_nonneg zero_le_two (Real.sqrt_nonneg (pSpinCovDeriv γ 1)))]
      refine (measureReal_exists_overlapSlice_hamiltonian_ge_le hN hγ σ₀ hk_le
        ⟨by linarith [hq_Ioo01.1], hq_Ioo01.2⟩ (by linarith)).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
          (mul_nonneg zero_le_two hγ.covSeries_one_pos.le)))
      have hsq : Δ ^ 2 ≤ (θ - 2 * Real.sqrt (pSpinCovDeriv γ 1) *
          gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2))) ^ 2 :=
        pow_le_pow_left₀ hΔ.le (by linarith) 2
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  calc ∑ k ∈ K, (stdGaussian (DisorderSpace N P)).real
          {G' : DisorderSpace N P |
            ∃ σ' ∈ overlapSlice σ₀ k, θ * (N : ℝ) ≤ hamiltonian γ G' σ'}
      ≤ ∑ _ ∈ K, Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) := Finset.sum_le_sum hterm
    _ = (K.card : ℝ) * Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) := by
        simp [nsmul_eq_mul]
    _ ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * Δ ^ 2 / (2 * pSpinCovSeries γ 1)) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N + 1)))
          (Real.exp_pos _).le

/-! ### General-mixture and pure $p$-spin threshold gap lemmas -/

/-- For any finite-degree mixture $\gamma$ and $\beta > \bar{\beta}_d$, there exist an overlap
interval $[\underline{q}, \overline{q}] \subset (0, 1)$, an energy tolerance
$\varepsilon \in (0, 1/2)$, and a strict gap $\Delta > 0$ satisfying the uniform slice-gap
condition across $[\underline{q}, \overline{q}]$. -/
theorem exists_interval_gap_of_gt_upperDynThreshold {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ : upperDynThreshold γ < β) :
    ∃ lbq ubq ε Δ : ℝ,
      0 < lbq ∧ lbq < ubq ∧ ubq < 1 ∧ 0 < ε ∧ ε < 1 / 2 ∧ 0 < Δ ∧
      ∀ q ∈ Icc lbq ubq,
        2 * Real.sqrt (pSpinCovDeriv γ 1) *
          gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) + Δ ≤
          (1 - ε) * β * pSpinCovSeries γ 1 - β * pSpinCovSeries γ q := by
  have hβ_pos : 0 < β := (upperDynThreshold_nonneg hγ).trans_lt hβ
  rw [upperDynThreshold_def] at hβ
  have hne : ((fun q : ℝ ↦
      2 * Real.sqrt (pSpinCovDeriv γ 1) *
        gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) /
        (pSpinCovSeries γ 1 - pSpinCovSeries γ q)) '' Ioo (0 : ℝ) 1).Nonempty :=
    (nonempty_Ioo.mpr zero_lt_one).image _
  obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hq₀_lt⟩ := (csInf_lt_iff ⟨0, by
    rintro _ ⟨r, hr, rfl⟩
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (gaussianPDFReal_nonneg 0 1 _)) (hγ.covSeries_one_sub_pos hr.1.le hr.2).le⟩ hne).mp hβ
  have hstrict := (div_lt_iff₀ (hγ.covSeries_one_sub_pos hq₀.1.le hq₀.2)).mp hq₀_lt
  let g : ℝ → ℝ := fun q ↦
    β * (pSpinCovSeries γ 1 - pSpinCovSeries γ q) -
      2 * Real.sqrt (pSpinCovDeriv γ 1) *
        gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2))
  have hg_pos : 0 < g q₀ := sub_pos.mpr hstrict
  have hg_cont : ContinuousOn g (Ioo (0 : ℝ) 1) := by
    refine
      (continuous_const.mul (continuous_const.sub hγ.continuous_covSeries)).continuousOn.sub ?_
    have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
      rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
    exact continuousOn_const.mul (hpdf_cont.comp_continuousOn
      (continuousOn_stdNormalQuantile.comp
        (by fun_prop : Continuous fun q : ℝ ↦ (1 + q) / 2).continuousOn
        fun q hq ↦ ⟨by linarith [hq.1], by linarith [hq.2]⟩))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp
    ((hg_cont.continuousAt (Ioo_mem_nhds hq₀.1 hq₀.2)).eventually
      (lt_mem_nhds (half_lt_self hg_pos)))
  let r : ℝ := min (r₀ / 2) (min (q₀ / 2) ((1 - q₀) / 2))
  have hr_pos : 0 < r :=
    lt_min (half_pos hr₀_pos) (lt_min (half_pos hq₀.1) (half_pos (sub_pos.mpr hq₀.2)))
  let ε : ℝ := min (1 / 4) (g q₀ / (4 * β * pSpinCovSeries γ 1))
  have hε_pos : 0 < ε := lt_min (by norm_num)
    (div_pos hg_pos (mul_pos (mul_pos (by norm_num) hβ_pos) hγ.covSeries_one_pos))
  have hε_mul : ε * β * pSpinCovSeries γ 1 ≤ g q₀ / 4 := by
    calc ε * β * pSpinCovSeries γ 1 = ε * (β * pSpinCovSeries γ 1) := mul_assoc _ _ _
      _ ≤ (g q₀ / (4 * β * pSpinCovSeries γ 1)) * (β * pSpinCovSeries γ 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _)
            (mul_pos hβ_pos hγ.covSeries_one_pos).le
      _ = g q₀ / 4 := by field_simp [hβ_pos.ne', hγ.covSeries_one_pos.ne']
  refine ⟨q₀ - r, q₀ + r, ε, g q₀ / 4, ?_, by linarith, ?_,
    hε_pos, (min_le_left _ _).trans_lt (by norm_num), by positivity, ?_⟩
  · linarith [(min_le_right (r₀ / 2) (min (q₀ / 2) ((1 - q₀) / 2))).trans
        (min_le_left (q₀ / 2) ((1 - q₀) / 2)), hq₀.1]
  · linarith [(min_le_right (r₀ / 2) (min (q₀ / 2) ((1 - q₀) / 2))).trans
        (min_le_right (q₀ / 2) ((1 - q₀) / 2)), hq₀.2]
  · intro q hq
    have hdist : dist q q₀ < r₀ := by
      rw [Real.dist_eq, abs_lt]
      have : r ≤ r₀ / 2 := min_le_left _ _
      exact ⟨by linarith [hq.1, hr₀_pos], by linarith [hq.2, hr₀_pos]⟩
    have hgq : g q₀ / 2 < g q := hr₀ hdist
    dsimp [g] at hgq; linarith

private lemma sqrt_log_div_le_two_mul_rpow_neg_three_eighths {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (Real.log x / x) ≤ 2 * x ^ (-(3 / 8 : ℝ)) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog4 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hx_pos] at h1; linarith
  have hdiv : Real.log x / x ≤ 4 * x ^ (-(3 / 4 : ℝ)) := by
    calc Real.log x / x ≤ (4 * x ^ (1 / 4 : ℝ)) / x :=
          div_le_div_of_nonneg_right hlog4 hx_pos.le
      _ = 4 * (x ^ (1 / 4 : ℝ) * x ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = 4 * x ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hx_pos]; norm_num
  rw [← Real.sqrt_sq (mul_nonneg zero_le_two (Real.rpow_nonneg hx_pos.le _))]
  refine Real.sqrt_le_sqrt (hdiv.trans_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hx_pos.le]; norm_num

private lemma gaussianPDFReal_stdNormalQuantile_le {h : ℝ} (hh : 0 < h) :
    gaussianPDFReal 0 1 h ≤ gaussianQ h * h * (1 + 1 / h ^ 2) := by
  have hmr : h / (h ^ 2 + 1) < millsRatio h := div_add_one_lt_millsRatio h
  have hφ : 0 < gaussianPDFReal 0 1 h := gaussianPDFReal_pos 0 1 h one_ne_zero
  have hQ : h / (h ^ 2 + 1) * gaussianPDFReal 0 1 h < gaussianQ h := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_lt_mul_of_pos_right hmr hφ
  have hden : 0 < h ^ 2 + 1 := by positivity
  have hmul : gaussianPDFReal 0 1 h * h < gaussianQ h * (h ^ 2 + 1) := by
    have h1 := mul_lt_mul_of_pos_right hQ hden
    have h2 : h / (h ^ 2 + 1) * gaussianPDFReal 0 1 h * (h ^ 2 + 1) =
        gaussianPDFReal 0 1 h * h := by
      field_simp [hden.ne']
    linarith
  have hdiv := div_lt_div_of_pos_right hmul hh
  have hrew1 : gaussianPDFReal 0 1 h * h / h = gaussianPDFReal 0 1 h := by field_simp [hh.ne']
  have hrew2 : gaussianQ h * (h ^ 2 + 1) / h = gaussianQ h * h * (1 + 1 / h ^ 2) := by
    field_simp [hh.ne']
  rw [hrew1, hrew2] at hdiv
  exact hdiv.le

private lemma stdNormalQuantile_le_sqrt_two_log {p : ℕ} (hp2 : 2 ≤ p) {lam : ℝ}
    (hlam0 : 0 < lam) (hlamp : lam < p) :
    let q : ℝ := 1 - lam / (p : ℝ)
    let h : ℝ := stdNormalQuantile ((1 + q) / 2)
    0 < h ∧ h ≤ Real.sqrt (2 * Real.log ((p : ℝ) / lam)) := by
  intro q h
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : 0 < q := sub_pos.mpr ((div_lt_one hp_pos).mpr hlamp)
  have hq1 : q < 1 := sub_lt_self _ (div_pos hlam0 hp_pos)
  have hp_mem : (1 + q) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hh_pos : 0 < h := stdNormalQuantile_pos_of_gt_half (by linarith) hp_mem.2
  refine ⟨hh_pos, ?_⟩
  have hQ_eq : gaussianQ h = lam / (2 * (p : ℝ)) := by
    dsimp [h]
    rw [gaussianQ_stdNormalQuantile hp_mem]
    dsimp [q]; ring
  have hchernoff := gaussianQ_le_half_mul_exp_neg_sq_div_two hh_pos.le
  rw [hQ_eq] at hchernoff
  have hexp_ge : lam / (p : ℝ) ≤ Real.exp (-(h ^ 2 / 2)) := by
    have hmul : lam / (p : ℝ) = 2 * (lam / (2 * (p : ℝ))) := by field_simp [hp_pos.ne']
    have he : -h ^ 2 / 2 = -(h ^ 2 / 2) := by ring
    rw [he] at hchernoff
    linarith
  have hexp_le : Real.exp (h ^ 2 / 2) ≤ (p : ℝ) / lam := by
    have hinv_eq : (Real.exp (-(h ^ 2 / 2)))⁻¹ = Real.exp (h ^ 2 / 2) := by
      rw [Real.exp_neg, inv_inv]
    have hinv_div : (lam / (p : ℝ))⁻¹ = (p : ℝ) / lam := inv_div lam (p : ℝ)
    rw [← hinv_eq, ← hinv_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (div_pos hlam0 hp_pos)).mpr hexp_ge
  have hlog : h ^ 2 / 2 ≤ Real.log ((p : ℝ) / lam) := by
    have := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at this
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma one_sub_exp_neg_le_one_sub_rpow {p : ℕ} {lam : ℝ} (hlamp : lam ≤ p) :
    1 - Real.exp (-lam) ≤ 1 - (1 - lam / (p : ℝ)) ^ p := by
  have hle : (1 - lam / (p : ℝ)) ^ p ≤ Real.exp (-lam) :=
    Real.one_sub_div_pow_le_exp_neg hlamp
  linarith

private lemma tendsto_stdNormalQuantile_atTop_of_tendsto_zero {lam : ℕ → ℝ}
    (hpos : ∀ᶠ p : ℕ in atTop, 0 < lam p)
    (hzero : Tendsto (fun p : ℕ ↦ lam p / (p : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ ↦ stdNormalQuantile ((1 + (1 - lam p / (p : ℝ))) / 2)) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hQ_pos : 0 < gaussianQ M := gaussianQ_pos M
  have hratio_lt : ∀ᶠ p : ℕ in atTop, lam p / (p : ℝ) < 2 * gaussianQ M :=
    hzero.eventually (gt_mem_nhds (mul_pos zero_lt_two hQ_pos))
  have hratio_lt1 : ∀ᶠ p : ℕ in atTop, lam p / (p : ℝ) < 1 :=
    hzero.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hpos, hratio_lt, hratio_lt1, eventually_ge_atTop 2] with p hp_pos hlt hlt1 _
  have hp_rpos : (0 : ℝ) < p := by positivity
  set q : ℝ := 1 - lam p / (p : ℝ)
  have hq0 : 0 < q := sub_pos.mpr hlt1
  have hq1 : q < 1 := sub_lt_self _ (div_pos hp_pos hp_rpos)
  have hp_mem : (1 + q) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hQ_lt : gaussianQ (stdNormalQuantile ((1 + q) / 2)) < gaussianQ M := by
    rw [gaussianQ_stdNormalQuantile hp_mem]
    dsimp [q]; linarith
  by_contra hltM
  push Not at hltM
  have hQ_le := strictAnti_gaussianQ.antitone hltM.le
  linarith

/-- Quantitative asymptotic upper bound (Eq. (3.14)) on the soft-OGP threshold
$\bar{\beta}_d(p) \sqrt{p}$ for the pure $p$-spin model: for any sequence $\lambda_p > 0$ with
$\lambda_p / p \to 0$ and any $\eta > 0$, eventually
$\bar{\beta}_d(p) \sqrt{p} \le (1 + \eta) \frac{\lambda_p}{1 - e^{-\lambda_p}}
\sqrt{2 \log(p / \lambda_p)}$. -/
theorem upperDynThreshold_purePSpin_le_asymptotic (lam : ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    (hpos : ∀ᶠ p : ℕ in atTop, 0 < lam p)
    (hzero : Tendsto (fun p : ℕ ↦ lam p / (p : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ p : ℕ in atTop,
      upperDynThreshold (purePSpinWeights p) * Real.sqrt (p : ℝ) ≤
        (1 + η) * (lam p / (1 - Real.exp (-lam p))) *
          Real.sqrt (2 * Real.log ((p : ℝ) / lam p)) := by
  have hh_top := tendsto_stdNormalQuantile_atTop_of_tendsto_zero hpos hzero
  have hinv_sq : ∀ᶠ p : ℕ in atTop,
      1 + 1 / (stdNormalQuantile ((1 + (1 - lam p / (p : ℝ))) / 2)) ^ 2 ≤ 1 + η := by
    have hM : ∃ M : ℝ, 0 < M ∧ 1 / M ^ 2 ≤ η := by
      refine ⟨Real.sqrt (1 / η), Real.sqrt_pos.mpr (one_div_pos.mpr hη), ?_⟩
      rw [Real.sq_sqrt (one_div_pos.mpr hη).le, one_div_one_div]
    obtain ⟨M, hM_pos, hM_le⟩ := hM
    filter_upwards [hh_top.eventually (eventually_ge_atTop M)] with p hpM
    have hsq : M ^ 2 ≤ (stdNormalQuantile ((1 + (1 - lam p / (p : ℝ))) / 2)) ^ 2 :=
      pow_le_pow_left₀ hM_pos.le hpM 2
    have hdiv : 1 / (stdNormalQuantile ((1 + (1 - lam p / (p : ℝ))) / 2)) ^ 2 ≤ 1 / M ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hM_pos) hsq
    linarith
  have hratio_lt1 : ∀ᶠ p : ℕ in atTop, lam p / (p : ℝ) < 1 :=
    hzero.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 2, hpos, hratio_lt1, hinv_sq] with p hp2 hlam_pos hlt1 hinv
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlam_lt_p : lam p < p := (div_lt_one hp_pos).mp hlt1
  set q : ℝ := 1 - lam p / (p : ℝ)
  set h : ℝ := stdNormalQuantile ((1 + q) / 2)
  have hq0 : 0 < q := sub_pos.mpr hlt1
  have hq1 : q < 1 := sub_lt_self _ (div_pos hlam_pos hp_pos)
  have hq_mem : q ∈ Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
  have hp_mem : (1 + q) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hh_pos, hh_le⟩ := stdNormalQuantile_le_sqrt_two_log hp2 hlam_pos hlam_lt_p
  have hQ_eq : gaussianQ h = lam p / (2 * (p : ℝ)) := by
    dsimp [h]
    rw [gaussianQ_stdNormalQuantile hp_mem]
    dsimp [q]; ring
  have hpdf_le : gaussianPDFReal 0 1 h ≤
      (lam p / (2 * (p : ℝ))) * Real.sqrt (2 * Real.log ((p : ℝ) / lam p)) * (1 + η) := by
    have h1 := gaussianPDFReal_stdNormalQuantile_le hh_pos
    rw [hQ_eq] at h1
    have h2 : (lam p / (2 * (p : ℝ))) * h * (1 + 1 / h ^ 2) ≤
        (lam p / (2 * (p : ℝ))) * Real.sqrt (2 * Real.log ((p : ℝ) / lam p)) * (1 + η) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh_le (div_nonneg hlam_pos.le (by positivity)))
        hinv (by positivity) (by positivity)
    exact h1.trans h2
  have hden_pos : 0 < 1 - Real.exp (-lam p) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos))
  have hden_le : 1 - Real.exp (-lam p) ≤ 1 - q ^ p :=
    one_sub_exp_neg_le_one_sub_rpow hlam_lt_p.le
  have hdyn := upperDynThreshold_le_of_mem (isFiniteMixture_purePSpinWeights hp2) hq_mem
  simp only [pSpinCovDeriv_purePSpinWeights hp2, pSpinCovSeries_purePSpinWeights hp2,
    one_pow, mul_one] at hdyn
  have hnum_le : 2 * Real.sqrt (p : ℝ) * gaussianPDFReal 0 1 h ≤
      (1 + η) * lam p * Real.sqrt (2 * Real.log ((p : ℝ) / lam p)) / Real.sqrt (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpdf_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))
    refine hmul.trans_eq ?_
    have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    calc 2 * Real.sqrt (p : ℝ) *
          (lam p / (2 * (p : ℝ)) * Real.sqrt (2 * Real.log ((p : ℝ) / lam p)) * (1 + η))
        = 2 * Real.sqrt (p : ℝ) *
            (lam p / (2 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ))) *
              Real.sqrt (2 * Real.log ((p : ℝ) / lam p)) * (1 + η)) := by rw [hsq]
      _ = (1 + η) * lam p * Real.sqrt (2 * Real.log ((p : ℝ) / lam p)) / Real.sqrt (p : ℝ) := by
          field_simp [hsqrt_ne]
  have hquot_le :
      2 * Real.sqrt (p : ℝ) * gaussianPDFReal 0 1 h / (1 - q ^ p) ≤
        ((1 + η) * lam p * Real.sqrt (2 * Real.log ((p : ℝ) / lam p)) / Real.sqrt (p : ℝ)) /
          (1 - Real.exp (-lam p)) :=
    div_le_div₀ (by positivity) hnum_le hden_pos hden_le
  have hmul_sqrt := mul_le_mul_of_nonneg_right (hdyn.trans hquot_le) (Real.sqrt_nonneg (p : ℝ))
  refine hmul_sqrt.trans_eq ?_
  have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  field_simp [hsqrt_ne, hden_pos.ne']

private lemma div_one_sub_exp_neg_le_of_le_one {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    δ / (1 - Real.exp (-δ)) ≤ 1 + δ := by
  have hden_pos : 0 < 1 - Real.exp (-δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0))
  have hexp_pos : 0 < Real.exp δ := Real.exp_pos δ
  have hexp_lb : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hexp_le : Real.exp (-δ) ≤ 1 - δ / (1 + δ) := by
    rw [Real.exp_neg]
    have hmul : (Real.exp δ)⁻¹ ≤ (1 + δ)⁻¹ :=
      (inv_le_inv₀ hexp_pos (by positivity)).mpr hexp_lb
    refine hmul.trans_eq ?_
    field_simp [(by positivity : 1 + δ ≠ 0)]
    ring
  have hlb : δ / (1 + δ) ≤ 1 - Real.exp (-δ) := by linarith
  rw [div_le_iff₀ hden_pos]
  calc δ = (δ / (1 + δ)) * (1 + δ) := by field_simp [(by positivity : 1 + δ ≠ 0)]
    _ ≤ (1 - Real.exp (-δ)) * (1 + δ) := mul_le_mul_of_nonneg_right hlb (by positivity)
    _ = (1 + δ) * (1 - Real.exp (-δ)) := mul_comm _ _

private lemma soft_ogp_pointwise_gap {p : ℕ} (hp2 : 2 ≤ p) {α δ c' ε' β q : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hα_le : α ≤ ε') (hδ0 : 0 < δ) (hδ_le_α : δ ≤ α / 16)
    (hc'0 : 0 < c')
    (hratio_le : 2 * c' * (p : ℝ) ^ (δ - 3 / 8 : ℝ) ≤ (α / 8) * (1 / 2))
    (hinv_le : 1 + 1 / (stdNormalQuantile ((1 + (1 - δ / (p : ℝ))) / 2)) ^ 2 ≤ 1 + α / 16)
    (hlbq_pos : 0 < 1 - δ / (p : ℝ)) (hubq_lt1 : 1 - 1 / (p : ℝ) ^ (1 + δ) < 1)
    (hβ_lo : (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) < β)
    (hq : q ∈ Icc (1 - δ / (p : ℝ)) (1 - 1 / (p : ℝ) ^ (1 + δ))) :
    2 * Real.sqrt (pSpinCovDeriv (purePSpinWeights p) 1) *
      gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) +
      (α / 16) * β * (p : ℝ) ^ (-δ) ≤
      (1 - c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))) * β *
        pSpinCovSeries (purePSpinWeights p) 1 -
        β * pSpinCovSeries (purePSpinWeights p) q := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1_gt : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1_gt
  have hβ_pos : 0 < β := by
    have hsqrt_pos : 0 < (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by
      have hε'_pos : 0 < 1 + ε' := by linarith [hα0, hα_le]
      exact mul_pos hε'_pos (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hlogp_pos) hp_pos))
    exact hsqrt_pos.trans hβ_lo
  rw [pSpinCovDeriv_purePSpinWeights hp2, pSpinCovSeries_purePSpinWeights hp2,
    pSpinCovSeries_purePSpinWeights hp2, one_pow, mul_one]
  set lbq : ℝ := 1 - δ / (p : ℝ)
  set ε : ℝ := c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))
  set lam : ℝ := (p : ℝ) * (1 - q)
  have hq_eq : q = 1 - lam / (p : ℝ) := by
    dsimp [lam]
    rw [mul_div_cancel_left₀ _ hp_pos.ne']
    ring
  have hlam_lo : (p : ℝ) ^ (-δ) ≤ lam := by
    dsimp [lam]
    have h1 : 1 / (p : ℝ) ^ (1 + δ) ≤ 1 - q := by linarith [hq.2]
    have h2 : (p : ℝ) * (1 / (p : ℝ) ^ (1 + δ)) = (p : ℝ) ^ (-δ) := by
      rw [Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_neg hp_pos.le]
      field_simp [hp_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left h1 hp_pos.le]
  have hlam_hi : lam ≤ δ := by
    dsimp [lam]
    have h1 : 1 - q ≤ δ / (p : ℝ) := by linarith [hq.1]
    have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
    rwa [mul_div_cancel₀ _ hp_pos.ne'] at h2
  have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos hp_pos _) hlam_lo
  have hδ_le_1 : δ ≤ 1 := by linarith [hδ_le_α, hα1]
  have hlam_lt_p : lam < p := by linarith [show (2 : ℝ) ≤ p from by exact_mod_cast hp2]
  have hq_mem : q ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hlbq_pos hq.1, lt_of_le_of_lt hq.2 hubq_lt1⟩
  have h1q_le : (1 - Real.exp (-lam)) ≤ 1 - q ^ p := by
    rw [hq_eq]; exact one_sub_exp_neg_le_one_sub_rpow hlam_lt_p.le
  have hexp_lb : lam / 2 ≤ 1 - Real.exp (-lam) := by
    have hlam1 : lam ≤ 1 := by linarith
    have hbound := div_one_sub_exp_neg_le_of_le_one hlam_pos hlam1
    have hden_pos : 0 < 1 - Real.exp (-lam) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos))
    have hmul := (div_le_iff₀ hden_pos).mp hbound
    nlinarith
  have h1q_lb_p : (1 / 2) * (p : ℝ) ^ (-δ) ≤ 1 - q ^ p := by linarith
  have hε_le_prod : ε ≤ (α / 8) * (1 - q ^ p) := by
    have hε_rpow : ε ≤ 2 * c' * (p : ℝ) ^ (-(3 / 8 : ℝ)) := by
      dsimp [ε]
      calc c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))
          ≤ c' * (2 * (p : ℝ) ^ (-(3 / 8 : ℝ))) :=
            mul_le_mul_of_nonneg_left (sqrt_log_div_le_two_mul_rpow_neg_three_eighths hp1_gt.le)
              hc'0.le
        _ = 2 * c' * (p : ℝ) ^ (-(3 / 8 : ℝ)) := by ring
    have hsplit : (p : ℝ) ^ (-(3 / 8 : ℝ)) = (p : ℝ) ^ (δ - 3 / 8 : ℝ) * (p : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hp_pos]
      congr 1; ring
    rw [hsplit] at hε_rpow
    have hmul : 2 * c' * ((p : ℝ) ^ (δ - 3 / 8 : ℝ) * (p : ℝ) ^ (-δ)) ≤
        (α / 8) * (1 / 2) * (p : ℝ) ^ (-δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hratio_le (Real.rpow_nonneg hp_pos.le (-δ))]
    calc ε ≤ (α / 8) * (1 / 2) * (p : ℝ) ^ (-δ) := hε_rpow.trans hmul
      _ ≤ (α / 8) * (1 - q ^ p) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1q_lb_p (by positivity)
  set h : ℝ := stdNormalQuantile ((1 + q) / 2)
  set hlb : ℝ := stdNormalQuantile ((1 + lbq) / 2)
  have hlb_lt1 : lbq < 1 := by dsimp [lbq]; linarith [div_pos hδ0 hp_pos]
  have h_le : hlb ≤ h := by
    have hp_lb : (1 + lbq) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hp_q : (1 + q) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq_mem.1], by linarith [hq_mem.2]⟩
    exact strictMonoOn_stdNormalQuantile.monotoneOn hp_lb hp_q (by linarith [hq.1])
  have hlb_pos : 0 < hlb := stdNormalQuantile_pos_of_gt_half (by linarith) (by linarith)
  obtain ⟨hh_pos, hh_le⟩ := by
    simpa [← hq_eq] using stdNormalQuantile_le_sqrt_two_log hp2 hlam_pos hlam_lt_p
  have hinv_q : 1 + 1 / h ^ 2 ≤ 1 + α / 16 := by
    have hsq : hlb ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hlb_pos.le h_le 2
    have hdiv : 1 / h ^ 2 ≤ 1 / hlb ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hlb_pos) hsq
    exact (add_le_add_right hdiv 1).trans hinv_le
  have hp_q : (1 + q) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq_mem.1], by linarith [hq_mem.2]⟩
  have hQ_eq : gaussianQ h = lam / (2 * (p : ℝ)) := by
    dsimp [h]
    rw [gaussianQ_stdNormalQuantile hp_q, hq_eq]
    ring
  have hlog_bd : Real.log ((p : ℝ) / lam) ≤ (1 + δ) * Real.log (p : ℝ) := by
    have hinv_le_rpow : ((p : ℝ) / lam) ≤ (p : ℝ) ^ (1 + δ) := by
      rw [Real.rpow_add hp_pos, Real.rpow_one, div_le_iff₀ hlam_pos]
      calc (p : ℝ) = (p : ℝ) * ((p : ℝ) ^ (-δ) * (p : ℝ) ^ δ) := by
              rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ (p : ℝ) * (lam * (p : ℝ) ^ δ) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hlam_lo (Real.rpow_nonneg hp_pos.le δ)) hp_pos.le
        _ = (p : ℝ) * (p : ℝ) ^ δ * lam := by ring
    have hlog1 := Real.log_le_log (div_pos hp_pos hlam_pos) hinv_le_rpow
    rwa [Real.log_rpow hp_pos] at hlog1
  have hsqrt_log : Real.sqrt (2 * Real.log ((p : ℝ) / lam)) ≤
      Real.sqrt (1 + δ) * Real.sqrt (2 * Real.log (p : ℝ)) := by
    calc Real.sqrt (2 * Real.log ((p : ℝ) / lam))
        ≤ Real.sqrt (2 * ((1 + δ) * Real.log (p : ℝ))) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt ((1 + δ) * (2 * Real.log (p : ℝ))) := by congr 1; ring
      _ = Real.sqrt (1 + δ) * Real.sqrt (2 * Real.log (p : ℝ)) :=
          Real.sqrt_mul (by positivity) _
  have hh_le_prod : h ≤ Real.sqrt (1 + δ) * Real.sqrt (2 * Real.log (p : ℝ)) := by
    have hrew : Real.sqrt (2 * Real.log ((p : ℝ) / lam)) =
        Real.sqrt 2 * Real.sqrt (Real.log ((p : ℝ) / lam)) :=
      Real.sqrt_mul zero_le_two _
    exact hh_le.trans (hrew.symm.le.trans hsqrt_log)
  have hpdf_le : gaussianPDFReal 0 1 h ≤
      (lam / (2 * (p : ℝ))) * Real.sqrt (1 + δ) *
        Real.sqrt (2 * Real.log (p : ℝ)) * (1 + α / 16) := by
    have h1 := gaussianPDFReal_stdNormalQuantile_le hh_pos
    rw [hQ_eq] at h1
    have h2 : (lam / (2 * (p : ℝ))) * h * (1 + 1 / h ^ 2) ≤
        (lam / (2 * (p : ℝ))) * (Real.sqrt (1 + δ) * Real.sqrt (2 * Real.log (p : ℝ))) *
          (1 + α / 16) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh_le_prod (by positivity))
        hinv_q (by positivity) (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  have hsqrt_1δ : Real.sqrt (1 + δ) ≤ 1 + δ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : (1 + δ) ^ 2 = 1 + 2 * δ + δ ^ 2 := by ring
    nlinarith [sq_nonneg δ, hδ0.le]
  have hden_exp_pos : 0 < 1 - Real.exp (-lam) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos))
  have hden_pos : 0 < 1 - q ^ p := hden_exp_pos.trans_le h1q_le
  have hratio_bd : lam / (1 - q ^ p) ≤ 1 + δ := by
    have h1 : lam / (1 - Real.exp (-lam)) ≤ 1 + δ :=
      (div_one_sub_exp_neg_le_of_le_one hlam_pos (by linarith)).trans (by linarith)
    exact (div_le_div_of_nonneg_left hlam_pos.le hden_exp_pos h1q_le).trans h1
  have hprod_le : (1 + α / 16) * (1 + δ) * (1 + δ) ≤ 1 + α / 4 := by
    have hα16 : 0 ≤ 1 + α / 16 := by positivity
    have h1δ_le : 1 + δ ≤ 1 + α / 16 := by linarith
    have h1 : (1 + α / 16) * (1 + δ) * (1 + δ) ≤ (1 + α / 16) * (1 + α / 16) * (1 + α / 16) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1δ_le hα16) h1δ_le (by positivity) (by positivity)
    have hexp : (1 + α / 16) * (1 + α / 16) * (1 + α / 16) =
        1 + α * (3 / 16 + α * (3 / 256 + α / 4096)) := by ring
    have hα_inner : α * (3 / 256 + α / 4096) ≤ (1 / 2 : ℝ) * (3 / 256 + (1 / 2) / 4096) := by
      have hsub : 3 / 256 + α / 4096 ≤ 3 / 256 + (1 / 2) / 4096 := by linarith [hα1]
      exact mul_le_mul hα1 hsub (by positivity) (by positivity)
    have hα_sq : 3 / 16 + α * (3 / 256 + α / 4096) ≤ 1 / 4 := by linarith
    have h2 : α * (3 / 16 + α * (3 / 256 + α / 4096)) ≤ α * (1 / 4) :=
      mul_le_mul_of_nonneg_left hα_sq hα0.le
    linarith [hexp, h1, h2]
  have hlhs_le : 2 * Real.sqrt (p : ℝ) * gaussianPDFReal 0 1 h ≤
      (1 + α / 4) * (1 - q ^ p) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by
    have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hsqrt_div : Real.sqrt (2 * Real.log (p : ℝ)) / Real.sqrt (p : ℝ) =
        Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) :=
      (Real.sqrt_div (by positivity) (p : ℝ)).symm
    have h1 : 2 * Real.sqrt (p : ℝ) * gaussianPDFReal 0 1 h ≤
        lam * Real.sqrt (1 + δ) * (1 + α / 16) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by
      calc 2 * Real.sqrt (p : ℝ) * gaussianPDFReal 0 1 h
          ≤ 2 * Real.sqrt (p : ℝ) *
              ((lam / (2 * (p : ℝ))) * Real.sqrt (1 + δ) * Real.sqrt (2 * Real.log (p : ℝ)) *
                (1 + α / 16)) := mul_le_mul_of_nonneg_left hpdf_le (by positivity)
        _ = lam * Real.sqrt (1 + δ) * (1 + α / 16) *
              (Real.sqrt (2 * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) := by
            calc 2 * Real.sqrt (p : ℝ) *
                  ((lam / (2 * (p : ℝ))) * Real.sqrt (1 + δ) * Real.sqrt (2 * Real.log (p : ℝ)) *
                    (1 + α / 16))
                = 2 * Real.sqrt (p : ℝ) *
                    ((lam / (2 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)))) *
                      Real.sqrt (1 + δ) * Real.sqrt (2 * Real.log (p : ℝ)) * (1 + α / 16)) := by
                    rw [hsq]
              _ = lam * Real.sqrt (1 + δ) * (1 + α / 16) *
                    (Real.sqrt (2 * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) := by
                    field_simp [hsqrt_ne]
        _ = lam * Real.sqrt (1 + δ) * (1 + α / 16) *
              Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by
            rw [hsqrt_div]
    have hlam_le_1q : lam ≤ (1 + δ) * (1 - q ^ p) := (div_le_iff₀ hden_pos).mp hratio_bd
    have h2 : lam * Real.sqrt (1 + δ) * (1 + α / 16) ≤ (1 + α / 4) * (1 - q ^ p) := by
      calc lam * Real.sqrt (1 + δ) * (1 + α / 16)
          ≤ ((1 + δ) * (1 - q ^ p)) * (1 + δ) * (1 + α / 16) :=
            mul_le_mul (mul_le_mul hlam_le_1q hsqrt_1δ (Real.sqrt_nonneg _) (by positivity))
              le_rfl (by positivity) (by positivity)
        _ = (1 + α / 16) * (1 + δ) * (1 + δ) * (1 - q ^ p) := by ring
        _ ≤ (1 + α / 4) * (1 - q ^ p) :=
            mul_le_mul_of_nonneg_right hprod_le hden_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  have hβ_ge : (1 + α) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ β := by
    have h1 : (1 + α) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤
        (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    exact h1.trans hβ_lo.le
  have hrhs_ge : (1 - α / 8) * β * (1 - q ^ p) ≤ (1 - ε) * β - β * q ^ p := by
    have heq : (1 - ε) * β - β * q ^ p = β * (1 - q ^ p - ε) := by ring
    rw [heq]
    have h1 : (1 - α / 8) * (1 - q ^ p) ≤ 1 - q ^ p - ε := by linarith
    calc (1 - α / 8) * β * (1 - q ^ p) = β * ((1 - α / 8) * (1 - q ^ p)) := by ring
      _ ≤ β * (1 - q ^ p - ε) := mul_le_mul_of_nonneg_left h1 hβ_pos.le
  have hmargin :
      (1 + α / 4) * (1 - q ^ p) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) +
        (α / 16) * β * (p : ℝ) ^ (-δ) ≤
        (1 - α / 8) * β * (1 - q ^ p) := by
    have hgap_bd : (α / 16) * β * (p : ℝ) ^ (-δ) ≤ (α / 8) * β * (1 - q ^ p) := by
      calc (α / 16) * β * (p : ℝ) ^ (-δ)
          = (α / 8) * β * ((1 / 2) * (p : ℝ) ^ (-δ)) := by ring
        _ ≤ (α / 8) * β * (1 - q ^ p) := mul_le_mul_of_nonneg_left h1q_lb_p (by positivity)
    have hsqrt_le_β : Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) ≤ β / (1 + α) :=
      (le_div_iff₀ (by positivity : 0 < 1 + α)).mpr (by linarith)
    have hfrac : (1 + α / 4) / (1 + α) + α / 8 ≤ 1 - α / 8 := by
      have h1α : 0 < 1 + α := by positivity
      rw [div_add' _ _ _ h1α.ne', div_le_iff₀ h1α]
      have hdiff : (1 - α / 8) * (1 + α) - (1 + α / 4 + α / 8 * (1 + α)) =
          α * (2 - α) / 4 := by ring
      have hnonneg : 0 ≤ α * (2 - α) / 4 := by
        have h2_sub : 0 ≤ 2 - α := by linarith
        exact div_nonneg (mul_nonneg hα0.le h2_sub) (by norm_num)
      linarith
    calc (1 + α / 4) * (1 - q ^ p) * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) +
          (α / 16) * β * (p : ℝ) ^ (-δ)
        ≤ (1 + α / 4) * (1 - q ^ p) * (β / (1 + α)) + (α / 8) * β * (1 - q ^ p) :=
            add_le_add (mul_le_mul_of_nonneg_left hsqrt_le_β (by positivity)) hgap_bd
      _ = ((1 + α / 4) / (1 + α) + α / 8) * β * (1 - q ^ p) := by ring
      _ ≤ (1 - α / 8) * β * (1 - q ^ p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac hβ_pos.le) hden_pos.le
  rw [one_pow, mul_one]
  exact (add_le_add_left hlhs_le _).trans (hmargin.trans hrhs_ge)

/-- Existence of pure $p$-spin soft-OGP parameters $(p_0, \delta, c')$ depending only on
$\varepsilon' > 0$ such that for all $p \ge p_0$ and all
$\beta \in ((1 + \varepsilon') \sqrt{(2\log p)/p}, \sqrt{2\log 2})$, the uniform slice-gap
condition holds across $[\underline{q}, \overline{q}] = [1 - \delta/p, 1 - p^{-(1+\delta)}]$ with
energy slack $\varepsilon = c' \sqrt{(\log p)/p}$ and $p^{-\delta} < \delta / 6$. -/
theorem exists_purePSpin_soft_ogp_params {ε' : ℝ} (hε' : 0 < ε') :
    ∃ (p₀ : ℕ) (δ c' : ℝ), 3 ≤ p₀ ∧ 0 < δ ∧ δ < 1 / 4 ∧ 0 < c' ∧
      ∀ p : ℕ, p₀ ≤ p →
        let lbq : ℝ := 1 - δ / (p : ℝ)
        let ubq : ℝ := 1 - 1 / (p : ℝ) ^ (1 + δ)
        let ε : ℝ := c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))
        0 < lbq ∧ lbq < ubq ∧ ubq < 1 ∧ 0 < ε ∧ ε < 1 / 2 ∧
        (p : ℝ) ^ (-δ) < δ / 6 ∧
        ∀ β ∈ Ioo ((1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)))
            (Real.sqrt (2 * Real.log 2)),
          ∃ Δ > 0, ∀ q ∈ Icc lbq ubq,
            2 * Real.sqrt (pSpinCovDeriv (purePSpinWeights p) 1) *
              gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) + Δ ≤
              (1 - ε) * β * pSpinCovSeries (purePSpinWeights p) 1 -
                β * pSpinCovSeries (purePSpinWeights p) q := by
  set α : ℝ := min ε' (1 / 2)
  have hα0 : 0 < α := lt_min hε' (by norm_num)
  have hα1 : α ≤ 1 / 2 := min_le_right _ _
  have hα_le : α ≤ ε' := min_le_left _ _
  set δ : ℝ := min (1 / 8) (α / 16)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le_α : δ ≤ α / 16 := min_le_right _ _
  set c' : ℝ := α / 16
  have hc'0 : 0 < c' := by positivity
  have ht_q_exp : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have ht_eps : Tendsto (fun p : ℕ ↦ c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun p : ℕ ↦ 2 * c' * (p : ℝ) ^ (-(3 / 8 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * c')).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun p hp ↦ ?_)
      (eventually_ge_atTop 1 |>.mono fun p hp ↦ ?_) h0
    · exact mul_nonneg hc'0.le (Real.sqrt_nonneg _)
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      calc c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ))
          ≤ c' * (2 * (p : ℝ) ^ (-(3 / 8 : ℝ))) :=
            mul_le_mul_of_nonneg_left (sqrt_log_div_le_two_mul_rpow_neg_three_eighths hp1) hc'0.le
        _ = 2 * c' * (p : ℝ) ^ (-(3 / 8 : ℝ)) := by ring
  have ht_eps_ratio :
      Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (δ - 3 / 8 : ℝ)) atTop (𝓝 0) := by
    have hpos : (0 : ℝ) < 3 / 8 - δ := by linarith
    have heq : (fun p : ℕ ↦ (p : ℝ) ^ (δ - 3 / 8 : ℝ)) =
        fun p : ℕ ↦ (p : ℝ) ^ (-(3 / 8 - δ)) := by
      ext p; ring_nf
    rw [heq]
    exact (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
  have ht_std_top :
      Tendsto (fun p : ℕ ↦ stdNormalQuantile ((1 + (1 - δ / (p : ℝ))) / 2)) atTop atTop :=
    tendsto_stdNormalQuantile_atTop_of_tendsto_zero (Eventually.of_forall fun _ ↦ hδ0)
      (by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := δ)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have hM : ∃ M : ℝ, 0 < M ∧ 1 / M ^ 2 ≤ α / 16 := by
    refine ⟨Real.sqrt (16 / α), Real.sqrt_pos.mpr (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), one_div_div]
  obtain ⟨M, hM_pos, hM_le⟩ := hM
  have hev : ∀ᶠ p : ℕ in atTop,
      (p : ℝ) ^ (-δ) < δ / 6 ∧
      c' * Real.sqrt (Real.log (p : ℝ) / (p : ℝ)) < 1 / 2 ∧
      2 * c' * (p : ℝ) ^ (δ - 3 / 8 : ℝ) ≤ (α / 8) * (1 / 2) ∧
      1 + 1 / (stdNormalQuantile ((1 + (1 - δ / (p : ℝ))) / 2)) ^ 2 ≤ 1 + α / 16 := by
    refine (ht_q_exp.eventually (gt_mem_nhds (by positivity : 0 < δ / 6))).and ?_
    refine (ht_eps.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and ?_
    have hmul_lim : Tendsto (fun p : ℕ ↦ 2 * c' * (p : ℝ) ^ (δ - 3 / 8 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * c')).mul ht_eps_ratio
    refine (hmul_lim.eventually (gt_mem_nhds (by positivity : 0 < (α / 8) * (1 / 2)))).mono
      (fun p hp ↦ hp.le) |>.and ?_
    filter_upwards [ht_std_top.eventually (eventually_ge_atTop M)] with p hpM
    have hsq : M ^ 2 ≤ (stdNormalQuantile ((1 + (1 - δ / (p : ℝ))) / 2)) ^ 2 :=
      pow_le_pow_left₀ hM_pos.le hpM 2
    have hdiv : 1 / (stdNormalQuantile ((1 + (1 - δ / (p : ℝ))) / 2)) ^ 2 ≤ 1 / M ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hM_pos) hsq
    linarith
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.mp hev
  refine ⟨max p₁ 3, δ, c', le_max_right _ _, hδ0, hδ_lt, hc'0, fun p hp ↦ ?_⟩
  obtain ⟨hp_exp_lt, hε_lt, hratio_le, hinv_le⟩ := hp₁ p ((le_max_left _ _).trans hp)
  have hp3 : 3 ≤ p := (le_max_right _ _).trans hp
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1_gt : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1_gt
  intro lbq ubq ε
  have hlbq_pos : 0 < lbq := by
    dsimp [lbq]
    have : δ / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
    linarith
  have hubq_lt1 : ubq < 1 := by
    dsimp [ubq]
    have : 0 < 1 / (p : ℝ) ^ (1 + δ) := by positivity
    linarith
  have hlbq_lt_ubq : lbq < ubq := by
    dsimp [lbq, ubq]
    have hpow_eq : (p : ℝ) ^ (1 + δ) = (p : ℝ) * (p : ℝ) ^ δ := by
      rw [Real.rpow_add hp_pos, Real.rpow_one]
    have hinv_lt : (p : ℝ) ^ (-δ) < δ := by linarith
    have hpδ_gt : δ⁻¹ < (p : ℝ) ^ δ := by
      rw [Real.rpow_neg hp_pos.le] at hinv_lt
      exact (inv_lt_comm₀ (Real.rpow_pos_of_pos hp_pos δ) hδ0).mp hinv_lt
    have hmul_gt : (p : ℝ) * δ⁻¹ < (p : ℝ) ^ (1 + δ) := by
      rw [hpow_eq]; exact mul_lt_mul_of_pos_left hpδ_gt hp_pos
    have hdiv_lt : 1 / (p : ℝ) ^ (1 + δ) < δ / (p : ℝ) := by
      rw [one_div, lt_div_iff₀ hp_pos, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
      calc (p : ℝ) = δ * ((p : ℝ) * δ⁻¹) := by field_simp [hδ0.ne']
        _ < δ * (p : ℝ) ^ (1 + δ) := mul_lt_mul_of_pos_left hmul_gt hδ0
        _ = (p : ℝ) ^ (1 + δ) * δ := mul_comm _ _
    linarith
  have hε_pos : 0 < ε := mul_pos hc'0 (Real.sqrt_pos.mpr (div_pos hlogp_pos hp_pos))
  refine ⟨hlbq_pos, hlbq_lt_ubq, hubq_lt1, hε_pos, hε_lt, hp_exp_lt, fun β hβ ↦ ?_⟩
  set gap_const : ℝ := (α / 16) * β * (p : ℝ) ^ (-δ)
  have hgap_pos : 0 < gap_const := by
    have hβ_pos : 0 < β := by
      have hε'_pos : 0 < (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by
        have h1ε : 0 < 1 + ε' := by linarith [hα0, hα_le]
        exact mul_pos h1ε (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hlogp_pos) hp_pos))
      exact hε'_pos.trans hβ.1
    exact mul_pos (mul_pos (by positivity) hβ_pos) (Real.rpow_pos_of_pos hp_pos _)
  refine ⟨gap_const, hgap_pos, fun q hq ↦ ?_⟩
  exact soft_ogp_pointwise_gap hp2 hα0 hα1 hα_le hδ0 hδ_le_α hc'0 hratio_le hinv_le
    hlbq_pos hubq_lt1 hβ.1 hq


/-- Eventual strict asymptotic upper bound $\bar{\beta}_d(p) < (1 + \varepsilon')
\sqrt{(2 \log p) / p}$ for the pure $p$-spin model. -/
theorem eventually_upperDynThreshold_purePSpin_lt {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ p : ℕ in atTop,
      upperDynThreshold (purePSpinWeights p) <
        (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ) / (p : ℝ)) := by
  set α : ℝ := min ε' (1 / 2)
  have hα0 : 0 < α := lt_min hε' (by norm_num)
  have hα1 : α ≤ 1 / 2 := min_le_right _ _
  have hα_le : α ≤ ε' := min_le_left _ _
  set δ : ℝ := α / 4
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  set η : ℝ := α / 8
  have hη0 : 0 < η := by positivity
  have hzero : Tendsto (fun p : ℕ ↦ δ / (p : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := δ)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hasymp := upperDynThreshold_purePSpin_le_asymptotic (fun _ ↦ δ) hη0
    (Eventually.of_forall fun _ ↦ hδ0) hzero
  have hlog_ev : ∀ᶠ p : ℕ in atTop, Real.log ((p : ℝ) / δ) ≤ (1 + α / 4) * Real.log (p : ℝ) := by
    have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
    have hdiv_pos : 0 < Real.log (1 / δ) / (α / 4) := by
      have h1δ : 1 < 1 / δ := one_lt_one_div hδ0 hδ_lt1
      exact div_pos (Real.log_pos h1δ) (by positivity)
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (Real.log (1 / δ) / (α / 4))), eventually_ge_atTop 2] with p hp_log _
    have hp_pos : (0 : ℝ) < p := by positivity
    rw [Real.log_div hp_pos.ne' hδ0.ne', show Real.log (p : ℝ) - Real.log δ =
      Real.log (p : ℝ) + Real.log (1 / δ) by rw [one_div, Real.log_inv]; ring]
    have hlog1δ : Real.log (1 / δ) ≤ (α / 4) * Real.log (p : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hp_log (by positivity : 0 ≤ α / 4)
      rwa [mul_div_cancel₀ _ (by positivity)] at h
    linarith
  filter_upwards [hasymp, hlog_ev, eventually_ge_atTop 2] with p hp_le hp_log hp2
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hratio_le : δ / (1 - Real.exp (-δ)) ≤ 1 + δ := div_one_sub_exp_neg_le_of_le_one hδ0 hδ1
  have hsqrt_le : Real.sqrt (2 * Real.log ((p : ℝ) / δ)) ≤
      Real.sqrt (1 + α / 4) * Real.sqrt (2 * Real.log (p : ℝ)) := by
    calc Real.sqrt (2 * Real.log ((p : ℝ) / δ))
        ≤ Real.sqrt (2 * ((1 + α / 4) * Real.log (p : ℝ))) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt ((1 + α / 4) * (2 * Real.log (p : ℝ))) := by congr 1; ring
      _ = Real.sqrt (1 + α / 4) * Real.sqrt (2 * Real.log (p : ℝ)) :=
          Real.sqrt_mul (by positivity) _
  have hsqrt_bd : Real.sqrt (1 + α / 4) ≤ 1 + α / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [hα0.le]
  have hconst_lt : (1 + η) * (1 + δ) * (1 + α / 4) < 1 + ε' := by
    have h1 : (1 + η) * (1 + δ) * (1 + α / 4) =
        1 + α * (5 / 8 + α * (1 / 8 + α / 128)) := by
      dsimp [η, δ]; ring
    have h2 : α * (5 / 8 + α * (1 / 8 + α / 128)) ≤
        α * (5 / 8 + (1 / 2) * (1 / 8 + 1 / 256)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hα0.le
    nlinarith [hα0, hα_le]
  have hmul_lt : upperDynThreshold (purePSpinWeights p) * Real.sqrt (p : ℝ) <
      (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ)) := by
    have h1 : (1 + η) * (δ / (1 - Real.exp (-δ))) ≤ (1 + η) * (1 + δ) :=
      mul_le_mul_of_nonneg_left hratio_le (by positivity)
    have h2 : (1 + η) * (δ / (1 - Real.exp (-δ))) * Real.sqrt (2 * Real.log ((p : ℝ) / δ)) ≤
        ((1 + η) * (1 + δ) * (1 + α / 4)) * Real.sqrt (2 * Real.log (p : ℝ)) := by
      calc (1 + η) * (δ / (1 - Real.exp (-δ))) * Real.sqrt (2 * Real.log ((p : ℝ) / δ))
          ≤ ((1 + η) * (1 + δ)) * (Real.sqrt (1 + α / 4) * Real.sqrt (2 * Real.log (p : ℝ))) :=
            mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ ≤ ((1 + η) * (1 + δ)) * ((1 + α / 4) * Real.sqrt (2 * Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_bd (Real.sqrt_nonneg _))
              (by positivity)
        _ = ((1 + η) * (1 + δ) * (1 + α / 4)) * Real.sqrt (2 * Real.log (p : ℝ)) := by ring
    have h3 : ((1 + η) * (1 + δ) * (1 + α / 4)) * Real.sqrt (2 * Real.log (p : ℝ)) <
        (1 + ε') * Real.sqrt (2 * Real.log (p : ℝ)) :=
      mul_lt_mul_of_pos_right hconst_lt (Real.sqrt_pos.mpr (mul_pos zero_lt_two hlogp_pos))
    exact (hp_le.trans h2).trans_lt h3
  have hsqrt_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hdiv_lt := div_lt_div_of_pos_right hmul_lt hsqrt_p_pos
  rw [mul_div_cancel_right₀ _ hsqrt_p_pos.ne'] at hdiv_lt
  refine hdiv_lt.trans_eq ?_
  rw [mul_div_assoc, Real.sqrt_div (by positivity)]

end Papers.arxiv_2412_03511
