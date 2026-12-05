module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma, "Uniform Haar Wavelet Solutions for
Fractional Regular beta-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects",
arXiv:2408.10212 (v1), https://arxiv.org/abs/2408.10212. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2408_10212.ConvergenceSetup

import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.HaarPartialSum

/-!
# Convergence Theorems for the Uniform Fractional Haar Wavelet Collocation Method

Formalizes the repaired convergence bounds and asymptotic convergence limit from Section 4.1
(Theorem 4.2 and Eq. (38)) of Kumar, Kannaujiya, and Verma (`arXiv:2408.10212v1`):

- **Pointwise convergence estimate** (`abs_haarError_le`): $|E_M(x)| \le \mathrm{convBound}$
  uniformly on $[0, 1]$ for every $k \ge 2 / \Gamma(\alpha + 1)$, with $|\mathbf{c}| / (2
  |\mathbf{d}|)$ and $|\frac{\mathrm{d}}{\mathrm{d}x} D^\alpha y| \le \varepsilon$ on $(0, 1)$.
- **$L^2([0, 1])$ convergence bound** (`l2Norm01_haarError_le`) and its **$C^3([0, 1])$
  compatibility corollary** (`l2Norm01_haarError_le_of_contDiff`) under $\alpha = 2 \lor
  y_{[0, 1]}''(0) = 0$ and $|D^{\alpha + 1} y| \le \varepsilon$.
- **Asymptotic convergence** (`tendsto_l2Norm01_haarError`):
  $\lim_{J \to \infty} \|E_{2^J}\|_{L^2([0, 1])} = 0$.

## Main declarations

- `Papers.arxiv_2408_10212.abs_haarError_le`,
  `Papers.arxiv_2408_10212.l2Norm01_haarError_le`,
  `Papers.arxiv_2408_10212.l2Norm01_haarError_le_of_contDiff`,
  `Papers.arxiv_2408_10212.tendsto_l2Norm01_haarError`

## Source correspondence

- `LN3.tex`: Section 4.1 (Theorem 4.2, Eq. (38)); see `README.md` (`## Formalization Notes`)
  for details on the repaired hypotheses.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2408_10212

/-! ### Repaired Convergence Theorems -/

private lemma haar1DFinset_sdiff_eq_range {g : ℝ → ℝ} {ν z : ℝ} (J h : ℕ) :
    (haar1DFinset h \ haar1DFinset (J + 1)).sum
        (fun q ↦ haarCoeff1D g q.1 q.2 * riemannLiouvilleIntegral ν 0 (haar1D q.1 q.2) z) =
      ∑ j ∈ Finset.Ico (J + 1) h, ∑ k ∈ Finset.range (2 ^ j),
        haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z := by
  have hmem_sdiff : ∀ q : ℕ × ℕ, q ∈ haar1DFinset h \ haar1DFinset (J + 1) ↔
      ∃ j ∈ Finset.Ico (J + 1) h, ∃ k ∈ Finset.range (2 ^ j), q = (j + 1, k) := by
    intro ⟨s, p⟩
    simp only [Finset.mem_sdiff, mem_haar1DFinset_iff, Finset.mem_Ico, Finset.mem_range, not_and,
      not_lt]
    constructor
    · rintro ⟨⟨hs1, hp1⟩, hnot⟩
      have hs_gt : J + 1 < s := by
        by_contra hle; push Not at hle
        exact absurd hp1 (not_lt.mpr (hnot hle))
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [haarPosBound_succ] at hp1
      exact ⟨j, ⟨by omega, by omega⟩, p, hp1, rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, k, hk, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [haarPosBound_succ]
      exact ⟨⟨by omega, hk⟩, fun hle ↦ by omega⟩
  have hsig :
      (∑ j ∈ Finset.Ico (J + 1) h, ∑ k ∈ Finset.range (2 ^ j),
        haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z) =
      ∑ p ∈ (Finset.Ico (J + 1) h).sigma (fun j ↦ Finset.range (2 ^ j)),
        haarCoeff1D g (p.1 + 1) p.2 * riemannLiouvilleIntegral ν 0 (haar1D (p.1 + 1) p.2) z :=
    Finset.sum_sigma' (Finset.Ico (J + 1) h) (fun j ↦ Finset.range (2 ^ j))
      (fun j k ↦ haarCoeff1D g (j + 1) k *
        riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z)
  rw [hsig]
  symm
  refine Finset.sum_bij (fun p _ ↦ (p.1 + 1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [Finset.mem_sigma] at hp
    rw [hmem_sdiff]
    exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  · intro p₁ _ p₂ _ hEq
    simp only [Prod.mk.injEq] at hEq
    cases p₁; cases p₂
    simp only [Sigma.mk.inj_iff]
    exact ⟨Nat.succ.inj hEq.1, heq_of_eq hEq.2⟩
  · intro q hq
    obtain ⟨j, hj, k, hk, rfl⟩ := (hmem_sdiff q).mp hq
    exact ⟨⟨j, k⟩, Finset.mem_sigma.mpr ⟨hj, hk⟩, rfl⟩

private lemma one_div_two_pow_rpow (n : ℕ) (ν : ℝ) :
    (1 / (2 : ℝ) ^ n) ^ ν = ((1 / (2 : ℝ)) ^ ν) ^ n := by
  have h2 : (0 : ℝ) ≤ 2 := zero_le_two
  have hn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  rw [one_div, Real.inv_rpow hn, one_div, Real.inv_rpow h2,
    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul h2, mul_comm,
    Real.rpow_mul h2, Real.rpow_natCast, inv_pow]

private lemma geom_Ico_tail_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (J h : ℕ) :
    ∑ j ∈ Finset.Ico (J + 1) h, r ^ (j + 1) ≤ r ^ (J + 1) * (r / (1 - r)) := by
  by_cases hh : J + 1 ≤ h
  · have heq : Finset.Ico (J + 1) h =
        (Finset.range (h - (J + 1))).image (fun m ↦ (J + 1) + m) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - (J + 1), by omega, by omega⟩,
        fun ⟨m, hm, hEq⟩ ↦ by omega⟩
    rw [heq, Finset.sum_image (fun m₁ _ m₂ _ hEq ↦ by omega)]
    have hterm : ∀ m : ℕ, r ^ (J + 1 + m + 1) = r ^ (J + 1) * r * r ^ m := fun m ↦ by
      rw [show J + 1 + m + 1 = (J + 1) + 1 + m by omega, pow_add, pow_add, pow_one]
    simp_rw [hterm, ← Finset.mul_sum]
    have hgeom : ∑ m ∈ Finset.range (h - (J + 1)), r ^ m ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne]
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      rw [show (r ^ (h - (J + 1)) - 1) / (r - 1) = (1 - r ^ (h - (J + 1))) / (1 - r) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0.le _)) h1r.le
    calc r ^ (J + 1) * r * ∑ m ∈ Finset.range (h - (J + 1)), r ^ m
        ≤ r ^ (J + 1) * r * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = r ^ (J + 1) * (r / (1 - r)) := by ring
  · have hemp : Finset.Ico (J + 1) h = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    positivity

private lemma abs_rlIntegral_sub_haarPartialSum_le {ν : ℝ} (hν0 : 0 < ν) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    {ε : ℝ} (hε : 0 ≤ ε) (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv g x| ≤ ε)
    {Cν : ℝ} (hCν : 0 ≤ Cν)
    (hhaar : ∀ j p : ℕ, ∀ t : ℝ,
      |riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) t| ≤
        Cν * (1 / (2 : ℝ) ^ (j + 1)) ^ ν)
    (J : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |riemannLiouvilleIntegral ν 0 g z -
        riemannLiouvilleIntegral ν 0 (haarPartialSum1D g (J + 1)) z| ≤
      (Cν * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ ν * (1 / ((2 : ℝ) ^ ν - 1)) := by
  let S (h : ℕ) : ℝ :=
    ∑ q ∈ haar1DFinset h,
      haarCoeff1D g q.1 q.2 * riemannLiouvilleIntegral ν 0 (haar1D q.1 q.2) z
  have htend : Tendsto S atTop (𝓝 (riemannLiouvilleIntegral ν 0 g z)) :=
    tendsto_riemannLiouvilleIntegral_haarPartialSum1D hν0 hg_cont hz
  have hSJ : S (J + 1) = riemannLiouvilleIntegral ν 0 (haarPartialSum1D g (J + 1)) z :=
    (riemannLiouvilleIntegral_haarPartialSum1D hν0 g (J + 1) z).symm
  rw [← hSJ]
  have h2ν_gt : 1 < (2 : ℝ) ^ ν := by
    have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hν0
    rwa [Real.rpow_zero] at this
  have hr_pos : 0 < (1 / (2 : ℝ)) ^ ν := by positivity
  have hr_lt : (1 / (2 : ℝ)) ^ ν < 1 := by
    rw [one_div, Real.inv_rpow zero_le_two]
    exact inv_lt_one_of_one_lt₀ h2ν_gt
  have htail_le : ∀ h : ℕ, J + 1 ≤ h →
      |S h - S (J + 1)| ≤
        (Cν * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ ν * (1 / ((2 : ℝ) ^ ν - 1)) := fun h hh ↦ by
    have hsub_fin : haar1DFinset (J + 1) ⊆ haar1DFinset h := fun q hq ↦ by
      rw [mem_haar1DFinset_iff] at hq ⊢
      exact ⟨hq.1.trans hh, hq.2⟩
    have hsdiff : S h - S (J + 1) =
        ∑ j ∈ Finset.Ico (J + 1) h, ∑ k ∈ Finset.range (2 ^ j),
          haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z := by
      have hs0 : S h - S (J + 1) =
          ∑ q ∈ haar1DFinset h \ haar1DFinset (J + 1),
            haarCoeff1D g q.1 q.2 * riemannLiouvilleIntegral ν 0 (haar1D q.1 q.2) z := by
        dsimp only [S]
        rw [← Finset.sum_sdiff hsub_fin, add_sub_cancel_right]
      exact hs0.trans (haar1DFinset_sdiff_eq_range J h)
    have htri : |∑ j ∈ Finset.Ico (J + 1) h, ∑ k ∈ Finset.range (2 ^ j),
          haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z| ≤
        ∑ j ∈ Finset.Ico (J + 1) h, ∑ k ∈ Finset.range (2 ^ j),
          |haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
    have hterm_le : ∀ j ∈ Finset.Ico (J + 1) h, ∀ k ∈ Finset.range (2 ^ j),
        |haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z| ≤
          (ε / (2 * (2 : ℝ) ^ (j + 1))) * (Cν * (1 / (2 : ℝ) ^ (j + 1)) ^ ν) :=
      fun j _ k hk ↦ by
        rw [abs_mul]
        exact mul_le_mul
          (abs_haarCoeff1D_succ_le_of_deriv_le hg_cont hg_diff hderiv (Finset.mem_range.mp hk))
          (hhaar j k z) (abs_nonneg _) (by positivity)
    have hsum_j : ∀ j ∈ Finset.Ico (J + 1) h,
        ∑ k ∈ Finset.range (2 ^ j),
          |haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z| ≤
          (Cν * ε / 4) * ((1 / (2 : ℝ)) ^ ν) ^ (j + 1) := fun j hj ↦ by
      calc ∑ k ∈ Finset.range (2 ^ j),
            |haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z|
          ≤ ∑ _ ∈ Finset.range (2 ^ j),
              (ε / (2 * (2 : ℝ) ^ (j + 1))) * (Cν * (1 / (2 : ℝ) ^ (j + 1)) ^ ν) :=
            Finset.sum_le_sum fun k hk ↦ hterm_le j hj k hk
        _ = (2 : ℝ) ^ j * ((ε / (2 * (2 : ℝ) ^ (j + 1))) *
              (Cν * (1 / (2 : ℝ) ^ (j + 1)) ^ ν)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_cast
        _ = (Cν * ε / 4) * ((1 / (2 : ℝ)) ^ ν) ^ (j + 1) := by
            rw [one_div_two_pow_rpow (j + 1) ν, pow_succ (2 : ℝ) j]
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h2j]
            ring
    have hgeom := geom_Ico_tail_le hr_pos hr_lt J h
    have hr_ratio : ((1 / (2 : ℝ)) ^ ν) ^ (J + 1) * ((1 / (2 : ℝ)) ^ ν / (1 - (1 / (2 : ℝ)) ^ ν)) =
        (1 / (2 : ℝ) ^ (J + 1)) ^ ν * (1 / ((2 : ℝ) ^ ν - 1)) := by
      have hpow : ((1 / (2 : ℝ)) ^ ν) ^ (J + 1) = (1 / (2 : ℝ) ^ (J + 1)) ^ ν :=
        (one_div_two_pow_rpow (J + 1) ν).symm
      have hrat : (1 / (2 : ℝ)) ^ ν / (1 - (1 / (2 : ℝ)) ^ ν) = 1 / ((2 : ℝ) ^ ν - 1) := by
        rw [one_div, Real.inv_rpow zero_le_two]
        have h2p : (2 : ℝ) ^ ν ≠ 0 := (by positivity : (0 : ℝ) < (2 : ℝ) ^ ν).ne'
        have h2m : (2 : ℝ) ^ ν - 1 ≠ 0 := sub_ne_zero.mpr h2ν_gt.ne'
        field_simp [h2p, h2m]
      rw [hpow, hrat]
    calc |S h - S (J + 1)|
        = |∑ j ∈ Finset.Ico (J + 1) h, ∑ k ∈ Finset.range (2 ^ j),
            haarCoeff1D g (j + 1) k * riemannLiouvilleIntegral ν 0 (haar1D (j + 1) k) z| := by
          rw [hsdiff]
      _ ≤ ∑ j ∈ Finset.Ico (J + 1) h,
            (Cν * ε / 4) * ((1 / (2 : ℝ)) ^ ν) ^ (j + 1) :=
          htri.trans (Finset.sum_le_sum hsum_j)
      _ = (Cν * ε / 4) * ∑ j ∈ Finset.Ico (J + 1) h, ((1 / (2 : ℝ)) ^ ν) ^ (j + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ (Cν * ε / 4) * (((1 / (2 : ℝ)) ^ ν) ^ (J + 1) *
            ((1 / (2 : ℝ)) ^ ν / (1 - (1 / (2 : ℝ)) ^ ν))) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (Cν * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ ν * (1 / ((2 : ℝ) ^ ν - 1)) := by
          rw [hr_ratio]; ring
  have htend_abs : Tendsto (fun h ↦ |S h - S (J + 1)|) atTop
      (𝓝 |riemannLiouvilleIntegral ν 0 g z - S (J + 1)|) :=
    (htend.sub tendsto_const_nhds).abs
  exact le_of_tendsto htend_abs (eventually_atTop.mpr ⟨J + 1, htail_le⟩)

private lemma haarApproxSol_exactCoeffs_eq (P : BetaSingularBVP) (hα : 1 < P.alpha) (J : ℕ)
    (y : ℝ → ℝ) (x : ℝ) :
    haarApproxSol P J (exactHaarCoeffs P J y) x =
      riemannLiouvilleIntegral P.alpha 0
          (haarPartialSum1D (caputoDerivCeil P.alpha 0 y) (J + 1)) x -
        (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0
          (haarPartialSum1D (caputoDerivCeil P.alpha 0 y) (J + 1)) 1 -
        riemannLiouvilleIntegral P.alpha 0
          (haarPartialSum1D (caputoDerivCeil P.alpha 0 y) (J + 1)) 1 +
        P.bcA * x + bcOffset P := by
  have hα0 : 0 < P.alpha := by linarith
  have hα1 : 0 < P.alpha - 1 := by linarith
  let g := caputoDerivCeil P.alpha 0 y
  have hsum_eq (υ : ℝ) (hυ : 0 < υ) (z : ℝ) :
      ∑ i : Fin (2 * haarM J),
          exactHaarCoeffs P J y i * riemannLiouvilleIntegral υ 0 (uniformHaar J (i.1 + 1)) z =
        riemannLiouvilleIntegral υ 0 (haarPartialSum1D g (J + 1)) z := by
    let F : ℕ × ℕ → ℝ := fun q ↦
      haarCoeff1D g q.1 q.2 * riemannLiouvilleIntegral υ 0 (haar1D q.1 q.2) z
    have hterm : ∀ i : Fin (2 * haarM J),
        exactHaarCoeffs P J y i * riemannLiouvilleIntegral υ 0 (uniformHaar J (i.1 + 1)) z =
          F (toHaar1DPair (i.1 + 1)) := fun i ↦ by
      dsimp only [g, F]; rw [exactHaarCoeffs_def]
      rw [show uniformHaar J (i.1 + 1) =
          haar1D (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 from
        funext (uniformHaar_eq_haar1D_toPair (by omega))]
    simp_rw [hterm]
    rw [sum_toHaar1DPair_eq_sum_haar1DFinset J F]
    dsimp only [F]
    rw [← riemannLiouvilleIntegral_haarPartialSum1D hυ g (J + 1) z]
  rw [haarApproxSol_def]
  have hsplit : ∀ i : Fin (2 * haarM J),
      exactHaarCoeffs P J y i *
          (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
            (P.bcC / P.bcD) *
              riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1 -
            riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1) =
        exactHaarCoeffs P J y i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
        (P.bcC / P.bcD) *
          (exactHaarCoeffs P J y i *
            riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1) -
        exactHaarCoeffs P J y i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1 :=
    fun i ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum_eq P.alpha hα0 x, hsum_eq (P.alpha - 1) hα1 1, hsum_eq P.alpha hα0 1]
  ring

private lemma exact_rep_of_hasBoundaryCond {P : BetaSingularBVP} (hα1 : 1 < P.alpha)
    (hα2 : P.alpha ≤ 2) (hd : P.bcD ≠ 0) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1))
    (hbc : P.HasBoundaryCond y) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    y x =
      riemannLiouvilleIntegral P.alpha 0 (caputoDerivCeil P.alpha 0 y) x -
        (P.bcC / P.bcD) *
          riemannLiouvilleIntegral (P.alpha - 1) 0 (caputoDerivCeil P.alpha 0 y) 1 -
        riemannLiouvilleIntegral P.alpha 0 (caputoDerivCeil P.alpha 0 y) 1 +
        P.bcA * x + bcOffset P := by
  have hα0 : 0 < P.alpha := by linarith
  have hceil : Nat.ceil P.alpha = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by norm_num; exact hα1, by norm_num; exact hα2⟩
  rw [BetaSingularBVP.hasBoundaryCond_iff] at hbc
  have hy_rep : ∀ {z : ℝ}, z ∈ Set.Icc (0 : ℝ) 1 →
      y z = riemannLiouvilleIntegral P.alpha 0 (caputoDerivCeil P.alpha 0 y) z +
        P.bcA * z + y 0 := fun {z} hz ↦ by
    have hy' : ContDiffOn ℝ (Nat.ceil P.alpha) y (Set.Icc 0 1) := by rw [hceil]; exact hy
    have hinv := rlIntegral_caputoDeriv_within (γ := P.alpha) (b := 1) hα0 zero_lt_one hy' hz
    rw [hceil, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, div_one,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, hbc.1] at hinv
    linarith
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy1 := hy_rep h1
  have hy'1 : derivWithin y (Set.Icc 0 1) 1 =
      riemannLiouvilleIntegral (P.alpha - 1) 0 (caputoDerivCeil P.alpha 0 y) 1 + P.bcA := by
    have hsub1 := riemannLiouvilleIntegral_sub_one_caputoDerivCeil_within
      (a := 0) (b := 1) (x := 1) hα1 hα2 zero_lt_one hy h1
    rw [hbc.1] at hsub1
    linarith
  have hy0 : y 0 =
      -(P.bcC / P.bcD) *
          riemannLiouvilleIntegral (P.alpha - 1) 0 (caputoDerivCeil P.alpha 0 y) 1 -
        riemannLiouvilleIntegral P.alpha 0 (caputoDerivCeil P.alpha 0 y) 1 + bcOffset P := by
    have hbc2 := hbc.2
    rw [hy1, hy'1, mul_one] at hbc2
    rw [bcOffset_def]
    field_simp [hd] at hbc2 ⊢
    linarith
  rw [hy_rep hx, hy0]
  ring

private lemma convBound_mono_k {P : BetaSingularBVP} (hα1 : 1 < P.alpha) (hd : P.bcD ≠ 0)
    (J : ℕ) {ε k₁ k₂ : ℝ} (hε : 0 ≤ ε) (hk : k₁ ≤ k₂) :
    convBound P J ε k₁ ≤ convBound P J ε k₂ := by
  have hα0 : 0 < P.alpha := by linarith
  have hα1' : 0 < P.alpha - 1 := by linarith
  have h2α : 0 < (2 : ℝ) ^ P.alpha - 1 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hα0
    rw [Real.rpow_zero] at this; linarith
  have h2α1 : 0 < (2 : ℝ) ^ (P.alpha - 1) - 1 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hα1'
    rw [Real.rpow_zero] at this; linarith
  have hD_pos : 0 < |P.bcD| := abs_pos.mpr hd
  rw [convBound_def, convBound_def]
  have hfac : 0 ≤ ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
      ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1)) +
        |P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) := by positivity
  calc k₁ * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) * _
      = k₁ * (ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) * _) := by ring
    _ ≤ k₂ * (ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) * _) :=
        mul_le_mul_of_nonneg_right hk hfac
    _ = k₂ * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) * _ := by ring

private lemma abs_haarError_le_of_rep {P : BetaSingularBVP} (hα1 : 1 < P.alpha) (hα2 : P.alpha ≤ 2)
    (hd : P.bcD ≠ 0) {y g : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1))
    (hbc : P.HasBoundaryCond y) (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    (hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, caputoDerivCeil P.alpha 0 y t = g t)
    {ε : ℝ} (hε : 0 ≤ ε) (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv g x| ≤ ε)
    {k : ℝ} (hk : 2 / Real.Gamma (P.alpha + 1) ≤ k) (J : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |haarError P J y x| ≤ convBound P J ε k := by
  have hα0 : 0 < P.alpha := by linarith
  have hα1' : 0 < P.alpha - 1 := by linarith
  have hGα : 0 < Real.Gamma P.alpha := Real.Gamma_pos_of_pos hα0
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let S := haarPartialSum1D g (J + 1)
  have hrl_eq : ∀ (υ : ℝ) {z : ℝ}, z ∈ Set.Icc (0 : ℝ) 1 →
      riemannLiouvilleIntegral υ 0 (caputoDerivCeil P.alpha 0 y) z =
        riemannLiouvilleIntegral υ 0 g z := fun υ {z} hz ↦
    riemannLiouvilleIntegral_congr fun t ht ↦ hIoo t ⟨ht.1, ht.2.trans_le hz.2⟩
  have hS_eq : ∀ (υ : ℝ) (hυ : 0 < υ) (z : ℝ),
      riemannLiouvilleIntegral υ 0
          (haarPartialSum1D (caputoDerivCeil P.alpha 0 y) (J + 1)) z =
        riemannLiouvilleIntegral υ 0 S z := fun υ hυ z ↦ by
    rw [riemannLiouvilleIntegral_haarPartialSum1D hυ _ (J + 1) z,
      riemannLiouvilleIntegral_haarPartialSum1D hυ g (J + 1) z]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [haarCoeff1D_def, haarCoeff1D_def, haarInner1D_def, haarInner1D_def]
    congr 2
    rw [integral_Ico_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hIoo t ht]
  have hdiff : haarError P J y x =
      (riemannLiouvilleIntegral P.alpha 0 g x - riemannLiouvilleIntegral P.alpha 0 S x) -
        (P.bcC / P.bcD) *
          (riemannLiouvilleIntegral (P.alpha - 1) 0 g 1 -
            riemannLiouvilleIntegral (P.alpha - 1) 0 S 1) -
        (riemannLiouvilleIntegral P.alpha 0 g 1 - riemannLiouvilleIntegral P.alpha 0 S 1) := by
    rw [haarError_def, exact_rep_of_hasBoundaryCond hα1 hα2 hd hy hbc hx,
      haarApproxSol_exactCoeffs_eq P hα1 J y x, hrl_eq P.alpha hx, hrl_eq (P.alpha - 1) h1,
      hrl_eq P.alpha h1, hS_eq P.alpha hα0 x, hS_eq (P.alpha - 1) hα1' 1, hS_eq P.alpha hα0 1]
    ring
  have htail_α : ∀ {z : ℝ}, z ∈ Set.Icc (0 : ℝ) 1 →
      |riemannLiouvilleIntegral P.alpha 0 g z - riemannLiouvilleIntegral P.alpha 0 S z| ≤
        ((2 / Real.Gamma (P.alpha + 1)) * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ P.alpha *
          (1 / ((2 : ℝ) ^ P.alpha - 1)) := fun {z} hz ↦
    abs_rlIntegral_sub_haarPartialSum_le hα0 hg_cont hg_diff hε hderiv
      (by positivity) (fun j p t ↦ abs_riemannLiouvilleIntegral_haar1D_succ_le hα1 hα2 j p t)
      J hz
  have htail_α1 :
      |riemannLiouvilleIntegral (P.alpha - 1) 0 g 1 -
          riemannLiouvilleIntegral (P.alpha - 1) 0 S 1| ≤
        ((1 / Real.Gamma P.alpha) * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
          (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)) := by
    simpa only [sub_add_cancel] using
      abs_rlIntegral_sub_haarPartialSum_le hα1' hg_cont hg_diff hε hderiv (by positivity)
        (fun j p t ↦
          abs_riemannLiouvilleIntegral_haar1D_succ_le_of_le_one hα1' (by linarith) j p t)
        J h1
  have hK_le : 1 / Real.Gamma P.alpha ≤ 2 / Real.Gamma (P.alpha + 1) := by
    rw [Real.Gamma_add_one hα0.ne', div_le_div_iff₀ hGα (mul_pos hα0 hGα)]
    nlinarith [hGα.le]
  have hpow_split : (1 / (2 : ℝ) ^ (J + 1)) ^ P.alpha =
      (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) * (1 / (2 : ℝ) ^ (J + 1)) := by
    conv_rhs => rhs; rw [← Real.rpow_one (1 / (2 : ℝ) ^ (J + 1))]
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (J + 1)), sub_add_cancel]
  have h2α_pos : 0 < (2 : ℝ) ^ P.alpha - 1 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hα0
    rw [Real.rpow_zero] at this; linarith
  have h2α1_pos : 0 < (2 : ℝ) ^ (P.alpha - 1) - 1 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hα1'
    rw [Real.rpow_zero] at this; linarith
  have htri1 : |haarError P J y x| ≤
      |riemannLiouvilleIntegral P.alpha 0 g x - riemannLiouvilleIntegral P.alpha 0 S x| +
        (|P.bcC| / |P.bcD|) *
          |riemannLiouvilleIntegral (P.alpha - 1) 0 g 1 -
            riemannLiouvilleIntegral (P.alpha - 1) 0 S 1| +
        |riemannLiouvilleIntegral P.alpha 0 g 1 - riemannLiouvilleIntegral P.alpha 0 S 1| := by
    rw [hdiff]
    calc |(_ - _) - _|
        ≤ |riemannLiouvilleIntegral P.alpha 0 g x - riemannLiouvilleIntegral P.alpha 0 S x -
            (P.bcC / P.bcD) * (riemannLiouvilleIntegral (P.alpha - 1) 0 g 1 -
              riemannLiouvilleIntegral (P.alpha - 1) 0 S 1)| +
            |riemannLiouvilleIntegral P.alpha 0 g 1 - riemannLiouvilleIntegral P.alpha 0 S 1| :=
          abs_sub _ _
      _ ≤ (|riemannLiouvilleIntegral P.alpha 0 g x - riemannLiouvilleIntegral P.alpha 0 S x| +
            |(P.bcC / P.bcD) * (riemannLiouvilleIntegral (P.alpha - 1) 0 g 1 -
              riemannLiouvilleIntegral (P.alpha - 1) 0 S 1)|) +
            |riemannLiouvilleIntegral P.alpha 0 g 1 - riemannLiouvilleIntegral P.alpha 0 S 1| := by
          gcongr; exact abs_sub _ _
      _ = _ := by rw [abs_mul, abs_div]
  have hterm_cd : (|P.bcC| / |P.bcD|) *
        (((1 / Real.Gamma P.alpha) * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
          (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) ≤
      (2 / Real.Gamma (P.alpha + 1)) * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
        (|P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) := by
    have hrhs_nn : 0 ≤ (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
        (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)) * (|P.bcC| / |P.bcD|) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le hε) hrhs_nn
    calc (|P.bcC| / |P.bcD|) *
          (((1 / Real.Gamma P.alpha) * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
            (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)))
        = (1 / 4) * ((1 / Real.Gamma P.alpha) * ε *
            ((1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
              (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)) * (|P.bcC| / |P.bcD|))) := by ring
      _ ≤ (1 / 2) * ((2 / Real.Gamma (P.alpha + 1)) * ε *
            ((1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
              (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)) * (|P.bcC| / |P.bcD|))) := by
          have h12 : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
          exact mul_le_mul h12 hmul (by positivity) (by positivity)
      _ = _ := by ring
  have hbase : |haarError P J y x| ≤ convBound P J ε (2 / Real.Gamma (P.alpha + 1)) := by
    calc |haarError P J y x|
        ≤ ((2 / Real.Gamma (P.alpha + 1)) * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ P.alpha *
              (1 / ((2 : ℝ) ^ P.alpha - 1)) +
            (|P.bcC| / |P.bcD|) * (((1 / Real.Gamma P.alpha) * ε / 4) *
              (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) +
            ((2 / Real.Gamma (P.alpha + 1)) * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ P.alpha *
              (1 / ((2 : ℝ) ^ P.alpha - 1)) := by
          refine htri1.trans (add_le_add (add_le_add (htail_α hx) ?_) (htail_α h1))
          exact mul_le_mul_of_nonneg_left htail_α1 (by positivity)
      _ ≤ (2 / Real.Gamma (P.alpha + 1)) * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
            ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1))) +
            (2 / Real.Gamma (P.alpha + 1)) * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
              (|P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) := by
          have hfirst : ((2 / Real.Gamma (P.alpha + 1)) * ε / 4) *
                (1 / (2 : ℝ) ^ (J + 1)) ^ P.alpha * (1 / ((2 : ℝ) ^ P.alpha - 1)) +
              ((2 / Real.Gamma (P.alpha + 1)) * ε / 4) * (1 / (2 : ℝ) ^ (J + 1)) ^ P.alpha *
                (1 / ((2 : ℝ) ^ P.alpha - 1)) ≤
              (2 / Real.Gamma (P.alpha + 1)) * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
                ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1))) := by
            rw [hpow_split]
            have hnn : 0 ≤ (2 / Real.Gamma (P.alpha + 1)) * ε *
                (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
                ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1))) := by positivity
            linarith
          linarith [hfirst, hterm_cd]
      _ = convBound P J ε (2 / Real.Gamma (P.alpha + 1)) := by
          rw [convBound_def]; ring
  exact hbase.trans (convBound_mono_k hα1 hd J hε hk)

private lemma l2Norm01_haarError_le_of_pointwise {P : BetaSingularBVP} (hα1 : 1 < P.alpha)
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1)) {ε k : ℝ} (hε : 0 ≤ ε)
    (hk : 2 / Real.Gamma (P.alpha + 1) ≤ k) (J : ℕ)
    (hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |haarError P J y x| ≤ convBound P J ε k) :
    l2Norm01 (haarError P J y) ≤ convBound P J ε k := by
  let B : ℝ := convBound P J ε k
  have hα0 : 0 < P.alpha := by linarith
  have hα1' : 0 < P.alpha - 1 := by linarith
  have hG1 : 0 < Real.Gamma (P.alpha + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; rw [convBound_def]
    have h2α : 0 < (2 : ℝ) ^ P.alpha - 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hα0
      rw [Real.rpow_zero] at this; linarith
    have h2α1 : 0 < (2 : ℝ) ^ (P.alpha - 1) - 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hα1'
      rw [Real.rpow_zero] at this; linarith
    positivity
  have hcont : ContinuousOn (haarError P J y) (Set.Icc 0 1) := by
    rw [show haarError P J y = fun x ↦ y x - haarApproxSol P J (exactHaarCoeffs P J y) x from
      funext (haarError_def P J y)]
    exact (hy.continuousOn).sub (continuousOn_haarApproxSol P hα1 J (exactHaarCoeffs P J y))
  have hint : IntervalIntegrable (fun x ↦ (haarError P J y x) ^ 2) volume 0 1 :=
    (hcont.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hsq : ∀ x ∈ Set.Icc (0 : ℝ) 1, (haarError P J y x) ^ 2 ≤ B ^ 2 := fun x hx ↦ by
    rw [← sq_abs (haarError P J y x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
  have hint_le : ∫ x in (0 : ℝ)..1, (haarError P J y x) ^ 2 ≤ B ^ 2 := by
    have hle := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hsq
    simpa using hle
  rw [l2Norm01_def]
  exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq hB_nn)

/-- **Repaired pointwise convergence theorem**: for $1 < \alpha \le 2$, $\mathbf{d} \neq 0$,
$y \in C^2([0, 1])$ satisfying `P.HasBoundaryCond y`, $D^\alpha y$ continuous on $[0, 1]$,
differentiable on $(0, 1)$ with $|\frac{\mathrm{d}}{\mathrm{d}x} D^\alpha y| \le \varepsilon$ on
$(0, 1)$ ($\varepsilon \ge 0$), and $k \ge 2 / \Gamma(\alpha + 1)$, the error $|E_M(x)|$ is
uniformly bounded on $[0, 1]$ by `convBound P J ε k`. -/
theorem abs_haarError_le {P : BetaSingularBVP} (hα1 : 1 < P.alpha) (hα2 : P.alpha ≤ 2)
    (hd : P.bcD ≠ 0) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1))
    (hbc : P.HasBoundaryCond y)
    (hg_cont : ContinuousOn (caputoDerivCeil P.alpha 0 y) (Set.Icc 0 1))
    (hg_diff : DifferentiableOn ℝ (caputoDerivCeil P.alpha 0 y) (Set.Ioo 0 1))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv (caputoDerivCeil P.alpha 0 y) x| ≤ ε)
    {k : ℝ} (hk : 2 / Real.Gamma (P.alpha + 1) ≤ k) (J : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |haarError P J y x| ≤ convBound P J ε k :=
  abs_haarError_le_of_rep hα1 hα2 hd hy hbc hg_cont hg_diff (fun _ _ ↦ rfl) hε hderiv hk J hx

/-- **Repaired $L^2([0, 1])$ convergence bound**: under $1 < \alpha \le 2$, $\mathbf{d} \neq 0$,
$y \in C^2([0, 1])$ satisfying `P.HasBoundaryCond y`, $D^\alpha y$ continuous on $[0, 1]$ and
differentiable on $(0, 1)$ with $|\frac{\mathrm{d}}{\mathrm{d}x} D^\alpha y| \le \varepsilon$ on
$(0, 1)$ ($\varepsilon \ge 0$), and $k \ge 2 / \Gamma(\alpha + 1)$,
$\|E_M\|_{L^2([0, 1])} \le k \varepsilon \left(\frac{1}{2^{J + 1}}\right)^{\alpha - 1}
\left\{ \frac{1}{2^{J + 1}} \frac{1}{2^\alpha - 1} +
\frac{|\mathbf{c}|}{2 |\mathbf{d}|} \frac{1}{2^{\alpha - 1} - 1} \right\}$. -/
theorem l2Norm01_haarError_le {P : BetaSingularBVP} (hα1 : 1 < P.alpha) (hα2 : P.alpha ≤ 2)
    (hd : P.bcD ≠ 0) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1))
    (hbc : P.HasBoundaryCond y)
    (hg_cont : ContinuousOn (caputoDerivCeil P.alpha 0 y) (Set.Icc 0 1))
    (hg_diff : DifferentiableOn ℝ (caputoDerivCeil P.alpha 0 y) (Set.Ioo 0 1))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv (caputoDerivCeil P.alpha 0 y) x| ≤ ε)
    {k : ℝ} (hk : 2 / Real.Gamma (P.alpha + 1) ≤ k) (J : ℕ) :
    l2Norm01 (haarError P J y) ≤ convBound P J ε k :=
  l2Norm01_haarError_le_of_pointwise hα1 hy hε hk J fun _ hx ↦
    abs_haarError_le hα1 hα2 hd hy hbc hg_cont hg_diff hε hderiv hk J hx

/-- $C^3([0, 1])$-compatibility corollary of `l2Norm01_haarError_le`: when $1 < \alpha \le 2$,
$\mathbf{d} \neq 0$, $y \in C^3([0, 1])$ satisfies `P.HasBoundaryCond y`, either $\alpha = 2$ or
$y_{[0,1]}''(0) = 0$, $|D^{\alpha + 1} y(x)| \le \varepsilon$ on $(0, 1)$ ($\varepsilon \ge 0$),
and $k \ge 2 / \Gamma(\alpha + 1)$, the $L^2([0, 1])$ bound `convBound P J ε k` holds. -/
theorem l2Norm01_haarError_le_of_contDiff {P : BetaSingularBVP} (hα1 : 1 < P.alpha)
    (hα2 : P.alpha ≤ 2) (hd : P.bcD ≠ 0) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 3 y (Set.Icc 0 1))
    (hbc : P.HasBoundaryCond y)
    (h2 : P.alpha = 2 ∨ iteratedDerivWithin 2 y (Set.Icc 0 1) 0 = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcap : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |caputoDerivCeil (P.alpha + 1) 0 y x| ≤ ε)
    {k : ℝ} (hk : 2 / Real.Gamma (P.alpha + 1) ≤ k) (J : ℕ) :
    l2Norm01 (haarError P J y) ≤ convBound P J ε k := by
  have hy2 : ContDiffOn ℝ 2 y (Set.Icc 0 1) := hy.of_le (by norm_num)
  let gWithin : ℝ → ℝ :=
    if P.alpha = 2 then iteratedDerivWithin 2 y (Set.Icc 0 1)
    else riemannLiouvilleIntegral (2 - P.alpha) 0 (iteratedDerivWithin 2 y (Set.Icc 0 1))
  have hgWithin_eq_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      caputoDerivCeil P.alpha 0 y t = gWithin t := fun t ht ↦ by
    rcases eq_or_lt_of_le hα2 with hαeq | hα_lt
    · simp only [gWithin, hαeq, ↓reduceIte, caputoDerivCeil_two]
      exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hy2.contDiffAt (Icc_mem_nhds ht.1 ht.2)) ⟨ht.1.le, ht.2.le⟩).symm
    · simp only [gWithin, hα_lt.ne, ↓reduceIte]
      rw [caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num; linarith)
        (by norm_num; linarith), caputoDerivOrder_def, Nat.cast_ofNat]
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hy2.contDiffAt (Icc_mem_nhds hs.1 (hs.2.trans ht.2)))
        ⟨hs.1.le, hs.2.le.trans ht.2.le⟩).symm
  have hg_cont : ContinuousOn gWithin (Set.Icc 0 1) := by
    have h2cont : ContinuousOn (iteratedDerivWithin 2 y (Set.Icc 0 1)) (Set.Icc 0 1) :=
      hy2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
    rcases eq_or_lt_of_le hα2 with hαeq | hα_lt
    · simp only [gWithin, hαeq, ↓reduceIte]; exact h2cont
    · simp only [gWithin, hα_lt.ne, ↓reduceIte]
      exact continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα_lt) zero_le_one h2cont
  have hg_diff : DifferentiableOn ℝ gWithin (Set.Ioo 0 1) := by
    intro t ht
    have hev : caputoDerivCeil P.alpha 0 y =ᶠ[𝓝 t] gWithin := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hgWithin_eq_Ioo s hs
    rcases eq_or_lt_of_le hα2 with hαeq | hα_lt
    · have hdw : DifferentiableWithinAt ℝ (iteratedDerivWithin 2 y (Set.Icc 0 1)) (Set.Icc 0 1) t :=
        hy.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
          (uniqueDiffOn_Icc zero_lt_one) t (Set.Ioo_subset_Icc_self ht)
      have hd_in : DifferentiableAt ℝ (iteratedDerivWithin 2 y (Set.Icc 0 1)) t :=
        hdw.differentiableAt (Icc_mem_nhds ht.1 ht.2)
      have hev_eq : iteratedDerivWithin 2 y (Set.Icc 0 1) =ᶠ[𝓝 t] gWithin := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [← hgWithin_eq_Ioo s hs, hαeq, caputoDerivCeil_two]
        exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hy2.contDiffAt (Icc_mem_nhds hs.1 hs.2)) (Set.Ioo_subset_Icc_self hs)
      exact (hd_in.congr_of_eventuallyEq hev_eq.symm).differentiableWithinAt
    · have hzero : iteratedDerivWithin 2 y (Set.Icc 0 1) 0 = 0 := h2.resolve_left hα_lt.ne
      have hd_at := hasDerivAt_caputoDerivCeil_of_contDiffOn hα1 hα_lt hy ht
      rw [hzero, smul_zero, zero_add] at hd_at
      exact (hd_at.congr_of_eventuallyEq hev.symm).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv gWithin t| ≤ ε := fun t ht ↦ by
    have hev : caputoDerivCeil P.alpha 0 y =ᶠ[𝓝 t] gWithin := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hgWithin_eq_Ioo s hs
    have hd_eq : deriv gWithin t = deriv (caputoDerivCeil P.alpha 0 y) t := by
      rw [hev.symm.deriv_eq]
    rw [hd_eq, deriv_caputoDerivCeil_eq_of_iteratedDerivWithin_two_eq_zero hα1 hα2 hy ht h2]
    exact hcap t ht
  exact l2Norm01_haarError_le_of_pointwise hα1 hy2 hε hk J fun _ hx ↦
    abs_haarError_le_of_rep hα1 hα2 hd hy2 hbc hg_cont hg_diff hgWithin_eq_Ioo hε hderiv hk J hx

/-- **Asymptotic $L^2([0, 1])$ convergence**: as $J \to \infty$ ($M = 2^J \to \infty$),
$\|E_{2^J}\|_{L^2([0, 1])} \to 0$. -/
theorem tendsto_l2Norm01_haarError {P : BetaSingularBVP} (hα1 : 1 < P.alpha) (hα2 : P.alpha ≤ 2)
    (hd : P.bcD ≠ 0) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1))
    (hbc : P.HasBoundaryCond y)
    (hg_cont : ContinuousOn (caputoDerivCeil P.alpha 0 y) (Set.Icc 0 1))
    (hg_diff : DifferentiableOn ℝ (caputoDerivCeil P.alpha 0 y) (Set.Ioo 0 1))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv (caputoDerivCeil P.alpha 0 y) x| ≤ ε) :
    Tendsto (fun J ↦ l2Norm01 (haarError P J y)) atTop (𝓝 0) := by
  have hα1' : 0 < P.alpha - 1 := by linarith
  have hbase_pos : 0 < (1 / (2 : ℝ)) ^ (P.alpha - 1) := by positivity
  have hbase_lt : (1 / (2 : ℝ)) ^ (P.alpha - 1) < 1 := by
    rw [one_div, Real.inv_rpow zero_le_two]
    refine inv_lt_one_of_one_lt₀ ?_
    have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hα1'
    rwa [Real.rpow_zero] at this
  have htend_pow : Tendsto (fun J : ℕ ↦ (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1)) atTop (𝓝 0) := by
    have hpow : (fun J : ℕ ↦ (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1)) =
        fun J : ℕ ↦ ((1 / (2 : ℝ)) ^ (P.alpha - 1)) ^ (J + 1) :=
      funext fun J ↦ one_div_two_pow_rpow (J + 1) (P.alpha - 1)
    rw [hpow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_pos.le hbase_lt).comp
      (tendsto_add_atTop_nat 1)
  have hC : 0 ≤ (2 / Real.Gamma (P.alpha + 1)) * ε *
      ((1 / ((2 : ℝ) ^ P.alpha - 1)) + |P.bcC| / (2 * |P.bcD|) *
        (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) := by
    have hG1 : 0 < Real.Gamma (P.alpha + 1) := Real.Gamma_pos_of_pos (by linarith)
    have h2α : 0 < (2 : ℝ) ^ P.alpha - 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num)
        (by linarith : 0 < P.alpha)
      rw [Real.rpow_zero] at this; linarith
    have h2α1 : 0 < (2 : ℝ) ^ (P.alpha - 1) - 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hα1'
      rw [Real.rpow_zero] at this; linarith
    positivity
  have htend_rhs : Tendsto (fun J : ℕ ↦
      ((2 / Real.Gamma (P.alpha + 1)) * ε *
        ((1 / ((2 : ℝ) ^ P.alpha - 1)) + |P.bcC| / (2 * |P.bcD|) *
          (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)))) *
        (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul htend_pow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun J ↦ l2Norm01_nonneg _) (fun J ↦ ?_)
  refine (l2Norm01_haarError_le hα1 hα2 hd hy hbc hg_cont hg_diff hε hderiv le_rfl J).trans ?_
  rw [convBound_def]
  have hhalf : (1 / (2 : ℝ) ^ (J + 1)) ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h2α : 0 < (2 : ℝ) ^ P.alpha - 1 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num)
      (by linarith : 0 < P.alpha)
    rw [Real.rpow_zero] at this; linarith
  have hG1 : 0 < Real.Gamma (P.alpha + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hle1 : (1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1)) ≤
      1 / ((2 : ℝ) ^ P.alpha - 1) :=
    mul_le_of_le_one_left (by positivity) hhalf
  have hinner : (1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1)) +
        |P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)) ≤
      1 / ((2 : ℝ) ^ P.alpha - 1) +
        |P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)) := by linarith
  calc (2 / Real.Gamma (P.alpha + 1)) * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
        ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1)) +
          |P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)))
      ≤ (2 / Real.Gamma (P.alpha + 1)) * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
          (1 / ((2 : ℝ) ^ P.alpha - 1) +
            |P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = _ := by ring

end Papers.arxiv_2408_10212
