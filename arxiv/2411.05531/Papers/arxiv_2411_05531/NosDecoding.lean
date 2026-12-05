module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenghong Bian, Kaitao Meng, Huihui Wu,
   Yumeng Zhang, Deniz Gunduz, "CRC-Assisted Channel Codes for Integrated Passive Sensing and
   Communications", arXiv:2411.05531 (v1), https://arxiv.org/abs/2411.05531v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_05531/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.Independence.Integration

/-!
# NOS / SPARC Encoding, MMSE Equalization, Sensing Loss, and $K$-Best Decoding

Formalizes the mathematical definitions, identities, and optimality results from Section IV and
Algorithm 2 of Bian, Meng, Wu, Zhang, and Gündüz, *CRC-Assisted Channel Codes for Integrated
Passive Sensing and Communications* (`arXiv:2411.05531v1`).

## Main declarations

* `Papers.arxiv_2411_05531.nosSuperposition`, `sparc_expected_energy_eq`: NOS/SPARC
  superposition codeword $\bm{x} = \sum_{v=1}^V \bm{\mathcal{C}}_v[d_v]$ and its expected energy
  identity $\mathbb{E}[\|\bm{x}\|_2^2] = N$.
* `Papers.arxiv_2411_05531.subcarrierMmseEqualizer`,
  `subcarrierMmseEqualizer_minimizes_mse`: per-subcarrier SIMO MMSE equalizer
  $\tilde{x}_n = (\bm{h}_n^\dagger \bm{h}_n + \sigma_d^2)^{-1} \bm{h}_n^\dagger \bm{y}_n$
  and proof that it uniquely minimizes linear estimation MSE with minimum value
  $\sigma_d^2 / (\|\bm{h}_n\|_2^2 + \sigma_d^2)$.
* `Papers.arxiv_2411_05531.sensingLoss`, `sensingLoss_nonneg`, `sensingLoss_eq_zero_iff`,
  `weightedLoss`: constant-amplitude sensing loss $\mathcal{L}_s(\bm{x}) = \sum_i (|x_i|^2 - 1)^2$
  and weighted sensing-communication trade-off loss.
* `Papers.arxiv_2411_05531.updateCodebook`, `updateCodebookVec`: channel-updated codebook
  for SIMO-OFDM $K$-best decoding.
* `Papers.arxiv_2411_05531.map_posterior_le_iff_l2_ge`: equivalence between maximizing the
  Gaussian MAP posterior and minimizing Euclidean distance.
* `Papers.arxiv_2411_05531.kBestScoreMetric`, `kBestRecursiveScore`, `kBestScoreMetric_succ`,
  `kBestRecursiveScore_zero_eq`, `kBestRecursiveScore_zero_le_iff`,
  `kBestRecursiveScore_zero_ne_l2_counterexample`: recursive $K$-best score metric identity,
  exact characterization of zero-initialization shift $-\|\bm{y}\|_2^2$, and argmin equivalence.

## Source correspondence

* Section IV.A (`sec:nos_code`, `main.tex:678-732`): Eqs. `equ:trans_x`, `eq:MMSE_EQU`,
  `equ:sense_loss`, `equ:overall_loss`.
* Section IV.B (`sec:crc_sparc`, `main.tex:735-802`) and Algorithm 2 (`algorithm:decode`,
  `main.tex:580-650`): Eqs. `equ:sparc_enc`, `equ:update_Ch`, `eq:joint prob`, `eq:recursive`,
  `eq:kbest_metric`.

## Formalization Notes

* Section IV.B (`main.tex:774-776`) and Algorithm 2 (`main.tex:607`) initialize the recursive
  $K$-best score at $s^{(0)} = 0$ while stating $s^{(V)} = \|\bm{y} - \sum_v c_v\|_2^2$. With
  $s^{(0)} = 0$, the recursion produces $\|\bm{y} - \sum_v c_v\|_2^2 - \|\bm{y}\|_2^2$ (recorded
  in `kBestRecursiveScore_zero_eq` and `kBestRecursiveScore_zero_ne_l2_counterexample`), which
  preserves the exact argmin (`kBestRecursiveScore_zero_le_iff`).
-/

public section

namespace Papers.arxiv_2411_05531

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

/-! ### NOS / SPARC superposition encoding and expected energy -/

/-- Superposition encoding $\bm{x} = \sum_{v=1}^V \bm{\mathcal{C}}_v[d_v]$ of a NOS or SPARC
codeword from $V$ layer sub-codewords in $\mathbb{C}^N$. -/
def nosSuperposition {V D N : ℕ} (C : Fin V → Fin D → Fin N → ℂ)
    (d : Fin V → Fin D) : Fin N → ℂ :=
  fun n ↦ ∑ v : Fin V, C v (d v) n

theorem nosSuperposition_def {V D N : ℕ} (C : Fin V → Fin D → Fin N → ℂ)
    (d : Fin V → Fin D) :
    nosSuperposition C d = fun n ↦ ∑ v : Fin V, C v (d v) n := by rfl

@[simp]
theorem nosSuperposition_apply {V D N : ℕ} (C : Fin V → Fin D → Fin N → ℂ)
    (d : Fin V → Fin D) (n : Fin N) :
    nosSuperposition C d n = ∑ v : Fin V, C v (d v) n := by rfl

private lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_re _).symm

/-- Expected energy identity for SPARC / NOS encoding (`main.tex:744`): if the $V \ge 1$
sub-codeword layers are pairwise independent across distinct layers with zero mean and per-layer
expected squared $\ell^2$ energy $N / V$, then $\mathbb{E}[\|\bm{x}\|_2^2] = N$. -/
theorem sparc_expected_energy_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V D N : ℕ} (hV : 0 < V)
    (C : Fin V → Fin D → Fin N → Ω → ℂ) (d : Fin V → Fin D)
    (hmeas : ∀ v n, AEStronglyMeasurable (C v (d v) n) μ)
    (hint_sq : ∀ v n, Integrable (fun ω ↦ ‖C v (d v) n ω‖ ^ 2) μ)
    (hint_prod : ∀ v v' n, Integrable (fun ω ↦ C v (d v) n ω * conj (C v' (d v') n ω)) μ)
    (hindep : ∀ v v' n, v ≠ v' → IndepFun (C v (d v) n) (C v' (d v') n) μ)
    (hmean : ∀ v n, ∫ ω, C v (d v) n ω ∂μ = 0)
    (henergy : ∀ v : Fin V,
      ∫ ω, (∑ n : Fin N, ‖C v (d v) n ω‖ ^ 2) ∂μ = (N : ℝ) / (V : ℝ)) :
    ∫ ω, (∑ n : Fin N,
      ‖nosSuperposition (fun v idx k ↦ C v idx k ω) d n‖ ^ 2) ∂μ = (N : ℝ) := by
  have hexpand : ∀ (n : Fin N) (ω : Ω),
      ‖nosSuperposition (fun v idx k ↦ C v idx k ω) d n‖ ^ 2 =
      ∑ v : Fin V, ∑ v' : Fin V, (C v (d v) n ω * conj (C v' (d v') n ω)).re := by
    intro n ω
    rw [nosSuperposition_apply, norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
  have hint_re : ∀ v v' n,
      Integrable (fun ω ↦ (C v (d v) n ω * conj (C v' (d v') n ω)).re) μ :=
    fun v v' n ↦ Complex.reCLM.integrable_comp (hint_prod v v' n)
  have hint_n : ∀ n : Fin N,
      Integrable (fun ω ↦ ‖nosSuperposition (fun v idx k ↦ C v idx k ω) d n‖ ^ 2) μ := by
    intro n
    simp_rw [hexpand n]
    exact integrable_finsetSum _ fun v _ ↦
      integrable_finsetSum _ fun v' _ ↦ hint_re v v' n
  rw [integral_finsetSum _ fun n _ ↦ hint_n n]
  have hcross : ∀ (n : Fin N) (v v' : Fin V), v ≠ v' →
      ∫ ω, (C v (d v) n ω * conj (C v' (d v') n ω)).re ∂μ = 0 := by
    intro n v v' hvv'
    have hre : ∫ ω, (C v (d v) n ω * conj (C v' (d v') n ω)).re ∂μ =
        (∫ ω, C v (d v) n ω * conj (C v' (d v') n ω) ∂μ).re :=
      Complex.reCLM.integral_comp_comm (hint_prod v v' n)
    rw [hre]
    have hind : IndepFun (C v (d v) n) (fun ω ↦ conj (C v' (d v') n ω)) μ :=
      (hindep v v' n hvv').comp measurable_id Complex.continuous_conj.measurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ conj (C v' (d v') n ω)) μ :=
      Complex.continuous_conj.comp_aestronglyMeasurable (hmeas v' n)
    rw [hind.integral_fun_mul_eq_mul_integral (hmeas v n) hm2, hmean v n, zero_mul]
    simp
  have hterm : ∀ n : Fin N,
      ∫ ω, ‖nosSuperposition (fun v idx k ↦ C v idx k ω) d n‖ ^ 2 ∂μ =
      ∑ v : Fin V, ∫ ω, ‖C v (d v) n ω‖ ^ 2 ∂μ := by
    intro n
    simp_rw [hexpand n]
    rw [integral_finsetSum _ fun v _ ↦
      integrable_finsetSum _ fun v' _ ↦ hint_re v v' n]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_finsetSum _ fun v' _ ↦ hint_re v v' n]
    rw [Finset.sum_eq_single v]
    · simp_rw [← norm_sq_eq_re_mul_conj]
    · intro v' _ hne
      exact hcross n v v' hne.symm
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hlayer : ∀ v : Fin V, (∑ n : Fin N, ∫ ω, ‖C v (d v) n ω‖ ^ 2 ∂μ) = (N : ℝ) / (V : ℝ) := by
    intro v
    rw [← integral_finsetSum _ fun n _ ↦ hint_sq v n, henergy v]
  simp_rw [hlayer]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hV)
  field_simp [hVne]

/-! ### Per-subcarrier SIMO MMSE equalizer and MSE optimality -/

/-- Per-subcarrier SIMO MMSE equalizer weight vector
$\bm{w}^* = (\bm{h}^\dagger \bm{h} + \sigma_d^2)^{-1} \bm{h} \in \mathbb{C}^{N_r}$. -/
noncomputable def subcarrierMmseWeight {N_r : ℕ} (h : Fin N_r → ℂ) (σ_d : ℝ) : Fin N_r → ℂ :=
  fun r ↦ (((∑ k : Fin N_r, ‖h k‖ ^ 2) + σ_d ^ 2 : ℝ) : ℂ)⁻¹ * h r

theorem subcarrierMmseWeight_def {N_r : ℕ} (h : Fin N_r → ℂ) (σ_d : ℝ) :
    subcarrierMmseWeight h σ_d =
      fun r ↦ (((∑ k : Fin N_r, ‖h k‖ ^ 2) + σ_d ^ 2 : ℝ) : ℂ)⁻¹ * h r := by rfl

/-- Per-subcarrier SIMO MMSE equalizer output
$\tilde{x}_n = (\bm{h}_n^\dagger \bm{h}_n + \sigma_d^2)^{-1} \bm{h}_n^\dagger \bm{y}_n$. -/
noncomputable def subcarrierMmseEqualizer {N_r : ℕ}
    (h y : Fin N_r → ℂ) (σ_d : ℝ) : ℂ :=
  ∑ r : Fin N_r, conj (subcarrierMmseWeight h σ_d r) * y r

theorem subcarrierMmseEqualizer_def {N_r : ℕ} (h y : Fin N_r → ℂ) (σ_d : ℝ) :
    subcarrierMmseEqualizer h y σ_d =
      ∑ r : Fin N_r, conj (subcarrierMmseWeight h σ_d r) * y r := by rfl

/-- Explicit closed form of the per-subcarrier MMSE equalizer matching Eq. `eq:MMSE_EQU`. -/
theorem subcarrierMmseEqualizer_eq {N_r : ℕ} (h y : Fin N_r → ℂ) (σ_d : ℝ) :
    subcarrierMmseEqualizer h y σ_d =
      (((∑ k : Fin N_r, ‖h k‖ ^ 2) + σ_d ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ r : Fin N_r, conj (h r) * y r := by
  rw [subcarrierMmseEqualizer_def, subcarrierMmseWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_inv₀, Complex.conj_ofReal, mul_assoc]

/-- Quadratic MSE objective $|\bm{w}^\dagger \bm{h} - 1|^2 + \sigma_d^2 \|\bm{w}\|_2^2$ of any
linear equalizer $\bm{w} \in \mathbb{C}^{N_r}$ on a unit-variance scalar symbol in SIMO AWGN with
noise variance $\sigma_d^2$. -/
noncomputable def linearEqualizerMse {N_r : ℕ}
    (h w : Fin N_r → ℂ) (σ_d : ℝ) : ℝ :=
  ‖(∑ r : Fin N_r, conj (w r) * h r) - 1‖ ^ 2 + σ_d ^ 2 * ∑ r : Fin N_r, ‖w r‖ ^ 2

theorem linearEqualizerMse_def {N_r : ℕ} (h w : Fin N_r → ℂ) (σ_d : ℝ) :
    linearEqualizerMse h w σ_d =
      ‖(∑ r : Fin N_r, conj (w r) * h r) - 1‖ ^ 2 + σ_d ^ 2 * ∑ r : Fin N_r, ‖w r‖ ^ 2 := by rfl

/-- Exact excess-MSE decomposition showing that the per-subcarrier MMSE equalizer weight
$\bm{w}^* = (\|\bm{h}\|_2^2 + \sigma_d^2)^{-1} \bm{h}$ achieves the global minimum MSE
$\sigma_d^2 / (\|\bm{h}\|_2^2 + \sigma_d^2)$. -/
theorem linearEqualizerMse_eq_min_add_excess {N_r : ℕ}
    (h w : Fin N_r → ℂ) {σ_d : ℝ} (hσ : 0 < σ_d) :
    let d := (∑ k : Fin N_r, ‖h k‖ ^ 2) + σ_d ^ 2
    let δ := fun r ↦ w r - subcarrierMmseWeight h σ_d r
    linearEqualizerMse h w σ_d =
      σ_d ^ 2 / d + σ_d ^ 2 * (∑ r : Fin N_r, ‖δ r‖ ^ 2) +
        ‖∑ r : Fin N_r, conj (δ r) * h r‖ ^ 2 := by
  intro d δ
  have hnorm_h_nonneg : 0 ≤ ∑ k : Fin N_r, ‖h k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd_pos : 0 < d := by
    dsimp only [d]
    positivity
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hwstar : ∀ r, w r = δ r + ((d : ℂ)⁻¹ * h r) := by
    intro r
    simp [δ, subcarrierMmseWeight_def, d]
  have hinner_h : ∑ r : Fin N_r, conj (h r) * h r = ((∑ k : Fin N_r, ‖h k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hterm1 : (∑ r : Fin N_r, conj (w r) * h r) - 1 =
      (∑ r : Fin N_r, conj (δ r) * h r) - ((σ_d ^ 2 / d : ℝ) : ℂ) := by
    have hsplit : ∑ r : Fin N_r, conj (w r) * h r =
        (∑ r : Fin N_r, conj (δ r) * h r) +
          (d : ℂ)⁻¹ * ∑ r : Fin N_r, conj (h r) * h r := by
      calc ∑ r : Fin N_r, conj (w r) * h r
          = ∑ r : Fin N_r, (conj (δ r) * h r + (d : ℂ)⁻¹ * (conj (h r) * h r)) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hwstar r, map_add, map_mul, map_inv₀, Complex.conj_ofReal]
              ring
        _ = (∑ r : Fin N_r, conj (δ r) * h r) +
              (d : ℂ)⁻¹ * ∑ r : Fin N_r, conj (h r) * h r := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, hinner_h]
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
    have hsub : (d : ℂ)⁻¹ * ((∑ k : Fin N_r, ‖h k‖ ^ 2 : ℝ) : ℂ) - 1 =
        -((σ_d ^ 2 / d : ℝ) : ℂ) := by
      have hd_eq : ((∑ k : Fin N_r, ‖h k‖ ^ 2 : ℝ) : ℂ) = (d : ℂ) - ((σ_d ^ 2 : ℝ) : ℂ) := by
        dsimp only [d]
        push_cast
        ring
      rw [hd_eq]
      push_cast
      field_simp [hdC]
      ring
    calc (∑ r : Fin N_r, conj (δ r) * h r) +
            (d : ℂ)⁻¹ * ((∑ k : Fin N_r, ‖h k‖ ^ 2 : ℝ) : ℂ) - 1
        = (∑ r : Fin N_r, conj (δ r) * h r) +
            ((d : ℂ)⁻¹ * ((∑ k : Fin N_r, ‖h k‖ ^ 2 : ℝ) : ℂ) - 1) := by ring
      _ = (∑ r : Fin N_r, conj (δ r) * h r) - ((σ_d ^ 2 / d : ℝ) : ℂ) := by
            rw [hsub]; ring
  have hnorm_sub : ∀ (z : ℂ) (c : ℝ),
      ‖z - (c : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * c * z.re + c ^ 2 := by
    intro z c
    rw [norm_sq_eq_re_mul_conj, map_sub, Complex.conj_ofReal]
    have hexp : (z - (c : ℂ)) * (conj z - (c : ℂ)) =
        z * conj z - (c : ℂ) * (z + conj z) + ((c ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp, Complex.add_re, Complex.sub_re, ← norm_sq_eq_re_mul_conj,
      Complex.ofReal_re, Complex.add_conj]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hnorm_w : ∑ r : Fin N_r, ‖w r‖ ^ 2 =
      (∑ r : Fin N_r, ‖δ r‖ ^ 2) +
        (2 / d) * (∑ r : Fin N_r, conj (δ r) * h r).re +
        (∑ k : Fin N_r, ‖h k‖ ^ 2) / d ^ 2 := by
    have hpt : ∀ r : Fin N_r,
        ‖w r‖ ^ 2 = ‖δ r‖ ^ 2 + (2 / d) * (conj (δ r) * h r).re + ‖h r‖ ^ 2 / d ^ 2 := by
      intro r
      rw [hwstar r, norm_sq_eq_re_mul_conj, map_add, map_mul, map_inv₀, Complex.conj_ofReal]
      have hexp : (δ r + (d : ℂ)⁻¹ * h r) * (conj (δ r) + (d : ℂ)⁻¹ * conj (h r)) =
          δ r * conj (δ r) + (d : ℂ)⁻¹ * (δ r * conj (h r) + conj (δ r) * h r) +
            ((d ^ 2 : ℝ) : ℂ)⁻¹ * (h r * conj (h r)) := by
        push_cast
        ring
      rw [hexp, Complex.add_re, Complex.add_re, ← norm_sq_eq_re_mul_conj]
      have hconj_sum : (δ r * conj (h r) + conj (δ r) * h r).re =
          2 * (conj (δ r) * h r).re := by
        have h1 : conj (conj (δ r) * h r) = δ r * conj (h r) := by
          simp [mul_comm]
        rw [← h1, Complex.add_re, Complex.conj_re]
        ring
      have hinv_re : ((d : ℂ)⁻¹ * (δ r * conj (h r) + conj (δ r) * h r)).re =
          d⁻¹ * (δ r * conj (h r) + conj (δ r) * h r).re := by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have hinv2_re : (((d ^ 2 : ℝ) : ℂ)⁻¹ * (h r * conj (h r))).re =
          (d ^ 2)⁻¹ * ‖h r‖ ^ 2 := by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, ← norm_sq_eq_re_mul_conj]
      rw [hinv_re, hconj_sum, hinv2_re]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_div]
  rw [linearEqualizerMse_def, hterm1, hnorm_sub, hnorm_w]
  have hsum_d : (∑ k : Fin N_r, ‖h k‖ ^ 2) = d - σ_d ^ 2 := by
    dsimp only [d]
    ring
  rw [hsum_d]
  field_simp [hd_ne]
  ring

/-- The per-subcarrier SIMO MMSE equalizer achieves the minimum linear estimation MSE among all
weight vectors $\bm{w} \in \mathbb{C}^{N_r}$. -/
theorem subcarrierMmseEqualizer_minimizes_mse {N_r : ℕ}
    (h w : Fin N_r → ℂ) {σ_d : ℝ} (hσ : 0 < σ_d) :
    linearEqualizerMse h (subcarrierMmseWeight h σ_d) σ_d ≤
      linearEqualizerMse h w σ_d := by
  have h1 := linearEqualizerMse_eq_min_add_excess h (subcarrierMmseWeight h σ_d) hσ
  have h2 := linearEqualizerMse_eq_min_add_excess h w hσ
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, add_zero, map_zero, zero_mul] at h1
  rw [h1, h2]
  have hex1 : 0 ≤ σ_d ^ 2 * ∑ r : Fin N_r, ‖w r - subcarrierMmseWeight h σ_d r‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hex2 : 0 ≤ ‖∑ r : Fin N_r, conj (w r - subcarrierMmseWeight h σ_d r) * h r‖ ^ 2 :=
    sq_nonneg _
  linarith

/-! ### Sensing loss and weighted communication-sensing trade-off loss -/

/-- Constant-amplitude sensing loss $\mathcal{L}_s(\bm{x}) = \sum_{i=1}^N (|x[i]|^2 - 1)^2$. -/
noncomputable def sensingLoss {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N, (‖x i‖ ^ 2 - 1) ^ 2

theorem sensingLoss_def {N : ℕ} (x : Fin N → ℂ) :
    sensingLoss x = ∑ i : Fin N, (‖x i‖ ^ 2 - 1) ^ 2 := by rfl

/-- The sensing loss is non-negative. -/
theorem sensingLoss_nonneg {N : ℕ} (x : Fin N → ℂ) : 0 ≤ sensingLoss x := by
  rw [sensingLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The sensing loss vanishes if and only if $\bm{x}$ has constant unit amplitude across all
subcarriers. -/
theorem sensingLoss_eq_zero_iff {N : ℕ} (x : Fin N → ℂ) :
    sensingLoss x = 0 ↔ ∀ i : Fin N, ‖x i‖ = 1 := by
  rw [sensingLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hsq : ‖x i‖ ^ 2 = 1 := by nlinarith
    have hnn : 0 ≤ ‖x i‖ := norm_nonneg _
    nlinarith
  · intro h i _
    rw [h i]
    norm_num

/-- Cross-entropy classification loss
$\mathcal{L}_c = -\sum_{v=1}^V \sum_{d=1}^D o_v[d] \log(p_v[d])$ for one-hot targets $o_v$ and
predicted probabilities $p_v$ (Eq. `eq:classify_loss`, `main.tex:703`). -/
noncomputable def crossEntropyLoss {V D : ℕ} (o p : Fin V → Fin D → ℝ) : ℝ :=
  -∑ v : Fin V, ∑ d : Fin D, o v d * Real.log (p v d)

theorem crossEntropyLoss_def {V D : ℕ} (o p : Fin V → Fin D → ℝ) :
    crossEntropyLoss o p = -∑ v : Fin V, ∑ d : Fin D, o v d * Real.log (p v d) := by rfl

/-- Cross-entropy loss is non-negative whenever target weights are non-negative and predicted
probabilities lie in $(0, 1]$. -/
theorem crossEntropyLoss_nonneg {V D : ℕ} (o p : Fin V → Fin D → ℝ)
    (ho : ∀ v d, 0 ≤ o v d) (hp_pos : ∀ v d, 0 < p v d) (hp_le : ∀ v d, p v d ≤ 1) :
    0 ≤ crossEntropyLoss o p := by
  rw [crossEntropyLoss_def, neg_nonneg]
  refine Finset.sum_nonpos fun v _ ↦ Finset.sum_nonpos fun d _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (ho v d)
    (Real.log_nonpos (le_of_lt (hp_pos v d)) (hp_le v d))

/-- Weighted overall loss $\mathcal{L} = \mathcal{L}_c + \lambda \mathcal{L}_s$ balancing
communication cross-entropy loss and sensing constant-amplitude loss. -/
noncomputable def weightedLoss {N : ℕ} (L_c lam : ℝ) (x : Fin N → ℂ) : ℝ :=
  L_c + lam * sensingLoss x

theorem weightedLoss_def {N : ℕ} (L_c lam : ℝ) (x : Fin N → ℂ) :
    weightedLoss L_c lam x = L_c + lam * sensingLoss x := by rfl

/-- The weighted overall loss is monotone non-decreasing in the trade-off weight $\lambda$. -/
theorem weightedLoss_mono_lambda {N : ℕ} (L_c : ℝ) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (x : Fin N → ℂ) :
    weightedLoss L_c lam₁ x ≤ weightedLoss L_c lam₂ x := by
  rw [weightedLoss_def, weightedLoss_def]
  have hnn := sensingLoss_nonneg x
  nlinarith

/-! ### Channel-updated codebook, MAP-to-L2 equivalence, and recursive $K$-best score -/

/-- Channel-updated intermediate codebook
$\widetilde{\bm{\mathcal{C}}}_{v,\bm{H}}[d, r, n] = H[r, n] \cdot \bm{\mathcal{C}}_v[d, n]$. -/
def updateCodebook {V D N_r N : ℕ}
    (C : Fin V → Fin D → Fin N → ℂ) (H : Fin N_r → Fin N → ℂ) :
    Fin V → Fin D → Fin N_r → Fin N → ℂ :=
  fun v d r n ↦ H r n * C v d n

theorem updateCodebook_def {V D N_r N : ℕ}
    (C : Fin V → Fin D → Fin N → ℂ) (H : Fin N_r → Fin N → ℂ) :
    updateCodebook C H = fun v d r n ↦ H r n * C v d n := by rfl

@[simp]
theorem updateCodebook_apply {V D N_r N : ℕ}
    (C : Fin V → Fin D → Fin N → ℂ) (H : Fin N_r → Fin N → ℂ)
    (v : Fin V) (d : Fin D) (r : Fin N_r) (n : Fin N) :
    updateCodebook C H v d r n = H r n * C v d n := by rfl

/-- Vectorized channel-updated codebook
$\bm{\mathcal{C}}_{v,\bm{H}}[d] \in \mathbb{C}^{N_r \times N}$ represented as a Euclidean vector
in `EuclideanSpace ℂ (Fin N_r × Fin N)`. -/
def updateCodebookVec {V D N_r N : ℕ}
    (C : Fin V → Fin D → Fin N → ℂ) (H : Fin N_r → Fin N → ℂ)
    (v : Fin V) (d : Fin D) : EuclideanSpace ℂ (Fin N_r × Fin N) :=
  WithLp.toLp 2 fun rn ↦ updateCodebook C H v d rn.1 rn.2

theorem updateCodebookVec_def {V D N_r N : ℕ}
    (C : Fin V → Fin D → Fin N → ℂ) (H : Fin N_r → Fin N → ℂ)
    (v : Fin V) (d : Fin D) :
    updateCodebookVec C H v d =
      WithLp.toLp 2 fun rn ↦ updateCodebook C H v d rn.1 rn.2 := by rfl

@[simp]
theorem updateCodebookVec_apply {V D N_r N : ℕ}
    (C : Fin V → Fin D → Fin N → ℂ) (H : Fin N_r → Fin N → ℂ)
    (v : Fin V) (d : Fin D) (rn : Fin N_r × Fin N) :
    updateCodebookVec C H v d rn = H rn.1 rn.2 * C v d rn.2 := by rfl

/-- Unnormalized Gaussian MAP posterior weight
$\exp(-\frac{1}{2\sigma_d^2} \|\bm{y} - \sum_v \bm{\mathcal{C}}_{v,\bm{H}}[d_v]\|_2^2)$. -/
noncomputable def mapPosteriorWeight {ι : Type*} [Fintype ι] {V : ℕ}
    (σ_d : ℝ) (y : EuclideanSpace ℂ ι) (c : Fin V → EuclideanSpace ℂ ι) : ℝ :=
  Real.exp (-(1 / (2 * σ_d ^ 2)) * ‖y - ∑ v : Fin V, c v‖ ^ 2)

theorem mapPosteriorWeight_def {ι : Type*} [Fintype ι] {V : ℕ}
    (σ_d : ℝ) (y : EuclideanSpace ℂ ι) (c : Fin V → EuclideanSpace ℂ ι) :
    mapPosteriorWeight σ_d y c =
      Real.exp (-(1 / (2 * σ_d ^ 2)) * ‖y - ∑ v : Fin V, c v‖ ^ 2) := by rfl

/-- Maximizing the Gaussian MAP posterior weight is equivalent to minimizing the squared
Euclidean distance $\|\bm{y} - \sum_{v=1}^V \bm{\mathcal{C}}_{v,\bm{H}}[d_v]\|_2^2$ for any
$\sigma_d > 0$. -/
theorem map_posterior_le_iff_l2_ge {ι : Type*} [Fintype ι] {V : ℕ}
    {σ_d : ℝ} (hσ : 0 < σ_d) (y : EuclideanSpace ℂ ι)
    (c₁ c₂ : Fin V → EuclideanSpace ℂ ι) :
    mapPosteriorWeight σ_d y c₁ ≤ mapPosteriorWeight σ_d y c₂ ↔
      ‖y - ∑ v : Fin V, c₂ v‖ ^ 2 ≤ ‖y - ∑ v : Fin V, c₁ v‖ ^ 2 := by
  rw [mapPosteriorWeight_def, mapPosteriorWeight_def, Real.exp_le_exp]
  have hpos : 0 < 1 / (2 * σ_d ^ 2) := by positivity
  constructor <;> intro h <;> nlinarith

/-- Cumulative codeword vector $\bm{u}^{(l)} = \sum_{i < l} \bm{c}_i$ after $l$ decoding layers. -/
def kBestCumulative {ι : Type*} (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    EuclideanSpace ℂ ι :=
  ∑ i ∈ Finset.range l, c i

theorem kBestCumulative_def {ι : Type*} (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    kBestCumulative c l = ∑ i ∈ Finset.range l, c i := by rfl

@[simp]
theorem kBestCumulative_zero {ι : Type*} (c : ℕ → EuclideanSpace ℂ ι) :
    kBestCumulative c 0 = 0 := by
  simp [kBestCumulative_def]

theorem kBestCumulative_succ {ι : Type*} (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    kBestCumulative c (l + 1) = kBestCumulative c l + c l := by
  simp [kBestCumulative_def, Finset.sum_range_succ]

/-- Exact $K$-best $L^2$ score metric $s^{(l)} = \|\bm{y} - \bm{u}^{(l)}\|_2^2$. -/
noncomputable def kBestScoreMetric {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) : ℝ :=
  ‖y - kBestCumulative c l‖ ^ 2

theorem kBestScoreMetric_def {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    kBestScoreMetric y c l = ‖y - kBestCumulative c l‖ ^ 2 := by rfl

/-- Exact one-step recurrence for the $K$-best score metric (`eq:recursive`, `main.tex:769-773`,
and Algorithm 2 line 620):
$s^{(l+1)} = s^{(l)} + \|\bm{c}_l\|_2^2 + 2\Re(\langle \bm{c}_l, \bm{u}^{(l)} \rangle -
\langle \bm{c}_l, \bm{y} \rangle)$. -/
theorem kBestScoreMetric_succ {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    kBestScoreMetric y c (l + 1) =
      kBestScoreMetric y c l + ‖c l‖ ^ 2 +
        2 * (inner ℂ (c l) (kBestCumulative c l) - inner ℂ (c l) y).re := by
  rw [kBestScoreMetric_def, kBestScoreMetric_def, kBestCumulative_succ]
  have hsub : y - (kBestCumulative c l + c l) = (y - kBestCumulative c l) - c l := by abel
  rw [hsub, norm_sub_sq (𝕜 := ℂ)]
  have hre : RCLike.re (inner ℂ (y - kBestCumulative c l) (c l)) =
      (inner ℂ (c l) y - inner ℂ (c l) (kBestCumulative c l)).re := by
    rw [inner_re_symm, inner_sub_right]
    rfl
  rw [hre, Complex.sub_re, Complex.sub_re]
  ring

/-- Recursive $K$-best score computed from an arbitrary initial score $s_0$ by applying the
one-step update of Eq. `eq:recursive` / Algorithm 2. -/
noncomputable def kBestRecursiveScore {ι : Type*} [Fintype ι]
    (s₀ : ℝ) (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) : ℕ → ℝ
  | 0 => s₀
  | l + 1 =>
      kBestRecursiveScore s₀ y c l + ‖c l‖ ^ 2 +
        2 * (inner ℂ (c l) (kBestCumulative c l) - inner ℂ (c l) y).re

theorem kBestRecursiveScore_zero {ι : Type*} [Fintype ι]
    (s₀ : ℝ) (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) :
    kBestRecursiveScore s₀ y c 0 = s₀ := by rfl

theorem kBestRecursiveScore_succ {ι : Type*} [Fintype ι]
    (s₀ : ℝ) (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    kBestRecursiveScore s₀ y c (l + 1) =
      kBestRecursiveScore s₀ y c l + ‖c l‖ ^ 2 +
        2 * (inner ℂ (c l) (kBestCumulative c l) - inner ℂ (c l) y).re := by rfl

/-- Closed form of the recursive $K$-best score after $l$ layers for any initial value $s_0$:
$s_{\mathrm{rec}}(s_0, l) = s_0 + \|\bm{y} - \bm{u}^{(l)}\|_2^2 - \|\bm{y}\|_2^2$. -/
theorem kBestRecursiveScore_eq {ι : Type*} [Fintype ι]
    (s₀ : ℝ) (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    kBestRecursiveScore s₀ y c l = s₀ + kBestScoreMetric y c l - ‖y‖ ^ 2 := by
  induction l with
  | zero =>
      simp [kBestRecursiveScore_zero, kBestScoreMetric_def]
  | succ l ih =>
      rw [kBestRecursiveScore_succ, ih, kBestScoreMetric_succ]
      ring

/-- With initialization $s^{(0)} = 0$ (Algorithm 2 line 607 and Section IV.B line 776), the
recursive score at layer $l$ equals $\|\bm{y} - \bm{u}^{(l)}\|_2^2 - \|\bm{y}\|_2^2$. -/
theorem kBestRecursiveScore_zero_eq {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    kBestRecursiveScore 0 y c l = kBestScoreMetric y c l - ‖y‖ ^ 2 := by
  rw [kBestRecursiveScore_eq, zero_add]

/-- Initializing at $s^{(0)} = \|\bm{y}\|_2^2$ makes the recursive score identically equal to the
exact squared $L^2$ distance $\|\bm{y} - \bm{u}^{(l)}\|_2^2$. -/
theorem kBestRecursiveScore_norm_sq_eq {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℂ ι) (c : ℕ → EuclideanSpace ℂ ι) (l : ℕ) :
    kBestRecursiveScore (‖y‖ ^ 2) y c l = kBestScoreMetric y c l := by
  rw [kBestRecursiveScore_eq]
  ring

/-- Because the shift $-\|\bm{y}\|_2^2$ is candidate-independent, comparing zero-initialized
recursive scores is equivalent to comparing squared $L^2$ distances. -/
theorem kBestRecursiveScore_zero_le_iff {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℂ ι) (c₁ c₂ : ℕ → EuclideanSpace ℂ ι) (V : ℕ) :
    kBestRecursiveScore 0 y c₁ V ≤ kBestRecursiveScore 0 y c₂ V ↔
      kBestScoreMetric y c₁ V ≤ kBestScoreMetric y c₂ V := by
  rw [kBestRecursiveScore_zero_eq, kBestRecursiveScore_zero_eq]
  constructor <;> intro h <;> linarith

/-- Counterexample for the literal equality claim in Section IV.B (`main.tex:774-776`): for any
nonzero received vector $\bm{y} \neq 0$, initializing the recursive score at $s^{(0)} = 0$ does
not yield $s^{(V)} = \|\bm{y} - \bm{u}^{(V)}\|_2^2$, because it differs by $-\|\bm{y}\|_2^2$. -/
theorem kBestRecursiveScore_zero_ne_l2_counterexample :
    ∃ (y : EuclideanSpace ℂ (Fin 1)) (c : ℕ → EuclideanSpace ℂ (Fin 1)),
      y ≠ 0 ∧ kBestRecursiveScore 0 y c 1 ≠ kBestScoreMetric y c 1 := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ)), fun _ ↦ 0, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) h
    simp at h0
  · rw [kBestRecursiveScore_zero_eq]
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    linarith

end Papers.arxiv_2411_05531

end
