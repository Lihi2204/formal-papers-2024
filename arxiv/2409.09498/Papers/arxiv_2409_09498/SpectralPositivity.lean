module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.CausalLinearProcess

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration

/-!
# Spectral Positivity for Long-Memory Linear Processes

This module formalizes Lemma 2(i) (`\label{lem1}`) of Ould-Haye and Philippe,
*Asymptotics for irregularly observed long memory processes* (`arXiv:2409.09498`):
for a causal long-memory linear process
$X_t = \sum_{i=0}^\infty a_i \varepsilon_{t-i}$ ($a_i \sim C_d i^{d-1}$, $0 < d < 1/2$,
$C_d > 0$, $\sigma^2 > 0$) observed at i.i.d. positive integer renewal times
$T_k = \sum_{i=0}^{k-1} \tau_i$ ($\tau_i \ge 1$), there exists $m \ge 1$ such that
$\sigma_X(h) > 0$ for all $|h| \ge m - 1$ and $\sum_{j=-m}^m \sigma_Y(j) > 0$. The summable
branch is proved via the $L^2(\mathbb{T})$ Fourier representation of $\sigma_X$ and Fatou's
lemma applied to the renewal Fejér kernel. Lemma 2(ii) is proved in
`Papers.arxiv-2409.09498.RenewalWeightNegligibility`.

## Main declarations

* `Papers.«arxiv-2409.09498».lemma2_part_i`

## Source correspondence

Corresponds to `subsampling.tex` (up to `\end{document}`):

* Lemma 2(i) (`\label{lem1}`): `lemma2_part_i`.

## Formalization notes

The statement of Lemma 2 (`\label{lem1}`) part (i) is true as stated and proved unconditionally
below. Note that in the source proof of Lemma 2 part (i) (`subsampling.tex`, lines 963 and
969–970), the Fejér weight is written `1 - j/m` instead of `1 - |j|/m`, and Case 1 claims that
`\sum_{h \in \mathbb{Z}} \sigma_Y(h) = 0` together with `\sigma_Y(h) > 0` for large `h`
contradicts nonnegativity of the Fejér variance sum; that implication fails for general stationary
processes (e.g., spectral density `(1 - \cos \theta)(1 - \frac{1}{2}\sum_{k=1}^\infty k^{-2}
\cos(k\theta))`), so our formal proof instead establishes `\sum_{h \in \mathbb{Z}} \sigma_Y(h) > 0`
directly from the linear-process spectral representation and renewal characteristic function.
-/

@[expose] public section

open AddCircle Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Function NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2409_09498

section Lemma2

private lemma sum_Icc_symm {M : Type*} [AddCommMonoid M] (f : ℤ → M) : ∀ m : ℕ,
    ∑ j ∈ Finset.Icc (-(m : ℤ)) m, f j =
      f 0 + ∑ k ∈ Finset.Ico 1 (m + 1), (f k + f (-k))
  | 0 => by simp
  | m + 1 => by
    have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : (-((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) m := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert h1, Finset.sum_insert h2, sum_Icc_symm f m,
      show m + 1 + 1 = (m + 1) + 1 from rfl, Finset.sum_Ico_succ_top (Nat.succ_pos m)]
    ac_rfl

private lemma isLongMemoryFilter_tsum_sq_pos {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) : 0 < ∑' i : ℕ, (a i) ^ 2 := by
  obtain ⟨I₀, _, hpos⟩ := ha.eventually_pos
  exact ha.summable_sq.tsum_pos (fun _ ↦ sq_nonneg _) I₀ (sq_pos_of_pos (hpos I₀ le_rfl))

private lemma sampledLinearAutocov_pos_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {σSq : ℝ} (hσ : 0 ≤ σSq) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_meas : ∀ i, Measurable (τ i)) {m₀ : ℕ}
    (hpos : ∀ h : ℤ, (m₀ : ℤ) - 1 ≤ h.natAbs → 0 < linearAutocov a σSq h)
    {h : ℤ} (hh : (m₀ : ℤ) - 1 ≤ h.natAbs) :
    0 < sampledLinearAutocov P a σSq τ h := by
  rw [sampledLinearAutocov_apply]
  let f : Ω → ℝ := fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h.natAbs ω : ℤ)
  have hf_pos : ∀ ω, 0 < f ω := fun ω ↦ by
    refine hpos _ ?_
    have := le_linearRenewalTime_of_pos hτ_pos h.natAbs ω
    rw [Int.natAbs_natCast]; omega
  have hf_meas : Measurable f := (Measurable.of_discrete (α := ℕ) (β := ℝ) (f := fun m : ℕ ↦
    linearAutocov a σSq (m : ℤ))).comp (Finset.measurable_sum _ fun i _ ↦ hτ_meas i)
  have hf_int : Integrable f P := Integrable.of_bound hf_meas.aestronglyMeasurable
    (linearAutocov a σSq 0) (ae_of_all _ fun _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_linearAutocov_le ha hσ _)
  have hsupp : Function.support f = Set.univ := Set.eq_univ_of_forall fun ω ↦ (hf_pos ω).ne'
  exact (integral_pos_iff_support_of_nonneg (fun ω ↦ (hf_pos ω).le) hf_int).mpr (by
    rw [hsupp, measure_univ]; exact one_pos)

private lemma haarAddCircle_singleton_zero (x : AddCircle (1 : ℝ)) :
    (haarAddCircle (T := 1)) {x} = 0 :=
  measure_singleton x

private lemma haarAddCircle_fourier_eq_one_zero {k : ℤ} (hk : k ≠ 0) :
    (haarAddCircle (T := 1)) {x : AddCircle (1 : ℝ) | fourier (T := 1) k x = 1} = 0 := by
  let S : Set (AddCircle (1 : ℝ)) :=
    Set.range fun r : Fin k.natAbs ↦ (((r : ℕ) : ℝ) / (k.natAbs : ℝ) : AddCircle (1 : ℝ))
  have hsub : {x : AddCircle (1 : ℝ) | fourier (T := 1) k x = 1} ⊆ S := by
    intro x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [Set.mem_ofPred_eq, fourier_coe_apply, Complex.ofReal_one, div_one,
      Complex.exp_eq_one_iff] at hx
    obtain ⟨m, hm⟩ := hx
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : (k : ℂ) * (t : ℂ) = (m : ℂ) := mul_left_cancel₀ h2pi (by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (t : ℂ))
          = 2 * Real.pi * Complex.I * k * t := by ring
        _ = m * (2 * Real.pi * Complex.I) := hm
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by ring)
    have hreal : (k : ℝ) * t = m := by exact_mod_cast hmul
    have hk_nat_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (k.natAbs : ℝ) * t = n := by
      rcases le_or_gt 0 k with hpos | hneg
      · refine ⟨m, ?_⟩
        have hk_eq : (k.natAbs : ℝ) = (k : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hpos]
        rwa [hk_eq]
      · refine ⟨-m, ?_⟩
        have hk_eq : (k.natAbs : ℝ) = -(k : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
        rw [hk_eq, neg_mul, hreal, Int.cast_neg]
    let r : ℤ := n % (k.natAbs : ℤ)
    let q : ℤ := n / (k.natAbs : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg n (by exact_mod_cast hk_nat_pos.ne')
    have hr_lt : r < k.natAbs := Int.emod_lt_of_pos n (by exact_mod_cast hk_nat_pos)
    refine ⟨⟨r.toNat, by omega⟩, ?_⟩
    have hqt : t = ((r.toNat : ℕ) : ℝ) / (k.natAbs : ℝ) + (q : ℝ) := by
      have hdiv_int : (k.natAbs : ℤ) * q + (r.toNat : ℤ) = n := by
        have h1 : (k.natAbs : ℤ) * q + r = n := Int.mul_ediv_add_emod n k.natAbs
        omega
      have hnk : (n : ℝ) = (k.natAbs : ℝ) * q + (r.toNat : ℕ) := by
        have hcast := congrArg (Int.cast : ℤ → ℝ) hdiv_int.symm
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hcast
      have hk0 : (k.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_nat_pos.ne'
      apply mul_left_cancel₀ hk0
      calc (k.natAbs : ℝ) * t = (n : ℝ) := hn
        _ = (k.natAbs : ℝ) * q + (r.toNat : ℕ) := hnk
        _ = (k.natAbs : ℝ) * (((r.toNat : ℕ) : ℝ) / (k.natAbs : ℝ) + (q : ℝ)) := by
          field_simp [hk0]; ring
    have hq_zero : ((q : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (QuotientAddGroup.eq_zero_iff (q : ℝ)).mpr ⟨q, by simp⟩
    rw [hqt, AddCircle.coe_add, hq_zero, add_zero]
  refine measure_mono_null hsub ?_
  rw [show S = ⋃ r : Fin k.natAbs, ({(((r : ℕ) : ℝ) / (k.natAbs : ℝ) : AddCircle (1 : ℝ))} :
      Set (AddCircle (1 : ℝ))) by ext y; simp [S]]
  exact measure_iUnion_null fun r ↦ haarAddCircle_singleton_zero _

private lemma tendsto_integral_norm_sq_mul_fourier
    (μ : Measure (AddCircle (1 : ℝ)))
    (A_N : ℕ → Lp ℂ 2 μ) (A : Lp ℂ 2 μ)
    (hlim_L2 : Tendsto A_N atTop (𝓝 A)) (h : ℤ) :
    Tendsto (fun N ↦ ∫ x, ((‖A_N N x‖ ^ 2 : ℝ) : ℂ) *
      fourier (T := 1) h x ∂μ) atTop
      (𝓝 (∫ x, ((‖A x‖ ^ 2 : ℝ) : ℂ) *
        fourier (T := 1) h x ∂μ)) := by
  have hL2_norm_eq : ∀ f : Lp ℂ 2 μ,
      ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := fun f ↦ by
    have H := congrArg RCLike.re (@MeasureTheory.L2.inner_def (AddCircle 1) ℂ ℂ _ _ _ _ _ f f)
    rw [← integral_re (L2.integrable_inner f f)] at H
    simp only [← norm_sq_eq_re_inner] at H
    exact H.symm
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK, hK_def⟩ : ∃ K : ℝ, 0 < K ∧ K = 2 * ‖A‖ + 1 := ⟨_, by positivity, rfl⟩
  obtain ⟨s, hs_pos, hs_def⟩ : ∃ s : ℝ, 0 < s ∧ s = ε / (2 * (K ^ 2 + 1)) := ⟨_, by positivity, rfl⟩
  have hmem_L2 : ∀ f : Lp ℂ 2 μ,
      Integrable (fun x ↦ ‖f x‖ ^ 2) μ := fun f ↦
    (Lp.memLp f).norm.integrable_sq
  have hrad_pos : 0 < √(ε / 4 / (2 * s)⁻¹) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hlim_L2).eventually
      (Iio_mem_nhds (lt_min hrad_pos one_pos)))
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hdiff_lt := hN₀ N hN
  simp only [dist_eq_norm] at hdiff_lt ⊢
  have hle_one : ‖A_N N - A‖ < 1 := hdiff_lt.trans_le (min_le_right _ _)
  have hN_sq : ‖A_N N‖ ^ 2 + ‖A‖ ^ 2 ≤ K ^ 2 := by
    have hAN : ‖A_N N‖ ≤ ‖A‖ + 1 := by
      have htri : ‖A_N N‖ ≤ ‖A_N N - A‖ + ‖A‖ := by
        simpa only [sub_add_cancel] using norm_add_le (A_N N - A) A
      linarith
    have h1 : ‖A_N N‖ ^ 2 ≤ (‖A‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAN 2
    have h0 : 0 ≤ ‖A‖ := norm_nonneg _
    rw [hK_def]; nlinarith [sq_nonneg ‖A‖]
  have hint1 : Integrable (fun x ↦ ((‖A_N N x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x) μ :=
    ((Complex.ofRealCLM.integrable_comp (hmem_L2 (A_N N))).bdd_mul (c := 1)
      (fourier (T := 1) h).continuous.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by simp)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hint2 : Integrable (fun x ↦ ((‖A x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x) μ :=
    ((Complex.ofRealCLM.integrable_comp (hmem_L2 A)).bdd_mul (c := 1)
      (fourier (T := 1) h).continuous.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by simp)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [← integral_sub hint1 hint2]
  have hintL : Integrable (fun x ↦ ‖(A_N N - A) x‖ * (‖A_N N x‖ + ‖A x‖)) μ :=
    (Lp.memLp (A_N N - A)).norm.integrable_mul
      ((Lp.memLp (A_N N)).norm.add (Lp.memLp A).norm)
  have hbd1 : ‖∫ x, (((‖A_N N x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x -
      ((‖A x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x) ∂μ‖ ≤
      ∫ x, ‖(A_N N - A) x‖ * (‖A_N N x‖ + ‖A x‖) ∂μ := by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hint1.sub hint2).norm hintL ?_)
    filter_upwards [Lp.coeFn_sub (A_N N) A] with x hx
    change ‖((‖A_N N x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x -
      ((‖A x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x‖ ≤
      ‖(A_N N - A) x‖ * (‖A_N N x‖ + ‖A x‖)
    rw [← sub_mul, norm_mul, show ‖fourier (T := 1) h x‖ = 1 by simp, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show ‖A_N N x‖ ^ 2 - ‖A x‖ ^ 2 = (‖A_N N x‖ - ‖A x‖) * (‖A_N N x‖ + ‖A x‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hx, Pi.sub_apply]; exact abs_norm_sub_norm_le _ _
  have hpt : ∀ x, ‖(A_N N - A) x‖ * (‖A_N N x‖ + ‖A x‖) ≤
      (2 * s)⁻¹ * ‖(A_N N - A) x‖ ^ 2 + s * (‖A_N N x‖ ^ 2 + ‖A x‖ ^ 2) := fun x ↦ by
    have hsq0 : 0 ≤ (2 * s)⁻¹ * (‖(A_N N - A) x‖ - s * (‖A_N N x‖ + ‖A x‖)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have h1 : ‖(A_N N - A) x‖ * (‖A_N N x‖ + ‖A x‖) ≤
        (2 * s)⁻¹ * ‖(A_N N - A) x‖ ^ 2 + (s / 2) * (‖A_N N x‖ + ‖A x‖) ^ 2 := by
      nlinarith [hsq0, mul_inv_cancel₀ (show (2 * s) ≠ 0 by positivity)]
    have h2 : (‖A_N N x‖ + ‖A x‖) ^ 2 ≤ 2 * (‖A_N N x‖ ^ 2 + ‖A x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖A_N N x‖ - ‖A x‖)]
    have h2' : (s / 2) * (‖A_N N x‖ + ‖A x‖) ^ 2 ≤ s * (‖A_N N x‖ ^ 2 + ‖A x‖ ^ 2) := by
      nlinarith [h2, hs_pos]
    linarith only [h1, h2']
  have hbd2 : ∫ x, ‖(A_N N - A) x‖ * (‖A_N N x‖ + ‖A x‖) ∂μ ≤
      (2 * s)⁻¹ * ‖A_N N - A‖ ^ 2 + s * (‖A_N N‖ ^ 2 + ‖A‖ ^ 2) := by
    have hint1' : Integrable (fun x ↦ (2 * s)⁻¹ * ‖(A_N N - A) x‖ ^ 2) μ :=
      (hmem_L2 (A_N N - A)).const_mul (2 * s)⁻¹
    have hint2' : Integrable (fun x ↦ s * (‖A_N N x‖ ^ 2 + ‖A x‖ ^ 2)) μ :=
      ((hmem_L2 (A_N N)).add (hmem_L2 A)).const_mul s
    refine (integral_mono hintL (hint1'.add hint2') hpt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hint1' hint2', integral_const_mul, integral_const_mul,
      integral_add (hmem_L2 (A_N N)) (hmem_L2 A),
      hL2_norm_eq, hL2_norm_eq, hL2_norm_eq]
  have hsq_lt : (2 * s)⁻¹ * ‖A_N N - A‖ ^ 2 < ε / 4 := by
    have hrt : ‖A_N N - A‖ < √(ε / 4 / (2 * s)⁻¹) := hdiff_lt.trans_le (min_le_left _ _)
    have hsq : ‖A_N N - A‖ ^ 2 < ε / 4 / (2 * s)⁻¹ := by
      rw [Real.lt_sqrt (norm_nonneg _)] at hrt; exact hrt
    rwa [lt_div_iff₀' (by positivity)] at hsq
  have hrem_le : s * (‖A_N N‖ ^ 2 + ‖A‖ ^ 2) ≤ ε / 2 := by
    calc s * (‖A_N N‖ ^ 2 + ‖A‖ ^ 2) ≤ s * K ^ 2 := mul_le_mul_of_nonneg_left hN_sq hs_pos.le
      _ ≤ (ε / (2 * (K ^ 2 + 1))) * (K ^ 2 + 1) := by rw [hs_def]; gcongr; linarith only [hK]
      _ = ε / 2 := by field_simp [show K ^ 2 + 1 ≠ 0 by positivity]
  calc ‖∫ x, (((‖A_N N x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x -
        ((‖A x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x) ∂μ‖
      ≤ ∫ x, ‖(A_N N - A) x‖ * (‖A_N N x‖ + ‖A x‖) ∂μ := hbd1
    _ ≤ (2 * s)⁻¹ * ‖A_N N - A‖ ^ 2 + s * (‖A_N N‖ ^ 2 + ‖A‖ ^ 2) := hbd2
    _ < ε / 4 + ε / 2 := add_lt_add_of_lt_of_le hsq_lt hrem_le
    _ < ε := by linarith only [hε]

private lemma spectral_linearAutocov_eq (a : ℕ → ℝ) (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) :
    ∃ A : Lp ℂ 2 (haarAddCircle (T := 1)),
      (∫ x, ‖A x‖ ^ 2 ∂(haarAddCircle (T := 1)) = ∑' i : ℕ, (a i) ^ 2) ∧
      (∀ h : ℤ, ((linearAutocov a 1 h : ℝ) : ℂ) =
        ∫ x, ((‖A x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x ∂(haarAddCircle (T := 1))) := by
  let c : ℤ → ℂ := fun k ↦ if 0 ≤ k then ((a k.toNat : ℝ) : ℂ) else 0
  have hc_neg : ∀ i : ℕ, c (-(i + 1 : ℤ)) = 0 := fun i ↦
    ite_eq_right (by omega : ¬ 0 ≤ -(i + 1 : ℤ))
  have hc_sum : Summable (fun k : ℤ ↦ ‖c k‖ ^ (2 : ℝ≥0∞).toReal) := by
    rw [ENNReal.toReal_ofNat, summable_int_iff_summable_nat_and_neg]
    refine ⟨ha.congr fun i ↦ by simp [c, Complex.norm_real, Real.norm_eq_abs, sq_abs], ?_⟩
    rw [← summable_nat_add_iff 1]
    exact summable_zero.congr fun i ↦ by
      have harg : (-(↑(i + 1) : ℤ)) = -(i + 1 : ℤ) := by push_cast; ring
      rw [harg, hc_neg]; simp
  let v : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨c, (memℓp_gen_iff (by norm_num)).mpr hc_sum⟩
  let A : Lp ℂ 2 (haarAddCircle (T := 1)) := (fourierBasis (T := 1)).repr.symm v
  have hL2_norm_eq : ∀ f : Lp ℂ 2 (haarAddCircle (T := 1)),
      ∫ x, ‖f x‖ ^ 2 ∂(haarAddCircle (T := 1)) = ‖f‖ ^ 2 := fun f ↦ by
    have H := congrArg RCLike.re (@MeasureTheory.L2.inner_def (AddCircle 1) ℂ ℂ _ _ _ _ _ f f)
    rw [← integral_re (L2.integrable_inner f f)] at H
    simp only [← norm_sq_eq_re_inner] at H
    exact H.symm
  refine ⟨A, ?_, fun h ↦ ?_⟩
  · have hnorm := (fourierBasis (T := 1)).repr.norm_map A
    have hv : (fourierBasis (T := 1)).repr A = v :=
      (fourierBasis (T := 1)).repr.apply_symm_apply v
    rw [hv] at hnorm
    have hv_norm : ‖v‖ ^ (2 : ℝ) = ∑' k : ℤ, ‖v k‖ ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat] using
        lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
    have htsum_nat : ∑' k : ℤ, ‖v k‖ ^ (2 : ℝ) = ∑' i : ℕ, ‖v (i : ℤ)‖ ^ (2 : ℝ) :=
      ((Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).tsum_eq fun k hk ↦ by
        simp only [Function.mem_support, ne_eq] at hk
        have hk0 : 0 ≤ k := by
          by_contra hneg
          have hvk : v k = 0 := ite_eq_right hneg
          exact hk (by simp [hvk])
        exact ⟨k.toNat, Int.toNat_of_nonneg hk0⟩).symm
    rw [hL2_norm_eq A, ← hnorm, ← Real.rpow_two, hv_norm, htsum_nat]
    exact tsum_congr fun n ↦ by
      simp [v, c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · let A_N : ℕ → Lp ℂ 2 (haarAddCircle (T := 1)) :=
      fun N ↦ ∑ i ∈ Finset.range N, ((a i : ℝ) : ℂ) • fourierBasis (T := 1) (i : ℤ)
    have hhas : HasSum (fun k : ℤ ↦ v k • fourierBasis (T := 1) k) A := by
      have hr := (fourierBasis (T := 1)).hasSum_repr A
      have hv : (fourierBasis (T := 1)).repr A = v :=
        (fourierBasis (T := 1)).repr.apply_symm_apply v
      simpa only [hv] using hr
    have hnat : HasSum (fun i : ℕ ↦ ((a i : ℝ) : ℂ) • fourierBasis (T := 1) (i : ℤ)) A := by
      have hpos := ((Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).hasSum_iff
        (f := fun k : ℤ ↦ v k • fourierBasis (T := 1) k) fun k hk ↦ by
        have hk_neg : ¬ 0 ≤ k := fun h0 ↦ hk ⟨k.toNat, Int.toNat_of_nonneg h0⟩
        have hvk : v k = 0 := ite_eq_right hk_neg
        simp [hvk]).mpr hhas
      simpa [Function.comp_def, v, c] using hpos
    have hlim_int := tendsto_integral_norm_sq_mul_fourier (haarAddCircle (T := 1))
      A_N A hnat.tendsto_sum_nat h
    have hfour_int : ∀ k : ℤ,
        ∫ x, fourier (T := 1) k x ∂(haarAddCircle (T := 1)) = if k = 0 then 1 else 0 := fun k ↦ by
      have h0 := congrFun (fourierCoeff_fourier (T := 1) (0 : ℤ)) (-k)
      have h1 : fourierCoeff (fourier (T := 1) (0 : ℤ)) (-k) =
          ∫ x, fourier (T := 1) k x ∂(haarAddCircle (T := 1)) := by
        simp [fourierCoeff]
      rw [h1, Pi.single_apply] at h0
      simpa [eq_comm, neg_eq_zero] using h0
    have hAN_eq : ∀ N : ℕ, h.natAbs ≤ N →
        ∫ x, ((‖A_N N x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x ∂(haarAddCircle (T := 1)) =
          ((∑ i ∈ Finset.range (N - h.natAbs), a i * a (i + h.natAbs) : ℝ) : ℂ) := fun N hN ↦ by
      have hae : ∀ M : ℕ, ⇑(A_N M) =ᵐ[haarAddCircle (T := 1)] fun x ↦
          ∑ i ∈ Finset.range M, ((a i : ℝ) : ℂ) * fourier (T := 1) (i : ℤ) x := by
        intro M; induction M with
        | zero =>
          dsimp only [A_N]
          rw [Finset.range_zero, Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℂ 2 (haarAddCircle (T := 1))] with x hx
          simp
        | succ M ih =>
          have hstep : A_N (M + 1) =
              A_N M + ((a M : ℝ) : ℂ) • fourierBasis (T := 1) (M : ℤ) := by
            dsimp only [A_N]; exact Finset.sum_range_succ _ _
          rw [hstep]
          filter_upwards [ih,
            Lp.coeFn_add (A_N M) (((a M : ℝ) : ℂ) • fourierBasis (T := 1) (M : ℤ)),
            Lp.coeFn_smul ((a M : ℝ) : ℂ) (fourierBasis (T := 1) (M : ℤ)),
            coeFn_fourierLp (T := 1) 2 (M : ℤ)] with x hx_ih hx_add hx_smul hx_four
          rw [hx_add, Pi.add_apply, hx_ih, hx_smul, Pi.smul_apply, smul_eq_mul,
            coe_fourierBasis, hx_four, Finset.sum_range_succ]
      have hcongr : ∫ x, ((‖A_N N x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x
            ∂(haarAddCircle (T := 1)) =
          ∫ x, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ((a i * a j : ℝ) : ℂ) * fourier (T := 1) ((i : ℤ) - j + h) x
            ∂(haarAddCircle (T := 1)) := by
        refine integral_congr_ae ((hae N).mono fun x hx ↦ ?_)
        change ((‖A_N N x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x = _
        rw [hx]; dsimp only; push_cast
        rw [← Complex.mul_conj', map_sum]
        simp only [map_mul, Complex.conj_ofReal, ← fourier_neg]
        have h_prod_sum :
            ((∑ i ∈ Finset.range N, ((a i : ℝ) : ℂ) * fourier (T := 1) (i : ℤ) x) *
              ∑ j ∈ Finset.range N, ((a j : ℝ) : ℂ) * fourier (T := 1) (-(j : ℤ)) x) *
              fourier (T := 1) h x =
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              (((a i : ℝ) : ℂ) * ((a j : ℝ) : ℂ)) * fourier (T := 1) ((i : ℤ) - j + h) x := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (((a i : ℝ) : ℂ) * fourier (T := 1) (i : ℤ) x) *
              (((a j : ℝ) : ℂ) * fourier (T := 1) (-(j : ℤ)) x) *
              fourier (T := 1) h x =
              (((a i : ℝ) : ℂ) * ((a j : ℝ) : ℂ)) *
                ((fourier (T := 1) (i : ℤ) x * fourier (T := 1) (-(j : ℤ)) x) *
                  fourier (T := 1) h x) by ring,
            ← fourier_add, ← fourier_add, sub_eq_add_neg]
        exact h_prod_sum
      rw [hcongr]
      have hint_term : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
          Integrable (fun x ↦ ((a i * a j : ℝ) : ℂ) *
            fourier (T := 1) ((i : ℤ) - j + h) x) (haarAddCircle (T := 1)) := fun i _ j _ ↦
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint_term i hi j hj]
      have hsum_int : ∑ i ∈ Finset.range N, ∫ x, ∑ j ∈ Finset.range N,
          ((a i * a j : ℝ) : ℂ) * fourier (T := 1) ((i : ℤ) - j + h) x
          ∂(haarAddCircle (T := 1)) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            if (i : ℤ) - j + h = 0 then ((a i * a j : ℝ) : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [integral_finsetSum _ fun j hj ↦ hint_term i hi j hj]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, hfour_int]; split_ifs <;> simp
      rw [hsum_int]
      have hreal_eq : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          if (i : ℤ) - j + h = 0 then a i * a j else 0) =
          ∑ i ∈ Finset.range (N - h.natAbs), a i * a (i + h.natAbs) := by
        by_cases hh0 : 0 ≤ h
        · have hsum_j : ∀ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              (if (i : ℤ) - j + h = 0 then a i * a j else 0) =
              if i < N - h.natAbs then a i * a (i + h.natAbs) else 0 := fun i hi ↦ by
            rw [Finset.mem_range] at hi
            have hcond : ∀ j : ℕ, ((i : ℤ) - j + h = 0) ↔ j = i + h.natAbs := fun j ↦ by omega
            simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_range]
            by_cases hlt : i < N - h.natAbs
            · simp [hlt, show i + h.natAbs < N by omega]
            · simp [hlt, show ¬ i + h.natAbs < N by omega]
          rw [Finset.sum_congr rfl hsum_j, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; constructor <;> intro hi <;>
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢ <;> omega
        · have hneg : h < 0 := lt_of_not_ge hh0
          rw [Finset.sum_comm]
          have hsum_i : ∀ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
              (if (i : ℤ) - j + h = 0 then a i * a j else 0) =
              if j < N - h.natAbs then a j * a (j + h.natAbs) else 0 := fun j hj ↦ by
            rw [Finset.mem_range] at hj
            have hcond : ∀ i : ℕ, ((i : ℤ) - j + h = 0) ↔ i = j + h.natAbs := fun i ↦ by omega
            simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_range]
            by_cases hlt : j < N - h.natAbs
            · simp [hlt, show j + h.natAbs < N by omega, mul_comm]
            · simp [hlt, show ¬ j + h.natAbs < N by omega]
          rw [Finset.sum_congr rfl hsum_i, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; constructor <;> intro hj <;>
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢ <;> omega
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hreal_eq
      simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero] using hcast
    have hlim_rhs : Tendsto (fun N ↦ ((∑ i ∈ Finset.range (N - h.natAbs),
        a i * a (i + h.natAbs) : ℝ) : ℂ)) atTop (𝓝 ((linearAutocov a 1 h : ℝ) : ℂ)) := by
      rw [linearAutocov_apply, one_mul]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((summable_mul_shift ha h.natAbs).hasSum.tendsto_sum_nat.comp
          (tendsto_sub_atTop_nat h.natAbs))
    exact tendsto_nhds_unique hlim_rhs (hlim_int.congr'
      (eventually_ge_atTop h.natAbs |>.mono fun N hN ↦ by dsimp only; exact hAN_eq N hN))

private lemma tendsto_cesaro_geom_re {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 n, (1 - (j : ℝ) / n) * (z ^ j).re)
      atTop (𝓝 ((1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2)) := by
  have hsum_norm : Summable (fun j : ℕ ↦ ‖z‖ ^ j) := summable_geometric_of_norm_lt_one (by simpa)
  have htail : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Ico 1 n, ((1 - (j : ℝ) / n : ℝ) : ℂ) * z ^ j)
      atTop (𝓝 (z / (1 - z))) := by
    let f : ℕ → ℕ → ℂ := fun n j ↦ if 1 ≤ j ∧ j < n then ((1 - (j : ℝ) / n : ℝ) : ℂ) * z ^ j
      else 0
    have hsum_f : ∀ n : ℕ, ∑' j : ℕ, f n j =
        ∑ j ∈ Finset.Ico 1 n, ((1 - (j : ℝ) / n : ℝ) : ℂ) * z ^ j := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.Ico 1 n) fun j hj ↦ by
        dsimp only [f]; split_ifs with h
        · exfalso; exact hj (Finset.mem_Ico.mpr h)
        · rfl]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have h := Finset.mem_Ico.mp hj; dsimp only [f]; split_ifs <;> rfl
    have htsum_lim : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f n j) atTop
        (𝓝 (∑' j : ℕ, if 1 ≤ j then z ^ j else 0)) := by
      refine tendsto_tsum_of_dominated_convergence hsum_norm (fun j ↦ ?_) ?_
      · by_cases hj : 1 ≤ j
        · simp only [hj, ↓reduceIte, f, true_and]
          have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (j : ℝ) / n) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub
              ((tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          rw [sub_zero] at hsub
          have h1 : Tendsto (fun n : ℕ ↦ ((1 - (j : ℝ) / n : ℝ) : ℂ) * z ^ j) atTop
              (𝓝 (1 * z ^ j)) :=
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hsub).mul tendsto_const_nhds
          rw [one_mul] at h1
          exact h1.congr' (eventually_gt_atTop j |>.mono fun n hn ↦ by
            dsimp only; split_ifs <;> [rfl; omega])
        · simp only [hj, ↓reduceIte, f, false_and]; exact tendsto_const_nhds
      · exact eventually_atTop.mpr ⟨0, fun n _ j ↦ by
          dsimp only [f]; split_ifs with h
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
              have : (j : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h.2.le) (by positivity)
              linarith), norm_pow]
            exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (by
              have : 0 ≤ (j : ℝ) / n := by positivity
              linarith)
          · simp [pow_nonneg (norm_nonneg _)]⟩
    have hsum_val : (∑' j : ℕ, if 1 ≤ j then z ^ j else 0) = z / (1 - z) := by
      have hsum_ind : Summable (fun j : ℕ ↦ if 1 ≤ j then z ^ j else 0) :=
        Summable.of_norm_bounded hsum_norm fun j ↦ by
          split_ifs <;> simp [pow_nonneg (norm_nonneg _)]
      have h0 : (∑' j : ℕ, if 1 ≤ j then z ^ j else 0) =
          (if 1 ≤ (0 : ℕ) then z ^ 0 else 0) + ∑' j : ℕ, if 1 ≤ j + 1 then z ^ (j + 1) else 0 :=
        hsum_ind.tsum_eq_zero_add
      have hzero_term : (if 1 ≤ (0 : ℕ) then z ^ 0 else 0) = 0 := ite_eq_right (by omega)
      have hsum_succ : (∑' j : ℕ, if 1 ≤ j + 1 then z ^ (j + 1) else 0) =
          ∑' j : ℕ, z * z ^ j := tsum_congr fun j ↦ by rw [ite_eq_left (by omega), pow_succ']
      rw [h0, hzero_term, zero_add, hsum_succ, tsum_mul_left,
        tsum_geometric_of_norm_lt_one hz, ← div_eq_mul_inv]
    rw [hsum_val] at htsum_lim
    exact htsum_lim.congr hsum_f
  have hre : 1 + 2 * (z / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz; simp at hz
    have hcomb : (1 + z) / (1 - z) = 1 + 2 * (z / (1 - z)) := by field_simp [hne]; ring
    rw [show 1 + 2 * (z / (1 - z)).re = ((1 + z) / (1 - z)).re by rw [hcomb]; simp,
      Complex.div_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_add, zero_sub]
    have hden : (1 - z.re) * (1 - z.re) + -z.im * -z.im ≠ 0 := by
      have h0 : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h0
      simpa [Complex.sub_re, Complex.sub_im] using h0.ne'
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    field_simp [hden]; ring
  rw [← hre]
  refine (tendsto_const_nhds.add
    ((Complex.continuous_re.continuousAt.tendsto.comp htail).const_mul 2)).congr fun n ↦ ?_
  simp only [Function.comp_def]; congr 2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma ae_norm_renewal_charFun_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    (hnot_const : ¬ ∃ c : ℕ, τ 0 =ᵐ[P] fun _ ↦ c) :
    ∀ᵐ x ∂(haarAddCircle (T := 1)),
      ‖∫ ω, fourier (T := 1) (τ 0 ω : ℤ) x ∂P‖ < 1 := by
  have htwo : ∃ m₁ m₂ : ℕ, m₁ ≠ m₂ ∧ 0 < P (τ 0 ⁻¹' {m₁}) ∧ 0 < P (τ 0 ⁻¹' {m₂}) := by
    have huniv : (⋃ m : ℕ, τ 0 ⁻¹' {m}) = Set.univ := by ext ω; simp
    have hnot_all : ¬ ∀ m : ℕ, P (τ 0 ⁻¹' {m}) = 0 ∨ P (τ 0 ⁻¹' {m}) = 1 := by
      intro h01
      have hne_all : ¬ ∀ m : ℕ, P (τ 0 ⁻¹' {m}) = 0 := fun h0 ↦ by
        have hu : P (⋃ m : ℕ, τ 0 ⁻¹' {m}) = 0 := measure_iUnion_null h0
        rw [huniv, measure_univ] at hu; exact one_ne_zero hu
      obtain ⟨c, hc⟩ := not_forall.mp hne_all
      apply hnot_const ⟨c, ?_⟩
      rw [Filter.EventuallyEq, ae_iff]; change P (τ 0 ⁻¹' {c})ᶜ = 0
      rw [measure_compl (hτ_meas 0 (measurableSet_singleton c)) (measure_ne_top P _),
        (h01 c).resolve_left hc, measure_univ, tsub_self]
    obtain ⟨m₁, hm₁⟩ := not_forall.mp hnot_all
    rw [not_or] at hm₁
    have hm₁_lt : P (τ 0 ⁻¹' {m₁}) < 1 :=
      lt_of_le_of_ne ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hm₁.2
    have hcomp_pos : 0 < P (τ 0 ⁻¹' {m₁})ᶜ := by
      rw [measure_compl (hτ_meas 0 (measurableSet_singleton m₁)) (measure_ne_top P _),
        measure_univ]; exact tsub_pos_of_lt hm₁_lt
    have hsub : (τ 0 ⁻¹' {m₁})ᶜ ⊆ ⋃ m : {m : ℕ // m ≠ m₁}, τ 0 ⁻¹' {m.1} := fun ω hω ↦
      Set.mem_iUnion.mpr ⟨⟨τ 0 ω, hω⟩, rfl⟩
    obtain ⟨⟨m₂, hm₂⟩, hpos₂⟩ := not_forall.mp fun h0 : ∀ m : {m : ℕ // m ≠ m₁},
        P (τ 0 ⁻¹' {m.1}) = 0 ↦ hcomp_pos.ne' (measure_mono_null hsub (measure_iUnion_null h0))
    exact ⟨m₁, m₂, hm₂.symm, pos_iff_ne_zero.mpr hm₁.1, pos_iff_ne_zero.mpr hpos₂⟩
  obtain ⟨m₁, m₂, hm₁₂, hm₁_pos, hm₂_pos⟩ := htwo
  let φ : AddCircle (1 : ℝ) → ℂ := fun x ↦ ∫ ω, fourier (T := 1) (τ 0 ω : ℤ) x ∂P
  have hφ_norm : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ (norm_integral_le_integral_norm _).trans (by simp)
  have hsub : {x : AddCircle (1 : ℝ) | ¬ ‖φ x‖ < 1} ⊆
      {x : AddCircle (1 : ℝ) | fourier (T := 1) ((m₁ : ℤ) - m₂) x = 1} := fun x hx ↦ by
    have hnorm1 : ‖φ x‖ = 1 := le_antisymm (hφ_norm x) (not_lt.mp hx)
    have hre1 : (star (φ x) * φ x).re = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj', hnorm1]; simp
    have hint_four : Integrable (fun ω ↦ fourier (T := 1) (τ 0 ω : ℤ) x) P :=
      Integrable.of_bound ((Measurable.of_discrete (α := ℕ) (β := ℂ) (f := fun m : ℕ ↦
        fourier (T := 1) (m : ℤ) x)).comp (hτ_meas 0)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by simp)
    have hdiff_zero : ∫ ω, (1 - (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x).re) ∂P = 0 := by
      have hint_re : Integrable (fun ω ↦ (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x).re) P :=
        Complex.reCLM.integrable_comp (hint_four.const_mul _)
      have hi := Complex.reCLM.integral_comp_comm (hint_four.const_mul (star (φ x)))
      simp only [Complex.reCLM_apply, integral_const_mul] at hi
      have hre_int : ∫ ω, (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x).re ∂P = 1 := by
        rw [hi]; simpa [φ] using hre1
      rw [integral_sub (integrable_const _) hint_re, integral_const, probReal_univ, smul_eq_mul,
        mul_one, hre_int, sub_self]
    have hnonneg : ∀ ω, 0 ≤ 1 - (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x).re := fun ω ↦
      sub_nonneg.mpr <| (Complex.re_le_norm _).trans <| by
        rw [norm_mul, norm_star, hnorm1, one_mul]; simp
    have hae_eq : ∀ᵐ ω ∂P, fourier (T := 1) (τ 0 ω : ℤ) x = φ x := by
      have hint_diff : Integrable (fun ω ↦
          1 - (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x).re) P :=
        (integrable_const _).sub (Complex.reCLM.integrable_comp (hint_four.const_mul _))
      filter_upwards [(integral_eq_zero_iff_of_nonneg hnonneg hint_diff).mp hdiff_zero]
        with ω hω0
      have hω : (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x).re = 1 := by
        change 1 - (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x).re = 0 at hω0; linarith
      have hns : Complex.normSq (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_mul, norm_star, hnorm1, one_mul]; simp
      rw [Complex.normSq_apply, hω, one_mul] at hns
      have him0 : (star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x).im = 0 := by nlinarith
      have h1 : star (φ x) * fourier (T := 1) (τ 0 ω : ℤ) x = 1 := Complex.ext hω him0
      have := congrArg (φ x * ·) h1
      rw [← mul_assoc, RCLike.star_def, Complex.mul_conj', hnorm1] at this; simpa using this
    have hit : ∀ m : ℕ, 0 < P (τ 0 ⁻¹' {m}) → fourier (T := 1) (m : ℤ) x = φ x :=
      fun m hm_pos ↦ by
        have hne : ((τ 0 ⁻¹' {m}) ∩ {ω | fourier (T := 1) (τ 0 ω : ℤ) x = φ x}).Nonempty := by
          by_contra hempty
          have hsub_null : τ 0 ⁻¹' {m} ⊆ {ω | fourier (T := 1) (τ 0 ω : ℤ) x = φ x}ᶜ :=
            fun ω hω hω2 ↦ hempty ⟨ω, hω, hω2⟩
          exact hm_pos.ne' (measure_mono_null hsub_null (ae_iff.mp hae_eq))
        obtain ⟨ω, hω1, hω2⟩ := hne
        change τ 0 ω = m at hω1; change fourier (T := 1) (τ 0 ω : ℤ) x = φ x at hω2
        rwa [hω1] at hω2
    rw [Set.mem_ofPred_eq, sub_eq_add_neg, fourier_add, fourier_neg, hit m₁ hm₁_pos,
      hit m₂ hm₂_pos, Complex.mul_conj', hnorm1]; simp
  exact measure_mono_null hsub
    (haarAddCircle_fourier_eq_one_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hm₁₂)))

private lemma renewal_fourier_norm_sq {Ω : Type*} (τ : ℕ → Ω → ℕ) (n : ℕ)
    (x : AddCircle (1 : ℝ)) (ω : Ω) :
    ((‖∑ k ∈ Finset.range n, fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        fourier (T := 1) ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  simp only [← fourier_neg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← fourier_add, sub_eq_add_neg]

private lemma measurable_renewal_diff {Ω : Type*} [MeasurableSpace Ω] {τ : ℕ → Ω → ℕ}
    (hτ_meas : ∀ i, Measurable (τ i)) (k k' : ℕ) :
    Measurable (fun ω ↦ (linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) :=
  ((Measurable.of_discrete (α := ℕ) (β := ℤ)).comp
    (Finset.measurable_sum _ fun r _ ↦ hτ_meas r)).sub
    ((Measurable.of_discrete (α := ℕ) (β := ℤ)).comp (Finset.measurable_sum _ fun r _ ↦ hτ_meas r))

private lemma integrable_renewal_fourier_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    (k k' : ℕ) (x : AddCircle (1 : ℝ)) :
    Integrable (fun ω ↦ fourier (T := 1)
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x) P :=
  Integrable.of_bound ((Measurable.of_discrete (α := ℤ) (β := ℂ)
    (f := fun z ↦ fourier (T := 1) z x)).comp
    (measurable_renewal_diff hτ_meas k k')).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by simp)

private lemma integral_spectral_renewal_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    (A : Lp ℂ 2 (haarAddCircle (T := 1)))
    (hA_four : ∀ h : ℤ, ((linearAutocov a 1 h : ℝ) : ℂ) =
      ∫ x, ((‖A x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x ∂(haarAddCircle (T := 1))) (k k' : ℕ) :
    ∫ x, ((‖A x‖ ^ 2 : ℝ) : ℂ) * ∫ ω, fourier (T := 1)
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x ∂P
      ∂(haarAddCircle (T := 1)) =
    ∫ ω, ((linearAutocov a 1
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) : ℝ) : ℂ) ∂P := by
  let μ := haarAddCircle (T := 1)
  have hmeas_z : Measurable (fun p : AddCircle (1 : ℝ) × ℤ ↦ fourier (T := 1) p.2 p.1) := by
    intro s hs
    rw [show (fun p : AddCircle (1 : ℝ) × ℤ ↦ fourier (T := 1) p.2 p.1) ⁻¹' s =
        ⋃ z : ℤ, ((fourier (T := 1) z) ⁻¹' s) ×ˢ {z} by ext ⟨x, z⟩; simp]
    exact MeasurableSet.iUnion fun z ↦
      ((fourier (T := 1) z).continuous.measurable hs).prod (measurableSet_singleton z)
  have hint_prod : Integrable (Function.uncurry fun x ω ↦ ((‖A x‖ ^ 2 : ℝ) : ℂ) *
      fourier (T := 1) ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x)
      (μ.prod P) :=
    Integrable.mono' (((Lp.memLp A).norm.integrable_sq).comp_fst (ν := P))
      (((Complex.ofRealCLM.integrable_comp
        (Lp.memLp A).norm.integrable_sq).aestronglyMeasurable.comp_fst).mul
        (hmeas_z.comp (measurable_fst.prodMk
          ((measurable_renewal_diff hτ_meas k k').comp measurable_snd))).aestronglyMeasurable)
      (ae_of_all _ fun ⟨_, _⟩ ↦ by
        rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]; simp)
  have hswap := (integral_prod _ hint_prod).symm.trans (integral_prod_symm _ hint_prod)
  have hL : ∫ x, ((‖A x‖ ^ 2 : ℝ) : ℂ) * ∫ ω, fourier (T := 1)
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x ∂P ∂μ =
      ∫ x, ∫ ω, Function.uncurry (fun x ω ↦ ((‖A x‖ ^ 2 : ℝ) : ℂ) *
        fourier (T := 1) ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x)
        (x, ω) ∂P ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ (integral_const_mul _ _).symm)
  have hR : ∫ ω, ∫ x, Function.uncurry (fun x ω ↦ ((‖A x‖ ^ 2 : ℝ) : ℂ) *
      fourier (T := 1) ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x)
      (x, ω) ∂μ ∂P =
      ∫ ω, ((linearAutocov a 1
        ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) : ℝ) : ℂ) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [Function.uncurry]; exact (hA_four _).symm)
  exact hL.trans (hswap.trans hR)

private lemma integrable_spectral_fejer_x_term {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    (A : Lp ℂ 2 (haarAddCircle (T := 1))) (k k' : ℕ) :
    Integrable (fun x ↦ ((‖A x‖ ^ 2 : ℝ) : ℂ) * ∫ ω, fourier (T := 1)
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x ∂P)
      (haarAddCircle (T := 1)) := by
  have hc : Continuous (fun x ↦ ∫ ω, fourier (T := 1)
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x ∂P) :=
    continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun x ↦ ((Measurable.of_discrete (α := ℤ) (β := ℂ)
        (f := fun z ↦ fourier (T := 1) z x)).comp
        (measurable_renewal_diff hτ_meas k k')).aestronglyMeasurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ by simp) (integrable_const _)
      (ae_of_all _ fun _ ↦ (fourier (T := 1) _).continuous)
  have hA2 : Integrable (fun x ↦ ((‖A x‖ ^ 2 : ℝ) : ℂ)) (haarAddCircle (T := 1)) :=
    Complex.ofRealCLM.integrable_comp (Lp.memLp A).norm.integrable_sq
  have hbd : ∀ x : AddCircle (1 : ℝ), ‖∫ ω, fourier (T := 1)
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x ∂P‖ ≤ 1 := fun x ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp
  exact (hA2.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hbd)).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma integral_spectral_fejer_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    (A : Lp ℂ 2 (haarAddCircle (T := 1)))
    (hA_four : ∀ h : ℤ, ((linearAutocov a 1 h : ℝ) : ℂ) =
      ∫ x, ((‖A x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x ∂(haarAddCircle (T := 1))) (n : ℕ) :
    ∫ x, ‖A x‖ ^ 2 * ((n : ℝ)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
      fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ^ 2 ∂P) ∂(haarAddCircle (T := 1)) =
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
      ∫ ω, linearAutocov a 1
        ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) ∂P := by
  let μ := haarAddCircle (T := 1)
  have hint_pair := integrable_renewal_fourier_diff (P := P) hτ_meas
  have hint_x_term := integrable_spectral_fejer_x_term (P := P) hτ_meas A
  have hrew_int : ∀ x, (((‖A x‖ ^ 2 * ((n : ℝ)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
      fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ^ 2 ∂P) : ℝ) : ℂ)) =
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        ((‖A x‖ ^ 2 : ℝ) : ℂ) * ∫ ω, fourier (T := 1)
          ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x ∂P := fun x ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← integral_complex_ofReal]
    simp_rw [renewal_fourier_norm_sq τ n x]
    rw [integral_finsetSum (Finset.range n) fun k _ ↦
        integrable_finsetSum (Finset.range n) fun k' _ ↦ hint_pair k k' x,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum (Finset.range n) fun k' _ ↦ hint_pair k k' x,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcast : ((∫ x, ‖A x‖ ^ 2 * ((n : ℝ)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
      fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ^ 2 ∂P) ∂μ : ℝ) : ℂ) =
      (((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        ∫ ω, linearAutocov a 1
          ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, integral_congr_ae (ae_of_all _ hrew_int),
      integral_const_mul, integral_finsetSum (Finset.range n) fun k _ ↦
        integrable_finsetSum (Finset.range n) fun k' _ ↦ hint_x_term k k',
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum (Finset.range n) fun k' _ ↦ hint_x_term k k', Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k' _ ↦ by
      rw [integral_spectral_renewal_diff hτ_meas A hA_four k k', integral_complex_ofReal]
  exact_mod_cast hcast

private lemma not_ae_const_of_summable_sampledLinearAutocov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d σSq : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (hσ : 0 < σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i))
    (hsumm : Summable (fun h : ℕ ↦ sampledLinearAutocov P a σSq τ h)) :
    ¬ ∃ c : ℕ, τ 0 =ᵐ[P] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  obtain ⟨ω₀, hω₀⟩ := hc.exists
  have hc_pos : 1 ≤ c := by have := hτ_pos 0 ω₀; dsimp only at hω₀; omega
  have hc_all : ∀ i : ℕ, τ i =ᵐ[P] fun _ ↦ c := fun i ↦ by
    have h0 : P (τ 0 ⁻¹' {c}) = 1 := by
      have hcomp : P (τ 0 ⁻¹' {c})ᶜ = 0 := ae_iff.mp hc
      rw [← compl_compl (τ 0 ⁻¹' {c}),
        measure_compl (hτ_meas 0 (measurableSet_singleton c)).compl (measure_ne_top P _),
        hcomp, measure_univ, tsub_zero]
    rw [Filter.EventuallyEq, ae_iff]; change P (τ i ⁻¹' {c})ᶜ = 0
    rw [measure_compl (hτ_meas i (measurableSet_singleton c)) (measure_ne_top P _),
      (hτ_ident i).measure_mem_eq (measurableSet_singleton c), h0, measure_univ, tsub_self]
  have hσ_eq : ∀ h : ℕ, sampledLinearAutocov P a σSq τ h = linearAutocov a σSq (h * c : ℤ) :=
    fun h ↦ by
      rw [sampledLinearAutocov_apply, Int.natAbs_natCast]
      have heq : (fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)) =ᵐ[P]
          fun _ ↦ linearAutocov a σSq (h * c : ℤ) := by
        filter_upwards [(ae_ball_iff (Finset.range h).countable_toSet).mpr fun i _ ↦
          hc_all i] with ω hω
        rw [linearRenewalTime_apply, Finset.sum_congr rfl fun i hi ↦ hω i hi,
          Finset.sum_const, Finset.card_range, smul_eq_mul]; norm_cast
      rw [integral_congr_ae heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hC_pos := surgailisCoeff_pos hσ ha.1 ha.2.1 ha.2.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_linearAutocov_div_rpow ha σSq).eventually (Ioi_mem_nhds (half_lt_self hC_pos)))
  let K : ℝ := (surgailisCoeff σSq d C_d / 2) * (c : ℝ) ^ (2 * d - 1)
  have hK_pos : 0 < K :=
    mul_pos (half_pos hC_pos) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hc_pos) _)
  have hge : ∀ h ≥ max N 1, K * (h : ℝ)⁻¹ ≤ sampledLinearAutocov P a σSq τ h := fun h hh ↦ by
    rw [hσ_eq h]
    have hh1 : 1 ≤ h := le_trans (le_max_right _ _) hh
    have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
    have hrp_pos : 0 < ((h * c : ℕ) : ℝ) ^ (2 * d - 1) :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.mul_pos hh1 hc_pos) _
    have h1 := mul_lt_mul_of_pos_right
      (hN (h * c) (le_trans (le_max_left _ _) (hh.trans (Nat.le_mul_of_pos_right h hc_pos))))
      hrp_pos
    rw [div_mul_cancel₀ _ hrp_pos.ne'] at h1
    have hpow : (h : ℝ)⁻¹ ≤ (h : ℝ) ^ (2 * d - 1) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh1) (by linarith [ha.1])
    calc K * (h : ℝ)⁻¹ ≤ (surgailisCoeff σSq d C_d / 2) * (c : ℝ) ^ (2 * d - 1) *
            (h : ℝ) ^ (2 * d - 1) := by dsimp [K]; gcongr
      _ = (surgailisCoeff σSq d C_d / 2) * ((h * c : ℕ) : ℝ) ^ (2 * d - 1) := by
        push_cast; rw [Real.mul_rpow hh0.le (Nat.cast_nonneg c)]; ring
      _ ≤ _ := by simpa [Nat.cast_mul] using h1.le
  have htail_ge : Summable (fun h : ℕ ↦ K * ((h + max N 1 : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun h ↦ hge (h + max N 1) (Nat.le_add_left _ _))
      ((summable_nat_add_iff (max N 1)).mpr hsumm)
  exact not_summable_natCast_inv ((summable_nat_add_iff (max N 1)).mp
    (htail_ge.div_const K |>.congr fun _ ↦ mul_div_cancel_left₀ _ hK_pos.ne'))

private lemma renewal_fejer_kernel_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    {n : ℕ} (hn : 1 ≤ n) (x : AddCircle (1 : ℝ)) :
    (n : ℝ)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
      fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ^ 2 ∂P =
    1 + 2 * ∑ k ∈ Finset.Ico 1 n,
      (1 - (k : ℝ) / n) * ((∫ ω, fourier (T := 1) (τ 0 ω : ℤ) x ∂P) ^ k).re := by
  let φ : ℂ := ∫ ω, fourier (T := 1) (τ 0 ω : ℤ) x ∂P
  let g_fn : ℤ → ℂ := fun j ↦ if 0 ≤ j then φ ^ j.natAbs else (star φ) ^ j.natAbs
  have hint_pair := integrable_renewal_fourier_diff (P := P) hτ_meas
  have hind_factor : ∀ u v : ℕ, ∫ ω, fourier (T := 1)
      ((∑ r ∈ Finset.Ico u v, τ r ω : ℕ) : ℤ) x ∂P = φ ^ (v - u) := fun u v ↦ by
    have hrew : (fun ω ↦ fourier (T := 1) ((∑ r ∈ Finset.Ico u v, τ r ω : ℕ) : ℤ) x) =
        fun ω ↦ ∏ r : ↑(Finset.Ico u v), fourier (T := 1) (τ r.1 ω : ℤ) x := by
      ext ω; rw [Finset.prod_coe_sort (Finset.Ico u v)
        (fun r ↦ fourier (T := 1) (τ r ω : ℤ) x), Nat.cast_sum]
      induction Finset.Ico u v using Finset.induction with
      | empty => simp
      | @insert a s has ih => rw [Finset.sum_insert has, fourier_add, ih, Finset.prod_insert has]
    have hind_sub : iIndepFun (fun (r : ↑(Finset.Ico u v)) ω ↦
        fourier (T := 1) (τ r.1 ω : ℤ) x) P :=
      (hτ_indep.precomp Subtype.val_injective).comp
        (fun _ m ↦ fourier (T := 1) (m : ℤ) x) fun _ ↦ Measurable.of_discrete
    rw [hrew, hind_sub.integral_fun_prod_eq_prod_integral fun r ↦
      ((Measurable.of_discrete (α := ℕ) (β := ℂ)
        (f := fun m ↦ fourier (T := 1) (m : ℤ) x)).comp (hτ_meas r.1)).aestronglyMeasurable]
    have hconst_phi : ∀ r : ℕ, ∫ ω, fourier (T := 1) (τ r ω : ℤ) x ∂P = φ := fun r ↦
      ((hτ_ident r).comp (Measurable.of_discrete (α := ℕ) (β := ℂ)
        (f := fun m ↦ fourier (T := 1) (m : ℤ) x))).integral_eq
    simp_rw [hconst_phi]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ico]
  have hprod_phi : ∀ k k' : ℕ, ∫ ω, fourier (T := 1)
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x ∂P =
      g_fn ((k : ℤ) - k') := fun k k' ↦ by
    rcases le_or_gt k' k with hkk | hkk
    · have hsub_eq : ∀ ω, (linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ) =
          ((∑ r ∈ Finset.Ico k' k, τ r ω : ℕ) : ℤ) := fun ω ↦ by
        have hsub := linearRenewalTime_sub_eq_sum τ hkk ω
        have hle := linearRenewalTime_mono τ hkk ω; omega
      simp_rw [hsub_eq, hind_factor k' k]
      dsimp only [g_fn]; split_ifs with h0
      · rw [show ((k : ℤ) - k').natAbs = k - k' by omega]
      · omega
    · have hneg_eq : ∀ ω, fourier (T := 1)
          ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) x =
          (starRingEnd ℂ) (fourier (T := 1)
            ((∑ r ∈ Finset.Ico k k', τ r ω : ℕ) : ℤ) x) := fun ω ↦ by
        have hsub := linearRenewalTime_sub_eq_sum τ hkk.le ω
        have hle := linearRenewalTime_mono τ hkk.le ω
        rw [show (linearRenewalTime τ k ω : ℤ) - linearRenewalTime τ k' ω =
            -(((∑ r ∈ Finset.Ico k k', τ r ω : ℕ) : ℤ)) by omega, fourier_neg]
      simp_rw [hneg_eq]; rw [integral_conj, hind_factor k k']
      dsimp only [g_fn]; split_ifs with h0
      · omega
      · rw [RCLike.star_def, ← map_pow, show ((k : ℤ) - k').natAbs = k' - k by omega]
  have hfejer_c : (((n : ℝ)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
      fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ^ 2 ∂P : ℝ) : ℂ) =
      (n : ℂ)⁻¹ * ∑ j ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
        (((n : ℝ) - |(j : ℝ)| : ℝ) : ℂ) * g_fn j := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, ← integral_complex_ofReal]
    congr 1; simp_rw [renewal_fourier_norm_sq τ n x]
    rw [integral_finsetSum (Finset.range n) fun k _ ↦
      integrable_finsetSum (Finset.range n) fun k' _ ↦ hint_pair k k' x]
    simp_rw [integral_finsetSum (Finset.range n) fun k' _ ↦ hint_pair _ k' x, hprod_phi]
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      simpa only [Int.cast_abs] using sum_sum_eq_fejer (fun j ↦ (g_fn j).re) n
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      simpa only [Int.cast_abs] using sum_sum_eq_fejer (fun j ↦ (g_fn j).im) n
  have hre := congrArg Complex.re hfejer_c
  rw [Complex.ofReal_re, show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    sum_Icc_symm, show (n - 1) + 1 = n by omega] at hre
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hre]
  have hterm0 : ((((n : ℝ) - |((0 : ℤ) : ℝ)| : ℝ) : ℂ) * g_fn 0).re = n := by
    simp [g_fn]
  have hpair_eq : ∀ k ∈ Finset.Ico 1 n,
      ((((n : ℝ) - |((k : ℤ) : ℝ)| : ℝ) : ℂ) * g_fn (k : ℤ)).re +
      ((((n : ℝ) - |((-(k : ℤ) : ℤ) : ℝ)| : ℝ) : ℂ) * g_fn (-(k : ℤ))).re =
      2 * (((n : ℝ) - k) * (φ ^ k).re) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hip : g_fn (k : ℤ) = φ ^ k := by dsimp only [g_fn]; split_ifs with h1 <;> [simp; omega]
    have hin : g_fn (-(k : ℤ)) = (star φ) ^ k := by
      dsimp only [g_fn]; split_ifs with h1 <;> [omega; simp]
    have habs_k : |((k : ℤ) : ℝ)| = (k : ℝ) := by simp
    have habs_nk : |((-(k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by simp
    rw [hip, hin, habs_k, habs_nk]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RCLike.star_def, ← map_pow, Complex.conj_re]; ring
  rw [hterm0, Finset.sum_congr rfl fun k hk ↦ hpair_eq k hk, ← Finset.mul_sum, mul_add,
    inv_mul_cancel₀ hn_ne, ← mul_assoc, mul_comm (n : ℝ)⁻¹ 2, mul_assoc, Finset.mul_sum]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [φ]; field_simp [hn_ne]

private lemma tendsto_fejer_sampledLinearAutocov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → ℝ} {σSq : ℝ} {τ : ℕ → Ω → ℕ}
    (hsumm_int : Summable (fun h : ℤ ↦ sampledLinearAutocov P a σSq τ h)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
      (1 - |(j : ℝ)| / n) * sampledLinearAutocov P a σSq τ j)
      atTop (𝓝 (∑' h : ℤ, sampledLinearAutocov P a σSq τ h)) := by
  let g : ℕ → ℤ → ℝ := fun n j ↦
    if -(n : ℤ) + 1 ≤ j ∧ j ≤ (n : ℤ) - 1 then
      (1 - |(j : ℝ)| / n) * sampledLinearAutocov P a σSq τ j
    else 0
  have hsum_g : ∀ n : ℕ, 1 ≤ n → ∑' j : ℤ, g n j =
      ∑ j ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
        (1 - |(j : ℝ)| / n) * sampledLinearAutocov P a σSq τ j := fun n _ ↦ by
    rw [tsum_eq_sum (s := Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)) fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; dsimp only [g]; split_ifs <;> [omega; rfl]]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; dsimp only [g]; split_ifs <;> [rfl; omega]
  have hdom : Tendsto (fun n : ℕ ↦ ∑' j : ℤ, g n j) atTop
      (𝓝 (∑' j : ℤ, sampledLinearAutocov P a σSq τ j)) := by
    refine tendsto_tsum_of_dominated_convergence hsumm_int.abs (fun j ↦ ?_) ?_
    · have h1 : Tendsto (fun n : ℕ ↦ (1 - |(j : ℝ)| / n) * sampledLinearAutocov P a σSq τ j)
          atTop (𝓝 ((1 - 0) * sampledLinearAutocov P a σSq τ j)) :=
        (tendsto_const_nhds.sub
          ((tendsto_const_nhds (x := |(j : ℝ)|)).div_atTop tendsto_natCast_atTop_atTop)).mul
          tendsto_const_nhds
      rw [sub_zero, one_mul] at h1
      exact h1.congr' (eventually_atTop.mpr ⟨j.natAbs + 1, fun n hn ↦ by
        dsimp only [g]; split_ifs <;> [rfl; omega]⟩)
    · exact eventually_ge_atTop 1 |>.mono fun n hn j ↦ by
        dsimp only [g]; split_ifs with h
        · rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_of_le_one_left (abs_nonneg _) ?_
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hj_le : |(j : ℝ)| ≤ n := by
            have : |j| ≤ (n : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
            exact_mod_cast le_trans this (by omega)
          rw [abs_of_nonneg (by have := div_le_one_of_le₀ hj_le hn0.le; linarith)]
          have : 0 ≤ |(j : ℝ)| / n := by positivity
          linarith
        · simp [abs_nonneg]
  exact hdom.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ hsum_g n hn)

private noncomputable def renewalFejerFn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → ℕ) (n : ℕ) (x : AddCircle (1 : ℝ)) : ℝ :=
  (n : ℝ)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
    fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ^ 2 ∂P

private lemma continuous_renewal_fejer_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i)) (n : ℕ) :
    Continuous (renewalFejerFn P τ n) := by
  unfold renewalFejerFn
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ (n : ℝ) ^ 2)
    ?_ ?_ (integrable_const _) (ae_of_all _ fun ω ↦ by
      have hcont_sum : Continuous (fun x : AddCircle (1 : ℝ) ↦
          ∑ k ∈ Finset.range n, fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x) := by
        induction n with
        | zero => simp [continuous_const]
        | succ m ih =>
          have hsum_eq : (fun x : AddCircle (1 : ℝ) ↦
              ∑ k ∈ Finset.range (m + 1), fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x) =
              (fun x ↦ ∑ k ∈ Finset.range m, fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x) +
                ⇑(fourier (T := 1) (linearRenewalTime τ m ω : ℤ)) :=
            funext fun x ↦ Finset.sum_range_succ _ _
          rw [hsum_eq]
          exact ih.add (fourier (T := 1) (linearRenewalTime τ m ω : ℤ)).continuous
      exact (hcont_sum.norm).pow 2))
  · exact fun x ↦ ((Finset.measurable_sum (Finset.range n) fun k _ ↦
      (Measurable.of_discrete (α := ℕ) (β := ℂ) (f := fun m ↦ fourier (T := 1) (m : ℤ) x)).comp
        (Finset.measurable_sum _ fun r _ ↦ hτ_meas r)).norm.pow_const 2).aestronglyMeasurable
  · refine fun x ↦ ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖∑ k ∈ Finset.range n, fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ≤ n :=
      (norm_sum_le _ _).trans_eq (by simp)
    nlinarith [norm_nonneg (∑ k ∈ Finset.range n,
      fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x)]

private lemma le_renewal_fejer_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (τ : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (x : AddCircle (1 : ℝ)) :
    renewalFejerFn P τ n x ≤ n := by
  unfold renewalFejerFn
  calc (n : ℝ)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
      fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ^ 2 ∂P
      ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrable_const ((n : ℝ) ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
        have htri : ‖∑ k ∈ Finset.range n,
            fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x‖ ≤ n :=
          (norm_sum_le _ _).trans_eq (by simp)
        nlinarith [norm_nonneg (∑ k ∈ Finset.range n,
          fourier (T := 1) (linearRenewalTime τ k ω : ℤ) x)]
    _ = n := by field_simp [show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]

private lemma renewal_fejer_lintegral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (A : Lp ℂ 2 (haarAddCircle (T := 1)))
    (hA_four : ∀ h : ℤ, ((linearAutocov a 1 h : ℝ) : ℂ) =
      ∫ x, ((‖A x‖ ^ 2 : ℝ) : ℂ) * fourier (T := 1) h x ∂(haarAddCircle (T := 1)))
    {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * renewalFejerFn P τ n x) ∂(haarAddCircle (T := 1)) =
      ENNReal.ofReal (σSq⁻¹ * ∑ j ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
        (1 - |(j : ℝ)| / n) * sampledLinearAutocov P a σSq τ j) := by
  let μ := haarAddCircle (T := 1)
  have hfn_nn : ∀ x, 0 ≤ renewalFejerFn P τ n x := fun x ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hF_int : Integrable (fun x ↦ ‖A x‖ ^ 2 * renewalFejerFn P τ n x) μ := by
    refine ((Lp.memLp A).norm.integrable_sq.bdd_mul (c := (n : ℝ))
      (continuous_renewal_fejer_fn hτ_meas n).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [Real.norm_of_nonneg (hfn_nn x)]
    exact le_renewal_fejer_fn τ hn x
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int
    (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hfn_nn x))]
  congr 1; unfold renewalFejerFn; rw [integral_spectral_fejer_eq hτ_meas A hA_four n]
  have hpair : ∀ k k' : ℕ, ∫ ω, linearAutocov a 1
      ((linearRenewalTime τ k ω : ℤ) - (linearRenewalTime τ k' ω : ℤ)) ∂P =
      σSq⁻¹ * sampledLinearAutocov P a σSq τ ((k : ℤ) - k') := fun k k' ↦ by
    have h1 : ∀ {u v : ℕ}, u ≤ v → ∫ ω, linearAutocov a 1
        ((linearRenewalTime τ v ω : ℤ) - (linearRenewalTime τ u ω : ℤ)) ∂P =
        σSq⁻¹ * sampledLinearAutocov P a σSq τ ((v : ℤ) - u) := fun {u v} huv ↦ by
      have hid := identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas u (v - u)
      have hdiff : (fun ω ↦ linearAutocov a 1
          ((linearRenewalTime τ v ω : ℤ) - (linearRenewalTime τ u ω : ℤ))) =
          (fun l : ℕ ↦ linearAutocov a 1 (l : ℤ)) ∘
            fun ω ↦ ∑ i ∈ Finset.Ico u (u + (v - u)), τ i ω := by
        ext ω; simp only [Function.comp_def]; congr 1
        have hsub := linearRenewalTime_sub_eq_sum τ huv ω
        have hle := linearRenewalTime_mono τ huv ω
        rw [show u + (v - u) = v by omega]; omega
      rw [hdiff, (hid.comp (u := fun l : ℕ ↦ linearAutocov a 1 (l : ℤ))
        Measurable.of_discrete).integral_eq, sampledLinearAutocov_apply]
      simp only [linearAutocov_apply, linearRenewalTime_apply, Function.comp_def,
        show ((v : ℤ) - u).natAbs = v - u by omega, one_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [inv_mul_cancel_left₀ hσ.ne'])
    rcases le_total k' k with hkk | hkk
    · exact h1 hkk
    · rw [← sampledLinearAutocov_neg, neg_sub, ← h1 hkk]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [← linearAutocov_neg, neg_sub])
  simp_rw [hpair, ← Finset.mul_sum,
    sum_sum_eq_fejer (fun j ↦ sampledLinearAutocov P a σSq τ j) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Int.cast_abs]; field_simp [hn0]

private lemma lintegral_norm_sq_mul_poisson_pos
    {A : Lp ℂ 2 (haarAddCircle (T := 1))} (hA_pos : 0 < ∫ x, ‖A x‖ ^ 2 ∂(haarAddCircle (T := 1)))
    {φ : AddCircle (1 : ℝ) → ℂ} (hφ_cont : Continuous φ)
    (hφ_ae : ∀ᵐ x ∂(haarAddCircle (T := 1)), ‖φ x‖ < 1) :
    0 < ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * ((1 - ‖φ x‖ ^ 2) / ‖1 - φ x‖ ^ 2))
      ∂(haarAddCircle (T := 1)) := by
  let μ := haarAddCircle (T := 1)
  by_contra h0
  have hzero : ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * ((1 - ‖φ x‖ ^ 2) / ‖1 - φ x‖ ^ 2)) ∂μ = 0 :=
    le_antisymm (not_lt.mp h0) bot_le
  have hm_rat : Measurable (fun x : AddCircle (1 : ℝ) ↦ (1 - ‖φ x‖ ^ 2) / ‖1 - φ x‖ ^ 2) :=
    (measurable_const.sub (hφ_cont.measurable.norm.pow_const 2)).div
      ((measurable_const.sub hφ_cont.measurable).norm.pow_const 2)
  have hae_0 := (lintegral_eq_zero_iff'
    ((((Lp.memLp A).aemeasurable.norm.pow_const 2).mul
      hm_rat.aemeasurable).ennreal_ofReal)).mp hzero
  have hA_ae0 : (fun x ↦ ‖A x‖ ^ 2) =ᵐ[μ] 0 := by
    filter_upwards [hae_0, hφ_ae] with x hx hφx
    have hne : 1 - φ x ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hφx; simp at hφx
    have hpos_rat : 0 < (1 - ‖φ x‖ ^ 2) / ‖1 - φ x‖ ^ 2 :=
      div_pos (sub_pos.mpr (by nlinarith [norm_nonneg (φ x)]))
        (sq_pos_of_pos (norm_pos_iff.mpr hne))
    exact (mul_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hx)
      (mul_nonneg (sq_nonneg _) hpos_rat.le))).resolve_right hpos_rat.ne'
  have hA0 : ∫ x, ‖A x‖ ^ 2 ∂μ = 0 := by
    rw [integral_congr_ae hA_ae0]; simp
  exact lt_irrefl 0 (hA0 ▸ hA_pos)

private lemma lintegral_fatou_liminf_le (μ : Measure (AddCircle (1 : ℝ)))
    (A : Lp ℂ 2 μ) (F : ℕ → AddCircle (1 : ℝ) → ℝ)
    (hF_meas : ∀ n, Measurable (F n))
    (g : AddCircle (1 : ℝ) → ℝ)
    (hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (g x))) :
    ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * g x) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * F n x) ∂μ) atTop := by
  have hFatou := MeasureTheory.lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun n x ↦ ENNReal.ofReal (‖A x‖ ^ 2 * F n x)) (fun n ↦
      (((Lp.memLp A).aemeasurable.norm.pow_const 2).mul (hF_meas n).aemeasurable).ennreal_ofReal)
  refine (lintegral_congr_ae (hF_lim.mono fun x hx ↦ ?_)).trans_le hFatou
  exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul hx)).liminf_eq).symm

private lemma sampledLinearAutocov_tsum_pos_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d σSq : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (hσ : 0 < σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hsumm : Summable (fun h : ℕ ↦ sampledLinearAutocov P a σSq τ h)) :
    0 < ∑' h : ℤ, sampledLinearAutocov P a σSq τ h := by
  have hnot_const :=
    not_ae_const_of_summable_sampledLinearAutocov ha hσ hτ_pos hτ_ident hτ_meas hsumm
  obtain ⟨A, hA_int, hA_four⟩ := spectral_linearAutocov_eq a ha.summable_sq
  have hA_pos : 0 < ∫ x, ‖A x‖ ^ 2 ∂(haarAddCircle (T := 1)) :=
    hA_int.symm ▸ isLongMemoryFilter_tsum_sq_pos ha
  obtain ⟨φ, hφ_def⟩ : ∃ φ : AddCircle (1 : ℝ) → ℂ,
      φ = fun x ↦ ∫ ω, fourier (T := 1) (τ 0 ω : ℤ) x ∂P := ⟨_, rfl⟩
  have hφ_ae : ∀ᵐ x ∂(haarAddCircle (T := 1)), ‖φ x‖ < 1 := by
    rw [hφ_def]; exact ae_norm_renewal_charFun_lt_one hτ_meas hnot_const
  have hφ_cont : Continuous φ := by
    rw [hφ_def]
    exact continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun x ↦ ((Measurable.of_discrete (α := ℕ) (β := ℂ) (f := fun m : ℕ ↦
        fourier (T := 1) (m : ℤ) x)).comp (hτ_meas 0)).aestronglyMeasurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ by simp) (integrable_const _)
      (ae_of_all _ fun ω ↦ (fourier (T := 1) (τ 0 ω : ℤ)).continuous)
  have hsumm_int : Summable (fun h : ℤ ↦ sampledLinearAutocov P a σSq τ h) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hsumm, hsumm.congr fun _ ↦ (sampledLinearAutocov_neg _ _ _ _ _).symm⟩
  have hF_lim_ae : ∀ᵐ x ∂(haarAddCircle (T := 1)), Tendsto (fun n ↦ renewalFejerFn P τ n x) atTop
      (𝓝 ((1 - ‖φ x‖ ^ 2) / ‖1 - φ x‖ ^ 2)) := by
    filter_upwards [hφ_ae] with x hx
    refine (tendsto_cesaro_geom_re hx).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    dsimp only
    rw [congrFun hφ_def x, ← renewal_fejer_kernel_eq hτ_indep hτ_ident hτ_meas hn x]
    rfl
  have hRHS_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (σSq⁻¹ *
      ∑ j ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1),
        (1 - |(j : ℝ)| / n) * sampledLinearAutocov P a σSq τ j))
      atTop (𝓝 (ENNReal.ofReal (σSq⁻¹ * ∑' h : ℤ, sampledLinearAutocov P a σSq τ h))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_fejer_sampledLinearAutocov hsumm_int).const_mul _)
  have hliminf_lhs := lintegral_fatou_liminf_le (haarAddCircle (T := 1)) A
    (renewalFejerFn P τ) (fun n ↦ (continuous_renewal_fejer_fn hτ_meas n).measurable)
    (fun x ↦ (1 - ‖φ x‖ ^ 2) / ‖1 - φ x‖ ^ 2) hF_lim_ae
  have hliminf_rhs :
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * renewalFejerFn P τ n x)
        ∂(haarAddCircle (T := 1))) atTop =
      ENNReal.ofReal (σSq⁻¹ * ∑' h : ℤ, sampledLinearAutocov P a σSq τ h) := by
    refine (hRHS_lim.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)).liminf_eq
    exact (renewal_fejer_lintegral_eq hσ hτ_indep hτ_ident hτ_meas A hA_four hn).symm
  have hpos_enn : 0 < ENNReal.ofReal (σSq⁻¹ * ∑' h : ℤ, sampledLinearAutocov P a σSq τ h) :=
    calc 0 < ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * ((1 - ‖φ x‖ ^ 2) / ‖1 - φ x‖ ^ 2))
              ∂(haarAddCircle (T := 1)) := lintegral_norm_sq_mul_poisson_pos hA_pos hφ_cont hφ_ae
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * renewalFejerFn P τ n x)
              ∂(haarAddCircle (T := 1))) atTop := hliminf_lhs
      _ = ENNReal.ofReal (σSq⁻¹ * ∑' h : ℤ, sampledLinearAutocov P a σSq τ h) := hliminf_rhs
  rw [ENNReal.ofReal_pos] at hpos_enn
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hσ)).mp hpos_enn

/-- Ultimate positivity and positive symmetric partial autocovariance sum for a long-memory causal
linear process with innovation variance $\sigma^2 > 0$ sampled at i.i.d. positive integer renewal
times $\tau_i \ge 1$: there exists $m \ge 1$ such that $\sigma_X(h) > 0$ for all $|h| \ge m - 1$
and $\sum_{j = -m}^m \sigma_Y(j) > 0$. -/
theorem lemma2_part_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℕ → ℝ} {d C_d σSq : ℝ} (ha : IsLongMemoryFilter a d C_d) (hσ : 0 < σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i)) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ h : ℤ, (m : ℤ) - 1 ≤ h.natAbs → 0 < linearAutocov a σSq h) ∧
      0 < ∑ j ∈ Finset.Icc (-(m : ℤ)) m, sampledLinearAutocov P a σSq τ j := by
  obtain ⟨m₀, hm₀, hX_pos⟩ := eventually_linearAutocov_pos ha hσ
  have hY_pos : ∀ h : ℤ, (m₀ : ℤ) - 1 ≤ h.natAbs → 0 < sampledLinearAutocov P a σSq τ h :=
    fun h hh ↦ sampledLinearAutocov_pos_of_pos ha.summable_sq hσ.le hτ_pos hτ_meas hX_pos hh
  by_cases hsumm : Summable (fun h : ℕ ↦ sampledLinearAutocov P a σSq τ h)
  · have htsum_pos := sampledLinearAutocov_tsum_pos_aux ha hσ hτ_pos hτ_indep hτ_ident hτ_meas hsumm
    have hsumm_int : Summable (fun h : ℤ ↦ sampledLinearAutocov P a σSq τ h) :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨hsumm, hsumm.congr fun _ ↦ (sampledLinearAutocov_neg _ _ _ _ _).symm⟩
    have hlim : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
        sampledLinearAutocov P a σSq τ j) atTop
        (𝓝 (∑' h : ℤ, sampledLinearAutocov P a σSq τ h)) := by
      let g : ℕ → ℤ → ℝ := fun m j ↦
        if -(m : ℤ) ≤ j ∧ j ≤ (m : ℤ) then sampledLinearAutocov P a σSq τ j else 0
      have hsum_g : ∀ m : ℕ, ∑' j : ℤ, g m j =
          ∑ j ∈ Finset.Icc (-(m : ℤ)) m, sampledLinearAutocov P a σSq τ j := fun m ↦ by
        rw [tsum_eq_sum (s := Finset.Icc (-(m : ℤ)) m) fun j hj ↦ by
          dsimp only [g]; split_ifs with h
          · exfalso; exact hj (Finset.mem_Icc.mpr h)
          · rfl]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_Icc.mp hj; dsimp only [g]; split_ifs <;> [rfl; omega]
      refine (tendsto_tsum_of_dominated_convergence hsumm_int.abs (fun j ↦ ?_) ?_).congr hsum_g
      · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨j.natAbs, fun m hm ↦ by
          dsimp only [g]; split_ifs <;> [rfl; omega]⟩)
      · exact eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by
          dsimp only [g]; split_ifs <;> simp [abs_nonneg]⟩
    obtain ⟨m, hm⟩ :=
      ((hlim.eventually (Ioi_mem_nhds htsum_pos)).and (eventually_ge_atTop m₀)).exists
    exact ⟨m, hm₀.trans hm.2, fun h hh ↦ hX_pos h (by omega), hm.1⟩
  · let B : ℝ := |∑ j ∈ Finset.Icc (-(m₀ : ℤ)) m₀, sampledLinearAutocov P a σSq τ j|
    have htail_div :
        ¬ Summable (fun k : ℕ ↦ sampledLinearAutocov P a σSq τ ((k + (m₀ + 1) : ℕ) : ℤ)) :=
      fun h ↦ hsumm ((summable_nat_add_iff (m₀ + 1)).mp h)
    have htail_nn : ∀ k : ℕ, 0 ≤ sampledLinearAutocov P a σSq τ ((k + (m₀ + 1) : ℕ) : ℤ) :=
      fun k ↦ (hY_pos _ (by rw [Int.natAbs_natCast]; omega)).le
    have hnot_bdd : ¬ BddAbove (Set.range fun N ↦ ∑ k ∈ Finset.range N,
        sampledLinearAutocov P a σSq τ ((k + (m₀ + 1) : ℕ) : ℤ)) :=
      fun h ↦ htail_div
        (summable_of_sum_range_le htail_nn fun N ↦ (Classical.choose_spec h) ⟨N, rfl⟩)
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := not_bddAbove_iff.mp hnot_bdd (B / 2 + 1)
    refine ⟨m₀ + N, by omega, fun h hh ↦ hX_pos h (by omega), ?_⟩
    have hsplit : ∑ j ∈ Finset.Icc (-((m₀ + N : ℕ) : ℤ)) ((m₀ + N : ℕ) : ℤ),
        sampledLinearAutocov P a σSq τ j =
        ∑ j ∈ Finset.Icc (-(m₀ : ℤ)) m₀, sampledLinearAutocov P a σSq τ j +
          2 * ∑ k ∈ Finset.range N, sampledLinearAutocov P a σSq τ ((k + (m₀ + 1) : ℕ) : ℤ) := by
      rw [sum_Icc_symm, sum_Icc_symm]
      have hIco : Finset.Ico 1 (m₀ + N + 1) = Finset.Ico 1 (m₀ + 1) ∪
          (Finset.range N).map ⟨fun k ↦ k + (m₀ + 1), add_left_injective (m₀ + 1)⟩ := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_map, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ if hx : x < m₀ + 1 then Or.inl ⟨h1, hx⟩
          else Or.inr ⟨x - (m₀ + 1), by omega, by dsimp; omega⟩,
          by rintro (⟨h1, h2⟩ | ⟨k, hk, rfl⟩) <;> dsimp at * <;> omega⟩
      rw [hIco, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range] at hx1 hx2
        obtain ⟨k, _, rfl⟩ := hx2; dsimp at hx1; omega), Finset.sum_map, ← add_assoc,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [Function.Embedding.coeFn_mk]; rw [sampledLinearAutocov_neg]; ring
    rw [hsplit]
    linarith [neg_abs_le (∑ j ∈ Finset.Icc (-(m₀ : ℤ)) m₀, sampledLinearAutocov P a σSq τ j)]

end Lemma2

end Papers.arxiv_2409_09498
