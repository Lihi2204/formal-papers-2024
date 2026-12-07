module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Lo Giudice, Lorenzo Leone, Fedele
   Lizzi, "From classical probability densities to quantum states: quantization of Gaussians for
   arbitrary orderings", arXiv:2411.14043 (v2), https://arxiv.org/abs/2411.14043. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14043.FockOperators
public import PaperLib.Analysis.SymmetricFock.Weyl
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weyl Operator Strong Continuity and Fock Matrix Elements

This module proves strong continuity of `ξ ↦ SymmetricFock.weylOp ξ Ψ` on `ℂ`, defines the
explicit Fock-basis matrix elements `weylMatrixElem ξ n m`, proves the exact overlap identity
`⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ = weylMatrixElem ξ n m`, derives diagonal,
off-diagonal, phase-covariance, continuity, and unit-norm bounds, and establishes vanishing of
radial integrals against off-diagonal Weyl matrix elements, verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14043

open Complex Filter MeasureTheory PaperLib
open scoped InnerProductSpace Topology

/-- Strong continuity of `ξ ↦ SymmetricFock.weylOp ξ Ψ` on `ℂ`. -/
theorem continuous_weylOp_apply (Ψ : SymmetricFock.SymFock ℂ) :
    Continuous (fun ξ : ℂ ↦ SymmetricFock.weylOp ξ Ψ) := by
  have hcomp : Continuous (fun p : ℝ × ℝ ↦
      SymmetricFock.weylOp ((p.1 : ℂ) • (1 : ℂ))
        (SymmetricFock.weylOp ((p.2 : ℂ) • Complex.I) Ψ)) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, y₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hx := Metric.continuousAt_iff.mp
      ((SymmetricFock.continuous_weylOp_line (1 : ℂ)
        (SymmetricFock.weylOp ((y₀ : ℂ) • Complex.I) Ψ)).continuousAt (x := x₀))
      (ε / 2) (half_pos hε)
    have hy := Metric.continuousAt_iff.mp
      ((SymmetricFock.continuous_weylOp_line Complex.I Ψ).continuousAt (x := y₀))
      (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hbd₁⟩ := hx
    obtain ⟨δ₂, hδ₂, hbd₂⟩ := hy
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {p} hp ↦ ?_⟩
    have hpx : dist p.1 x₀ < δ₁ := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
    have hpy : dist p.2 y₀ < δ₂ := (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
    rw [dist_eq_norm]
    have htri := norm_add_le
      (SymmetricFock.weylOp ((p.1 : ℂ) • (1 : ℂ))
        (SymmetricFock.weylOp ((p.2 : ℂ) • Complex.I) Ψ) -
        SymmetricFock.weylOp ((p.1 : ℂ) • (1 : ℂ))
          (SymmetricFock.weylOp ((y₀ : ℂ) • Complex.I) Ψ))
      (SymmetricFock.weylOp ((p.1 : ℂ) • (1 : ℂ))
        (SymmetricFock.weylOp ((y₀ : ℂ) • Complex.I) Ψ) -
        SymmetricFock.weylOp ((x₀ : ℂ) • (1 : ℂ))
          (SymmetricFock.weylOp ((y₀ : ℂ) • Complex.I) Ψ))
    rw [sub_add_sub_cancel] at htri
    refine htri.trans_lt ?_
    have hd₁ : ‖SymmetricFock.weylOp ((p.1 : ℂ) • (1 : ℂ))
        (SymmetricFock.weylOp ((p.2 : ℂ) • Complex.I) Ψ) -
        SymmetricFock.weylOp ((p.1 : ℂ) • (1 : ℂ))
          (SymmetricFock.weylOp ((y₀ : ℂ) • Complex.I) Ψ)‖ < ε / 2 := by
      rw [← map_sub, (SymmetricFock.weylOp _).norm_map, ← dist_eq_norm]
      exact hbd₂ hpy
    have hd₂ : ‖SymmetricFock.weylOp ((p.1 : ℂ) • (1 : ℂ))
        (SymmetricFock.weylOp ((y₀ : ℂ) • Complex.I) Ψ) -
        SymmetricFock.weylOp ((x₀ : ℂ) • (1 : ℂ))
          (SymmetricFock.weylOp ((y₀ : ℂ) • Complex.I) Ψ)‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hbd₁ hpx
    linarith
  have hfun : (fun ξ : ℂ ↦ SymmetricFock.weylOp ξ Ψ) = fun ξ : ℂ ↦
      Complex.exp (Complex.I * ((ξ.re * ξ.im : ℝ) : ℂ)) •
        SymmetricFock.weylOp ((ξ.re : ℂ) • (1 : ℂ))
          (SymmetricFock.weylOp ((ξ.im : ℂ) • Complex.I) Ψ) := by
    funext ξ
    rw [SymmetricFock.weylOp_comp_apply, smul_smul, ← Complex.exp_add]
    have him : (⟪(ξ.re : ℂ) • (1 : ℂ), (ξ.im : ℂ) • Complex.I⟫_ℂ).im = ξ.re * ξ.im := by
      simp [RCLike.inner_apply, Complex.mul_im, mul_comm]
    have hsum : (ξ.re : ℂ) • (1 : ℂ) + (ξ.im : ℂ) • Complex.I = ξ := by
      simp [smul_eq_mul]
    rw [him, hsum, show Complex.I * ((ξ.re * ξ.im : ℝ) : ℂ) +
      (-Complex.I * ((ξ.re * ξ.im : ℝ) : ℂ)) = 0 by ring, Complex.exp_zero, one_smul]
  rw [hfun]
  have hcoord : Continuous (fun ξ : ℂ ↦ (ξ.re, ξ.im)) :=
    Complex.continuous_re.prodMk Complex.continuous_im
  have hphase : Continuous (fun ξ : ℂ ↦
      Complex.exp (Complex.I * ((ξ.re * ξ.im : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.mul Complex.continuous_im)))
  exact continuous_smul.comp (hphase.prodMk (hcomp.comp hcoord))

/-- Explicit Fock-basis matrix element `⟨n | W(ξ) | m⟩` of the Weyl operator `weylOp ξ`. -/
def weylMatrixElem (ξ : ℂ) (n m : ℕ) : ℂ :=
  (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) *
    (Real.sqrt (n.factorial * m.factorial : ℝ) : ℂ) *
    ∑ r ∈ Finset.range (min n m + 1),
      ξ ^ (n - r) * (-star ξ) ^ (m - r) /
        (((n - r).factorial * (m - r).factorial * r.factorial : ℕ) : ℂ)

/-- Unfolding lemma for `weylMatrixElem`. -/
theorem weylMatrixElem_def (ξ : ℂ) (n m : ℕ) :
    weylMatrixElem ξ n m =
      (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) *
        (Real.sqrt (n.factorial * m.factorial : ℝ) : ℂ) *
        ∑ r ∈ Finset.range (min n m + 1),
          ξ ^ (n - r) * (-star ξ) ^ (m - r) /
            (((n - r).factorial * (m - r).factorial * r.factorial : ℕ) : ℂ) := by rfl

private lemma eq_zero_of_hasSum_complex_pow_zero {c : ℕ → ℂ}
    (hc : ∀ z : ℂ, HasSum (fun m : ℕ ↦ c m * z ^ m) 0) (m : ℕ) : c m = 0 := by
  have h2 := (hc 2).summable
  have htend : Tendsto (fun k : ℕ ↦ c k * (2 : ℂ) ^ k) atTop (𝓝 0) :=
    h2.tendsto_cofinite_zero.mono_left Nat.cofinite_eq_atTop.symm.le
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hbd_pow : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖c k‖ ≤ C * (2⁻¹ : ℝ) ^ k := by
    let M : ℝ := max 1 ((Finset.range (B + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ B)⟩
      (fun k ↦ ‖c k * (2 : ℂ) ^ k‖))
    refine ⟨M, by positivity, fun k ↦ ?_⟩
    have hk : ‖c k * (2 : ℂ) ^ k‖ ≤ M := by
      by_cases hlt : k < B + 1
      · exact le_trans
          (Finset.le_sup' (fun j ↦ ‖c j * (2 : ℂ) ^ j‖) (Finset.mem_range.mpr hlt))
          (le_max_right _ _)
      · have hkB := hB k (by omega)
        rw [dist_zero_right] at hkB
        exact hkB.le.trans (le_max_left _ _)
    rw [norm_mul, norm_pow, Complex.norm_ofNat] at hk
    calc
      ‖c k‖ = ‖c k‖ * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k := by
        rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ M * (2⁻¹ : ℝ) ^ k := mul_le_mul_of_nonneg_right hk (by positivity)
  obtain ⟨C, _, hC⟩ := hbd_pow
  have hc_norm : Summable (fun k : ℕ ↦ ‖c k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hC
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htsum : ∀ t : ℝ, t ≠ 0 → ∑' j : ℕ, c (j + m) * (t : ℂ) ^ j = 0 := fun t ht ↦ by
      have hsplit := (hasSum_nat_add_iff' m).mpr (hc (t : ℂ))
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
        sub_zero] at hsplit
      have hne : ((t : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht)
      have hmul := hsplit.mul_right (((t : ℂ) ^ m)⁻¹)
      rw [zero_mul] at hmul
      refine (hmul.congr_fun fun j ↦ ?_).tsum_eq
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have htail : Summable (fun j : ℕ ↦ ‖c (j + 1 + m)‖) :=
      ((summable_nat_add_iff (m + 1)).mpr hc_norm).congr fun j ↦
        congrArg (fun k ↦ ‖c k‖) (by omega)
    let K : ℝ := ∑' j : ℕ, ‖c (j + 1 + m)‖
    have hle : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖c m‖ ≤ t * K := fun t ht0 ht1 ↦ by
      have h0 := htsum t ht0.ne'
      have hsum_j : Summable (fun j : ℕ ↦ c (j + m) * (t : ℂ) ^ j) :=
        Summable.of_norm_bounded ((summable_nat_add_iff m).mpr hc_norm) fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
      rw [hsum_j.tsum_eq_zero_add] at h0
      simp only [Nat.zero_add, pow_zero, mul_one] at h0
      have hcm := eq_neg_of_add_eq_zero_left h0
      have hbd : ∀ j : ℕ,
          ‖c (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ ≤ t * ‖c (j + 1 + m)‖ := fun j ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ',
          mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)) ht0.le
      have hss : Summable (fun j : ℕ ↦ ‖c (j + 1 + m) * (t : ℂ) ^ (j + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd (htail.mul_left t)
      calc
        ‖c m‖ = ‖∑' j : ℕ, c (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := by rw [hcm, norm_neg]
        _ ≤ ∑' j : ℕ, ‖c (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := norm_tsum_le_tsum_norm hss
        _ ≤ ∑' j : ℕ, t * ‖c (j + 1 + m)‖ :=
          Summable.tsum_le_tsum hbd hss (htail.mul_left t)
        _ = t * K := tsum_mul_left
    have htend0 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) * K) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const K
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds htend0
      fun (k : ℕ) ↦ hle (((k : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))

/-- Exact Fock-basis matrix element of the Weyl operator `weylOp ξ`. -/
theorem inner_fockKet_weylOp_fockKet (ξ : ℂ) (n m : ℕ) :
    ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ = weylMatrixElem ξ n m := by
  let a : ℕ → ℂ := fun k ↦
    ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet k)⟫_ℂ / (Real.sqrt (k.factorial : ℝ) : ℂ)
  let b : ℕ → ℂ := fun k ↦ weylMatrixElem ξ n k / (Real.sqrt (k.factorial : ℝ) : ℂ)
  have hsqrt_ne : ∀ k : ℕ, (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 := fun k ↦ by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)).ne'
  have ha_hasSum : ∀ z : ℂ, HasSum (fun k : ℕ ↦ a k * z ^ k)
      ⟪fockKet n, SymmetricFock.weylOp ξ (SymmetricFock.expVec z)⟫_ℂ := fun z ↦ by
    let L : SymmetricFock.SymFock ℂ →L[ℂ] ℂ :=
      (innerSL ℂ (fockKet n)).comp
        (SymmetricFock.weylOp ξ).toContinuousLinearEquiv.toContinuousLinearMap
    have hs := L.hasSum (fockBasis.hasSum_repr (SymmetricFock.expVec z))
    refine hs.congr_fun fun k ↦ ?_
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, innerSL_apply_apply,
      fockBasis_repr_apply, fockBasis_apply, map_smul, smul_eq_mul, inner_fockKet_expVec, a]
    ring
  have hb_hasSum : ∀ z : ℂ, HasSum (fun k : ℕ ↦ b k * z ^ k)
      ⟪fockKet n, SymmetricFock.weylOp ξ (SymmetricFock.expVec z)⟫_ℂ := fun z ↦ by
    let p : ℕ → ℂ := fun k ↦
      if k ≤ n then (n.choose k : ℂ) * ξ ^ (n - k) /
        (Real.sqrt (n.factorial : ℝ) : ℂ) * z ^ k else 0
    let q : ℕ → ℂ := fun l ↦ (-star ξ) ^ l / (l.factorial : ℂ) * z ^ l
    have hp_norm : Summable (fun k : ℕ ↦ ‖p k‖) :=
      summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
        have hkn : ¬ k ≤ n := by simp only [Finset.mem_range] at hk; omega
        simp only [p, hkn, ↓reduceIte, norm_zero]
    have hq_norm : Summable (fun l : ℕ ↦ ‖q l‖) := by
      have hnorm :
          (fun l : ℕ ↦ ‖q l‖) = fun l : ℕ ↦ (‖-star ξ‖ * ‖z‖) ^ l / (l.factorial : ℝ) := by
        ext l; simp [q, mul_pow, div_eq_mul_inv, mul_comm, mul_assoc]
      rw [hnorm]
      exact (NormedSpace.expSeries_div_hasSum_exp (‖-star ξ‖ * ‖z‖)).summable
    have hp_tsum : (∑' k : ℕ, p k) = (z + ξ) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        have hkn : ¬ k ≤ n := by simp only [Finset.mem_range] at hk; omega
        simp only [p, hkn, ↓reduceIte]]
      have hsum : (∑ k ∈ Finset.range (n + 1), p k) =
          (∑ k ∈ Finset.range (n + 1), z ^ k * ξ ^ (n - k) * (n.choose k : ℂ)) /
            (Real.sqrt (n.factorial : ℝ) : ℂ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [p, hkn, ↓reduceIte]
        ring
      rw [hsum, ← add_pow]
    have hq_tsum : (∑' l : ℕ, q l) = Complex.exp (-star ξ * z) := by
      have hq_eq : q = fun l : ℕ ↦ (-star ξ * z) ^ l / (l.factorial : ℂ) := by
        ext l; simp only [q, mul_pow]; ring
      rw [hq_eq, Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (-star ξ * z)).tsum_eq
    have hanti_summ :
        Summable (fun k : ℕ ↦ ∑ kl ∈ Finset.antidiagonal k, p kl.1 * q kl.2) :=
      Summable.of_norm (summable_norm_sum_mul_antidiagonal_of_summable_norm hp_norm hq_norm)
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp_norm hq_norm
    rw [hp_tsum, hq_tsum] at hprod
    have heval : ⟪fockKet n, SymmetricFock.weylOp ξ (SymmetricFock.expVec z)⟫_ℂ =
        (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) *
          (((z + ξ) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) *
            Complex.exp (-star ξ * z)) := by
      rw [SymmetricFock.weylOp_expVec, inner_smul_right, inner_fockKet_expVec]
      have hexp : Complex.exp (-(((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) - ⟪ξ, z⟫_ℂ) =
          (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) * Complex.exp (-star ξ * z) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        simp only [RCLike.inner_apply, starRingEnd_apply]
        push_cast; ring
      rw [hexp]; ring
    have hterm : ∀ k : ℕ, (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) *
        (∑ kl ∈ Finset.antidiagonal k, p kl.1 * q kl.2) = b k * z ^ k := fun k ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p i * q j)]
      have hrange : (∑ r ∈ Finset.range (k + 1), p r * q (k - r)) =
          ∑ r ∈ Finset.range (min n k + 1), p r * q (k - r) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right n k)))
          fun r hr1 hr2 ↦ ?_
        have hrn : ¬ r ≤ n := by
          simp only [Finset.mem_range, not_lt] at hr1 hr2
          omega
        simp [p, hrn]
      rw [hrange]
      have hsum_eq : (∑ r ∈ Finset.range (min n k + 1), p r * q (k - r)) =
          (Real.sqrt (n.factorial : ℝ) : ℂ) *
            (∑ r ∈ Finset.range (min n k + 1), ξ ^ (n - r) * (-star ξ) ^ (k - r) /
              (((n - r).factorial * (k - r).factorial * r.factorial : ℕ) : ℂ)) * z ^ k := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le_min : r ≤ min n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hrn : r ≤ n := hr_le_min.trans (min_le_left n k)
        have hrk : r ≤ k := hr_le_min.trans (min_le_right n k)
        simp only [p, hrn, ↓reduceIte, q]
        have hch : (n.choose r : ℂ) * (r.factorial : ℂ) * ((n - r).factorial : ℂ) =
            (n.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrn
        have hnsq : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) =
            (n.factorial : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n.factorial)
        have hr_ne : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
        have hnr_ne : ((n - r).factorial : ℂ) ≠ 0 := by
          exact_mod_cast (n - r).factorial_ne_zero
        have hkr_ne : ((k - r).factorial : ℂ) ≠ 0 := by
          exact_mod_cast (k - r).factorial_ne_zero
        have hchoose : (n.choose r : ℂ) =
            (n.factorial : ℂ) / ((r.factorial : ℂ) * ((n - r).factorial : ℂ)) := by
          field_simp [hr_ne, hnr_ne]; linear_combination hch
        have hz : z ^ r * z ^ (k - r) = z ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hrk]
        rw [hchoose, ← hnsq]
        push_cast
        field_simp [hsqrt_ne n, hr_ne, hnr_ne, hkr_ne]
        rw [show z ^ k = z ^ r * z ^ (k - r) from hz.symm]
        ring
      rw [hsum_eq]
      have hkm : (Real.sqrt (n.factorial * k.factorial : ℝ) : ℂ) =
          (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (k.factorial : ℝ) : ℂ) := by
        exact_mod_cast Real.sqrt_mul (Nat.cast_nonneg n.factorial) (k.factorial : ℝ)
      simp only [b, weylMatrixElem_def]
      rw [hkm]
      field_simp [hsqrt_ne k]
    rw [heval, hprod]
    have hmul := (hanti_summ.hasSum.mul_left (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ))
    exact hmul.congr_fun fun k ↦ (hterm k).symm
  have hdiff : ∀ z : ℂ, HasSum (fun k : ℕ ↦ (a k - b k) * z ^ k) 0 := fun z ↦ by
    simpa [sub_mul, sub_self] using (ha_hasSum z).sub (hb_hasSum z)
  have h0 := eq_zero_of_hasSum_complex_pow_zero hdiff m
  have hab : a m = b m := sub_eq_zero.mp h0
  dsimp [a, b] at hab
  exact (div_left_inj₀ (hsqrt_ne m)).mp hab

/-- Continuity of the Weyl Fock matrix element `ξ ↦ weylMatrixElem ξ n m`. -/
theorem continuous_weylMatrixElem (n m : ℕ) :
    Continuous (fun ξ : ℂ ↦ weylMatrixElem ξ n m) := by
  have h : (fun ξ : ℂ ↦ weylMatrixElem ξ n m) =
      fun ξ : ℂ ↦ ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ :=
    funext fun ξ ↦ (inner_fockKet_weylOp_fockKet ξ n m).symm
  rw [h]
  exact continuous_const.inner (continuous_weylOp_apply (fockKet m))

/-- Weyl matrix element at `ξ = 0` is the Kronecker delta `δ_{n, m}`. -/
@[simp] theorem weylMatrixElem_zero (n m : ℕ) :
    weylMatrixElem 0 n m = if n = m then 1 else 0 := by
  rw [← inner_fockKet_weylOp_fockKet, SymmetricFock.weylOp_zero]
  simp

/-- Adjoint relation for Weyl operator matrix inner products. -/
theorem inner_weylOp_symm (ξ : ℂ) (Φ Ψ : SymmetricFock.SymFock ℂ) :
    ⟪Φ, SymmetricFock.weylOp ξ Ψ⟫_ℂ = ⟪SymmetricFock.weylOp (-ξ) Φ, Ψ⟫_ℂ := by
  rw [← (SymmetricFock.weylOp ξ).inner_map_map (SymmetricFock.weylOp (-ξ) Φ) Ψ,
    ← SymmetricFock.weylOp_symm, (SymmetricFock.weylOp ξ).apply_symm_apply]

/-- Conjugate transpose symmetry of `weylMatrixElem`: `W(-ξ)_{m,n} = conj (W(ξ)_{n,m})`. -/
theorem weylMatrixElem_neg_swap (ξ : ℂ) (n m : ℕ) :
    weylMatrixElem (-ξ) m n = star (weylMatrixElem ξ n m) := by
  rw [← inner_fockKet_weylOp_fockKet, ← inner_fockKet_weylOp_fockKet, inner_weylOp_symm,
    neg_neg, ← starRingEnd_apply, inner_conj_symm]

/-- Diagonal Fock matrix element of `weylOp ξ`. -/
theorem weylMatrixElem_diag (ξ : ℂ) (n : ℕ) :
    weylMatrixElem ξ n n =
      (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) *
        ∑ i ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ i / (i.factorial : ℂ)) * (Nat.choose n i : ℂ) *
            ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i := by
  rw [weylMatrixElem_def, min_self, ← Finset.sum_range_reflect]
  have hnsq : (Real.sqrt (n.factorial * n.factorial : ℝ) : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Real.sqrt_mul_self (Nat.cast_nonneg n.factorial)
  rw [hnsq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hin]
  have hξ : ξ ^ i * (-star ξ) ^ i = (-1 : ℂ) ^ i * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i := by
    rw [show (-star ξ) = (-1 : ℂ) * star ξ by ring, mul_pow, mul_left_comm, ← mul_pow,
      ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hi_ne : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hni_ne : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  rw [hξ]
  simp only [Nat.cast_mul]
  field_simp [hi_ne, hni_ne]
  linear_combination ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i * hch.symm

/-- Off-diagonal Fock matrix element `weylMatrixElem ξ (m + k) m` with factor `ξ ^ k`. -/
theorem weylMatrixElem_add_left (ξ : ℂ) (m k : ℕ) :
    weylMatrixElem ξ (m + k) m =
      (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) *
        (Real.sqrt ((m + k).factorial * m.factorial : ℝ) : ℂ) * ξ ^ k *
        ∑ i ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ i * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i /
            ((i.factorial * (i + k).factorial * (m - i).factorial : ℕ) : ℂ) := by
  rw [weylMatrixElem_def, min_eq_right (Nat.le_add_right m k), ← Finset.sum_range_reflect]
  rw [mul_assoc _ (ξ ^ k)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : m + 1 - 1 - i = m - i := by omega
  have h2 : m - (m - i) = i := Nat.sub_sub_self him
  have h3 : m + k - (m - i) = i + k := by omega
  rw [h1, h2, h3, pow_add ξ i k, show (-star ξ) ^ i = (-1 : ℂ) ^ i * (star ξ) ^ i by
    rw [show (-star ξ) = (-1 : ℂ) * star ξ by ring, mul_pow]]
  have hξ : ξ ^ i * ξ ^ k * ((-1 : ℂ) ^ i * star ξ ^ i) =
      ξ ^ k * ((-1 : ℂ) ^ i * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) := by
    calc
      ξ ^ i * ξ ^ k * ((-1 : ℂ) ^ i * star ξ ^ i)
        = ξ ^ k * ((-1 : ℂ) ^ i * (ξ * star ξ) ^ i) := by rw [mul_pow]; ring
      _ = ξ ^ k * ((-1 : ℂ) ^ i * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hξ, mul_div_assoc']
  congr 2
  ring

/-- Phase covariance of `weylMatrixElem` under unit-circle rotation `ξ ↦ u * ξ`. -/
theorem weylMatrixElem_unit_mul (u : ℂ) (hu : ‖u‖ = 1) (ξ : ℂ) (n m : ℕ) :
    weylMatrixElem (u * ξ) n m = u ^ ((n : ℤ) - (m : ℤ)) * weylMatrixElem ξ n m := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hustar : star u = u⁻¹ := by
    have hmul : u * star u = 1 := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
        Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  rw [weylMatrixElem_def, weylMatrixElem_def, norm_mul, hu, one_mul]
  rw [mul_left_comm (u ^ ((n : ℤ) - (m : ℤ)))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrn : r ≤ n := hr_le.trans (min_le_left n m)
  have hrm : r ≤ m := hr_le.trans (min_le_right n m)
  rw [mul_pow, star_mul', hustar, show -(u⁻¹ * star ξ) = u⁻¹ * (-star ξ) by ring, mul_pow]
  have hpow : u ^ (n - r) * (u⁻¹) ^ (m - r) = u ^ ((n : ℤ) - (m : ℤ)) := by
    rw [← zpow_natCast u (n - r), ← zpow_natCast u⁻¹ (m - r), inv_zpow,
      ← zpow_neg u (m - r : ℕ), ← zpow_add₀ hu_ne]
    congr 1
    omega
  rw [mul_div_assoc', ← mul_assoc (u ^ ((n : ℤ) - (m : ℤ))), ← hpow]
  ring

/-- Unit bound on the Weyl Fock matrix element `‖weylMatrixElem ξ n m‖ ≤ 1`. -/
theorem norm_weylMatrixElem_le_one (ξ : ℂ) (n m : ℕ) : ‖weylMatrixElem ξ n m‖ ≤ 1 := by
  rw [← inner_fockKet_weylOp_fockKet]
  calc
    ‖⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ‖
      ≤ ‖fockKet n‖ * ‖SymmetricFock.weylOp ξ (fockKet m)‖ := norm_inner_le_norm _ _
    _ = 1 := by simp only [(SymmetricFock.weylOp ξ).norm_map, norm_fockKet, mul_one]

/-- Off-diagonal radial integrals against Weyl matrix elements vanish. -/
theorem integral_radial_mul_inner_fockKet_weylOp_eq_zero {n m : ℕ} (hnm : n ≠ m)
    (F : ℝ → ℂ) (hF : MeasureTheory.Integrable (fun ξ : ℂ ↦ F ‖ξ‖)) :
    (∫ ξ : ℂ, F ‖ξ‖ * ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ) = 0 := by
  let d : ℤ := (n : ℤ) - (m : ℤ)
  have hd_ne : d ≠ 0 := by omega
  let θ : ℝ := Real.pi / (d : ℝ)
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_pow : u ^ d = -1 := by
    dsimp [u]
    rw [← Complex.exp_int_mul]
    have harg : (d : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      have hdc : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
      dsimp [θ]
      push_cast
      field_simp [hdc]
    rw [harg, Complex.exp_pi_mul_I]
  let R : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun ξ ↦ u * ξ
      invFun := fun ξ ↦ star u * ξ
      left_inv := fun ξ ↦ by
        dsimp only
        have h : star u * u = 1 := by
          rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu,
            one_pow, Complex.ofReal_one]
        rw [← mul_assoc, h, one_mul]
      right_inv := fun ξ ↦ by
        dsimp only
        have h : u * star u = 1 := by
          rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
            Complex.ofReal_one]
        rw [← mul_assoc, h, one_mul]
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun r ξ ↦ by
        change u * ((r : ℂ) * ξ) = (r : ℂ) * (u * ξ); ring
      norm_map' := fun ξ ↦ by change ‖u * ξ‖ = ‖ξ‖; rw [norm_mul, hu, one_mul] }
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  let g : ℂ → ℂ := fun ξ ↦ F ‖ξ‖ * ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ
  have hg_cont :
      Continuous (fun ξ : ℂ ↦ ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ) :=
    continuous_const.inner (continuous_weylOp_apply (fockKet m))
  have hg_int : Integrable g := by
    refine hF.norm.mono' (hF.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, inner_fockKet_weylOp_fockKet]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylMatrixElem_le_one ξ n m)
  have hrot : (∫ ξ : ℂ, g ξ) = -∫ ξ : ℂ, g ξ := by
    calc
      (∫ ξ : ℂ, g ξ) =
          ∫ ξ : ℂ, g (R ξ) := (hmp.integral_comp' (f := R.toHomeomorph.toMeasurableEquiv) g).symm
      _ = ∫ ξ : ℂ, -g ξ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        change F ‖u * ξ‖ * ⟪fockKet n, SymmetricFock.weylOp (u * ξ) (fockKet m)⟫_ℂ =
          -(F ‖ξ‖ * ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ)
        rw [norm_mul, hu, one_mul, inner_fockKet_weylOp_fockKet, inner_fockKet_weylOp_fockKet,
          weylMatrixElem_unit_mul u hu ξ n m, hu_pow]
        ring
      _ = -∫ ξ : ℂ, g ξ := integral_neg g
  have hadd : (∫ ξ : ℂ, g ξ) + (∫ ξ : ℂ, g ξ) = 0 := by
    calc
      (∫ ξ : ℂ, g ξ) + (∫ ξ : ℂ, g ξ) = (∫ ξ : ℂ, g ξ) + (∫ ξ : ℂ, -g ξ) := by
        nth_rw 2 [hrot]; rw [integral_neg]
      _ = ∫ ξ : ℂ, g ξ + (-g ξ) := (integral_add hg_int hg_int.neg).symm
      _ = 0 := by simp
  exact mul_eq_zero.mp
    (by linear_combination hadd : (2 : ℂ) * (∫ ξ : ℂ, g ξ) = 0) |>.resolve_left two_ne_zero

/-! ### 2. Cahill-Glauber `s`-Ordered Second-Derivative Generator Identity -/

private lemma annihilOp_smul_scalar (c : ℂ) {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    SymmetricFock.annihilOp c ⟨Ψ, hΨ⟩ =
      star c • SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩ := by
  have hL : ∀ n : ℕ, SymmetricFock.annihilOp c ⟨Ψ, hΨ⟩ n =
      SymmetricFock.annihilSector n c (Ψ (n + 1)) := fun n ↦
    SymmetricFock.annihilOp_apply c ⟨Ψ, hΨ⟩ n
  have hR : ∀ n : ℕ, SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩ n =
      SymmetricFock.annihilSector n (1 : ℂ) (Ψ (n + 1)) := fun n ↦
    SymmetricFock.annihilOp_apply (1 : ℂ) ⟨Ψ, hΨ⟩ n
  refine lp.ext (funext fun n ↦ ?_)
  change SymmetricFock.annihilOp c ⟨Ψ, hΨ⟩ n =
    (star c • SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩) n
  have hsec : SymmetricFock.annihilSector n c (Ψ (n + 1)) =
      (star c • SymmetricFock.annihilSector n (1 : ℂ)) (Ψ (n + 1)) := by
    have hs := SymmetricFock.annihilSector_smul_vec n c (1 : ℂ)
    rw [smul_eq_mul, mul_one] at hs
    rw [hs, Complex.star_def]
  rw [hL n, lp.coeFn_smul, Pi.smul_apply, hR n, hsec, smul_apply]

private lemma createOp_smul_scalar (c : ℂ) {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    SymmetricFock.createOp c ⟨Ψ, hΨ⟩ =
      c • SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ⟩ := by
  have hL0 : SymmetricFock.createOp c ⟨Ψ, hΨ⟩ 0 = 0 :=
    SymmetricFock.createOp_apply_zero c ⟨Ψ, hΨ⟩
  have hR0 : SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ⟩ 0 = 0 :=
    SymmetricFock.createOp_apply_zero (1 : ℂ) ⟨Ψ, hΨ⟩
  have hLs : ∀ m : ℕ, SymmetricFock.createOp c ⟨Ψ, hΨ⟩ (m + 1) =
      SymmetricFock.createSector m c (Ψ m) := fun m ↦
    SymmetricFock.createOp_apply_succ c ⟨Ψ, hΨ⟩ m
  have hRs : ∀ m : ℕ, SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ⟩ (m + 1) =
      SymmetricFock.createSector m (1 : ℂ) (Ψ m) := fun m ↦
    SymmetricFock.createOp_apply_succ (1 : ℂ) ⟨Ψ, hΨ⟩ m
  refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero =>
    change SymmetricFock.createOp c ⟨Ψ, hΨ⟩ 0 =
      (c • SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ⟩) 0
    rw [hL0, lp.coeFn_smul, Pi.smul_apply, hR0, smul_zero]
  | succ m =>
    change SymmetricFock.createOp c ⟨Ψ, hΨ⟩ (m + 1) =
      (c • SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ⟩) (m + 1)
    have hsec : SymmetricFock.createSector m c (Ψ m) =
        (c • SymmetricFock.createSector m (1 : ℂ)) (Ψ m) := by
      have hs := SymmetricFock.createSector_smul_vec m c (1 : ℂ)
      rw [smul_eq_mul, mul_one] at hs
      rw [hs]
    rw [hLs m, lp.coeFn_smul, Pi.smul_apply, hRs m, hsec, smul_apply]

/-- Scaling law for `SymmetricFock.antiFieldOp c` in terms of `createOp 1` and `annihilOp 1`. -/
theorem antiFieldOp_smul_scalar (c : ℂ) {Ψ : SymmetricFock.SymFock ℂ}
    (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    SymmetricFock.antiFieldOp c ⟨Ψ, hΨ⟩ =
      c • SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ⟩ -
        star c • SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩ := by
  have h0 : SymmetricFock.antiFieldOp c ⟨Ψ, hΨ⟩ =
      SymmetricFock.createOp c ⟨Ψ, hΨ⟩ - SymmetricFock.annihilOp c ⟨Ψ, hΨ⟩ :=
    SymmetricFock.antiFieldOp_apply c ⟨Ψ, hΨ⟩
  rw [h0, createOp_smul_scalar c hΨ, annihilOp_smul_scalar c hΨ]

/-- Directional derivative of `t ↦ ⟨Φ, W(t • f) Ψ⟩` along any ray `f : ℂ`. -/
theorem hasDerivAt_inner_weylOp_line (f : ℂ) (Φ : SymmetricFock.SymFock ℂ)
    {Ψ : SymmetricFock.SymFock ℂ} (hΨ : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain)
    (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪Φ, SymmetricFock.weylOp ((t : ℂ) • f) Ψ⟫_ℂ)
      ⟪Φ, SymmetricFock.weylOp ((t₀ : ℂ) • f)
        (SymmetricFock.antiFieldOp f ⟨Ψ, hΨ⟩)⟫_ℂ t₀ :=
  (((innerSL ℂ Φ).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t₀
    (SymmetricFock.hasDerivAt_weylOp_line f ⟨Ψ, hΨ⟩ t₀)

private lemma secondDeriv_cgLine (s : ℝ) (f : ℂ) {Φ Ψ : SymmetricFock.SymFock ℂ}
    (hΦ : Φ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain)
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain) :
    deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦
        Complex.exp (((s / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
          ⟪Φ, SymmetricFock.weylOp ((x : ℂ) • f) Ψ⟫_ℂ) t) 0 =
      (s : ℂ) * ⟪Φ, Ψ⟫_ℂ -
        ⟪SymmetricFock.antiFieldOp f ⟨Φ, hΦ⟩,
          SymmetricFock.antiFieldOp f
            ⟨Ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩⟫_ℂ := by
  have hΨ_ns : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ
  let AΨ : SymmetricFock.SymFock ℂ := SymmetricFock.antiFieldOp f ⟨Ψ, hΨ_ns⟩
  have hAΨ_ns : AΨ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.antiFieldOp_mem_numberOpSqrt_domain f hΨ
  let u : ℝ → ℂ := fun t ↦ Complex.exp (((s / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
  let v : ℝ → ℂ := fun t ↦ ⟪Φ, SymmetricFock.weylOp ((t : ℂ) • f) Ψ⟫_ℂ
  let v' : ℝ → ℂ := fun t ↦ ⟪Φ, SymmetricFock.weylOp ((t : ℂ) • f) AΨ⟫_ℂ
  have hu : ∀ t : ℝ, HasDerivAt u (((s : ℂ) * (t : ℂ)) * u t) t := fun t ↦ by
    have ht : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hsq : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (t : ℂ) ^ 1 * 1) t := ht.pow 2
    have harg : HasDerivAt (fun x : ℝ ↦ ((s / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)
        ((s : ℂ) * (t : ℂ)) t := by
      convert hsq.const_mul ((s / 2 : ℝ) : ℂ) using 1
      push_cast
      ring
    have hexp : HasDerivAt u (u t * ((s : ℂ) * (t : ℂ))) t := harg.cexp
    convert hexp using 1
    ring
  have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦
    hasDerivAt_inner_weylOp_line f Φ hΨ_ns t
  have h1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ u x * v x)
      ((t : ℂ) * ((s : ℂ) * u t * v t) + u t * v' t) t := fun t ↦ by
    convert (hu t).mul (hv t) using 1
    ring
  have hderiv1 : (fun t : ℝ ↦ deriv (fun x : ℝ ↦ u x * v x) t) =
      fun t : ℝ ↦ (t : ℂ) * ((s : ℂ) * u t * v t) + u t * v' t :=
    funext fun t ↦ (h1 t).deriv
  have hv'0 : HasDerivAt v' (⟪Φ, SymmetricFock.antiFieldOp f ⟨AΨ, hAΨ_ns⟩⟫_ℂ) 0 := by
    simpa only [v', Complex.ofReal_zero, zero_smul, SymmetricFock.weylOp_zero,
      LinearIsometryEquiv.coe_refl, id_eq] using hasDerivAt_inner_weylOp_line f Φ hAΨ_ns 0
  have hpart1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((s : ℂ) * u t * v t))
      ((s : ℂ) * ⟪Φ, Ψ⟫_ℂ) 0 := by
    have ht0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have huv0 : HasDerivAt (fun t : ℝ ↦ u t * v t) ((s : ℂ) * 0 * u 0 * v 0 + u 0 * v' 0) 0 :=
      (hu 0).mul (hv 0)
    have hsuv : HasDerivAt (fun t : ℝ ↦ (s : ℂ) * (u t * v t))
        ((s : ℂ) * ((s : ℂ) * 0 * u 0 * v 0 + u 0 * v' 0)) 0 :=
      huv0.const_mul (s : ℂ)
    convert ht0.mul hsuv using 1
    · funext t; change (t : ℂ) * ((s : ℂ) * u t * v t) = (t : ℂ) * ((s : ℂ) * (u t * v t)); ring
    · dsimp only [u, v]
      rw [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, Complex.exp_zero, zero_smul,
        SymmetricFock.weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq]
      ring
  have hpart2 : HasDerivAt (fun t : ℝ ↦ u t * v' t)
      (-⟪SymmetricFock.antiFieldOp f ⟨Φ, hΦ⟩, AΨ⟫_ℂ) 0 := by
    have hadj : ⟪Φ, SymmetricFock.antiFieldOp f ⟨AΨ, hAΨ_ns⟩⟫_ℂ =
        -⟪SymmetricFock.antiFieldOp f ⟨Φ, hΦ⟩, AΨ⟫_ℂ :=
      (neg_eq_iff_eq_neg.mpr
        (SymmetricFock.inner_antiFieldOp_left f ⟨Φ, hΦ⟩ ⟨AΨ, hAΨ_ns⟩)).symm
    convert (hu 0).mul hv'0 using 1
    simp only [u, Complex.ofReal_zero, sq, mul_zero, Complex.exp_zero, zero_mul, one_mul,
      zero_add, hadj]
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((s : ℂ) * u t * v t) + u t * v' t)
      ((s : ℂ) * ⟪Φ, Ψ⟫_ℂ + (-⟪SymmetricFock.antiFieldOp f ⟨Φ, hΦ⟩, AΨ⟫_ℂ)) 0 :=
    hpart1.add hpart2
  rw [hderiv1, hderiv2.deriv]
  ring

private lemma inner_createOp_eq_inner_annihilOp_add {Φ Ψ : SymmetricFock.SymFock ℂ}
    (hΦ : Φ ∈ (SymmetricFock.numberOp (H := ℂ)).domain)
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain) :
    ⟪SymmetricFock.createOp (1 : ℂ)
        ⟨Φ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ⟩,
      SymmetricFock.createOp (1 : ℂ)
        ⟨Ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩⟫_ℂ -
      ⟪SymmetricFock.annihilOp (1 : ℂ)
        ⟨Φ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ⟩,
      SymmetricFock.annihilOp (1 : ℂ)
        ⟨Ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩⟫_ℂ =
      ⟪Φ, Ψ⟫_ℂ := by
  have hΦ_ns : Φ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ
  have hΨ_ns : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ
  have h_a_Ψ : SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩ ∈
      (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ
  have h_c_Ψ : SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩ ∈
      (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.createOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ
  have h1 : ⟪SymmetricFock.createOp (1 : ℂ) ⟨Φ, hΦ_ns⟩,
      SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩⟫_ℂ =
      ⟪Φ, SymmetricFock.annihilOp (1 : ℂ)
        ⟨SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩, h_c_Ψ⟩⟫_ℂ :=
    SymmetricFock.createOp_isFormalAdjoint_annihilOp (1 : ℂ)
      ⟨Φ, hΦ_ns⟩ ⟨SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩, h_c_Ψ⟩
  have h2 : ⟪SymmetricFock.annihilOp (1 : ℂ) ⟨Φ, hΦ_ns⟩,
      SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩⟫_ℂ =
      ⟪Φ, SymmetricFock.createOp (1 : ℂ)
        ⟨SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩, h_a_Ψ⟩⟫_ℂ :=
    SymmetricFock.annihilOp_isFormalAdjoint_createOp (1 : ℂ)
      ⟨Φ, hΦ_ns⟩ ⟨SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩, h_a_Ψ⟩
  have hccr := SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp (1 : ℂ) (1 : ℂ) hΨ
  have hone : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = (1 : ℂ) := by simp
  rw [hone, one_smul] at hccr
  rw [h1, h2, ← inner_sub_right, hccr]

/-- Second-derivative generator identity for Cahill-Glauber `s`-ordered quantization of `z z̄`
(`submission.tex:342, 526`):
`-(1/4) (d²/dt²|_{0} e^{(s/2)t²} ⟨Φ, W(t) Ψ⟩ + d²/dt²|_{0} e^{(s/2)t²} ⟨Φ, W(it) Ψ⟩)`
equals `((1 + s)/2) ⟨aΦ, aΨ⟩ + ((1 - s)/2) ⟨a†Φ, a†Ψ⟩`. -/
theorem cgOrdering_secondDeriv_sum (s : ℝ) {Φ Ψ : SymmetricFock.SymFock ℂ}
    (hΦ : Φ ∈ (SymmetricFock.numberOp (H := ℂ)).domain)
    (hΨ : Ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain) :
    -(1 / 4 : ℂ) *
        (deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦
            Complex.exp (((s / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
              ⟪Φ, SymmetricFock.weylOp (x : ℂ) Ψ⟫_ℂ) t) 0 +
          deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦
            Complex.exp (((s / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
              ⟪Φ, SymmetricFock.weylOp ((x : ℂ) * Complex.I) Ψ⟫_ℂ) t) 0) =
      (((1 + s) / 2 : ℝ) : ℂ) *
          ⟪SymmetricFock.annihilOp (1 : ℂ)
              ⟨Φ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ⟩,
            SymmetricFock.annihilOp (1 : ℂ)
              ⟨Ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩⟫_ℂ +
        (((1 - s) / 2 : ℝ) : ℂ) *
          ⟪SymmetricFock.createOp (1 : ℂ)
              ⟨Φ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ⟩,
            SymmetricFock.createOp (1 : ℂ)
              ⟨Ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ⟩⟫_ℂ := by
  have hΦ_ns : Φ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΦ
  have hΨ_ns : Ψ ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hΨ
  have hd1 := secondDeriv_cgLine s (1 : ℂ) hΦ_ns hΨ
  have hdI := secondDeriv_cgLine s Complex.I hΦ_ns hΨ
  simp only [smul_eq_mul, mul_one] at hd1 hdI
  rw [hd1, hdI]
  have haf1_Φ : SymmetricFock.antiFieldOp (1 : ℂ) ⟨Φ, hΦ_ns⟩ =
      SymmetricFock.createOp (1 : ℂ) ⟨Φ, hΦ_ns⟩ -
        SymmetricFock.annihilOp (1 : ℂ) ⟨Φ, hΦ_ns⟩ :=
    SymmetricFock.antiFieldOp_apply (1 : ℂ) ⟨Φ, hΦ_ns⟩
  have haf1_Ψ : SymmetricFock.antiFieldOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩ =
      SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩ -
        SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩ :=
    SymmetricFock.antiFieldOp_apply (1 : ℂ) ⟨Ψ, hΨ_ns⟩
  have hafI_Φ : SymmetricFock.antiFieldOp Complex.I ⟨Φ, hΦ_ns⟩ =
      Complex.I • (SymmetricFock.createOp (1 : ℂ) ⟨Φ, hΦ_ns⟩ +
        SymmetricFock.annihilOp (1 : ℂ) ⟨Φ, hΦ_ns⟩) := by
    rw [antiFieldOp_smul_scalar Complex.I hΦ_ns]
    simp only [Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add, smul_add]
  have hafI_Ψ : SymmetricFock.antiFieldOp Complex.I ⟨Ψ, hΨ_ns⟩ =
      Complex.I • (SymmetricFock.createOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩ +
        SymmetricFock.annihilOp (1 : ℂ) ⟨Ψ, hΨ_ns⟩) := by
    rw [antiFieldOp_smul_scalar Complex.I hΨ_ns]
    simp only [Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add, smul_add]
  rw [haf1_Φ, haf1_Ψ, hafI_Φ, hafI_Ψ, inner_smul_left, inner_smul_right]
  have hII : (starRingEnd ℂ) Complex.I * Complex.I = 1 := by
    rw [Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  rw [← mul_assoc, hII, one_mul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_add_left, inner_add_right, inner_add_right]
  have hccr := inner_createOp_eq_inner_annihilOp_add hΦ hΨ
  rw [← hccr]
  push_cast
  ring

end Papers.arxiv_2411_14043
