module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Vishnu Namboothiri K, "Some
   asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2411.11890,
   https://arxiv.org/abs/2411.11890. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11890.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Papers.arxiv_2411_11890.CorrelationEstimates
import Papers.arxiv_2411_11890.MomentEstimates

/-!
# Asymptotic Correlation Formulae for Cohen–Ramanujan Expansions (`arXiv:2411.11890`)

This module proves the main asymptotic correlation theorems of Chandran–Namboothiri
(`arXiv:2411.11890`):

- **Theorem 1.1**: `summable_mul_kleeTotient_of_summable_genGcd`,
  `tendsto_inv_mul_sum_mul_self`, and `isEquivalent_sum_mul_self`, establishing
  $\sum_{n \le N} f(n) g(n) \sim N \sum_{r=1}^\infty \widehat{f}(r) \widehat{g}(r) \Phi_s(r^s)$
  together with `not_summable_literal_theo1_hyp_const_one` documenting the index typo
  $|\widehat{f}(k) \widehat{g}(k)|$ vs.\ $|\widehat{f}(r) \widehat{g}(k)|$ in the theorem
  statement.
- **Theorem 1.2**: `summable_mul_cohenRamanujanSum_of_summable_rpow`,
  `tendsto_inv_mul_sum_mul_shift`, and `isEquivalent_sum_mul_shift`, establishing
  $\sum_{n \le N} f(n) g(n + h) \sim N \sum_{r=1}^\infty \widehat{f}(r) \widehat{g}(r) c_r^s(h)$.

The divisor-sum application (Corollary 3.4) is formalized in
`Papers.arxiv_2411_11890.Corollaries`.
-/

public section

namespace Papers.arxiv_2411_11890

open Filter Finset PaperLib
open scoped Topology Asymptotics

/-! ### Theorem 1.1: Unshifted Product Asymptotic -/

section Theorem11

private def pnatIcc (U : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 U).subtype fun r ↦ 0 < r

private lemma mem_pnatIcc_iff {U : ℕ} {r : ℕ+} : r ∈ pnatIcc U ↔ (r : ℕ) ≤ U :=
  Finset.mem_subtype.trans (Finset.mem_Icc.trans (and_iff_right r.2))

private lemma powDivisorCount_pow_pos {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    0 < ArithmeticFunction.powDivisorCount s (r ^ s) :=
  ArithmeticFunction.powDivisorCount_pos hs (Nat.one_le_pow s r hr)

/-- **Theorem 1.1 (absolute convergence of the limit series)**: if
$\sum_{r,k} |\widehat{f}(r) \widehat{g}(k)| (r^s, k^s)_s \tau_s(r^s) \tau_s(k^s) < \infty$, then
$\sum_{r=1}^\infty \widehat{f}(r) \widehat{g}(r) \Phi_s(r^s)$ converges absolutely. -/
theorem summable_mul_kleeTotient_of_summable_genGcd {s : ℕ} (hs : 1 ≤ s) {fHat gHat : ℕ → ℂ}
    (hsum : Summable (fun p : ℕ+ × ℕ+ ↦
      ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    Summable (fun r : ℕ+ ↦
      ‖fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖) := by
  have hdiag : Summable (fun r : ℕ+ ↦
      ‖fHat r * gHat r‖ * (Nat.genGcd s (r ^ s) (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)) := by
    let e := Equiv.ofInjective (fun r : ℕ+ ↦ (r, r)) (fun _ _ h ↦ (Prod.mk.inj h).1)
    exact e.summable_iff.mpr (hsum.subtype _)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hdiag
  have hgcd : (Nat.genGcd s (r ^ s) (r ^ s) : ℝ) = ((r ^ s : ℕ) : ℝ) := by
    exact_mod_cast (by rw [Nat.genGcd_pow_eq_pow_gcd hs, Nat.gcd_self] :
      Nat.genGcd s (r ^ s) (r ^ s) = r ^ s)
  have hphi_le : (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) ≤ ((r ^ s : ℕ) : ℝ) := by
    exact_mod_cast ArithmeticFunction.kleeTotient_le s (r ^ s)
  have ht1 : (1 : ℝ) ≤ (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
    exact_mod_cast powDivisorCount_pow_pos hs r.2
  rw [norm_mul, Complex.norm_natCast, hgcd]
  calc ‖fHat r * gHat r‖ * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)
      ≤ ‖fHat r * gHat r‖ * ((r ^ s : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hphi_le (norm_nonneg _)
    _ = ‖fHat r * gHat r‖ * ((r ^ s : ℕ) : ℝ) * 1 * 1 := by ring
    _ ≤ ‖fHat r * gHat r‖ * ((r ^ s : ℕ) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
        gcongr

private lemma sum_Icc_mul_shift_eq_tsum {s : ℕ} {f g fHat gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (N h : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n * g (n + h)) =
      ∑' p : ℕ+ × ℕ+, fHat p.1 * gHat p.2 *
        ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s p.1 (n : ℤ) *
            Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ) := by
  have hsummable_n : ∀ n ∈ Finset.Icc 1 N,
      Summable (fun p : ℕ+ × ℕ+ ↦
        (fHat p.1 * Complex.cohenRamanujanSum s p.1 (n : ℤ)) *
          (gHat p.2 * Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnorm : Summable (fun p : ℕ+ × ℕ+ ↦
        ‖(fHat p.1 * Complex.cohenRamanujanSum s p.1 (n : ℤ)) *
          (gHat p.2 * Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ))‖) := by
      simpa only [norm_mul] using
        (hf.summable_norm hn1).mul_of_nonneg (hg.summable_norm (by omega))
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    exact hnorm.of_norm
  have hrewrite :
      (∑ n ∈ Finset.Icc 1 N, f n * g (n + h)) =
        ∑ n ∈ Finset.Icc 1 N,
          ∑' p : ℕ+ × ℕ+,
            (fHat p.1 * Complex.cohenRamanujanSum s p.1 (n : ℤ)) *
              (gHat p.2 * Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [← hf.tsum_eq hn1, ← hg.tsum_eq (by omega),
      tsum_mul_tsum_of_summable_norm (hf.summable_norm hn1) (hg.summable_norm (by omega))]
  rw [hrewrite, ← Summable.tsum_finsetSum hsummable_n]
  refine tsum_congr fun p ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Theorem 1.1 (mean-value convergence)**: for $s \ge 1$ and arithmetical
functions $f, g$ admitting absolutely convergent Cohen–Ramanujan expansions with
$\sum_{r,k} |\widehat{f}(r) \widehat{g}(k)| (r^s, k^s)_s \tau_s(r^s) \tau_s(k^s) < \infty$,
$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N f(n) g(n) =
\sum_{r=1}^\infty \widehat{f}(r) \widehat{g}(r) \Phi_s(r^s)$. -/
theorem tendsto_inv_mul_sum_mul_self {s : ℕ} (hs : 1 ≤ s) {f g fHat gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hsum : Summable (fun p : ℕ+ × ℕ+ ↦
      ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n * g n) atTop
      (𝓝 (∑' r : ℕ+,
        fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdiag_norm := summable_mul_kleeTotient_of_summable_genGcd hs hsum
  have hdiag_sum : Summable (fun r : ℕ+ ↦
      fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) := hdiag_norm.of_norm
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hsum.hasSum (ε / 3) (by positivity)
  obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hdiag_norm.hasSum (ε / 3) (by positivity)
  let U : ℕ := max (F₁.sup fun p : ℕ+ × ℕ+ ↦ max (p.1 : ℕ) (p.2 : ℕ))
    (F₂.sup fun r : ℕ+ ↦ (r : ℕ))
  let DU : Finset ℕ+ := pnatIcc U
  let FU : Finset (ℕ+ × ℕ+) := DU ×ˢ DU
  have hF₁_sub : F₁ ⊆ FU := by
    intro p hp
    have hsup : max (p.1 : ℕ) (p.2 : ℕ) ≤ U := le_trans
      (Finset.le_sup (f := fun x : ℕ+ × ℕ+ ↦ max (x.1 : ℕ) (x.2 : ℕ)) hp) (le_max_left _ _)
    exact Finset.mem_product.mpr ⟨mem_pnatIcc_iff.mpr (le_trans (le_max_left _ _) hsup),
      mem_pnatIcc_iff.mpr (le_trans (le_max_right _ _) hsup)⟩
  have hF₂_sub : F₂ ⊆ DU := fun r hr ↦
    mem_pnatIcc_iff.mpr (le_trans (Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hr) (le_max_right _ _))
  have htail1_lt :
      (∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
        ‖fHat p.1.1 * gHat p.1.2‖ * (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) < ε / 3 := by
    have hsub := hF₁ FU hF₁_sub
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum.sum_le_tsum FU
      fun _ _ ↦ by positivity)), neg_sub] at hsub
    have hcompl := hsum.sum_add_tsum_subtype_compl FU
    linarith
  have htail2_lt :
      (∑' r : {r : ℕ+ // r ∉ DU},
        ‖fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖) < ε / 3 := by
    have hsub := hF₂ DU hF₂_sub
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hdiag_norm.sum_le_tsum DU
      fun _ _ ↦ norm_nonneg _)), neg_sub] at hsub
    have hcompl := hdiag_norm.sum_add_tsum_subtype_compl DU
    linarith
  let CU : ℝ := ∑ p ∈ FU, ‖fHat p.1 * gHat p.2‖ *
    (8 * (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ) *
      Real.log (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ))
  have hCU_nonneg : 0 ≤ CU := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have hrk1 : 1 ≤ (p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s :=
      Nat.mul_pos (pow_pos p.1.2 s) (pow_pos p.2.2 s)
    have hlog_nonneg : 0 ≤ Real.log (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hrk1)
    positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (CU / (ε / 3))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_gt : CU / (ε / 3) < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let term : ℕ+ × ℕ+ → ℂ := fun p ↦ fHat p.1 * gHat p.2 *
    ∑ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s p.1 (n : ℤ) *
        Complex.cohenRamanujanSum s p.2 (n : ℤ)
  have hterm_summable : Summable term := by
    refine Summable.of_norm_bounded (g := fun p : ℕ+ × ℕ+ ↦ (N : ℝ) *
        (‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)))
      (hsum.mul_left (N : ℝ)) fun p ↦ ?_
    dsimp only [term]
    rw [norm_mul]
    calc ‖fHat p.1 * gHat p.2‖ *
          ‖∑ n ∈ Finset.Icc 1 N,
            Complex.cohenRamanujanSum s p.1 (n : ℤ) *
              Complex.cohenRamanujanSum s p.2 (n : ℤ)‖
        ≤ ‖fHat p.1 * gHat p.2‖ *
            ((N : ℝ) * (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ) *
              (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sum_cohenRamanujanSum_mul_self_le hs p.1.2 p.2.2 N) (norm_nonneg _)
      _ = (N : ℝ) *
            (‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by ring
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 N, f n * g n) =
        (∑ p ∈ FU, term p) + ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p := by
    have h0 := sum_Icc_mul_shift_eq_tsum hf hg N 0
    simp only [add_zero] at h0
    rw [h0, ← hterm_summable.sum_add_tsum_subtype_compl FU]
  rw [dist_eq_norm, hsum_eq, ← hdiag_sum.sum_add_tsum_subtype_compl DU]
  have hdiag_fin :
      (∑ p ∈ FU, fHat p.1 * gHat p.2 *
        (if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 0
          else 0)) =
        (N : ℂ) * ∑ r ∈ DU,
          fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) := by
    change ∑ p ∈ DU ×ˢ DU, _ = _
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hinner : ∀ k ∈ DU,
        fHat r * gHat k *
          (if (r : ℕ) = (k : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r 0 else 0) =
          if k = r then (N : ℂ) *
            (fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) else 0 := by
      intro k _
      rcases eq_or_ne k r with rfl | hkr
      · have hc0 : Complex.cohenRamanujanSum s (k : ℕ) 0 =
            (ArithmeticFunction.kleeTotient s ((k : ℕ) ^ s) : ℂ) :=
          Complex.cohenRamanujanSum_zero_arg s (k : ℕ)
        simp only [↓reduceIte, hc0]
        ring
      · have hne : (r : ℕ) ≠ (k : ℕ) := fun heq ↦ hkr (Subtype.ext heq.symm)
        simp [hkr, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' DU r,
      ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
  have hsplit :
      ((N : ℂ))⁻¹ * ((∑ p ∈ FU, term p) + ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
          ((∑ r ∈ DU, fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) +
            ∑' r : {r : ℕ+ // r ∉ DU},
              fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) =
        ((N : ℂ))⁻¹ *
          ((∑ p ∈ FU, fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 (n : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 0
                else 0)) +
            ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
          ∑' r : {r : ℕ+ // r ∉ DU},
            fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) := by
    have hfin_diff :
        (∑ p ∈ FU, term p) -
            (N : ℂ) * ∑ r ∈ DU,
              fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) =
          ∑ p ∈ FU, fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 (n : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 0
                else 0) := by
      rw [← hdiag_fin, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [term]
      ring
    calc ((N : ℂ))⁻¹ * ((∑ p ∈ FU, term p) + ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
            ((∑ r ∈ DU, fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) +
              ∑' r : {r : ℕ+ // r ∉ DU},
                fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ))
        = ((N : ℂ))⁻¹ *
            ((∑ p ∈ FU, term p) -
              (N : ℂ) * ∑ r ∈ DU,
                fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) +
              ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
            ∑' r : {r : ℕ+ // r ∉ DU},
              fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) := by
          rw [mul_add, mul_add, mul_sub, inv_mul_cancel_left₀ hN_ne]
          ring
      _ = _ := by rw [hfin_diff]
  rw [hsplit]
  have hfin_le :
      ‖∑ p ∈ FU, fHat p.1 * gHat p.2 *
        ((∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s p.1 (n : ℤ) *
            Complex.cohenRamanujanSum s p.2 (n : ℤ)) -
          if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 0
            else 0)‖ ≤ CU := by
    calc ‖∑ p ∈ FU, _‖
        ≤ ∑ p ∈ FU, ‖fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 (n : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 0
                else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ FU, ‖fHat p.1 * gHat p.2‖ *
            (8 * (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ) *
              Real.log (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [norm_mul]
          have hlem := norm_sum_cohenRamanujanSum_mul_shift_sub_le hs p.1.2 p.2.2 N 0
          simp only [add_zero] at hlem
          exact mul_le_mul_of_nonneg_left hlem (norm_nonneg (fHat p.1 * gHat p.2))
  have htail1_sub_summable : Summable (fun p : {p : ℕ+ × ℕ+ // p ∉ FU} ↦ term p) :=
    hterm_summable.subtype _
  have htail1_rhs_summable :
      Summable (fun p : {p : ℕ+ × ℕ+ // p ∉ FU} ↦
        ‖fHat p.1.1 * gHat p.1.2‖ * (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) :=
    hsum.subtype _
  have htail1_le :
      ‖∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p‖ ≤
        (N : ℝ) * ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
          ‖fHat p.1.1 * gHat p.1.2‖ * (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ) := by
    calc ‖∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p‖
        ≤ ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, ‖term p‖ :=
          norm_tsum_le_tsum_norm htail1_sub_summable.norm
      _ ≤ ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
            (N : ℝ) * (‖fHat p.1.1 * gHat p.1.2‖ * (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) := by
          refine Summable.tsum_le_tsum (fun p ↦ ?_) htail1_sub_summable.norm
            (htail1_rhs_summable.mul_left _)
          dsimp only [term]
          rw [norm_mul]
          calc ‖fHat p.1.1 * gHat p.1.2‖ *
                ‖∑ n ∈ Finset.Icc 1 N,
                  Complex.cohenRamanujanSum s p.1.1 (n : ℤ) *
                    Complex.cohenRamanujanSum s p.1.2 (n : ℤ)‖
              ≤ ‖fHat p.1.1 * gHat p.1.2‖ *
                  ((N : ℝ) * (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
                    (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ) *
                    (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (sum_cohenRamanujanSum_mul_self_le hs p.1.1.2 p.1.2.2 N) (norm_nonneg _)
            _ = (N : ℝ) *
                  (‖fHat p.1.1 * gHat p.1.2‖ * (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ) *
                    (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
                    (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) := by ring
      _ = (N : ℝ) * ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
            ‖fHat p.1.1 * gHat p.1.2‖ * (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ) :=
          tsum_mul_left
  have htail2_le :
      ‖∑' r : {r : ℕ+ // r ∉ DU},
        fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖ ≤
        ∑' r : {r : ℕ+ // r ∉ DU},
          ‖fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖ :=
    norm_tsum_le_tsum_norm (hdiag_norm.subtype _)
  have h1 : ((N : ℝ))⁻¹ * CU < ε / 3 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hN_pos]
    have h := (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hN_gt
    linarith
  calc ‖((N : ℂ))⁻¹ *
          ((∑ p ∈ FU, fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 (n : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 0
                else 0)) +
            ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
          ∑' r : {r : ℕ+ // r ∉ DU},
            fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖
      ≤ ‖((N : ℂ))⁻¹ *
          ((∑ p ∈ FU, fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 (n : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 0
                else 0)) +
            ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p)‖ +
          ‖∑' r : {r : ℕ+ // r ∉ DU},
            fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ ((N : ℝ))⁻¹ * (CU + (N : ℝ) * ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
          ‖fHat p.1.1 * gHat p.1.2‖ * (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) +
          ∑' r : {r : ℕ+ // r ∉ DU},
            ‖fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact add_le_add
          (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfin_le htail1_le))
            (inv_nonneg.mpr hN_pos.le))
          htail2_le
    _ = ((N : ℝ))⁻¹ * CU +
          (∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
            ‖fHat p.1.1 * gHat p.1.2‖ * (Nat.genGcd s (p.1.1 ^ s) (p.1.2 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) +
          ∑' r : {r : ℕ+ // r ∉ DU},
            ‖fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖ := by
        rw [mul_add, inv_mul_cancel_left₀ hN_pos.ne']
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 htail1_lt) htail2_lt
    _ = ε := by ring

private lemma isEquivalent_of_tendsto_inv_mul {a : ℕ → ℂ} {limVal : ℂ}
    (ht : Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ * a N) atTop (𝓝 limVal)) (hlim : limVal ≠ 0) :
    a ~[atTop] (fun N : ℕ ↦ (N : ℂ) * limVal) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have ht' := ht.div_const limVal
  rw [div_self hlim] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_inv, ← mul_assoc]
  ring

/-- **Theorem 1.1 (asymptotic equivalence)**: when the limit constant
$L = \sum_{r=1}^\infty \widehat{f}(r) \widehat{g}(r) \Phi_s(r^s)$ is nonzero,
$\sum_{n=1}^N f(n) g(n) \sim N L$ as $N \to \infty$. -/
theorem isEquivalent_sum_mul_self {s : ℕ} (hs : 1 ≤ s) {f g fHat gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hsum : Summable (fun p : ℕ+ × ℕ+ ↦
      ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)))
    (hL : (∑' r : ℕ+,
      fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g n) ~[atTop]
      (fun N : ℕ ↦ (N : ℂ) * ∑' r : ℕ+,
        fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) :=
  isEquivalent_of_tendsto_inv_mul (tendsto_inv_mul_sum_mul_self hs hf hg hsum) hL

/-- Counterexample showing that the literal printed double sum in Theorem 1.1 (with
$|\widehat{f}(k) \widehat{g}(k)|$ instead of $|\widehat{f}(r) \widehat{g}(k)|$) diverges for the
constant functions $f(n) = g(n) = 1$ ($\widehat{f}(1) = \widehat{g}(1) = 1$,
$\widehat{f}(r) = \widehat{g}(r) = 0$ for $r \ge 2$). -/
theorem not_summable_literal_theo1_hyp_const_one :
    ¬Summable (fun p : ℕ+ × ℕ+ ↦
      ‖(if (p.2 : ℕ) = 1 then (1 : ℂ) else 0) * (if (p.2 : ℕ) = 1 then (1 : ℂ) else 0)‖ *
        (Nat.genGcd 1 (p.1 ^ 1) (p.2 ^ 1) : ℝ) *
        (ArithmeticFunction.powDivisorCount 1 (p.1 ^ 1) : ℝ) *
        (ArithmeticFunction.powDivisorCount 1 (p.2 ^ 1) : ℝ)) := by
  intro hsum
  let r₁ : ℕ+ := ⟨1, by decide⟩
  have hslice : Summable (fun r : ℕ+ ↦
      ‖(if (r₁ : ℕ) = 1 then (1 : ℂ) else 0) * (if (r₁ : ℕ) = 1 then (1 : ℂ) else 0)‖ *
        (Nat.genGcd 1 (r ^ 1) (r₁ ^ 1) : ℝ) *
        (ArithmeticFunction.powDivisorCount 1 (r ^ 1) : ℝ) *
        (ArithmeticFunction.powDivisorCount 1 (r₁ ^ 1) : ℝ)) := by
    let e := Equiv.ofInjective (fun r : ℕ+ ↦ (r, r₁)) (fun _ _ h ↦ (Prod.mk.inj h).1)
    exact e.summable_iff.mpr (hsum.subtype _)
  have hge1 : Summable (fun _r : ℕ+ ↦ (1 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) (fun r ↦ ?_) hslice
    have ht1 : (1 : ℝ) ≤ (ArithmeticFunction.powDivisorCount 1 (r ^ 1) : ℝ) := by
      exact_mod_cast powDivisorCount_pow_pos le_rfl r.2
    rw [pow_one] at ht1
    have hr1 : (r₁ : ℕ) = 1 := rfl
    have hsig1 : ArithmeticFunction.powDivisorCount 1 1 = 1 :=
      ArithmeticFunction.powDivisorCount_one_right le_rfl
    rw [hr1]
    simp only [↓reduceIte, mul_one, norm_one, pow_one, Nat.genGcd_one_right le_rfl,
      Nat.cast_one, one_mul, hsig1]
    exact ht1
  have hnot : ¬Summable (fun _r : ℕ+ ↦ (1 : ℝ)) := by
    intro h1
    have h := h1.tendsto_cofinite_zero
    rw [Metric.tendsto_nhds] at h
    have hev := h (1 / 2) (by norm_num)
    rw [Filter.eventually_cofinite] at hev
    have hinf : (Set.univ : Set ℕ+).Infinite := Set.infinite_univ
    have hsub : Set.univ ⊆ {r : ℕ+ | ¬dist (1 : ℝ) 0 < 1 / 2} := by
      intro r _
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_one]
      norm_num
    exact (hinf.mono hsub) hev
  exact hnot hge1

/-- Witness confirming that the constant functions $f(n) = g(n) = 1$ ($\widehat{f}(1) =
\widehat{g}(1) = 1$, $\widehat{f}(r) = \widehat{g}(r) = 0$ for $r \ge 2$) satisfy all hypotheses of
the repaired Theorem 1.1 (`tendsto_inv_mul_sum_mul_self` and `isEquivalent_sum_mul_self`),
whereas `not_summable_literal_theo1_hyp_const_one` shows they fail the literal printed condition. -/
theorem const_one_theo1_repaired_hyp_holds :
    let fHat : ℕ → ℂ := fun q ↦ if q = 1 then 1 else 0
    HasAbsConvCohenRamanujanExpansion 1 (fun _ ↦ 1) fHat ∧
      Summable (fun p : ℕ+ × ℕ+ ↦
        ‖fHat p.1 * fHat p.2‖ * (Nat.genGcd 1 (p.1 ^ 1) (p.2 ^ 1) : ℝ) *
          (ArithmeticFunction.powDivisorCount 1 (p.1 ^ 1) : ℝ) *
          (ArithmeticFunction.powDivisorCount 1 (p.2 ^ 1) : ℝ)) := by
  intro fHat
  let r₁ : ℕ+ := ⟨1, by decide⟩
  have hsupp₁ : ∀ q : ℕ+, q ≠ r₁ → (q : ℕ) ≠ 1 := fun q hq heq ↦ hq (Subtype.ext heq)
  refine ⟨?_, ?_⟩
  · rw [hasAbsConvCohenRamanujanExpansion_def]
    intro n _
    refine ⟨summable_of_ne_finset_zero (s := {r₁}) fun q hq ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hq
      simp [fHat, hsupp₁ q hq]
    · rw [tsum_eq_single r₁ fun q hq ↦ by simp [fHat, hsupp₁ q hq]]
      simp [fHat, r₁, Complex.cohenRamanujanSum_one_middle le_rfl]
  · refine summable_of_ne_finset_zero (s := {(r₁, r₁)}) fun p hp ↦ ?_
    simp only [Finset.mem_singleton] at hp
    rcases eq_or_ne (p.1 : ℕ) 1 with h1 | h1
    · rcases eq_or_ne (p.2 : ℕ) 1 with h2 | h2
      · exact (hp (Prod.ext (Subtype.ext h1) (Subtype.ext h2))).elim
      · simp [fHat, h2]
    · simp [fHat, h1]

end Theorem11

/-! ### Theorem 1.2: Shifted Correlation Asymptotic -/

section Theorem12

/-- **Theorem 1.2 (absolute convergence of the limit series)**: if
$\sum_{r,k} |\widehat{f}(r)| |\widehat{g}(k)| (r^s k^s)^{1/2} \tau_s(r^s) \tau_s(k^s) < \infty$,
then $\sum_{r=1}^\infty \widehat{f}(r) \widehat{g}(r) c_r^s(h)$ converges absolutely for every
$h \in \mathbb{Z}$. -/
theorem summable_mul_cohenRamanujanSum_of_summable_rpow {s : ℕ} (hs : 1 ≤ s)
    {fHat gHat : ℕ → ℂ}
    (hsum : Summable (fun p : ℕ+ × ℕ+ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)))
    (h : ℤ) :
    Summable (fun r : ℕ+ ↦
      ‖fHat r * gHat r * Complex.cohenRamanujanSum s r h‖) := by
  have hdiag : Summable (fun r : ℕ+ ↦
      ‖fHat r‖ * ‖gHat r‖ * ((r ^ s * r ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)) := by
    let e := Equiv.ofInjective (fun r : ℕ+ ↦ (r, r)) (fun _ _ heq ↦ (Prod.mk.inj heq).1)
    exact e.summable_iff.mpr (hsum.subtype _)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hdiag
  have hrpow_eq : ((r ^ s * r ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = ((r ^ s : ℕ) : ℝ) := by
    have hsq : ((r ^ s * r ^ s : ℕ) : ℝ) = ((r ^ s : ℕ) : ℝ) ^ (2 : ℕ) := by
      push_cast; ring
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hcr_le : ‖Complex.cohenRamanujanSum s r h‖ ≤
      ((r ^ s : ℕ) : ℝ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
    have hle := Complex.norm_cohenRamanujanSum_le_pow_mul_powDivisorCount s r h
    simpa only [Nat.cast_pow] using hle
  have ht1 : (1 : ℝ) ≤ (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
    exact_mod_cast powDivisorCount_pow_pos hs r.2
  rw [norm_mul, norm_mul, hrpow_eq]
  calc ‖fHat r‖ * ‖gHat r‖ * ‖Complex.cohenRamanujanSum s r h‖
      ≤ ‖fHat r‖ * ‖gHat r‖ *
          (((r ^ s : ℕ) : ℝ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcr_le (by positivity)
    _ = ‖fHat r‖ * ‖gHat r‖ * ((r ^ s : ℕ) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) * 1 := by ring
    _ ≤ ‖fHat r‖ * ‖gHat r‖ * ((r ^ s : ℕ) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
        gcongr

/-- **Theorem 1.2 (mean-value convergence)**: for $s \ge 1$, $h \in \mathbb{N}$,
and arithmetical functions $f, g$ admitting absolutely convergent Cohen–Ramanujan expansions with
$\sum_{r,k} |\widehat{f}(r)| |\widehat{g}(k)| (r^s k^s)^{1/2} \tau_s(r^s) \tau_s(k^s) < \infty$,
$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N f(n) g(n + h) =
\sum_{r=1}^\infty \widehat{f}(r) \widehat{g}(r) c_r^s(h)$. -/
theorem tendsto_inv_mul_sum_mul_shift {s : ℕ} (hs : 1 ≤ s) {f g fHat gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hsum : Summable (fun p : ℕ+ × ℕ+ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)))
    (h : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n * g (n + h)) atTop
      (𝓝 (∑' r : ℕ+,
        fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdiag_norm := summable_mul_cohenRamanujanSum_of_summable_rpow hs hsum (h : ℤ)
  have hdiag_sum : Summable (fun r : ℕ+ ↦
      fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)) := hdiag_norm.of_norm
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hsum.hasSum (ε / 6) (by positivity)
  obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hdiag_norm.hasSum (ε / 3) (by positivity)
  let U : ℕ := max (F₁.sup fun p : ℕ+ × ℕ+ ↦ max (p.1 : ℕ) (p.2 : ℕ))
    (F₂.sup fun r : ℕ+ ↦ (r : ℕ))
  let DU : Finset ℕ+ := pnatIcc U
  let FU : Finset (ℕ+ × ℕ+) := DU ×ˢ DU
  have hF₁_sub : F₁ ⊆ FU := by
    intro p hp
    have hsup : max (p.1 : ℕ) (p.2 : ℕ) ≤ U := le_trans
      (Finset.le_sup (f := fun x : ℕ+ × ℕ+ ↦ max (x.1 : ℕ) (x.2 : ℕ)) hp) (le_max_left _ _)
    exact Finset.mem_product.mpr ⟨mem_pnatIcc_iff.mpr (le_trans (le_max_left _ _) hsup),
      mem_pnatIcc_iff.mpr (le_trans (le_max_right _ _) hsup)⟩
  have hF₂_sub : F₂ ⊆ DU := fun r hr ↦
    mem_pnatIcc_iff.mpr (le_trans (Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hr) (le_max_right _ _))
  have htail1_lt :
      2 * (∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
        ‖fHat p.1.1‖ * ‖gHat p.1.2‖ * ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) < ε / 3 := by
    have hsub := hF₁ FU hF₁_sub
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum.sum_le_tsum FU
      fun _ _ ↦ by positivity)), neg_sub] at hsub
    have hcompl := hsum.sum_add_tsum_subtype_compl FU
    linarith
  have htail2_lt :
      (∑' r : {r : ℕ+ // r ∉ DU},
        ‖fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)‖) < ε / 3 := by
    have hsub := hF₂ DU hF₂_sub
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hdiag_norm.sum_le_tsum DU
      fun _ _ ↦ norm_nonneg _)), neg_sub] at hsub
    have hcompl := hdiag_norm.sum_add_tsum_subtype_compl DU
    linarith
  let CU : ℝ := ∑ p ∈ FU, ‖fHat p.1 * gHat p.2‖ *
    (8 * (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ) *
      Real.log (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ))
  have hCU_nonneg : 0 ≤ CU := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have hrk1 : 1 ≤ (p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s :=
      Nat.mul_pos (pow_pos p.1.2 s) (pow_pos p.2.2 s)
    have hlog_nonneg : 0 ≤ Real.log (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hrk1)
    positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (CU / (ε / 3))
  refine ⟨max 1 (max h N₀), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hhN : h ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_gt : CU / (ε / 3) < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt_le : (N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤
      2 * (N : ℝ) := by
    have hNh : ((N + h : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + h ≤ 2 * N)
    calc (N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (2 * (N : ℝ)) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNh (by norm_num))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
          ring
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]
          norm_num
      _ ≤ 2 * (N : ℝ) := by
          have h2le : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right h2le (Nat.cast_nonneg _)
  let term : ℕ+ × ℕ+ → ℂ := fun p ↦ fHat p.1 * gHat p.2 *
    ∑ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s p.1 (n : ℤ) *
        Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)
  have hterm_summable : Summable term := by
    refine Summable.of_norm_bounded (g := fun p : ℕ+ × ℕ+ ↦ (2 * (N : ℝ)) *
        (‖fHat p.1‖ * ‖gHat p.2‖ * ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)))
      (hsum.mul_left _) fun p ↦ ?_
    dsimp only [term]
    rw [norm_mul]
    have hlem := norm_sum_cohenRamanujanSum_mul_shift_le_sqrt hs p.1.2 p.2.2 N h
    calc ‖fHat p.1 * gHat p.2‖ *
          ‖∑ n ∈ Finset.Icc 1 N,
            Complex.cohenRamanujanSum s p.1 (n : ℤ) *
              Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)‖
        ≤ (‖fHat p.1‖ * ‖gHat p.2‖) *
            ((N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hlem (by positivity)
      _ ≤ (‖fHat p.1‖ * ‖gHat p.2‖) *
            ((2 * (N : ℝ)) *
              ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by
          gcongr
      _ = (2 * (N : ℝ)) *
            (‖fHat p.1‖ * ‖gHat p.2‖ * ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) := by ring
  rw [dist_eq_norm, sum_Icc_mul_shift_eq_tsum hf hg N h,
    ← hterm_summable.sum_add_tsum_subtype_compl FU, ← hdiag_sum.sum_add_tsum_subtype_compl DU]
  have hdiag_fin :
      (∑ p ∈ FU, fHat p.1 * gHat p.2 *
        (if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 (h : ℤ)
          else 0)) =
        (N : ℂ) * ∑ r ∈ DU,
          fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ) := by
    change ∑ p ∈ DU ×ˢ DU, _ = _
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hinner : ∀ k ∈ DU,
        fHat r * gHat k *
          (if (r : ℕ) = (k : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s r (h : ℤ)
            else 0) =
          if k = r then (N : ℂ) *
            (fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)) else 0 := by
      intro k _
      rcases eq_or_ne k r with rfl | hkr
      · simp only [↓reduceIte]
        ring
      · have hne : (r : ℕ) ≠ (k : ℕ) := fun heq ↦ hkr (Subtype.ext heq.symm)
        simp [hkr, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' DU r,
      ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
  have hsplit :
      ((N : ℂ))⁻¹ * ((∑ p ∈ FU, term p) + ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
          ((∑ r ∈ DU, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)) +
            ∑' r : {r : ℕ+ // r ∉ DU},
              fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)) =
        ((N : ℂ))⁻¹ *
          ((∑ p ∈ FU, fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 (h : ℤ)
                else 0)) +
            ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
          ∑' r : {r : ℕ+ // r ∉ DU},
            fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ) := by
    have hfin_diff :
        (∑ p ∈ FU, term p) -
            (N : ℂ) * ∑ r ∈ DU,
              fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ) =
          ∑ p ∈ FU, fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 (h : ℤ)
                else 0) := by
      rw [← hdiag_fin, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [term]
      ring
    calc ((N : ℂ))⁻¹ * ((∑ p ∈ FU, term p) + ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
            ((∑ r ∈ DU, fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)) +
              ∑' r : {r : ℕ+ // r ∉ DU},
                fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ))
        = ((N : ℂ))⁻¹ *
            ((∑ p ∈ FU, term p) -
              (N : ℂ) * ∑ r ∈ DU,
                fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ) +
              ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
            ∑' r : {r : ℕ+ // r ∉ DU},
              fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ) := by
          rw [mul_add, mul_add, mul_sub, inv_mul_cancel_left₀ hN_ne]
          ring
      _ = _ := by rw [hfin_diff]
  rw [hsplit]
  have hfin_le :
      ‖∑ p ∈ FU, fHat p.1 * gHat p.2 *
        ((∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s p.1 (n : ℤ) *
            Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)) -
          if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 (h : ℤ)
            else 0)‖ ≤ CU := by
    calc ‖∑ p ∈ FU, _‖
        ≤ ∑ p ∈ FU, ‖fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 (h : ℤ)
                else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ FU, ‖fHat p.1 * gHat p.2‖ *
            (8 * (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ) *
              Real.log (((p.1 : ℕ) ^ s * (p.2 : ℕ) ^ s : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [norm_mul]
          have hlem := norm_sum_cohenRamanujanSum_mul_shift_sub_le hs p.1.2 p.2.2 N (h : ℤ)
          exact mul_le_mul_of_nonneg_left hlem (norm_nonneg (fHat p.1 * gHat p.2))
  have htail1_sub_summable : Summable (fun p : {p : ℕ+ × ℕ+ // p ∉ FU} ↦ term p) :=
    hterm_summable.subtype _
  have htail1_rhs_summable :
      Summable (fun p : {p : ℕ+ × ℕ+ // p ∉ FU} ↦
        ‖fHat p.1.1‖ * ‖gHat p.1.2‖ * ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) :=
    hsum.subtype _
  have htail1_le :
      ‖∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p‖ ≤
        (N : ℝ) * (2 * ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
          ‖fHat p.1.1‖ * ‖gHat p.1.2‖ * ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) := by
    calc ‖∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p‖
        ≤ ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, ‖term p‖ :=
          norm_tsum_le_tsum_norm htail1_sub_summable.norm
      _ ≤ ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
            (2 * (N : ℝ)) *
              (‖fHat p.1.1‖ * ‖gHat p.1.2‖ * ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
                (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) := by
          refine Summable.tsum_le_tsum (fun p ↦ ?_) htail1_sub_summable.norm
            (htail1_rhs_summable.mul_left _)
          dsimp only [term]
          rw [norm_mul]
          have hlem := norm_sum_cohenRamanujanSum_mul_shift_le_sqrt hs p.1.1.2 p.1.2.2 N h
          calc ‖fHat p.1.1 * gHat p.1.2‖ *
                ‖∑ n ∈ Finset.Icc 1 N,
                  Complex.cohenRamanujanSum s p.1.1 (n : ℤ) *
                    Complex.cohenRamanujanSum s p.1.2 ((n + h : ℕ) : ℤ)‖
              ≤ (‖fHat p.1.1‖ * ‖gHat p.1.2‖) *
                  ((N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                    ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                    (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
                    (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) := by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left hlem (by positivity)
            _ ≤ (‖fHat p.1.1‖ * ‖gHat p.1.2‖) *
                  ((2 * (N : ℝ)) *
                    ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                    (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
                    (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) := by
                gcongr
            _ = (2 * (N : ℝ)) *
                  (‖fHat p.1.1‖ * ‖gHat p.1.2‖ * ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                    (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
                    (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) := by ring
      _ = (N : ℝ) * (2 * ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
            ‖fHat p.1.1‖ * ‖gHat p.1.2‖ * ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) := by
          rw [tsum_mul_left]
          ring
  have htail2_le :
      ‖∑' r : {r : ℕ+ // r ∉ DU},
        fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)‖ ≤
        ∑' r : {r : ℕ+ // r ∉ DU},
          ‖fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)‖ :=
    norm_tsum_le_tsum_norm (hdiag_norm.subtype _)
  have h1 : ((N : ℝ))⁻¹ * CU < ε / 3 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hN_pos]
    have h := (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hN_gt
    linarith
  calc ‖((N : ℂ))⁻¹ *
          ((∑ p ∈ FU, fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 (h : ℤ)
                else 0)) +
            ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p) -
          ∑' r : {r : ℕ+ // r ∉ DU},
            fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)‖
      ≤ ‖((N : ℂ))⁻¹ *
          ((∑ p ∈ FU, fHat p.1 * gHat p.2 *
            ((∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 (n : ℤ) *
                Complex.cohenRamanujanSum s p.2 ((n + h : ℕ) : ℤ)) -
              if (p.1 : ℕ) = (p.2 : ℕ) then (N : ℂ) * Complex.cohenRamanujanSum s p.1 (h : ℤ)
                else 0)) +
            ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU}, term p)‖ +
          ‖∑' r : {r : ℕ+ // r ∉ DU},
            fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)‖ :=
        norm_sub_le _ _
    _ ≤ ((N : ℝ))⁻¹ * (CU + (N : ℝ) * (2 * ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
          ‖fHat p.1.1‖ * ‖gHat p.1.2‖ * ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ))) +
          ∑' r : {r : ℕ+ // r ∉ DU},
            ‖fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact add_le_add
          (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfin_le htail1_le))
            (inv_nonneg.mpr hN_pos.le))
          htail2_le
    _ = ((N : ℝ))⁻¹ * CU +
          (2 * ∑' p : {p : ℕ+ × ℕ+ // p ∉ FU},
            ‖fHat p.1.1‖ * ‖gHat p.1.2‖ * ((p.1.1 ^ s * p.1.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              (ArithmeticFunction.powDivisorCount s (p.1.1 ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (p.1.2 ^ s) : ℝ)) +
          ∑' r : {r : ℕ+ // r ∉ DU},
            ‖fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)‖ := by
        rw [mul_add, inv_mul_cancel_left₀ hN_pos.ne']
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 htail1_lt) htail2_lt
    _ = ε := by ring

/-- **Theorem 1.2 (asymptotic equivalence)**: when the limit constant
$L = \sum_{r=1}^\infty \widehat{f}(r) \widehat{g}(r) c_r^s(h)$ is nonzero,
$\sum_{n=1}^N f(n) g(n + h) \sim N L$ as $N \to \infty$. -/
theorem isEquivalent_sum_mul_shift {s : ℕ} (hs : 1 ≤ s) {f g fHat gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hsum : Summable (fun p : ℕ+ × ℕ+ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)))
    (h : ℕ)
    (hL : (∑' r : ℕ+,
      fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g (n + h)) ~[atTop]
      (fun N : ℕ ↦ (N : ℂ) * ∑' r : ℕ+,
        fHat r * gHat r * Complex.cohenRamanujanSum s r (h : ℤ)) :=
  isEquivalent_of_tendsto_inv_mul (tendsto_inv_mul_sum_mul_shift hs hf hg hsum h) hL

end Theorem12

end Papers.arxiv_2411_11890
