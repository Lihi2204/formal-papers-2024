/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Taylor spectrum of a Banach
   module over the quantum plane", arXiv:2412.04824, https://arxiv.org/abs/2412.04824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04824.Defs
public import Papers.arxiv_2412_04824.QuantumPlaneResolution
public import Papers.arxiv_2412_04824.ProjectionProperty
public import Papers.arxiv_2412_04824.LpShiftOperators
public import Papers.arxiv_2412_04824.LpShiftExample
public import Papers.arxiv_2412_04824.InteriorDisk
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Main Spectral Description for the $\ell^p$ Shift and Diagonal $q$-Operator (`arXiv:2412.04824`)

Formalization of Section 5.4 (`The description of spectra`) of Anar Dosi, "Taylor spectrum of a
Banach module over the quantum plane" (`arXiv:2412.04824v1`):
- Exact determination of the left spectrum $\sigma_l(T, S) = \mathbb{D}_{|q|^{-1}} \setminus
  \mathbb{D}_1^\circ$ for $1 \le p < \infty$, $q \neq 0$, $|q| < 1$, resolving the question in
  Remark 5.2 ($\sigma_l(T, S) \cap \mathbb{D}_1^\circ = \varnothing$).
- Vanishing of $H^1(\mathcal{L}_\lambda(T, S))$ and non-closedness of $\mathrm{ran}(l_\lambda^1)$
  on the unit circle $|\lambda| = 1$, together with the counterexample
  `erratum_thTSE_counterexample` documenting that $\Sigma_l^1(T, S)$ omits the unit circle
  $\partial\mathbb{D}_1$.
- Exact determination of the joint essential spectrum
  $\sigma_e(T, S) = (\partial\mathbb{D}_1 \cup \partial\mathbb{D}_{|q|^{-1}}) \times \{0\}$
  via direct Fredholmness on the open annulus $1 < |\lambda| < |q|^{-1}$ and non-closed range on
  the two boundary circles $|\lambda| = 1$ and $|\lambda| = |q|^{-1}$.
- Sharp main Theorem `thTSE` (`theorem_thTSE`) assembling the left, right, Słodkowski, cohomology
  support, and essential spectra.

All results are proved under standard Lean axioms.

## Source correspondence
`main.tex` (lines 1556–1676): `thTSE` and Remark 5.2.

## Formalization Notes
- Theorem `thTSE` (`main.tex:1575-1577`): the literal equality
  $\Sigma_l^1(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) =
  \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$ fails on the unit circle $|\lambda| = 1$
  because $H^1(\mathcal{L}_\lambda(T, S)) = \{0\}$ for all $|\lambda| = 1$ (in particular,
  $1 \notin \Sigma_l^1(T, S)$); see `erratum_thTSE_counterexample` and the sharp identity
  `leftSigma_one_inter_open_annulus`.
-/

public section

namespace Papers.arxiv_2412_04824

open Filter Topology
open scoped ENNReal

section LeftSpectrumExact

noncomputable section

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Closure inclusion $\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ \subseteq
\sigma_l(T, S)$ for $1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem annulus_closure_subset_leftSpectrum (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    closedDisk (‖q‖⁻¹) \ openDisk 1 ⊆
      leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) := by
  rintro lam ⟨hle, hnot⟩
  simp only [mem_closedDisk_iff, mem_openDisk_iff, not_lt] at hle hnot
  rcases eq_or_lt_of_le hnot with heq | hgt
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hinv_gt : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hqpos).mpr hq_lt
    let s : ℕ → ℂ := fun n ↦ (((1 + (‖q‖⁻¹ - 1) / (n + 1 : ℝ)) : ℝ) : ℂ) • lam
    have hs_mem (n : ℕ) :
        s n ∈ leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
          (lpShift_comp_lpDiagQ p hq_lt.le hq0) := by
      apply annulus_subset_leftSpectrum p hp_top hq_lt.le hq0
      have hpos : 0 < (‖q‖⁻¹ - 1) / (n + 1 : ℝ) := by positivity
      have hdiv_le : (‖q‖⁻¹ - 1) / (n + 1 : ℝ) ≤ ‖q‖⁻¹ - 1 :=
        div_le_self (by linarith) (by linarith : (1 : ℝ) ≤ n + 1)
      have hnorm : ‖s n‖ = 1 + (‖q‖⁻¹ - 1) / (n + 1 : ℝ) := by
        simp only [s, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 1 + (‖q‖⁻¹ - 1) / (n + 1 : ℝ)), ← heq, mul_one]
      simp only [Set.mem_sdiff, mem_closedDisk_iff, not_le, hnorm]
      exact ⟨by linarith, by linarith⟩
    have htend_real : Tendsto (fun n : ℕ ↦ 1 + (‖q‖⁻¹ - 1) / (n + 1 : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (‖q‖⁻¹ - 1) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have htend : Tendsto s atTop (𝓝 lam) := by
      simpa [s] using (Complex.continuous_ofReal.tendsto 1 |>.comp htend_real).smul
        (tendsto_const_nhds (x := lam))
    exact (isCompact_leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
      (lpShift_comp_lpDiagQ p hq_lt.le hq0)).isClosed.mem_of_tendsto htend
        (Eventually.of_forall hs_mem)
  · exact annulus_subset_leftSpectrum p hp_top hq_lt.le hq0
      ⟨(mem_closedDisk_iff _ _).mpr hle, by simpa using hgt⟩

/-- Exact determination of the left spectrum $\sigma_l(T, S) = \mathbb{D}_{|q|^{-1}} \setminus
\mathbb{D}_1^\circ$ for $1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem leftSpectrum_eq_annulus (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) =
      closedDisk (‖q‖⁻¹) \ openDisk 1 := by
  refine le_antisymm ?_ (annulus_closure_subset_leftSpectrum p hp_top hq0 hq_lt)
  intro lam hlam
  refine ⟨leftSpectrum_subset_closedDisk p hq_lt.le hq0 hlam, ?_⟩
  exact Set.disjoint_right.mp (openDisk_disjoint_leftSpectrum p hq_lt.le hq0) hlam

/-- The left spectrum is disjoint from the open unit disk:
$\sigma_l(T, S) \cap \mathbb{D}_1^\circ = \varnothing$. -/
theorem leftSpectrum_inter_openDisk_eq_empty {q : ℂ} (hq : ‖q‖ ≤ 1) (hq0 : q ≠ 0) :
    leftSpectrum q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) ∩ openDisk 1 =
      ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (openDisk_disjoint_leftSpectrum p hq hq0).symm

end

end LeftSpectrumExact

section UnitCircleAndCounterexample

noncomputable section

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

private lemma lp_toReal_pos (hp_top : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top

private lemma tendsto_norm_apply_zero (hp_top : p ≠ ∞) (x : lp (fun _ : ℕ ↦ ℂ) p) :
    Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := lp_toReal_pos p hp_top
  have hpow : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ p.toReal) atTop (𝓝 0) :=
    ((lp.memℓp x).summable hp_pos).tendsto_atTop_zero
  have hcont : Continuous fun t : ℝ ↦ t ^ p.toReal⁻¹ :=
    Real.continuous_rpow_const (inv_nonneg.mpr hp_pos.le)
  have hcomp := (hcont.tendsto 0).comp hpow
  rw [Real.zero_rpow (inv_ne_zero hp_pos.ne')] at hcomp
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma injective_sub_lpShift_all (lam : ℂ) :
    Function.Injective
      (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_cases hlam0 : lam = 0
  · subst hlam0
    apply injective_lpShift p
    have hx' : -(lpShift p x) = 0 := by simpa using hx
    simpa using neg_eq_zero.mp hx'
  · ext n
    induction n with
    | zero =>
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) p ↦ f 0) hx
      simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpShift_apply_zero, sub_zero, lp.coeFn_zero,
        Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left hlam0
    | succ k ih =>
      have hk := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) p ↦ f (k + 1)) hx
      simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpShift_apply_succ, ih, sub_zero, lp.coeFn_zero,
        Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hlam0

private lemma telescoping_sub_lpShift_circle (lam : ℂ) (x : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        lam ^ k *
          ((lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) x) k =
      lam ^ (N + 1) * x N := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [pow_zero, one_mul, zero_add, pow_one, sub_apply, smul_apply, one_apply_eq_self,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpShift_apply_zero,
      sub_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lpShift_apply_succ]
    ring

/-- On the unit circle $|\lambda| = 1$, $H^1(\mathcal{L}_\lambda(T, S)) = \{0\}$ for
$1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem subsingleton_leftComplex_circle_H1 (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    Subsingleton
      (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).H1 := by
  let K :=
    leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam
  rw [BanachComplex.ThreeTermComplex.subsingleton_h1_iff_range_eq_ker]
  refine le_antisymm K.range_d0_le_ker_d1 ?_
  rintro ⟨ζ, η⟩ hker
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, leftComplex_d1] at hker
  have hTζ :
      (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) ζ =
        lpDiagQ p q hq_lt.le η := by
    simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hker
  have hqlam : ‖q * lam‖ < 1 := by
    rw [norm_mul, hlam, mul_one]
    exact hq_lt
  have hpart (N : ℕ) :
      ∑ k ∈ Finset.range (N + 1), (q * lam) ^ k * η k = lam ^ (N + 1) * ζ N := by
    rw [← telescoping_sub_lpShift_circle p lam ζ N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hTζ, lpDiagQ_apply, mul_pow]
    ring
  have hsum : Summable fun k : ℕ ↦ (q * lam) ^ k * η k := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hqlam).mul_right ‖η‖) fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 η k) (by positivity)
  have htend1 :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (q * lam) ^ k * η k)
        atTop (𝓝 (phiLam p (q * lam) hqlam η)) := by
    rw [phiLam_apply]
    exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend2 : Tendsto (fun N : ℕ ↦ lam ^ (N + 1) * ζ N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun N : ℕ ↦ ‖lam ^ (N + 1) * ζ N‖) = fun N : ℕ ↦ ‖ζ N‖ := by
      funext N
      rw [norm_mul, norm_pow, hlam, one_pow, one_mul]
    rw [hnorm_eq]
    exact tendsto_norm_apply_zero p hp_top ζ
  have hphi0 : phiLam p (q * lam) hqlam η = 0 := by
    have hfn :
        (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (q * lam) ^ k * η k) =
          fun N : ℕ ↦ lam ^ (N + 1) * ζ N :=
      funext hpart
    rw [hfn] at htend1
    exact tendsto_nhds_unique htend1 htend2
  let u : lp (fun _ : ℕ ↦ ℂ) p := -interiorResolventOp p (q * lam) hqlam η
  let θ : lp (fun _ : ℕ ↦ ℂ) p := q • u
  have hu : (q * lam) • u - lpShift p u = η := by
    have hid := sub_lpShift_neg_interiorResolventOp_add p (q * lam) hqlam η
    simpa only [u, hphi0, zero_smul, add_zero, sub_apply, smul_apply, one_apply_eq_self] using hid
  have hθ2 : lam • θ - q⁻¹ • lpShift p θ = η := by
    dsimp only [θ]
    rw [map_smul, smul_smul, smul_smul, inv_mul_cancel₀ hq0, one_smul, mul_comm lam q]
    exact hu
  have hθ1 : lpDiagQ p q hq_lt.le θ = ζ := by
    apply injective_sub_lpShift_all p lam
    have hd10 := K.d1_d0 θ
    rw [leftComplex_d0, leftComplex_d1, hθ2] at hd10
    have h1 :
        (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p)
          (lpDiagQ p q hq_lt.le θ) = lpDiagQ p q hq_lt.le η := by
      simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hd10
    rw [h1, hTζ]
  refine ⟨θ, ?_⟩
  change K.d0 θ = (ζ, η)
  rw [leftComplex_d0]
  exact Prod.ext hθ1 hθ2

/-- On the unit circle $|\lambda| = 1$, $H^2(\mathcal{L}_\lambda(T, S)) \neq \{0\}$ for
$1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem nontrivial_leftComplex_circle_H2 (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1)
    {lam : ℂ} (hlam : ‖lam‖ = 1) :
    Nontrivial
      (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).H2 := by
  have hmem :
      lam ∈ leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) := by
    apply annulus_closure_subset_leftSpectrum p hp_top hq0 hq_lt
    simp only [Set.mem_sdiff, mem_closedDisk_iff, mem_openDisk_iff, not_lt, hlam]
    exact ⟨(one_le_inv₀ (norm_pos_iff.mpr hq0)).mpr hq_lt.le, le_rfl⟩
  rw [mem_leftSpectrum_iff,
    BanachComplex.ThreeTermComplex.isExact_iff_subsingleton_cohomology] at hmem
  rw [← not_subsingleton_iff_nontrivial]
  intro h2
  exact hmem ⟨subsingleton_leftComplex_H0 p hq_lt.le hq0 lam,
    subsingleton_leftComplex_circle_H1 p hp_top hq0 hq_lt hlam, h2⟩

private lemma eval_finset_sum_single (s : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) :
    (∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) p n (f n)) k = if k ∈ s then f k else 0 := by
  have h := map_sum (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) p k)
    (fun n ↦ lp.single (E := fun _ : ℕ ↦ ℂ) p n (f n)) s
  change (∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) p n (f n)) k =
    ∑ n ∈ s, (lp.single (E := fun _ : ℕ ↦ ℂ) p n (f n)) k at h
  rw [h]
  by_cases hk : k ∈ s
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hk hc, Finset.sum_eq_single k]
    · simp [lp.single_apply]
    · intro n _ hnk
      simp [lp.single_apply, Ne.symm hnk]
    · intro hc; exact absurd hk hc
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnk : k ≠ n := fun h' ↦ hk (h' ▸ hn)
    simp [lp.single_apply, hnk]

private lemma dense_range_leftComplex_d1 (hp_top : p ≠ ∞) {q : ℂ} (hq : ‖q‖ ≤ 1) (hq0 : q ≠ 0)
    (lam : ℂ) :
    Dense (LinearMap.range
      (leftComplex q (lpShift p) (lpDiagQ p q hq)
        (lpShift_comp_lpDiagQ p hq hq0) lam).d1.toLinearMap :
      Set (lp (fun _ : ℕ ↦ ℂ) p)) := by
  let K := leftComplex q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) lam
  have hp_pos : 0 < p.toReal := lp_toReal_pos p hp_top
  intro x
  let xN : ℕ → lp (fun _ : ℕ ↦ ℂ) p := fun N ↦ ∑ n ∈ Finset.range N, lp.single p n (x n)
  have hxN_mem (N : ℕ) : xN N ∈ (LinearMap.range K.d1.toLinearMap : Set _) := by
    change xN N ∈ LinearMap.range K.d1.toLinearMap
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    refine ⟨(0, -lp.single p n ((q ^ n)⁻¹ * x n)), ?_⟩
    change K.d1 (0, -lp.single p n ((q ^ n)⁻¹ * x n)) = lp.single p n (x n)
    rw [leftComplex_d1, smul_zero, map_zero, sub_self, zero_sub, map_neg, neg_neg, lpDiagQ_single,
      mul_inv_cancel_left₀ (pow_ne_zero n hq0)]
  have hsum : Summable fun k : ℕ ↦ ‖x k‖ ^ p.toReal := (lp.memℓp x).summable hp_pos
  have hnorm_pow (N : ℕ) :
      ‖x - xN N‖ ^ p.toReal =
        (∑' k : ℕ, ‖x k‖ ^ p.toReal) - ∑ k ∈ Finset.range N, ‖x k‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hp_pos]
    have hcoord (k : ℕ) :
        ‖(x - xN N) k‖ ^ p.toReal = if k < N then 0 else ‖x k‖ ^ p.toReal := by
      rw [lp.coeFn_sub, Pi.sub_apply, eval_finset_sum_single]
      by_cases hk : k < N
      · simp [hk, Real.zero_rpow hp_pos.ne']
      · simp [hk]
    have hts :
        ∑' k : ℕ, ‖(x - xN N) k‖ ^ p.toReal = ∑' k : ℕ, ‖x (k + N)‖ ^ p.toReal := by
      have hs1 : Summable fun k : ℕ ↦ ‖(x - xN N) k‖ ^ p.toReal :=
        (lp.memℓp (x - xN N)).summable hp_pos
      rw [← hs1.sum_add_tsum_nat_add N]
      have h0 : ∑ k ∈ Finset.range N, ‖(x - xN N) k‖ ^ p.toReal = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [hcoord, ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_range.mp hk) hc]
      rw [h0, zero_add]
      congr 1
      funext k
      rw [hcoord, ite_eq_right_iff.mpr fun hc ↦ by omega]
    rw [hts]
    have hsplit := hsum.sum_add_tsum_nat_add N
    linarith
  have htend_pow : Tendsto (fun N : ℕ ↦ ‖x - xN N‖ ^ p.toReal) atTop (𝓝 0) := by
    have ht :
        Tendsto (fun N : ℕ ↦ (∑' k : ℕ, ‖x k‖ ^ p.toReal) -
          ∑ k ∈ Finset.range N, ‖x k‖ ^ p.toReal) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, ‖x k‖ ^ p.toReal)).sub
        hsum.hasSum.tendsto_sum_nat
    exact ht.congr fun N ↦ (hnorm_pow N).symm
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖xN N - x‖) atTop (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ t ^ p.toReal⁻¹ :=
      Real.continuous_rpow_const (inv_nonneg.mpr hp_pos.le)
    have hcomp := (hcont.tendsto 0).comp htend_pow
    rw [Real.zero_rpow (inv_ne_zero hp_pos.ne')] at hcomp
    refine hcomp.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
      norm_sub_rev]
  have htend : Tendsto xN atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  exact mem_closure_of_tendsto htend (Eventually.of_forall hxN_mem)

/-- On the unit circle $|\lambda| = 1$, the second differential $l_\lambda^1$ does not have closed
range for $1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem not_isClosed_range_d1_of_norm_eq_one (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    ¬ IsClosed (LinearMap.range
      (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).d1.toLinearMap :
      Set (lp (fun _ : ℕ ↦ ℂ) p)) := by
  let K :=
    leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam
  intro hclosed
  have hdense := dense_range_leftComplex_d1 p hp_top hq_lt.le hq0 lam
  have huniv : (LinearMap.range K.d1.toLinearMap : Set (lp (fun _ : ℕ ↦ ℂ) p)) = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  have hsurj : Function.Surjective K.d1 := fun y ↦ by
    have hy : y ∈ (LinearMap.range K.d1.toLinearMap : Set _) := huniv ▸ Set.mem_univ y
    exact hy
  have hsub2 : Subsingleton K.H2 :=
    (BanachComplex.ThreeTermComplex.subsingleton_h2_iff_surjective K).mpr hsurj
  exact (not_nontrivial_iff_subsingleton.mpr hsub2)
    (nontrivial_leftComplex_circle_H2 p hp_top hq0 hq_lt hlam)

/-- On the unit circle $|\lambda| = 1$, the left complex $\mathcal{L}_\lambda(T, S)$ is not
Fredholm for $1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem not_isFredholmComplex_leftComplex_unit_circle (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    ¬ (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).IsFredholmComplex :=
  fun hF ↦ not_isClosed_range_d1_of_norm_eq_one p hp_top hq0 hq_lt hlam hF.isClosed_range.2

/-- Exact determination of the first left cohomology support:
$\Sigma_l^1(T, S) = \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1$. -/
theorem leftSigma_one_eq_open_annulus (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    leftSigma q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 =
      closedDisk (‖q‖⁻¹) \ closedDisk 1 := by
  ext lam
  rw [leftSigma_def, BanachComplex.cohomologySupport_one]
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedDisk_iff, not_le]
  constructor
  · intro h1
    have hmem :
        lam ∈ leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
          (lpShift_comp_lpDiagQ p hq_lt.le hq0) := by
      rw [leftSpectrum_def]
      refine BanachComplex.cohomologySupport_subset_taylorSpectrum _ 1 ?_
      rw [BanachComplex.cohomologySupport_one]
      exact h1
    rw [leftSpectrum_eq_annulus p hp_top hq0 hq_lt] at hmem
    simp only [Set.mem_sdiff, mem_closedDisk_iff, mem_openDisk_iff, not_lt] at hmem
    refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
    exact (not_nontrivial_iff_subsingleton.mpr
      (subsingleton_leftComplex_circle_H1 p hp_top hq0 hq_lt heq.symm)) h1
  · rintro ⟨hle, hgt⟩
    exact nontrivial_leftComplex_H1 p hp_top hq_lt.le hq0 hgt hle

/-- Exact determination of the second left Słodkowski upper spectrum:
$\sigma_l^{\delta, 2}(T, S) = \partial\mathbb{D}_1$. -/
theorem leftSlodkowskiDelta_two_eq_circle (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    leftSlodkowskiDelta q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 2 = circle 1 := by
  ext lam
  rw [leftSlodkowskiDelta_def, BanachComplex.slodkowskiDelta_two]
  simp only [Set.mem_ofPred_eq, mem_circle_iff]
  constructor
  · intro h2
    rcases lt_trichotomy ‖lam‖ 1 with hlt | heq | hgt
    · exact absurd h2 (not_nontrivial_iff_subsingleton.mpr
        (lemma_lemH0H2 p hq_lt.le hq0 hlt).2)
    · exact heq
    · exact absurd h2 (not_nontrivial_iff_subsingleton.mpr
        (subsingleton_leftComplex_H2 p hq_lt.le hq0 hgt))
  · exact nontrivial_leftComplex_circle_H2 p hp_top hq0 hq_lt

/-- Exact determination of $\sigma_l^{\pi, 1}(T, S) = \mathbb{D}_{|q|^{-1}} \setminus
\mathbb{D}_1^\circ$. -/
theorem leftSlodkowskiPi_one_eq_annulus (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    leftSlodkowskiPi q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 =
      closedDisk (‖q‖⁻¹) \ openDisk 1 := by
  refine le_antisymm ?_ ?_
  · rw [← leftSpectrum_eq_annulus p hp_top hq0 hq_lt, leftSlodkowskiPi_def, leftSpectrum_def]
    exact BanachComplex.slodkowskiPi_subset_taylorSpectrum _ 1
  · rintro lam ⟨hle, hnot⟩
    simp only [mem_closedDisk_iff, mem_openDisk_iff, not_lt] at hle hnot
    rw [leftSlodkowskiPi_def, BanachComplex.slodkowskiPi_one]
    rcases eq_or_lt_of_le hnot with heq | hgt
    · exact Or.inr (Or.inr (not_isClosed_range_d1_of_norm_eq_one p hp_top hq0 hq_lt heq.symm))
    · exact Or.inr (Or.inl (nontrivial_leftComplex_H1 p hp_top hq_lt.le hq0 hgt hle))

/-- Exact determination of $\sigma_l^{\delta, 1}(T, S) = \mathbb{D}_{|q|^{-1}} \setminus
\mathbb{D}_1^\circ$. -/
theorem leftSlodkowskiDelta_one_eq_annulus (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    leftSlodkowskiDelta q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 =
      closedDisk (‖q‖⁻¹) \ openDisk 1 := by
  refine le_antisymm ?_ ?_
  · rw [← leftSpectrum_eq_annulus p hp_top hq0 hq_lt, leftSlodkowskiDelta_def, leftSpectrum_def]
    exact BanachComplex.slodkowskiDelta_subset_taylorSpectrum _ 1
  · rintro lam ⟨hle, hnot⟩
    simp only [mem_closedDisk_iff, mem_openDisk_iff, not_lt] at hle hnot
    rw [leftSlodkowskiDelta_def, BanachComplex.slodkowskiDelta_one]
    rcases eq_or_lt_of_le hnot with heq | hgt
    · exact Or.inr (nontrivial_leftComplex_circle_H2 p hp_top hq0 hq_lt heq.symm)
    · exact Or.inl (nontrivial_leftComplex_H1 p hp_top hq_lt.le hq0 hgt hle)

/-- The point $1 \in \partial\mathbb{D}_1$ does not lie in $\Sigma_l^1(T, S)$ for
$1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem one_notMem_leftSigma_one (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    (1 : ℂ) ∉
      leftSigma q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 := by
  rw [leftSigma_one_eq_open_annulus p hp_top hq0 hq_lt]
  simp

/-- Counterexample to the unit-circle inclusion in $\Sigma_l^1(T, S)$: for every
$1 \le p < \infty$, $q \neq 0$, and $|q| < 1$, the equality
$\Sigma_l^1(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) =
\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$ fails because $1 \notin \Sigma_l^1(T, S)$
while $1 \in \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$. -/
theorem erratum_thTSE_counterexample (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    leftSigma q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 ∩
        (closedDisk (‖q‖⁻¹) \ openDisk 1) ≠
      closedDisk (‖q‖⁻¹) \ openDisk 1 := by
  intro heq
  have h1_mem : (1 : ℂ) ∈ closedDisk (‖q‖⁻¹) \ openDisk 1 := by
    simp only [Set.mem_sdiff, mem_closedDisk_iff, mem_openDisk_iff, norm_one, not_lt]
    exact ⟨(one_le_inv₀ (norm_pos_iff.mpr hq0)).mpr hq_lt.le, le_rfl⟩
  rw [← heq] at h1_mem
  exact one_notMem_leftSigma_one p hp_top hq0 hq_lt h1_mem.1

/-- Sharp repair of the $\Sigma_l^1$ formula in Theorem `thTSE`:
$\Sigma_l^1(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1) =
\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1$. -/
theorem leftSigma_one_inter_open_annulus (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    leftSigma q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 ∩
        (closedDisk (‖q‖⁻¹) \ closedDisk 1) =
      closedDisk (‖q‖⁻¹) \ closedDisk 1 := by
  rw [leftSigma_one_eq_open_annulus p hp_top hq0 hq_lt, Set.inter_self]

/-- Left Słodkowski $\pi$-spectrum on the closed annulus:
$\sigma_l^{\pi, 1}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) =
\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$. -/
theorem leftSlodkowskiPi_one_inter_annulus (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    leftSlodkowskiPi q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 ∩ (closedDisk (‖q‖⁻¹) \ openDisk 1) =
      closedDisk (‖q‖⁻¹) \ openDisk 1 := by
  rw [leftSlodkowskiPi_one_eq_annulus p hp_top hq0 hq_lt, Set.inter_self]

/-- Left Słodkowski $\delta$-spectrum on the closed annulus:
$\sigma_l^{\delta, 1}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) =
\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$. -/
theorem leftSlodkowskiDelta_one_inter_annulus (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    leftSlodkowskiDelta q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 ∩ (closedDisk (‖q‖⁻¹) \ openDisk 1) =
      closedDisk (‖q‖⁻¹) \ openDisk 1 := by
  rw [leftSlodkowskiDelta_one_eq_annulus p hp_top hq0 hq_lt, Set.inter_self]

/-- Vanishing of $\sigma_l^{\delta, 2}(T, S)$ on the half-open annulus
$\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1$. -/
theorem leftSlodkowskiDelta_two_inter_open_annulus (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    leftSlodkowskiDelta q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 2 ∩ (closedDisk (‖q‖⁻¹) \ closedDisk 1) = ∅ := by
  rw [leftSlodkowskiDelta_two_eq_circle p hp_top hq0 hq_lt]
  ext lam
  simp only [Set.mem_inter_iff, mem_circle_iff, Set.mem_sdiff, mem_closedDisk_iff, not_le,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 _ h3
  linarith

/-- Agreement of $\sigma_l^{\pi, 1}$ and $\sigma_l^{\delta, 1}$ on the open unit disk
$\mathbb{D}_1^\circ$ (both are empty). -/
theorem leftSlodkowskiPi_one_inter_openDisk_eq (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    leftSlodkowskiPi q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 ∩ openDisk 1 =
      leftSlodkowskiDelta q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 1 ∩ openDisk 1 := by
  rw [leftSlodkowskiPi_one_eq_annulus p hp_top hq0 hq_lt,
    leftSlodkowskiDelta_one_eq_annulus p hp_top hq0 hq_lt]

/-- Vanishing of $\sigma_l^{\delta, 2}(T, S)$ on the open unit disk $\mathbb{D}_1^\circ$. -/
theorem leftSlodkowskiDelta_two_inter_openDisk (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    leftSlodkowskiDelta q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) 2 ∩ openDisk 1 = ∅ := by
  rw [leftSlodkowskiDelta_two_eq_circle p hp_top hq0 hq_lt]
  ext lam
  simp only [Set.mem_inter_iff, mem_circle_iff, mem_openDisk_iff, Set.mem_empty_iff_false,
    iff_false, not_and, not_lt]
  intro h1
  linarith

end

end UnitCircleAndCounterexample

section EssentialSpectrum

noncomputable section

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- On the open annulus $1 < |\lambda| < |q|^{-1}$, the first cohomology of
$\mathcal{L}_\lambda(T, S)$ is topologically isomorphic to $\mathbb{C}$. -/
theorem nonempty_equiv_leftComplex_annulus_interior_H1 {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1)
    {lam : ℂ} (hlam_gt : 1 < ‖lam‖) (hlam_lt : ‖lam‖ < ‖q‖⁻¹) :
    Nonempty
      ((leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).H1 ≃L[ℂ] ℂ) := by
  let K :=
    leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam
  have hqlam : ‖q * lam‖ < 1 := by
    rw [norm_mul]
    calc ‖q‖ * ‖lam‖ < ‖q‖ * ‖q‖⁻¹ := mul_lt_mul_of_pos_left hlam_lt (norm_pos_iff.mpr hq0)
      _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq0)
  let Ker := LinearMap.ker K.d1.toLinearMap
  let φ : Ker →L[ℂ] ℂ :=
    { toFun := fun v ↦ phiLam p (q * lam) hqlam v.1.2
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _
      cont := ((phiLam p (q * lam) hqlam).continuous.comp continuous_snd).comp
        continuous_subtype_val }
  have hker : K.H1Submodule ≤ LinearMap.ker φ.toLinearMap := by
    intro v hv
    rw [K.mem_h1Submodule_iff] at hv
    obtain ⟨θ, hθ⟩ := hv
    have hv2 : v.1.2 = q⁻¹ •
        ((q * lam) • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) θ := by
      change (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).d0 θ = v.1 at hθ
      have hsnd := congrArg Prod.snd hθ
      rw [leftComplex_d0] at hsnd
      rw [← hsnd, sub_apply, smul_apply, one_apply_eq_self, smul_sub, smul_smul,
        inv_mul_cancel_left₀ hq0]
    have h0 := DFunLike.congr_fun (phiLam_comp_sub_lpShift p (q * lam) hqlam) θ
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
    change phiLam p (q * lam) hqlam v.1.2 = 0
    rw [hv2, map_smul, h0, smul_zero]
  let toLin : K.H1 →ₗ[ℂ] ℂ := K.H1Submodule.liftQ φ.toLinearMap hker
  let uT := (isUnit_sub_lpShift_of_one_lt_norm p hlam_gt).unit
  let Rlam : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := ↑uT⁻¹
  have hRlam (y : lp (fun _ : ℕ ↦ ℂ) p) :
      lam • Rlam y - lpShift p (Rlam y) = y := by
    have hmul : (uT : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) (Rlam y) = y := by
      rw [← mul_apply_eq_comp]
      change ((uT * uT⁻¹ : _ →L[ℂ] _) y) = y
      simp
    have hspec := (isUnit_sub_lpShift_of_one_lt_norm p hlam_gt).unit_spec
    change (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) (Rlam y) = y
    rw [← hspec]
    exact hmul
  have hv₀ : (Rlam (lp.single p 0 1), lp.single p 0 1) ∈ Ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, leftComplex_d1, hRlam, lpDiagQ_single,
      pow_zero, one_mul, sub_self]
  let v₀ : Ker := ⟨(Rlam (lp.single p 0 1), lp.single p 0 1), hv₀⟩
  let invCLM : ℂ →L[ℂ] K.H1 :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (Submodule.Quotient.mk v₀ : K.H1)
  refine ⟨{
    toFun := toLin
    invFun := invCLM
    map_add' := toLin.map_add
    map_smul' := toLin.map_smul
    left_inv := fun qv ↦ by
      obtain ⟨⟨⟨ζ, η⟩, hmem⟩, rfl⟩ := Submodule.Quotient.mk_surjective K.H1Submodule qv
      let c : ℂ := phiLam p (q * lam) hqlam η
      change Submodule.Quotient.mk (c • v₀) = Submodule.Quotient.mk ⟨(ζ, η), hmem⟩
      symm
      rw [Submodule.Quotient.eq, K.mem_h1Submodule_iff]
      let ζ' : lp (fun _ : ℕ ↦ ℂ) p := ζ - c • Rlam (lp.single p 0 1)
      let η' : lp (fun _ : ℕ ↦ ℂ) p := η - c • lp.single p 0 1
      have hphi0 : phiLam p (q * lam) hqlam η' = 0 := by
        simp [η', c, map_sub, map_smul]
      let u : lp (fun _ : ℕ ↦ ℂ) p := -interiorResolventOp p (q * lam) hqlam η'
      let θ : lp (fun _ : ℕ ↦ ℂ) p := q • u
      have hu : (q * lam) • u - lpShift p u = η' := by
        have hid := sub_lpShift_neg_interiorResolventOp_add p (q * lam) hqlam η'
        simpa only [u, hphi0, zero_smul, add_zero, sub_apply, smul_apply, one_apply_eq_self] using
          hid
      have hθ2 : lam • θ - q⁻¹ • lpShift p θ = η' := by
        dsimp only [θ]
        rw [map_smul, smul_smul, smul_smul, inv_mul_cancel₀ hq0, one_smul, mul_comm lam q]
        exact hu
      have hker' : lam • ζ' - lpShift p ζ' - lpDiagQ p q hq_lt.le η' = 0 := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, leftComplex_d1] at hmem
        have hmem0 : lam • Rlam (lp.single p 0 1) - lpShift p (Rlam (lp.single p 0 1)) -
            lpDiagQ p q hq_lt.le (lp.single p 0 1) = 0 := by
          rw [hRlam, lpDiagQ_single, pow_zero, one_mul, sub_self]
        calc lam • ζ' - lpShift p ζ' - lpDiagQ p q hq_lt.le η'
            = (lam • ζ - lpShift p ζ - lpDiagQ p q hq_lt.le η) -
                c • (lam • Rlam (lp.single p 0 1) - lpShift p (Rlam (lp.single p 0 1)) -
                  lpDiagQ p q hq_lt.le (lp.single p 0 1)) := by
              simp only [ζ', η', smul_sub, map_sub, map_smul, smul_comm lam c]
              abel
          _ = 0 := by rw [hmem, hmem0, smul_zero, sub_zero]
      have hθ1 : lpDiagQ p q hq_lt.le θ = ζ' := by
        apply injective_sub_lpShift_all p lam
        have hd10 := K.d1_d0 θ
        rw [leftComplex_d0, leftComplex_d1, hθ2] at hd10
        have h1 :
            (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p)
              (lpDiagQ p q hq_lt.le θ) = lpDiagQ p q hq_lt.le η' := by
          simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hd10
        have h2 :
            (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) ζ' =
              lpDiagQ p q hq_lt.le η' := by
          simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hker'
        rw [h1, h2]
      refine ⟨θ, ?_⟩
      change K.d0 θ = (ζ, η) - c • (Rlam (lp.single p 0 1), lp.single p 0 1)
      rw [leftComplex_d0]
      exact Prod.ext hθ1 hθ2
    right_inv := fun c ↦ by
      change phiLam p (q * lam) hqlam (c • lp.single p 0 1) = c
      rw [map_smul, phiLam_single_zero, smul_eq_mul, mul_one]
    continuous_toFun := continuous_quot_lift _ φ.continuous
    continuous_invFun := invCLM.continuous }⟩

/-- On the open annulus $1 < |\lambda| < |q|^{-1}$, the left complex $\mathcal{L}_\lambda(T, S)$
is a Fredholm complex. -/
theorem isFredholmComplex_leftComplex_of_annulus_interior {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1)
    {lam : ℂ} (hlam_gt : 1 < ‖lam‖) (hlam_lt : ‖lam‖ < ‖q‖⁻¹) :
    (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
      (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).IsFredholmComplex := by
  rw [BanachComplex.ThreeTermComplex.isFredholmComplex_def]
  have _ : Subsingleton (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
      (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).H0 :=
    subsingleton_leftComplex_H0 p hq_lt.le hq0 lam
  have _ : Subsingleton (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
      (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).H2 :=
    subsingleton_leftComplex_H2 p hq_lt.le hq0 hlam_gt
  obtain ⟨e1⟩ := nonempty_equiv_leftComplex_annulus_interior_H1 p hq0 hq_lt hlam_gt hlam_lt
  exact ⟨inferInstance, e1.symm.toLinearEquiv.finiteDimensional, inferInstance⟩

private def outerBlockVec (μ : ℂ) (N : ℕ) : lp (fun _ : ℕ ↦ ℂ) p :=
  ∑ n ∈ Finset.Ico N (2 * N), lp.single p n ((μ⁻¹) ^ n)

private lemma outerBlockVec_apply (μ : ℂ) (N k : ℕ) :
    outerBlockVec p μ N k = if k ∈ Finset.Ico N (2 * N) then (μ⁻¹) ^ k else 0 :=
  eval_finset_sum_single p (Finset.Ico N (2 * N)) (fun n ↦ (μ⁻¹) ^ n) k

private lemma norm_outerBlockVec (hp_top : p ≠ ∞) {μ : ℂ} (hμ : ‖μ‖ = 1) (N : ℕ) :
    ‖outerBlockVec p μ N‖ = (N : ℝ) ^ p.toReal⁻¹ := by
  have hp_pos : 0 < p.toReal := lp_toReal_pos p hp_top
  have hμinv : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  have hpow : ‖outerBlockVec p μ N‖ ^ p.toReal = (N : ℝ) := by
    rw [lp.norm_rpow_eq_tsum hp_pos, tsum_eq_sum (s := Finset.Ico N (2 * N))]
    · have hterm (k : ℕ) (hk : k ∈ Finset.Ico N (2 * N)) :
          ‖outerBlockVec p μ N k‖ ^ p.toReal = 1 := by
        rw [outerBlockVec_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hk hc, norm_pow, hμinv,
          one_pow, Real.one_rpow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        show 2 * N - N = N by omega]
    · intro k hk
      rw [outerBlockVec_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc hk, norm_zero,
        Real.zero_rpow hp_pos.ne']
  calc ‖outerBlockVec p μ N‖ = (‖outerBlockVec p μ N‖ ^ p.toReal) ^ p.toReal⁻¹ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    _ = (N : ℝ) ^ p.toReal⁻¹ := by rw [hpow]

private lemma norm_lpDiagQ_outerBlockVec_le (hp_top : p ≠ ∞) {q μ : ℂ} (hq_lt : ‖q‖ < 1)
    (hμ : ‖μ‖ = 1) (N : ℕ) :
    ‖lpDiagQ p q hq_lt.le (outerBlockVec p μ N)‖ ≤ ‖outerBlockVec p μ N‖ * ‖q‖ ^ N := by
  have hp_pos : 0 < p.toReal := lp_toReal_pos p hp_top
  have hμinv : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos,
    lp.norm_rpow_eq_tsum hp_pos, tsum_eq_sum (s := Finset.Ico N (2 * N))]
  · calc ∑ k ∈ Finset.Ico N (2 * N), ‖lpDiagQ p q hq_lt.le (outerBlockVec p μ N) k‖ ^ p.toReal
        ≤ ∑ _k ∈ Finset.Ico N (2 * N), (‖q‖ ^ N) ^ p.toReal := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [lpDiagQ_apply, outerBlockVec_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hk hc,
            norm_mul, norm_pow, norm_pow, hμinv, one_pow, mul_one]
          exact Real.rpow_le_rpow (by positivity)
            (pow_le_pow_of_le_one (norm_nonneg q) hq_lt.le (Finset.mem_Ico.mp hk).1) hp_pos.le
      _ = (N : ℝ) * (‖q‖ ^ N) ^ p.toReal := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * N - N = N by omega]
      _ = (‖outerBlockVec p μ N‖ * ‖q‖ ^ N) ^ p.toReal := by
          rw [Real.mul_rpow (norm_nonneg _) (by positivity), norm_outerBlockVec p hp_top hμ N,
            ← Real.rpow_mul (Nat.cast_nonneg N), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  · intro k hk
    rw [lpDiagQ_apply, outerBlockVec_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc hk, mul_zero,
      norm_zero, Real.zero_rpow hp_pos.ne']

private lemma sub_lpShift_outerBlockVec {μ : ℂ} (hμ0 : μ ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    μ • outerBlockVec p μ N - lpShift p (outerBlockVec p μ N) =
      lp.single p N (μ * (μ⁻¹) ^ N) - lp.single p (2 * N) ((μ⁻¹) ^ (2 * N - 1)) := by
  ext k
  cases k with
  | zero =>
    have h0N : (0 : ℕ) ≠ N := by omega
    have h02N : (0 : ℕ) ≠ 2 * N := by omega
    have h0mem : (0 : ℕ) ∉ Finset.Ico N (2 * N) := Finset.mem_Ico.not.mpr (by omega)
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lpShift_apply_zero, sub_zero, outerBlockVec_apply, h0mem, ↓reduceIte, mul_zero,
      lp.coeFn_single, Pi.single_apply, h0N, h02N]
  | succ m =>
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lpShift_apply_succ, outerBlockVec_apply, lp.coeFn_single, Pi.single_apply]
    by_cases h1 : m + 1 < N
    · have ha : m + 1 ∉ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
      have hb : m ∉ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
      have hc : m + 1 ≠ N := by omega
      have hd : m + 1 ≠ 2 * N := by omega
      simp only [ha, hb, hc, hd, ↓reduceIte, mul_zero, sub_self]
    · by_cases h2 : m + 1 = N
      · have ha : m + 1 ∈ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
        have hb : m ∉ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
        have hd : m + 1 ≠ 2 * N := by omega
        simp only [ha, hb, hd, ↓reduceIte, sub_zero]
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, h2]
      · by_cases h3 : m + 1 < 2 * N
        · have ha : m + 1 ∈ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
          have hb : m ∈ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
          have hd : m + 1 ≠ 2 * N := by omega
          simp only [ha, hb, h2, hd, ↓reduceIte, sub_self]
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul, sub_self]
        · by_cases h4 : m + 1 = 2 * N
          · have ha : m + 1 ∉ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
            have hb : m ∈ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
            have hm : m = 2 * N - 1 := by omega
            simp only [ha, hb, h2, ↓reduceIte, mul_zero, zero_sub]
            rw [ite_eq_left_iff.mpr fun hc ↦ absurd h4 hc, hm]
          · have ha : m + 1 ∉ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
            have hb : m ∉ Finset.Ico N (2 * N) := by simp [Finset.mem_Ico]; omega
            simp only [ha, hb, h2, h4, ↓reduceIte, mul_zero, sub_self]

private lemma norm_sub_inv_lpShift_outerBlockVec_le {q lam : ℂ} (hq0 : q ≠ 0)
    (hlam : ‖lam‖ = ‖q‖⁻¹) {N : ℕ} (hN : 1 ≤ N) :
    ‖lam • outerBlockVec p (q * lam) N - q⁻¹ • lpShift p (outerBlockVec p (q * lam) N)‖ ≤
      2 * ‖q‖⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  let μ : ℂ := q * lam
  have hμ_norm : ‖μ‖ = 1 := by
    rw [norm_mul, hlam, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq0)]
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp (by rw [hμ_norm]; exact zero_lt_one)
  have hμinv : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ_norm, inv_one]
  have hfac :
      lam • outerBlockVec p μ N - q⁻¹ • lpShift p (outerBlockVec p μ N) =
        q⁻¹ • (μ • outerBlockVec p μ N - lpShift p (outerBlockVec p μ N)) := by
    rw [smul_sub, smul_smul, show q⁻¹ * μ = lam by
      dsimp only [μ]; rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul]]
  have h1 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) p N (μ * (μ⁻¹) ^ N)‖ = 1 := by
    rw [lp.norm_single hp0, norm_mul, norm_pow, hμ_norm, hμinv, one_pow, mul_one]
  have h2 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) p (2 * N) ((μ⁻¹) ^ (2 * N - 1))‖ = 1 := by
    rw [lp.norm_single hp0, norm_pow, hμinv, one_pow]
  have hμ_le : ‖μ • outerBlockVec p μ N - lpShift p (outerBlockVec p μ N)‖ ≤ 2 := by
    rw [sub_lpShift_outerBlockVec p hμ0 hN]
    refine (norm_sub_le _ _).trans ?_
    rw [h1, h2]
    norm_num
  rw [hfac, norm_smul, norm_inv]
  calc ‖q‖⁻¹ * ‖μ • outerBlockVec p μ N - lpShift p (outerBlockVec p μ N)‖
      ≤ ‖q‖⁻¹ * 2 := mul_le_mul_of_nonneg_left hμ_le (inv_nonneg.mpr (norm_nonneg q))
    _ = 2 * ‖q‖⁻¹ := mul_comm _ _

/-- On the outer circle $|\lambda| = |q|^{-1}$, the first differential $l_\lambda^0$ does not have
closed range for $1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem not_isClosed_range_d0_of_norm_eq_inv (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) {lam : ℂ} (hlam : ‖lam‖ = ‖q‖⁻¹) :
    ¬ IsClosed (LinearMap.range
      (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).d0.toLinearMap :
      Set (lp (fun _ : ℕ ↦ ℂ) p × lp (fun _ : ℕ ↦ ℂ) p)) := by
  let K :=
    leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam
  intro hclosed
  have hp_pos : 0 < p.toReal := lp_toReal_pos p hp_top
  have hinj : Function.Injective K.d0 :=
    (BanachComplex.ThreeTermComplex.subsingleton_h0_iff_injective K).mp
      (subsingleton_leftComplex_H0 p hq_lt.le hq0 lam)
  obtain ⟨C, hC⟩ := K.d0.antilipschitz_of_injective_of_isClosed_range hinj hclosed
  have hμ_norm : ‖q * lam‖ = 1 := by
    rw [norm_mul, hlam, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq0)]
  have hbound (n : ℕ) :
      (1 : ℝ) ≤ (C : ℝ) * max (‖q‖ ^ (n + 1)) (2 * ‖q‖⁻¹ / ((n + 1 : ℕ) : ℝ) ^ p.toReal⁻¹) := by
    have hN : 1 ≤ n + 1 := Nat.succ_pos n
    let v := outerBlockVec p (q * lam) (n + 1)
    have hv_norm : ‖v‖ = ((n + 1 : ℕ) : ℝ) ^ p.toReal⁻¹ :=
      norm_outerBlockVec p hp_top hμ_norm (n + 1)
    have hvpos : 0 < ‖v‖ := by
      rw [hv_norm]
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    have hanti : ‖v‖ ≤ (C : ℝ) * ‖K.d0 v‖ := by
      simpa [dist_zero_right] using hC.le_mul_dist v 0
    have hd0_le : ‖K.d0 v‖ ≤ max (‖v‖ * ‖q‖ ^ (n + 1)) (2 * ‖q‖⁻¹) := by
      rw [leftComplex_d0, Prod.norm_def]
      exact max_le_max (norm_lpDiagQ_outerBlockVec_le p hp_top hq_lt hμ_norm (n + 1))
        (norm_sub_inv_lpShift_outerBlockVec_le p hq0 hlam hN)
    have hmul_le : ‖v‖ ≤ (C : ℝ) * max (‖v‖ * ‖q‖ ^ (n + 1)) (2 * ‖q‖⁻¹) :=
      hanti.trans (mul_le_mul_of_nonneg_left hd0_le C.coe_nonneg)
    have hmax_le :
        max (‖v‖ * ‖q‖ ^ (n + 1)) (2 * ‖q‖⁻¹) / ‖v‖ ≤
          max (‖q‖ ^ (n + 1)) (2 * ‖q‖⁻¹ / ‖v‖) := by
      rw [div_le_iff₀ hvpos]
      refine max_le ?_ ?_
      · rw [mul_comm ‖v‖]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hvpos.le
      · calc 2 * ‖q‖⁻¹ = (2 * ‖q‖⁻¹ / ‖v‖) * ‖v‖ := (div_mul_cancel₀ _ hvpos.ne').symm
          _ ≤ max (‖q‖ ^ (n + 1)) (2 * ‖q‖⁻¹ / ‖v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hvpos.le
    have hdiv := (div_le_div_iff_of_pos_right hvpos).mpr hmul_le
    rw [div_self hvpos.ne', mul_div_assoc] at hdiv
    exact hdiv.trans ((mul_le_mul_of_nonneg_left hmax_le C.coe_nonneg).trans_eq (by rw [hv_norm]))
  have htend1 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq_lt).comp (tendsto_add_atTop_nat 1)
  have htend2 :
      Tendsto (fun n : ℕ ↦ 2 * ‖q‖⁻¹ / ((n + 1 : ℕ) : ℝ) ^ p.toReal⁻¹) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (inv_pos.mpr hp_pos)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have htend_rhs :
      Tendsto (fun n : ℕ ↦
        (C : ℝ) * max (‖q‖ ^ (n + 1)) (2 * ‖q‖⁻¹ / ((n + 1 : ℕ) : ℝ) ^ p.toReal⁻¹))
        atTop (𝓝 0) := by
    simpa [max_self] using tendsto_const_nhds.mul (htend1.max htend2)
  have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto htend_rhs (Eventually.of_forall hbound)
  norm_num at hcontra

/-- On the outer circle $|\lambda| = |q|^{-1}$, the left complex $\mathcal{L}_\lambda(T, S)$ is
not Fredholm for $1 \le p < \infty$, $q \neq 0$, and $|q| < 1$. -/
theorem not_isFredholmComplex_leftComplex_outer_circle (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) {lam : ℂ} (hlam : ‖lam‖ = ‖q‖⁻¹) :
    ¬ (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).IsFredholmComplex :=
  fun hF ↦ not_isClosed_range_d0_of_norm_eq_inv p hp_top hq0 hq_lt hlam hF.isClosed_range.1

/-- Complete characterization of Fredholmness of $\mathcal{L}_\lambda(T, S)$ for
$1 \le p < \infty$, $q \neq 0$, and $|q| < 1$: $\mathcal{L}_\lambda(T, S)$ fails to be Fredholm
precisely on $\partial\mathbb{D}_1 \cup \partial\mathbb{D}_{|q|^{-1}}$. -/
theorem essentialSpectrum_leftComplex_eq (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    BanachComplex.essentialSpectrum
        (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0)) =
      circle 1 ∪ circle (‖q‖⁻¹) := by
  ext lam
  rw [BanachComplex.mem_essentialSpectrum_iff, Set.mem_union, mem_circle_iff, mem_circle_iff]
  constructor
  · intro hnotF
    rcases lt_trichotomy ‖lam‖ 1 with hlt | heq1 | hgt1
    · exact absurd (isExact_leftComplex_of_norm_lt_one p hq_lt.le hq0 hlt).isFredholmComplex hnotF
    · exact Or.inl heq1
    · rcases lt_trichotomy ‖lam‖ (‖q‖⁻¹) with hltq | heqq | hgtq
      · exact absurd
          (isFredholmComplex_leftComplex_of_annulus_interior p hq0 hq_lt hgt1 hltq) hnotF
      · exact Or.inr heqq
      · have hnot_mem :
            lam ∉ leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
              (lpShift_comp_lpDiagQ p hq_lt.le hq0) := fun hmem ↦
          not_le.mpr hgtq (mem_closedDisk_iff (‖q‖⁻¹) lam |>.mp
            (leftSpectrum_subset_closedDisk p hq_lt.le hq0 hmem))
        rw [mem_leftSpectrum_iff, not_not] at hnot_mem
        exact absurd hnot_mem.isFredholmComplex hnotF
  · rintro (h1 | hq)
    · exact not_isFredholmComplex_leftComplex_unit_circle p hp_top hq0 hq_lt h1
    · exact not_isFredholmComplex_leftComplex_outer_circle p hp_top hq0 hq_lt hq

/-- Joint essential spectrum of the shift–diagonal pair on $\ell^p$ ($1 \le p < \infty$,
$q \neq 0$, $|q| < 1$):
$\sigma_e(T, S) = (\partial\mathbb{D}_1 \cup \partial\mathbb{D}_{|q|^{-1}}) \times \{0\}$. -/
theorem jointEssentialSpectrum_lpShift_lpDiagQ (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    jointEssentialSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 =
      (circle 1 ∪ circle (‖q‖⁻¹)) ×ˢ {(0 : ℂ)} := by
  let T := lpShift p
  let S := lpDiagQ p q hq_lt.le
  let hTS := lpShift_comp_lpDiagQ p hq_lt.le hq0
  ext z
  simp only [jointEssentialSpectrum_def, Set.mem_image, BanachComplex.mem_essentialSpectrum_iff,
    Subtype.exists, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, hnotF, rfl⟩
    have hxy : w ∈ cx ∪ cy := cxy_eq_cx_union_cy ▸ hw
    rcases hxy with hx | hy
    · have hw2 : w.2 = 0 := (mem_cx_iff w).mp hx
      have hweq : (⟨(w.1, (0 : ℂ)), by simp⟩ : cxy) = ⟨w, hw⟩ :=
        Subtype.ext (Prod.ext rfl hw2.symm)
      have hnotL : ¬ (leftComplex q T S hTS w.1).IsFredholmComplex := fun hL ↦
        hnotF (hweq ▸ (quantumKoszulComplexLeftIso q T S hTS hq0 w.1).isFredholmComplex_iff.mpr hL)
      have hmem : w.1 ∈ circle 1 ∪ circle (‖q‖⁻¹) := by
        rw [← essentialSpectrum_leftComplex_eq p hp_top hq0 hq_lt,
          BanachComplex.mem_essentialSpectrum_iff]
        exact hnotL
      exact ⟨hmem, hw2⟩
    · exfalso
      have hw1 : w.1 = 0 := (mem_cy_iff w).mp hy
      have hweq : (⟨((0 : ℂ), w.2), by simp⟩ : cxy) = ⟨w, hw⟩ :=
        Subtype.ext (Prod.ext hw1.symm rfl)
      have hR : (rightComplex q T S hTS hq0 w.2).IsFredholmComplex := by
        by_cases h1 : w.2 = 1
        · rw [h1]
          exact isFredholmComplex_rightComplex_one p hq_lt.le hq0
        · exact (isExact_rightComplex_of_ne_one p hq_lt.le hq0 h1).isFredholmComplex
      exact hnotF
        (hweq ▸ (quantumKoszulComplexRightIso q T S hTS hq0 w.2).isFredholmComplex_iff.mpr hR)
  · rintro ⟨hmem, hz2⟩
    refine ⟨z, by rw [mem_cxy_iff, hz2, mul_zero], ?_, rfl⟩
    have hnotL : ¬ (leftComplex q T S hTS z.1).IsFredholmComplex := by
      rw [← BanachComplex.mem_essentialSpectrum_iff,
        essentialSpectrum_leftComplex_eq p hp_top hq0 hq_lt]
      exact hmem
    have hzeq : (⟨(z.1, (0 : ℂ)), by simp⟩ : cxy) = ⟨z, by rw [mem_cxy_iff, hz2, mul_zero]⟩ :=
      Subtype.ext (Prod.ext rfl hz2.symm)
    intro hK
    rw [← hzeq] at hK
    exact hnotL ((quantumKoszulComplexLeftIso q T S hTS hq0 z.1).isFredholmComplex_iff.mp hK)

end

end EssentialSpectrum

section MainTheorem

noncomputable section

/-- Main spectral description for the unilateral shift $T$ and compact diagonal $q$-operator $S$
on $\ell^p(\mathbb{N}, \mathbb{C})$ with $1 \le p < \infty$, $q \neq 0$, and $|q| < 1$:
- $\sigma_l(T, S) = \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$ (in particular,
  $\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ \subseteq \sigma_l(T, S) \subseteq
  \mathbb{D}_{|q|^{-1}}$ and $\sigma_l(T, S) \cap \mathbb{D}_1^\circ = \varnothing$);
- $\sigma_e(T, S) = (\partial\mathbb{D}_1 \cup \partial\mathbb{D}_{|q|^{-1}}) \times \{0\}$;
- $\sigma_l^{\pi, 1}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) =
  \sigma_l^{\delta, 1}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) =
  \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$ and
  $\Sigma_l^1(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1) =
  \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1$ (sharp form of the unit-circle identity,
  complementing `erratum_thTSE_counterexample`);
- $\sigma_l^{\delta, 2}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1) = \varnothing$;
- $\sigma_l^{\pi, 1}(T, S) \cap \mathbb{D}_1^\circ =
  \sigma_l^{\delta, 1}(T, S) \cap \mathbb{D}_1^\circ$ and
  $\sigma_l^{\delta, 2}(T, S) \cap \mathbb{D}_1^\circ = \varnothing$;
- $\sigma_r^{\pi, 0}(T, S) = \varnothing$,
  $\sigma_r^{\pi, 1}(T, S) = \sigma_r^{\pi, 2}(T, S) = \sigma_r(T, S) = \{1\}$, and
  $\sigma_r^{\delta, i}(T, S) = \{1\}$ for all $0 \le i \le 2$. -/
theorem theorem_thTSE (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    let T := lpShift p
    let S := lpDiagQ p q hq_lt.le
    let hTS := lpShift_comp_lpDiagQ p hq_lt.le hq0
    (closedDisk (‖q‖⁻¹) \ openDisk 1 ⊆ leftSpectrum q T S hTS) ∧
      (leftSpectrum q T S hTS ⊆ closedDisk (‖q‖⁻¹)) ∧
      (leftSpectrum q T S hTS = closedDisk (‖q‖⁻¹) \ openDisk 1) ∧
      (jointEssentialSpectrum q T S hTS hq0 = (circle 1 ∪ circle (‖q‖⁻¹)) ×ˢ {(0 : ℂ)}) ∧
      (leftSlodkowskiPi q T S hTS 1 ∩ (closedDisk (‖q‖⁻¹) \ openDisk 1) =
        closedDisk (‖q‖⁻¹) \ openDisk 1) ∧
      (leftSigma q T S hTS 1 ∩ (closedDisk (‖q‖⁻¹) \ closedDisk 1) =
        closedDisk (‖q‖⁻¹) \ closedDisk 1) ∧
      (leftSlodkowskiDelta q T S hTS 1 ∩ (closedDisk (‖q‖⁻¹) \ openDisk 1) =
        closedDisk (‖q‖⁻¹) \ openDisk 1) ∧
      (leftSlodkowskiDelta q T S hTS 2 ∩ (closedDisk (‖q‖⁻¹) \ closedDisk 1) = ∅) ∧
      (leftSlodkowskiPi q T S hTS 1 ∩ openDisk 1 =
        leftSlodkowskiDelta q T S hTS 1 ∩ openDisk 1) ∧
      (leftSlodkowskiDelta q T S hTS 2 ∩ openDisk 1 = ∅) ∧
      (rightSlodkowskiPi q T S hTS hq0 0 = ∅) ∧
      (rightSlodkowskiPi q T S hTS hq0 1 = {1}) ∧
      (rightSlodkowskiPi q T S hTS hq0 2 = {1}) ∧
      (rightSpectrum q T S hTS hq0 = {1}) ∧
      (∀ i : ℕ, i ≤ 2 → rightSlodkowskiDelta q T S hTS hq0 i = {1}) :=
  ⟨annulus_closure_subset_leftSpectrum p hp_top hq0 hq_lt,
    leftSpectrum_subset_closedDisk p hq_lt.le hq0,
    leftSpectrum_eq_annulus p hp_top hq0 hq_lt,
    jointEssentialSpectrum_lpShift_lpDiagQ p hp_top hq0 hq_lt,
    leftSlodkowskiPi_one_inter_annulus p hp_top hq0 hq_lt,
    leftSigma_one_inter_open_annulus p hp_top hq0 hq_lt,
    leftSlodkowskiDelta_one_inter_annulus p hp_top hq0 hq_lt,
    leftSlodkowskiDelta_two_inter_open_annulus p hp_top hq0 hq_lt,
    leftSlodkowskiPi_one_inter_openDisk_eq p hp_top hq0 hq_lt,
    leftSlodkowskiDelta_two_inter_openDisk p hp_top hq0 hq_lt,
    rightSlodkowskiPi_zero_eq_empty p hq_lt.le hq0,
    rightSlodkowskiPi_eq_singleton_one p hq_lt.le hq0 le_rfl,
    rightSlodkowskiPi_eq_singleton_one p hq_lt.le hq0 (by omega),
    rightSpectrum_eq_singleton_one p hq_lt.le hq0,
    fun _ hi ↦ rightSlodkowskiDelta_eq_singleton_one p hq_lt.le hq0 hi⟩

/-- Failure of the conventional forward and backward projection properties for `(lpShift p,
lpDiagQ p q)` when $1 \le p < \infty$, $q \neq 0$, and $0 < |q| < 1$ (`main.tex:230-233`,
`main.tex:1090-1097`):
- $\sigma_x(T, S) \nsubseteq \sigma(T) \times \{0\}$;
- $\{0\} \times \sigma(S) \nsubseteq \sigma_y(T, S)$. -/
theorem not_forward_and_not_backward_projection_lpShift_lpDiagQ (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    let T := lpShift p
    let S := lpDiagQ p q hq_lt.le
    let hTS := lpShift_comp_lpDiagQ p hq_lt.le hq0
    ¬ (sigmaX q T S hTS hq0 ⊆ (fun lam ↦ (lam, (0 : ℂ))) '' spectrum ℂ T) ∧
      ¬ ((fun mu ↦ ((0 : ℂ), mu)) '' spectrum ℂ S ⊆ sigmaY q T S hTS hq0) := by
  intro T S hTS
  refine ⟨?_, ?_⟩
  · intro hsub
    have hnorm_inv : ‖(‖q‖⁻¹ : ℂ)‖ = ‖q‖⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)]
    have hinv_mem : ((‖q‖⁻¹ : ℂ), (0 : ℂ)) ∈ sigmaX q T S hTS hq0 := by
      rw [sigmaX_eq_leftSpectrum_prod, leftSpectrum_eq_annulus p hp_top hq0 hq_lt]
      refine ⟨(‖q‖⁻¹ : ℂ), ?_, rfl⟩
      simp only [Set.mem_sdiff, mem_closedDisk_iff, mem_openDisk_iff, not_lt, hnorm_inv]
      exact ⟨le_rfl, ((one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hq_lt).le⟩
    obtain ⟨lam, hlam, hpair⟩ := hsub hinv_mem
    have hlam_eq : lam = (‖q‖⁻¹ : ℂ) := congrArg Prod.fst hpair
    rw [spectrum_lpShift_eq_closedDisk, mem_closedDisk_iff, hlam_eq, hnorm_inv] at hlam
    have hgt : 1 < ‖q‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hq_lt
    linarith
  · intro hsub
    have hq_mem : ((0 : ℂ), q) ∈ (fun mu ↦ ((0 : ℂ), mu)) '' spectrum ℂ S := by
      refine ⟨q, ?_, rfl⟩
      rw [spectrum_lpDiagQ p hq_lt]
      exact Or.inr ⟨1, pow_one q⟩
    have hy := hsub hq_mem
    rw [sigmaY_lpShift_lpDiagQ_eq_singleton p hq_lt.le hq0, Set.mem_singleton_iff] at hy
    have hq1 : q = 1 := congrArg Prod.snd hy
    rw [hq1, norm_one] at hq_lt
    exact lt_irrefl 1 hq_lt

/-- Unconditional joint-hypothesis non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{C})$ with
$q = 1/2$: all standing hypotheses (`q ≠ 0`, `q ≠ 1`, `‖q‖ < 1`, `T ∘ S = q⁻¹ • S ∘ T`, and
`QuantumPlaneModuleOfPair`) are simultaneously inhabited, `σ(T, S) = cxy \ res(T, S)` is
nonempty and compact, and both forward and backward projection inclusions fail. -/
theorem quantumPlane_banachModule_witness :
    let q : ℂ := 1 / 2
    have hq0 : q ≠ 0 := by norm_num
    have hq_lt : ‖q‖ < 1 := by norm_num
    let T := lpShift 2
    let S := lpDiagQ 2 q hq_lt.le
    let hTS := lpShift_comp_lpDiagQ 2 hq_lt.le hq0
    q ≠ 1 ∧
      Nonempty (WeakDual.characterSpace ℂ (QuantumPlaneAnalytic q) ≃ cxy) ∧
      jointSpectrum q T S hTS hq0 = cxy \ resolventSet q (QuantumPlaneModuleOfPair T S hTS) ∧
      (jointSpectrum q T S hTS hq0).Nonempty ∧
      IsCompact (jointSpectrum q T S hTS hq0) ∧
      ¬ (sigmaX q T S hTS hq0 ⊆ (fun lam ↦ (lam, (0 : ℂ))) '' spectrum ℂ T) ∧
      ¬ ((fun mu ↦ ((0 : ℂ), mu)) '' spectrum ℂ S ⊆ sigmaY q T S hTS hq0) := by
  intro q hq0 hq_lt T S hTS
  have hq1 : q ≠ 1 := by norm_num
  have hqnorm : ‖q‖ ≠ 1 := ne_of_lt hq_lt
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa [lp.single_apply] using congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h)⟩⟩
  obtain ⟨hfwd, hbwd⟩ :=
    not_forward_and_not_backward_projection_lpShift_lpDiagQ 2 hp_top hq0 hq_lt
  obtain ⟨hne, hcomp⟩ := proposition_propNVs q T S hTS hq0 hqnorm
  exact ⟨hq1, ⟨specEquivCxy hq1⟩, lemma_lemRESTS_sharp hq0 T S hTS, hne, hcomp, hfwd, hbwd⟩

end

end MainTheorem

end Papers.arxiv_2412_04824
