module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "Polynomial-free unisolvence of polyharmonic splines with odd exponent by random sampling",
   arXiv:2401.13322, https://arxiv.org/abs/2401.13322. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Probability.Density
public import Papers.arxiv_2401_13322.AnalyticKernel
public import Papers.arxiv_2401_13322.DeterminantAlgebra

import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost Sure Polynomial-Free Unisolvence of Odd-Order Polyharmonic Splines

This module completes the formalization of Sommariva--Vianello's almost-sure polynomial-free
unisolvence theorem for odd-order radial power polyharmonic splines $\Phi_{2k+1}(x, y) =
\|x - y\|^{2k+1}$ sampled i.i.d. from an absolutely continuous distribution on an open connected
subset $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$):

1. **Bordered determinant analyticity and Lebesgue nullity (`BorderedNullity`)**:
   - Non-vanishing of the inductive bordered determinant `z ↦ (stepWMatrix (2 * k + 1) x z).det`,
     its real-analyticity off the center set, and Lebesgue nullity of its zero locus via
     Mityagin's theorem (`volume_det_stepWMatrix_eq_zero`).
   - Non-vanishing of the symmetric bordered kernel matrix determinant
     `z ↦ (RadialBasis.phsKernelMatrix (2 * k + 1) (Fin.snoc x z)).det` via the quadratic-linear
     expansion `phsKernelMatrix_snoc_det_eq`, local analytic continuation on punctured balls, and
     the one-dimensional odd-power singularity contradiction (`not_analyticAt_mul_abs_pow_odd`),
     together with off-center real-analyticity and Lebesgue nullity of its zero locus
     (`volume_det_phsKernelMatrix_snoc_eq_zero`).
2. **Product-measure Fubini bridge and inductive claims (`InductiveSample`)**:
   - Domain membership (`ae_mem_domain_of_isIIDSample`) and Fubini conditioning along the last
     coordinate (`ae_not_mem_bad_of_isIIDSample_pi`) via `iIndepFun.map_fun_eq_pi_map`,
     `measurePreserving_piFinSuccAbove`, and `Measure.prod_apply_symm`.
   - Inductive proofs of claim `(i)` (`ae_pairwise_distinct_sample`) and claim `(ii)`
     (`ae_subDet_ne_zero`).
3. **Almost sure polynomial-free unisolvence (`MainTheorem`)**:
   - Almost sure determinant non-vanishing and matrix invertibility for every $n \ge 2$ under
     absolute continuity (`ae_det_phsKernelMatrix_ne_zero_of_ac`,
     `ae_isUnit_phsKernelMatrix_of_ac`), `MeasureTheory.HasPDF`
     (`ae_isUnit_phsKernelMatrix_of_hasPDF`), explicit $L^1_+$ density measures
     (`ae_isUnit_phsKernelMatrix`, `ae_det_phsKernelMatrix_ne_zero`), and 1-based indexing
     (`ae_isUnit_phsKernelMatrix_succ`, `ae_det_phsKernelMatrix_succ_ne_zero`).
4. **Canonical infinite-product realization and boundary sharpness (`Witnesses`)**:
   - Infinite-product i.i.d. construction for normalized densities
     (`isIIDSample_infinitePi_withDensity`), a concrete non-vacuity witness for uniform sampling
     on the open unit ball in $\mathbb{R}^d$ ($d \ge 2$) (`ae_isUnit_phsKernelMatrix_ball_uniform`),
     and sharpness at $n = 1$ (`not_isUnit_phsKernelMatrix_fin_one`).

## Main declarations

* `Papers.arxiv_2401_13322.exists_mem_det_stepWMatrix_ne_zero`,
  `Papers.arxiv_2401_13322.analyticOnNhd_det_stepWMatrix`,
  `Papers.arxiv_2401_13322.volume_det_stepWMatrix_eq_zero`,
  `Papers.arxiv_2401_13322.exists_mem_det_phsKernelMatrix_snoc_ne_zero`,
  `Papers.arxiv_2401_13322.analyticOnNhd_det_phsKernelMatrix_snoc`,
  `Papers.arxiv_2401_13322.volume_det_phsKernelMatrix_snoc_eq_zero`.
* `Papers.arxiv_2401_13322.ae_mem_domain_of_isIIDSample`,
  `Papers.arxiv_2401_13322.ae_not_mem_bad_of_isIIDSample_pi`,
  `Papers.arxiv_2401_13322.ae_pairwise_distinct_sample`,
  `Papers.arxiv_2401_13322.ae_subDet_ne_zero`.
* `Papers.arxiv_2401_13322.ae_det_phsKernelMatrix_ne_zero_of_ac`,
  `Papers.arxiv_2401_13322.ae_isUnit_phsKernelMatrix_of_ac`,
  `Papers.arxiv_2401_13322.ae_isUnit_phsKernelMatrix_of_hasPDF`,
  `Papers.arxiv_2401_13322.ae_isUnit_phsKernelMatrix`,
  `Papers.arxiv_2401_13322.ae_det_phsKernelMatrix_ne_zero`,
  `Papers.arxiv_2401_13322.ae_isUnit_phsKernelMatrix_succ`,
  `Papers.arxiv_2401_13322.ae_det_phsKernelMatrix_succ_ne_zero`.
* `Papers.arxiv_2401_13322.isIIDSample_infinitePi_withDensity`,
  `Papers.arxiv_2401_13322.ae_isUnit_phsKernelMatrix_ball_uniform`,
  `Papers.arxiv_2401_13322.not_isUnit_phsKernelMatrix_fin_one`.

## Source correspondence

Corresponds to `main_arxiv.tex` (Theorem 1 and its proof):
* Inductive claim `(i)` (a.s. pairwise distinct sample points): `ae_pairwise_distinct_sample`.
* Inductive claim `(ii)` (a.s. nonzero shifted subdeterminants $\delta_{n-1}$ via bordered matrix
  $W(x)$): `exists_mem_det_stepWMatrix_ne_zero`, `analyticOnNhd_det_stepWMatrix`,
  `volume_det_stepWMatrix_eq_zero`, `ae_subDet_ne_zero`.
* Symmetric bordered determinant non-vanishing via $U(x)$ and 1D odd-power singularity:
  `exists_mem_det_phsKernelMatrix_snoc_ne_zero`, `analyticOnNhd_det_phsKernelMatrix_snoc`,
  `volume_det_phsKernelMatrix_snoc_eq_zero`.
* Main unisolvence conclusion (for $n \ge 2$): `ae_det_phsKernelMatrix_ne_zero_of_ac`,
  `ae_isUnit_phsKernelMatrix_of_ac`, `ae_isUnit_phsKernelMatrix_of_hasPDF`,
  `ae_isUnit_phsKernelMatrix`, `ae_det_phsKernelMatrix_ne_zero`,
  `ae_isUnit_phsKernelMatrix_succ`, `ae_det_phsKernelMatrix_succ_ne_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2401_13322

/-! ### 1. Bordered Determinant Analyticity and Lebesgue Nullity -/

section BorderedNullity

private lemma polyharmonicKernel_self_all (ℓ : ℕ) {E : Type*} [SeminormedAddCommGroup E]
    (x : E) : RadialBasis.polyharmonicKernel ℓ x x = 0 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_even Even.zero,
      sub_self, norm_zero, Real.log_zero, mul_zero]
  · exact RadialBasis.polyharmonicKernel_self hℓ x

private lemma analyticOnNhd_phsKernelMatrix_snoc_entry (ℓ : ℕ) {d m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hx : ∀ j, x j ∉ U) (i j : Fin (m + 1)) :
    AnalyticOnNhd ℝ
      (fun z ↦ RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z) i j) U := by
  simp only [RadialBasis.phsKernelMatrix_apply]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, polyharmonicKernel_self_all]
      exact fun _ _ ↦ analyticAt_const
    | cast j' =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact analyticOnNhd_polyharmonicKernel ℓ (x j') (hx j')
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hsymm :
          (fun z ↦ RadialBasis.polyharmonicKernel ℓ (x i') z) =
            fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x i') :=
        funext fun z ↦ RadialBasis.polyharmonicKernel_symm ℓ (x i') z
      rw [hsymm]
      exact analyticOnNhd_polyharmonicKernel ℓ (x i') (hx i')
    | cast j' =>
      simp only [Fin.snoc_castSucc]
      exact fun _ _ ↦ analyticAt_const

/-- If `x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)` ($d \ge 2$) has distinct points in an open
set $\Omega$ and nonzero shifted subdeterminant `subDet (2 * k + 1) x`, then the bordered
determinant `z ↦ (stepWMatrix (2 * k + 1) x z).det` does not vanish identically on $\Omega$. -/
theorem exists_mem_det_stepWMatrix_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {m : ℕ}
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hx_mem : ∀ j, x j ∈ Ω)
    (hx_inj : Function.Injective x) (k : ℕ) (hsub : subDet (2 * k + 1) x ≠ 0) :
    ∃ z ∈ Ω, (stepWMatrix (2 * k + 1) x z).det ≠ 0 := by
  have hfin_ne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, hc⟩ := exists_coeffs_det_stepWMatrix_eq (2 * k + 1) x
  let a : Fin (m + 1) → ℝ := Fin.snoc c (subDet (2 * k + 1) x)
  have ha : a ≠ 0 := by
    intro ha0
    have hlast := congrFun ha0 (Fin.last m)
    simp only [a, Fin.snoc_last, Pi.zero_apply] at hlast
    exact hsub hlast
  obtain ⟨z, hzΩ, hzne⟩ :=
    exists_mem_sum_mul_polyharmonicKernel_ne_zero hΩ hx_mem hx_inj k ha
  refine ⟨z, hzΩ, ?_⟩
  rw [hc z, add_comm]
  simpa [a, Fin.sum_univ_castSucc] using hzne

/-- For any order $\ell \in \mathbb{N}$ and center family `x` disjoint from $U$, the bordered
determinant `z ↦ (stepWMatrix ℓ x z).det` is real-analytic on $U$. -/
theorem analyticOnNhd_det_stepWMatrix (ℓ : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (x : Fin (m + 1) → E) {U : Set E}
    (hx : ∀ j, x j ∉ U) :
    AnalyticOnNhd ℝ (fun z ↦ (stepWMatrix ℓ x z).det) U := by
  obtain ⟨c, hc⟩ := exists_coeffs_det_stepWMatrix_eq ℓ x
  have hfn : (fun z ↦ (stepWMatrix ℓ x z).det) = fun z ↦
      subDet ℓ x * RadialBasis.polyharmonicKernel ℓ z (x (Fin.last m)) +
        ∑ j : Fin m, c j * RadialBasis.polyharmonicKernel ℓ z (x j.castSucc) :=
    funext hc
  rw [hfn]
  intro z hz
  refine (analyticAt_const.mul
    (analyticOnNhd_polyharmonicKernel ℓ (x (Fin.last m)) (hx (Fin.last m)) z hz)).add ?_
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  exact analyticAt_const.mul
    (analyticOnNhd_polyharmonicKernel ℓ (x j.castSucc) (hx j.castSucc) z hz)

/-- For $d \ge 2$, an open preconnected set $\Omega \subseteq \mathbb{R}^d$, and distinct points
`x` in $\Omega$ with `subDet (2 * k + 1) x ≠ 0`, the zero locus
`{z ∈ Ω | subDet (2 * k + 1) (Fin.snoc x z) = 0}` has Lebesgue measure zero. -/
theorem volume_det_stepWMatrix_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {m : ℕ} {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hx_mem : ∀ j, x j ∈ Ω)
    (hx_inj : Function.Injective x) (k : ℕ) (hsub : subDet (2 * k + 1) x ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {z ∈ Ω | subDet (2 * k + 1) (Fin.snoc x z) = 0} = 0 := by
  have hset : {z ∈ Ω | subDet (2 * k + 1) (Fin.snoc x z) = 0} =
      {z ∈ Ω | (stepWMatrix (2 * k + 1) x z).det = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, det_stepWMatrix_snoc]
  rw [hset]
  exact volume_zeroLocus_eq_zero_of_continuousOn_analyticOnNhd hd hΩ_open hΩ_conn
    (Set.finite_range x) (continuous_det_stepWMatrix (2 * k + 1) (by omega) x).continuousOn
    (analyticOnNhd_det_stepWMatrix (2 * k + 1) x fun j hj ↦ hj.2 ⟨j, rfl⟩)
    (exists_mem_det_stepWMatrix_ne_zero hd hΩ_open hx_mem hx_inj k hsub)

/-- For $d \ge 2$, an open preconnected set $\Omega \subseteq \mathbb{R}^d$, and distinct points
`x : Fin (q + 2) → EuclideanSpace ℝ (Fin d)` in $\Omega$ with `subDet (2 * k + 1) x ≠ 0`, the
symmetric bordered determinant `z ↦ (RadialBasis.phsKernelMatrix (2 * k + 1) (Fin.snoc x z)).det`
does not vanish identically on $\Omega$. -/
theorem exists_mem_det_phsKernelMatrix_snoc_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {q : ℕ} {x : Fin (q + 2) → EuclideanSpace ℝ (Fin d)} (hx_mem : ∀ j, x j ∈ Ω)
    (hx_inj : Function.Injective x) (k : ℕ) (hsub : subDet (2 * k + 1) x ≠ 0) :
    ∃ z ∈ Ω, (RadialBasis.phsKernelMatrix (2 * k + 1) (Fin.snoc x z)).det ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hfin_ne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let ℓ : ℕ := 2 * k + 1
  let p : EuclideanSpace ℝ (Fin d) := x (Fin.last (q + 1))
  let x' : Fin (q + 1) → EuclideanSpace ℝ (Fin d) := x ∘ Fin.castSucc
  let S : Set (EuclideanSpace ℝ (Fin d)) := Set.range x'
  have hx'_mem : ∀ j, x' j ∈ Ω := fun j ↦ hx_mem j.castSucc
  have hx'_inj : Function.Injective x' := hx_inj.comp (Fin.castSucc_injective (q + 1))
  have hS_fin : S.Finite := Set.finite_range x'
  obtain ⟨a, b, ha0, hF_eq⟩ := phsKernelMatrix_snoc_det_eq ℓ (by omega) x
  let d_prev : ℝ := (RadialBasis.phsKernelMatrix ℓ x').det
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∑ j : Fin (q + 1), a j * RadialBasis.polyharmonicKernel ℓ z (x' j)
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      b i j * RadialBasis.polyharmonicKernel ℓ z (x' i) *
        RadialBasis.polyharmonicKernel ℓ z (x' j)
  have ha0_ne : a 0 ≠ 0 := by
    rw [ha0]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero q (by norm_num))) hsub
  have ha_ne : a ≠ 0 := fun h ↦ ha0_ne (congrFun h 0)
  obtain ⟨z₁, hz₁Ω, hz₁_ne⟩ :=
    exists_mem_sum_mul_polyharmonicKernel_ne_zero hΩ_open hx'_mem hx'_inj k ha_ne
  have hA_cont : Continuous A := by
    refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_
    exact (RadialBasis.continuous_polyharmonicKernel (by omega)).comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨z₁', hz₁'S, hz₁'_ne⟩ := exists_mem_sdiff_ne_zero_of_continuousOn hd hΩ_open hS_fin
    hA_cont.continuousOn ⟨z₁, hz₁Ω, hz₁_ne⟩
  have hA_an : AnalyticOnNhd ℝ A (Ω \ S) := by
    intro z hz
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_const.mul ?_
    exact analyticOnNhd_polyharmonicKernel ℓ (x' j) (U := Ω \ S) (fun hj ↦ hj.2 ⟨j, rfl⟩) z hz
  have hp_ne : ∀ j : Fin (q + 1), p ≠ x' j := fun j heq ↦
    (Fin.castSucc_ne_last j) (hx_inj heq.symm)
  have hp_mem : p ∈ Ω \ S := by
    refine ⟨hx_mem (Fin.last (q + 1)), ?_⟩
    rintro ⟨j, hj⟩
    exact hp_ne j hj.symm
  have hΩS_open : IsOpen (Ω \ S) := hΩ_open.sdiff hS_fin.isClosed
  have hΩS_conn : IsPreconnected (Ω \ S) :=
    isPreconnected_sdiff_finite hd hΩ_open hΩ_conn hS_fin
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hΩS_open p hp_mem
  have hz₂_ex : ∃ z₂ ∈ Metric.ball p r, A z₂ ≠ 0 := by
    by_contra hA_ball
    push Not at hA_ball
    have hA_ev : A =ᶠ[𝓝 p] 0 := by
      filter_upwards [Metric.ball_mem_nhds p hr] with z hz
      exact hA_ball z hz
    exact hz₁'_ne (hA_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩS_conn hp_mem hA_ev
      hz₁'S)
  obtain ⟨z₂, hz₂_ball, hz₂_ne⟩ := hz₂_ex
  let u : EuclideanSpace ℝ (Fin d) :=
    if z₂ = p then EuclideanSpace.single ⟨0, by omega⟩ 1 else ‖z₂ - p‖⁻¹ • (z₂ - p)
  have hu_norm : ‖u‖ = 1 := by
    by_cases hz₂p : z₂ = p
    · simp [u, hz₂p, PiLp.norm_single]
    · simp only [u, hz₂p, ↓reduceIte]
      exact norm_smul_inv_norm (sub_ne_zero.mpr hz₂p)
  let α : ℝ → ℝ := fun t ↦ A (p + t • u)
  let t₀ : ℝ := if z₂ = p then 0 else ‖z₂ - p‖
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) r := by
    by_cases hz₂p : z₂ = p
    · simp [t₀, hz₂p, hr]
    · simp only [t₀, hz₂p, ↓reduceIte, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      simpa [Metric.mem_ball, dist_eq_norm] using hz₂_ball
  have ht₀_ne : α t₀ ≠ 0 := by
    have hpt : p + t₀ • u = z₂ := by
      by_cases hz₂p : z₂ = p
      · simp [t₀, hz₂p]
      · have hnz : ‖z₂ - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz₂p)
        simp [t₀, u, hz₂p, smul_smul, mul_inv_cancel₀ hnz]
    simpa [α, hpt] using hz₂_ne
  have hγ_an : ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ p + s • u) t := fun t ↦
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hα_an : AnalyticOnNhd ℝ α (Metric.ball 0 r) := by
    intro t ht
    have hmem : p + t • u ∈ Ω \ S := by
      refine hball_sub ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one]
      simpa [Metric.mem_ball, dist_zero_right] using ht
    exact (hA_an (p + t • u) hmem).comp_of_eq (hγ_an t) rfl
  have hrhs_an :
      AnalyticAt ℝ (fun z ↦ d_prev * (RadialBasis.polyharmonicKernel ℓ z p) ^ 2 - B z) p := by
    refine (analyticAt_const.mul (analyticAt_sq_polyharmonicKernel_odd k p p)).sub ?_
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
    exact (analyticAt_const.mul (analyticAt_polyharmonicKernel ℓ (hp_ne i))).mul
      (analyticAt_polyharmonicKernel ℓ (hp_ne j))
  have hA_mul_ev :
      (fun z ↦ A z * RadialBasis.polyharmonicKernel ℓ z p) =ᶠ[𝓝 p]
        fun z ↦ d_prev * (RadialBasis.polyharmonicKernel ℓ z p) ^ 2 - B z := by
    filter_upwards [Metric.ball_mem_nhds p hr] with z hz
    have hzΩ : z ∈ Ω := (hball_sub hz).1
    have hFz : (RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z)).det = 0 := hzero z hzΩ
    have hq := hF_eq z
    rw [hFz] at hq
    change 0 = -d_prev * (RadialBasis.polyharmonicKernel ℓ z p) ^ 2 +
      A z * RadialBasis.polyharmonicKernel ℓ z p + B z at hq
    linarith
  have hA_mul_an : AnalyticAt ℝ (fun z ↦ A z * RadialBasis.polyharmonicKernel ℓ z p) p :=
    hrhs_an.congr hA_mul_ev.symm
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ α t * |t| ^ (2 * k + 1)) 0 := by
    refine (hA_mul_an.comp_of_eq (hγ_an 0) (by simp)).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def, α]
    rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_odd ⟨k, rfl⟩,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  exact not_analyticAt_mul_abs_pow_odd hr hα_an ⟨t₀, ht₀_ball, ht₀_ne⟩ k hcomp

/-- For any order $\ell \in \mathbb{N}$ and center family `x` disjoint from $U$, the symmetric
bordered determinant `z ↦ (RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z)).det` is real-analytic
on $U$. -/
theorem analyticOnNhd_det_phsKernelMatrix_snoc (ℓ : ℕ) {d m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hx : ∀ j, x j ∉ U) :
    AnalyticOnNhd ℝ (fun z ↦ (RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z)).det) U := by
  have hdet :
      (fun z ↦ (RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z)).det) = fun z ↦
        ∑ σ : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin (m + 1), RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z) (σ i) i := by
    funext z
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  intro z hz
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_
  exact analyticOnNhd_phsKernelMatrix_snoc_entry ℓ x hx (σ i) i z hz

/-- For $d \ge 2$, an open preconnected set $\Omega \subseteq \mathbb{R}^d$, and distinct points
`x : Fin (q + 2) → EuclideanSpace ℝ (Fin d)` in $\Omega$ with `subDet (2 * k + 1) x ≠ 0`, the
zero locus `{z ∈ Ω | (RadialBasis.phsKernelMatrix (2 * k + 1) (Fin.snoc x z)).det = 0}` has
Lebesgue measure zero. -/
theorem volume_det_phsKernelMatrix_snoc_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {q : ℕ} {x : Fin (q + 2) → EuclideanSpace ℝ (Fin d)} (hx_mem : ∀ j, x j ∈ Ω)
    (hx_inj : Function.Injective x) (k : ℕ) (hsub : subDet (2 * k + 1) x ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {z ∈ Ω | (RadialBasis.phsKernelMatrix (2 * k + 1) (Fin.snoc x z)).det = 0} = 0 :=
  volume_zeroLocus_eq_zero_of_continuousOn_analyticOnNhd hd hΩ_open hΩ_conn (Set.finite_range x)
    (continuous_det_phsKernelMatrix_snoc (2 * k + 1) (by omega) x).continuousOn
    (analyticOnNhd_det_phsKernelMatrix_snoc (2 * k + 1) x fun j hj ↦ hj.2 ⟨j, rfl⟩)
    (exists_mem_det_phsKernelMatrix_snoc_ne_zero hd hΩ_open hΩ_conn hx_mem hx_inj k hsub)

end BorderedNullity

/-! ### 2. Product-Measure Fubini Bridge and Inductive Claims `(i)` and `(ii)` -/

section InductiveSample

private lemma nullSingletonClass_of_ac_volume_restrict {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_ac : ν ≪ volume.restrict Ω) : NullSingletonClass ν := by
  have hfin_ne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun z ↦ hν_ac ?_⟩
  exact le_antisymm ((Measure.restrict_apply_le Ω {z}).trans (by simp)) bot_le

private lemma measurableSet_injective_fun {m : ℕ} {E : Type*} [MeasurableSpace E] [MeasurableEq E] :
    MeasurableSet {y : Fin m → E | Function.Injective y} := by
  have hset : {y : Fin m → E | Function.Injective y} =
      ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≠ j), {y : Fin m → E | y i ≠ y j} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ne_eq]
    exact ⟨fun h i j hij hy ↦ hij (h hy), fun h i j hy ↦ by_contra fun hij ↦ h i j hij hy⟩
  rw [hset]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private lemma continuous_subDet_fin {d m : ℕ} (ℓ : ℕ) (hℓ : 0 < ℓ) :
    Continuous (fun y : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ subDet ℓ y) := by
  have hfn :
      (fun y : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ subDet ℓ y) = fun y ↦
        (kernelInterpMatrix ℓ (y ∘ Fin.succ) (y ∘ Fin.castSucc)).det :=
    funext fun y ↦ subDet_def ℓ y
  rw [hfn]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [kernelInterpMatrix_apply, Function.comp_apply]
  have hpair : Continuous
      (fun y : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ (y i.succ, y j.castSucc)) :=
    (continuous_apply i.succ).prodMk (continuous_apply j.castSucc)
  exact (RadialBasis.continuous_polyharmonicKernel hℓ).comp hpair

private lemma continuous_snoc_pair {E : Type*} [TopologicalSpace E] (m : ℕ) :
    Continuous (fun p : (Fin m → E) × E ↦ Fin.snoc (α := fun _ ↦ E) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact continuous_snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_fst

private lemma measurableSet_goodPrefix {d q : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (k : ℕ) :
    MeasurableSet
      {y : Fin (q + 2) → EuclideanSpace ℝ (Fin d) |
        (∀ i, y i ∈ Ω) ∧ Function.Injective y ∧ subDet (2 * k + 1) y ≠ 0} := by
  have h1 : MeasurableSet {y : Fin (q + 2) → EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Ω} := by
    rw [show {y : Fin (q + 2) → EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Ω} =
        ⋂ i : Fin (q + 2), (fun y : Fin (q + 2) → EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Ω by
      ext y; simp]
    exact MeasurableSet.iInter fun i ↦ hΩ_open.measurableSet.preimage (measurable_pi_apply i)
  have h2 : MeasurableSet {y : Fin (q + 2) → EuclideanSpace ℝ (Fin d) | Function.Injective y} :=
    measurableSet_injective_fun
  have h3_closed : IsClosed
      {y : Fin (q + 2) → EuclideanSpace ℝ (Fin d) | subDet (2 * k + 1) y = 0} :=
    isClosed_singleton.preimage (continuous_subDet_fin (2 * k + 1) (by omega))
  have h3 : MeasurableSet
      {y : Fin (q + 2) → EuclideanSpace ℝ (Fin d) | subDet (2 * k + 1) y ≠ 0} :=
    h3_closed.measurableSet.compl
  exact h1.inter (h2.inter h3)

private lemma injective_snoc {m : ℕ} {E : Type*} {y : Fin m → E} {z : E}
    (hy : Function.Injective y) (hz : z ∉ Set.range y) :
    Function.Injective (Fin.snoc (α := fun _ ↦ E) y z) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact False.elim (hz ⟨j', hij.symm⟩)
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact False.elim (hz ⟨i', hij⟩)
    | cast j' =>
      simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hy hij)

private lemma snoc_prefix_eq {m : ℕ} {α : Type*} (f : ℕ → α) :
    Fin.snoc (α := fun _ ↦ α) (fun i : Fin m ↦ f i.1) (f m) = fun i : Fin (m + 1) ↦ f i.1 := by
  ext i
  cases i using Fin.lastCases with
  | last => simp
  | cast j => simp [Fin.val_castSucc]

/-- If `X` is an i.i.d. sample sequence with marginal law `ν ≪ volume.restrict Ω` on a measurable
set `Ω`, then each coordinate `X i` takes values in `Ω` almost surely. -/
theorem ae_mem_domain_of_isIIDSample {S E : Type*} [MeasurableSpace S] [MeasureSpace E]
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {X : ℕ → S → E} {ν : Measure E} {μ : Measure S}
    (hX : IsIIDSample X ν μ) (hν_ac : ν ≪ volume.restrict Ω) (i : ℕ) :
    ∀ᵐ ω ∂μ, X i ω ∈ Ω := by
  rw [ae_iff]
  have hpre : {ω : S | ¬ X i ω ∈ Ω} = X i ⁻¹' Ωᶜ := rfl
  rw [hpre, ← Measure.map_apply (hX.measurable i) hΩ_meas.compl, hX.map_eq i]
  refine hν_ac ?_
  rw [Measure.restrict_apply hΩ_meas.compl, Set.compl_inter_self, measure_empty]

/-- Product-measure Fubini conditioning step: for an `ℕ`-indexed i.i.d. family `X` with marginal
law `ν`, if `Good (fun i : Fin m ↦ X i ω)` holds almost surely and `Bad y` is `ν`-null whenever
`Good y` (with measurable `Good` and `(y, z) ↦ z ∈ Bad y`), then `X m ω ∉ Bad (fun i ↦ X i ω)`
holds almost surely. -/
theorem ae_not_mem_bad_of_isIIDSample_pi {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {X : ℕ → S → E} {ν : Measure E} {μ : Measure S} (hX : IsIIDSample X ν μ) (m : ℕ)
    (Good : (Fin m → E) → Prop) (Bad : (Fin m → E) → Set E)
    (hGood_meas : MeasurableSet {y : Fin m → E | Good y})
    (hGood_ae : ∀ᵐ ω ∂μ, Good (fun i : Fin m ↦ X i ω))
    (hBad_meas : MeasurableSet {p : (Fin m → E) × E | p.2 ∈ Bad p.1})
    (hBad_null : ∀ y : Fin m → E, Good y → ν (Bad y) = 0) :
    ∀ᵐ ω ∂μ, X m ω ∉ Bad (fun i : Fin m ↦ X i ω) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hX.isProbabilityMeasure_right
  let Z : S → Fin (m + 1) → E := fun ω i ↦ X i.1 ω
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦ hX.measurable i.1
  have hZ_ind : iIndepFun (fun (i : Fin (m + 1)) (ω : S) ↦ X i.1 ω) μ :=
    hX.iIndepFun.precomp Fin.val_injective
  have hZ_map : Measure.map Z μ = Measure.pi (fun _ : Fin (m + 1) ↦ ν) := by
    have hmap := hZ_ind.map_fun_eq_pi_map fun (i : Fin (m + 1)) ↦ (hX.measurable i.1).aemeasurable
    simpa only [Z, hX.map_eq] using hmap
  let e : (Fin (m + 1) → E) ≃ᵐ E × (Fin m → E) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) (Fin.last m)
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ ν)
      (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) (Fin.last m)
  have heZ_map : Measure.map (e ∘ Z) μ = ν.prod (Measure.pi fun _ : Fin m ↦ ν) := by
    rw [← Measure.map_map e.measurable hZ_meas, hZ_map, he_mp.map_eq]
  let B : Set (E × (Fin m → E)) := {p | Good p.2 ∧ p.1 ∈ Bad p.2}
  have hB_meas : MeasurableSet B := by
    have hB1 : MeasurableSet {p : E × (Fin m → E) | Good p.2} :=
      hGood_meas.preimage measurable_snd
    have hB2 : MeasurableSet {p : E × (Fin m → E) | p.1 ∈ Bad p.2} :=
      hBad_meas.preimage measurable_swap
    exact hB1.inter hB2
  have hprod_zero : (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) B = 0 := by
    rw [Measure.prod_apply_symm hB_meas]
    have hslice : ∀ y : Fin m → E, ν ((fun z : E ↦ (z, y)) ⁻¹' B) = 0 := fun y ↦ by
      by_cases hy : Good y
      · have heq : (fun z : E ↦ (z, y)) ⁻¹' B = Bad y := by
          ext z
          simp [B, hy]
        rw [heq]
        exact hBad_null y hy
      · have heq : (fun z : E ↦ (z, y)) ⁻¹' B = ∅ := by
          ext z
          simp [B, hy]
        rw [heq, measure_empty]
    simp only [hslice, lintegral_zero]
  have hpre_zero : μ ((e ∘ Z) ⁻¹' B) = 0 := by
    rw [← Measure.map_apply (e.measurable.comp hZ_meas) hB_meas, heZ_map, hprod_zero]
  have hpre_eq : {ω : S | ¬ e (Z ω) ∉ B} = (e ∘ Z) ⁻¹' B := by
    ext ω
    simp
  have hae_notB : ∀ᵐ ω ∂μ, e (Z ω) ∉ B := ae_iff.mpr (hpre_eq ▸ hpre_zero)
  have heZ_eval : ∀ ω : S, e (Z ω) = (X m ω, fun i : Fin m ↦ X i.1 ω) := fun ω ↦ by
    refine Prod.ext (by simp [e, Z]) (funext fun i ↦ ?_)
    simp [e, Z, Fin.init_def, Fin.val_castSucc]
  filter_upwards [hGood_ae, hae_notB] with ω hgood hnotB hbad
  refine hnotB ?_
  rw [heZ_eval ω]
  exact ⟨hgood, hbad⟩

/-- For an `ℕ`-indexed i.i.d. sequence with atomless marginal law on a space with measurable
diagonal, every finite prefix `fun i : Fin m ↦ X i ω` is pairwise distinct almost surely. -/
theorem ae_pairwise_distinct_sample {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    [MeasurableEq E] {X : ℕ → S → E} {ν : Measure E} {μ : Measure S}
    (hX : IsIIDSample X ν μ) [NullSingletonClass ν] (m : ℕ) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i : Fin m ↦ X i ω) := by
  induction m with
  | zero => exact ae_of_all μ fun _ ↦ Function.injective_of_subsingleton _
  | succ m ih =>
    have hBad_meas : MeasurableSet {p : (Fin m → E) × E | p.2 ∈ Set.range p.1} := by
      have hset : {p : (Fin m → E) × E | p.2 ∈ Set.range p.1} =
          ⋃ i : Fin m, {p : (Fin m → E) × E | p.2 = p.1 i} := by
        ext p
        simp [Set.mem_range, eq_comm]
      rw [hset]
      exact MeasurableSet.iUnion fun i ↦
        measurableSet_eq_fun measurable_snd ((measurable_pi_apply i).comp measurable_fst)
    have hae_notMem : ∀ᵐ ω ∂μ, X m ω ∉ Set.range (fun i : Fin m ↦ X i ω) :=
      ae_not_mem_bad_of_isIIDSample_pi hX m (fun _ ↦ True) Set.range MeasurableSet.univ
        (ae_of_all μ fun _ ↦ trivial) hBad_meas fun y _ ↦
          (Set.finite_range y).countable.measure_zero ν
    filter_upwards [ih, hae_notMem] with ω hinj hnotMem
    rw [← snoc_prefix_eq (fun k ↦ X k ω)]
    exact injective_snoc hinj hnotMem

/-- For $d \ge 2$, an open preconnected subset $\Omega \subseteq \mathbb{R}^d$, and an i.i.d.
sequence `X` with marginal law `ν ≪ volume.restrict Ω`, the shifted subdeterminants
`subDet (2 * k + 1) (fun i : Fin (q + 2) ↦ X i ω)` are almost surely nonzero for all `k q : ℕ`. -/
theorem ae_subDet_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {S : Type*} [MeasurableSpace S] {X : ℕ → S → EuclideanSpace ℝ (Fin d)}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {μ : Measure S}
    (hX : IsIIDSample X ν μ) (hν_ac : ν ≪ volume.restrict Ω) (k q : ℕ) :
    ∀ᵐ ω ∂μ, subDet (2 * k + 1) (fun i : Fin (q + 2) ↦ X i ω) ≠ 0 := by
  have hno_atoms : NullSingletonClass ν := nullSingletonClass_of_ac_volume_restrict (by omega) hν_ac
  have hmem : ∀ i : ℕ, ∀ᵐ ω ∂μ, X i ω ∈ Ω :=
    ae_mem_domain_of_isIIDSample hΩ_open.measurableSet hX hν_ac
  have hinj : ∀ m : ℕ, ∀ᵐ ω ∂μ, Function.Injective (fun i : Fin m ↦ X i ω) :=
    ae_pairwise_distinct_sample hX
  induction q with
  | zero =>
    filter_upwards [hinj 2] with ω hω
    rw [subDet_fin_two, RadialBasis.polyharmonicKernel_def,
      RadialBasis.polyharmonicProfile_of_odd ⟨k, rfl⟩]
    exact pow_ne_zero (2 * k + 1) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hω.ne (by decide))))
  | succ q ih =>
    let m : ℕ := q + 2
    let Good : (Fin m → EuclideanSpace ℝ (Fin d)) → Prop := fun y ↦
      (∀ i, y i ∈ Ω) ∧ Function.Injective y ∧ subDet (2 * k + 1) y ≠ 0
    let Bad : (Fin m → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) := fun y ↦
      {z ∈ Ω | subDet (2 * k + 1) (Fin.snoc y z) = 0}
    have hGood_ae : ∀ᵐ ω ∂μ, Good (fun i : Fin m ↦ X i ω) := by
      have hmem_m : ∀ᵐ ω ∂μ, ∀ i : Fin m, X i ω ∈ Ω := ae_all_iff.mpr fun i ↦ hmem i.1
      filter_upwards [hmem_m, hinj m, ih] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hBad_meas :
        MeasurableSet {p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
          p.2 ∈ Bad p.1} := by
      have hset :
          {p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) | p.2 ∈ Bad p.1} =
            (Prod.snd ⁻¹' Ω) ∩
              {p | subDet (2 * k + 1) (Fin.snoc p.1 p.2) = 0} := by
        ext p
        simp [Bad]
      rw [hset]
      refine (hΩ_open.measurableSet.preimage measurable_snd).inter ?_
      have hcont : Continuous
          (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            subDet (2 * k + 1) (Fin.snoc p.1 p.2)) :=
        (continuous_subDet_fin (2 * k + 1) (by omega)).comp (continuous_snoc_pair m)
      exact (isClosed_singleton.preimage hcont).measurableSet
    have hBad_null : ∀ y : Fin m → EuclideanSpace ℝ (Fin d), Good y → ν (Bad y) = 0 := by
      intro y ⟨hy_mem, hy_inj, hy_sub⟩
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Bad y) = 0 :=
        volume_det_stepWMatrix_eq_zero hd hΩ_open hΩ_conn hy_mem hy_inj k hy_sub
      exact hν_ac (le_antisymm ((Measure.restrict_apply_le Ω (Bad y)).trans hvol.le) bot_le)
    have hae_notBad := ae_not_mem_bad_of_isIIDSample_pi hX m Good Bad
      (measurableSet_goodPrefix hΩ_open k) hGood_ae hBad_meas hBad_null
    filter_upwards [hmem m, hae_notBad] with ω hmΩ hnotBad
    have hne : subDet (2 * k + 1) (Fin.snoc (fun i : Fin m ↦ X i ω) (X m ω)) ≠ 0 :=
      fun heq ↦ hnotBad ⟨hmΩ, heq⟩
    rwa [snoc_prefix_eq (fun j ↦ X j ω)] at hne

end InductiveSample

/-! ### 3. Almost Sure Polynomial-Free Unisolvence -/

section MainTheorem

/-- For $d \ge 2$, an open preconnected subset $\Omega \subseteq \mathbb{R}^d$, an i.i.d.
sequence `X` with marginal law `ν ≪ volume.restrict Ω`, and any $n \ge 2$ and $k \in \mathbb{N}$,
the odd-order polyharmonic kernel Gram matrix determinant
`(RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)).det` is almost surely
nonzero. -/
theorem ae_det_phsKernelMatrix_ne_zero_of_ac {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {S : Type*} [MeasurableSpace S] {X : ℕ → S → EuclideanSpace ℝ (Fin d)}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {μ : Measure S}
    (hX : IsIIDSample X ν μ) (hν_ac : ν ≪ volume.restrict Ω) (k n : ℕ) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ,
      (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)).det ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases r with
  | zero =>
    filter_upwards [ae_subDet_ne_zero hd hΩ_open hΩ_conn hX hν_ac k 0] with ω hsub
    rw [det_phsKernelMatrix_fin_two (2 * k + 1) (by omega),
      ← subDet_fin_two (2 * k + 1) (fun i : Fin 2 ↦ X i.1 ω)]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hsub)
  | succ q =>
    let m : ℕ := q + 2
    have hno_atoms : NullSingletonClass ν :=
      nullSingletonClass_of_ac_volume_restrict (by omega) hν_ac
    have hmem : ∀ i : ℕ, ∀ᵐ ω ∂μ, X i ω ∈ Ω :=
      ae_mem_domain_of_isIIDSample hΩ_open.measurableSet hX hν_ac
    have hinj : ∀ᵐ ω ∂μ, Function.Injective (fun i : Fin m ↦ X i ω) :=
      ae_pairwise_distinct_sample hX m
    have hsub : ∀ᵐ ω ∂μ, subDet (2 * k + 1) (fun i : Fin m ↦ X i ω) ≠ 0 :=
      ae_subDet_ne_zero hd hΩ_open hΩ_conn hX hν_ac k q
    let Good : (Fin m → EuclideanSpace ℝ (Fin d)) → Prop := fun y ↦
      (∀ i, y i ∈ Ω) ∧ Function.Injective y ∧ subDet (2 * k + 1) y ≠ 0
    let Bad : (Fin m → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) := fun y ↦
      {z ∈ Ω | (RadialBasis.phsKernelMatrix (2 * k + 1) (Fin.snoc y z)).det = 0}
    have hGood_ae : ∀ᵐ ω ∂μ, Good (fun i : Fin m ↦ X i ω) := by
      have hmem_m : ∀ᵐ ω ∂μ, ∀ i : Fin m, X i ω ∈ Ω := ae_all_iff.mpr fun i ↦ hmem i.1
      filter_upwards [hmem_m, hinj, hsub] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hBad_meas :
        MeasurableSet {p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
          p.2 ∈ Bad p.1} := by
      have hset :
          {p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) | p.2 ∈ Bad p.1} =
            (Prod.snd ⁻¹' Ω) ∩
              {p | (RadialBasis.phsKernelMatrix (2 * k + 1) (Fin.snoc p.1 p.2)).det = 0} := by
        ext p
        simp [Bad]
      rw [hset]
      refine (hΩ_open.measurableSet.preimage measurable_snd).inter ?_
      have hcont_mat : Continuous
          (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            (RadialBasis.phsKernelMatrix (2 * k + 1) (Fin.snoc p.1 p.2)).det) := by
        refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
        simp only [RadialBasis.phsKernelMatrix_apply]
        have hsnoc : Continuous
            (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
              Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2) :=
          continuous_snoc_pair m
        have hpair : Continuous
            (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2 i,
               Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2 j)) :=
          ((continuous_apply i).comp hsnoc).prodMk ((continuous_apply j).comp hsnoc)
        exact (RadialBasis.continuous_polyharmonicKernel (by omega)).comp hpair
      exact (isClosed_singleton.preimage hcont_mat).measurableSet
    have hBad_null : ∀ y : Fin m → EuclideanSpace ℝ (Fin d), Good y → ν (Bad y) = 0 := by
      intro y ⟨hy_mem, hy_inj, hy_sub⟩
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Bad y) = 0 :=
        volume_det_phsKernelMatrix_snoc_eq_zero hd hΩ_open hΩ_conn hy_mem hy_inj k hy_sub
      exact hν_ac (le_antisymm ((Measure.restrict_apply_le Ω (Bad y)).trans hvol.le) bot_le)
    have hae_notBad := ae_not_mem_bad_of_isIIDSample_pi hX m Good Bad
      (measurableSet_goodPrefix hΩ_open k) hGood_ae hBad_meas hBad_null
    filter_upwards [hmem m, hae_notBad] with ω hmΩ hnotBad
    have hne :
        (RadialBasis.phsKernelMatrix (2 * k + 1)
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d))
            (fun i : Fin m ↦ X i.1 ω) (X m ω))).det ≠ 0 :=
      fun heq ↦ hnotBad ⟨hmΩ, heq⟩
    change (RadialBasis.phsKernelMatrix (2 * k + 1)
      (fun i : Fin (m + 1) ↦ X i.1 ω)).det ≠ 0
    rwa [snoc_prefix_eq (fun j ↦ X j ω)] at hne

/-- For $d \ge 2$, an open preconnected subset $\Omega \subseteq \mathbb{R}^d$, an i.i.d.
sequence `X` with marginal law `ν ≪ volume.restrict Ω`, and any $n \ge 2$ and $k \in \mathbb{N}$,
the odd-order polyharmonic kernel Gram matrix
`RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)` is almost surely invertible. -/
theorem ae_isUnit_phsKernelMatrix_of_ac {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {S : Type*} [MeasurableSpace S] {X : ℕ → S → EuclideanSpace ℝ (Fin d)}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {μ : Measure S}
    (hX : IsIIDSample X ν μ) (hν_ac : ν ≪ volume.restrict Ω) (k n : ℕ) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ,
      IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)) := by
  filter_upwards [ae_det_phsKernelMatrix_ne_zero_of_ac hd hΩ_open hΩ_conn hX hν_ac k n hn]
    with ω hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- For $d \ge 2$, an open preconnected subset $\Omega \subseteq \mathbb{R}^d$, an i.i.d.
sequence `X` whose coordinates admit probability density functions (`MeasureTheory.HasPDF`) with
respect to `volume.restrict Ω`, and any $n \ge 2$ and $k \in \mathbb{N}$, the odd-order
polyharmonic kernel Gram matrix `RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)`
is almost surely invertible. -/
theorem ae_isUnit_phsKernelMatrix_of_hasPDF {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {S : Type*} [MeasurableSpace S] {X : ℕ → S → EuclideanSpace ℝ (Fin d)}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {μ : Measure S}
    (hX : IsIIDSample X ν μ)
    (hpdf : ∀ i : ℕ, MeasureTheory.HasPDF (X i) μ (volume.restrict Ω))
    (k n : ℕ) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ,
      IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)) := by
  have hν_ac : ν ≪ volume.restrict Ω := by
    rw [← hX.map_eq 0]
    exact (hpdf 0).absolutelyContinuous
  exact ae_isUnit_phsKernelMatrix_of_ac hd hΩ_open hΩ_conn hX hν_ac k n hn

/-- For $d \ge 2$, an open preconnected subset $\Omega \subseteq \mathbb{R}^d$, and an i.i.d.
sequence `X` with density measure `(volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)`,
the odd-order polyharmonic kernel Gram matrix determinant
`(RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)).det` is almost surely
nonzero for every $n \ge 2$ and $k \in \mathbb{N}$. -/
theorem ae_det_phsKernelMatrix_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {S : Type*} [MeasurableSpace S] {X : ℕ → S → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {μ : Measure S}
    (hX : IsIIDSample X ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) μ)
    (k n : ℕ) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ,
      (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)).det ≠ 0 :=
  ae_det_phsKernelMatrix_ne_zero_of_ac hd hΩ_open hΩ_conn hX
    (withDensity_absolutelyContinuous (volume.restrict Ω) _) k n hn

/-- For $d \ge 2$, an open preconnected subset $\Omega \subseteq \mathbb{R}^d$, and an i.i.d.
sequence `X` with density measure `(volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)`,
the odd-order polyharmonic kernel Gram matrix
`RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)` is almost surely invertible for
every $n \ge 2$ and $k \in \mathbb{N}$. -/
theorem ae_isUnit_phsKernelMatrix {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {S : Type*} [MeasurableSpace S] {X : ℕ → S → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {μ : Measure S}
    (hX : IsIIDSample X ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) μ)
    (k n : ℕ) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ,
      IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X i ω)) :=
  ae_isUnit_phsKernelMatrix_of_ac hd hΩ_open hΩ_conn hX
    (withDensity_absolutelyContinuous (volume.restrict Ω) _) k n hn

/-- One-based index version of `ae_det_phsKernelMatrix_ne_zero`: under the same hypotheses,
`(RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X (i.1 + 1) ω)).det` is almost surely
nonzero for every $n \ge 2$ and $k \in \mathbb{N}$. -/
theorem ae_det_phsKernelMatrix_succ_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {S : Type*} [MeasurableSpace S] {X : ℕ → S → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {μ : Measure S}
    (hX : IsIIDSample X ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) μ)
    (k n : ℕ) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ,
      (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X (i.1 + 1) ω)).det ≠ 0 :=
  ae_det_phsKernelMatrix_ne_zero hd hΩ_open hΩ_conn
    (hX.comp_injective Nat.succ_injective) k n hn

/-- One-based index version of `ae_isUnit_phsKernelMatrix`: under the same hypotheses,
`RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X (i.1 + 1) ω)` is almost surely
invertible for every $n \ge 2$ and $k \in \mathbb{N}$. -/
theorem ae_isUnit_phsKernelMatrix_succ {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {S : Type*} [MeasurableSpace S] {X : ℕ → S → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {μ : Measure S}
    (hX : IsIIDSample X ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) μ)
    (k n : ℕ) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ,
      IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ X (i.1 + 1) ω)) :=
  ae_isUnit_phsKernelMatrix hd hΩ_open hΩ_conn
    (hX.comp_injective Nat.succ_injective) k n hn

end MainTheorem

/-! ### 4. Canonical Infinite-Product Realization, Non-Vacuity Witness, and Sharpness -/

section Witnesses

/-- Given a nonnegative integrable probability density `σ` on `Ω` (`∫ x in Ω, σ x = 1`), the
coordinate projections on `ℕ → EuclideanSpace ℝ (Fin d)` under the infinite product measure
`Measure.infinitePi` form an i.i.d. sample sequence with marginal law
`(volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)`. -/
theorem isIIDSample_infinitePi_withDensity {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ_int : IntegrableOn σ Ω)
    (hσ_nn : 0 ≤ᵐ[volume.restrict Ω] σ) (hσ_one : ∫ x in Ω, σ x = 1) :
    IsIIDSample (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω i)
      ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x))
      (Measure.infinitePi fun _ : ℕ ↦
        (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) := by
  have hprob : IsProbabilityMeasure
      ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) :=
    MeasureTheory.isProbabilityMeasure_withDensity_ofReal hσ_int hσ_nn hσ_one
  exact isIIDSample_eval_infinitePi _

/-- Concrete non-vacuity witness on the open unit ball `Ω = Metric.ball 0 1` in $\mathbb{R}^d$
($d \ge 2$): for the uniform probability density `σ = fun _ ↦ (volume.real Ω)⁻¹`, the canonical
infinite-product sample almost surely yields an invertible polyharmonic kernel Gram matrix for
every $k \in \mathbb{N}$ and $n \ge 2$, and in particular there exists an explicit sample path in
$\Omega$ achieving invertibility. -/
theorem ae_isUnit_phsKernelMatrix_ball_uniform {d : ℕ} (hd : 2 ≤ d) (k n : ℕ) (hn : 2 ≤ n) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    let σ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ (volume.real Ω)⁻¹
    let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
      (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)
    let Q : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi fun _ : ℕ ↦ ν
    (∀ᵐ ω ∂Q, IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ ω i))) ∧
      ∃ ω : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin n, ω i ∈ Ω) ∧
          IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ ω i)) := by
  intro Ω σ ν Q
  have hvol_pos_enn : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω < ⊤ :=
    measure_ball_lt_top
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos hvol_pos_enn.ne' hvol_lt_top.ne
  have hσ_int : IntegrableOn σ Ω := integrableOn_const hvol_lt_top.ne
  have hσ_nn : 0 ≤ᵐ[volume.restrict Ω] σ :=
    ae_of_all _ fun _ ↦ inv_nonneg.mpr hvol_pos.le
  have hσ_one : ∫ x in Ω, σ x = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hvol_pos.ne']
  have hX : IsIIDSample (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω i) ν Q :=
    isIIDSample_infinitePi_withDensity hσ_int hσ_nn hσ_one
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_conn : IsPreconnected Ω := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).isPreconnected
  have hae_unit : ∀ᵐ ω ∂Q,
      IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ ω i)) :=
    ae_isUnit_phsKernelMatrix hd hΩ_open hΩ_conn hX k n hn
  have hmem : ∀ i : Fin n, ∀ᵐ ω ∂Q, ω i.1 ∈ Ω := fun i ↦
    ae_mem_domain_of_isIIDSample hΩ_open.measurableSet hX
      (withDensity_absolutelyContinuous (volume.restrict Ω) _) i.1
  have hae_both : ∀ᵐ ω ∂Q,
      (∀ i : Fin n, ω i ∈ Ω) ∧
        IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) (fun i : Fin n ↦ ω i)) := by
    have hmem_all : ∀ᵐ ω ∂Q, ∀ i : Fin n, ω i ∈ Ω := ae_all_iff.mpr hmem
    filter_upwards [hmem_all, hae_unit] with ω h1 h2
    exact ⟨h1, h2⟩
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure_left
  exact ⟨hae_unit, hae_both.exists⟩

/-- Sharpness at $n = 1$: for a single node `x : Fin 1 → EuclideanSpace ℝ (Fin d)`, the $1 \times 1$
odd-order polyharmonic kernel Gram matrix `RadialBasis.phsKernelMatrix (2 * k + 1) x` vanishes
identically and is never invertible. -/
theorem not_isUnit_phsKernelMatrix_fin_one (d k : ℕ)
    (x : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    ¬ IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) x) := by
  intro hu
  have hdet_unit : IsUnit (RadialBasis.phsKernelMatrix (2 * k + 1) x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hdet_zero : (RadialBasis.phsKernelMatrix (2 * k + 1) x).det = 0 := by
    rw [Matrix.det_fin_one, RadialBasis.phsKernelMatrix_apply,
      RadialBasis.polyharmonicKernel_self (by omega)]
  rw [hdet_zero] at hdet_unit
  exact not_isUnit_zero hdet_unit

end Witnesses

end Papers.arxiv_2401_13322
