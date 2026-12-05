module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.CanonicalSolutions
public import Papers.arxiv_2402_05697.ComplexContourTools
public import Papers.arxiv_2402_05697.SectorsAndSeries
public import Mathlib.Analysis.Calculus.DSlope

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spectral Mappings, Pole Cancellation, Liouville Uniqueness, and Circle-Contour Identities

This module develops the core spectral-mapping infrastructure for Section 3 of V. A. Yurko,
*"Global Solution of the Inverse Spectral Problem for Differential Operators on a Finite Interval
with Complex Weights"* (`arXiv:2402.05697v1`):

* Non-simultaneous vanishing of $\Delta(\lambda)$ and $\Delta_0(\lambda)$, pole-order
  characterization of $M(\lambda) = \Delta_0(\lambda)/\Delta(\lambda)$, and equivalence
  $M \equiv \tilde M \iff W = \tilde W$.
* Transformation functions $\mathcal{P}_0, \mathcal{P}_1, \mathcal{Q}_0, \mathcal{Q}_1$ on
  $[0, b]$ and $[b, T]$, Eqs. (3.1)–(3.2), and pole cancellation when $M \equiv \tilde M$.
* The Liouville uniqueness engine recovering $h, d_2, H$ and $q$ (a.e.) from expanding-circle
  decay of $\mathcal{P}_0$ and $\mathcal{P}_1 - 1$ (Theorem 3.1).
* Finite-radius circle-contour spectral-mapping identities on $C(0, R)$ for $\varphi(x, \lambda)$
  and the Green kernel $D(x, \lambda, \mu)$ with quantitative remainder bounds (Theorem 3.2 and
  Eq. (3.6)).

## Main declarations

* `charDelta_and_charDeltaZero_not_both_zero`, `natDegree_meromPrincipalPoly_weylM_eq`,
  `SpectralDataEq`, `spectralDataEq_of_weylM_eq`, `weylM_eq_of_spectralDataEq_of_circles`.
* `weylPhiLeft_eq_solS_add_weylM_mul_phi`, `weylPhiRight_eq_solS_add_weylM_mul_phi`,
  `mapP0Left`, `mapP1Left`, `mapQ0Left`, `mapQ1Left`, `mapP0Right`, `mapP1Right`, `mapQ0Right`,
  `mapQ1Right`, `phiLeft_eq_mapP`, `weylPhiLeft_eq_mapP`, `mapP1Left_sub_one`, `phiRight_eq_mapP`,
  `weylPhiRight_eq_mapP`, `mapP1Right_sub_one`.
* `entireP0Left`, `entireP1Left`, `entireP0Right`, `entireP1Right`, pole-separation and
  pole-cancellation identities.
* `eq_zero_of_entire_tendsto_zero_circles`,
  `phi_and_weylPhi_eq_of_weylM_eq_of_mapP_tendsto_zero_circles`,
  `operator_eq_of_phi_and_weylPhi_eq`,
  `operator_eq_of_weylM_eq_of_mapP_tendsto_zero_circles`.
* `weylRes`, `greenKernelDEvalLeft`, `greenKernelDEvalRight`, `spectralMapping_phi_circle_left`,
  `spectralMapping_phi_circle_right`, `spectralMapping_greenKernelD_circle_left`,
  `spectralMapping_greenKernelD_circle_right`, `norm_circleIntegral_phi_rem_le`,
  `norm_circleIntegral_greenKernelD_rem_le`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 237–251, 290–339,
  and 411–466: spectral data $W$, Theorem 3.1, Eqs. (3.1)–(3.3), Theorem 3.2, and Eq. (3.6).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Non-Simultaneous Vanishing of `(Δ, Δ₀)` and Equivalence `M ≡ M̃ ↔ W = W̃` -/

private lemma isIntervalODESol_zero (q : ℝ → ℂ) (a lam : ℂ) (c d : ℝ) :
    IsIntervalODESol q a lam c d (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨continuousOn_const, continuousOn_const, fun x _ ↦ hasDerivWithinAt_const x (Icc c d) (0 : ℂ),
    fun _ _ ↦ by simp⟩

private lemma isIntervalODESol_add' {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) {y y' z z' : ℝ → ℂ}
    (hy : IsIntervalODESol q a lam c d y y') (hz : IsIntervalODESol q a lam c d z z') :
    IsIntervalODESol q a lam c d (fun x ↦ y x + z x) (fun x ↦ y' x + z' x) := by
  refine ⟨hy.1.add hz.1, hy.2.1.add hz.2.1,
    fun x hx ↦ (hy.2.2.1 x hx).add (hz.2.2.1 x hx), fun x hx ↦ ?_⟩
  have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
  have huIcc : uIcc c x ⊆ uIcc c d := by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub
  have hf := ((hq.mono_set huIcc).sub (intervalIntegrable_const (c :=
    lam * a ^ 2))).mul_continuousOn
    (by rw [uIcc_of_le hx.1]; exact hy.1.mono hsub)
  have hg := ((hq.mono_set huIcc).sub (intervalIntegrable_const (c :=
    lam * a ^ 2))).mul_continuousOn
    (by rw [uIcc_of_le hx.1]; exact hz.1.mono hsub)
  have heq : (fun t ↦ (q t - lam * a ^ 2) * (y t + z t)) =
      fun t ↦ (q t - lam * a ^ 2) * y t + (q t - lam * a ^ 2) * z t := by ext t; ring
  rw [heq, intervalIntegral.integral_add hf hg, ← hy.2.2.2 x hx, ← hz.2.2.2 x hx]; ring

private lemma isIntervalODESol_const_mul' (α : ℂ) {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ}
    {y y' : ℝ → ℂ} (hy : IsIntervalODESol q a lam c d y y') :
    IsIntervalODESol q a lam c d (fun x ↦ α * y x) (fun x ↦ α * y' x) := by
  refine ⟨continuousOn_const.mul hy.1, continuousOn_const.mul hy.2.1,
    fun x hx ↦ (hy.2.2.1 x hx).const_mul α, fun x hx ↦ ?_⟩
  have heq : (fun t ↦ (q t - lam * a ^ 2) * (α * y t)) =
      fun t ↦ α * ((q t - lam * a ^ 2) * y t) := by ext t; ring
  rw [heq, intervalIntegral.integral_const_mul, ← hy.2.2.2 x hx]; ring

/-- The characteristic function `Δ(λ)` and numerator `Δ₀(λ)` never vanish simultaneously. -/
theorem charDelta_and_charDeltaZero_not_both_zero (L : JumpSturmLiouville) (lam : ℂ) :
    L.charDelta lam ≠ 0 ∨ L.charDeltaZero lam ≠ 0 := by
  by_contra hboth; push Not at hboth; obtain ⟨hΔ, hΔ₀⟩ := hboth
  have hpsi0 : L.psiLeft lam 0 = 0 := by rwa [← JumpSturmLiouville.charDeltaZero_def]
  have hpsi'0 : L.psiDerivLeft lam 0 = 0 := by
    have hU := L.charDelta_eq_boundaryU lam
    rw [hΔ, JumpSturmLiouville.boundaryU_apply, hpsi0, mul_zero, sub_zero] at hU; exact hU.symm
  have hb := intervalODESol_unique_forward L.hb_pos.le L.hq_int_left
    (L.psi_isJumpODESol lam).1 (isIntervalODESol_zero L.q L.a₁ lam 0 L.b) hpsi0 hpsi'0
    L.b (right_mem_Icc.mpr L.hb_pos.le)
  have hT := (intervalODESol_unique_forward L.hb_lt.le L.hq_int_right
    (L.psi_isJumpODESol lam).2.1 (isIntervalODESol_zero L.q L.a₂ lam L.b L.T)
    (by rw [(L.psi_isJumpODESol lam).2.2.1, hb.1, mul_zero])
    (by rw [(L.psi_isJumpODESol lam).2.2.2, hb.1, hb.2, zero_div, mul_zero, add_zero])
    L.T (right_mem_Icc.mpr L.hb_lt.le)).1
  rw [L.psiRight_T lam] at hT; exact one_ne_zero hT

/-- At every zero of `Δ(λ)`, the numerator `Δ₀(λ)` is nonzero. -/
theorem charDeltaZero_ne_zero_of_charDelta_eq_zero {L : JumpSturmLiouville} {lam : ℂ}
    (hΔ : L.charDelta lam = 0) : L.charDeltaZero lam ≠ 0 :=
  (charDelta_and_charDeltaZero_not_both_zero L lam).resolve_left (not_not.mpr hΔ)

private lemma eventually_ne_zero_of_entire {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hne : ∃ z, D z ≠ 0) (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, D z ≠ 0 := by
  rcases (hD.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hne_ev
  · exfalso
    have hOn : AnalyticOnNhd ℂ D Set.univ := fun z _ ↦ hD.analyticAt z
    exact hne.choose_spec (hOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z₀) hzero (mem_univ hne.choose))
  · exact hne_ev

private lemma polynomial_eq_zero_of_coeff_zero_of_eventuallyEq_continuousAt
    {Q : ℂ[X]} {z₀ : ℂ} {h : ℂ → ℂ} (hQ0 : Q.coeff 0 = 0) (hh : ContinuousAt h z₀)
    (heq : (fun z ↦ Q.eval (z - z₀)⁻¹) =ᶠ[𝓝[≠] z₀] h) : Q = 0 := by
  by_contra hQ_ne
  have hdeg_pos : 0 < Q.degree := by
    have hnat_ne : Q.natDegree ≠ 0 := fun h0 ↦ by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0; rw [hQ0, map_zero] at hC; exact hQ_ne hC
    rw [Polynomial.degree_eq_natDegree hQ_ne]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnat_ne)
  let seq : ℕ → ℂ := fun n ↦ z₀ + (((n + 1 : ℕ) : ℂ))⁻¹
  have hseq_tend : Tendsto seq atTop (𝓝[≠] z₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, seq, add_eq_left, inv_eq_zero,
        Nat.cast_eq_zero]; omega⟩
    have hreal : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ))⁻¹) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa only [add_zero] using (tendsto_const_nhds (x := z₀)).add hinv
  have h_norm_atTop : Tendsto (fun n : ℕ ↦ ‖Q.eval ((n + 1 : ℕ) : ℂ)‖) atTop atTop :=
    Q.tendsto_norm_atTop hdeg_pos (by
      simpa only [Function.comp_def, Complex.norm_natCast] using
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h_ev_eq : (fun n : ℕ ↦ ‖Q.eval ((n + 1 : ℕ) : ℂ)‖) =ᶠ[atTop] fun n : ℕ ↦ ‖h (seq n)‖ := by
    filter_upwards [hseq_tend.eventually heq] with n hn
    have h_eval : Q.eval (seq n - z₀)⁻¹ = Q.eval ((n + 1 : ℕ) : ℂ) := by simp [seq]
    rw [← h_eval]; exact congrArg norm hn
  have h1 := (h_norm_atTop.congr' h_ev_eq).eventually (eventually_ge_atTop (‖h z₀‖ + 1))
  have h2 := (hh.norm.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hseq_tend)).eventually
    (Iio_mem_nhds (by linarith : ‖h z₀‖ < ‖h z₀‖ + 1))
  obtain ⟨_, hn1, hn2⟩ := (h1.and h2).exists
  dsimp only [Function.comp_def] at hn2; linarith

/-- If `L.charDelta z₀ ≠ 0`, the principal-part polynomial of `L.weylM` at `z₀` is `0`. -/
theorem meromPrincipalPoly_weylM_eq_zero_of_charDelta_ne_zero {L : JumpSturmLiouville} {z₀ : ℂ}
    (hΔ : L.charDelta z₀ ≠ 0) : meromPrincipalPoly L.charDeltaZero L.charDelta z₀ = 0 := by
  obtain ⟨g, hg_an, hg_eq⟩ := exists_analyticAt_sub_meromPrincipalPoly
    L.differentiable_charDeltaZero L.differentiable_charDelta z₀
  have hM_cont : ContinuousAt (fun z ↦ L.charDeltaZero z / L.charDelta z - g z) z₀ :=
    ((L.differentiable_charDeltaZero z₀).continuousAt.div
      (L.differentiable_charDelta z₀).continuousAt hΔ).sub hg_an.continuousAt
  refine polynomial_eq_zero_of_coeff_zero_of_eventuallyEq_continuousAt
    (coeff_zero_meromPrincipalPoly _ _ _) hM_cont ?_
  filter_upwards [hg_eq] with z hz; linear_combination -hz

/-- Every zero `z₀` of `Δ(λ)` (when `Δ` is not identically zero) is a genuine pole of `M(λ)`. -/
theorem meromPrincipalPoly_weylM_ne_zero_of_charDelta_eq_zero {L : JumpSturmLiouville} {z₀ : ℂ}
    (hne : ∃ z, L.charDelta z ≠ 0) (hΔ0 : L.charDelta z₀ = 0) :
    meromPrincipalPoly L.charDeltaZero L.charDelta z₀ ≠ 0 := by
  intro hP0
  obtain ⟨g, hg_an, hg_eq⟩ := exists_analyticAt_sub_meromPrincipalPoly
    L.differentiable_charDeltaZero L.differentiable_charDelta z₀
  have hΔ₀_eq : L.charDeltaZero =ᶠ[𝓝[≠] z₀] fun z ↦ g z * L.charDelta z := by
    filter_upwards [hg_eq, eventually_ne_zero_of_entire L.differentiable_charDelta hne z₀] with
      z hz hΔz
    simp only [hP0, Polynomial.eval_zero, sub_zero] at hz; rw [← hz, div_mul_cancel₀ _ hΔz]
  have h1 : Tendsto L.charDeltaZero (𝓝[≠] z₀) (𝓝 (L.charDeltaZero z₀)) :=
    (L.differentiable_charDeltaZero z₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z ↦ g z * L.charDelta z) (𝓝[≠] z₀) (𝓝 (g z₀ * L.charDelta z₀)) :=
    (hg_an.continuousAt.mul (L.differentiable_charDelta z₀).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim := tendsto_nhds_unique h1 (h2.congr' hΔ₀_eq.symm)
  rw [hΔ0, mul_zero] at hlim; exact charDeltaZero_ne_zero_of_charDelta_eq_zero hΔ0 hlim

/-- Characterization of zeros of `Δ` as poles of `M`. -/
theorem meromPrincipalPoly_weylM_ne_zero_iff {L : JumpSturmLiouville} {z₀ : ℂ}
    (hne : ∃ z, L.charDelta z ≠ 0) :
    meromPrincipalPoly L.charDeltaZero L.charDelta z₀ ≠ 0 ↔ L.charDelta z₀ = 0 :=
  ⟨fun hP ↦ by_contra fun hΔ ↦ hP (meromPrincipalPoly_weylM_eq_zero_of_charDelta_ne_zero hΔ),
    meromPrincipalPoly_weylM_ne_zero_of_charDelta_eq_zero hne⟩

/-- At every zero `z₀` of `Δ(λ)` (when `Δ` is not identically zero), the pole order of `M(λ)`
equals the exact zero multiplicity `analyticOrderNatAt L.charDelta z₀`. -/
theorem natDegree_meromPrincipalPoly_weylM_eq {L : JumpSturmLiouville} {z₀ : ℂ}
    (hne : ∃ z, L.charDelta z ≠ 0) (hΔ0 : L.charDelta z₀ = 0) :
    (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).natDegree =
      analyticOrderNatAt L.charDelta z₀ := by
  have hΔ_an : AnalyticAt ℂ L.charDelta z₀ := L.differentiable_charDelta.analyticAt z₀
  have hord_ne_top : analyticOrderAt L.charDelta z₀ ≠ ⊤ := fun htop ↦ by
    obtain ⟨_, hz1, hz2⟩ := ((eventually_ne_zero_of_entire L.differentiable_charDelta hne z₀).and
      (nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp htop))).exists
    exact hz1 hz2
  have hord_pos : 0 < analyticOrderNatAt L.charDelta z₀ := by
    have hcoe : ((analyticOrderNatAt L.charDelta z₀ : ℕ) : ℕ∞) = analyticOrderAt L.charDelta z₀ :=
      ENat.natCast_toNat hord_ne_top
    by_contra hle
    have h0 : analyticOrderNatAt L.charDelta z₀ = 0 := Nat.eq_zero_of_not_pos hle
    rw [h0, Nat.cast_zero] at hcoe
    exact (hΔ_an.analyticOrderAt_eq_zero.mp hcoe.symm) hΔ0
  refine le_antisymm (natDegree_meromPrincipalPoly_le L.differentiable_charDeltaZero
    L.differentiable_charDelta hΔ0 hord_pos) ?_
  by_contra hlt; push Not at hlt
  set P := meromPrincipalPoly L.charDeltaZero L.charDelta z₀
  set d := P.natDegree; set m := analyticOrderNatAt L.charDelta z₀
  obtain ⟨g, hg_an, hg_eq⟩ := exists_analyticAt_sub_meromPrincipalPoly
    L.differentiable_charDeltaZero L.differentiable_charDelta z₀
  obtain ⟨h, hh_an, hh_ne, hh_eq⟩ := hΔ_an.analyticOrderAt_ne_top.mp hord_ne_top
  let Q : ℂ → ℂ := fun z ↦ ∑ i ∈ Finset.range (d + 1), P.coeff i * (z - z₀) ^ (d - i)
  have hQ_cont : ContinuousAt Q z₀ := by fun_prop
  have hQ_eq : (fun z ↦ (z - z₀) ^ d * P.eval (z - z₀)⁻¹) =ᶠ[𝓝[≠] z₀] Q := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpow : (z - z₀) ^ d = (z - z₀) ^ (d - i) * (z - z₀) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hpow, inv_pow]; field_simp [hsub]
  have hL0 : Tendsto (fun z ↦ (z - z₀) ^ d * P.eval (z - z₀)⁻¹) (𝓝[≠] z₀) (𝓝 (Q z₀)) :=
    (hQ_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hQ_eq.symm
  have h1 : Tendsto (fun z ↦ (z - z₀) ^ (m - d) *
      ((z - z₀) ^ d * g z + (z - z₀) ^ d * P.eval (z - z₀)⁻¹)) (𝓝[≠] z₀) (𝓝 0) := by
    have hpc : Continuous (fun z : ℂ ↦ (z - z₀) ^ (m - d)) := by fun_prop
    have hpow : Tendsto (fun z : ℂ ↦ (z - z₀) ^ (m - d)) (𝓝[≠] z₀) (𝓝 0) := by
      simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
        (hpc.continuousAt (x := z₀)).tendsto.mono_left nhdsWithin_le_nhds
    have hgc : ContinuousAt (fun z : ℂ ↦ (z - z₀) ^ d * g z) z₀ :=
      (((continuous_id.sub continuous_const).pow d).continuousAt).mul hg_an.continuousAt
    simpa using hpow.mul ((hgc.tendsto.mono_left nhdsWithin_le_nhds).add hL0)
  have h_ev : (fun z ↦ L.charDeltaZero z / h z) =ᶠ[𝓝[≠] z₀]
      fun z ↦ (z - z₀) ^ (m - d) * ((z - z₀) ^ d * g z + (z - z₀) ^ d * P.eval (z - z₀)⁻¹) := by
    filter_upwards [hg_eq, nhdsWithin_le_nhds hh_eq,
      nhdsWithin_le_nhds (hh_an.continuousAt.eventually_ne hh_ne),
      self_mem_nhdsWithin] with z hgz hfac hhz hne_z
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hne_z
    have hfac' : L.charDelta z = (z - z₀) ^ m * h z := by
      simpa [m, ENat.toNat, smul_eq_mul] using hfac
    have hMz : L.charDeltaZero z / L.charDelta z = g z + P.eval (z - z₀)⁻¹ := by
      linear_combination hgz
    have hpow : (z - z₀) ^ m = (z - z₀) ^ (m - d) * (z - z₀) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hfac', hpow] at hMz
    have h1' : (z - z₀) ^ (m - d) * ((z - z₀) ^ d * (L.charDeltaZero z /
        ((z - z₀) ^ (m - d) * (z - z₀) ^ d * h z))) = L.charDeltaZero z / h z := by
      field_simp [hsub, hhz]
    rw [← h1', hMz]; ring
  have h2 : Tendsto (fun z ↦ L.charDeltaZero z / h z) (𝓝[≠] z₀)
      (𝓝 (L.charDeltaZero z₀ / h z₀)) :=
    ((L.differentiable_charDeltaZero z₀).continuousAt.div hh_an.continuousAt
      hh_ne).tendsto.mono_left nhdsWithin_le_nhds
  have hzero : L.charDeltaZero z₀ / h z₀ = 0 := tendsto_nhds_unique h2 (h1.congr' h_ev.symm)
  exact charDeltaZero_ne_zero_of_charDelta_eq_zero hΔ0
    ((div_eq_zero_iff.mp hzero).resolve_right hh_ne)

/-- Equality of spectral data `W = W̃`: `L.charDelta` and `Ltilde.charDelta` share the same zeros
and `L.weylM` and `Ltilde.weylM` have identical principal-part polynomials at every `z₀ ∈ ℂ`. -/
@[expose] def SpectralDataEq (L Ltilde : JumpSturmLiouville) : Prop :=
  ∀ z₀ : ℂ, (L.charDelta z₀ = 0 ↔ Ltilde.charDelta z₀ = 0) ∧
    meromPrincipalPoly L.charDeltaZero L.charDelta z₀ =
      meromPrincipalPoly Ltilde.charDeltaZero Ltilde.charDelta z₀

@[grind =] theorem spectralDataEq_iff (L Ltilde : JumpSturmLiouville) :
    SpectralDataEq L Ltilde ↔
      ∀ z₀ : ℂ, (L.charDelta z₀ = 0 ↔ Ltilde.charDelta z₀ = 0) ∧
        meromPrincipalPoly L.charDeltaZero L.charDelta z₀ =
          meromPrincipalPoly Ltilde.charDeltaZero Ltilde.charDelta z₀ := Iff.rfl

/-- Direction `M ≡ M̃ ⇒ W = W̃`: equal Weyl functions away from zeros imply equal spectral data. -/
theorem spectralDataEq_of_weylM_eq {L Ltilde : JumpSturmLiouville}
    (hne : ∃ z, L.charDelta z ≠ 0) (hnetilde : ∃ z, Ltilde.charDelta z ≠ 0)
    (hM : ∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 → L.weylM lam = Ltilde.weylM lam) :
    SpectralDataEq L Ltilde := by
  intro z₀
  obtain ⟨g, hg_an, hg_eq⟩ := exists_analyticAt_sub_meromPrincipalPoly
    L.differentiable_charDeltaZero L.differentiable_charDelta z₀
  obtain ⟨gtilde, hgtilde_an, hgtilde_eq⟩ := exists_analyticAt_sub_meromPrincipalPoly
    Ltilde.differentiable_charDeltaZero Ltilde.differentiable_charDelta z₀
  set P := meromPrincipalPoly L.charDeltaZero L.charDelta z₀
  set Ptilde := meromPrincipalPoly Ltilde.charDeltaZero Ltilde.charDelta z₀
  have hdiff_eq : (fun z ↦ (P - Ptilde).eval (z - z₀)⁻¹) =ᶠ[𝓝[≠] z₀] fun z ↦ gtilde z - g z := by
    filter_upwards [eventually_ne_zero_of_entire L.differentiable_charDelta hne z₀,
      eventually_ne_zero_of_entire Ltilde.differentiable_charDelta hnetilde z₀,
      hg_eq, hgtilde_eq] with z hz1 hz2 hgz hgtz
    have hMz := hM z hz1 hz2
    rw [JumpSturmLiouville.weylM_def, JumpSturmLiouville.weylM_def] at hMz
    simp only [Polynomial.eval_sub]; linear_combination hgtz - hgz + hMz
  have hP_eq : P = Ptilde := sub_eq_zero.mp
    (polynomial_eq_zero_of_coeff_zero_of_eventuallyEq_continuousAt
      (by simp [P, Ptilde, coeff_zero_meromPrincipalPoly])
      (hgtilde_an.continuousAt.sub hg_an.continuousAt) hdiff_eq)
  refine ⟨?_, hP_eq⟩
  rw [← meromPrincipalPoly_weylM_ne_zero_iff hne, ← meromPrincipalPoly_weylM_ne_zero_iff hnetilde]
  exact iff_of_eq (congrArg (· ≠ 0) hP_eq)

/-- Direction `W = W̃ ⇒ M ≡ M̃` on expanding zero-free circles where `‖M‖ + ‖M̃‖ → 0`. -/
theorem weylM_eq_of_spectralDataEq_of_circles {L Ltilde : JumpSturmLiouville}
    (hW : SpectralDataEq L Ltilde) {R B : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hB : Tendsto B atTop (𝓝 0))
    (hR_sph : ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
      L.charDelta z ≠ 0 ∧ Ltilde.charDelta z ≠ 0)
    (hbound : ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
      ‖L.weylM z‖ + ‖Ltilde.weylM z‖ ≤ B n) :
    ∀ lam, L.charDelta lam ≠ 0 → L.weylM lam = Ltilde.weylM lam := by
  intro lam hΔlam
  have hnorm_le : ∀ᶠ n : ℕ in atTop, ‖L.weylM lam - Ltilde.weylM lam‖ ≤ B n := by
    filter_upwards [hR.eventually (eventually_gt_atTop (‖lam‖ + 1))] with n hn
    have hRn_pos : 0 < R n := by linarith [norm_nonneg lam]
    have hlam_ball : lam ∈ Metric.ball (0 : ℂ) (R n) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    obtain ⟨S, hS⟩ := exists_finset_zeros_of_entire_ball L.differentiable_charDelta hRn_pos
      (fun z hz ↦ (hR_sph n z hz).1)
    have hStilde : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) (R n) | Ltilde.charDelta z = 0} := by
      rw [hS]; ext z; simp only [Set.mem_ofPred_eq, (hW z).1]
    obtain ⟨R1, hR1_diff, hR1_cont, hR1_eq⟩ :=
      weylM_circle_mittagLeffler_remainder L hRn_pos (fun z hz ↦ (hR_sph n z hz).1) S hS
    obtain ⟨R2, hR2_diff, hR2_cont, hR2_eq⟩ :=
      weylM_circle_mittagLeffler_remainder Ltilde hRn_pos (fun z hz ↦ (hR_sph n z hz).2) S hStilde
    let F : ℂ → ℂ := fun z ↦ R1 z - R2 z
    have hF_ball : ∀ z ∈ Metric.ball (0 : ℂ) (R n) \ {w | L.charDelta w = 0},
        F z = L.weylM z - Ltilde.weylM z := by
      intro z hz
      have h1 := hR1_eq z hz
      have h2 := hR2_eq z ⟨hz.1, fun h0 ↦ hz.2 ((hW z).1.mpr h0)⟩
      have hsum : (∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval
          (z - z₀)⁻¹) = ∑ z₀ ∈ S, (meromPrincipalPoly Ltilde.charDeltaZero Ltilde.charDelta z₀).eval
          (z - z₀)⁻¹ := Finset.sum_congr rfl fun z₀ _ ↦ by rw [(hW z₀).2]
      dsimp only [F]; linear_combination h2 - h1 - hsum
    have hF_sph : ∀ z ∈ frontier (Metric.ball (0 : ℂ) (R n)), ‖F z‖ ≤ B n := by
      intro z hz
      have hz_sph := frontier_ball_subset_sphere hz
      have hΔz := (hR_sph n z hz_sph).1; have hΔtz := (hR_sph n z hz_sph).2
      have hF_eq_z : F z = L.weylM z - Ltilde.weylM z := by
        let seq : ℕ → ℂ := fun k ↦ ((1 - ((k + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * z
        have hseq_tend : Tendsto seq atTop (𝓝 z) := by
          have hreal : Tendsto (fun k : ℕ ↦ 1 - (((k + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 (1 : ℝ)) := by
            simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
                (tendsto_add_atTop_nat 2)))
          simpa only [seq, Function.comp_def, Complex.ofReal_one, one_mul] using
            ((Complex.continuous_ofReal.tendsto 1).comp hreal).mul (tendsto_const_nhds (x := z))
        have hseq_ball : ∀ k : ℕ, seq k ∈ Metric.ball (0 : ℂ) (R n) := by
          intro k
          have hk2 : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k
          have hinv_pos : 0 < (((k + 2 : ℕ) : ℝ))⁻¹ := by positivity
          have hinv_lt : (((k + 2 : ℕ) : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          have hzn : ‖z‖ = R n := by simpa [Metric.mem_sphere, dist_zero_right] using hz_sph
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), hzn]; nlinarith
        have hlim_F : Tendsto (fun k ↦ F (seq k)) atTop (𝓝 (F z)) :=
          ((hR1_cont.sub hR2_cont).continuousWithinAt
            (Metric.sphere_subset_closedBall hz_sph)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
              (Eventually.of_forall fun k ↦ Metric.ball_subset_closedBall (hseq_ball k)))
        have hlim_M : Tendsto (fun k ↦ L.weylM (seq k) - Ltilde.weylM (seq k)) atTop
            (𝓝 (L.weylM z - Ltilde.weylM z)) :=
          (((L.differentiableAt_weylM hΔz).continuousAt.sub
            (Ltilde.differentiableAt_weylM hΔtz).continuousAt).tendsto).comp hseq_tend
        have hev_eq : (fun k ↦ F (seq k)) =ᶠ[atTop]
            fun k ↦ L.weylM (seq k) - Ltilde.weylM (seq k) := by
          filter_upwards [hseq_tend.eventually
            ((L.differentiable_charDelta z).continuousAt.eventually_ne hΔz)] with k hk
          exact hF_ball (seq k) ⟨hseq_ball k, hk⟩
        exact tendsto_nhds_unique hlim_F (hlim_M.congr' hev_eq.symm)
      rw [hF_eq_z]; exact (norm_sub_le _ _).trans (hbound n z hz_sph)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := R n))
      ⟨hR1_diff.sub hR2_diff, by rw [closure_ball (0 : ℂ) hRn_pos.ne']; exact hR1_cont.sub hR2_cont⟩
      hF_sph (subset_closure hlam_ball)
    change ‖F lam‖ ≤ B n at hmax
    rwa [hF_ball lam ⟨hlam_ball, hΔlam⟩] at hmax
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds hB hnorm_le))

/-! ### Part 2: Weyl-Solution Representation and Transformation Functions (Eqs. (3.1)–(3.2)) -/

/-- Explicit linear combination `Φ = S + M φ` and its derivative on `[0, b]`. -/
theorem weylPhiLeft_eq_solS_add_weylM_mul_phi (L : JumpSturmLiouville) (lam : ℂ)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    L.weylPhiLeft lam x = L.solSLeft lam x + L.weylM lam * L.phiLeft lam x ∧
      L.weylPhiDerivLeft lam x = L.solSDerivLeft lam x + L.weylM lam * L.phiDerivLeft lam x := by
  have hsol := isIntervalODESol_add' L.hb_pos.le L.hq_int_left (L.solS_isJumpODESol lam).1
    (isIntervalODESol_const_mul' (L.weylM lam) (L.phi_isJumpODESol lam).1)
  have h'0 : L.weylPhiDerivLeft lam 0 =
      L.solSDerivLeft lam 0 + L.weylM lam * L.phiDerivLeft lam 0 := by
    have hU := L.boundaryU_weylPhi lam
    simp only [JumpSturmLiouville.boundaryU_apply, JumpSturmLiouville.weylPhiLeft_zero] at hU
    simp only [JumpSturmLiouville.solSDerivLeft_zero, JumpSturmLiouville.phiDerivLeft_zero]
    linear_combination hU
  exact intervalODESol_unique_forward L.hb_pos.le L.hq_int_left
    (L.weylPhi_isJumpODESol lam).1 hsol (by simp) h'0 x hx

/-- Explicit linear combination `Φ = S + M φ` and its derivative on `[b, T]`. -/
theorem weylPhiRight_eq_solS_add_weylM_mul_phi (L : JumpSturmLiouville) (lam : ℂ)
    {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    L.weylPhiRight lam x = L.solSRight lam x + L.weylM lam * L.phiRight lam x ∧
      L.weylPhiDerivRight lam x = L.solSDerivRight lam x + L.weylM lam * L.phiDerivRight lam x := by
  have hsol := isIntervalODESol_add' L.hb_lt.le L.hq_int_right (L.solS_isJumpODESol lam).2.1
    (isIntervalODESol_const_mul' (L.weylM lam) (L.phi_isJumpODESol lam).2.1)
  obtain ⟨hb1, hb2⟩ := weylPhiLeft_eq_solS_add_weylM_mul_phi L lam (right_mem_Icc.mpr L.hb_pos.le)
  have hRb : L.weylPhiRight lam L.b = L.solSRight lam L.b + L.weylM lam * L.phiRight lam L.b := by
    rw [(L.weylPhi_isJumpODESol lam).2.2.1, hb1, L.solSRight_b, L.phiRight_b]; ring
  have h'Rb : L.weylPhiDerivRight lam L.b =
      L.solSDerivRight lam L.b + L.weylM lam * L.phiDerivRight lam L.b := by
    rw [(L.weylPhi_isJumpODESol lam).2.2.2, hb1, hb2, L.solSDerivRight_b, L.phiDerivRight_b]; ring
  exact intervalODESol_unique_forward L.hb_lt.le L.hq_int_right (L.weylPhi_isJumpODESol lam).2.1
    hsol hRb h'Rb x hx

/-- Transformation function `𝒫₀ = Φ φ̃ - φ Φ̃` on `[0, b]` (Eq. (3.1)). -/
@[expose] def mapP0Left (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.weylPhiLeft lam x * Ltilde.phiLeft lam x - L.phiLeft lam x * Ltilde.weylPhiLeft lam x

@[simp, grind =] theorem mapP0Left_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    mapP0Left L Ltilde lam x =
      L.weylPhiLeft lam x * Ltilde.phiLeft lam x - L.phiLeft lam x * Ltilde.weylPhiLeft lam x := rfl

/-- Transformation function `𝒫₁ = φ Φ̃' - Φ φ̃'` on `[0, b]` (Eq. (3.1)). -/
@[expose] def mapP1Left (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.phiLeft lam x * Ltilde.weylPhiDerivLeft lam x - L.weylPhiLeft lam x * Ltilde.phiDerivLeft lam x

@[simp, grind =] theorem mapP1Left_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    mapP1Left L Ltilde lam x = L.phiLeft lam x * Ltilde.weylPhiDerivLeft lam x -
      L.weylPhiLeft lam x * Ltilde.phiDerivLeft lam x := rfl

/-- Derivative transformation function `𝒬₀ = Φ' φ̃ - φ' Φ̃` on `[0, b]`. -/
@[expose] def mapQ0Left (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.weylPhiDerivLeft lam x * Ltilde.phiLeft lam x - L.phiDerivLeft lam x * Ltilde.weylPhiLeft lam x

@[simp, grind =] theorem mapQ0Left_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    mapQ0Left L Ltilde lam x = L.weylPhiDerivLeft lam x * Ltilde.phiLeft lam x -
      L.phiDerivLeft lam x * Ltilde.weylPhiLeft lam x := rfl

/-- Derivative transformation function `𝒬₁ = φ' Φ̃' - Φ' φ̃'` on `[0, b]`. -/
@[expose] def mapQ1Left (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.phiDerivLeft lam x * Ltilde.weylPhiDerivLeft lam x -
    L.weylPhiDerivLeft lam x * Ltilde.phiDerivLeft lam x

@[simp, grind =] theorem mapQ1Left_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    mapQ1Left L Ltilde lam x = L.phiDerivLeft lam x * Ltilde.weylPhiDerivLeft lam x -
      L.weylPhiDerivLeft lam x * Ltilde.phiDerivLeft lam x := rfl

/-- Transformation function `𝒫₀ = Φ φ̃ - φ Φ̃` on `[b, T]` (Eq. (3.1)). -/
@[expose] def mapP0Right (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.weylPhiRight lam x * Ltilde.phiRight lam x - L.phiRight lam x * Ltilde.weylPhiRight lam x

@[simp, grind =] theorem mapP0Right_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    mapP0Right L Ltilde lam x = L.weylPhiRight lam x * Ltilde.phiRight lam x -
      L.phiRight lam x * Ltilde.weylPhiRight lam x := rfl

/-- Transformation function `𝒫₁ = φ Φ̃' - Φ φ̃'` on `[b, T]` (Eq. (3.1)). -/
@[expose] def mapP1Right (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.phiRight lam x * Ltilde.weylPhiDerivRight lam x -
    L.weylPhiRight lam x * Ltilde.phiDerivRight lam x

@[simp, grind =] theorem mapP1Right_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    mapP1Right L Ltilde lam x = L.phiRight lam x * Ltilde.weylPhiDerivRight lam x -
      L.weylPhiRight lam x * Ltilde.phiDerivRight lam x := rfl

/-- Derivative transformation function `𝒬₀ = Φ' φ̃ - φ' Φ̃` on `[b, T]`. -/
@[expose] def mapQ0Right (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.weylPhiDerivRight lam x * Ltilde.phiRight lam x -
    L.phiDerivRight lam x * Ltilde.weylPhiRight lam x

@[simp, grind =] theorem mapQ0Right_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    mapQ0Right L Ltilde lam x = L.weylPhiDerivRight lam x * Ltilde.phiRight lam x -
      L.phiDerivRight lam x * Ltilde.weylPhiRight lam x := rfl

/-- Derivative transformation function `𝒬₁ = φ' Φ̃' - Φ' φ̃'` on `[b, T]`. -/
@[expose] def mapQ1Right (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.phiDerivRight lam x * Ltilde.weylPhiDerivRight lam x -
    L.weylPhiDerivRight lam x * Ltilde.phiDerivRight lam x

@[simp, grind =] theorem mapQ1Right_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    mapQ1Right L Ltilde lam x = L.phiDerivRight lam x * Ltilde.weylPhiDerivRight lam x -
      L.weylPhiDerivRight lam x * Ltilde.phiDerivRight lam x := rfl

/-- Eq. (3.2) on `[0, b]`: `φ = 𝒫₁ φ̃ + 𝒫₀ φ̃'`. -/
theorem phiLeft_eq_mapP (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 Ltilde.b) :
    L.phiLeft lam x = mapP1Left L Ltilde lam x * Ltilde.phiLeft lam x +
      mapP0Left L Ltilde lam x * Ltilde.phiDerivLeft lam x := by
  have hw := Ltilde.wronskian_phi_weylPhi_left lam hx
  simp only [wronskian_apply] at hw; simp only [mapP1Left_apply, mapP0Left_apply]
  linear_combination -L.phiLeft lam x * hw

/-- Eq. (3.2) on `[0, b]`: `Φ = 𝒫₁ Φ̃ + 𝒫₀ Φ̃'`. -/
theorem weylPhiLeft_eq_mapP (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 Ltilde.b) :
    L.weylPhiLeft lam x = mapP1Left L Ltilde lam x * Ltilde.weylPhiLeft lam x +
      mapP0Left L Ltilde lam x * Ltilde.weylPhiDerivLeft lam x := by
  have hw := Ltilde.wronskian_phi_weylPhi_left lam hx
  simp only [wronskian_apply] at hw; simp only [mapP1Left_apply, mapP0Left_apply]
  linear_combination -L.weylPhiLeft lam x * hw

/-- Eq. (3.2) on `[0, b]`: `𝒫₁ - 1 = φ (Φ̃' - Φ') - Φ (φ̃' - φ')`. -/
theorem mapP1Left_sub_one (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 L.b) :
    mapP1Left L Ltilde lam x - 1 =
      L.phiLeft lam x * (Ltilde.weylPhiDerivLeft lam x - L.weylPhiDerivLeft lam x) -
        L.weylPhiLeft lam x * (Ltilde.phiDerivLeft lam x - L.phiDerivLeft lam x) := by
  have hw := L.wronskian_phi_weylPhi_left lam hx
  simp only [wronskian_apply] at hw; simp only [mapP1Left_apply]; linear_combination hw

/-- Eq. (3.2) on `[b, T]`: `φ = 𝒫₁ φ̃ + 𝒫₀ φ̃'`. -/
theorem phiRight_eq_mapP (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc Ltilde.b Ltilde.T) :
    L.phiRight lam x = mapP1Right L Ltilde lam x * Ltilde.phiRight lam x +
      mapP0Right L Ltilde lam x * Ltilde.phiDerivRight lam x := by
  have hw := Ltilde.wronskian_phi_weylPhi_right lam hx
  simp only [wronskian_apply] at hw; simp only [mapP1Right_apply, mapP0Right_apply]
  linear_combination -L.phiRight lam x * hw

/-- Eq. (3.2) on `[b, T]`: `Φ = 𝒫₁ Φ̃ + 𝒫₀ Φ̃'`. -/
theorem weylPhiRight_eq_mapP (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc Ltilde.b Ltilde.T) :
    L.weylPhiRight lam x = mapP1Right L Ltilde lam x * Ltilde.weylPhiRight lam x +
      mapP0Right L Ltilde lam x * Ltilde.weylPhiDerivRight lam x := by
  have hw := Ltilde.wronskian_phi_weylPhi_right lam hx
  simp only [wronskian_apply] at hw; simp only [mapP1Right_apply, mapP0Right_apply]
  linear_combination -L.weylPhiRight lam x * hw

/-- Eq. (3.2) on `[b, T]`: `𝒫₁ - 1 = φ (Φ̃' - Φ') - Φ (φ̃' - φ')`. -/
theorem mapP1Right_sub_one (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc L.b L.T) :
    mapP1Right L Ltilde lam x - 1 =
      L.phiRight lam x * (Ltilde.weylPhiDerivRight lam x - L.weylPhiDerivRight lam x) -
        L.weylPhiRight lam x * (Ltilde.phiDerivRight lam x - L.phiDerivRight lam x) := by
  have hw := L.wronskian_phi_weylPhi_right lam hx
  simp only [wronskian_apply] at hw; simp only [mapP1Right_apply]; linear_combination hw

/-! ### Part 3: Pole Cancellation and Entire Counterparts `entireP0`, `entireP1` -/

/-- Entire part `S φ̃ - φ S̃` of `𝒫₀` on `[0, b]`. -/
@[expose] def entireP0Left (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.solSLeft lam x * Ltilde.phiLeft lam x - L.phiLeft lam x * Ltilde.solSLeft lam x

@[simp, grind =] theorem entireP0Left_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    entireP0Left L Ltilde lam x =
      L.solSLeft lam x * Ltilde.phiLeft lam x - L.phiLeft lam x * Ltilde.solSLeft lam x := rfl

/-- Entire part `φ S̃' - S φ̃'` of `𝒫₁` on `[0, b]`. -/
@[expose] def entireP1Left (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.phiLeft lam x * Ltilde.solSDerivLeft lam x - L.solSLeft lam x * Ltilde.phiDerivLeft lam x

@[simp, grind =] theorem entireP1Left_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    entireP1Left L Ltilde lam x = L.phiLeft lam x * Ltilde.solSDerivLeft lam x -
      L.solSLeft lam x * Ltilde.phiDerivLeft lam x := rfl

/-- Entire part `S φ̃ - φ S̃` of `𝒫₀` on `[b, T]`. -/
@[expose] def entireP0Right (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.solSRight lam x * Ltilde.phiRight lam x - L.phiRight lam x * Ltilde.solSRight lam x

@[simp, grind =] theorem entireP0Right_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    entireP0Right L Ltilde lam x =
      L.solSRight lam x * Ltilde.phiRight lam x - L.phiRight lam x * Ltilde.solSRight lam x := rfl

/-- Entire part `φ S̃' - S φ̃'` of `𝒫₁` on `[b, T]`. -/
@[expose] def entireP1Right (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.phiRight lam x * Ltilde.solSDerivRight lam x - L.solSRight lam x * Ltilde.phiDerivRight lam x

@[simp, grind =] theorem entireP1Right_apply (L Ltilde : JumpSturmLiouville) (lam : ℂ) (x : ℝ) :
    entireP1Right L Ltilde lam x = L.phiRight lam x * Ltilde.solSDerivRight lam x -
      L.solSRight lam x * Ltilde.phiDerivRight lam x := rfl

theorem differentiable_entireP0Left (L Ltilde : JumpSturmLiouville) {x : ℝ}
    (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    Differentiable ℂ (fun lam ↦ entireP0Left L Ltilde lam x) :=
  ((L.differentiable_solSLeft hx).mul (Ltilde.differentiable_phiLeft hx')).sub
    ((L.differentiable_phiLeft hx).mul (Ltilde.differentiable_solSLeft hx'))

theorem differentiable_entireP1Left (L Ltilde : JumpSturmLiouville) {x : ℝ}
    (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    Differentiable ℂ (fun lam ↦ entireP1Left L Ltilde lam x) :=
  ((L.differentiable_phiLeft hx).mul (Ltilde.differentiable_solSDerivLeft hx')).sub
    ((L.differentiable_solSLeft hx).mul (Ltilde.differentiable_phiDerivLeft hx'))

theorem differentiable_entireP0Right (L Ltilde : JumpSturmLiouville) {x : ℝ}
    (hx : x ∈ Icc L.b L.T) (hx' : x ∈ Icc Ltilde.b Ltilde.T) :
    Differentiable ℂ (fun lam ↦ entireP0Right L Ltilde lam x) :=
  ((L.differentiable_solSRight hx).mul (Ltilde.differentiable_phiRight hx')).sub
    ((L.differentiable_phiRight hx).mul (Ltilde.differentiable_solSRight hx'))

theorem differentiable_entireP1Right (L Ltilde : JumpSturmLiouville) {x : ℝ}
    (hx : x ∈ Icc L.b L.T) (hx' : x ∈ Icc Ltilde.b Ltilde.T) :
    Differentiable ℂ (fun lam ↦ entireP1Right L Ltilde lam x) :=
  ((L.differentiable_phiRight hx).mul (Ltilde.differentiable_solSDerivRight hx')).sub
    ((L.differentiable_solSRight hx).mul (Ltilde.differentiable_phiDerivRight hx'))

theorem mapP0Left_eq_entireP0Left_add (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    mapP0Left L Ltilde lam x = entireP0Left L Ltilde lam x +
      (L.weylM lam - Ltilde.weylM lam) * L.phiLeft lam x * Ltilde.phiLeft lam x := by
  simp only [mapP0Left_apply, entireP0Left_apply,
    (weylPhiLeft_eq_solS_add_weylM_mul_phi L lam hx).1,
    (weylPhiLeft_eq_solS_add_weylM_mul_phi Ltilde lam hx').1]; ring

theorem mapP1Left_eq_entireP1Left_add (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    mapP1Left L Ltilde lam x = entireP1Left L Ltilde lam x +
      (Ltilde.weylM lam - L.weylM lam) * L.phiLeft lam x * Ltilde.phiDerivLeft lam x := by
  simp only [mapP1Left_apply, entireP1Left_apply,
    (weylPhiLeft_eq_solS_add_weylM_mul_phi L lam hx).1,
    (weylPhiLeft_eq_solS_add_weylM_mul_phi Ltilde lam hx').2]; ring

theorem mapP0Right_eq_entireP0Right_add (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc L.b L.T) (hx' : x ∈ Icc Ltilde.b Ltilde.T) :
    mapP0Right L Ltilde lam x = entireP0Right L Ltilde lam x +
      (L.weylM lam - Ltilde.weylM lam) * L.phiRight lam x * Ltilde.phiRight lam x := by
  simp only [mapP0Right_apply, entireP0Right_apply,
    (weylPhiRight_eq_solS_add_weylM_mul_phi L lam hx).1,
    (weylPhiRight_eq_solS_add_weylM_mul_phi Ltilde lam hx').1]; ring

theorem mapP1Right_eq_entireP1Right_add (L Ltilde : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc L.b L.T) (hx' : x ∈ Icc Ltilde.b Ltilde.T) :
    mapP1Right L Ltilde lam x = entireP1Right L Ltilde lam x +
      (Ltilde.weylM lam - L.weylM lam) * L.phiRight lam x * Ltilde.phiDerivRight lam x := by
  simp only [mapP1Right_apply, entireP1Right_apply,
    (weylPhiRight_eq_solS_add_weylM_mul_phi L lam hx).1,
    (weylPhiRight_eq_solS_add_weylM_mul_phi Ltilde lam hx').2]; ring

theorem mapP0Left_eq_entireP0Left_of_weylM_eq {L Ltilde : JumpSturmLiouville} {lam : ℂ} {x : ℝ}
    (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) (hM : L.weylM lam = Ltilde.weylM lam) :
    mapP0Left L Ltilde lam x = entireP0Left L Ltilde lam x := by
  rw [mapP0Left_eq_entireP0Left_add L Ltilde lam hx hx', hM]; ring

theorem mapP1Left_eq_entireP1Left_of_weylM_eq {L Ltilde : JumpSturmLiouville} {lam : ℂ} {x : ℝ}
    (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) (hM : L.weylM lam = Ltilde.weylM lam) :
    mapP1Left L Ltilde lam x = entireP1Left L Ltilde lam x := by
  rw [mapP1Left_eq_entireP1Left_add L Ltilde lam hx hx', hM]; ring

theorem mapP0Right_eq_entireP0Right_of_weylM_eq {L Ltilde : JumpSturmLiouville} {lam : ℂ} {x : ℝ}
    (hx : x ∈ Icc L.b L.T) (hx' : x ∈ Icc Ltilde.b Ltilde.T) (hM : L.weylM lam = Ltilde.weylM lam) :
    mapP0Right L Ltilde lam x = entireP0Right L Ltilde lam x := by
  rw [mapP0Right_eq_entireP0Right_add L Ltilde lam hx hx', hM]; ring

theorem mapP1Right_eq_entireP1Right_of_weylM_eq {L Ltilde : JumpSturmLiouville} {lam : ℂ} {x : ℝ}
    (hx : x ∈ Icc L.b L.T) (hx' : x ∈ Icc Ltilde.b Ltilde.T) (hM : L.weylM lam = Ltilde.weylM lam) :
    mapP1Right L Ltilde lam x = entireP1Right L Ltilde lam x := by
  rw [mapP1Right_eq_entireP1Right_add L Ltilde lam hx hx', hM]; ring

/-! ### Part 4: Liouville Uniqueness Engine (Theorem 3.1 Core) -/

/-- **Liouville circle-decay principle:** an entire function whose supremum on expanding circles
`Metric.sphere 0 (R n)` (`R n → +∞`) tends to `0` vanishes identically. -/
theorem eq_zero_of_entire_tendsto_zero_circles {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R B : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n), ‖f z‖ ≤ B n) : ∀ z : ℂ, f z = 0 := by
  intro z
  have hle : ∀ᶠ n : ℕ in atTop, ‖f z‖ ≤ B n := by
    filter_upwards [hR.eventually (eventually_gt_atTop (‖z‖ + 1))] with n hn
    exact Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := R n)) hf.differentiableOn.diffContOnCl
      (fun w hw ↦ hbound n w (frontier_ball_subset_sphere hw))
      (subset_closure (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hB hle)

private lemma ae_eq_zero_of_forall_intervalIntegral_eq_zero {c d : ℝ} (hcd : c < d)
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume c d)
    (hint : ∀ x ∈ Icc c d, ∫ t in c..x, f t = 0) : f =ᵐ[volume.restrict (Ioo c d)] 0 := by
  change ∀ᵐ x ∂volume.restrict (Ioo c d), f x = 0
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.ae_hasDerivAt_integral] with x hx_deriv hx_mem
  have hx_u : x ∈ uIcc c d := by rw [uIcc_of_le hcd.le]; exact Ioo_subset_Icc_self hx_mem
  exact (hx_deriv hx_u c left_mem_uIcc).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
    (Filter.mem_of_superset (Icc_mem_nhds hx_mem.1 hx_mem.2) fun u hu ↦ hint u hu))

private lemma ae_eq_potential_of_two_sols {c d : ℝ} (hcd : c < d) {a lam : ℂ}
    {q₁ q₂ y y' z z' : ℝ → ℂ}
    (hq₁ : IntervalIntegrable q₁ volume c d) (hq₂ : IntervalIntegrable q₂ volume c d)
    (hy₁ : IsIntervalODESol q₁ a lam c d y y') (hy₂ : IsIntervalODESol q₂ a lam c d y y')
    (hz₁ : IsIntervalODESol q₁ a lam c d z z') (hz₂ : IsIntervalODESol q₂ a lam c d z z')
    (hw : ∀ x ∈ Icc c d, wronskian y y' z z' x = 1) : q₁ =ᵐ[volume.restrict (Ioo c d)] q₂ := by
  have hzero_of : ∀ {u u' : ℝ → ℂ}, IsIntervalODESol q₁ a lam c d u u' →
      IsIntervalODESol q₂ a lam c d u u' →
      (fun t ↦ (q₁ t - q₂ t) * u t) =ᵐ[volume.restrict (Ioo c d)] 0 := by
    intro u u' hu₁ hu₂
    have hu_u : ContinuousOn u (uIcc c d) := by rw [uIcc_of_le hcd.le]; exact hu₁.1
    refine ae_eq_zero_of_forall_intervalIntegral_eq_zero hcd
      ((hq₁.sub hq₂).mul_continuousOn hu_u) fun x hx ↦ ?_
    have hsub : uIcc c x ⊆ uIcc c d := by
      rw [uIcc_of_le hx.1, uIcc_of_le hcd.le]; exact Icc_subset_Icc le_rfl hx.2
    have hf1 := ((hq₁.mono_set hsub).sub
      (intervalIntegrable_const (c := lam * a ^ 2))).mul_continuousOn (hu_u.mono hsub)
    have hf2 := ((hq₂.mono_set hsub).sub
      (intervalIntegrable_const (c := lam * a ^ 2))).mul_continuousOn (hu_u.mono hsub)
    have heq : (fun t ↦ (q₁ t - q₂ t) * u t) =
        fun t ↦ (q₁ t - lam * a ^ 2) * u t - (q₂ t - lam * a ^ 2) * u t := by ext t; ring
    rw [heq, intervalIntegral.integral_sub hf1 hf2, ← hu₁.2.2.2 x hx, ← hu₂.2.2.2 x hx, sub_self]
  have h1 := hzero_of hy₁ hy₂; have h2 := hzero_of hz₁ hz₂
  change ∀ᵐ t ∂volume.restrict (Ioo c d), (q₁ t - q₂ t) * y t = 0 at h1
  change ∀ᵐ t ∂volume.restrict (Ioo c d), (q₁ t - q₂ t) * z t = 0 at h2
  change ∀ᵐ t ∂volume.restrict (Ioo c d), q₁ t = q₂ t
  rw [ae_restrict_iff' measurableSet_Ioo] at h1 h2 ⊢
  filter_upwards [h1, h2] with t ht1 ht2 ht_mem
  have hwt := hw t (Ioo_subset_Icc_self ht_mem); simp only [wronskian_apply] at hwt
  exact sub_eq_zero.mp (by
    linear_combination (q₁ t - q₂ t) * (-hwt) + z' t * (ht1 ht_mem) - y' t * (ht2 ht_mem))

private lemma deriv_eq_of_eqOn_Icc {c d : ℝ} (hcd : c < d) {f f' g g' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hg : ∀ x ∈ Icc c d, HasDerivWithinAt g (g' x) (Icc c d) x)
    (heq : ∀ x ∈ Icc c d, f x = g x) : ∀ x ∈ Icc c d, f' x = g' x := fun x hx ↦
  UniqueDiffWithinAt.eq_deriv (Icc c d) (uniqueDiffOn_Icc hcd x hx)
    ((hf x hx).congr (fun y hy ↦ (heq y hy).symm) (heq x hx).symm) (hg x hx)

private lemma sol_eq_of_mapP_circles {L Ltilde : JumpSturmLiouville} {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop)
    (hR_sph : ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n), L.charDelta z ≠ 0 ∧ Ltilde.charDelta z ≠ 0)
    (hM : ∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 → L.weylM lam = Ltilde.weylM lam)
    {φ φT Φ ΦT e0 e1 p0 p1 : ℂ → ℂ}
    (hφ : Differentiable ℂ φ) (hφT : Differentiable ℂ φT)
    (he0 : Differentiable ℂ e0) (he1 : Differentiable ℂ e1)
    (hp0 : ∀ z, L.weylM z = Ltilde.weylM z → p0 z = e0 z)
    (hp1 : ∀ z, L.weylM z = Ltilde.weylM z → p1 z = e1 z)
    (hrecφ : ∀ z, p0 z = 0 → p1 z = 1 → φ z = φT z)
    (hrecΦ : ∀ z, p0 z = 0 → p1 z = 1 → Φ z = ΦT z)
    (hdec : ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n), ‖p0 z‖ ≤ B n ∧ ‖p1 z - 1‖ ≤ B n) :
    (∀ lam, φ lam = φT lam) ∧
      (∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 → Φ lam = ΦT lam) := by
  obtain ⟨B, hB, hbound⟩ := hdec
  have he0_zero : ∀ lam, e0 lam = 0 := eq_zero_of_entire_tendsto_zero_circles he0 hR hB
    (fun n z hz ↦ by
      rw [← hp0 z (hM z (hR_sph n z hz).1 (hR_sph n z hz).2)]; exact (hbound n z hz).1)
  have he1_one : ∀ lam, e1 lam = 1 := fun lam ↦ sub_eq_zero.mp
    (eq_zero_of_entire_tendsto_zero_circles (he1.sub (differentiable_const 1)) hR hB
      (fun n z hz ↦ by
        change ‖e1 z - 1‖ ≤ B n
        rw [← hp1 z (hM z (hR_sph n z hz).1 (hR_sph n z hz).2)]; exact (hbound n z hz).2) lam)
  have hne_both : ∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 →
      φ lam = φT lam ∧ Φ lam = ΦT lam := fun lam h1 h2 ↦
    ⟨hrecφ lam (by rw [hp0 lam (hM lam h1 h2), he0_zero lam])
        (by rw [hp1 lam (hM lam h1 h2), he1_one lam]),
     hrecΦ lam (by rw [hp0 lam (hM lam h1 h2), he0_zero lam])
        (by rw [hp1 lam (hM lam h1 h2), he1_one lam])⟩
  obtain ⟨n, hn⟩ := (hR.eventually (eventually_gt_atTop (0 : ℝ))).exists
  have hne := hR_sph n ((R n : ℂ)) (by simp [Complex.norm_real, Real.norm_of_nonneg hn.le])
  refine ⟨fun lam ↦ ?_, fun lam h1 h2 ↦ (hne_both lam h1 h2).2⟩
  have heq_ev : φ =ᶠ[𝓝[≠] lam] φT := by
    filter_upwards [eventually_ne_zero_of_entire L.differentiable_charDelta ⟨_, hne.1⟩ lam,
      eventually_ne_zero_of_entire Ltilde.differentiable_charDelta ⟨_, hne.2⟩ lam] with z hz1 hz2
    exact (hne_both z hz1 hz2).1
  exact tendsto_nhds_unique ((hφ lam).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hφT lam).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_ev.symm)

/-- **Liouville solution-equality engine:** if `M = M̃` away from zeros and `𝒫₀, 𝒫₁ - 1` tend
to `0` uniformly on expanding zero-free circles `C(0, R n)` for each `x`, then `φ ≡ φ̃`, `φ' ≡ φ̃'`
for all `λ ∈ ℂ`, and `Φ ≡ Φ̃`, `Φ' ≡ Φ̃'` away from zeros. -/
theorem phi_and_weylPhi_eq_of_weylM_eq_of_mapP_tendsto_zero_circles
    {L Ltilde : JumpSturmLiouville} (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b)
    (hM : ∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 → L.weylM lam = Ltilde.weylM lam)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hR_sph : ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
      L.charDelta z ≠ 0 ∧ Ltilde.charDelta z ≠ 0)
    (hP_left : ∀ x ∈ Icc 0 L.b, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
        ‖mapP0Left L Ltilde z x‖ ≤ B n ∧ ‖mapP1Left L Ltilde z x - 1‖ ≤ B n)
    (hP_right : ∀ x ∈ Icc L.b L.T, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
        ‖mapP0Right L Ltilde z x‖ ≤ B n ∧ ‖mapP1Right L Ltilde z x - 1‖ ≤ B n) :
    (∀ lam, ∀ x ∈ Icc 0 L.b,
      L.phiLeft lam x = Ltilde.phiLeft lam x ∧ L.phiDerivLeft lam x = Ltilde.phiDerivLeft lam x) ∧
    (∀ lam, ∀ x ∈ Icc L.b L.T,
      L.phiRight lam x = Ltilde.phiRight lam x ∧
        L.phiDerivRight lam x = Ltilde.phiDerivRight lam x) ∧
    (∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 → ∀ x ∈ Icc 0 L.b,
      L.weylPhiLeft lam x = Ltilde.weylPhiLeft lam x ∧
        L.weylPhiDerivLeft lam x = Ltilde.weylPhiDerivLeft lam x) ∧
    (∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 → ∀ x ∈ Icc L.b L.T,
      L.weylPhiRight lam x = Ltilde.weylPhiRight lam x ∧
        L.weylPhiDerivRight lam x = Ltilde.weylPhiDerivRight lam x) := by
  have hL : ∀ x ∈ Icc 0 L.b, (∀ lam, L.phiLeft lam x = Ltilde.phiLeft lam x) ∧
      (∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 →
        L.weylPhiLeft lam x = Ltilde.weylPhiLeft lam x) := fun x hx ↦
    sol_eq_of_mapP_circles hR hR_sph hM (L.differentiable_phiLeft hx)
      (Ltilde.differentiable_phiLeft (hb ▸ hx)) (differentiable_entireP0Left L Ltilde hx (hb ▸ hx))
      (differentiable_entireP1Left L Ltilde hx (hb ▸ hx))
      (fun _ ↦ mapP0Left_eq_entireP0Left_of_weylM_eq hx (hb ▸ hx))
      (fun _ ↦ mapP1Left_eq_entireP1Left_of_weylM_eq hx (hb ▸ hx))
      (fun z h0 h1 ↦ by rw [phiLeft_eq_mapP L Ltilde z (hb ▸ hx), h0, h1]; ring)
      (fun z h0 h1 ↦ by rw [weylPhiLeft_eq_mapP L Ltilde z (hb ▸ hx), h0, h1]; ring)
      (hP_left x hx)
  have hR' : ∀ x ∈ Icc L.b L.T, (∀ lam, L.phiRight lam x = Ltilde.phiRight lam x) ∧
      (∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 →
        L.weylPhiRight lam x = Ltilde.weylPhiRight lam x) := fun x hx ↦
    sol_eq_of_mapP_circles hR hR_sph hM (L.differentiable_phiRight hx)
      (Ltilde.differentiable_phiRight (hb ▸ hT ▸ hx))
      (differentiable_entireP0Right L Ltilde hx (hb ▸ hT ▸ hx))
      (differentiable_entireP1Right L Ltilde hx (hb ▸ hT ▸ hx))
      (fun _ ↦ mapP0Right_eq_entireP0Right_of_weylM_eq hx (hb ▸ hT ▸ hx))
      (fun _ ↦ mapP1Right_eq_entireP1Right_of_weylM_eq hx (hb ▸ hT ▸ hx))
      (fun z h0 h1 ↦ by rw [phiRight_eq_mapP L Ltilde z (hb ▸ hT ▸ hx), h0, h1]; ring)
      (fun z h0 h1 ↦ by rw [weylPhiRight_eq_mapP L Ltilde z (hb ▸ hT ▸ hx), h0, h1]; ring)
      (hP_right x hx)
  refine ⟨fun lam x hx ↦ ⟨(hL x hx).1 lam,
      deriv_eq_of_eqOn_Icc L.hb_pos (L.phi_isJumpODESol lam).1.2.2.1
        (fun y hy ↦ by rw [hb]; exact (Ltilde.phi_isJumpODESol lam).1.2.2.1 y (hb ▸ hy))
        (fun y hy ↦ (hL y hy).1 lam) x hx⟩,
    fun lam x hx ↦ ⟨(hR' x hx).1 lam,
      deriv_eq_of_eqOn_Icc L.hb_lt (L.phi_isJumpODESol lam).2.1.2.2.1
        (fun y hy ↦ by rw [hb, hT]; exact (Ltilde.phi_isJumpODESol lam).2.1.2.2.1 y (hb ▸ hT ▸ hy))
        (fun y hy ↦ (hR' y hy).1 lam) x hx⟩,
    fun lam h1 h2 x hx ↦ ⟨(hL x hx).2 lam h1 h2,
      deriv_eq_of_eqOn_Icc L.hb_pos (L.weylPhi_isJumpODESol lam).1.2.2.1
        (fun y hy ↦ by rw [hb]; exact (Ltilde.weylPhi_isJumpODESol lam).1.2.2.1 y (hb ▸ hy))
        (fun y hy ↦ (hL y hy).2 lam h1 h2) x hx⟩,
    fun lam h1 h2 x hx ↦ ⟨(hR' x hx).2 lam h1 h2,
      deriv_eq_of_eqOn_Icc L.hb_lt (L.weylPhi_isJumpODESol lam).2.1.2.2.1
        (fun y hy ↦ by
          rw [hb, hT]; exact (Ltilde.weylPhi_isJumpODESol lam).2.1.2.2.1 y (hb ▸ hT ▸ hy))
        (fun y hy ↦ (hR' y hy).2 lam h1 h2) x hx⟩⟩

/-- **Operator recovery from coincident canonical solutions `φ = φ̃` and `Φ = Φ̃`.** -/
theorem operator_eq_of_phi_and_weylPhi_eq {L Ltilde : JumpSturmLiouville}
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b)
    (ha₁ : L.a₁ = Ltilde.a₁) (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    {lam : ℂ} (hΔ : L.charDelta lam ≠ 0) (hΔtilde : Ltilde.charDelta lam ≠ 0)
    (hphiL : ∀ x ∈ Icc 0 L.b,
      L.phiLeft lam x = Ltilde.phiLeft lam x ∧ L.phiDerivLeft lam x = Ltilde.phiDerivLeft lam x)
    (hphiR : ∀ x ∈ Icc L.b L.T,
      L.phiRight lam x = Ltilde.phiRight lam x ∧
        L.phiDerivRight lam x = Ltilde.phiDerivRight lam x)
    (hPhiL : ∀ x ∈ Icc 0 L.b,
      L.weylPhiLeft lam x = Ltilde.weylPhiLeft lam x ∧
        L.weylPhiDerivLeft lam x = Ltilde.weylPhiDerivLeft lam x)
    (hPhiR : ∀ x ∈ Icc L.b L.T,
      L.weylPhiRight lam x = Ltilde.weylPhiRight lam x ∧
        L.weylPhiDerivRight lam x = Ltilde.weylPhiDerivRight lam x) :
    L.h = Ltilde.h ∧ L.d₂ = Ltilde.d₂ ∧ L.H = Ltilde.H ∧
      L.q =ᵐ[volume.restrict (Ioo 0 L.b)] Ltilde.q ∧
      L.q =ᵐ[volume.restrict (Ioo L.b L.T)] Ltilde.q ∧
      L.q =ᵐ[volume.restrict (Ioo 0 L.T)] Ltilde.q := by
  have hh : L.h = Ltilde.h := by
    simpa only [JumpSturmLiouville.phiDerivLeft_zero] using
      (hphiL 0 (left_mem_Icc.mpr L.hb_pos.le)).2
  have hd₂ : L.d₂ = Ltilde.d₂ := by
    have hbL : L.b ∈ Icc 0 L.b := right_mem_Icc.mpr L.hb_pos.le
    have hbR : L.b ∈ Icc L.b L.T := left_mem_Icc.mpr L.hb_lt.le
    by_cases hphib : L.phiLeft lam L.b = 0
    · have hw := L.wronskian_phi_weylPhi_left lam hbL
      simp only [wronskian_apply, hphib, zero_mul, zero_sub] at hw
      have hPhib_ne : L.weylPhiLeft lam L.b ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, neg_zero] at hw; exact zero_ne_one hw
      have hj1 := (L.weylPhi_isJumpODESol lam).2.2.2
      have hj2 := (Ltilde.weylPhi_isJumpODESol lam).2.2.2; rw [← hb, ← hd₁] at hj2
      exact mul_right_cancel₀ hPhib_ne (by
        linear_combination (hPhiR L.b hbR).2 - hj1 + hj2 -
          Ltilde.d₂ * (hPhiL L.b hbL).1 - (hPhiL L.b hbL).2 / L.d₁)
    · have hj1 := L.phiDerivRight_b lam; have hj2 := Ltilde.phiDerivRight_b lam
      rw [← hb, ← hd₁] at hj2
      exact mul_right_cancel₀ hphib (by
        linear_combination (hphiR L.b hbR).2 - hj1 + hj2 -
          Ltilde.d₂ * (hphiL L.b hbL).1 - (hphiL L.b hbL).2 / L.d₁)
  have hH : L.H = Ltilde.H := by
    have hTR : L.T ∈ Icc L.b L.T := right_mem_Icc.mpr L.hb_lt.le
    have hPhiT_ne : L.weylPhiRight lam L.T ≠ 0 := by
      rw [((L.weylPhi_eq_psi_div hΔ).2 L.T hTR).1, L.psiRight_T lam]
      exact div_ne_zero one_ne_zero hΔ
    have hV1 := L.boundaryV_weylPhi hΔ; have hV2 := Ltilde.boundaryV_weylPhi hΔtilde
    simp only [JumpSturmLiouville.boundaryV_apply] at hV1 hV2; rw [← hT] at hV2
    exact mul_right_cancel₀ hPhiT_ne (by
      linear_combination hV1 - hV2 - (hPhiR L.T hTR).2 - Ltilde.H * (hPhiR L.T hTR).1)
  have htr : ∀ {c d : ℝ} {a : ℂ} {u u' v v' : ℝ → ℂ}, c ≤ d →
      IsIntervalODESol L.q a lam c d u u' → IsIntervalODESol Ltilde.q a lam c d v v' →
      (∀ x ∈ Icc c d, u x = v x ∧ u' x = v' x) → IsIntervalODESol Ltilde.q a lam c d u u' := by
    intro c d a u u' v v' hcd hu hv heq
    refine ⟨hu.1, hu.2.1, hu.2.2.1, fun x hx ↦ ?_⟩
    rw [(heq x hx).2, (heq c (left_mem_Icc.mpr hcd)).2, hv.2.2.2 x hx]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hx.1] at ht; rw [(heq t ⟨ht.1, ht.2.trans hx.2⟩).1]
  have hqL : L.q =ᵐ[volume.restrict (Ioo 0 L.b)] Ltilde.q :=
    ae_eq_potential_of_two_sols L.hb_pos L.hq_int_left (hb ▸ Ltilde.hq_int_left)
      (L.phi_isJumpODESol lam).1 (htr L.hb_pos.le (L.phi_isJumpODESol lam).1
        (by rw [hb, ha₁]; exact (Ltilde.phi_isJumpODESol lam).1) hphiL)
      (L.weylPhi_isJumpODESol lam).1 (htr L.hb_pos.le (L.weylPhi_isJumpODESol lam).1
        (by rw [hb, ha₁]; exact (Ltilde.weylPhi_isJumpODESol lam).1) hPhiL)
      (fun x hx ↦ L.wronskian_phi_weylPhi_left lam hx)
  have hqR : L.q =ᵐ[volume.restrict (Ioo L.b L.T)] Ltilde.q :=
    ae_eq_potential_of_two_sols L.hb_lt L.hq_int_right (hb ▸ hT ▸ Ltilde.hq_int_right)
      (L.phi_isJumpODESol lam).2.1 (htr L.hb_lt.le (L.phi_isJumpODESol lam).2.1
        (by rw [hb, hT, ha₂]; exact (Ltilde.phi_isJumpODESol lam).2.1) hphiR)
      (L.weylPhi_isJumpODESol lam).2.1 (htr L.hb_lt.le (L.weylPhi_isJumpODESol lam).2.1
        (by rw [hb, hT, ha₂]; exact (Ltilde.weylPhi_isJumpODESol lam).2.1) hPhiR)
      (fun x hx ↦ L.wronskian_phi_weylPhi_right lam hx)
  have hq_all : L.q =ᵐ[volume.restrict (Ioo 0 L.T)] Ltilde.q := by
    change ∀ᵐ x ∂volume.restrict (Ioo 0 L.b), L.q x = Ltilde.q x at hqL
    change ∀ᵐ x ∂volume.restrict (Ioo L.b L.T), L.q x = Ltilde.q x at hqR
    change ∀ᵐ x ∂volume.restrict (Ioo 0 L.T), L.q x = Ltilde.q x
    rw [ae_restrict_iff' measurableSet_Ioo] at hqL hqR ⊢
    have hsing : ∀ᵐ x : ℝ, x ≠ L.b := by rw [ae_iff]; simp
    filter_upwards [hqL, hqR, hsing] with x hxL hxR hxb hx_mem
    rcases lt_or_gt_of_ne hxb with hlt | hgt
    · exact hxL ⟨hx_mem.1, hlt⟩
    · exact hxR ⟨hgt, hx_mem.2⟩
  exact ⟨hh, hd₂, hH, hqL, hqR, hq_all⟩

/-- **Full Liouville uniqueness engine (Theorem 3.1):** recovers `h, d₂, H` and `q` a.e. on
`(0, T)` from `M = M̃` and circle decay of `𝒫₀, 𝒫₁ - 1` on expanding zero-free circles. -/
theorem operator_eq_of_weylM_eq_of_mapP_tendsto_zero_circles
    {L Ltilde : JumpSturmLiouville} (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b)
    (ha₁ : L.a₁ = Ltilde.a₁) (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hM : ∀ lam, L.charDelta lam ≠ 0 → Ltilde.charDelta lam ≠ 0 → L.weylM lam = Ltilde.weylM lam)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hR_sph : ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
      L.charDelta z ≠ 0 ∧ Ltilde.charDelta z ≠ 0)
    (hP_left : ∀ x ∈ Icc 0 L.b, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
        ‖mapP0Left L Ltilde z x‖ ≤ B n ∧ ‖mapP1Left L Ltilde z x - 1‖ ≤ B n)
    (hP_right : ∀ x ∈ Icc L.b L.T, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Metric.sphere (0 : ℂ) (R n),
        ‖mapP0Right L Ltilde z x‖ ≤ B n ∧ ‖mapP1Right L Ltilde z x - 1‖ ≤ B n) :
    L.h = Ltilde.h ∧ L.d₂ = Ltilde.d₂ ∧ L.H = Ltilde.H ∧
      L.q =ᵐ[volume.restrict (Ioo 0 L.b)] Ltilde.q ∧
      L.q =ᵐ[volume.restrict (Ioo L.b L.T)] Ltilde.q ∧
      L.q =ᵐ[volume.restrict (Ioo 0 L.T)] Ltilde.q := by
  obtain ⟨hphiL, hphiR, hPhiL, hPhiR⟩ :=
    phi_and_weylPhi_eq_of_weylM_eq_of_mapP_tendsto_zero_circles hT hb hM hR hR_sph hP_left hP_right
  obtain ⟨n, hn⟩ := (hR.eventually (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨hΔ, hΔtilde⟩ :=
    hR_sph n ((R n : ℂ)) (by simp [Complex.norm_real, Real.norm_of_nonneg hn.le])
  exact operator_eq_of_phi_and_weylPhi_eq hT hb ha₁ ha₂ hd₁ hΔ hΔtilde
    (hphiL _) (hphiR _) (hPhiL _ hΔ hΔtilde) (hPhiR _ hΔ hΔtilde)

/-! ### Part 5: Entire Green Kernel Extension and Circle-Contour Identities (Theorem 3.2, (3.6)) -/

/-- Simple-pole Weyl residue `M_z = Δ₀(z) / Δ'(z)`. -/
@[expose] def weylRes (L : JumpSturmLiouville) (z : ℂ) : ℂ :=
  L.charDeltaZero z / deriv L.charDelta z

@[simp, grind =] theorem weylRes_apply (L : JumpSturmLiouville) (z : ℂ) :
    weylRes L z = L.charDeltaZero z / deriv L.charDelta z := rfl

/-- Entire holomorphic extension of `D(x, λ, μ) = ⟨φ(x, λ), φ(x, μ)⟩ / (λ - μ)` on `[0, b]`. -/
def greenKernelDEvalLeft (L : JumpSturmLiouville) (lam mu : ℂ) (x : ℝ) : ℂ :=
  dslope (fun z ↦ wronskian (L.phiLeft z) (L.phiDerivLeft z)
    (L.phiLeft mu) (L.phiDerivLeft mu) x) mu lam

/-- Entire holomorphic extension of `D(x, λ, μ) = ⟨φ(x, λ), φ(x, μ)⟩ / (λ - μ)` on `[b, T]`. -/
def greenKernelDEvalRight (L : JumpSturmLiouville) (lam mu : ℂ) (x : ℝ) : ℂ :=
  dslope (fun z ↦ wronskian (L.phiRight z) (L.phiDerivRight z)
    (L.phiRight mu) (L.phiDerivRight mu) x) mu lam

theorem sub_mul_greenKernelDEvalLeft (L : JumpSturmLiouville) (lam mu : ℂ) (x : ℝ) :
    (lam - mu) * greenKernelDEvalLeft L lam mu x =
      wronskian (L.phiLeft lam) (L.phiDerivLeft lam) (L.phiLeft mu) (L.phiDerivLeft mu) x := by
  have h := sub_smul_dslope (fun z ↦ wronskian (L.phiLeft z) (L.phiDerivLeft z)
    (L.phiLeft mu) (L.phiDerivLeft mu) x) mu lam
  rw [wronskian_self, sub_zero, smul_eq_mul] at h; exact h

theorem sub_mul_greenKernelDEvalRight (L : JumpSturmLiouville) (lam mu : ℂ) (x : ℝ) :
    (lam - mu) * greenKernelDEvalRight L lam mu x =
      wronskian (L.phiRight lam) (L.phiDerivRight lam) (L.phiRight mu) (L.phiDerivRight mu) x := by
  have h := sub_smul_dslope (fun z ↦ wronskian (L.phiRight z) (L.phiDerivRight z)
    (L.phiRight mu) (L.phiDerivRight mu) x) mu lam
  rw [wronskian_self, sub_zero, smul_eq_mul] at h; exact h

theorem greenKernelDEvalLeft_eq_greenKernelDLeft (L : JumpSturmLiouville) {lam mu : ℂ}
    (hne : lam ≠ mu) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    greenKernelDEvalLeft L lam mu x = L.greenKernelDLeft lam mu x :=
  mul_left_cancel₀ (sub_ne_zero.mpr hne)
    ((sub_mul_greenKernelDEvalLeft L lam mu x).trans (L.sub_mul_greenKernelDLeft lam mu hx).symm)

theorem greenKernelDEvalRight_eq_greenKernelDRight (L : JumpSturmLiouville) {lam mu : ℂ}
    (hne : lam ≠ mu) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    greenKernelDEvalRight L lam mu x = L.greenKernelDRight lam mu x :=
  mul_left_cancel₀ (sub_ne_zero.mpr hne)
    ((sub_mul_greenKernelDEvalRight L lam mu x).trans (L.sub_mul_greenKernelDRight lam mu hx).symm)

theorem greenKernelDEvalLeft_symm (L : JumpSturmLiouville) (lam mu : ℂ) (x : ℝ) :
    greenKernelDEvalLeft L lam mu x = greenKernelDEvalLeft L mu lam x := by
  by_cases h : lam = mu
  · rw [h]
  · refine mul_left_cancel₀ (sub_ne_zero.mpr h) ?_
    rw [sub_mul_greenKernelDEvalLeft, show lam - mu = -(mu - lam) by ring, neg_mul,
      sub_mul_greenKernelDEvalLeft, wronskian_comm]

theorem greenKernelDEvalRight_symm (L : JumpSturmLiouville) (lam mu : ℂ) (x : ℝ) :
    greenKernelDEvalRight L lam mu x = greenKernelDEvalRight L mu lam x := by
  by_cases h : lam = mu
  · rw [h]
  · refine mul_left_cancel₀ (sub_ne_zero.mpr h) ?_
    rw [sub_mul_greenKernelDEvalRight, show lam - mu = -(mu - lam) by ring, neg_mul,
      sub_mul_greenKernelDEvalRight, wronskian_comm]

theorem differentiable_greenKernelDEvalLeft_fst (L : JumpSturmLiouville) (mu : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 L.b) : Differentiable ℂ (fun lam ↦ greenKernelDEvalLeft L lam mu x) := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_dslope (univ_mem : Set.univ ∈ 𝓝 mu)).mpr ?_
  rw [differentiableOn_univ]
  exact ((L.differentiable_phiLeft hx).mul_const _).sub
    ((L.differentiable_phiDerivLeft hx).mul_const _)

theorem differentiable_greenKernelDEvalLeft_snd (L : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 L.b) : Differentiable ℂ (fun mu ↦ greenKernelDEvalLeft L lam mu x) := by
  have heq : (fun mu ↦ greenKernelDEvalLeft L lam mu x) =
      fun mu ↦ greenKernelDEvalLeft L mu lam x := by
        ext mu; exact greenKernelDEvalLeft_symm L lam mu x
  rw [heq]; exact differentiable_greenKernelDEvalLeft_fst L lam hx

theorem differentiable_greenKernelDEvalRight_fst (L : JumpSturmLiouville) (mu : ℂ) {x : ℝ}
    (hx : x ∈ Icc L.b L.T) : Differentiable ℂ (fun lam ↦ greenKernelDEvalRight L lam mu x) := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_dslope (univ_mem : Set.univ ∈ 𝓝 mu)).mpr ?_
  rw [differentiableOn_univ]
  exact ((L.differentiable_phiRight hx).mul_const _).sub
    ((L.differentiable_phiDerivRight hx).mul_const _)

theorem differentiable_greenKernelDEvalRight_snd (L : JumpSturmLiouville) (lam : ℂ) {x : ℝ}
    (hx : x ∈ Icc L.b L.T) : Differentiable ℂ (fun mu ↦ greenKernelDEvalRight L lam mu x) := by
  have heq : (fun mu ↦ greenKernelDEvalRight L lam mu x) =
      fun mu ↦ greenKernelDEvalRight L mu lam x := by
    ext mu; exact greenKernelDEvalRight_symm L lam mu x
  rw [heq]; exact differentiable_greenKernelDEvalRight_fst L lam hx

private lemma circleIntegral_inv_two_pi_I_mul_div_simple {N D : ℂ → ℂ}
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, D z ≠ 0) (S : Finset ℂ)
    (hS : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | D z = 0})
    (hsimple : ∀ z₀ ∈ S, deriv D z₀ ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ μ in C(0, R), N μ / D μ) =
      ∑ z₀ ∈ S, N z₀ / deriv D z₀ := by
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [circleIntegral_div_entire_eq_sum_simple_residues hN hD hR hsph S hS hsimple,
    ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

private lemma norm_inv_two_pi_I_mul_circleIntegral_le {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 ≤ R) (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, R), f z)‖ ≤ R * C := by
  rw [norm_mul, norm_inv]
  have hpi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by simp
  rw [hpi_norm]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R), f z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * C) :=
        mul_le_mul_of_nonneg_left (circleIntegral.norm_integral_le_of_norm_le_const hR hbound)
          (inv_nonneg.mpr h2pi.le)
    _ = R * C := by field_simp [h2pi.ne']

/-- Quantitative remainder estimate for the `φ` circle-contour integral in Theorem 3.2. -/
theorem norm_circleIntegral_phi_rem_le {R ε₁ ε₀ : ℝ} {lam a b : ℂ} {p1 p0 : ℂ → ℂ}
    (hR : 0 < R) (hlam : lam ∈ Metric.ball (0 : ℂ) R)
    (hP : ∀ μ ∈ Metric.sphere (0 : ℂ) R, ‖p1 μ - 1‖ ≤ ε₁ ∧ ‖p0 μ‖ ≤ ε₀) :
    ‖-(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ μ in C(0, R), (a * (p1 μ - 1) + b * p0 μ) / (μ - lam)‖ ≤
      (R / (R - ‖lam‖)) * (‖a‖ * ε₁ + ‖b‖ * ε₀) := by
  rw [neg_mul, norm_neg]
  have hden_pos : 0 < R - ‖lam‖ := by rw [Metric.mem_ball, dist_zero_right] at hlam; linarith
  have hle := norm_inv_two_pi_I_mul_circleIntegral_le (C := (‖a‖ * ε₁ + ‖b‖ * ε₀) / (R - ‖lam‖))
    hR.le (fun μ hμ ↦ by
      have hμn : ‖μ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hμ
      have hsub_ge : R - ‖lam‖ ≤ ‖μ - lam‖ := by have := norm_sub_norm_le μ lam; linarith
      have hε₁ : 0 ≤ ε₁ := (norm_nonneg _).trans (hP μ hμ).1
      have hε₀ : 0 ≤ ε₀ := (norm_nonneg _).trans (hP μ hμ).2
      rw [norm_div]; refine div_le_div₀ (by positivity) ?_ hden_pos hsub_ge
      calc ‖a * (p1 μ - 1) + b * p0 μ‖ ≤ ‖a * (p1 μ - 1)‖ + ‖b * p0 μ‖ := norm_add_le _ _
        _ = ‖a‖ * ‖p1 μ - 1‖ + ‖b‖ * ‖p0 μ‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖a‖ * ε₁ + ‖b‖ * ε₀ := add_le_add
              (mul_le_mul_of_nonneg_left (hP μ hμ).1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hP μ hμ).2 (norm_nonneg _)))
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * _‖
      ≤ R * ((‖a‖ * ε₁ + ‖b‖ * ε₀) / (R - ‖lam‖)) := hle
    _ = (R / (R - ‖lam‖)) * (‖a‖ * ε₁ + ‖b‖ * ε₀) := by ring

/-- Quantitative remainder estimate for the Green-kernel circle-contour integral in Eq. (3.6):
mere uniform boundedness of `𝒫₁, 𝒫₀, 𝒬₁, 𝒬₀` on `C(0, R)` yields an `O(1 / R)` remainder. -/
theorem norm_circleIntegral_greenKernelD_rem_le {R C₁ C₀ D₁ D₀ : ℝ}
    {lam nu a a' b b' : ℂ} {p1 p0 q1 q0 : ℂ → ℂ}
    (hR : 0 < R) (hlam : lam ∈ Metric.ball (0 : ℂ) R) (hnu : nu ∈ Metric.ball (0 : ℂ) R)
    (hPQ : ∀ μ ∈ Metric.sphere (0 : ℂ) R,
      ‖p1 μ‖ ≤ C₁ ∧ ‖p0 μ‖ ≤ C₀ ∧ ‖q1 μ‖ ≤ D₁ ∧ ‖q0 μ‖ ≤ D₀) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ μ in C(0, R),
          (-a * b' * p1 μ - a' * b' * p0 μ + a * b * q1 μ + a' * b * q0 μ) /
            ((lam - μ) * (μ - nu))‖ ≤
      (R / ((R - ‖lam‖) * (R - ‖nu‖))) *
        (‖a‖ * ‖b'‖ * C₁ + ‖a'‖ * ‖b'‖ * C₀ + ‖a‖ * ‖b‖ * D₁ + ‖a'‖ * ‖b‖ * D₀) := by
  have hden1 : 0 < R - ‖lam‖ := by rw [Metric.mem_ball, dist_zero_right] at hlam; linarith
  have hden2 : 0 < R - ‖nu‖ := by rw [Metric.mem_ball, dist_zero_right] at hnu; linarith
  have hden_pos : 0 < (R - ‖lam‖) * (R - ‖nu‖) := mul_pos hden1 hden2
  set M := ‖a‖ * ‖b'‖ * C₁ + ‖a'‖ * ‖b'‖ * C₀ + ‖a‖ * ‖b‖ * D₁ + ‖a'‖ * ‖b‖ * D₀
  have hle := norm_inv_two_pi_I_mul_circleIntegral_le (C := M / ((R - ‖lam‖) * (R - ‖nu‖))) hR.le
    (fun μ hμ ↦ by
      have hμn : ‖μ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hμ
      have h1 : R - ‖lam‖ ≤ ‖lam - μ‖ := by
        rw [norm_sub_rev]; have := norm_sub_norm_le μ lam; linarith
      have h2 : R - ‖nu‖ ≤ ‖μ - nu‖ := by have := norm_sub_norm_le μ nu; linarith
      have hsub_ge : (R - ‖lam‖) * (R - ‖nu‖) ≤ ‖(lam - μ) * (μ - nu)‖ := by
        rw [norm_mul]; exact mul_le_mul h1 h2 hden2.le (hden1.le.trans h1)
      have hb := hPQ μ hμ
      have hC1 : 0 ≤ C₁ := (norm_nonneg _).trans hb.1
      have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans hb.2.1
      have hD1 : 0 ≤ D₁ := (norm_nonneg _).trans hb.2.2.1
      have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans hb.2.2.2
      rw [norm_div]; refine div_le_div₀ (by positivity) ?_ hden_pos hsub_ge
      calc ‖-a * b' * p1 μ - a' * b' * p0 μ + a * b * q1 μ + a' * b * q0 μ‖
          ≤ ‖-a * b' * p1 μ - a' * b' * p0 μ + a * b * q1 μ‖ + ‖a' * b * q0 μ‖ := norm_add_le _ _
        _ ≤ ‖-a * b' * p1 μ - a' * b' * p0 μ‖ + ‖a * b * q1 μ‖ + ‖a' * b * q0 μ‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖-a * b' * p1 μ‖ + ‖a' * b' * p0 μ‖ + ‖a * b * q1 μ‖ + ‖a' * b * q0 μ‖ :=
              add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
        _ = ‖a‖ * ‖b'‖ * ‖p1 μ‖ + ‖a'‖ * ‖b'‖ * ‖p0 μ‖ +
              ‖a‖ * ‖b‖ * ‖q1 μ‖ + ‖a'‖ * ‖b‖ * ‖q0 μ‖ := by simp only [neg_mul, norm_neg, norm_mul]
        _ ≤ M := by dsimp only [M]; gcongr; exacts [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2])
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * _‖ ≤ R * (M / ((R - ‖lam‖) * (R - ‖nu‖))) := hle
    _ = (R / ((R - ‖lam‖) * (R - ‖nu‖))) * M := by ring

private lemma spectralMapping_phi_circle_core (L Ltilde : JumpSturmLiouville) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0)
    (hsphtilde : ∀ z ∈ Metric.sphere (0 : ℂ) R, Ltilde.charDelta z ≠ 0)
    (S Stilde : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0})
    (hStilde : (Stilde : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | Ltilde.charDelta z = 0})
    (hsimple : ∀ z ∈ S, deriv L.charDelta z ≠ 0)
    (hsimpletilde : ∀ w ∈ Stilde, deriv Ltilde.charDelta w ≠ 0)
    {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) R)
    (φ sS Φ φT φT' sST sST' ΦT ΦT' DT : ℂ → ℂ)
    (hφ : Differentiable ℂ φ) (hsS : Differentiable ℂ sS)
    (hφT : Differentiable ℂ φT) (hφT' : Differentiable ℂ φT')
    (hsST : Differentiable ℂ sST) (hsST' : Differentiable ℂ sST') (hDT : Differentiable ℂ DT)
    (hΦ : ∀ μ, Φ μ = sS μ + L.weylM μ * φ μ)
    (hΦT : ∀ μ, ΦT μ = sST μ + Ltilde.weylM μ * φT μ)
    (hΦT' : ∀ μ, ΦT' μ = sST' μ + Ltilde.weylM μ * φT' μ)
    (hDT_eq : ∀ μ, (lam - μ) * DT μ = φT lam * φT' μ - φT' lam * φT μ)
    (hWS : φT lam * sST' lam - φT' lam * sST lam = 1) :
    φT lam - φ lam -
      (∑ z ∈ S, weylRes L z * DT z * φ z - ∑ w ∈ Stilde, weylRes Ltilde w * DT w * φ w) =
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ μ in C(0, R),
        (φT lam * (φ μ * ΦT' μ - Φ μ * φT' μ - 1) +
          φT' lam * (Φ μ * φT μ - φ μ * ΦT μ)) / (μ - lam) := by
  let H : ℂ → ℂ := fun μ ↦ φ μ * (φT lam * sST' μ - φT' lam * sST μ) - φT lam -
      sS μ * (φT lam * φT' μ - φT' lam * φT μ)
  let N₁ : ℂ → ℂ := fun μ ↦ L.charDeltaZero μ * DT μ * φ μ
  let N₂ : ℂ → ℂ := fun μ ↦ Ltilde.charDeltaZero μ * DT μ * φ μ
  have hH_diff : Differentiable ℂ H :=
    (hφ.mul (((differentiable_const _).mul hsST').sub ((differentiable_const _).mul hsST))).sub
      (differentiable_const _) |>.sub
      (hsS.mul (((differentiable_const _).mul hφT').sub ((differentiable_const _).mul hφT)))
  have hN₁_diff : Differentiable ℂ N₁ := (L.differentiable_charDeltaZero.mul hDT).mul hφ
  have hN₂_diff : Differentiable ℂ N₂ := (Ltilde.differentiable_charDeltaZero.mul hDT).mul hφ
  have hne_sph : ∀ μ ∈ Metric.sphere (0 : ℂ) R, μ - lam ≠ 0 := fun μ hμ h0 ↦ by
    rw [sub_eq_zero.mp h0, Metric.mem_sphere] at hμ; rw [Metric.mem_ball] at hlam; linarith
  have hcongr : EqOn
      (fun μ ↦ (φT lam * (φ μ * ΦT' μ - Φ μ * φT' μ - 1) +
        φT' lam * (Φ μ * φT μ - φ μ * ΦT μ)) / (μ - lam))
      (fun μ ↦ H μ / (μ - lam) + (N₁ μ / L.charDelta μ - N₂ μ / Ltilde.charDelta μ))
      (Metric.sphere (0 : ℂ) R) := by
    intro μ hμ; dsimp only
    have hnum : φT lam * (φ μ * ΦT' μ - Φ μ * φT' μ - 1) +
          φT' lam * (Φ μ * φT μ - φ μ * ΦT μ) =
        H μ + (L.weylM μ - Ltilde.weylM μ) * ((μ - lam) * DT μ) * φ μ := by
      have hD' : φT lam * φT' μ - φT' lam * φT μ = -(μ - lam) * DT μ := by rw [← hDT_eq μ]; ring
      dsimp only [H]; rw [hΦ μ, hΦT μ, hΦT' μ]
      linear_combination (Ltilde.weylM μ - L.weylM μ) * φ μ * hD'
    rw [hnum, add_div]; congr 1
    dsimp only [N₁, N₂]; rw [JumpSturmLiouville.weylM_def, JumpSturmLiouville.weylM_def]
    field_simp [hne_sph μ hμ, hsph μ hμ, hsphtilde μ hμ]
  have hint_H : CircleIntegrable (fun μ ↦ H μ / (μ - lam)) 0 R :=
    (hH_diff.continuous.continuousOn.div
      (continuous_id.sub continuous_const).continuousOn hne_sph).circleIntegrable hR.le
  have hint_N₁ : CircleIntegrable (fun μ ↦ N₁ μ / L.charDelta μ) 0 R :=
    (hN₁_diff.continuous.continuousOn.div L.differentiable_charDelta.continuous.continuousOn
      hsph).circleIntegrable hR.le
  have hint_N₂ : CircleIntegrable (fun μ ↦ N₂ μ / Ltilde.charDelta μ) 0 R :=
    (hN₂_diff.continuous.continuousOn.div Ltilde.differentiable_charDelta.continuous.continuousOn
      hsphtilde).circleIntegrable hR.le
  have hI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ μ in C(0, R), (φT lam * (φ μ * ΦT' μ - Φ μ * φT' μ - 1) +
        φT' lam * (Φ μ * φT μ - φ μ * ΦT μ)) / (μ - lam)) =
      (φ lam - φT lam) +
        (∑ z ∈ S, weylRes L z * DT z * φ z - ∑ w ∈ Stilde, weylRes Ltilde w * DT w * φ w) := by
    rw [circleIntegral.integral_congr hR.le hcongr,
      circleIntegral.integral_add hint_H
        (show CircleIntegrable (fun μ ↦ N₁ μ / L.charDelta μ - N₂ μ / Ltilde.charDelta μ) 0 R
          from hint_N₁.sub hint_N₂),
      circleIntegral.integral_sub hint_N₁ hint_N₂, mul_add, mul_sub,
      cauchyIntegral_div_sub_circle hH_diff.differentiableOn hlam,
      circleIntegral_inv_two_pi_I_mul_div_simple hN₁_diff L.differentiable_charDelta hR hsph
        S hS hsimple,
      circleIntegral_inv_two_pi_I_mul_div_simple hN₂_diff Ltilde.differentiable_charDelta hR
        hsphtilde Stilde hStilde hsimpletilde]
    have hH_lam : H lam = φ lam - φT lam := by dsimp only [H]; rw [hWS]; ring
    rw [hH_lam]; congr 1; congr 1
    · exact Finset.sum_congr rfl fun z _ ↦ by dsimp only [N₁]; simp only [weylRes_apply]; ring
    · exact Finset.sum_congr rfl fun w _ ↦ by dsimp only [N₂]; simp only [weylRes_apply]; ring
  rw [neg_mul, hI]; ring

private lemma spectralMapping_greenKernelD_circle_core (L Ltilde : JumpSturmLiouville)
    {R : ℝ} (hR : 0 < R) (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0)
    (hsphtilde : ∀ z ∈ Metric.sphere (0 : ℂ) R, Ltilde.charDelta z ≠ 0)
    (S Stilde : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0})
    (hStilde : (Stilde : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | Ltilde.charDelta z = 0})
    (hsimple : ∀ z ∈ S, deriv L.charDelta z ≠ 0)
    (hsimpletilde : ∀ w ∈ Stilde, deriv Ltilde.charDelta w ≠ 0)
    {lam nu : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) R) (hnu : nu ∈ Metric.ball (0 : ℂ) R)
    (φ φ' sS sS' Φ Φ' φT φT' sST sST' ΦT ΦT' D DT : ℂ → ℂ)
    (hsS : Differentiable ℂ sS) (hsS' : Differentiable ℂ sS')
    (hsST : Differentiable ℂ sST) (hsST' : Differentiable ℂ sST')
    (hD : Differentiable ℂ D) (hDT : Differentiable ℂ DT)
    (hΦ : ∀ μ, Φ μ = sS μ + L.weylM μ * φ μ) (hΦ' : ∀ μ, Φ' μ = sS' μ + L.weylM μ * φ' μ)
    (hΦT : ∀ μ, ΦT μ = sST μ + Ltilde.weylM μ * φT μ)
    (hΦT' : ∀ μ, ΦT' μ = sST' μ + Ltilde.weylM μ * φT' μ)
    (hDT_eq : ∀ μ, (lam - μ) * DT μ = φT lam * φT' μ - φT' lam * φT μ)
    (hD_eq : ∀ μ, (μ - nu) * D μ = φ μ * φ' nu - φ' μ * φ nu)
    (hWS_L : φ nu * sS' nu - φ' nu * sS nu = 1)
    (hWS_T : φT lam * sST' lam - φT' lam * sST lam = 1) :
    D lam - DT nu +
      (∑ z ∈ S, weylRes L z * DT z * D z - ∑ w ∈ Stilde, weylRes Ltilde w * DT w * D w) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ μ in C(0, R),
        (-φT lam * φ' nu * (φ μ * ΦT' μ - Φ μ * φT' μ) -
          φT' lam * φ' nu * (Φ μ * φT μ - φ μ * ΦT μ) +
          φT lam * φ nu * (φ' μ * ΦT' μ - Φ' μ * φT' μ) +
          φT' lam * φ nu * (Φ' μ * φT μ - φ' μ * ΦT μ)) /
        ((lam - μ) * (μ - nu)) := by
  let H₁ : ℂ → ℂ := fun μ ↦ DT μ * (sS μ * φ' nu - sS' μ * φ nu)
  let H₂ : ℂ → ℂ := fun μ ↦ (φT lam * sST' μ - φT' lam * sST μ) * D μ
  let N₁ : ℂ → ℂ := fun μ ↦ L.charDeltaZero μ * DT μ * D μ
  let N₂ : ℂ → ℂ := fun μ ↦ Ltilde.charDeltaZero μ * DT μ * D μ
  have hH₁_diff : Differentiable ℂ H₁ := hDT.mul ((hsS.mul_const _).sub (hsS'.mul_const _))
  have hH₂_diff : Differentiable ℂ H₂ :=
    (((differentiable_const _).mul hsST').sub ((differentiable_const _).mul hsST)).mul hD
  have hN₁_diff : Differentiable ℂ N₁ := (L.differentiable_charDeltaZero.mul hDT).mul hD
  have hN₂_diff : Differentiable ℂ N₂ := (Ltilde.differentiable_charDeltaZero.mul hDT).mul hD
  have hne_lam : ∀ μ ∈ Metric.sphere (0 : ℂ) R, μ - lam ≠ 0 := fun μ hμ h0 ↦ by
    rw [sub_eq_zero.mp h0, Metric.mem_sphere] at hμ; rw [Metric.mem_ball] at hlam; linarith
  have hne_nu : ∀ μ ∈ Metric.sphere (0 : ℂ) R, μ - nu ≠ 0 := fun μ hμ h0 ↦ by
    rw [sub_eq_zero.mp h0, Metric.mem_sphere] at hμ; rw [Metric.mem_ball] at hnu; linarith
  have hcongr : EqOn
      (fun μ ↦ (-φT lam * φ' nu * (φ μ * ΦT' μ - Φ μ * φT' μ) -
          φT' lam * φ' nu * (Φ μ * φT μ - φ μ * ΦT μ) +
          φT lam * φ nu * (φ' μ * ΦT' μ - Φ' μ * φT' μ) +
          φT' lam * φ nu * (Φ' μ * φT μ - φ' μ * ΦT μ)) / ((lam - μ) * (μ - nu)))
      (fun μ ↦ (H₁ μ / (μ - nu) + H₂ μ / (μ - lam)) +
        (N₁ μ / L.charDelta μ - N₂ μ / Ltilde.charDelta μ)) (Metric.sphere (0 : ℂ) R) := by
    intro μ hμ; dsimp only
    have hμl := hne_lam μ hμ; have hlamμ : lam - μ ≠ 0 := fun h ↦ hμl (by linear_combination -h)
    have hring :
        -φT lam * φ' nu * (φ μ * ΦT' μ - Φ μ * φT' μ) -
          φT' lam * φ' nu * (Φ μ * φT μ - φ μ * ΦT μ) +
          φT lam * φ nu * (φ' μ * ΦT' μ - Φ' μ * φT' μ) +
          φT' lam * φ nu * (Φ' μ * φT μ - φ' μ * ΦT μ) =
        (φT lam * φT' μ - φT' lam * φT μ) * (sS μ * φ' nu - sS' μ * φ nu) -
        (φT lam * sST' μ - φT' lam * sST μ) * (φ μ * φ' nu - φ' μ * φ nu) +
        (L.weylM μ - Ltilde.weylM μ) *
          (φT lam * φT' μ - φT' lam * φT μ) * (φ μ * φ' nu - φ' μ * φ nu) := by
      rw [hΦ μ, hΦ' μ, hΦT μ, hΦT' μ]; ring
    rw [hring, ← hDT_eq μ, ← hD_eq μ]
    dsimp only [H₁, H₂, N₁, N₂]; rw [JumpSturmLiouville.weylM_def, JumpSturmLiouville.weylM_def]
    field_simp [hμl, hlamμ, hne_nu μ hμ, hsph μ hμ, hsphtilde μ hμ]; ring
  have hint_H₁ : CircleIntegrable (fun μ ↦ H₁ μ / (μ - nu)) 0 R :=
    (hH₁_diff.continuous.continuousOn.div
      (continuous_id.sub continuous_const).continuousOn hne_nu).circleIntegrable hR.le
  have hint_H₂ : CircleIntegrable (fun μ ↦ H₂ μ / (μ - lam)) 0 R :=
    (hH₂_diff.continuous.continuousOn.div
      (continuous_id.sub continuous_const).continuousOn hne_lam).circleIntegrable hR.le
  have hint_N₁ : CircleIntegrable (fun μ ↦ N₁ μ / L.charDelta μ) 0 R :=
    (hN₁_diff.continuous.continuousOn.div L.differentiable_charDelta.continuous.continuousOn
      hsph).circleIntegrable hR.le
  have hint_N₂ : CircleIntegrable (fun μ ↦ N₂ μ / Ltilde.charDelta μ) 0 R :=
    (hN₂_diff.continuous.continuousOn.div Ltilde.differentiable_charDelta.continuous.continuousOn
      hsphtilde).circleIntegrable hR.le
  rw [circleIntegral.integral_congr hR.le hcongr,
    circleIntegral.integral_add
      (show CircleIntegrable (fun μ ↦ H₁ μ / (μ - nu) + H₂ μ / (μ - lam)) 0 R
        from hint_H₁.add hint_H₂)
      (show CircleIntegrable (fun μ ↦ N₁ μ / L.charDelta μ - N₂ μ / Ltilde.charDelta μ) 0 R
        from hint_N₁.sub hint_N₂),
    circleIntegral.integral_add hint_H₁ hint_H₂, circleIntegral.integral_sub hint_N₁ hint_N₂,
    mul_add, mul_add, mul_sub,
    cauchyIntegral_div_sub_circle hH₁_diff.differentiableOn hnu,
    cauchyIntegral_div_sub_circle hH₂_diff.differentiableOn hlam,
    circleIntegral_inv_two_pi_I_mul_div_simple hN₁_diff L.differentiable_charDelta hR hsph
      S hS hsimple,
    circleIntegral_inv_two_pi_I_mul_div_simple hN₂_diff Ltilde.differentiable_charDelta hR
      hsphtilde Stilde hStilde hsimpletilde]
  have hH₁_nu : H₁ nu = -DT nu := by dsimp only [H₁]; linear_combination -DT nu * hWS_L
  have hH₂_lam : H₂ lam = D lam := by dsimp only [H₂]; rw [hWS_T, one_mul]
  rw [hH₁_nu, hH₂_lam,
    show (∑ z ∈ S, N₁ z / deriv L.charDelta z) = ∑ z ∈ S, weylRes L z * DT z * D z from
      Finset.sum_congr rfl fun z _ ↦ by dsimp only [N₁]; simp only [weylRes_apply]; ring,
    show (∑ w ∈ Stilde, N₂ w / deriv Ltilde.charDelta w) =
        ∑ w ∈ Stilde, weylRes Ltilde w * DT w * D w from
      Finset.sum_congr rfl fun w _ ↦ by dsimp only [N₂]; simp only [weylRes_apply]; ring]; ring

/-- **Finite-radius circle-contour spectral mapping identity for `φ(x, λ)` on `[0, b]`
(Theorem 3.2 unscaled).** Holds for every `lam ∈ Metric.ball 0 R` (including eigenvalues). -/
theorem spectralMapping_phi_circle_left (L Ltilde : JumpSturmLiouville) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0)
    (hsphtilde : ∀ z ∈ Metric.sphere (0 : ℂ) R, Ltilde.charDelta z ≠ 0)
    (S Stilde : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0})
    (hStilde : (Stilde : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | Ltilde.charDelta z = 0})
    (hsimple : ∀ z ∈ S, deriv L.charDelta z ≠ 0)
    (hsimpletilde : ∀ w ∈ Stilde, deriv Ltilde.charDelta w ≠ 0)
    {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) R)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    Ltilde.phiLeft lam x - L.phiLeft lam x -
      (∑ z ∈ S, weylRes L z * greenKernelDEvalLeft Ltilde lam z x * L.phiLeft z x -
       ∑ w ∈ Stilde, weylRes Ltilde w * greenKernelDEvalLeft Ltilde lam w x * L.phiLeft w x) =
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ μ in C(0, R), (Ltilde.phiLeft lam x * (mapP1Left L Ltilde μ x - 1) +
        Ltilde.phiDerivLeft lam x * mapP0Left L Ltilde μ x) / (μ - lam) := by
  simp only [mapP1Left_apply, mapP0Left_apply]
  exact spectralMapping_phi_circle_core L Ltilde hR hsph hsphtilde S Stilde hS hStilde hsimple
    hsimpletilde hlam (fun μ ↦ L.phiLeft μ x) (fun μ ↦ L.solSLeft μ x) (fun μ ↦ L.weylPhiLeft μ x)
    (fun μ ↦ Ltilde.phiLeft μ x) (fun μ ↦ Ltilde.phiDerivLeft μ x) (fun μ ↦ Ltilde.solSLeft μ x)
    (fun μ ↦ Ltilde.solSDerivLeft μ x) (fun μ ↦ Ltilde.weylPhiLeft μ x)
    (fun μ ↦ Ltilde.weylPhiDerivLeft μ x) (fun μ ↦ greenKernelDEvalLeft Ltilde lam μ x)
    (L.differentiable_phiLeft hx) (L.differentiable_solSLeft hx)
    (Ltilde.differentiable_phiLeft hx') (Ltilde.differentiable_phiDerivLeft hx')
    (Ltilde.differentiable_solSLeft hx') (Ltilde.differentiable_solSDerivLeft hx')
    (differentiable_greenKernelDEvalLeft_snd Ltilde lam hx')
    (fun μ ↦ (weylPhiLeft_eq_solS_add_weylM_mul_phi L μ hx).1)
    (fun μ ↦ (weylPhiLeft_eq_solS_add_weylM_mul_phi Ltilde μ hx').1)
    (fun μ ↦ (weylPhiLeft_eq_solS_add_weylM_mul_phi Ltilde μ hx').2)
    (fun μ ↦ sub_mul_greenKernelDEvalLeft Ltilde lam μ x) (Ltilde.wronskian_phi_solS_left lam hx')

/-- **Finite-radius circle-contour spectral mapping identity for `φ(x, λ)` on `[b, T]`
(Theorem 3.2 unscaled).** Holds for every `lam ∈ Metric.ball 0 R` (including eigenvalues). -/
theorem spectralMapping_phi_circle_right (L Ltilde : JumpSturmLiouville) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0)
    (hsphtilde : ∀ z ∈ Metric.sphere (0 : ℂ) R, Ltilde.charDelta z ≠ 0)
    (S Stilde : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0})
    (hStilde : (Stilde : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | Ltilde.charDelta z = 0})
    (hsimple : ∀ z ∈ S, deriv L.charDelta z ≠ 0)
    (hsimpletilde : ∀ w ∈ Stilde, deriv Ltilde.charDelta w ≠ 0)
    {lam : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) R)
    {x : ℝ} (hx : x ∈ Icc L.b L.T) (hx' : x ∈ Icc Ltilde.b Ltilde.T) :
    Ltilde.phiRight lam x - L.phiRight lam x -
      (∑ z ∈ S, weylRes L z * greenKernelDEvalRight Ltilde lam z x * L.phiRight z x -
       ∑ w ∈ Stilde, weylRes Ltilde w * greenKernelDEvalRight Ltilde lam w x * L.phiRight w x) =
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ μ in C(0, R), (Ltilde.phiRight lam x * (mapP1Right L Ltilde μ x - 1) +
        Ltilde.phiDerivRight lam x * mapP0Right L Ltilde μ x) / (μ - lam) := by
  simp only [mapP1Right_apply, mapP0Right_apply]
  exact spectralMapping_phi_circle_core L Ltilde hR hsph hsphtilde S Stilde hS hStilde hsimple
    hsimpletilde hlam (fun μ ↦ L.phiRight μ x) (fun μ ↦ L.solSRight μ x)
    (fun μ ↦ L.weylPhiRight μ x) (fun μ ↦ Ltilde.phiRight μ x) (fun μ ↦ Ltilde.phiDerivRight μ x)
    (fun μ ↦ Ltilde.solSRight μ x) (fun μ ↦ Ltilde.solSDerivRight μ x)
    (fun μ ↦ Ltilde.weylPhiRight μ x) (fun μ ↦ Ltilde.weylPhiDerivRight μ x)
    (fun μ ↦ greenKernelDEvalRight Ltilde lam μ x)
    (L.differentiable_phiRight hx) (L.differentiable_solSRight hx)
    (Ltilde.differentiable_phiRight hx') (Ltilde.differentiable_phiDerivRight hx')
    (Ltilde.differentiable_solSRight hx') (Ltilde.differentiable_solSDerivRight hx')
    (differentiable_greenKernelDEvalRight_snd Ltilde lam hx')
    (fun μ ↦ (weylPhiRight_eq_solS_add_weylM_mul_phi L μ hx).1)
    (fun μ ↦ (weylPhiRight_eq_solS_add_weylM_mul_phi Ltilde μ hx').1)
    (fun μ ↦ (weylPhiRight_eq_solS_add_weylM_mul_phi Ltilde μ hx').2)
    (fun μ ↦ sub_mul_greenKernelDEvalRight Ltilde lam μ x)
    (Ltilde.wronskian_phi_solS_right lam hx')

/-- **Finite-radius circle-contour identity for the Green kernel `D(x, λ, ν)` on `[0, b]`
(Eq. (3.6) unscaled).** Holds for all `lam, nu ∈ Metric.ball 0 R`. -/
theorem spectralMapping_greenKernelD_circle_left (L Ltilde : JumpSturmLiouville)
    {R : ℝ} (hR : 0 < R) (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0)
    (hsphtilde : ∀ z ∈ Metric.sphere (0 : ℂ) R, Ltilde.charDelta z ≠ 0)
    (S Stilde : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0})
    (hStilde : (Stilde : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | Ltilde.charDelta z = 0})
    (hsimple : ∀ z ∈ S, deriv L.charDelta z ≠ 0)
    (hsimpletilde : ∀ w ∈ Stilde, deriv Ltilde.charDelta w ≠ 0)
    {lam nu : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) R) (hnu : nu ∈ Metric.ball (0 : ℂ) R)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    greenKernelDEvalLeft L lam nu x - greenKernelDEvalLeft Ltilde lam nu x +
      (∑ z ∈ S, weylRes L z * greenKernelDEvalLeft Ltilde lam z x *
          greenKernelDEvalLeft L z nu x -
       ∑ w ∈ Stilde, weylRes Ltilde w * greenKernelDEvalLeft Ltilde lam w x *
          greenKernelDEvalLeft L w nu x) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ μ in C(0, R), (-Ltilde.phiLeft lam x * L.phiDerivLeft nu x * mapP1Left L Ltilde μ x -
        Ltilde.phiDerivLeft lam x * L.phiDerivLeft nu x * mapP0Left L Ltilde μ x +
        Ltilde.phiLeft lam x * L.phiLeft nu x * mapQ1Left L Ltilde μ x +
        Ltilde.phiDerivLeft lam x * L.phiLeft nu x * mapQ0Left L Ltilde μ x) /
        ((lam - μ) * (μ - nu)) := by
  simp only [mapP1Left_apply, mapP0Left_apply, mapQ1Left_apply, mapQ0Left_apply]
  exact spectralMapping_greenKernelD_circle_core L Ltilde hR hsph hsphtilde S Stilde hS hStilde
    hsimple hsimpletilde hlam hnu (fun μ ↦ L.phiLeft μ x) (fun μ ↦ L.phiDerivLeft μ x)
    (fun μ ↦ L.solSLeft μ x) (fun μ ↦ L.solSDerivLeft μ x) (fun μ ↦ L.weylPhiLeft μ x)
    (fun μ ↦ L.weylPhiDerivLeft μ x) (fun μ ↦ Ltilde.phiLeft μ x) (fun μ ↦ Ltilde.phiDerivLeft μ x)
    (fun μ ↦ Ltilde.solSLeft μ x) (fun μ ↦ Ltilde.solSDerivLeft μ x)
    (fun μ ↦ Ltilde.weylPhiLeft μ x) (fun μ ↦ Ltilde.weylPhiDerivLeft μ x)
    (fun μ ↦ greenKernelDEvalLeft L μ nu x) (fun μ ↦ greenKernelDEvalLeft Ltilde lam μ x)
    (L.differentiable_solSLeft hx) (L.differentiable_solSDerivLeft hx)
    (Ltilde.differentiable_solSLeft hx') (Ltilde.differentiable_solSDerivLeft hx')
    (differentiable_greenKernelDEvalLeft_fst L nu hx)
    (differentiable_greenKernelDEvalLeft_snd Ltilde lam hx')
    (fun μ ↦ (weylPhiLeft_eq_solS_add_weylM_mul_phi L μ hx).1)
    (fun μ ↦ (weylPhiLeft_eq_solS_add_weylM_mul_phi L μ hx).2)
    (fun μ ↦ (weylPhiLeft_eq_solS_add_weylM_mul_phi Ltilde μ hx').1)
    (fun μ ↦ (weylPhiLeft_eq_solS_add_weylM_mul_phi Ltilde μ hx').2)
    (fun μ ↦ sub_mul_greenKernelDEvalLeft Ltilde lam μ x)
    (fun μ ↦ sub_mul_greenKernelDEvalLeft L μ nu x)
    (L.wronskian_phi_solS_left nu hx) (Ltilde.wronskian_phi_solS_left lam hx')

/-- **Finite-radius circle-contour identity for the Green kernel `D(x, λ, ν)` on `[b, T]`
(Eq. (3.6) unscaled).** Holds for all `lam, nu ∈ Metric.ball 0 R`. -/
theorem spectralMapping_greenKernelD_circle_right (L Ltilde : JumpSturmLiouville)
    {R : ℝ} (hR : 0 < R) (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) R, L.charDelta z ≠ 0)
    (hsphtilde : ∀ z ∈ Metric.sphere (0 : ℂ) R, Ltilde.charDelta z ≠ 0)
    (S Stilde : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | L.charDelta z = 0})
    (hStilde : (Stilde : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) R | Ltilde.charDelta z = 0})
    (hsimple : ∀ z ∈ S, deriv L.charDelta z ≠ 0)
    (hsimpletilde : ∀ w ∈ Stilde, deriv Ltilde.charDelta w ≠ 0)
    {lam nu : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) R) (hnu : nu ∈ Metric.ball (0 : ℂ) R)
    {x : ℝ} (hx : x ∈ Icc L.b L.T) (hx' : x ∈ Icc Ltilde.b Ltilde.T) :
    greenKernelDEvalRight L lam nu x - greenKernelDEvalRight Ltilde lam nu x +
      (∑ z ∈ S, weylRes L z * greenKernelDEvalRight Ltilde lam z x *
          greenKernelDEvalRight L z nu x -
       ∑ w ∈ Stilde, weylRes Ltilde w * greenKernelDEvalRight Ltilde lam w x *
          greenKernelDEvalRight L w nu x) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ μ in C(0, R), (-Ltilde.phiRight lam x * L.phiDerivRight nu x * mapP1Right L Ltilde μ x -
        Ltilde.phiDerivRight lam x * L.phiDerivRight nu x * mapP0Right L Ltilde μ x +
        Ltilde.phiRight lam x * L.phiRight nu x * mapQ1Right L Ltilde μ x +
        Ltilde.phiDerivRight lam x * L.phiRight nu x * mapQ0Right L Ltilde μ x) /
        ((lam - μ) * (μ - nu)) := by
  simp only [mapP1Right_apply, mapP0Right_apply, mapQ1Right_apply, mapQ0Right_apply]
  exact spectralMapping_greenKernelD_circle_core L Ltilde hR hsph hsphtilde S Stilde hS hStilde
    hsimple hsimpletilde hlam hnu (fun μ ↦ L.phiRight μ x) (fun μ ↦ L.phiDerivRight μ x)
    (fun μ ↦ L.solSRight μ x) (fun μ ↦ L.solSDerivRight μ x) (fun μ ↦ L.weylPhiRight μ x)
    (fun μ ↦ L.weylPhiDerivRight μ x) (fun μ ↦ Ltilde.phiRight μ x)
    (fun μ ↦ Ltilde.phiDerivRight μ x) (fun μ ↦ Ltilde.solSRight μ x)
    (fun μ ↦ Ltilde.solSDerivRight μ x) (fun μ ↦ Ltilde.weylPhiRight μ x)
    (fun μ ↦ Ltilde.weylPhiDerivRight μ x)
    (fun μ ↦ greenKernelDEvalRight L μ nu x) (fun μ ↦ greenKernelDEvalRight Ltilde lam μ x)
    (L.differentiable_solSRight hx) (L.differentiable_solSDerivRight hx)
    (Ltilde.differentiable_solSRight hx') (Ltilde.differentiable_solSDerivRight hx')
    (differentiable_greenKernelDEvalRight_fst L nu hx)
    (differentiable_greenKernelDEvalRight_snd Ltilde lam hx')
    (fun μ ↦ (weylPhiRight_eq_solS_add_weylM_mul_phi L μ hx).1)
    (fun μ ↦ (weylPhiRight_eq_solS_add_weylM_mul_phi L μ hx).2)
    (fun μ ↦ (weylPhiRight_eq_solS_add_weylM_mul_phi Ltilde μ hx').1)
    (fun μ ↦ (weylPhiRight_eq_solS_add_weylM_mul_phi Ltilde μ hx').2)
    (fun μ ↦ sub_mul_greenKernelDEvalRight Ltilde lam μ x)
    (fun μ ↦ sub_mul_greenKernelDEvalRight L μ nu x)
    (L.wronskian_phi_solS_right nu hx) (Ltilde.wronskian_phi_solS_right lam hx')

end Papers.arxiv_2402_05697
