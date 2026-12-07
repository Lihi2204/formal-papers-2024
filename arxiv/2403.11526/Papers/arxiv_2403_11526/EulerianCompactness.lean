module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2403_11526.EulerianStatic
public import Papers.arxiv_2403_11526.FtlDynamics

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Support Propagation and Compactness of Discrete Reconstructions

This module establishes the support propagation bounds for Follow-the-Leader (FtL) trajectories
and their Eulerian and empirical reconstructions, together with Helly-type subsequence compactness
for the pseudo-inverse and cumulative distribution functions.

## Main declarations

* `Papers.arxiv_2403_11526.supportSetKT_subset_Icc`,
  `Papers.arxiv_2403_11526.sInf_supportSetKT`,
  `Papers.arxiv_2403_11526.sSup_supportSetKT`,
  `HasUniformBoundedInitialSupport.tsupport_eulerianDensity_subset_Icc`,
  `HasUniformBoundedInitialSupport.support_empiricalMeasure_subset_supportSetKT`,
  `HasUniformBoundedInitialSupport.cumulDist_eq_zero_of_lt`,
  `HasUniformBoundedInitialSupport.cumulDist_eq_one_of_le`:
  propagated support set $K_T = K + [0, T v_{\max}]$, support containment of $\rho^{E,N}$,
  $y^{E,N}$, and $\rho^{D,N}$, and tail constancy of their cumulative distributions.
* `Papers.arxiv_2403_11526.abs_pseudoInverse_eulerianMeasure_sub_le`,
  `Papers.arxiv_2403_11526.sub_le_pseudoInverse_eulerianMeasure_sub`,
  `Papers.arxiv_2403_11526.limitCDF`,
  `Papers.arxiv_2403_11526.exists_subsubseq_tendsto_pseudoInverse_and_cumulDist`,
  `Papers.arxiv_2403_11526.exists_subseq_tendsto_pseudoInverse_and_cumulDist`: time
  $v_{\max}$-Lipschitz and spatial strict growth estimates for $X_{\rho^{E,N}}$, and subsequence
  $L^1_{\mathrm{loc}}$ convergence of $X_{\rho^{E,N}}, X_{\rho^{D,N}} \to X$ and
  $F_{\rho^{E,N}}, F_{\rho^{D,N}} \to F$.

## Source correspondence (`arXiv:2403.11526v1`)

* Evolution of supports.
* Convergence of pseudo-inverses and cumulative distributions.

## Formalization Notes

* In Proposition 3.7(ii) (`main.tex:1507`), when $K \subset \mathbb{R}$ is an arbitrary bounded set
  (for example a two-point set $\{0, 1\}$), the interval $[x_0^N(t), x_N^N(t))$ need not lie in
  $K_T$ itself, so $\mathrm{supp}(\rho^{E,N}(t, \cdot))$ and $\mathrm{supp}(y^{E,N}(t, \cdot))$ lie
  in the convex hull $\mathrm{conv}(K_T) \subseteq [\inf K, \sup K + T v_{\max}]$ (and in $K_T$
  when $K$ is an interval), whereas $\mathrm{supp}(\rho^{D,N}(t, \cdot)) \subseteq K_T$
  unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Propagated support bounds (Proposition 3.7, `main.tex:1507`) -/

/-- If $K \subseteq [a, b]$, then the propagated support set
$K_T = K + [0, T v_{\max}]$ satisfies $K_T \subseteq [a, b + T v_{\max}]$. -/
theorem supportSetKT_subset_Icc (v : ℝ → ℝ) {K : Set ℝ} {a b T : ℝ} (hK : K ⊆ Icc a b) :
    supportSetKT v K T ⊆ Icc a (b + T * vmax v) := by
  rintro y hy; obtain ⟨c, hc, z, hz, rfl⟩ := mem_supportSetKT_iff.mp hy
  exact ⟨(hK hc).1.trans (le_add_of_nonneg_right hz.1), add_le_add (hK hc).2 hz.2⟩

/-- For $T \ge 0$ and `IsVelocityV1`, `supportSetKT v K T` is nonempty iff $K$ is nonempty. -/
theorem supportSetKT_nonempty_iff {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {K : Set ℝ} {T : ℝ} (hT : 0 ≤ T) :
    (supportSetKT v K T).Nonempty ↔ K.Nonempty :=
  ⟨fun ⟨_, hy⟩ ↦ let ⟨a, ha, _⟩ := mem_supportSetKT_iff.mp hy; ⟨a, ha⟩,
   fun ⟨a, ha⟩ ↦ ⟨a, mem_supportSetKT_iff.mpr
     ⟨a, ha, 0, ⟨le_rfl, mul_nonneg hT hv.vmax_pos.le⟩, by ring⟩⟩⟩

/-- Under `IsVelocityV1`, for a nonempty bounded set $K$ and $T \ge 0$, $\inf K_T = \inf K$. -/
theorem sInf_supportSetKT {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {K : Set ℝ} (hKne : K.Nonempty) (hKbd : Bornology.IsBounded K) {T : ℝ} (hT : 0 ≤ T) :
    sInf (supportSetKT v K T) = sInf K := by
  refine le_antisymm (csInf_le_csInf (isBounded_supportSetKT hKbd T).bddBelow hKne fun a ha ↦
    mem_supportSetKT_iff.mpr ⟨a, ha, 0, ⟨le_rfl, mul_nonneg hT hv.vmax_pos.le⟩, by ring⟩)
    (le_csInf ((supportSetKT_nonempty_iff hv hT).mpr hKne) fun y hy ↦ ?_)
  obtain ⟨a, ha, z, hz, rfl⟩ := mem_supportSetKT_iff.mp hy
  exact (csInf_le hKbd.bddBelow ha).trans (le_add_of_nonneg_right hz.1)

/-- Under `IsVelocityV1`, for a nonempty bounded set $K$ and $T \ge 0$,
$\sup K_T = \sup K + T v_{\max}$. -/
theorem sSup_supportSetKT {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {K : Set ℝ} (hKne : K.Nonempty) (hKbd : Bornology.IsBounded K) {T : ℝ} (hT : 0 ≤ T) :
    sSup (supportSetKT v K T) = sSup K + T * vmax v := by
  have hKTbd := isBounded_supportSetKT (v := v) hKbd T
  refine le_antisymm (csSup_le ((supportSetKT_nonempty_iff hv hT).mpr hKne) fun y hy ↦ by
      obtain ⟨_, ha, _, hz, rfl⟩ := mem_supportSetKT_iff.mp hy
      exact add_le_add (le_csSup hKbd.bddAbove ha) hz.2) ?_
  have hle : sSup K ≤ sSup (supportSetKT v K T) - T * vmax v := csSup_le hKne fun a ha ↦ by
    linarith [le_csSup hKTbd.bddAbove (mem_supportSetKT_iff.mpr
      ⟨a, ha, T * vmax v, ⟨mul_nonneg hT hv.vmax_pos.le, le_rfl⟩, rfl⟩)]
  linarith

/-- Compactness of `supportSetKT v K T` when $K$ is compact. -/
theorem isCompact_supportSetKT (v : ℝ → ℝ) {K : Set ℝ} (hK : IsCompact K) (T : ℝ) :
    IsCompact (supportSetKT v K T) := by
  rw [show supportSetKT v K T = (fun p : ℝ × ℝ ↦ p.1 + p.2) '' (K ×ˢ Icc (0 : ℝ) (T * vmax v))
    from Set.ext fun _ ↦ ⟨fun hy ↦ let ⟨a, ha, z, hz, h⟩ := mem_supportSetKT_iff.mp hy
      ⟨(a, z), ⟨ha, hz⟩, h.symm⟩, fun ⟨⟨a, z⟩, ⟨ha, hz⟩, h⟩ ↦
      mem_supportSetKT_iff.mpr ⟨a, ha, z, hz, h.symm⟩⟩]
  exact (hK.prod isCompact_Icc).image (continuous_fst.add continuous_snd)

private lemma nonempty_of_hasUniformBoundedInitialSupport
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K) {N : ℕ} (hN : 0 < N) : K.Nonempty :=
  ⟨x N 0 0, ((hasUniformBoundedInitialSupport_iff x K).mp hK).2 N hN 0⟩

private lemma first_last_mem_Icc_of_mem_supportSetKT {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ} (hK : HasUniformBoundedInitialSupport x K)
    {N : ℕ} (hx : IsFtLSolution v N (x N 0) (x N)) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    sInf K ≤ x N t 0 ∧ x N t (Fin.last N) ≤ sSup K + T * vmax v := by
  have hKbd := ((hasUniformBoundedInitialSupport_iff x K).mp hK).1
  obtain ⟨a₀, ha₀, z₀, hz₀, h0⟩ := mem_supportSetKT_iff.mp (hx.mem_supportSetKT hv hK ht 0)
  obtain ⟨a₁, ha₁, z₁, hz₁, hN⟩ := mem_supportSetKT_iff.mp
    (hx.mem_supportSetKT hv hK ht (Fin.last N))
  exact ⟨by linarith [csInf_le hKbd.bddBelow ha₀, hz₀.1],
    by linarith [le_csSup hKbd.bddAbove ha₁, hz₁.2]⟩

/-- Under `IsVelocityV1` and `HasUniformBoundedInitialSupport`, every vehicle trajectory lies in
`supportSetKT v K T` on $[0, T]$ (Proposition 3.7 (i)). -/
theorem HasUniformBoundedInitialSupport.mem_supportSetKT {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {T : ℝ} {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin (N + 1)) :
    x N t i ∈ supportSetKT v K T :=
  (hx N hN).mem_supportSetKT hv hK ht i

/-- Vanishing of `eulerianDensity` outside $[a, b + T v_{\max}]$ whenever $K \subseteq [a, b]$ and
$t \in [0, T]$. -/
theorem HasUniformBoundedInitialSupport.eulerianDensity_eq_zero_of_notMem_Icc {v : ℝ → ℝ}
    {L : ℝ≥0} (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {a b T : ℝ} (hKab : K ⊆ Icc a b)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) {ξ : ℝ} (hξ : ξ ∉ Icc a (b + T * vmax v)) :
    eulerianDensity N (x N) t ξ = 0 :=
  have hsol := hx N hN; have hsub := supportSetKT_subset_Icc v (T := T) hKab
  eulerianDensity_of_notMem_Ico (hsol.strictMono ht.1) fun hm ↦ hξ
    ⟨(hsub (hsol.mem_supportSetKT hv hK ht 0)).1.trans hm.1,
      hm.2.le.trans (hsub (hsol.mem_supportSetKT hv hK ht (Fin.last N))).2⟩

/-- Containment of the topological support of `eulerianDensity` in $[a, b + T v_{\max}]$ whenever
$K \subseteq [a, b]$ and $t \in [0, T]$. -/
theorem HasUniformBoundedInitialSupport.tsupport_eulerianDensity_subset_Icc {v : ℝ → ℝ}
    {L : ℝ≥0} (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {a b T : ℝ} (hKab : K ⊆ Icc a b) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tsupport (eulerianDensity N (x N) t) ⊆ Icc a (b + T * vmax v) :=
  closure_minimal (fun _ hξ ↦ by_contra fun hn ↦
    hξ (hK.eulerianDensity_eq_zero_of_notMem_Icc hv hx hKab hN ht hn)) isClosed_Icc

/-- Vanishing of `invEulerianDensity` outside $[a, b + T v_{\max}]$ whenever $K \subseteq [a, b]$
and $t \in [0, T]$. -/
theorem HasUniformBoundedInitialSupport.invEulerianDensity_eq_zero_of_notMem_Icc {v : ℝ → ℝ}
    {L : ℝ≥0} (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {a b T : ℝ} (hKab : K ⊆ Icc a b)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) {ξ : ℝ} (hξ : ξ ∉ Icc a (b + T * vmax v)) :
    invEulerianDensity N (x N) t ξ = 0 :=
  have hsol := hx N hN; have hsub := supportSetKT_subset_Icc v (T := T) hKab
  invEulerianDensity_of_notMem_Ico (hsol.strictMono ht.1) fun hm ↦ hξ
    ⟨(hsub (hsol.mem_supportSetKT hv hK ht 0)).1.trans hm.1,
      hm.2.le.trans (hsub (hsol.mem_supportSetKT hv hK ht (Fin.last N))).2⟩

/-- Containment of the topological support of `invEulerianDensity` in $[a, b + T v_{\max}]$
whenever $K \subseteq [a, b]$ and $t \in [0, T]$. -/
theorem HasUniformBoundedInitialSupport.tsupport_invEulerianDensity_subset_Icc {v : ℝ → ℝ}
    {L : ℝ≥0} (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {a b T : ℝ} (hKab : K ⊆ Icc a b) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tsupport (invEulerianDensity N (x N) t) ⊆ Icc a (b + T * vmax v) :=
  closure_minimal (fun _ hξ ↦ by_contra fun hn ↦
    hξ (hK.invEulerianDensity_eq_zero_of_notMem_Icc hv hx hKab hN ht hn)) isClosed_Icc

/-- Containment of `Measure.support (empiricalMeasure N (x N) t)` inside `supportSetKT v K T` for
all $t \in [0, T]$. -/
theorem HasUniformBoundedInitialSupport.support_empiricalMeasure_subset_supportSetKT {v : ℝ → ℝ}
    {L : ℝ≥0} (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {T : ℝ} {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measure.support (empiricalMeasure N (x N) t) ⊆ supportSetKT v K T := by
  let s : Finset ℝ := Finset.univ.image (fun j : Fin N ↦ x N t j.castSucc)
  refine (Measure.support_subset_of_isClosed s.finite_toSet.isClosed ?_).trans fun y hy ↦ ?_
  · rw [mem_ae_iff, empiricalMeasure_apply_set]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [Measure.dirac_apply' _ s.finite_toSet.isClosed.measurableSet.compl,
        show x N t j.castSucc ∈ (s : Set ℝ) from Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (hx N hN).mem_supportSetKT hv hK ht j.castSucc

/-- Containment of the supports of `eulerianDensity`, `invEulerianDensity`, `eulerianMeasure`, and
`empiricalMeasure` inside `convexHull ℝ (supportSetKT v K T)` and inside
`Icc (sInf (closure K)) (sSup (closure K) + T * vmax v)` (Proposition 3.7 (ii)).
-/
theorem HasUniformBoundedInitialSupport.supports_subset {v : ℝ → ℝ}
    {L : ℝ≥0} (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {T : ℝ} {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let S := Icc (sInf (closure K)) (sSup (closure K) + T * vmax v)
    tsupport (eulerianDensity N (x N) t) ⊆ convexHull ℝ (supportSetKT v K T) ∧
      tsupport (invEulerianDensity N (x N) t) ⊆ convexHull ℝ (supportSetKT v K T) ∧
      Measure.support (eulerianMeasure N (x N) t) ⊆ convexHull ℝ (supportSetKT v K T) ∧
      Measure.support (empiricalMeasure N (x N) t) ⊆ supportSetKT v K T ∧
      tsupport (eulerianDensity N (x N) t) ⊆ S ∧
      tsupport (invEulerianDensity N (x N) t) ⊆ S ∧
      Measure.support (eulerianMeasure N (x N) t) ⊆ S ∧
      Measure.support (empiricalMeasure N (x N) t) ⊆ S := by
  intro S; have hsol := hx N hN; have hmono := hsol.strictMono ht.1
  have hKbd := ((hasUniformBoundedInitialSupport_iff x K).mp hK).1
  have hKcl : K ⊆ Icc (sInf (closure K)) (sSup (closure K)) := fun _ ha ↦
    ⟨csInf_le hKbd.closure.bddBelow (subset_closure ha),
      le_csSup hKbd.closure.bddAbove (subset_closure ha)⟩
  have h0m := hsol.mem_supportSetKT hv hK ht 0; have hNm := hsol.mem_supportSetKT hv hK ht (.last N)
  have hIcc_conv : Icc (x N t 0) (x N t (Fin.last N)) ⊆ convexHull ℝ (supportSetKT v K T) := by
    intro ξ hξ; rw [← segment_eq_Icc (hmono.monotone (Fin.zero_le _))] at hξ
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ h0m) (subset_convexHull ℝ _ hNm) hξ
  have heul_icc : tsupport (eulerianDensity N (x N) t) ⊆ Icc (x N t 0) (x N t (Fin.last N)) :=
    closure_minimal (fun _ hξ ↦ by_contra fun hn ↦
      hξ (eulerianDensity_of_notMem_Ico hmono fun hm ↦ hn ⟨hm.1, hm.2.le⟩)) isClosed_Icc
  have hinveul_icc :
      tsupport (invEulerianDensity N (x N) t) ⊆ Icc (x N t 0) (x N t (Fin.last N)) :=
    closure_minimal (fun _ hξ ↦ by_contra fun hn ↦
      hξ (invEulerianDensity_of_notMem_Ico hmono fun hm ↦ hn ⟨hm.1, hm.2.le⟩)) isClosed_Icc
  have hmeas_icc :
      Measure.support (eulerianMeasure N (x N) t) ⊆ Icc (x N t 0) (x N t (Fin.last N)) := by
    refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    rw [mem_ae_iff, eulerianMeasure_apply_set N (x N) t isClosed_Icc.measurableSet.compl,
      setLIntegral_congr_fun isClosed_Icc.measurableSet.compl (g := fun _ ↦ 0) fun _ hξ ↦ by
        rw [eulerianDensity_of_notMem_Ico hmono fun hm ↦ hξ ⟨hm.1, hm.2.le⟩, ENNReal.ofReal_zero],
      lintegral_zero]
  have hS_emp := hK.support_empiricalMeasure_subset_supportSetKT hv hx hN ht
  have hS_sub := supportSetKT_subset_Icc v (T := T) hKcl
  exact ⟨heul_icc.trans hIcc_conv, hinveul_icc.trans hIcc_conv, hmeas_icc.trans hIcc_conv, hS_emp,
    hK.tsupport_eulerianDensity_subset_Icc hv hx hKcl hN ht,
    hK.tsupport_invEulerianDensity_subset_Icc hv hx hKcl hN ht,
    hmeas_icc.trans fun _ hξ ↦ ⟨(hS_sub h0m).1.trans hξ.1, hξ.2.trans (hS_sub hNm).2⟩,
    hS_emp.trans hS_sub⟩

/-- Counterexample showing that for a non-convex bounded set $K = \{0, 1\}$, `tsupport` of
`eulerianDensity` at $t = 0$ need not be a subset of `supportSetKT v K 0 = K`. -/
theorem not_tsupport_eulerianDensity_subset_supportSetKT_two_point (v : ℝ → ℝ) :
    let x : ℝ → Fin 2 → ℝ := fun _ i ↦ (i : ℝ)
    ¬ tsupport (eulerianDensity 1 x 0) ⊆ supportSetKT v {0, 1} 0 := by
  intro x hsub; have hmono : StrictMono (x 0) := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hmem : (1 / 2 : ℝ) ∈ Function.support (eulerianDensity 1 x 0) := by
    rw [Function.mem_support, eulerianDensity_of_mem_Ico hmono
      (by simp [x]; norm_num : (1 / 2 : ℝ) ∈ Ico (x 0 (0 : Fin 1).castSucc) (x 0 (0 : Fin 1).succ))]
    exact (discreteDensity_pos zero_lt_one hmono 0).ne'
  obtain ⟨a, ha, z, hz, heq⟩ := mem_supportSetKT_iff.mp (hsub (subset_closure hmem))
  simp only [zero_mul, Icc_self, mem_singleton_iff] at hz; rw [hz, add_zero] at heq
  rcases ha with rfl | rfl <;> norm_num at heq

/-- Left-tail vanishing of `cumulDist` for both `eulerianMeasure` and `empiricalMeasure` strictly
to the left of `sInf K` (Proposition 3.7 (iii)). -/
theorem HasUniformBoundedInitialSupport.cumulDist_eq_zero_of_lt {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {T : ℝ} {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) {ξ : ℝ} (hξ : ξ < sInf K) :
    cumulDist (eulerianMeasure N (x N) t) ξ = 0 ∧
      cumulDist (empiricalMeasure N (x N) t) ξ = 0 :=
  have hsol := hx N hN
  have hlt := hξ.trans_le (first_last_mem_Icc_of_mem_supportSetKT hv hK hsol ht).1
  ⟨cumulDist_eulerianMeasure_eq_zero_of_lt hN (hsol.strictMono ht.1) hlt,
    cumulDist_empiricalMeasure_eq_zero_of_lt hN (hsol.strictMono ht.1) hlt⟩

/-- Right-tail saturation at $1$ of `cumulDist` for both `eulerianMeasure` and `empiricalMeasure` on
$[\sup K + T v_{\max}, +\infty)$ (Proposition 3.7 (iii)). -/
theorem HasUniformBoundedInitialSupport.cumulDist_eq_one_of_le {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {T : ℝ} {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T)
    {ξ : ℝ} (hξ : sSup K + T * vmax v ≤ ξ) :
    cumulDist (eulerianMeasure N (x N) t) ξ = 1 ∧
      cumulDist (empiricalMeasure N (x N) t) ξ = 1 :=
  have hsol := hx N hN
  have hle := (first_last_mem_Icc_of_mem_supportSetKT hv hK hsol ht).2.trans hξ
  ⟨cumulDist_eulerianMeasure_eq_one_of_le hN (hsol.strictMono ht.1) hle,
    cumulDist_empiricalMeasure_eq_one_of_le hN (hsol.strictMono ht.1) hle⟩

/-- Left-tail vanishing of `cumulDist` for both `eulerianMeasure` and `empiricalMeasure` strictly
to the left of $a$ when $K \subseteq [a, b]$. -/
theorem HasUniformBoundedInitialSupport.cumulDist_eq_zero_of_lt_of_subset_Icc {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {a b T : ℝ} (hKab : K ⊆ Icc a b)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) {ξ : ℝ} (hξ : ξ < a) :
    cumulDist (eulerianMeasure N (x N) t) ξ = 0 ∧
      cumulDist (empiricalMeasure N (x N) t) ξ = 0 :=
  hK.cumulDist_eq_zero_of_lt hv hx hN ht
    (hξ.trans_le (le_csInf (nonempty_of_hasUniformBoundedInitialSupport hK hN) fun _ hy ↦
      (hKab hy).1))

/-- Right-tail saturation at $1$ of `cumulDist` for both `eulerianMeasure` and `empiricalMeasure` on
$[b + T v_{\max}, +\infty)$ when $K \subseteq [a, b]$. -/
theorem HasUniformBoundedInitialSupport.cumulDist_eq_one_of_le_of_subset_Icc {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {a b T : ℝ} (hKab : K ⊆ Icc a b)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) {ξ : ℝ} (hξ : b + T * vmax v ≤ ξ) :
    cumulDist (eulerianMeasure N (x N) t) ξ = 1 ∧
      cumulDist (empiricalMeasure N (x N) t) ξ = 1 :=
  have hb := csSup_le (nonempty_of_hasUniformBoundedInitialSupport hK hN) fun _ hy ↦ (hKab hy).2
  hK.cumulDist_eq_one_of_le hv hx hN ht (by linarith)

/-! ### Pseudo-inverse estimates and Helly compactness
(Proposition 3.8, `main.tex:1535`) -/

private lemma abs_coord_sub_le_vmax_mul_abs_sub {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (i : Fin (N + 1)) :
    |x t i - x s i| ≤ vmax v * |t - s| := by
  wlog hst : s ≤ t generalizing t s with H
  · rw [abs_sub_comm, abs_sub_comm t s]; exact H hs ht (le_of_not_ge hst)
  obtain ⟨hmono, _⟩ := hx.coord_mono_and_lipschitz hv hs hst i
  rwa [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]

private lemma exists_fin_mem_Ico_grid {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    ∃ j : Fin N, z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) :=
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ⟨⟨Nat.floor (z * N), (Nat.floor_lt (mul_nonneg hz.1 hNp.le)).mpr
    ((mul_lt_iff_lt_one_left hNp).mpr hz.2)⟩,
    (div_le_iff₀ hNp).mpr (Nat.floor_le (mul_nonneg hz.1 hNp.le)),
    (lt_div_iff₀ hNp).mpr (Nat.lt_floor_add_one (z * N))⟩

private lemma fin_Ico_grid_eq_single {N : ℕ} {j : Fin N} {z : ℝ}
    (hj : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) (f : Fin N → ℝ) :
    (∑ k : Fin N, indicator (Ico ((k.val : ℝ) / N) (((k.val : ℝ) + 1) / N))
      (fun _ ↦ f k) z) = f j := by
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ indicator_of_notMem (fun hm ↦ by
    have hle : ∀ {p q : Fin N}, p < q → ((p.val : ℝ) + 1) / N ≤ (q.val : ℝ) / N := fun h ↦
      div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)
    rcases lt_or_gt_of_ne hkj with hk | hk <;> linarith [hle hk, hm.1, hm.2, hj.1, hj.2]) _)
    (fun hm ↦ absurd (Finset.mem_univ j) hm), indicator_of_mem hj]

private lemma pseudoInverse_eulerianMeasure_eval_cell {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {j : Fin N} {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hj : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    pseudoInverse (eulerianMeasure N x t) z =
      (1 - (z - (j.val : ℝ) / N) * N) * x t j.castSucc +
        ((z - (j.val : ℝ) / N) * N) * x t j.succ := by
  rw [pseudoInverse_eulerianMeasure_eq hN hmono ⟨hz0, hz1.le⟩,
    indicator_of_notMem (fun hm ↦ hz1.ne (mem_singleton_iff.mp hm)), add_zero,
    fin_Ico_grid_eq_single hj, div_eq_mul_one_div,
    ← invDiscreteDensity_eq_one_div_discreteDensity, invDiscreteDensity_apply]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp; ring

private lemma pseudoInverse_eulerianMeasure_one_eq {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) :
    pseudoInverse (eulerianMeasure N x t) 1 = x t (Fin.last N) := by
  rw [pseudoInverse_eulerianMeasure_eq hN hmono ⟨zero_lt_one, le_rfl⟩,
    indicator_of_mem (mem_singleton 1), Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
      (fun hm ↦ by linarith [hm.2, show ((j.val : ℝ) + 1) / N ≤ 1 from
        div_le_one_of_le₀ (by exact_mod_cast j.isLt) (Nat.cast_nonneg N)]) _, zero_add]

/-- Uniform $v_{\max}$-Lipschitz continuity in time $t \ge 0$ of
`pseudoInverse (eulerianMeasure N x t) z` for all $z \in [0, 1]$ under `IsVelocityV1`. -/
theorem abs_pseudoInverse_eulerianMeasure_sub_le {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    |pseudoInverse (eulerianMeasure N x t) z - pseudoInverse (eulerianMeasure N x s) z| ≤
      vmax v * |t - s| := by
  rcases hz.1.eq_or_lt with rfl | hz0
  · have h0 : ∀ τ, pseudoInverse (eulerianMeasure N x τ) 0 = sInf univ := fun τ ↦ by
      rw [pseudoInverse_apply, show {ξ : ℝ | (0 : ℝ) ≤ cumulDist (eulerianMeasure N x τ) ξ} = univ
        from eq_univ_of_forall fun ξ ↦ by
          change (0 : ℝ) ≤ _; rw [cumulDist_apply]; exact cdf_nonneg _ ξ]
    rw [h0 t, h0 s, sub_self, abs_zero]; exact mul_nonneg hv.vmax_pos.le (abs_nonneg _)
  rcases hz.2.eq_or_lt with rfl | hz1
  · rw [pseudoInverse_eulerianMeasure_one_eq hx.pos (hx.strictMono ht),
      pseudoInverse_eulerianMeasure_one_eq hx.pos (hx.strictMono hs)]
    exact abs_coord_sub_le_vmax_mul_abs_sub hv hx ht hs (.last N)
  obtain ⟨j, hj⟩ := exists_fin_mem_Ico_grid hx.pos ⟨hz0.le, hz1⟩
  rw [pseudoInverse_eulerianMeasure_eval_cell hx.pos (hx.strictMono ht) hz0 hz1 hj,
    pseudoInverse_eulerianMeasure_eval_cell hx.pos (hx.strictMono hs) hz0 hz1 hj]
  let α : ℝ := (z - (j.val : ℝ) / N) * N
  have hα0 : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hj.1) (Nat.cast_nonneg N)
  have hα1 : α ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith [hj.2,
      show ((j.val : ℝ) + 1) / N = (j.val : ℝ) / N + (1 : ℝ) / N by ring] :
      z - (j.val : ℝ) / N ≤ (1 : ℝ) / N) (Nat.cast_nonneg N)).trans_eq
    (one_div_mul_cancel (Nat.cast_ne_zero.mpr hx.pos.ne'))
  rw [show (1 - α) * x t j.castSucc + α * x t j.succ -
        ((1 - α) * x s j.castSucc + α * x s j.succ) =
      (1 - α) * (x t j.castSucc - x s j.castSucc) + α * (x t j.succ - x s j.succ) by ring]
  have h1 := abs_coord_sub_le_vmax_mul_abs_sub hv hx ht hs j.castSucc
  have h2 := abs_coord_sub_le_vmax_mul_abs_sub hv hx ht hs j.succ
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
  nlinarith

/-- Quantitative strict monotonicity $z_2 - z_1 \le X_{\rho^{E,N}}(t, z_2) - X_{\rho^{E,N}}(t, z_1)$
for $0 < z_1 \le z_2 \le 1$ when $N > 0$ and `IsInitialVehicleConfig N (x t)`. -/
theorem sub_le_pseudoInverse_eulerianMeasure_sub {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hx : IsInitialVehicleConfig N (x t))
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1) :
    z₂ - z₁ ≤
      pseudoInverse (eulerianMeasure N x t) z₂ - pseudoInverse (eulerianMeasure N x t) z₁ := by
  have hmono := hx.strictMono hN; have := isProbabilityMeasure_eulerianMeasure hN x t hmono
  have hlip := lipschitzWith_one_cumulDist_eulerianMeasure hN hx
  have hcont : Continuous (cdf (eulerianMeasure N x t)) := by
    rw [show (cdf (eulerianMeasure N x t) : ℝ → ℝ) = cumulDist (eulerianMeasure N x t) from
      funext fun ξ ↦ (cumulDist_apply _ ξ).symm]; exact hlip.continuous
  have hcdf_eq : ∀ z ∈ Ioc (0 : ℝ) 1,
      cumulDist (eulerianMeasure N x t) (pseudoInverse (eulerianMeasure N x t) z) = z := fun z hz ↦
    hz.2.eq_or_lt.elim (fun h ↦ h ▸ by rw [pseudoInverse_eulerianMeasure_one_eq hN hmono,
      cumulDist_eulerianMeasure_eq_one_of_le hN hmono le_rfl]) fun hz1 ↦ by
      rw [cumulDist_apply, pseudoInverse_eq_quantile, Measure.cdf_quantile _ hcont hz.1 hz1]
  have hmono_pi :
      pseudoInverse (eulerianMeasure N x t) z₁ ≤ pseudoInverse (eulerianMeasure N x t) z₂ := by
    rcases hz₂.eq_or_lt with rfl | hz2_lt
    · rcases hz₁₂.eq_or_lt with rfl | hz1_lt; · exact le_rfl
      rw [pseudoInverse_eulerianMeasure_one_eq hN hmono, pseudoInverse_eq_quantile,
        Measure.quantile_le_iff _ hz₁ hz1_lt, ← cumulDist_apply,
        cumulDist_eulerianMeasure_eq_one_of_le hN hmono le_rfl]; exact hz1_lt.le
    · rw [pseudoInverse_eq_quantile, pseudoInverse_eq_quantile]
      exact Measure.monotoneOn_quantile _ ⟨hz₁, hz₁₂.trans_lt hz2_lt⟩
        ⟨hz₁.trans_le hz₁₂, hz2_lt⟩ hz₁₂
  have hd := hlip.dist_le_mul (pseudoInverse (eulerianMeasure N x t) z₂)
    (pseudoInverse (eulerianMeasure N x t) z₁)
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    hcdf_eq z₂ ⟨hz₁.trans_le hz₁₂, hz₂⟩, hcdf_eq z₁ ⟨hz₁, hz₁₂.trans hz₂⟩,
    abs_of_nonneg (sub_nonneg.mpr hz₁₂), abs_of_nonneg (sub_nonneg.mpr hmono_pi)] at hd

/-- Limiting cumulative distribution function $F(t, \xi) := |\{z \in [0, 1] : X(t, z) \le \xi\}|$
associated with a limiting quantile map $X : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def limitCDF (X : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ := (volume {z ∈ Icc (0 : ℝ) 1 | X t z ≤ ξ}).toReal

lemma limitCDF_def (X : ℝ → ℝ → ℝ) (t ξ : ℝ) :
    limitCDF X t ξ = (volume {z ∈ Icc (0 : ℝ) 1 | X t z ≤ ξ}).toReal := by rfl

@[simp, grind =]
lemma limitCDF_apply (X : ℝ → ℝ → ℝ) (t ξ : ℝ) :
    limitCDF X t ξ = (volume {z ∈ Icc (0 : ℝ) 1 | X t z ≤ ξ}).toReal := by rfl

theorem limitCDF_nonneg (X : ℝ → ℝ → ℝ) (t ξ : ℝ) : 0 ≤ limitCDF X t ξ := ENNReal.toReal_nonneg

theorem limitCDF_le_one (X : ℝ → ℝ → ℝ) (t ξ : ℝ) : limitCDF X t ξ ≤ 1 := by
  rw [limitCDF_apply]
  conv_rhs => rw [show (1 : ℝ) = (volume (Icc (0 : ℝ) 1)).toReal by simp [Real.volume_Icc]]
  exact ENNReal.toReal_mono (by simp [Real.volume_Icc]) (measure_mono fun _ hz ↦ hz.1)

theorem monotone_limitCDF (X : ℝ → ℝ → ℝ) (t : ℝ) : Monotone (limitCDF X t) := fun _ _ hξ ↦
  ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp [Real.volume_Icc])
    (measure_mono fun _ hz ↦ hz.1)) (measure_mono fun _ hz ↦ ⟨hz.1, hz.2.trans hξ⟩)

private lemma volume_Icc_sep_eq_Ioo_sep (P : ℝ → Prop) :
    volume {z ∈ Icc (0 : ℝ) 1 | P z} = volume {z ∈ Ioo (0 : ℝ) 1 | P z} := by
  refine le_antisymm ?_ (measure_mono fun z hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
  have hsub : {z ∈ Icc (0 : ℝ) 1 | P z} ⊆ {z ∈ Ioo (0 : ℝ) 1 | P z} ∪ ({0, 1} : Set ℝ) := by
    rintro z ⟨hzI, hzP⟩
    by_cases hz0 : z = 0; · exact Or.inr (Or.inl hz0)
    by_cases hz1 : z = 1; · exact Or.inr (Or.inr hz1)
    exact Or.inl ⟨⟨lt_of_le_of_ne hzI.1 (Ne.symm hz0), lt_of_le_of_ne hzI.2 hz1⟩, hzP⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
    rw [(Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume, add_zero]))

/-- Global $1$-Lipschitz regularity in $\xi$ of `limitCDF X t` whenever $X(t, \cdot)$ satisfies
$z_2 - z_1 \le X(t, z_2) - X(t, z_1)$ on $(0, 1)$. -/
theorem lipschitzWith_one_limitCDF {X : ℝ → ℝ → ℝ} {t : ℝ}
    (hX : ∀ z₁ ∈ Ioo (0 : ℝ) 1, ∀ z₂ ∈ Ioo (0 : ℝ) 1, z₁ ≤ z₂ → z₂ - z₁ ≤ X t z₂ - X t z₁) :
    LipschitzWith 1 (limitCDF X t) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, dist_comm a b]; exact this b a (le_of_not_ge hab)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm (limitCDF X t a),
    abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonneg (sub_nonneg.mpr (monotone_limitCDF X t hab))]
  let S₁ := {z ∈ Icc (0 : ℝ) 1 | X t z ≤ a}; let S₂ := {z ∈ Icc (0 : ℝ) 1 | X t z ≤ b}
  let A := {z ∈ Ioo (0 : ℝ) 1 | a < X t z ∧ X t z ≤ b}
  have hS₁_fin : volume S₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono fun _ hz ↦ hz.1)
  have hvolA : volume A ≤ ENNReal.ofReal (b - a) := by
    by_cases hAne : A.Nonempty
    · have hAbd : Bornology.IsBounded A := (Metric.isBounded_Ioo 0 1).subset fun _ hz ↦ hz.1
      have hAsub : A ⊆ Icc (sInf A) (sInf A + (b - a)) := fun w hw ↦ ⟨csInf_le hAbd.bddBelow hw, by
        have hle : w - (b - a) ≤ sInf A := le_csInf hAne fun z hz ↦ (le_total z w).elim
          (fun hzw ↦ by linarith [hX z hz.1 w hw.1 hzw, hz.2.1, hw.2.2])
          (fun hwz ↦ by linarith)
        linarith⟩
      exact (measure_mono hAsub).trans (by simp [Real.volume_Icc])
    · rw [not_nonempty_iff_eq_empty.mp hAne, measure_empty]; exact bot_le
  have hvol_le : volume S₂ ≤ volume S₁ + ENNReal.ofReal (b - a) := by
    rw [show volume S₂ = volume {z ∈ Ioo (0 : ℝ) 1 | X t z ≤ b} from volume_Icc_sep_eq_Ioo_sep _]
    exact (measure_mono (show {z ∈ Ioo (0 : ℝ) 1 | X t z ≤ b} ⊆ S₁ ∪ A from fun z ⟨hzI, hzb⟩ ↦
      (le_or_gt (X t z) a).elim (fun hza ↦ Or.inl ⟨Ioo_subset_Icc_self hzI, hza⟩)
        fun haz ↦ Or.inr ⟨hzI, haz, hzb⟩)).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl hvolA))
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hS₁_fin, ENNReal.ofReal_ne_top⟩) hvol_le
  rw [ENNReal.toReal_add hS₁_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hreal
  change (volume S₂).toReal - (volume S₁).toReal ≤ b - a; linarith

theorem limitCDF_eq_zero_of_lt {X : ℝ → ℝ → ℝ} {t a ξ : ℝ}
    (hX : ∀ z ∈ Ioo (0 : ℝ) 1, a ≤ X t z) (hξ : ξ < a) : limitCDF X t ξ = 0 := by
  rw [limitCDF_apply, volume_Icc_sep_eq_Ioo_sep,
    show {z ∈ Ioo (0 : ℝ) 1 | X t z ≤ ξ} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun z hz ↦ by linarith [hX z hz.1, hz.2],
    measure_empty, ENNReal.toReal_zero]

theorem limitCDF_eq_one_of_le {X : ℝ → ℝ → ℝ} {t b ξ : ℝ}
    (hX : ∀ z ∈ Ioo (0 : ℝ) 1, X t z ≤ b) (hξ : b ≤ ξ) : limitCDF X t ξ = 1 := by
  refine le_antisymm (limitCDF_le_one X t ξ) ?_; rw [limitCDF_apply]
  conv_lhs => rw [show (1 : ℝ) = (volume (Ioo (0 : ℝ) 1)).toReal by simp [Real.volume_Ioo]]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp [Real.volume_Icc])
    (measure_mono fun _ hz ↦ hz.1))
    (measure_mono fun z hz ↦ ⟨Ioo_subset_Icc_self hz, (hX z hz).trans hξ⟩)

private def xExt (x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ) (N : ℕ) (t z : ℝ) : ℝ :=
  if z ≤ 0 then x N (max 0 t) 0 else if 1 ≤ z then x N (max 0 t) (Fin.last N)
  else let m : ℝ := N; ∑ j : Fin N, indicator (Ico ((j.val : ℝ) / m) (((j.val : ℝ) + 1) / m))
    (fun _ ↦ (1 - (z - (j.val : ℝ) / m) * m) * x N (max 0 t) j.castSucc +
      ((z - (j.val : ℝ) / m) * m) * x N (max 0 t) j.succ) z

private lemma xExt_eq_pseudoInverse {v : ℝ → ℝ} {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    xExt x N t z = pseudoInverse (eulerianMeasure N (x N) t) z := by
  have hmono := (hx N hN).strictMono ht; have hz0 : ¬ z ≤ 0 := not_le.mpr hz.1
  rcases hz.2.eq_or_lt with rfl | hz1
  · rw [pseudoInverse_eulerianMeasure_one_eq hN hmono, xExt]; simp [hz0, max_eq_right ht]
  · obtain ⟨j, hj⟩ := exists_fin_mem_Ico_grid hN ⟨hz.1.le, hz1⟩
    rw [pseudoInverse_eulerianMeasure_eval_cell hN hmono hz.1 hz1 hj, xExt]
    simp [hz0, not_le.mpr hz1, max_eq_right ht, fin_Ico_grid_eq_single hj]

private lemma xExt_monotoneOn {v : ℝ → ℝ} {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    MonotoneOn (xExt x N t) (Icc (0 : ℝ) 1) := by
  have hsol := hx N hN; have ht' : 0 ≤ max 0 t := le_max_left 0 t; have hmono := hsol.strictMono ht'
  have hmax : xExt x N (max 0 t) = xExt x N t := by ext z; simp only [xExt, ← max_assoc, max_self]
  intro z₁ hz₁ z₂ hz₂ hz₁₂; rcases le_or_gt z₂ 0 with hz₂0 | hz₂pos
  · simp [xExt, hz₁₂.trans hz₂0, hz₂0]
  · have h2 : xExt x N t z₂ = pseudoInverse (eulerianMeasure N (x N) (max 0 t)) z₂ :=
      hmax ▸ xExt_eq_pseudoInverse hx hN ht' ⟨hz₂pos, hz₂.2⟩
    rcases le_or_gt z₁ 0 with hz₁0 | hz₁pos
    · rw [show xExt x N t z₁ = x N (max 0 t) 0 by simp [xExt, hz₁0], h2, pseudoInverse_apply]
      refine le_csInf ⟨x N (max 0 t) (.last N), by
        change z₂ ≤ cumulDist (eulerianMeasure N (x N) (max 0 t)) _
        rw [cumulDist_eulerianMeasure_eq_one_of_le hN hmono le_rfl]; exact hz₂.2⟩ fun ξ hξ ↦ ?_
      by_contra hlt; change z₂ ≤ cumulDist (eulerianMeasure N (x N) (max 0 t)) ξ at hξ
      rw [cumulDist_eulerianMeasure_eq_zero_of_lt hN hmono (not_le.mp hlt)] at hξ; linarith
    · rw [show xExt x N t z₁ = pseudoInverse (eulerianMeasure N (x N) (max 0 t)) z₁ from
        hmax ▸ xExt_eq_pseudoInverse hx hN ht' ⟨hz₁pos, hz₁.2⟩, h2]
      linarith [sub_le_pseudoInverse_eulerianMeasure_sub hN
        ((isInitialVehicleConfig_iff _ _).mpr (hsol.gap_ge ht')) hz₁pos hz₁₂ hz₂.2]

private lemma xExt_bounds {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ} (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N : ℕ} (hN : 0 < N)
    {T t z : ℝ} (ht : t ∈ Icc 0 T) (hz : z ∈ Icc (0 : ℝ) 1) :
    sInf K ≤ xExt x N t z ∧ xExt x N t z ≤ sSup K + T * vmax v :=
  have hfl := first_last_mem_Icc_of_mem_supportSetKT hv hK (hx N hN) ht
  have hm := xExt_monotoneOn hx hN t
  ⟨hfl.1.trans ((by simp [xExt, max_eq_right ht.1] : xExt x N t 0 = x N t 0) ▸
      hm ⟨le_rfl, zero_le_one⟩ hz hz.1),
    ((hm hz ⟨zero_le_one, le_rfl⟩ hz.2).trans_eq (by simp [xExt, max_eq_right ht.1])).trans hfl.2⟩

private lemma abs_xExt_sub_le {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {N : ℕ} (hN : 0 < N) {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : z ∈ Icc (0 : ℝ) 1) :
    |xExt x N t z - xExt x N s z| ≤ vmax v * |t - s| := by
  rcases hz.1.eq_or_lt with rfl | hz0
  · simp only [xExt, le_rfl, ↓reduceIte, max_eq_right ht, max_eq_right hs]
    exact abs_coord_sub_le_vmax_mul_abs_sub hv (hx N hN) ht hs 0
  · rw [xExt_eq_pseudoInverse hx hN ht ⟨hz0, hz.2⟩, xExt_eq_pseudoInverse hx hN hs ⟨hz0, hz.2⟩]
    exact abs_pseudoInverse_eulerianMeasure_sub_le hv (hx N hN) ht hs hz

private lemma measurable_coord_max {v : ℝ → ℝ} {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    Measurable (fun p : ℝ × ℝ ↦ x N (max 0 p.1) i) :=
  (continuousOn_univ.mp (((hx N hN).continuousOn_coord i).comp
    (continuous_const.max continuous_id).continuousOn fun _ _ ↦ le_max_left 0 _)).measurable.comp
    measurable_fst

private lemma measurable_xExt {v : ℝ → ℝ} {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N : ℕ} (hN : 0 < N) :
    Measurable (fun p : ℝ × ℝ ↦ xExt x N p.1 p.2) := by
  let m : ℝ := N
  rw [show (fun p : ℝ × ℝ ↦ xExt x N p.1 p.2) = fun p : ℝ × ℝ ↦
      if p.2 ≤ 0 then x N (max 0 p.1) 0 else if 1 ≤ p.2 then x N (max 0 p.1) (.last N)
      else ∑ j : Fin N, if p.2 ∈ Ico ((j.val : ℝ) / m) (((j.val : ℝ) + 1) / m) then
        (1 - (p.2 - (j.val : ℝ) / m) * m) * x N (max 0 p.1) j.castSucc +
          ((p.2 - (j.val : ℝ) / m) * m) * x N (max 0 p.1) j.succ else 0 from by
    ext p; simp only [xExt, Set.indicator_apply, m]]
  have ha : ∀ j : Fin N, Measurable (fun p : ℝ × ℝ ↦ (p.2 - (j.val : ℝ) / m) * m) := fun _ ↦
    (measurable_snd.sub measurable_const).mul measurable_const
  exact Measurable.ite (measurable_snd measurableSet_Iic) (measurable_coord_max hx hN 0)
    (Measurable.ite (measurable_snd measurableSet_Ici) (measurable_coord_max hx hN (.last N))
      (Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite (measurable_snd measurableSet_Ico)
        (((measurable_const.sub (ha j)).mul (measurable_coord_max hx hN j.castSucc)).add
          ((ha j).mul (measurable_coord_max hx hN j.succ))) measurable_zero))

private lemma exists_subseq_tendsto_xExt {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ} (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {σ : ℕ → ℕ} (hσ_pos : ∀ n, 0 < σ n) :
    ∃ (diag : ℕ → ℕ) (X : ℝ → ℝ → ℝ),
      StrictMono diag ∧ Measurable (fun p : ℝ × ℝ ↦ X p.1 p.2) ∧
        ∀ t ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1,
          Tendsto (fun k ↦ xExt x (σ (diag k)) t z) atTop (𝓝 (X t z)) := by
  classical
  let q (k : ℕ) : ℝ := max 0 ((Encodable.decode (α := ℚ) k).getD 0 : ℝ)
  have hq_nn : ∀ k, 0 ≤ q k := fun _ ↦ le_max_left 0 _
  have hstep : ∀ k (ψ : ℕ → ℕ), ∃ p : {st : ℕ → ℕ // StrictMono st} × (ℝ → ℝ),
      ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun m ↦ xExt x (σ (ψ (p.1.1 m))) (q k) z) atTop (𝓝 (p.2 z)) :=
    fun k ψ ↦ by
      obtain ⟨st, g, hst, -, -, hc⟩ := MonotoneOn.exists_subseq_tendsto_Icc (a := (0 : ℝ)) (b := 1)
        (M := max |sInf K| |sSup K + q k * vmax v|) (fun m ↦ xExt_monotoneOn hx (hσ_pos _) (q k))
        fun m z hz ↦ abs_le_max_abs_abs (xExt_bounds hv hK hx (hσ_pos _) ⟨hq_nn k, le_rfl⟩ hz).1
          (xExt_bounds hv hK hx (hσ_pos _) ⟨hq_nn k, le_rfl⟩ hz).2
      exact ⟨⟨⟨st, hst⟩, g⟩, hc⟩
  let stepFun k (p : {ψ : ℕ → ℕ // StrictMono ψ}) : {ψ : ℕ → ℕ // StrictMono ψ} :=
    ⟨p.1 ∘ (Classical.choose (hstep k p.1)).1.1, p.2.comp (Classical.choose (hstep k p.1)).1.2⟩
  let chain : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec (stepFun 0 ⟨id, strictMono_id⟩) fun k prev ↦ stepFun (k + 1) prev
  have hchain_sub : ∀ k d n, ∃ m ≥ n, (chain (k + d)).1 n = (chain k).1 m := by
    intro k d; induction d with
    | zero => exact fun n ↦ ⟨n, le_rfl, rfl⟩
    | succ d ih =>
      intro n; let st := (Classical.choose (hstep (k + d + 1) (chain (k + d)).1)).1
      obtain ⟨m, hm, heq⟩ := ih (st.1 n); exact ⟨m, (st.2.id_le n).trans hm, heq⟩
  let diag n := (chain n).1 n
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun n ↦ (chain n).2
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      ((Classical.choose (hstep (n + 1) (chain n).1)).1.2.id_le (n + 1)))
  have hdiag_q : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1,
      ∃ l, Tendsto (fun n ↦ xExt x (σ (diag n)) (q k) z) atTop (𝓝 l) := fun k z hz ↦ by
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ z ∈ Icc (0 : ℝ) 1,
        Tendsto (fun m ↦ xExt x (σ ((chain k).1 m)) (q k) z) atTop (𝓝 (g z)) :=
      Nat.casesOn k ⟨_, Classical.choose_spec (hstep 0 id)⟩
        fun k ↦ ⟨_, Classical.choose_spec (hstep (k + 1) (chain k).1)⟩
    refine ⟨g z, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hg z hz) ε hε
    refine ⟨max k M, fun n hn ↦ ?_⟩; obtain ⟨m, hm, heq⟩ := hchain_sub k (n - k) n
    rw [Nat.add_sub_cancel' ((le_max_left k M).trans hn)] at heq
    have hdm : diag n = (chain k).1 m := heq
    rw [hdm]; exact hM m (((le_max_right k M).trans hn).trans hm)
  have hdiag_all : ∀ t ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1,
      ∃ l, Tendsto (fun n ↦ xExt x (σ (diag n)) t z) atTop (𝓝 l) := fun t ht z hz ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hden : 0 < 3 * (vmax v + 1) := by linarith [hv.vmax_pos]
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show t < t + ε / (3 * (vmax v + 1)) by
      linarith [div_pos hε hden])
    let k := Encodable.encode a
    have hqa : q k = (a : ℝ) := by
      dsimp [q, k]; rw [Encodable.encodek, Option.getD_some, max_eq_right (ht.trans ha1.le)]
    have hk : |t - q k| < ε / (3 * (vmax v + 1)) := by
      rw [hqa, abs_sub_comm, abs_of_pos (sub_pos.mpr ha1)]; linarith
    have hv_lip : vmax v * |t - q k| < ε / 3 := by
      have h1 := mul_le_mul_of_nonneg_left hk.le hv.vmax_pos.le
      have h2 := mul_lt_mul_of_pos_right (lt_add_one (vmax v)) (div_pos hε hden)
      have h3 : (vmax v + 1) * (ε / (3 * (vmax v + 1))) = ε / 3 := by
        have : vmax v + 1 ≠ 0 := by linarith [hv.vmax_pos]
        field_simp
      linarith
    obtain ⟨_, hl⟩ := hdiag_q k z hz
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by linarith)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have h1 := abs_xExt_sub_le hv hx (hσ_pos (diag m)) ht (hq_nn k) hz
    have h2 : |xExt x (σ (diag m)) (q k) z - xExt x (σ (diag n)) (q k) z| < ε / 3 := by
      simpa [Real.dist_eq] using hN₀ m hm n hn
    have h3 := abs_xExt_sub_le hv hx (hσ_pos (diag n)) (hq_nn k) ht hz
    rw [abs_sub_comm (q k) t] at h3
    rw [Real.dist_eq, show xExt x (σ (diag m)) t z - xExt x (σ (diag n)) t z =
      (xExt x (σ (diag m)) t z - xExt x (σ (diag m)) (q k) z) +
        ((xExt x (σ (diag m)) (q k) z - xExt x (σ (diag n)) (q k) z) +
          (xExt x (σ (diag n)) (q k) z - xExt x (σ (diag n)) t z)) by ring]
    exact (abs_add_le _ _).trans_lt ((add_le_add h1 (abs_add_le _ _)).trans_lt (by linarith))
  let X t z := if (t, z) ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 then
    limUnder atTop (fun n ↦ xExt x (σ (diag n)) t z) else 0
  have hconv_X : ∀ t ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ xExt x (σ (diag n)) t z) atTop (𝓝 (X t z)) := fun t ht z hz ↦ by
    dsimp [X]; simp [ht, hz, tendsto_nhds_limUnder (hdiag_all t ht z hz)]
  refine ⟨diag, X, hdiag_mono, measurable_of_tendsto_metrizable (f := fun n (p : ℝ × ℝ) ↦
      if p ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 then xExt x (σ (diag n)) p.1 p.2 else 0)
      (fun n ↦ Measurable.ite (measurableSet_Ici.prod measurableSet_Icc)
        (measurable_xExt hx (hσ_pos (diag n))) measurable_zero) (tendsto_pi_nhds.mpr fun p ↦ ?_),
    hconv_X⟩
  by_cases hp : p ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1
  · simpa [X, hp] using hconv_X p.1 hp.1 p.2 hp.2
  · dsimp [X]; simp only [hp, ↓reduceIte, tendsto_const_nhds]

private lemma measurable_piecewise_cumulDist {v : ℝ → ℝ} {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N : ℕ} (hN : 0 < N)
    {F : ℝ → ℝ → ℝ} (f : Fin N → ℝ → ℝ → ℝ)
    (hf : ∀ j, Measurable (fun p : ℝ × ℝ ↦ f j (max 0 p.1) p.2))
    (hF : ∀ t ≥ 0, ∀ ξ, F t ξ = (∑ j : Fin N, indicator (Ico (x N t j.castSucc) (x N t j.succ))
        (fun _ ↦ f j t ξ) ξ) + indicator (Ici (x N t (.last N))) (fun _ ↦ (1 : ℝ)) ξ) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then F p.1 p.2 else 0) := by
  rw [show (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then F p.1 p.2 else 0) = fun p : ℝ × ℝ ↦
      if p.1 ∈ Ici (0 : ℝ) then (∑ j : Fin N, if x N (max 0 p.1) j.castSucc ≤ p.2 ∧
        p.2 < x N (max 0 p.1) j.succ then f j (max 0 p.1) p.2 else 0) +
        if x N (max 0 p.1) (.last N) ≤ p.2 then (1 : ℝ) else 0 else 0 from by
    ext p; by_cases hp : 0 ≤ p.1
    · simp only [mem_Ici, hp, ↓reduceIte, max_eq_right hp, hF p.1 hp p.2, Set.indicator_apply,
        mem_Ico, mem_Ici]
    · simp [hp]]
  exact Measurable.ite (measurable_fst measurableSet_Ici) ((Finset.measurable_sum Finset.univ
    fun j _ ↦ Measurable.ite ((measurableSet_le (measurable_coord_max hx hN j.castSucc)
      measurable_snd).inter (measurableSet_lt measurable_snd (measurable_coord_max hx hN j.succ)))
    (hf j) measurable_zero).add (Measurable.ite (measurableSet_le
      (measurable_coord_max hx hN (.last N)) measurable_snd) measurable_const measurable_zero))
    measurable_zero

private lemma measurable_cumulDist_eulerianMeasure {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (N : ℕ) (hN : 0 < N) :
    Measurable
      (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then cumulDist (eulerianMeasure N (x N) p.1) p.2 else 0) :=
  measurable_piecewise_cumulDist hx hN
    (fun j t ξ ↦ (j.val : ℝ) / N + discreteDensity N (x N) t j * (ξ - x N t j.castSucc))
    (fun j ↦ by
      simp_rw [discreteDensity_apply]
      exact measurable_const.add ((measurable_const.div ((measurable_coord_max hx hN j.succ).sub
        (measurable_coord_max hx hN j.castSucc))).mul
        (measurable_snd.sub (measurable_coord_max hx hN j.castSucc))))
    fun _ ht ξ ↦ cumulDist_eulerianMeasure_apply hN ((hx N hN).strictMono ht) ξ

private lemma measurable_cumulDist_empiricalMeasure {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (N : ℕ) (hN : 0 < N) :
    Measurable (fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 then cumulDist (empiricalMeasure N (x N) p.1) p.2 else 0) :=
  measurable_piecewise_cumulDist hx hN (fun j _ _ ↦ ((j.val : ℝ) + 1) / N)
    (fun _ ↦ measurable_const)
    fun _ ht ξ ↦ cumulDist_empiricalMeasure_apply hN ((hx N hN).strictMono ht) ξ

private lemma measurable_pseudoInverse_empiricalMeasure {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (N : ℕ) (hN : 0 < N) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 then
      pseudoInverse (empiricalMeasure N (x N) p.1) p.2 else 0) := by
  rw [show (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 then
      pseudoInverse (empiricalMeasure N (x N) p.1) p.2 else 0) =
      fun p : ℝ × ℝ ↦ if p ∈ Ici (0 : ℝ) ×ˢ Ioc (0 : ℝ) 1 then ∑ j : Fin N,
        if p.2 ∈ Ioc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) then
          x N (max 0 p.1) j.castSucc else 0 else 0 from by
    ext p; by_cases hp : 0 ≤ p.1 ∧ p.2 ∈ Ioc (0 : ℝ) 1
    · have hp' : p ∈ Ici (0 : ℝ) ×ˢ Ioc (0 : ℝ) 1 := hp
      rw [ite_eq_left hp, ite_eq_left hp', max_eq_right hp.1,
        pseudoInverse_empiricalMeasure_eq hN ((hx N hN).strictMono hp.1) hp.2]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Set.indicator_apply]
    · have hp' : p ∉ Ici (0 : ℝ) ×ˢ Ioc (0 : ℝ) 1 := hp
      rw [ite_eq_right hp, ite_eq_right hp']]
  exact Measurable.ite (measurableSet_Ici.prod measurableSet_Ioc)
    (Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite (measurable_snd measurableSet_Ioc)
      (measurable_coord_max hx hN j.castSucc) measurable_zero) measurable_zero

private lemma ae_snd_mem_Ioc_of_Icc_prod (T : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1)),
      p.1 ∈ Icc 0 T ∧ p.2 ∈ Ioc (0 : ℝ) 1 := by
  have hnull : volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.univ.prod (measurableSet_singleton 0)),
      Measure.volume_eq_prod]
    exact measure_mono_null inter_subset_left (by simp [Measure.prod_prod])
  filter_upwards [compl_mem_ae_iff.mpr hnull,
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)]
    with p hp0 hpS
  exact ⟨hpS.1, lt_of_le_of_ne hpS.2.1 fun h ↦ hp0 ⟨trivial, h.symm⟩, hpS.2.2⟩

private lemma pseudoInverse_empiricalMeasure_mem_Icc {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K) (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {N : ℕ} (hN : 0 < N) {T t z : ℝ} (ht : t ∈ Icc 0 T) (hz : z ∈ Ioc (0 : ℝ) 1) :
    pseudoInverse (empiricalMeasure N (x N) t) z ∈ Icc (sInf K) (sSup K + T * vmax v) := by
  have hsol := hx N hN; have hmono := hsol.strictMono ht.1
  have hfl := first_last_mem_Icc_of_mem_supportSetKT hv hK hsol ht; rw [pseudoInverse_apply]
  have hlast : z ≤ cumulDist (empiricalMeasure N (x N) t) (x N t (.last N)) := by
    rw [cumulDist_empiricalMeasure_eq_one_of_le hN hmono le_rfl]; exact hz.2
  have hbd : ∀ ξ ∈ {ξ : ℝ | z ≤ cumulDist (empiricalMeasure N (x N) t) ξ}, x N t 0 ≤ ξ := by
    intro ξ hξ; by_contra hlt; change z ≤ cumulDist (empiricalMeasure N (x N) t) ξ at hξ
    rw [cumulDist_empiricalMeasure_eq_zero_of_lt hN hmono (not_le.mp hlt)] at hξ; linarith [hz.1]
  exact ⟨hfl.1.trans (le_csInf ⟨x N t (.last N), hlast⟩ hbd),
    (csInf_le ⟨x N t 0, hbd⟩ hlast).trans hfl.2⟩

private lemma measure_Icc_prod_lt_top (a b c d : ℝ) : volume (Icc a b ×ˢ Icc c d) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

private lemma integrableOn_abs_sub_of_tail {T a b : ℝ} {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁_m : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then F₁ p.1 p.2 else 0))
    (hF₂_m : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then F₂ p.1 p.2 else 0))
    (hbd : ∀ t ∈ Icc 0 T, ∀ ξ, F₁ t ξ ∈ Icc (0 : ℝ) 1 ∧ F₂ t ξ ∈ Icc (0 : ℝ) 1)
    (htail : ∀ t ∈ Icc 0 T, (∀ ξ < a, F₁ t ξ = 0 ∧ F₂ t ξ = 0) ∧
      (∀ ξ ≥ b, F₁ t ξ = 1 ∧ F₂ t ξ = 1)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |F₁ p.1 p.2 - F₂ p.1 p.2|) (Icc 0 T ×ˢ (univ : Set ℝ)) volume ∧
      ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))),
        ‖|F₁ p.1 p.2 - F₂ p.1 p.2|‖ ≤ ((Icc 0 T ×ˢ Icc a b).indicator (fun _ ↦ (1 : ℝ))) p := by
  have hbound : Integrable ((Icc 0 T ×ˢ Icc a b).indicator (fun _ ↦ (1 : ℝ)))
      (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) :=
    (integrableOn_const (measure_Icc_prod_lt_top 0 T a b).ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc) |>.restrict
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))),
      ‖|F₁ p.1 p.2 - F₂ p.1 p.2|‖ ≤ ((Icc 0 T ×ˢ Icc a b).indicator (fun _ ↦ (1 : ℝ))) p := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hpS
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    by_cases hpK : p ∈ Icc 0 T ×ˢ Icc a b
    · rw [Set.indicator_of_mem hpK]; have h := hbd p.1 hpS.1 p.2
      exact abs_sub_le_iff.mpr ⟨by linarith [h.1.2, h.2.1], by linarith [h.1.1, h.2.2]⟩
    · rw [Set.indicator_of_notMem hpK]; rcases lt_or_ge p.2 a with hlt | hge
      · have h0 := (htail p.1 hpS.1).1 p.2 hlt; simp [h0.1, h0.2]
      · have h1 := (htail p.1 hpS.1).2 p.2
          (by by_contra hlt'; exact hpK ⟨hpS.1, hge, le_of_not_ge hlt'⟩)
        simp [h1.1, h1.2]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |F₁ p.1 p.2 - F₂ p.1 p.2|)
      (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) :=
    (continuous_abs.measurable.comp (hF₁_m.sub hF₂_m)).aestronglyMeasurable.congr
      ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
        fun p hpS ↦ by simp [hpS.1.1])
  exact ⟨hbound.mono' hmeas hae, hae⟩

private lemma measurable_if_limitCDF {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {X : ℝ → ℝ → ℝ} (hF_lip : ∀ t ≥ 0, LipschitzWith 1 (limitCDF X t))
    (hX_time : ∀ t ≥ 0, ∀ s ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, |X t z - X s z| ≤ vmax v * |t - s|) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then limitCDF X p.1 p.2 else 0) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ limitCDF X p.1 p.2) (Ici 0 ×ˢ univ) := by
    rw [Metric.continuousOn_iff]; intro p hp ε hε
    refine ⟨ε / (vmax v + 2), div_pos hε (by linarith [hv.vmax_pos]), fun q hq hd ↦ ?_⟩
    rw [Prod.dist_eq] at hd
    have hdt : |q.1 - p.1| < ε / (vmax v + 2) := (le_max_left _ _).trans_lt hd
    have hdx : |q.2 - p.2| < ε / (vmax v + 2) := (le_max_right _ _).trans_lt hd
    have hdiff : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ ξ₁ ξ₂ : ℝ,
        limitCDF X t₁ ξ₁ - limitCDF X t₂ ξ₂ ≤ vmax v * |t₁ - t₂| + |ξ₁ - ξ₂| :=
      fun t₁ ht₁ t₂ ht₂ ξ₁ ξ₂ ↦ by
      have hfin : volume {z ∈ Icc (0 : ℝ) 1 | X t₂ z ≤ ξ₁ + vmax v * |t₁ - t₂|} ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono fun _ hz ↦ hz.1)
      have hle1 : limitCDF X t₁ ξ₁ ≤ limitCDF X t₂ (ξ₁ + vmax v * |t₁ - t₂|) :=
        ENNReal.toReal_mono hfin (measure_mono fun z ⟨hzI, hz1⟩ ↦ ⟨hzI, by
          have htm := (abs_le.mp (hX_time t₂ ht₂ t₁ ht₁ z hzI)).2
          rw [abs_sub_comm] at htm; linarith⟩)
      have hle2 := (hF_lip t₂ ht₂).dist_le_mul (ξ₁ + vmax v * |t₁ - t₂|) ξ₂
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hle2
      have hle3 : |(ξ₁ + vmax v * |t₁ - t₂|) - ξ₂| ≤ vmax v * |t₁ - t₂| + |ξ₁ - ξ₂| := by
        rw [show (ξ₁ + vmax v * |t₁ - t₂|) - ξ₂ = (ξ₁ - ξ₂) + vmax v * |t₁ - t₂| by ring]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_of_nonneg (mul_nonneg hv.vmax_pos.le (abs_nonneg _)), add_comm])
      linarith [(abs_le.mp hle2).2]
    have h1 := hdiff q.1 hq.1 p.1 hp.1 q.2 p.2; have h2 := hdiff p.1 hp.1 q.1 hq.1 p.2 q.2
    rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2] at h2
    have hmul : vmax v * |q.1 - p.1| + |q.2 - p.2| < (vmax v + 1) * (ε / (vmax v + 2)) := by
      have := mul_le_mul_of_nonneg_left hdt.le hv.vmax_pos.le; nlinarith
    have hle_eps : (vmax v + 1) * (ε / (vmax v + 2)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith [hv.vmax_pos])]; nlinarith [hv.vmax_pos]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ limitCDF X (max 0 p.1) p.2) :=
    hcont.comp_continuous ((continuous_const.max continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨le_max_left 0 p.1, mem_univ _⟩
  rw [show (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then limitCDF X p.1 p.2 else 0) =
      fun p : ℝ × ℝ ↦ if p.1 ∈ Ici (0 : ℝ) then limitCDF X (max 0 p.1) p.2 else 0 from by
    ext p; by_cases hp : 0 ≤ p.1 <;> simp [hp]]
  exact Measurable.ite (measurable_fst measurableSet_Ici) hg_cont.measurable measurable_zero

private lemma tendsto_integral_wasserstein1_emp_eul {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ} (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_pos : ∀ k, 0 < φ k) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun k ↦ ∫ t in Icc 0 T,
      wasserstein1 (empiricalMeasure (φ k) (x (φ k)) t) (eulerianMeasure (φ k) (x (φ k)) t))
      atTop (𝓝 0) := by
  let C : ℝ := max 0 (sSup K + T * vmax v - sInf K)
  have hlim : Tendsto (fun k ↦ T * C / (2 * (φ k : ℝ))) atTop (𝓝 0) := by
    rw [show (fun k ↦ T * C / (2 * (φ k : ℝ))) =
      fun k ↦ (T * C / 2) * (1 / (φ k : ℝ)) by ext k; ring]
    simpa using
      (tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).const_mul (T * C / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ wasserstein1_nonneg _ _) fun k ↦ ?_
  calc ∫ t in Icc 0 T,
        wasserstein1 (empiricalMeasure (φ k) (x (φ k)) t) (eulerianMeasure (φ k) (x (φ k)) t)
      ≤ ∫ _ in Icc 0 T, C / (2 * (φ k : ℝ)) := setIntegral_mono_on
        (((((hx (φ k) (hφ_pos k)).continuousOn_coord (.last (φ k))).sub
          ((hx (φ k) (hφ_pos k)).continuousOn_coord 0)).div_const _).mono Icc_subset_Ici_self
            |>.integrableOn_Icc.congr_fun (fun t ht ↦
              (wasserstein1_empiricalMeasure_eulerianMeasure (hφ_pos k)
                ((hx (φ k) (hφ_pos k)).strictMono ht.1)).symm) measurableSet_Icc)
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc fun t ht ↦ by
        rw [wasserstein1_empiricalMeasure_eulerianMeasure (hφ_pos k)
          ((hx (φ k) (hφ_pos k)).strictMono ht.1)]
        have hfl := first_last_mem_Icc_of_mem_supportSetKT hv hK (hx (φ k) (hφ_pos k)) ht
        exact div_le_div_of_nonneg_right ((by linarith : x (φ k) t (.last (φ k)) -
          x (φ k) t 0 ≤ sSup K + T * vmax v - sInf K).trans (le_max_right 0 _)) (by positivity)
    _ = T * C / (2 * (φ k : ℝ)) := by simp [Real.volume_real_Icc, hT]; ring

private lemma tendsto_eLpNorm_one_pseudoInverse {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ} (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {σ diag : ℕ → ℕ} (hσ_mono : StrictMono σ) (hσ_pos : ∀ n, 0 < σ n)
    (hdiag_mono : StrictMono diag) {X : ℝ → ℝ → ℝ}
    (hX_meas : Measurable (fun p : ℝ × ℝ ↦ X p.1 p.2))
    (hconv_X : ∀ t ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ xExt x (σ (diag k)) t z) atTop (𝓝 (X t z)))
    (hX_bd : ∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ z ∈ Icc (0 : ℝ) 1,
      sInf K ≤ X t z ∧ X t z ≤ sSup K + T * vmax v) {T : ℝ} (hT : 0 ≤ T) :
    let φ : ℕ → ℕ := fun k ↦ σ (diag k)
    Tendsto (fun k ↦ eLpNorm (fun p : ℝ × ℝ ↦
        pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1
        (volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun p : ℝ × ℝ ↦
        pseudoInverse (empiricalMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1
        (volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1))) atTop (𝓝 0) := by
  let φ := fun k ↦ σ (diag k); have hφ_pos : ∀ k, 0 < φ k := fun k ↦ hσ_pos (diag k)
  let μ := volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1); let B := max |sInf K| |sSup K + T * vmax v|
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Icc_prod_lt_top ..⟩
  let fE k (p : ℝ × ℝ) := pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2
  let fD k (p : ℝ × ℝ) := pseudoInverse (empiricalMeasure (φ k) (x (φ k)) p.1) p.2
  have hdom : Integrable (fun _ : ℝ × ℝ ↦ 2 * B) μ := integrable_const _
  have hae_E : ∀ k, (fun p ↦ fE k p - X p.1 p.2) =ᵐ[μ] fun p ↦ xExt x (φ k) p.1 p.2 - X p.1 p.2 :=
    fun k ↦ (ae_snd_mem_Ioc_of_Icc_prod T).mono fun p hp ↦ by
      dsimp only [fE]; rw [xExt_eq_pseudoInverse hx (hφ_pos k) hp.1.1 hp.2]
  have hbd_E : ∀ k, ∀ᵐ p ∂μ, ‖xExt x (φ k) p.1 p.2 - X p.1 p.2‖ ≤ 2 * B := fun k ↦
    (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hpS ↦ by
      have h1 := abs_le_max_abs_abs (xExt_bounds hv hK hx (hφ_pos k) hpS.1 hpS.2).1
        (xExt_bounds hv hK hx (hφ_pos k) hpS.1 hpS.2).2
      have h2 := abs_le_max_abs_abs (hX_bd T hT p.1 hpS.1 p.2 hpS.2).1
        (hX_bd T hT p.1 hpS.1 p.2 hpS.2).2
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)
  have hE_meas : ∀ k, AEStronglyMeasurable (fun p ↦ fE k p - X p.1 p.2) μ := fun k ↦
    ((measurable_xExt hx (hφ_pos k)).sub hX_meas).aestronglyMeasurable.congr (hae_E k).symm
  have hE_conv : Tendsto (fun k ↦ eLpNorm (fun p ↦ fE k p - X p.1 p.2) 1 μ) atTop (𝓝 0) := by
    refine TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_integral_norm_sub
      (Eventually.of_forall fun k ↦ hdom.mono' (hE_meas k)
        (((hbd_E k).and (hae_E k)).mono fun p ⟨hb, heq⟩ ↦ by
          dsimp only [Pi.sub_apply] at heq ⊢; rwa [heq])) ?_
    have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B)
      (f := fun _ : ℝ × ℝ ↦ (0 : ℝ)) (F := fun k (p : ℝ × ℝ) ↦ ‖xExt x (φ k) p.1 p.2 - X p.1 p.2‖)
      (fun k ↦ ((measurable_xExt hx (hφ_pos k)).sub hX_meas).norm.aestronglyMeasurable) hdom
      (fun k ↦ (hbd_E k).mono fun p hb ↦ by simpa using hb)
      ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hpS ↦ by
        simpa [φ] using ((hconv_X p.1 hpS.1.1 p.2 hpS.2).sub_const (X p.1 p.2)).norm)
    rw [show (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂μ by simp]
    exact ht.congr fun k ↦ integral_congr_ae
      ((hae_E k).mono fun p heq ↦ by dsimp only at heq ⊢; rw [heq])
  have hae_DE : ∀ k, (fun p : ℝ × ℝ ↦ (if 0 ≤ p.1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 then fD k p else 0) -
      xExt x (φ k) p.1 p.2) =ᵐ[μ] fun p ↦ fD k p - fE k p := fun k ↦
    (ae_snd_mem_Ioc_of_Icc_prod T).mono fun p hp ↦ by
      dsimp only [fD, fE]; rw [xExt_eq_pseudoInverse hx (hφ_pos k) hp.1.1 hp.2]
      simp [hp.1.1, hp.2.1, hp.2.2]
  have hDE_meas : ∀ k, AEStronglyMeasurable (fun p ↦ fD k p - fE k p) μ := fun k ↦
    ((measurable_pseudoInverse_empiricalMeasure hx (φ k) (hφ_pos k)).sub
      (measurable_xExt hx (hφ_pos k))).aestronglyMeasurable.congr (hae_DE k)
  have hDE_int : ∀ k, Integrable (fun p ↦ |fD k p - fE k p|) μ := fun k ↦ hdom.mono'
    ((continuous_abs.measurable.comp ((measurable_pseudoInverse_empiricalMeasure hx (φ k)
      (hφ_pos k)).sub (measurable_xExt hx (hφ_pos k)))).aestronglyMeasurable.congr
      ((hae_DE k).fun_comp abs))
    ((ae_snd_mem_Ioc_of_Icc_prod T).mono fun p hp ↦ by
      have hD := pseudoInverse_empiricalMeasure_mem_Icc hv hK hx (hφ_pos k) hp.1 hp.2
      have hE := xExt_bounds hv hK hx (hφ_pos k) hp.1 (Ioc_subset_Icc_self hp.2)
      rw [xExt_eq_pseudoInverse hx (hφ_pos k) hp.1.1 hp.2] at hE
      have hbD := abs_le_max_abs_abs hD.1 hD.2; have hbE := abs_le_max_abs_abs hE.1 hE.2
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact (abs_sub _ _).trans (by linarith))
  have hDE_eLp : Tendsto (fun k ↦ eLpNorm (fun p ↦ fD k p - fE k p) 1 μ) atTop (𝓝 0) := by
    have heq : ∀ k, eLpNorm (fun p ↦ fD k p - fE k p) 1 μ = ENNReal.ofReal (∫ t in Icc 0 T,
        wasserstein1 (empiricalMeasure (φ k) (x (φ k)) t) (eulerianMeasure (φ k) (x (φ k)) t)) :=
      fun k ↦ by
        rw [eLpNorm_one_eq_lintegral_eNorm (hDE_meas k), ← ofReal_integral_norm_eq_lintegral_eNorm
          ((hDE_int k).mono' (hDE_meas k) (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).le))]
        congr 1
        have h_on : IntegrableOn (fun p ↦ |fD k p - fE k p|) (Icc 0 T ×ˢ Icc (0 : ℝ) 1)
            (volume.prod volume) := by rw [← Measure.volume_eq_prod]; exact hDE_int k
        rw [show ∫ p, ‖fD k p - fE k p‖ ∂μ = ∫ p in Icc 0 T ×ˢ Icc (0 : ℝ) 1,
            |fD k p - fE k p| ∂(volume.prod volume) from by
          simp [μ, Measure.volume_eq_prod, Real.norm_eq_abs], setIntegral_prod _ h_on]
        exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦
          (wasserstein1_eq_setIntegral_abs_pseudoInverse_sub
            (isCompactProbMeasure_empiricalMeasure (hφ_pos k) (x (φ k)) t)
            (isCompactProbMeasure_eulerianMeasure (hφ_pos k) (x (φ k)) t
              ((hx (φ k) (hφ_pos k)).strictMono ht.1))).symm
    simp_rw [heq]; simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_integral_wasserstein1_emp_eul hv hK hx (hσ_mono.comp hdiag_mono) hφ_pos hT)
  refine ⟨hE_conv, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hDE_eLp.add hE_conv) (fun _ ↦ bot_le) fun k ↦ ?_⟩
  change eLpNorm (fun p ↦ fD k p - X p.1 p.2) 1 μ ≤ _
  rw [show (fun p ↦ fD k p - X p.1 p.2) = (fun p ↦ fD k p - fE k p) + (fun p ↦ fE k p - X p.1 p.2)
    from by ext p; simp]
  exact eLpNorm_add_le
    (f := fun p ↦ fD k p - fE k p) (g := fun p ↦ fE k p - X p.1 p.2) (μ := μ) le_rfl

private lemma measureReal_Ioo_sep (P : ℝ → Prop) [DecidablePred P] (hP : MeasurableSet {z | P z}) :
    (volume {z ∈ Ioo (0 : ℝ) 1 | P z}).toReal =
      ∫ z in Ioo (0 : ℝ) 1, if P z then (1 : ℝ) else 0 := by
  rw [show (fun z ↦ if P z then (1 : ℝ) else 0) = indicator {z | P z} (fun _ ↦ (1 : ℝ)) from
    by ext z; simp [Set.indicator_apply], setIntegral_indicator hP, setIntegral_const, smul_eq_mul,
    mul_one, measureReal_def, show {z ∈ Ioo (0 : ℝ) 1 | P z} = Ioo (0 : ℝ) 1 ∩ {z | P z} from rfl]

private lemma tendsto_cumulDist_eulerian_ptwise {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {σ diag : ℕ → ℕ} (hσ_pos : ∀ n, 0 < σ n) {X : ℝ → ℝ → ℝ}
    (hX_meas : Measurable (fun p : ℝ × ℝ ↦ X p.1 p.2))
    (hconv_X : ∀ t ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ xExt x (σ (diag k)) t z) atTop (𝓝 (X t z)))
    (hX_growth : ∀ t ≥ 0, ∀ z₁ ∈ Ioo (0 : ℝ) 1, ∀ z₂ ∈ Ioo (0 : ℝ) 1, z₁ ≤ z₂ →
      z₂ - z₁ ≤ X t z₂ - X t z₁) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    Tendsto (fun k ↦ cumulDist (eulerianMeasure (σ (diag k)) (x (σ (diag k))) t) ξ)
      atTop (𝓝 (limitCDF X t ξ)) := by
  classical
  have hEq_k : ∀ k, cumulDist (eulerianMeasure (σ (diag k)) (x (σ (diag k))) t) ξ =
      ∫ z in Ioo (0 : ℝ) 1, if xExt x (σ (diag k)) t z ≤ ξ then (1 : ℝ) else 0 := fun k ↦ by
    have hpos := hσ_pos (diag k)
    have := isProbabilityMeasure_eulerianMeasure hpos (x (σ (diag k))) t ((hx _ hpos).strictMono ht)
    have heq : (eulerianMeasure (σ (diag k)) (x (σ (diag k))) t).quantile ⁻¹' Iic ξ ∩ Ioo 0 1 =
        {z ∈ Ioo (0 : ℝ) 1 | xExt x (σ (diag k)) t z ≤ ξ} := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, and_comm]
      exact and_congr_right fun hz ↦ by
        rw [xExt_eq_pseudoInverse hx hpos ht ⟨hz.1, hz.2.le⟩, pseudoInverse_eq_quantile]
    rw [cumulDist_eq_measureReal_Iic,
      ← Measure.map_quantile_volume_Ioo (eulerianMeasure (σ (diag k)) (x (σ (diag k))) t),
      measureReal_def, Measure.map_apply (Measure.measurable_quantile _) measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (Measure.measurable_quantile _)), heq]
    exact measureReal_Ioo_sep _ (measurableSet_le
      ((measurable_xExt hx hpos).comp (measurable_const.prodMk measurable_id)) measurable_const)
  have hEq_lim : limitCDF X t ξ = ∫ z in Ioo (0 : ℝ) 1, if X t z ≤ ξ then (1 : ℝ) else 0 := by
    rw [limitCDF_apply, volume_Icc_sep_eq_Ioo_sep]
    exact measureReal_Ioo_sep _
      (measurableSet_le (hX_meas.comp (measurable_const.prodMk measurable_id)) measurable_const)
  have hSeq : {z ∈ Ioo (0 : ℝ) 1 | X t z = ξ}.Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦ by
    wlog hle : z₁ ≤ z₂ generalizing z₁ z₂ with H; · exact (H z₂ hz₂ z₁ hz₁ (le_of_not_ge hle)).symm
    linarith [hX_growth t ht z₁ hz₁.1 z₂ hz₂.1 hle, hz₁.2, hz₂.2]
  have hSeq_null : volume.restrict (Ioo (0 : ℝ) 1) {z ∈ Ioo (0 : ℝ) 1 | X t z = ξ} = 0 :=
    le_antisymm
      ((Measure.restrict_apply_le _ _).trans_eq (hSeq.countable.measure_zero volume)) bot_le
  simp_rw [hEq_k]; rw [hEq_lim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun k ↦ (Measurable.ite
    (measurableSet_le ((measurable_xExt hx (hσ_pos (diag k))).comp
      (measurable_const.prodMk measurable_id)) measurable_const)
    measurable_const measurable_zero).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ Eventually.of_forall fun z ↦ by split_ifs <;> simp) ?_
  filter_upwards [compl_mem_ae_iff.mpr hSeq_null, ae_restrict_mem measurableSet_Ioo] with z hne hz
  have hlim := hconv_X t ht z (Ioo_subset_Icc_self hz)
  rcases lt_or_gt_of_ne (fun heq ↦ hne ⟨hz, heq⟩) with hlt | hgt
  · exact tendsto_const_nhds.congr'
      ((hlim.eventually (eventually_lt_nhds hlt)).mono fun k hk ↦ by simp [hk.le, hlt.le])
  · exact tendsto_const_nhds.congr' ((hlim.eventually (eventually_gt_nhds hgt)).mono
      fun k hk ↦ by simp [not_le.mpr hk, not_le.mpr hgt])

private lemma tendstoL1LocSpaceTime_of_tendsto_integral_univ {F_k : ℕ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hF_k_m : ∀ k, Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then F_k k p.1 p.2 else 0))
    (hF_m : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then F p.1 p.2 else 0))
    (h_int : ∀ T ≥ 0, ∀ k, IntegrableOn (fun p : ℝ × ℝ ↦ |F_k k p.1 p.2 - F p.1 p.2|)
      (Icc 0 T ×ˢ (univ : Set ℝ)) volume)
    (h_conv : ∀ T ≥ 0, Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
      |F_k k p.1 p.2 - F p.1 p.2|) atTop (𝓝 0)) : TendstoL1LocSpaceTime F_k F := by
  rw [tendstoL1LocSpaceTime_iff]; intro T hT Kc hKc
  refine TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_integral_norm_sub
    (Eventually.of_forall fun k ↦
      ((h_int T hT k).mono_set (prod_mono le_rfl (subset_univ Kc))).mono'
      (((hF_k_m k).sub hF_m).aestronglyMeasurable.congr ((ae_restrict_mem (measurableSet_Icc.prod
        hKc.measurableSet)).mono fun p hp ↦ by simp [hp.1.1]))
      (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).le))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h_conv T hT)
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ by
      simp_rw [Real.norm_eq_abs]
      exact setIntegral_mono_set (h_int T hT k) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ hp ↦ ⟨hp.1, trivial⟩))

/-- Subsequence compactness along an arbitrary strictly increasing index sequence $\sigma$ for the
Eulerian and empirical pseudo-inverses and cumulative distributions (Proposition 3.8). -/
theorem exists_subsubseq_tendsto_pseudoInverse_and_cumulDist {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {σ : ℕ → ℕ} (hσ_mono : StrictMono σ) (hσ_pos : ∀ k, 0 < σ k) :
    ∃ (τ : ℕ → ℕ) (X : ℝ → ℝ → ℝ),
      let φ : ℕ → ℕ := fun k ↦ σ (τ k)
      StrictMono τ ∧ Measurable (fun p : ℝ × ℝ ↦ X p.1 p.2) ∧
      (∀ t ≥ 0, ∀ z₁ ∈ Ioo (0 : ℝ) 1, ∀ z₂ ∈ Ioo (0 : ℝ) 1, z₁ ≤ z₂ →
        z₂ - z₁ ≤ X t z₂ - X t z₁) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, |X t z - X s z| ≤ vmax v * |t - s|) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ z ∈ Icc (0 : ℝ) 1,
        sInf K ≤ X t z ∧ X t z ≤ sSup K + T * vmax v) ∧
      (∀ t ≥ 0, LipschitzWith 1 (limitCDF X t)) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T,
        (∀ ξ < sInf K, limitCDF X t ξ = 0) ∧
        (∀ ξ ≥ sSup K + T * vmax v, limitCDF X t ξ = 1)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ eLpNorm (fun p : ℝ × ℝ ↦
          pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1
          (volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1))) atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ eLpNorm (fun p : ℝ × ℝ ↦
          pseudoInverse (empiricalMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1
          (volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1))) atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |cumulDist (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - limitCDF X p.1 p.2|)
          atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |cumulDist (empiricalMeasure (φ k) (x (φ k)) p.1) p.2 - limitCDF X p.1 p.2|)
          atTop (𝓝 0)) ∧
      TendstoL1LocSpaceTime (fun k t ξ ↦ cumulDist (eulerianMeasure (φ k) (x (φ k)) t) ξ)
        (limitCDF X) ∧
      TendstoL1LocSpaceTime (fun k t ξ ↦ cumulDist (empiricalMeasure (φ k) (x (φ k)) t) ξ)
        (limitCDF X) := by
  obtain ⟨diag, X, hdiag_mono, hX_meas, hconv_X⟩ := exists_subseq_tendsto_xExt hv hK hx hσ_pos
  let φ := fun k ↦ σ (diag k); have hφ_pos : ∀ k, 0 < φ k := fun k ↦ hσ_pos (diag k)
  have hX_growth : ∀ t ≥ 0, ∀ z₁ ∈ Ioo (0 : ℝ) 1, ∀ z₂ ∈ Ioo (0 : ℝ) 1, z₁ ≤ z₂ →
      z₂ - z₁ ≤ X t z₂ - X t z₁ := fun t ht z₁ hz₁ z₂ hz₂ hz₁₂ ↦
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((hconv_X t ht z₂ (Ioo_subset_Icc_self hz₂)).sub (hconv_X t ht z₁ (Ioo_subset_Icc_self hz₁)))
      fun k ↦ by
        rw [xExt_eq_pseudoInverse hx (hφ_pos k) ht ⟨hz₁.1, hz₁.2.le⟩,
          xExt_eq_pseudoInverse hx (hφ_pos k) ht ⟨hz₂.1, hz₂.2.le⟩]
        exact sub_le_pseudoInverse_eulerianMeasure_sub (hφ_pos k)
          ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ k) (hφ_pos k)).gap_ge ht))
          hz₁.1 hz₁₂ hz₂.2.le
  have hX_time : ∀ t ≥ 0, ∀ s ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, |X t z - X s z| ≤ vmax v * |t - s| :=
    fun t ht s hs z hz ↦ le_of_tendsto_of_tendsto' ((hconv_X t ht z hz).sub (hconv_X s hs z hz)).abs
      tendsto_const_nhds fun k ↦ abs_xExt_sub_le hv hx (hφ_pos k) ht hs hz
  have hX_bd : ∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ z ∈ Icc (0 : ℝ) 1,
      sInf K ≤ X t z ∧ X t z ≤ sSup K + T * vmax v := fun T _ t ht z hz ↦
    ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hconv_X t ht.1 z hz) fun k ↦
        (xExt_bounds hv hK hx (hφ_pos k) ht hz).1,
      le_of_tendsto_of_tendsto' (hconv_X t ht.1 z hz) tendsto_const_nhds fun k ↦
        (xExt_bounds hv hK hx (hφ_pos k) ht hz).2⟩
  have hF_lip : ∀ t ≥ 0, LipschitzWith 1 (limitCDF X t) := fun t ht ↦
    lipschitzWith_one_limitCDF (hX_growth t ht)
  have hF_tail : ∀ T ≥ 0, ∀ t ∈ Icc 0 T,
      (∀ ξ < sInf K, limitCDF X t ξ = 0) ∧ (∀ ξ ≥ sSup K + T * vmax v, limitCDF X t ξ = 1) :=
    fun T hT t ht ↦ ⟨fun ξ hξ ↦ limitCDF_eq_zero_of_lt
        (fun z hz ↦ (hX_bd T hT t ht z (Ioo_subset_Icc_self hz)).1) hξ,
      fun ξ hξ ↦ limitCDF_eq_one_of_le
        (fun z hz ↦ (hX_bd T hT t ht z (Ioo_subset_Icc_self hz)).2) hξ⟩
  have hF_meas := measurable_if_limitCDF hv hF_lip hX_time
  let FE k t ξ := cumulDist (eulerianMeasure (φ k) (x (φ k)) t) ξ
  let FD k t ξ := cumulDist (empiricalMeasure (φ k) (x (φ k)) t) ξ
  have hprob : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ ξ, cumulDist μ ξ ∈ Icc (0 : ℝ) 1 :=
    fun μ _ ξ ↦ ⟨cumulDist_apply μ ξ ▸ cdf_nonneg μ ξ, cumulDist_apply μ ξ ▸ cdf_le_one μ ξ⟩
  have hE_p : ∀ T ≥ 0, ∀ k, IntegrableOn (fun p : ℝ × ℝ ↦ |FE k p.1 p.2 - limitCDF X p.1 p.2|)
      (Icc 0 T ×ˢ (univ : Set ℝ)) volume ∧
      ∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))),
        ‖|FE k p.1 p.2 - limitCDF X p.1 p.2|‖ ≤
          ((Icc 0 T ×ˢ Icc (sInf K) (sSup K + T * vmax v)).indicator (fun _ ↦ 1)) p := fun T hT k ↦
    integrableOn_abs_sub_of_tail (measurable_cumulDist_eulerianMeasure hx (φ k) (hφ_pos k))
      hF_meas (fun t ht ξ ↦ ⟨hprob _ (isProbabilityMeasure_eulerianMeasure (hφ_pos k) _ _
          ((hx (φ k) (hφ_pos k)).strictMono ht.1)) ξ, limitCDF_nonneg X t ξ, limitCDF_le_one X t ξ⟩)
      (fun t ht ↦ ⟨fun ξ hξ ↦ ⟨(hK.cumulDist_eq_zero_of_lt hv hx (hφ_pos k) ht hξ).1,
          (hF_tail T hT t ht).1 ξ hξ⟩,
        fun ξ hξ ↦ ⟨(hK.cumulDist_eq_one_of_le hv hx (hφ_pos k) ht hξ).1,
          (hF_tail T hT t ht).2 ξ hξ⟩⟩)
  have hF_E_conv : ∀ T ≥ 0, Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
      |FE k p.1 p.2 - limitCDF X p.1 p.2|) atTop (𝓝 0) := fun T hT ↦ by
    have hbound : Integrable ((Icc 0 T ×ˢ Icc (sInf K) (sSup K + T * vmax v)).indicator
        (fun _ ↦ (1 : ℝ))) (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) :=
      (integrableOn_const (measure_Icc_prod_lt_top 0 T (sInf K) (sSup K + T * vmax v)).ne)
        |>.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc) |>.restrict
    conv_rhs => rw [show (0 : ℝ) =
      ∫ _ : ℝ × ℝ, (0 : ℝ) ∂(volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) by simp]
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ((continuous_abs.measurable.comp
      ((measurable_cumulDist_eulerianMeasure hx (φ k) (hφ_pos k)).sub hF_meas)).aestronglyMeasurable
      |>.congr ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦ by
        simp [FE, hp.1.1]))) hbound (fun k ↦ (hE_p T hT k).2) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    simpa only [FE, φ, Real.norm_eq_abs, abs_abs, sub_self, abs_zero] using
      ((tendsto_cumulDist_eulerian_ptwise hx hσ_pos hX_meas hconv_X hX_growth
        hp.1.1 p.2).sub_const (limitCDF X p.1 p.2)).norm
  have hD_int : ∀ T ≥ 0, ∀ k, IntegrableOn (fun p : ℝ × ℝ ↦ |FD k p.1 p.2 - limitCDF X p.1 p.2|)
      (Icc 0 T ×ˢ (univ : Set ℝ)) volume := fun T hT k ↦
    (integrableOn_abs_sub_of_tail (measurable_cumulDist_empiricalMeasure hx (φ k) (hφ_pos k))
      hF_meas (fun t _ ξ ↦ ⟨hprob _ (isProbabilityMeasure_empiricalMeasure (hφ_pos k) _ _) ξ,
        limitCDF_nonneg X t ξ, limitCDF_le_one X t ξ⟩)
      (fun t ht ↦ ⟨fun ξ hξ ↦ ⟨(hK.cumulDist_eq_zero_of_lt hv hx (hφ_pos k) ht hξ).2,
          (hF_tail T hT t ht).1 ξ hξ⟩,
        fun ξ hξ ↦ ⟨(hK.cumulDist_eq_one_of_le hv hx (hφ_pos k) ht hξ).2,
          (hF_tail T hT t ht).2 ξ hξ⟩⟩)).1
  have hF_D_conv : ∀ T ≥ 0, Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
      |FD k p.1 p.2 - limitCDF X p.1 p.2|) atTop (𝓝 0) := fun T hT ↦ by
    have hDE_int : ∀ k, IntegrableOn (fun p : ℝ × ℝ ↦ |FD k p.1 p.2 - FE k p.1 p.2|)
        (Icc 0 T ×ˢ (univ : Set ℝ)) volume := fun k ↦
      (integrableOn_abs_sub_of_tail (measurable_cumulDist_empiricalMeasure hx (φ k) (hφ_pos k))
        (measurable_cumulDist_eulerianMeasure hx (φ k) (hφ_pos k))
        (fun t ht ξ ↦ ⟨hprob _ (isProbabilityMeasure_empiricalMeasure (hφ_pos k) _ _) ξ,
          hprob _ (isProbabilityMeasure_eulerianMeasure (hφ_pos k) _ _
            ((hx (φ k) (hφ_pos k)).strictMono ht.1)) ξ⟩)
        (fun t ht ↦ ⟨fun ξ hξ ↦ (hK.cumulDist_eq_zero_of_lt hv hx (hφ_pos k) ht hξ).symm,
          fun ξ hξ ↦ (hK.cumulDist_eq_one_of_le hv hx (hφ_pos k) ht hξ).symm⟩)).1
    have hDE_conv : Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |FD k p.1 p.2 - FE k p.1 p.2|) atTop (𝓝 0) := by
      refine (tendsto_integral_wasserstein1_emp_eul hv hK hx (hσ_mono.comp hdiag_mono) hφ_pos
        hT).congr fun k ↦ ?_
      have h_on : IntegrableOn (fun p : ℝ × ℝ ↦ |FD k p.1 p.2 - FE k p.1 p.2|)
          (Icc 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hDE_int k
      rw [Measure.volume_eq_prod, setIntegral_prod _ h_on]
      exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
        rw [setIntegral_univ]; exact wasserstein1_eq_integral_abs_cumulDist_sub
          (isCompactProbMeasure_empiricalMeasure (hφ_pos k) (x (φ k)) t)
          (isCompactProbMeasure_eulerianMeasure (hφ_pos k) (x (φ k)) t
            ((hx (φ k) (hφ_pos k)).strictMono ht.1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hDE_conv.add (hF_E_conv T hT))
      (fun _ ↦ setIntegral_nonneg (measurableSet_Icc.prod MeasurableSet.univ)
        fun _ _ ↦ abs_nonneg _) fun k ↦ ?_
    rw [← integral_add (hDE_int k) (hE_p T hT k).1]
    exact setIntegral_mono_on (hD_int T hT k) ((hDE_int k).add (hE_p T hT k).1)
      (measurableSet_Icc.prod MeasurableSet.univ) fun p _ ↦ abs_sub_le _ (FE k p.1 p.2) _
  exact ⟨diag, X, hdiag_mono, hX_meas, hX_growth, hX_time, hX_bd, hF_lip, hF_tail,
    fun T hT ↦ (tendsto_eLpNorm_one_pseudoInverse hv hK hx hσ_mono hσ_pos hdiag_mono
      hX_meas hconv_X hX_bd hT).1,
    fun T hT ↦ (tendsto_eLpNorm_one_pseudoInverse hv hK hx hσ_mono hσ_pos hdiag_mono
      hX_meas hconv_X hX_bd hT).2,
    hF_E_conv, hF_D_conv,
    tendstoL1LocSpaceTime_of_tendsto_integral_univ
      (fun k ↦ measurable_cumulDist_eulerianMeasure hx (φ k) (hφ_pos k))
      hF_meas (fun T hT k ↦ (hE_p T hT k).1) hF_E_conv,
    tendstoL1LocSpaceTime_of_tendsto_integral_univ
      (fun k ↦ measurable_cumulDist_empiricalMeasure hx (φ k) (hφ_pos k)) hF_meas hD_int hF_D_conv⟩

/-- Subsequence compactness for the Eulerian and empirical pseudo-inverses and cumulative
distributions (Proposition 3.8). -/
theorem exists_subseq_tendsto_pseudoInverse_and_cumulDist {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) :
    ∃ (φ : ℕ → ℕ) (X : ℝ → ℝ → ℝ),
      StrictMono φ ∧ (∀ k, 0 < φ k) ∧
      Measurable (fun p : ℝ × ℝ ↦ X p.1 p.2) ∧
      (∀ t ≥ 0, ∀ z₁ ∈ Ioo (0 : ℝ) 1, ∀ z₂ ∈ Ioo (0 : ℝ) 1, z₁ ≤ z₂ →
        z₂ - z₁ ≤ X t z₂ - X t z₁) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, |X t z - X s z| ≤ vmax v * |t - s|) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ z ∈ Icc (0 : ℝ) 1,
        sInf K ≤ X t z ∧ X t z ≤ sSup K + T * vmax v) ∧
      (∀ t ≥ 0, LipschitzWith 1 (limitCDF X t)) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T,
        (∀ ξ < sInf K, limitCDF X t ξ = 0) ∧
        (∀ ξ ≥ sSup K + T * vmax v, limitCDF X t ξ = 1)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ eLpNorm (fun p : ℝ × ℝ ↦
          pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1
          (volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1))) atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ eLpNorm (fun p : ℝ × ℝ ↦
          pseudoInverse (empiricalMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1
          (volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1))) atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |cumulDist (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - limitCDF X p.1 p.2|)
          atTop (𝓝 0)) ∧
      (∀ T ≥ 0,
        Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |cumulDist (empiricalMeasure (φ k) (x (φ k)) p.1) p.2 - limitCDF X p.1 p.2|)
          atTop (𝓝 0)) ∧
      TendstoL1LocSpaceTime (fun k t ξ ↦ cumulDist (eulerianMeasure (φ k) (x (φ k)) t) ξ)
        (limitCDF X) ∧
      TendstoL1LocSpaceTime (fun k t ξ ↦ cumulDist (empiricalMeasure (φ k) (x (φ k)) t) ξ)
        (limitCDF X) := by
  obtain ⟨τ, X, hτ, hX⟩ := exists_subsubseq_tendsto_pseudoInverse_and_cumulDist hv hK hx
    (σ := fun k ↦ k + 1) (fun _ _ hab ↦ Nat.add_lt_add_right hab 1) (fun _ ↦ Nat.succ_pos _)
  exact ⟨fun k ↦ τ k + 1, X, fun _ _ hab ↦ Nat.add_lt_add_right (hτ hab) 1,
    fun _ ↦ Nat.succ_pos _, hX⟩

end Papers.arxiv_2403_11526
