/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita Dimpho Ramabulana, "On the Existence
   of an Extremal Function for the Delsarte Extremal Problem", arXiv:2407.04410,
   https://arxiv.org/abs/2407.04410v5. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.CompactConvergence
public import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.ContinuousModification
public import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.IntegrallyPosDef
public import Papers.arxiv_2407_04410.DelsarteClass

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

/-!
# Existence of an Extremal Function on $\sigma$-Compact LCA Groups

This module formalizes Lemma 4, Lemma 5,
Theorem 6, Lemma 7 (`\label{mazur}`, Mazur's lemma), and
Theorem 8 from Mita Dimpho Ramabulana, *On the Existence of an
Extremal Function for the Delsarte Extremal Problem* (`arXiv:2407.04410`, lines 246–441):

1. **Integral inequality for convolution with normalized indicator
   (`norm_sub_addGroupConv_indicator_sq_le`)**: Lemma 4, reproducing
   Sasvári Theorem 1.4.3.
2. **Compact-uniform convergence of convolutions
   (`tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le`)**: Lemma 5, adapting
   Sasvári Lemma 1.5.1 to $L^2(G)$.
3. **Compact-uniform convergence of positive-definite functions
   (`tendstoUniformlyOn_of_tendsto_weak_L2`, `tendstoUniformlyOn_real_of_tendsto_weak_L2`)**:
   Theorem 6, adapting Raikov--Sasvári Theorem 1.5.2 to weak
   $L^2(G)$ convergence with $f_n(0) \to f(0)$.
4. **Mazur's lemma (`exists_mem_convexHull_tendsto_of_tendsto_weak`)**: Lemma 7,
   extracting strongly convergent forward convex combinations from a weakly convergent sequence in
   a real Banach space.
5. **Existence and compact-uniform approximation on $\sigma$-compact LCA groups
   (`exists_extremal_of_sigmaCompact`)**: Theorem 8, proving that if
   $G$ is a $\sigma$-compact LCA group and $\Omega \subseteq G$ is a closed neighborhood of $0$
   with finite Haar measure, there exists an extremal function $f \in \mathcal{G}_G(\Omega)$ and a
   $\mathcal{D}_G(\Omega)$-extremal sequence $(f_n)_{n \in \mathbb{N}}$ converging to $f$ uniformly
   on compact subsets of $G$.

## Main declarations

* `Papers.arxiv_2407_04410.norm_sub_addGroupConv_indicator_sq_le`.
* `Papers.arxiv_2407_04410.tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le`.
* `Papers.arxiv_2407_04410.tendstoUniformlyOn_of_tendsto_weak_L2`,
  `Papers.arxiv_2407_04410.tendstoUniformlyOn_real_of_tendsto_weak_L2`.
* `Papers.arxiv_2407_04410.exists_mem_convexHull_tendsto_of_tendsto_weak`.
* `Papers.arxiv_2407_04410.exists_extremal_of_sigmaCompact`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.04410`, lines 246–441):
* Lemma 4: `norm_sub_addGroupConv_indicator_sq_le`.
* Lemma 5: `tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le`.
* Theorem 6: `tendstoUniformlyOn_of_tendsto_weak_L2` and
  `tendstoUniformlyOn_real_of_tendsto_weak_L2`.
* Lemma 7: `exists_mem_convexHull_tendsto_of_tendsto_weak`.
* Theorem 8: `exists_extremal_of_sigmaCompact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04410

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Pointwise Topology

/-! ### 1. Lemma 4, Lemma 5, and Theorem 6 (Compact-uniform convergence criteria) -/

section ConvergenceCriteria

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- **Lemma 4 (`\label{integralinequality}`, Sasvári Theorem 1.4.3).** For a continuous
positive-definite function `f : G → ℂ` and a measurable symmetric neighborhood `V` of `0` with
compact closure, setting `χ = (μ.real V)⁻¹ • V.indicator (1 : G → ℂ)`, we have
`‖f x - addGroupConv μ f χ x‖ ^ 2 ≤`
`2 * (f 0).re * (μ.real V)⁻¹ * ∫ g in V, ((f 0).re - (f g).re) ∂μ` for all `x : G`. -/
theorem norm_sub_addGroupConv_indicator_sq_le
    {f : G → ℂ} (hf_pd : TauCeti.IsPositiveDefiniteSub f) (hf_cont : Continuous f)
    {V : Set G} (hV_nhds : V ∈ 𝓝 (0 : G)) (hV_meas : MeasurableSet V)
    (hV_symm : ∀ v ∈ V, -v ∈ V) (hV_cpt : IsCompact (closure V)) (x : G) :
    ‖f x - addGroupConv μ f (((μ.real V)⁻¹ : ℂ) • V.indicator (1 : G → ℂ)) x‖ ^ 2 ≤
      2 * (f 0).re * (μ.real V)⁻¹ * ∫ g in V, ((f 0).re - (f g).re) ∂μ := by
  have heq : (((μ.real V)⁻¹ : ℂ) • V.indicator (1 : G → ℂ)) =
      V.indicator fun _ ↦ (((μ V).toReal)⁻¹ : ℂ) := by
    ext g; by_cases hg : g ∈ V <;> simp [hg, Measure.real_def]
  rw [heq]
  exact PaperLib.IsPositiveDefiniteSub.norm_sub_addGroupConv_indicator_sq_le
    hf_pd hf_cont hV_nhds hV_meas hV_symm hV_cpt x

omit [T2Space G] in
/-- **Lemma 5 (`\label{weakuniform}`, compare Sasvári Lemma 1.5.1).** If `k ∈ L²(μ)` and
`(φ n)_{n ∈ ℕ}` is an `L²(μ)`-bounded sequence converging weakly in `L²(μ)` to `φ`, then
`addGroupConv μ k (φ n)` converges to `addGroupConv μ k φ` uniformly on every compact subset `K` of
`G`. -/
theorem tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le
    {k : G → ℂ} (hk : MemLp k 2 μ) {φ : ℕ → G → ℂ} {φ₀ : G → ℂ}
    (hφ : ∀ n, MemLp (φ n) 2 μ) (hφ₀ : MemLp φ₀ 2 μ)
    {C : ℝ} (hC : ∀ n, ‖(hφ n).toLp (φ n)‖ ≤ C)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℂ (Lp ℂ 2 μ) ((hφ n).toLp (φ n)))
      atTop (𝓝 (toWeakSpace ℂ (Lp ℂ 2 μ) (hφ₀.toLp φ₀))))
    {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n ↦ addGroupConv μ k (φ n)) (addGroupConv μ k φ₀) atTop K :=
  PaperLib.MeasureTheory.tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le
    hk hφ hφ₀ hC hweak hK

omit [T2Space G] in
/-- **Theorem 6 (`\label{uniformconvergence}`, complex form).** If a sequence `(f n)_{n ∈ ℕ}` of
continuous positive-definite functions in `L²(μ)` converges weakly in `L²(μ)` to a continuous
positive-definite function `f₀ ∈ L²(μ)` and `f n 0 → f₀ 0`, then `f` converges to `f₀` uniformly
on every compact subset `K` of `G`. -/
theorem tendstoUniformlyOn_of_tendsto_weak_L2
    {f : ℕ → G → ℂ} {f₀ : G → ℂ}
    (hf_pd : ∀ n, TauCeti.IsPositiveDefiniteSub (f n)) (hf_cont : ∀ n, Continuous (f n))
    (hf₀_pd : TauCeti.IsPositiveDefiniteSub f₀) (hf₀_cont : Continuous f₀)
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℂ (Lp ℂ 2 μ) ((hf n).toLp (f n)))
      atTop (𝓝 (toWeakSpace ℂ (Lp ℂ 2 μ) (hf₀.toLp f₀))))
    (h0 : Tendsto (fun n ↦ f n 0) atTop (𝓝 (f₀ 0))) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn f f₀ atTop K :=
  PaperLib.IsPositiveDefiniteSub.tendstoUniformlyOn_of_tendsto_weak_L2
    hf_pd hf_cont hf₀_pd hf₀_cont hf hf₀ hweak h0 hK

omit [T2Space G] in
/-- **Theorem 6 (`\label{uniformconvergence}`, real-valued form).** -/
theorem tendstoUniformlyOn_real_of_tendsto_weak_L2
    {f : ℕ → G → ℝ} {f₀ : G → ℝ}
    (hf_pd : ∀ n, TauCeti.IsPositiveDefiniteSub fun x ↦ (f n x : ℂ))
    (hf_cont : ∀ n, Continuous (f n))
    (hf₀_pd : TauCeti.IsPositiveDefiniteSub fun x ↦ (f₀ x : ℂ)) (hf₀_cont : Continuous f₀)
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ) ((hf n).toLp (f n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (hf₀.toLp f₀))))
    (h0 : Tendsto (fun n ↦ f n 0) atTop (𝓝 (f₀ 0))) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn f f₀ atTop K :=
  PaperLib.IsPositiveDefiniteSub.tendstoUniformlyOn_real_of_tendsto_weak_L2
    hf_pd hf_cont hf₀_pd hf₀_cont hf hf₀ hweak h0 hK

end ConvergenceCriteria

/-! ### 2. Lemma 7: Mazur's Lemma -/

section MazurLemma

/-- **Lemma 7 (`\label{mazur}`, Mazur's lemma).** Let `E` be a real normed space and
`(x n)_{n ∈ ℕ}` a sequence in `E` converging weakly to `x₀ : E`. Then there exists a sequence
`(y n)_{n ∈ ℕ}` in `E` such that `y n ∈ convexHull ℝ (x '' Set.Ici n)` for every `n : ℕ` and
`y` converges in norm to `x₀`. -/
theorem exists_mem_convexHull_tendsto_of_tendsto_weak
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {x₀ : E}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    ∃ y : ℕ → E, (∀ n, y n ∈ convexHull ℝ (x '' Set.Ici n)) ∧ Tendsto y atTop (𝓝 x₀) := by
  have hmem_closure : ∀ n : ℕ, x₀ ∈ closure (convexHull ℝ (x '' Set.Ici n)) := by
    intro n
    by_contra hnot
    obtain ⟨L, u, hLx₀, hLu⟩ := geometric_hahn_banach_point_closed
      ((convex_convexHull ℝ (x '' Set.Ici n)).closure) isClosed_closure hnot
    have heval : Continuous fun w : WeakSpace ℝ E ↦ ((topDualPairing ℝ E).flip w) L :=
      WeakBilin.eval_continuous ((topDualPairing ℝ E).flip) L
    have hlim : Tendsto (fun k ↦ L (x k)) atTop (𝓝 (L x₀)) :=
      (heval.tendsto (toWeakSpace ℝ E x₀)).comp hweak
    have hge : ∀ᶠ k in atTop, u ≤ L (x k) :=
      eventually_atTop.mpr ⟨n, fun k hk ↦
        (hLu (x k) (subset_closure (subset_convexHull ℝ _ ⟨k, hk, rfl⟩))).le⟩
    exact not_lt_of_ge (ge_of_tendsto hlim hge) hLx₀
  have hex : ∀ n : ℕ, ∃ y ∈ convexHull ℝ (x '' Set.Ici n), dist x₀ y < 1 / (n + 1 : ℝ) :=
    fun n ↦ Metric.mem_closure_iff.mp (hmem_closure n) (1 / (n + 1 : ℝ)) (by positivity)
  choose y hy_hull hy_dist using hex
  refine ⟨y, hy_hull, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm]
  refine (hy_dist n).trans ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hN' : 1 < ε * N := (div_lt_iff₀' hε).mp hN
  nlinarith

end MazurLemma

/-! ### 3. Theorem 8: Existence of an extremal function on $\sigma$-compact LCA groups -/

section SigmaCompactCase

private lemma tendsto_weak_L2_complex_of_real_lp
    {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {f : ℕ → G → ℝ} {f₀ : G → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ) ((hf n).toLp (f n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (hf₀.toLp f₀)))) :
    Tendsto (fun n ↦ toWeakSpace ℂ (Lp ℂ 2 μ)
      (((hf n).ofReal : MemLp (fun x ↦ (f n x : ℂ)) 2 μ).toLp fun x ↦ (f n x : ℂ)))
      atTop (𝓝 (toWeakSpace ℂ (Lp ℂ 2 μ)
        ((hf₀.ofReal : MemLp (fun x ↦ (f₀ x : ℂ)) 2 μ).toLp fun x ↦ (f₀ x : ℂ)))) := by
  rw [PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner]; intro v
  have hinner_real := PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner.mp hweak
  have hdecomp {g : G → ℝ} (hg : MemLp g 2 μ) :
      ⟪v, (hg.ofReal : MemLp (fun x ↦ (g x : ℂ)) 2 μ).toLp fun x ↦ (g x : ℂ)⟫_ℂ =
        ((⟪(Complex.reCLM.comp_memLp' (Lp.memLp v)).toLp (fun x ↦ (v x).re),
            hg.toLp g⟫_ℝ : ℝ) : ℂ) -
          Complex.I * ((⟪(Complex.imCLM.comp_memLp' (Lp.memLp v)).toLp (fun x ↦ (v x).im),
            hg.toLp g⟫_ℝ : ℝ) : ℂ) := by
    let hv_re : MemLp (fun x ↦ (v x).re) 2 μ := Complex.reCLM.comp_memLp' (Lp.memLp v)
    let hv_im : MemLp (fun x ↦ (v x).im) 2 μ := Complex.imCLM.comp_memLp' (Lp.memLp v)
    let hg_c : MemLp (fun x ↦ (g x : ℂ)) 2 μ := hg.ofReal
    have hae {u : G → ℝ} (hu : MemLp u 2 μ) :
        ∫ x, ⟪(hu.toLp u) x, (hg.toLp g) x⟫_ℝ ∂μ = ∫ x, u x * g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with _ hx₁ hx₂; simp [hx₁, hx₂, mul_comm]
    have hre_c : Integrable (fun x ↦ (((v x).re * g x : ℝ) : ℂ)) μ :=
      (hv_re.integrable_mul hg).ofReal
    have him_c : Integrable (fun x ↦ Complex.I * (((v x).im * g x : ℝ) : ℂ)) μ :=
      ((hv_im.integrable_mul hg).ofReal :
        Integrable (fun x ↦ (((v x).im * g x : ℝ) : ℂ)) μ).const_mul Complex.I
    rw [L2.inner_def, L2.inner_def, L2.inner_def, hae hv_re, hae hv_im, ← integral_complex_ofReal,
      ← integral_complex_ofReal, ← integral_const_mul, ← integral_sub hre_c him_c]
    refine integral_congr_ae (hg_c.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, RCLike.inner_apply]; apply Complex.ext <;> simp [mul_comm]
  simp_rw [fun n ↦ hdecomp (hf n), hdecomp hf₀]
  exact ((Complex.continuous_ofReal.tendsto _).comp (hinner_real _)).sub
    (((Complex.continuous_ofReal.tendsto _).comp (hinner_real _)).const_mul Complex.I)

/-- **Theorem 8.** Let `G` be a $\sigma$-compact locally compact
abelian group with regular Haar measure `μ`, and let `Ω : Set G` be a closed neighborhood of `0`
with finite Haar measure (`μ Ω < ∞`). Then there exists an extremal function `f : G → ℝ` for
`delsarteConstant μ Ω` (`IsExtremalFunction μ Ω f`), together with a `delsarteConstant μ Ω`-extremal
sequence `(f_seq n)_{n ∈ ℕ}` converging to `f` uniformly on every compact subset of `G`. -/
theorem exists_extremal_of_sigmaCompact
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular] [SigmaCompactSpace G]
    {Ω : Set G} (hΩ_closed : IsClosed Ω) (hΩ_nhds : Ω ∈ 𝓝 (0 : G)) (hΩ_top : μ Ω < ∞) :
    ∃ f : G → ℝ, IsExtremalFunction μ Ω f ∧
      ∃ f_seq : ℕ → G → ℝ, IsExtremalSequence μ Ω f_seq ∧
        ∀ K : Set G, IsCompact K → TendstoUniformlyOn f_seq f atTop K := by
  have hΩ_meas : MeasurableSet Ω := hΩ_closed.measurableSet
  have h0 : (0 : G) ∈ interior Ω := mem_interior_iff_mem_nhds.mpr hΩ_nhds
  -- Step 1: Extract a D_G(Ω)-extremal sequence.
  obtain ⟨f₀, hf₀_mem, hf₀_lim⟩ := exists_isExtremalSequence hΩ_meas hΩ_top h0
  -- Step 2: Uniform L² bound gives a weakly L²-convergent subsequence.
  let u₀ : ℕ → Lp ℝ 2 μ := fun n ↦ (memLp_two_of_mem_delsarteClass (hf₀_mem n)).toLp (f₀ n)
  obtain ⟨φ, v_lim, hφ_mono, _, hφ_weak⟩ :=
    PaperLib.InnerProductSpace.exists_subseq_tendsto_toWeakSpace_of_norm_le (𝕜 := ℝ) (u := u₀)
      (fun n ↦ norm_toLp_le_of_mem_delsarteClass hΩ_meas hΩ_top (hf₀_mem n))
  let f₁ : ℕ → G → ℝ := fun n ↦ f₀ (φ n)
  have hf₁_mem : ∀ n, f₁ n ∈ delsarteClass μ Ω := fun n ↦ hf₀_mem (φ n)
  have hf₁_lim : Tendsto (fun n ↦ ∫ g, f₁ n g ∂μ) atTop (𝓝 (delsarteConstant μ Ω)) :=
    hf₀_lim.comp hφ_mono.tendsto_atTop
  -- Step 3: Mazur's lemma yields a strongly L²-convergent extremal sequence of convex combinations.
  obtain ⟨y, hy_hull, hy_lim⟩ := exists_mem_convexHull_tendsto_of_tendsto_weak hφ_weak
  have hex_comb : ∀ n : ℕ, ∃ (h_n : G → ℝ) (hh_n : h_n ∈ delsarteClass μ Ω),
      (memLp_two_of_mem_delsarteClass hh_n).toLp h_n = y n ∧
        ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (idx : ι → ℕ),
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, n ≤ idx i) ∧
            h_n = ∑ i, w i • f₁ (idx i) := by
    intro n
    have hyn := hy_hull n
    rw [mem_convexHull_iff_exists_fintype] at hyn
    obtain ⟨ι, hfin, w, z, hw_nonneg, hw_sum, hz_mem, hcomb_eq⟩ := hyn
    choose idx hidx_ge hidx_eq using hz_mem
    let h_n : G → ℝ := ∑ i, w i • f₁ (idx i)
    have hh_n_mem : h_n ∈ delsarteClass μ Ω :=
      (delsarteClass_convex μ Ω).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum
        (fun i _ ↦ hf₁_mem (idx i))
    have htoLp_eq : (memLp_two_of_mem_delsarteClass hh_n_mem).toLp h_n = y n := by
      classical
      rw [← hcomb_eq]
      refine Lp.ext_iff.mpr ?_
      have hae_lhs := (memLp_two_of_mem_delsarteClass hh_n_mem).coeFn_toLp
      have hae_term (i : ι) := (memLp_two_of_mem_delsarteClass (hf₁_mem (idx i))).coeFn_toLp
      have hae_finset (s : Finset ι) :
          ((∑ i ∈ s, w i • z i : Lp ℝ 2 μ) : G → ℝ) =ᵐ[μ]
            fun g ↦ ∑ i ∈ s, (w i • f₁ (idx i)) g := by
        induction s using Finset.induction_on with
        | empty =>
          exact ae_of_all _ fun g ↦ by simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (w a • z a) (∑ i ∈ s, w i • z i),
            Lp.coeFn_smul (w a) (z a), ih, hae_term a] with g hg1 hg2 hg3 hg4
          rw [hg1, Pi.add_apply, hg2, Pi.smul_apply, hg3, Pi.smul_apply, ← hidx_eq a, hg4]
      filter_upwards [hae_lhs, hae_finset Finset.univ] with g hg1 hg2
      exact hg1.trans ((Finset.sum_apply g Finset.univ fun i ↦ w i • f₁ (idx i)).trans hg2.symm)
    exact ⟨h_n, hh_n_mem, htoLp_eq, ι, hfin, w, idx, hw_nonneg, hw_sum, hidx_ge, rfl⟩
  choose h hh_mem hh_toLp hh_comb using hex_comb
  have hh_lim : Tendsto (fun n ↦ ∫ g, h n g ∂μ) atTop (𝓝 (delsarteConstant μ Ω)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf₁_lim (ε / 2) (by linarith))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨ι, hfin, w, idx, hw_nonneg, hw_sum, hidx_ge, hh_eq⟩ := hh_comb n
    have hint_eq : (∫ g, h n g ∂μ) = ∑ i, w i * ∫ g, f₁ (idx i) g ∂μ := by
      classical
      have hint_s (s : Finset ι) : Integrable (fun g ↦ ∑ i ∈ s, (w i • f₁ (idx i)) g) μ := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((mem_delsarteClass_iff.mp (hf₁_mem (idx a))).2.2.2.1.smul (w a)).add ih
      have hsum_int (s : Finset ι) :
          (∫ g, ∑ i ∈ s, (w i • f₁ (idx i)) g ∂μ) = ∑ i ∈ s, w i * ∫ g, f₁ (idx i) g ∂μ := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [integral_add ((mem_delsarteClass_iff.mp (hf₁_mem (idx a))).2.2.2.1.smul (w a))
            (hint_s s), ih]
          simp [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      simpa [hh_eq, Finset.sum_apply] using hsum_int Finset.univ
    rw [Real.dist_eq, hint_eq]
    have hdiff : (∑ i, w i * ∫ g, f₁ (idx i) g ∂μ) - delsarteConstant μ Ω =
        ∑ i, w i * ((∫ g, f₁ (idx i) g ∂μ) - delsarteConstant μ Ω) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    rw [hdiff]
    calc |∑ i, w i * ((∫ g, f₁ (idx i) g ∂μ) - delsarteConstant μ Ω)|
        ≤ ∑ i, |w i * ((∫ g, f₁ (idx i) g ∂μ) - delsarteConstant μ Ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, w i * |(∫ g, f₁ (idx i) g ∂μ) - delsarteConstant μ Ω| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nonneg i)]
      _ ≤ ∑ i, w i * (ε / 2) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (by simpa [Real.dist_eq] using (hN (idx i) (hn.trans (hidx_ge i))).le) (hw_nonneg i)
      _ = ε / 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ < ε := by linarith
  -- Step 4: Extract an almost-everywhere convergent subsequence.
  have hh_L2 : Tendsto (fun n ↦ (memLp_two_of_mem_delsarteClass (hh_mem n)).toLp (h n))
      atTop (𝓝 v_lim) := by
    simpa only [hh_toLp] using hy_lim
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hh_L2).exists_seq_tendsto_ae
  let f₂ : ℕ → G → ℝ := fun n ↦ h (ψ n)
  have hf₂_mem : ∀ n, f₂ n ∈ delsarteClass μ Ω := fun n ↦ hh_mem (ψ n)
  have hf₂_lim : Tendsto (fun n ↦ ∫ g, f₂ n g ∂μ) atTop (𝓝 (delsarteConstant μ Ω)) :=
    hh_lim.comp hψ_mono.tendsto_atTop
  have hf₂_L2 : Tendsto (fun n ↦ (memLp_two_of_mem_delsarteClass (hf₂_mem n)).toLp (f₂ n))
      atTop (𝓝 v_lim) :=
    hh_L2.comp hψ_mono.tendsto_atTop
  have hf₂_ae : ∀ᵐ g ∂μ, Tendsto (fun n ↦ f₂ n g) atTop (𝓝 (v_lim g)) := by
    have hae_all : ∀ᵐ g ∂μ, ∀ n : ℕ,
        ((memLp_two_of_mem_delsarteClass (hh_mem (ψ n))).toLp (h (ψ n))) g = f₂ n g :=
      ae_all_iff.mpr fun n ↦ (memLp_two_of_mem_delsarteClass (hh_mem (ψ n))).coeFn_toLp
    filter_upwards [hψ_ae, hae_all] with g hg1 hg2
    simpa only [hg2] using hg1
  -- Step 5: Weak L² convergence implies v_lim is integrally positive-definite, hence has a
  -- continuous positive-definite modification f =ᵐ[μ] v_lim.
  let f_raw : G → ℝ := v_lim
  have hf_raw_meas : AEStronglyMeasurable f_raw μ := (Lp.memLp v_lim).aestronglyMeasurable
  have hf_raw_bdd : ∀ᵐ g ∂μ, ‖f_raw g‖ ≤ 1 := by
    filter_upwards [hf₂_ae] with g hg
    exact le_of_tendsto' ((continuous_norm.tendsto _).comp hg) fun n ↦ by
      simpa using abs_le_one_of_mem_delsarteClass (hf₂_mem n) g
  have hf_weak_real : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ)
      ((memLp_two_of_mem_delsarteClass (hf₂_mem n)).toLp (f₂ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) ((Lp.memLp v_lim).toLp f_raw))) := by
    have hv_eq : (Lp.memLp v_lim).toLp f_raw = v_lim := Lp.toLp_coeFn v_lim (Lp.memLp v_lim)
    rw [hv_eq, PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner]
    intro v
    exact ((continuous_const.inner continuous_id).tendsto v_lim).comp hf₂_L2
  have hf_weak_complex := tendsto_weak_L2_complex_of_real_lp
    (fun n ↦ memLp_two_of_mem_delsarteClass (hf₂_mem n)) (Lp.memLp v_lim) hf_weak_real
  have hf_raw_ipd : PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite μ (fun g ↦ (f_raw g : ℂ)) :=
    PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite.of_tendsto_weak_L2
      (fun n ↦ (memLp_two_of_mem_delsarteClass (hf₂_mem n)).ofReal)
      (Lp.memLp v_lim).ofReal
      (fun n ↦ (PaperLib.IsPositiveDefiniteSub.isIntegrallyPositiveDefinite
        (Complex.continuous_ofReal.comp (mem_delsarteClass_iff.mp (hf₂_mem n)).1)
        (mem_delsarteClass_iff.mp (hf₂_mem n)).2.1))
      hf_weak_complex
  obtain ⟨f, ⟨hf_cont, hf_pd, hf_ae⟩, _⟩ :=
    hf_raw_ipd.existsUnique_continuous_isPositiveDefiniteSub_real_ae_eq hf_raw_meas hf_raw_bdd
  -- Step 6: Show tsupport (posPart f) ⊆ Ω using closedness of Ω.
  have hf_supp : tsupport (posPart f) ⊆ Ω := by
    refine closure_minimal (fun g₀ hg₀ ↦ ?_) hΩ_closed
    by_contra hg₀Ω
    have hpos_g₀ : 0 < f g₀ := by
      have hne : posPart f g₀ ≠ 0 := Function.mem_support.mp hg₀
      rcases lt_trichotomy (f g₀) 0 with hlt | heq | hgt
      · exfalso; exact hne (max_eq_right hlt.le)
      · exfalso; rw [posPart_apply, heq, max_self] at hne; exact hne rfl
      · exact hgt
    let U : Set G := Ωᶜ ∩ {g : G | 0 < f g}
    have hU_open : IsOpen U := hΩ_closed.isOpen_compl.inter (isOpen_lt continuous_const hf_cont)
    have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨g₀, hg₀Ω, hpos_g₀⟩
    have hgood : ∀ᵐ g ∂μ, f g = f_raw g ∧ Tendsto (fun n ↦ f₂ n g) atTop (𝓝 (f_raw g)) :=
      hf_ae.and hf₂_ae
    have hnonempty :
        (U ∩ {g | f g = f_raw g ∧ Tendsto (fun n ↦ f₂ n g) atTop (𝓝 (f_raw g))}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_null :
          U ⊆ {g | ¬(f g = f_raw g ∧ Tendsto (fun n ↦ f₂ n g) atTop (𝓝 (f_raw g)))} := by
        intro g hgU hgood_g
        have : g ∈ (∅ : Set G) := hempty ▸ ⟨hgU, hgood_g⟩
        exact this
      have hU_zero : μ U = 0 := measure_mono_null hsub_null (ae_iff.mp hgood)
      exact hU_pos.ne' hU_zero
    obtain ⟨g, ⟨hgΩ, hfg_pos⟩, hfg_eq, hg_lim⟩ := hnonempty
    rw [← hfg_eq] at hg_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_nhds hfg_pos).filter_mono hg_lim)
    have hfn_pos : 0 < f₂ N g := hN N le_rfl
    have hfn_supp : g ∈ tsupport (posPart (f₂ N)) :=
      subset_tsupport (posPart (f₂ N)) (by
        change max (f₂ N g) 0 ≠ 0; rw [max_eq_left hfn_pos.le]; exact hfn_pos.ne')
    exact hgΩ ((mem_delsarteClass_iff.mp (hf₂_mem N)).2.2.2.2 hfn_supp)
  -- Step 7: Show f ∈ L¹(μ) and delsarteConstant μ Ω ≤ ∫ g, f g ∂μ via DCT and Fatou's lemma.
  have hpos_le : ∀ g : G, posPart f g ≤ Ω.indicator (1 : G → ℝ) g := by
    intro g; by_cases hg : g ∈ Ω
    · rw [Set.indicator_of_mem hg, Pi.one_apply]
      have hae_le1 : ∀ᵐ x ∂μ, |f x| ≤ 1 := by
        filter_upwards [hf_ae, hf_raw_bdd] with x hx1 hx2; simpa [hx1] using hx2
      have hle1 : |f g| ≤ 1 := by
        by_contra hgt; push Not at hgt
        let V : Set G := {x : G | 1 < |f x|}
        have hV_open : IsOpen V := isOpen_lt continuous_const hf_cont.abs
        have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨g, hgt⟩
        have hV_zero : μ V = 0 := measure_mono_null (fun x hx ↦ not_le_of_gt hx)
          (ae_iff.mp hae_le1)
        exact hV_pos.ne' hV_zero
      exact max_le ((le_abs_self _).trans hle1) zero_le_one
    · rw [Set.indicator_of_notMem hg]
      exact (image_eq_zero_of_notMem_tsupport fun hmem ↦ hg (hf_supp hmem)).le
  have hpos_int : Integrable (posPart f) μ :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := hΩ_top.ne)).integrable_indicator hΩ_meas).mono'
      (continuous_posPart hf_cont).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg f g)]; exact hpos_le g)
  have hpos_tendsto :
      Tendsto (fun n ↦ ∫ g, posPart (f₂ n) g ∂μ) atTop (𝓝 (∫ g, posPart f g ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (Ω.indicator (1 : G → ℝ))
      (fun n ↦ (continuous_posPart (mem_delsarteClass_iff.mp (hf₂_mem n)).1).aestronglyMeasurable)
      ((integrableOn_const (C := (1 : ℝ)) (hs := hΩ_top.ne)).integrable_indicator hΩ_meas)
      (fun n ↦ ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _ g)]
        exact posPart_le_indicator_of_mem_delsarteClass (hf₂_mem n) g) ?_
    filter_upwards [hf_ae, hf₂_ae] with g hg1 hg2
    simp only [posPart_apply]
    rw [hg1]; exact ((continuous_id.max continuous_const).tendsto _).comp hg2
  have hneg_ae : ∀ᵐ g ∂μ, Tendsto (fun n ↦ negPart (f₂ n) g) atTop (𝓝 (negPart f g)) := by
    filter_upwards [hf_ae, hf₂_ae] with g hg1 hg2
    simp only [negPart_apply]
    rw [hg1]; exact ((continuous_neg.max continuous_const).tendsto _).comp hg2
  have hneg_lintegral_le :
      (∫⁻ g, ENNReal.ofReal (negPart f g) ∂μ) ≤
        liminf (fun n ↦ ∫⁻ g, ENNReal.ofReal (negPart (f₂ n) g) ∂μ) atTop := by
    have heq : (fun g ↦ ENNReal.ofReal (negPart f g)) =ᵐ[μ]
        fun g ↦ liminf (fun n ↦ ENNReal.ofReal (negPart (f₂ n) g)) atTop := by
      filter_upwards [hneg_ae] with g hg
      exact (((ENNReal.continuous_ofReal.tendsto _).comp hg).liminf_eq).symm
    rw [lintegral_congr_ae heq]
    exact lintegral_liminf_le fun n ↦
      (ENNReal.continuous_ofReal.comp (continuous_negPart
        (mem_delsarteClass_iff.mp (hf₂_mem n)).1)).measurable
  have hlim_le_bound :
      liminf (fun n ↦ ∫⁻ g, ENNReal.ofReal (negPart (f₂ n) g) ∂μ) atTop ≤
        ENNReal.ofReal (μ Ω).toReal := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
    have hneg_n_int :=
      integrable_negPart_of_integrable (mem_delsarteClass_iff.mp (hf₂_mem n)).2.2.2.1
    rw [← ofReal_integral_eq_lintegral_ofReal hneg_n_int (ae_of_all _ (negPart_nonneg _))]
    exact ENNReal.ofReal_le_ofReal
      ((integral_negPart_le_integral_posPart_of_mem_delsarteClass (hf₂_mem n)).trans
        (integral_posPart_le_measureReal_of_mem_delsarteClass hΩ_meas hΩ_top (hf₂_mem n)))
  have hneg_lintegral_fin : (∫⁻ g, ENNReal.ofReal (negPart f g) ∂μ) ≤ ENNReal.ofReal (μ Ω).toReal :=
    hneg_lintegral_le.trans hlim_le_bound
  have hneg_int : Integrable (negPart f) μ := by
    refine ⟨(continuous_negPart hf_cont).aestronglyMeasurable, ?_⟩
    have heq : (fun g ↦ ‖negPart f g‖ₑ) = fun g ↦ ENNReal.ofReal (negPart f g) := by
      ext g; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (negPart_nonneg f g)]
    rw [HasFiniteIntegral, heq]
    exact hneg_lintegral_fin.trans_lt ENNReal.ofReal_lt_top
  have hf_int : Integrable f μ := by
    have heq : f = fun g ↦ posPart f g - negPart f g :=
      funext fun g ↦ (posPart_sub_negPart f g).symm
    conv_lhs => rw [heq]
    exact hpos_int.sub hneg_int
  let a_neg : ℕ → ℝ := fun n ↦ ∫ g, negPart (f₂ n) g ∂μ
  have ha_neg_nonneg : ∀ n, 0 ≤ a_neg n := fun n ↦ integral_nonneg (negPart_nonneg _)
  have ha_neg_le : ∀ n, a_neg n ≤ (μ Ω).toReal := fun n ↦
    (integral_negPart_le_integral_posPart_of_mem_delsarteClass (hf₂_mem n)).trans
      (integral_posPart_le_measureReal_of_mem_delsarteClass hΩ_meas hΩ_top (hf₂_mem n))
  have ha_neg_bdd_below : IsBoundedUnder (· ≥ ·) atTop a_neg :=
    ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ ha_neg_nonneg n⟩⟩
  have ha_neg_bdd_above : IsBoundedUnder (· ≤ ·) atTop a_neg :=
    ⟨(μ Ω).toReal, eventually_atTop.mpr ⟨0, fun n _ ↦ ha_neg_le n⟩⟩
  have ha_neg_cobdd_ge : IsCoboundedUnder (· ≥ ·) atTop a_neg :=
    ha_neg_bdd_above.isCoboundedUnder_ge
  have hneg_int_le : (∫ g, negPart f g ∂μ) ≤ liminf a_neg atTop := by
    have hlim_nonneg : 0 ≤ liminf a_neg atTop :=
      le_liminf_of_le (h := eventually_atTop.mpr ⟨0, fun n _ ↦ ha_neg_nonneg n⟩)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq_lt : ∃ᶠ n in atTop, a_neg n < liminf a_neg atTop + ε :=
      Filter.frequently_lt_of_liminf_lt (h := lt_add_of_pos_right _ hε)
    have hlim_enn :
        liminf (fun n ↦ ∫⁻ g, ENNReal.ofReal (negPart (f₂ n) g) ∂μ) atTop ≤
          ENNReal.ofReal (liminf a_neg atTop + ε) := by
      refine liminf_le_of_frequently_le' (hfreq_lt.mono fun n hn ↦ ?_)
      have hneg_n_int :=
        integrable_negPart_of_integrable (mem_delsarteClass_iff.mp (hf₂_mem n)).2.2.2.1
      rw [← ofReal_integral_eq_lintegral_ofReal hneg_n_int (ae_of_all _ (negPart_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hn.le
    have hofReal_le :
        ENNReal.ofReal (∫ g, negPart f g ∂μ) ≤ ENNReal.ofReal (liminf a_neg atTop + ε) := by
      rw [ofReal_integral_eq_lintegral_ofReal hneg_int (ae_of_all _ (negPart_nonneg f))]
      exact hneg_lintegral_le.trans hlim_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hofReal_le
  have hconst_le_int : delsarteConstant μ Ω ≤ ∫ g, f g ∂μ := by
    have hf_split : (∫ g, f g ∂μ) = (∫ g, posPart f g ∂μ) - ∫ g, negPart f g ∂μ := by
      have heq : f = fun g ↦ posPart f g - negPart f g :=
        funext fun g ↦ (posPart_sub_negPart f g).symm
      conv_lhs => rw [heq]
      exact integral_sub hpos_int hneg_int
    have hfn_split (n : ℕ) : (∫ g, f₂ n g ∂μ) =
        (∫ g, posPart (f₂ n) g ∂μ) - ∫ g, negPart (f₂ n) g ∂μ := by
      have hfn_int := (mem_delsarteClass_iff.mp (hf₂_mem n)).2.2.2.1
      have heq : f₂ n = fun g ↦ posPart (f₂ n) g - negPart (f₂ n) g :=
        funext fun g ↦ (posPart_sub_negPart _ g).symm
      conv_lhs => rw [heq]
      exact integral_sub (integrable_posPart_of_integrable hfn_int)
        (integrable_negPart_of_integrable hfn_int)
    by_contra hlt; push Not at hlt
    let δ : ℝ := (delsarteConstant μ Ω - ∫ g, f g ∂μ) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf₂_lim δ hδ)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hpos_tendsto δ hδ)
    have hev_neg : ∀ᶠ n in atTop, (∫ g, negPart f g ∂μ) - δ < a_neg n :=
      Filter.eventually_lt_of_lt_liminf (by linarith) ha_neg_bdd_below
    obtain ⟨n, hn_neg, hn_ge⟩ := (hev_neg.and
      ((eventually_ge_atTop N₁).and (eventually_ge_atTop N₂))).exists
    have h1 : delsarteConstant μ Ω - δ < ∫ g, f₂ n g ∂μ := by
      have := (Real.dist_eq _ _ ▸ hN₁ n hn_ge.1)
      linarith [(abs_lt.mp this).1]
    have h2 : (∫ g, posPart (f₂ n) g ∂μ) < (∫ g, posPart f g ∂μ) + δ := by
      have := (Real.dist_eq _ _ ▸ hN₂ n hn_ge.2)
      linarith [(abs_lt.mp this).2]
    have hδ_def : 3 * δ = delsarteConstant μ Ω - ∫ g, f g ∂μ := by dsimp only [δ]; ring
    have hn_neg' : (∫ g, negPart f g ∂μ) - δ < ∫ g, negPart (f₂ n) g ∂μ := hn_neg
    rw [hfn_split n] at h1
    linarith
  -- Step 8: Deduce f 0 = 1 and IsExtremalFunction μ Ω f.
  have hconst_pos : 0 < delsarteConstant μ Ω :=
    delsarteConstant_pos_of_zero_mem_interior hΩ_meas hΩ_top h0
  have hf_int_pos : 0 < ∫ g, f g ∂μ := hconst_pos.trans_le hconst_le_int
  have hf0_pos : 0 < f 0 := by
    have h0_le : 0 ≤ f 0 :=
      (abs_nonneg (f 0)).trans (by simpa using hf_pd.norm_apply_le_map_zero_re 0)
    rcases eq_or_lt_of_le h0_le with heq | hlt
    · exfalso
      have hf_zero : ∀ g : G, f g = 0 := fun g ↦ by
        have hle := hf_pd.norm_apply_le_map_zero_re g
        simpa [← heq] using hle
      simp [hf_zero] at hf_int_pos
    · exact hlt
  have hf0_le_one : f 0 ≤ 1 := by
    have hpos0 : posPart f 0 = f 0 := max_eq_left hf0_pos.le
    calc f 0 = posPart f 0 := hpos0.symm
      _ ≤ Ω.indicator (1 : G → ℝ) 0 := hpos_le 0
      _ ≤ 1 := by by_cases h0Ω : (0 : G) ∈ Ω <;> simp [h0Ω]
  have hf0_ge_one : 1 ≤ f 0 := by
    let h_scale : G → ℝ := (f 0)⁻¹ • f
    have hh_scale_mem : h_scale ∈ delsarteClass μ Ω := by
      refine mem_delsarteClass_iff.mpr ⟨hf_cont.const_smul _, ?_,
        by simp [h_scale, inv_mul_cancel₀ hf0_pos.ne'], hf_int.smul _, ?_⟩
      · have heq : (fun g ↦ ((h_scale g : ℝ) : ℂ)) =
            fun g ↦ (((f 0)⁻¹ : ℝ) : ℂ) * (f g : ℂ) := by ext g; simp [h_scale]
        rw [heq]
        exact hf_pd.const_mul (Complex.zero_le_real.mpr (inv_nonneg.mpr hf0_pos.le))
      · have hpos_eq : posPart h_scale = (f 0)⁻¹ • posPart f := by
          ext g; exact posPart_smul_of_nonneg (inv_nonneg.mpr hf0_pos.le) f g
        rw [hpos_eq]
        refine (closure_minimal (fun g hg ↦ subset_tsupport (posPart f) fun h0g ↦ by
          simp [Function.mem_support] at hg
          rw [posPart_apply] at h0g
          simp at h0g
          linarith [hg.2, h0g]) isClosed_closure).trans hf_supp
    have hscale_le : (∫ g, h_scale g ∂μ) ≤ delsarteConstant μ Ω :=
      integral_le_delsarteConstant hΩ_meas hΩ_top hh_scale_mem
    have hscale_val : (∫ g, h_scale g ∂μ) = (f 0)⁻¹ * ∫ g, f g ∂μ := by
      dsimp only [h_scale]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul]
    rw [hscale_val] at hscale_le
    have hmul : (f 0)⁻¹ * ∫ g, f g ∂μ ≤ 1 * ∫ g, f g ∂μ := by linarith
    have hinv_le : (f 0)⁻¹ ≤ 1 := le_of_mul_le_mul_right hmul hf_int_pos
    exact (inv_le_one_iff₀.mp hinv_le).resolve_left (not_le_of_gt hf0_pos)
  have hf0_eq_one : f 0 = 1 := le_antisymm hf0_le_one hf0_ge_one
  have hf_mem : f ∈ delsarteClass μ Ω :=
    mem_delsarteClass_iff.mpr ⟨hf_cont, hf_pd, hf0_eq_one, hf_int, hf_supp⟩
  have hf_ext : IsExtremalFunction μ Ω f :=
    ⟨hf_mem, le_antisymm (integral_le_delsarteConstant hΩ_meas hΩ_top hf_mem) hconst_le_int⟩
  -- Step 9: Compact-uniform convergence of f₂ to f by Theorem 6.
  refine ⟨f, hf_ext, f₂, ⟨hf₂_mem, hf₂_lim⟩, fun K hK ↦ ?_⟩
  have hf_weak_f : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ)
      ((memLp_two_of_mem_delsarteClass (hf₂_mem n)).toLp (f₂ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) ((memLp_two_of_mem_delsarteClass hf_mem).toLp f))) := by
    have htoLp_f : (memLp_two_of_mem_delsarteClass hf_mem).toLp f =
        (Lp.memLp v_lim).toLp f_raw := by
      refine Lp.ext_iff.mpr ?_
      filter_upwards [(memLp_two_of_mem_delsarteClass hf_mem).coeFn_toLp,
        (Lp.memLp v_lim).coeFn_toLp, hf_ae] with g hg1 hg2 hg3
      rw [hg1, hg2, hg3]
    rw [htoLp_f]; exact hf_weak_real
  refine tendstoUniformlyOn_real_of_tendsto_weak_L2
    (fun n ↦ (mem_delsarteClass_iff.mp (hf₂_mem n)).2.1)
    (fun n ↦ (mem_delsarteClass_iff.mp (hf₂_mem n)).1)
    hf_pd hf_cont
    (fun n ↦ memLp_two_of_mem_delsarteClass (hf₂_mem n))
    (memLp_two_of_mem_delsarteClass hf_mem)
    hf_weak_f ?_ hK
  simp only [fun n ↦ (mem_delsarteClass_iff.mp (hf₂_mem n)).2.2.1, hf0_eq_one]
  exact tendsto_const_nhds

end SigmaCompactCase

end Papers.arxiv_2407_04410
