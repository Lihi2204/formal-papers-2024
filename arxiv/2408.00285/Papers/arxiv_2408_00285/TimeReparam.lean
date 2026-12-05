module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Liang, Xiankun Ren, Wenxiang Sun,
   Edson Vargas, "On the phenomenon of topological chaos and statistical triviality",
   arXiv:2408.00285, https://arxiv.org/abs/2408.00285, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129229. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00285.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Time Reparameterization Cocycles, Natural Time-Changed Flows, and Invariant Densities

This module formalizes the time-reparameterization theory of Section 2.2 of `arXiv:2408.00285`
together with the scalar-multiplied vector-field time-change and weighted invariant measure
machinery used in Section 3 (Steps 1 and 2) under standard Lean axioms:

1. **Continuous reparameterization cocycle for equivalent flows**: given equivalent continuous
   flows $\varphi, \psi$ on a Hausdorff pseudometric space $M$ via a homeomorphism
   $e \colon M \simeq_t M$, there exists a continuous strictly increasing additive cocycle
   $\theta \colon (M \setminus \mathrm{Fix}(\varphi)) \times \mathbb{R} \to \mathbb{R}$
   satisfying $e(\varphi_t(x)) = \psi_{\theta(x, t)}(e(x))$
   (`exists_isReparamCocycle_of_isFlowEquivalence`, proved via Bebutov local integral time
   functions).
2. **Integral formula for natural time-changed vector-field flows**: for $C^r$ ($1 \le r$) vector
   fields $X, Y$ on a compact boundaryless Riemannian manifold $M$, any natural time-changed flow
   cocycle $\theta$ satisfies
   $\theta(x, t) = \int_0^t (\|X(\varphi_s(x))\| / \|Y(\varphi_s(x))\|)\,\mathrm{d}s$ off the
   stationary set (`reparam_eq_integral_norm_div_of_isNaturalTimeChangedFlow`).
3. **Scalar-multiplied vector fields $\alpha \bullet X$ and integral time-change**: the integral
   reparameterization `integralReparam`
   $\theta(x, t) = \int_0^t \alpha(\varphi_u(x))^{-1}\,\mathrm{d}u$, stationary-set decomposition
   `stationarySet_toFlow_smul`, orbit-wise global ODE time-change `toFlow_smul_integralReparam`
   and `orbit_toFlow_smul_eq`, and full continuous/natural time-changed flow structures
   `isTimeChangedFlow_toFlow_smul_of_pos_on_compl` and
   `isNaturalTimeChangedFlow_smul_of_pos_on_compl`.
4. **Weighted invariant and ergodic measure density under time-change**: if $\tilde{\mu}$ is a
   finite $\psi$-invariant Borel measure supported on a measurable invariant locus $\Omega'$
   where $\psi_{\theta(q, t)}(q) = \varphi_t(q)$ for
   $\theta = \mathrm{integralReparam}\;\varphi\;\alpha$, then
   $\nu = \tilde{\mu}.\mathrm{withDensity}(\alpha)$ is finite and $\varphi$-invariant
   (`measurePreserving_withDensity_of_timeChange`), and normalizing $\nu$ yields a
   $\varphi$-ergodic probability measure whenever $\tilde{\mu}$ is $\psi$-ergodic
   (`isErgodicProbMeasure_smul_withDensity_of_timeChange`).

## Main declarations

* `exists_isReparamCocycle_of_isFlowEquivalence`: Rohlin's continuous reparameterization cocycle
  for topologically equivalent continuous flows.
* `reparam_eq_integral_norm_div_of_isNaturalTimeChangedFlow`: integral norm-ratio formula for
  $\theta(x, t)$ under natural time-changed $C^r$ vector-field flows.
* `integralReparam`, `integralReparam_def`, `integralReparam_apply`, `integralReparam_zero`,
  `hasDerivAt_integralReparam`, `strictMono_integralReparam`, `integralReparam_add`,
  `self_le_integralReparam_of_nonneg`, `surjective_integralReparam`: integral time-change API.
* `stationarySet_toFlow_smul`, `toFlow_smul_integralReparam`, `orbit_toFlow_smul_eq`,
  `isTimeChangedFlow_toFlow_smul_of_pos_on_compl`,
  `isNaturalTimeChangedFlow_smul_of_pos_on_compl`,
  `orbit_toFlow_smul_eq_of_pos_on_compl`, `exists_dense_orbit_toFlow_smul_of_pos_on_compl`:
  global flow time-change and orbit preservation for $\alpha \bullet X$.
* `isFiniteMeasure_withDensity_of_le_one`, `measurePreserving_withDensity_of_timeChange`,
  `withDensity_univ_ne_zero_of_pos`, `isErgodicProbMeasure_smul_withDensity_of_timeChange`:
  Tonelli–Jacobian invariant and ergodic weighted measure theorem.

## Source correspondence

* Source file: `main.tex`
* `\label{lem:1}` (Section 2.2, lines 360–376): `exists_isReparamCocycle_of_isFlowEquivalence`.
* `\label{pro:3}` (Section 2.2, lines 410–415):
  `reparam_eq_integral_norm_div_of_isNaturalTimeChangedFlow`.
* Section 3, Step 1 (lines 459–465, 555–574) and Step 2 (lines 698–775):
  `integralReparam`, `stationarySet_toFlow_smul`, `toFlow_smul_integralReparam`,
  `isTimeChangedFlow_toFlow_smul_of_pos_on_compl`,
  `isNaturalTimeChangedFlow_smul_of_pos_on_compl`,
  `measurePreserving_withDensity_of_timeChange`,
  `isErgodicProbMeasure_smul_withDensity_of_timeChange`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_00285

open Bundle Filter Flow Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold

/-! ### 1. Continuous reparameterization cocycle for equivalent flows -/

section RohlinCocycle

variable {M : Type*} [PseudoMetricSpace M] [T2Space M]

private lemma exists_local_bebutov_bound (ψ : Flow ℝ M) {y : M} (hy : y ∉ ψ.stationarySet) :
    ∃ (H : M → ℝ) (U₁ : Set M) (ε c : ℝ),
      Continuous H ∧ IsOpen U₁ ∧ y ∈ U₁ ∧ 0 < ε ∧ 0 < c ∧
      ∀ z ∈ U₁, ∀ s₁ ∈ Icc (-ε) ε, ∀ s₂ ∈ Icc (-ε) ε,
        c * |s₂ - s₁| ≤ |H (ψ s₂ z) - H (ψ s₁ z)| := by
  let _ : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  have hy' : ∃ t₀ : ℝ, ψ t₀ y ≠ y := by
    by_contra h
    push Not at h
    exact hy h
  obtain ⟨t₀, ht₀⟩ := hy'
  let g : M → ℝ := fun z ↦ dist z y
  have hg_cont : Continuous g := continuous_id.dist continuous_const
  have hg_pos : 0 < g (ψ t₀ y) - g y := by
    simpa [g] using dist_pos.mpr ht₀
  let H : M → ℝ := fun z ↦ ∫ u in (0 : ℝ)..t₀, g (ψ u z)
  have hH_cont : Continuous H := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z u ↦ g (ψ u z)) ?_ 0 t₀
    exact hg_cont.comp (ψ.continuous continuous_snd continuous_fst)
  have hH_deriv : ∀ (z : M) (s : ℝ),
      HasDerivAt (fun u ↦ H (ψ u z)) (g (ψ (s + t₀) z) - g (ψ s z)) s := by
    intro z s
    let fz : ℝ → ℝ := fun v ↦ g (ψ v z)
    have hfz_cont : Continuous fz := hg_cont.comp (ψ.continuous continuous_id continuous_const)
    have hH_eq : (fun u : ℝ ↦ H (ψ u z)) =
        fun u : ℝ ↦ (∫ v in (0 : ℝ)..(u + t₀), fz v) - ∫ v in (0 : ℝ)..u, fz v := by
      ext u
      have hshift : H (ψ u z) = ∫ v in u..(u + t₀), fz v := by
        calc H (ψ u z)
            = ∫ w in (0 : ℝ)..t₀, fz (w + u) := by
              refine intervalIntegral.integral_congr fun w _ ↦ ?_
              simp only [fz, ← ψ.map_add]
          _ = ∫ v in (0 + u)..(t₀ + u), fz v :=
              intervalIntegral.integral_comp_add_right fz u
          _ = ∫ v in u..(u + t₀), fz v := by rw [zero_add, add_comm t₀ u]
      rw [hshift]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hfz_cont.intervalIntegrable (μ := volume) u 0)
        (hfz_cont.intervalIntegrable (μ := volume) 0 (u + t₀))
      rw [intervalIntegral.integral_symm 0 u] at hadj
      linarith
    rw [hH_eq]
    have hd1 : HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, fz v) (fz s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hfz_cont.intervalIntegrable (μ := volume) 0 s)
        (hfz_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hfz_cont.continuousAt
    have hd2_inner : HasDerivAt (fun w : ℝ ↦ ∫ v in (0 : ℝ)..w, fz v) (fz (s + t₀)) (s + t₀) :=
      intervalIntegral.integral_hasDerivAt_right
        (hfz_cont.intervalIntegrable (μ := volume) 0 (s + t₀))
        (hfz_cont.stronglyMeasurableAtFilter volume (𝓝 (s + t₀))) hfz_cont.continuousAt
    have hd2 := hd2_inner.scomp s ((hasDerivAt_id s).add_const t₀)
    rw [one_smul] at hd2
    exact hd2.sub hd1
  let c : ℝ := (g (ψ t₀ y) - g y) / 2
  have hc_pos : 0 < c := half_pos hg_pos
  let U : Set M := {z : M | c < g (ψ t₀ z) - g z}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((hg_cont.comp (ψ.continuous_toFun t₀)).sub hg_cont)
  have hyU : y ∈ U := half_lt_self hg_pos
  have hpre_open : IsOpen ((fun p : M × ℝ ↦ ψ p.2 p.1) ⁻¹' U) :=
    hU_open.preimage (ψ.continuous continuous_snd continuous_fst)
  have hy0_mem : (y, (0 : ℝ)) ∈ (fun p : M × ℝ ↦ ψ p.2 p.1) ⁻¹' U := by
    simpa [mem_preimage] using hyU
  obtain ⟨U₁, V₁, hU₁_open, hV₁_open, hyU₁, h0V₁, hprod⟩ :=
    isOpen_prod_iff.mp hpre_open y 0 hy0_mem
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (hV₁_open.mem_nhds h0V₁)
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hIcc_sub : Icc (-ε) ε ⊆ V₁ := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    dsimp only [ε] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmvt : ∀ z ∈ U₁, ∀ s₁ ∈ Icc (-ε) ε, ∀ s₂ ∈ Icc (-ε) ε, s₁ ≤ s₂ →
      c * (s₂ - s₁) ≤ H (ψ s₂ z) - H (ψ s₁ z) := by
    intro z hz s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hcont_on : ContinuousOn (fun u ↦ H (ψ u z)) (Icc s₁ s₂) :=
        (hH_cont.comp (ψ.continuous continuous_id continuous_const)).continuousOn
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ H (ψ u z))
        (fun u ↦ g (ψ (u + t₀) z) - g (ψ u z)) hlt hcont_on fun u _ ↦ hH_deriv z u
      have hξ_mem : ξ ∈ Icc (-ε) ε := ⟨hs₁.1.trans hξ.1.le, hξ.2.le.trans hs₂.2⟩
      have hψξ_U : ψ ξ z ∈ U := @hprod (z, ξ) ⟨hz, hIcc_sub hξ_mem⟩
      have hc_le : c ≤ g (ψ (ξ + t₀) z) - g (ψ ξ z) := by
        have hlt_c : c < g (ψ t₀ (ψ ξ z)) - g (ψ ξ z) := hψξ_U
        rw [← ψ.map_add, add_comm t₀ ξ] at hlt_c
        exact hlt_c.le
      have hpos_diff : 0 < s₂ - s₁ := sub_pos.mpr hlt
      have heq : (g (ψ (ξ + t₀) z) - g (ψ ξ z)) * (s₂ - s₁) = H (ψ s₂ z) - H (ψ s₁ z) :=
        (eq_div_iff hpos_diff.ne').mp hslope
      nlinarith
  refine ⟨H, U₁, ε, c, hH_cont, hU₁_open, hyU₁, hε_pos, hc_pos, ?_⟩
  intro z hz s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with hle | hle
  · have h1 := hmvt z hz s₁ hs₁ s₂ hs₂ hle
    have h2 : 0 ≤ c * (s₂ - s₁) := mul_nonneg hc_pos.le (sub_nonneg.mpr hle)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (h2.trans h1)]
    exact h1
  · have h1 := hmvt z hz s₂ hs₂ s₁ hs₁ hle
    have h2 : 0 ≤ c * (s₁ - s₂) := mul_nonneg hc_pos.le (sub_nonneg.mpr hle)
    rw [abs_sub_comm s₂ s₁, abs_sub_comm (H (ψ s₂ z)) (H (ψ s₁ z)),
      abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (h2.trans h1)]
    exact h1

/-- Rohlin's continuous time-reparameterization cocycle: if two continuous flows $\varphi, \psi$
on a Hausdorff pseudometric space $M$ are equivalent via a homeomorphism $e \colon M \simeq_t M$,
then there exists a reparameterization cocycle
$\theta \colon (\mathrm{Fix}(\varphi))^c \times \mathbb{R} \to \mathbb{R}$ satisfying
$e(\varphi_t(x)) = \psi_{\theta(x, t)}(e(x))$ for all $x \notin \mathrm{Fix}(\varphi)$ and
$t \in \mathbb{R}$. -/
theorem exists_isReparamCocycle_of_isFlowEquivalence {ϕ ψ : Flow ℝ M} {e : M ≃ₜ M}
    (h : Flow.IsFlowEquivalence e ϕ ψ) :
    ∃ θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ,
      IsReparamCocycle ϕ θ ∧
      ∀ (x : ↥(ϕ.stationarySet)ᶜ) (t : ℝ), e (ϕ t x.1) = ψ (θ (x, t)) (e x.1) := by
  obtain ⟨ρ, hmono, hsurj, hconj⟩ := Flow.isFlowEquivalence_iff.mp h
  let θ : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ := fun p ↦ ρ p.2 p.1.1 - ρ 0 p.1.1
  have hθ_zero : ∀ x : ↥(ϕ.stationarySet)ᶜ, θ (x, 0) = 0 := fun x ↦ sub_self _
  have hθ_mono : ∀ x : ↥(ϕ.stationarySet)ᶜ, StrictMono (fun t : ℝ ↦ θ (x, t)) :=
    fun x _ _ hlt ↦ sub_lt_sub_right (hmono x.1 hlt) _
  have hρ_cont : ∀ x : M, Continuous (fun t : ℝ ↦ ρ t x) :=
    fun x ↦ ((hmono x).orderIsoOfSurjective _ (hsurj x)).toHomeomorph.continuous
  have hθ_tcont : ∀ x : ↥(ϕ.stationarySet)ᶜ, Continuous (fun t : ℝ ↦ θ (x, t)) := fun x ↦ by
    dsimp only [θ]
    exact (hρ_cont x.1).sub continuous_const
  have hθ_conj : ∀ (x : ↥(ϕ.stationarySet)ᶜ) (t : ℝ), e (ϕ t x.1) = ψ (θ (x, t)) (e x.1) := by
    intro x t
    have h0 : e x.1 = ψ (ρ 0 x.1) (e x.1) := by simpa using hconj 0 x.1
    have hneg0 : ψ (-ρ 0 x.1) (e x.1) = e x.1 := by
      calc ψ (-ρ 0 x.1) (e x.1)
          = ψ (-ρ 0 x.1) (ψ (ρ 0 x.1) (e x.1)) := by nth_rw 1 [h0]
        _ = ψ (-ρ 0 x.1 + ρ 0 x.1) (e x.1) := (ψ.map_add _ _ _).symm
        _ = e x.1 := by simp
    calc e (ϕ t x.1)
        = ψ (ρ t x.1) (e x.1) := hconj t x.1
      _ = ψ (ρ t x.1) (ψ (-ρ 0 x.1) (e x.1)) := by rw [hneg0]
      _ = ψ (ρ t x.1 - ρ 0 x.1) (e x.1) := by rw [sub_eq_add_neg, ψ.map_add]
  let ϕSub : ℝ → ↥(ϕ.stationarySet)ᶜ → ↥(ϕ.stationarySet)ᶜ :=
    fun s x ↦ ⟨ϕ s x.1, isInvariant_compl_stationarySet ϕ s x.2⟩
  have hϕSub_cont : Continuous (fun p : ℝ × ↥(ϕ.stationarySet)ᶜ ↦ ϕSub p.1 p.2) :=
    (ϕ.continuous continuous_fst (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hθ_cocycle : ∀ (x : ↥(ϕ.stationarySet)ᶜ) (s t : ℝ),
      θ (x, s + t) = θ (x, s) + θ (ϕSub s x, t) := by
    intro x s
    let f₁ : ℝ → ℝ := fun t ↦ θ (x, s + t) - θ (x, s)
    let f₂ : ℝ → ℝ := fun t ↦ θ (ϕSub s x, t)
    have hf₁_cont : Continuous f₁ :=
      ((hθ_tcont x).comp (continuous_const.add continuous_id)).sub continuous_const
    have hf₂_cont : Continuous f₂ := hθ_tcont (ϕSub s x)
    have hf_eq_ψ : ∀ t : ℝ, ψ (f₁ t) (e (ϕ s x.1)) = ψ (f₂ t) (e (ϕ s x.1)) := by
      intro t
      calc ψ (f₁ t) (e (ϕ s x.1))
          = ψ (θ (x, s + t) - θ (x, s)) (ψ (θ (x, s)) (e x.1)) := by rw [hθ_conj x s]
        _ = ψ (θ (x, s + t) - θ (x, s) + θ (x, s)) (e x.1) := (ψ.map_add _ _ _).symm
        _ = ψ (θ (x, s + t)) (e x.1) := by ring_nf
        _ = e (ϕ (s + t) x.1) := (hθ_conj x (s + t)).symm
        _ = e (ϕ t (ϕ s x.1)) := by rw [add_comm s t, ϕ.map_add]
        _ = ψ (f₂ t) (e (ϕ s x.1)) := hθ_conj (ϕSub s x) t
    let S : Set ℝ := {t : ℝ | f₁ t = f₂ t}
    have hS_closed : IsClosed S := isClosed_eq hf₁_cont hf₂_cont
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      have ht₀_eq : f₁ t₀ = f₂ t₀ := ht₀
      let y' : M := ψ (f₁ t₀) (e (ϕ s x.1))
      have hy'_eq : y' = e (ϕ (s + t₀) x.1) := by
        calc y'
            = ψ (θ (x, s + t₀) - θ (x, s)) (ψ (θ (x, s)) (e x.1)) := by
              simp only [y', f₁, hθ_conj x s]
          _ = ψ (θ (x, s + t₀)) (e x.1) := by
              rw [← ψ.map_add, sub_add_cancel]
          _ = e (ϕ (s + t₀) x.1) := (hθ_conj x (s + t₀)).symm
      have hy'_nonstat : y' ∉ ψ.stationarySet := by
        rw [hy'_eq, mem_stationarySet_iff, ← h.isStationaryPt_iff, ← mem_stationarySet_iff]
        exact isInvariant_compl_stationarySet ϕ (s + t₀) x.2
      obtain ⟨H, U₁, ε, c, _, _, hy'U₁, hε_pos, hc_pos, hbound⟩ :=
        exists_local_bebutov_bound ψ hy'_nonstat
      have h1 : ∀ᶠ t in 𝓝 t₀, f₁ t - f₁ t₀ ∈ Icc (-ε) ε :=
        (hf₁_cont.continuousAt.sub (continuousAt_const (y := f₁ t₀)))
          (by simpa [sub_self] using Icc_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos)
      have h2 : ∀ᶠ t in 𝓝 t₀, f₂ t - f₁ t₀ ∈ Icc (-ε) ε :=
        (hf₂_cont.continuousAt.sub (continuousAt_const (y := f₁ t₀)))
          (by simpa [sub_eq_zero.mpr ht₀_eq.symm] using
            Icc_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos)
      filter_upwards [h1, h2] with t hu₁ hu₂
      have hψ_eq : ψ (f₁ t - f₁ t₀) y' = ψ (f₂ t - f₁ t₀) y' := by
        simp only [y', ← ψ.map_add, sub_add_cancel, hf_eq_ψ t]
      have hb := hbound y' hy'U₁ (f₁ t - f₁ t₀) hu₁ (f₂ t - f₁ t₀) hu₂
      rw [hψ_eq, sub_self, abs_zero] at hb
      have hdiff_zero : |(f₂ t - f₁ t₀) - (f₁ t - f₁ t₀)| = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hb hc_pos) (abs_nonneg _)
      have heq_sub : f₂ t - f₁ t = 0 := by
        have := abs_eq_zero.mp hdiff_zero
        linarith
      change f₁ t = f₂ t
      linarith
    have h0S : (0 : ℝ) ∈ S := by simp [S, f₁, f₂, hθ_zero]
    have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, h0S⟩
    intro t
    have ht : t ∈ S := hS_univ ▸ mem_univ t
    have ht' : θ (x, s + t) - θ (x, s) = θ (ϕSub s x, t) := ht
    linarith [ht']
  have hθ_local_cont : ∀ x₀ : ↥(ϕ.stationarySet)ᶜ,
      ∃ (W₀ : Set ↥(ϕ.stationarySet)ᶜ) (δ₀ : ℝ),
        IsOpen W₀ ∧ x₀ ∈ W₀ ∧ 0 < δ₀ ∧
        ∀ p ∈ W₀ ×ˢ Ioo (-δ₀) δ₀, ContinuousAt θ p := by
    intro x₀
    have hy₀ : e x₀.1 ∉ ψ.stationarySet := by
      rw [mem_stationarySet_iff, ← h.isStationaryPt_iff, ← mem_stationarySet_iff]
      exact x₀.2
    obtain ⟨H, U₁, ε, c, hH_cont, hU₁_open, hy₀U₁, hε_pos, hc_pos, hbound⟩ :=
      exists_local_bebutov_bound ψ hy₀
    let Φ : ↥(ϕ.stationarySet)ᶜ × ℝ → M × ℝ :=
      fun p ↦ (e p.1.1, |H (e (ϕ p.2 p.1.1)) - H (e p.1.1)|)
    have hΦ_cont : Continuous Φ := by
      refine Continuous.prodMk (e.continuous.comp (continuous_subtype_val.comp continuous_fst)) ?_
      exact ((hH_cont.comp (e.continuous.comp
        (ϕ.continuous continuous_snd (continuous_subtype_val.comp continuous_fst)))).sub
          (hH_cont.comp (e.continuous.comp (continuous_subtype_val.comp continuous_fst)))).abs
    let Target : Set (M × ℝ) := U₁ ×ˢ Iio (c * (ε / 2))
    have hTarget_open : IsOpen Target := hU₁_open.prod isOpen_Iio
    have hx₀_mem : (x₀, (0 : ℝ)) ∈ Φ ⁻¹' Target := by
      refine ⟨hy₀U₁, ?_⟩
      change |H (e (ϕ 0 x₀.1)) - H (e x₀.1)| < c * (ε / 2)
      rw [ϕ.map_zero_apply, sub_self, abs_zero]
      exact mul_pos hc_pos (half_pos hε_pos)
    obtain ⟨W₀, V₀, hW₀_open, hV₀_open, hx₀W₀, h0V₀, hWV⟩ :=
      isOpen_prod_iff.mp (hTarget_open.preimage hΦ_cont) x₀ 0 hx₀_mem
    obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (hV₀_open.mem_nhds h0V₀)
    have hIoo_sub : Ioo (-δ₀) δ₀ ⊆ V₀ := by
      intro t ht
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have hθ_small : ∀ w ∈ W₀, ∀ t ∈ Ioo (-δ₀) δ₀, θ (w, t) ∈ Icc (-ε) ε := by
      intro w hw t ht
      suffices hlt : |θ (w, t)| < ε / 2 by
        rw [abs_lt] at hlt
        exact ⟨by linarith, by linarith⟩
      by_contra hge
      push Not at hge
      have habs_cont : Continuous (fun u : ℝ ↦ |θ (w, u)|) := (hθ_tcont w).abs
      have hmem_val : ε / 2 ∈ uIcc |θ (w, 0)| |θ (w, t)| := by
        rw [hθ_zero w, abs_zero, uIcc_of_le (abs_nonneg _)]
        exact ⟨(half_pos hε_pos).le, hge⟩
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_uIcc habs_cont.continuousOn hmem_val
      dsimp only at hu_eq
      have hu_Ioo : u ∈ Ioo (-δ₀) δ₀ := by
        rcases le_total 0 t with h0t | ht0
        · rw [uIcc_of_le h0t] at hu_mem
          exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ₀_pos) hu_mem.1,
            lt_of_le_of_lt hu_mem.2 ht.2⟩
        · rw [uIcc_of_ge ht0] at hu_mem
          exact ⟨lt_of_lt_of_le ht.1 hu_mem.1,
            lt_of_le_of_lt hu_mem.2 hδ₀_pos⟩
      have hΦ_wu : Φ (w, u) ∈ Target := @hWV (w, u) ⟨hw, hIoo_sub hu_Ioo⟩
      have hθu_Icc : θ (w, u) ∈ Icc (-ε) ε :=
        mem_Icc.mpr (abs_le.mp (by linarith [hu_eq, hε_pos]))
      have h0_Icc : (0 : ℝ) ∈ Icc (-ε) ε := ⟨(neg_lt_zero.mpr hε_pos).le, hε_pos.le⟩
      have hb := hbound (e w.1) hΦ_wu.1 0 h0_Icc (θ (w, u)) hθu_Icc
      rw [sub_zero, hu_eq, ← hθ_conj w u, ψ.map_zero_apply] at hb
      exact not_lt_of_ge hb hΦ_wu.2
    refine ⟨W₀, δ₀, hW₀_open, hx₀W₀, hδ₀_pos, ?_⟩
    rintro ⟨w₁, t₁⟩ ⟨hw₁, ht₁⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro η hη_pos
    let G : ↥(ϕ.stationarySet)ᶜ × ℝ → ℝ :=
      fun p ↦ H (e (ϕ p.2 p.1.1)) - H (ψ (θ (w₁, t₁)) (e p.1.1))
    have hG_cont : Continuous G :=
      (hH_cont.comp (e.continuous.comp
        (ϕ.continuous continuous_snd (continuous_subtype_val.comp continuous_fst)))).sub
        (hH_cont.comp ((ψ.continuous_toFun (θ (w₁, t₁))).comp
          (e.continuous.comp (continuous_subtype_val.comp continuous_fst))))
    have hG_zero : G (w₁, t₁) = 0 := by simp [G, hθ_conj w₁ t₁]
    have hopen_box : IsOpen (W₀ ×ˢ Ioo (-δ₀) δ₀) := hW₀_open.prod isOpen_Ioo
    have hev1 : ∀ᶠ p in 𝓝 (w₁, t₁), p ∈ W₀ ×ˢ Ioo (-δ₀) δ₀ :=
      hopen_box.mem_nhds ⟨hw₁, ht₁⟩
    have hev2 : ∀ᶠ p in 𝓝 (w₁, t₁), |G p| < c * η := by
      have hball_G : Ioo (-(c * η)) (c * η) ∈ 𝓝 (G (w₁, t₁)) := by
        rw [hG_zero]
        exact Ioo_mem_nhds (neg_lt_zero.mpr (mul_pos hc_pos hη_pos)) (mul_pos hc_pos hη_pos)
      filter_upwards [hG_cont.continuousAt hball_G] with p hp
      exact abs_lt.mpr hp
    filter_upwards [hev1, hev2] with p ⟨hw₂, ht₂⟩ hGp
    have hew₂ : e p.1.1 ∈ U₁ := (@hWV p ⟨hw₂, hIoo_sub ht₂⟩).1
    have hb := hbound (e p.1.1) hew₂ (θ (w₁, t₁)) (hθ_small w₁ hw₁ t₁ ht₁)
      (θ p) (hθ_small p.1 hw₂ p.2 ht₂)
    have hHG : H (ψ (θ p) (e p.1.1)) - H (ψ (θ (w₁, t₁)) (e p.1.1)) = G p := by
      simp only [G, ← hθ_conj p.1 p.2]
    rw [hHG] at hb
    rw [Real.dist_eq]
    exact ((lt_div_iff₀' hc_pos).mpr (lt_of_le_of_lt hb hGp)).trans_eq
      (mul_div_cancel_left₀ η hc_pos.ne')
  have hθ_telescope : ∀ (N : ℕ) (w : ↥(ϕ.stationarySet)ᶜ) (u : ℝ),
      θ (w, (N : ℝ) * u) = ∑ k ∈ Finset.range N, θ (ϕSub ((k : ℝ) * u) w, u) := by
    intro N
    induction N with
    | zero =>
      intro w u
      simp [hθ_zero]
    | succ N ih =>
      intro w u
      have hmul : ((N + 1 : ℕ) : ℝ) * u = (N : ℝ) * u + u := by push_cast; ring
      rw [hmul, hθ_cocycle w ((N : ℝ) * u) u, ih w u, Finset.sum_range_succ]
  have hθ_cont : Continuous θ := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, t₀⟩
    choose W δ hW_open hxW hδ_pos hW_cont using hθ_local_cont
    let K : Set ℝ := uIcc 0 t₀
    have hK_cpt : IsCompact K := isCompact_uIcc
    have hcover : K ⊆ ⋃ s ∈ K, (fun u : ℝ ↦ ϕSub u x) ⁻¹' W (ϕSub s x) := by
      intro s hs
      exact mem_biUnion hs (hxW (ϕSub s x))
    have hopen_pre : ∀ s : ℝ, IsOpen ((fun u : ℝ ↦ ϕSub u x) ⁻¹' W (ϕSub s x)) :=
      fun s ↦
        (hW_open (ϕSub s x)).preimage (hϕSub_cont.comp (continuous_id.prodMk continuous_const))
    obtain ⟨tSet, _, ht_fin, ht_cover⟩ :=
      hK_cpt.elim_finite_subcover_image (fun s _ ↦ hopen_pre s) hcover
    let F : Finset ℝ := ht_fin.toFinset
    have h0K : (0 : ℝ) ∈ K := left_mem_uIcc
    obtain ⟨i₀, hi₀t, _⟩ := mem_iUnion₂.mp (ht_cover h0K)
    have hF_ne : F.Nonempty := ⟨i₀, ht_fin.mem_toFinset.mpr hi₀t⟩
    let δ_min : ℝ := F.inf' hF_ne (fun s ↦ δ (ϕSub s x))
    have hδ_min_pos : 0 < δ_min :=
      (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hδ_pos (ϕSub s x)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|t₀| / δ_min)
    let N : ℕ := max N₀ 1
    have hN_pos : 0 < (N : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
    have hstep_lt : |t₀ / (N : ℝ)| < δ_min := by
      rw [abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
      have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₀ 1
      have hlt1 : |t₀| < (N₀ : ℝ) * δ_min := (div_lt_iff₀ hδ_min_pos).mp hN₀
      nlinarith
    have hθ_eq_sum : θ = fun p : ↥(ϕ.stationarySet)ᶜ × ℝ ↦
        ∑ k ∈ Finset.range N,
          θ (ϕSub ((k : ℝ) * (p.2 / (N : ℝ))) p.1, p.2 / (N : ℝ)) := by
      ext p
      have hmul : (N : ℝ) * (p.2 / (N : ℝ)) = p.2 := mul_div_cancel₀ p.2 hN_pos.ne'
      rw [← hθ_telescope N p.1 (p.2 / (N : ℝ)), hmul]
    rw [hθ_eq_sum]
    have hterm_cont : ∀ k < N, ContinuousAt (fun p : ↥(ϕ.stationarySet)ᶜ × ℝ ↦
        θ (ϕSub ((k : ℝ) * (p.2 / (N : ℝ))) p.1, p.2 / (N : ℝ))) (x, t₀) := by
      intro k hk_lt
      let stepMap : ↥(ϕ.stationarySet)ᶜ × ℝ → ↥(ϕ.stationarySet)ᶜ × ℝ :=
        fun p ↦ (ϕSub ((k : ℝ) * (p.2 / (N : ℝ))) p.1, p.2 / (N : ℝ))
      have hstep_cont : Continuous stepMap :=
        (hϕSub_cont.comp
          ((continuous_const.mul (continuous_snd.div_const (N : ℝ))).prodMk
            continuous_fst)).prodMk (continuous_snd.div_const (N : ℝ))
      let sk : ℝ := (k : ℝ) * (t₀ / (N : ℝ))
      have hsk_mem : sk ∈ K := by
        have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_lt.le
        have hN_mul : (N : ℝ) * (t₀ / (N : ℝ)) = t₀ := mul_div_cancel₀ t₀ hN_pos.ne'
        rcases le_total 0 t₀ with ht₀ | ht₀
        · dsimp only [K]
          rw [uIcc_of_le ht₀]
          have hdiv_nonneg : 0 ≤ t₀ / (N : ℝ) := div_nonneg ht₀ hN_pos.le
          exact ⟨mul_nonneg hk_nonneg hdiv_nonneg,
            (mul_le_mul_of_nonneg_right hk_le_N hdiv_nonneg).trans_eq hN_mul⟩
        · dsimp only [K]
          rw [uIcc_of_ge ht₀]
          have hdiv_nonpos : t₀ / (N : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht₀ hN_pos.le
          exact ⟨hN_mul.symm.trans_le (mul_le_mul_of_nonpos_right hk_le_N hdiv_nonpos),
            mul_nonpos_of_nonneg_of_nonpos hk_nonneg hdiv_nonpos⟩
      obtain ⟨s, hst, hsk_W⟩ := mem_iUnion₂.mp (ht_cover hsk_mem)
      have hsF : s ∈ F := ht_fin.mem_toFinset.mpr hst
      have hδ_le : δ_min ≤ δ (ϕSub s x) := Finset.inf'_le (fun u ↦ δ (ϕSub u x)) hsF
      have ht_Ioo : t₀ / (N : ℝ) ∈ Ioo (-δ (ϕSub s x)) (δ (ϕSub s x)) :=
        abs_lt.mp (lt_of_lt_of_le hstep_lt hδ_le)
      exact (hW_cont (ϕSub s x) (stepMap (x, t₀)) ⟨hsk_W, ht_Ioo⟩).comp hstep_cont.continuousAt
    have hsum_cont : ∀ m ≤ N, ContinuousAt (fun p : ↥(ϕ.stationarySet)ᶜ × ℝ ↦
        ∑ k ∈ Finset.range m,
          θ (ϕSub ((k : ℝ) * (p.2 / (N : ℝ))) p.1, p.2 / (N : ℝ))) (x, t₀) := by
      intro m hm
      induction m with
      | zero =>
        simp only [Finset.sum_range_zero]
        exact continuousAt_const
      | succ m ih =>
        have hfun : (fun p : ↥(ϕ.stationarySet)ᶜ × ℝ ↦
            ∑ k ∈ Finset.range (m + 1),
              θ (ϕSub ((k : ℝ) * (p.2 / (N : ℝ))) p.1, p.2 / (N : ℝ))) =
            fun p ↦ (∑ k ∈ Finset.range m,
              θ (ϕSub ((k : ℝ) * (p.2 / (N : ℝ))) p.1, p.2 / (N : ℝ))) +
              θ (ϕSub ((m : ℝ) * (p.2 / (N : ℝ))) p.1, p.2 / (N : ℝ)) :=
          funext fun _ ↦ Finset.sum_range_succ _ m
        rw [hfun]
        exact (ih (Nat.le_of_succ_le hm)).add (hterm_cont m (Nat.lt_of_succ_le hm))
    exact hsum_cont N le_rfl
  exact ⟨θ, ⟨hθ_cont, fun x ↦ ⟨hθ_zero x, hθ_mono x⟩, hθ_cocycle⟩, hθ_conj⟩

end RohlinCocycle

/-! ### 2. Integral formula for natural time-changed vector-field flows -/

section NaturalTimeChangeFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] {r : ℕ∞} [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For any natural time-changed flow from `toFlow X hr` to `toFlow Y hr` with cocycle $\theta$
on a compact boundaryless Riemannian manifold $M$, the reparameterized time equals
$\theta(x, t) = \int_0^t (\|X(\varphi_s(x))\| / \|Y(\varphi_s(x))\|)\,\mathrm{d}s$ for every
$x \notin \mathrm{Fix}(\mathrm{toFlow}\;X\;hr)$ and $t \in \mathbb{R}$. -/
theorem reparam_eq_integral_norm_div_of_isNaturalTimeChangedFlow
    {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯} {hr : 1 ≤ r}
    {θ : ↥((toFlow X hr).stationarySet)ᶜ × ℝ → ℝ}
    (h : IsNaturalTimeChangedFlow X Y hr θ)
    (x : ↥((toFlow X hr).stationarySet)ᶜ) (t : ℝ) :
    θ (x, t) = ∫ s in (0 : ℝ)..t, ‖X (toFlow X hr s x.1)‖ / ‖Y (toFlow X hr s x.1)‖ := by
  have hderiv0 : ∀ y : ↥((toFlow X hr).stationarySet)ᶜ,
      HasDerivAt (fun u : ℝ ↦ θ (y, u)) (‖X y.1‖ / ‖Y y.1‖) 0 ∧ Y y.1 ≠ 0 := by
    intro y
    let U : Opens M :=
      ⟨((toFlow X hr).stationarySet)ᶜ, (toFlow X hr).isClosed_stationarySet.isOpen_compl⟩
    let yU : U := ⟨y.1, y.2⟩
    let g : ℝ → ℝ := fun u ↦ θ (y, u)
    have hg_cmdiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 g :=
      (h.contMDiff.comp (contMDiff_const (c := yU) |>.prodMk contMDiff_id)).of_le
        (by exact_mod_cast hr)
    have hg_cdiff : ContDiff ℝ 1 g := contMDiff_iff_contDiff.mp hg_cmdiff
    have hg_deriv : HasDerivAt g (deriv g 0) 0 :=
      (hg_cdiff.differentiable one_ne_zero).differentiableAt.hasDerivAt
    let γX : ℝ → M := fun u ↦ toFlow X hr u y.1
    let γY : ℝ → M := fun s ↦ toFlow Y hr s y.1
    have hcomp : γY ∘ g = γX := by
      ext u
      exact h.1.apply_reparam y u
    have hvelX : TauCeti.Manifold.curveVelocity I γX 0 = X (γX 0) :=
      TauCeti.Manifold.curveVelocityWithin_univ (I := I) (γ := γX) ▸
        TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (isMIntegralCurve_toFlow X hr y.1 0).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    have hvelY : TauCeti.Manifold.curveVelocity I γY 0 = Y (γY 0) :=
      TauCeti.Manifold.curveVelocityWithin_univ (I := I) (γ := γY) ▸
        TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (isMIntegralCurve_toFlow Y hr y.1 0).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    have hg0 : g 0 = 0 := h.1.1.map_zero y
    have hmdiffY : MDifferentiableAt 𝓘(ℝ) I γY (g 0) := by
      rw [hg0]
      exact (isMIntegralCurve_toFlow Y hr y.1 0).mdifferentiableAt
    have hchain := TauCeti.Manifold.curveVelocity_comp (I := I) (γ := γY) hg_deriv hmdiffY
    rw [hcomp, hg0, hvelX, hvelY] at hchain
    dsimp only [γX, γY] at hchain
    rw [Flow.map_zero_apply, Flow.map_zero_apply] at hchain
    have hderiv_nonneg : 0 ≤ deriv g 0 := (h.1.1.strictMono y).monotone.deriv_nonneg
    have hnorm_eq : ‖X y.1‖ = deriv g 0 * ‖Y y.1‖ := by
      calc ‖X y.1‖
          = ‖deriv g 0 • Y y.1‖ := congrArg Norm.norm hchain
        _ = |deriv g 0| * ‖Y y.1‖ := norm_smul (deriv g 0) (Y y.1)
        _ = deriv g 0 * ‖Y y.1‖ := by rw [abs_of_nonneg hderiv_nonneg]
    have hXy_ne : X y.1 ≠ 0 :=
      fun h0 ↦ y.2 ((isStationaryPt_toFlow_iff X hr).mpr h0)
    have hYy_ne : Y y.1 ≠ 0 := by
      intro hY0
      rw [hY0, norm_zero, mul_zero] at hnorm_eq
      exact hXy_ne (norm_eq_zero.mp hnorm_eq)
    have hnormY_ne : ‖Y y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hYy_ne
    have hderiv_val : deriv g 0 = ‖X y.1‖ / ‖Y y.1‖ :=
      (eq_div_iff hnormY_ne).mpr hnorm_eq.symm
    exact ⟨hderiv_val ▸ hg_deriv, hYy_ne⟩
  have hderiv_all : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ θ (x, u))
        (‖X (toFlow X hr s x.1)‖ / ‖Y (toFlow X hr s x.1)‖) s := by
    intro s
    let ys : ↥((toFlow X hr).stationarySet)ᶜ :=
      ⟨toFlow X hr s x.1, isInvariant_compl_stationarySet (toFlow X hr) s x.2⟩
    have hd0 : HasDerivAt (fun v : ℝ ↦ θ (ys, v)) (‖X ys.1‖ / ‖Y ys.1‖) (s - s) := by
      simpa [sub_self] using (hderiv0 ys).1
    have hshift : (fun u : ℝ ↦ θ (x, u)) = fun u : ℝ ↦ θ (x, s) + θ (ys, u - s) := by
      ext u
      calc θ (x, u)
          = θ (x, s + (u - s)) := by ring_nf
        _ = θ (x, s) + θ (ys, u - s) := h.1.1.map_add x s (u - s)
    rw [hshift]
    have hsub : HasDerivAt (fun u : ℝ ↦ u - s) 1 s := (hasDerivAt_id s).sub_const s
    have hcomp := HasDerivAt.comp (h₂ := fun v ↦ θ (ys, v)) (h := fun u ↦ u - s) s hd0 hsub
    simpa using hcomp.const_add (θ (x, s))
  have hX_norm_cont : Continuous (fun z : M ↦ ‖X z‖) :=
    (TauCeti.continuous_norm_bundle E (fun z : M ↦ TangentSpace I z)).comp X.contMDiff.continuous
  have hY_norm_cont : Continuous (fun z : M ↦ ‖Y z‖) :=
    (TauCeti.continuous_norm_bundle E (fun z : M ↦ TangentSpace I z)).comp Y.contMDiff.continuous
  have hint_cont :
      Continuous (fun s : ℝ ↦ ‖X (toFlow X hr s x.1)‖ / ‖Y (toFlow X hr s x.1)‖) := by
    have hflow_cont : Continuous (fun s : ℝ ↦ toFlow X hr s x.1) :=
      (toFlow X hr).continuous continuous_id continuous_const
    refine Continuous.div (hX_norm_cont.comp hflow_cont) (hY_norm_cont.comp hflow_cont) fun s ↦ ?_
    let ys : ↥((toFlow X hr).stationarySet)ᶜ :=
      ⟨toFlow X hr s x.1, isInvariant_compl_stationarySet (toFlow X hr) s x.2⟩
    exact norm_ne_zero_iff.mpr (hderiv0 ys).2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv_all s) (hint_cont.intervalIntegrable 0 t)
  rw [hftc, h.1.1.map_zero x, sub_zero]

end NaturalTimeChangeFormula

/-! ### 3. Scalar-multiplied vector fields $\alpha \bullet X$ and global integral time-change -/

section IntegralReparamGeneral

variable {M : Type*} [TopologicalSpace M]

/-- The integral time-reparameterization
$\theta(x, t) = \int_0^t \alpha(\varphi_u(x))^{-1}\,\mathrm{d}u$ associated with a continuous
flow $\varphi$ and scalar multiplier $\alpha \colon M \to \mathbb{R}$. -/
@[expose] def integralReparam (ϕ : Flow ℝ M) (α : M → ℝ) (x : M) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (α (ϕ u x))⁻¹

/-- Unapplied equation for `integralReparam`. -/
lemma integralReparam_def (ϕ : Flow ℝ M) (α : M → ℝ) :
    integralReparam ϕ α = fun x t ↦ ∫ u in (0 : ℝ)..t, (α (ϕ u x))⁻¹ := rfl

/-- Evaluation of `integralReparam` at `(x, t)`. -/
lemma integralReparam_apply (ϕ : Flow ℝ M) (α : M → ℝ) (x : M) (t : ℝ) :
    integralReparam ϕ α x t = ∫ u in (0 : ℝ)..t, (α (ϕ u x))⁻¹ := rfl

/-- Normalization `integralReparam ϕ α x 0 = 0` at $t = 0$. -/
@[simp, grind =]
lemma integralReparam_zero (ϕ : Flow ℝ M) (α : M → ℝ) (x : M) :
    integralReparam ϕ α x 0 = 0 := by
  rw [integralReparam_apply]
  simp

/-- Derivative $\frac{\mathrm{d}}{\mathrm{d}t}\theta(x, t) = \alpha(\varphi_t(x))^{-1}$ along an
orbit where $\alpha$ is positive. -/
theorem hasDerivAt_integralReparam {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (t : ℝ) :
    HasDerivAt (integralReparam ϕ α x) (α (ϕ t x))⁻¹ t := by
  have hcont : Continuous (fun u : ℝ ↦ (α (ϕ u x))⁻¹) :=
    (hα.comp (ϕ.continuous continuous_id continuous_const)).inv₀ fun u ↦ (hpos u).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Strict monotonicity of $t \mapsto \mathrm{integralReparam}\;\varphi\;\alpha\;x\;t$ along an
orbit where $\alpha > 0$. -/
theorem strictMono_integralReparam {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) :
    StrictMono (integralReparam ϕ α x) := by
  refine strictMono_of_deriv_pos ?_
  intro t
  rw [(hasDerivAt_integralReparam hα hpos t).deriv]
  exact inv_pos.mpr (hpos t)

/-- Continuity of $t \mapsto \mathrm{integralReparam}\;\varphi\;\alpha\;x\;t$ along an orbit where
$\alpha > 0$. -/
theorem continuous_integralReparam_apply {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) :
    Continuous (integralReparam ϕ α x) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_integralReparam hα hpos t).continuousAt

/-- Additive cocycle identity for `integralReparam` along an orbit where $\alpha > 0$. -/
theorem integralReparam_add {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (s t : ℝ) :
    integralReparam ϕ α x (s + t) =
      integralReparam ϕ α x s + integralReparam ϕ α (ϕ s x) t := by
  have hcont : Continuous (fun u : ℝ ↦ (α (ϕ u x))⁻¹) :=
    (hα.comp (ϕ.continuous continuous_id continuous_const)).inv₀ fun u ↦ (hpos u).ne'
  simp only [integralReparam_apply]
  have hshift : (∫ u in (0 : ℝ)..t, (α (ϕ u (ϕ s x)))⁻¹) =
      ∫ v in s..(s + t), (α (ϕ v x))⁻¹ := by
    calc (∫ u in (0 : ℝ)..t, (α (ϕ u (ϕ s x)))⁻¹)
        = ∫ u in (0 : ℝ)..t, (α (ϕ (u + s) x))⁻¹ := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [ϕ.map_add]
      _ = ∫ v in (0 + s)..(t + s), (α (ϕ v x))⁻¹ :=
          intervalIntegral.integral_comp_add_right (fun v ↦ (α (ϕ v x))⁻¹) s
      _ = ∫ v in s..(s + t), (α (ϕ v x))⁻¹ := by rw [zero_add, add_comm t s]
  rw [hshift, intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s (s + t))]

/-- Lower bound $t \le \mathrm{integralReparam}\;\varphi\;\alpha\;x\;t$ for $t \ge 0$ when
$0 < \alpha \le 1$ along the orbit of $x$. -/
theorem self_le_integralReparam_of_nonneg {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (hle : ∀ u : ℝ, α (ϕ u x) ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ integralReparam ϕ α x t := by
  have hcont : Continuous (fun u : ℝ ↦ (α (ϕ u x))⁻¹) :=
    (hα.comp (ϕ.continuous continuous_id continuous_const)).inv₀ fun u ↦ (hpos u).ne'
  have h1 : ∫ _ in (0 : ℝ)..t, (1 : ℝ) ≤ ∫ u in (0 : ℝ)..t, (α (ϕ u x))⁻¹ :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const (hcont.intervalIntegrable 0 t)
      fun u _ ↦ (one_le_inv₀ (hpos u)).mpr (hle u)
  simpa [integralReparam_apply] using h1

/-- Upper bound $\mathrm{integralReparam}\;\varphi\;\alpha\;x\;t \le t$ for $t \le 0$ when
$0 < \alpha \le 1$ along the orbit of $x$. -/
theorem integralReparam_le_self_of_nonpos {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (hle : ∀ u : ℝ, α (ϕ u x) ≤ 1) {t : ℝ} (ht : t ≤ 0) :
    integralReparam ϕ α x t ≤ t := by
  have hcont : Continuous (fun u : ℝ ↦ (α (ϕ u x))⁻¹) :=
    (hα.comp (ϕ.continuous continuous_id continuous_const)).inv₀ fun u ↦ (hpos u).ne'
  have h1 : ∫ _ in t..(0 : ℝ), (1 : ℝ) ≤ ∫ u in t..(0 : ℝ), (α (ϕ u x))⁻¹ :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const (hcont.intervalIntegrable t 0)
      fun u _ ↦ (one_le_inv₀ (hpos u)).mpr (hle u)
  rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul, mul_one,
    intervalIntegral.integral_symm 0 t] at h1
  rw [integralReparam_apply]
  linarith [h1]

/-- Surjectivity of $t \mapsto \mathrm{integralReparam}\;\varphi\;\alpha\;x\;t$ when
$0 < \alpha \le 1$ along the orbit of $x$. -/
theorem surjective_integralReparam {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (hle : ∀ u : ℝ, α (ϕ u x) ≤ 1) :
    Function.Surjective (integralReparam ϕ α x) := by
  intro y
  let a : ℝ := min y 0
  let b : ℝ := max y 0
  have hab : a ≤ b := (min_le_right y 0).trans (le_max_right y 0)
  have ha : integralReparam ϕ α x a ≤ y :=
    (integralReparam_le_self_of_nonpos hα hpos hle (min_le_right y 0)).trans (min_le_left y 0)
  have hb : y ≤ integralReparam ϕ α x b :=
    (le_max_left y 0).trans (self_le_integralReparam_of_nonneg hα hpos hle (le_max_right y 0))
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab
    (continuous_integralReparam_apply hα hpos).continuousOn ⟨ha, hb⟩
  exact ⟨t, ht⟩

private lemma exists_inv_integralReparam {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (hsurj : Function.Surjective (integralReparam ϕ α x)) :
    ∃ σ : ℝ → ℝ,
      StrictMono σ ∧ Continuous σ ∧ σ 0 = 0 ∧
      (∀ s : ℝ, integralReparam ϕ α x (σ s) = s) ∧
      (∀ t : ℝ, σ (integralReparam ϕ α x t) = t) ∧
      ∀ s : ℝ, HasDerivAt σ (α (ϕ (σ s) x)) s := by
  let e : ℝ ≃o ℝ := (strictMono_integralReparam hα hpos).orderIsoOfSurjective _ hsurj
  let σ : ℝ → ℝ := e.symm
  have hσ_mono : StrictMono σ := e.symm.strictMono
  have hσ_cont : Continuous σ := e.symm.toHomeomorph.continuous
  have hright : ∀ s : ℝ, integralReparam ϕ α x (σ s) = s := e.apply_symm_apply
  have hleft : ∀ t : ℝ, σ (integralReparam ϕ α x t) = t := e.symm_apply_apply
  have hσ0 : σ 0 = 0 := by simpa using hleft 0
  refine ⟨σ, hσ_mono, hσ_cont, hσ0, hright, hleft, fun s ↦ ?_⟩
  have hd := HasDerivAt.of_local_left_inverse hσ_cont.continuousAt
    (hasDerivAt_integralReparam hα hpos (σ s))
    (inv_ne_zero (hpos (σ s)).ne') (Filter.Eventually.of_forall hright)
  rwa [inv_inv] at hd

end IntegralReparamGeneral

section ScalarMultipliedVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] {r : ℕ∞} [IsManifold I 1 M]

/-- The stationary set of `toFlow (α • X) hr` decomposes as
$\{x \in M \mid \alpha(x) = 0\} \cup \mathrm{Fix}(\mathrm{toFlow}\;X\;hr)$. -/
theorem stationarySet_toFlow_smul (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) :
    (toFlow (α • X) hr).stationarySet = {x : M | α x = 0} ∪ (toFlow X hr).stationarySet := by
  ext x
  simp [stationarySet_toFlow, smul_eq_zero]

/-- Global ODE time-change along a single regular orbit: if $0 < \alpha(\varphi_u(x)) \le 1$
along the orbit of $x$, then
$\mathrm{toFlow}(\alpha \bullet X, hr)_{\theta(x, t)}(x) = \mathrm{toFlow}(X, hr)_t(x)$ for all
$t \in \mathbb{R}$. -/
theorem toFlow_smul_integralReparam (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (toFlow X hr u x))
    (hle : ∀ u : ℝ, α (toFlow X hr u x) ≤ 1) (t : ℝ) :
    toFlow (α • X) hr (integralReparam (toFlow X hr) α x t) x = toFlow X hr t x := by
  have hsurj := surjective_integralReparam α.contMDiff.continuous hpos hle
  obtain ⟨σ, _, _, hσ0, _, hleft, hσ_deriv⟩ :=
    exists_inv_integralReparam α.contMDiff.continuous hpos hsurj
  let γ : ℝ → M := (fun u ↦ toFlow X hr u x) ∘ σ
  have hγ0 : γ 0 = x := by simp [γ, hσ0]
  have hγ_ic : IsMIntegralCurve γ (α • X) := by
    intro s
    have hX : HasMFDerivAt 𝓘(ℝ) I (fun u ↦ toFlow X hr u x) (σ s)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ s))) :=
      isMIntegralCurve_toFlow X hr x (σ s)
    have hσ_mf : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) σ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (α (γ s))) :=
      (hσ_deriv s).hasFDerivAt.hasMFDerivAt
    have hL : ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ s))).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (α (γ s))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight ((α • X) (γ s)) := by
      ext1
      simp
    exact hL ▸ HasMFDerivAt.comp s hX hσ_mf
  have hflow_eq := toFlow_eq_of_isMIntegralCurve (α • X) hr hγ_ic
    (integralReparam (toFlow X hr) α x t)
  rw [hγ0] at hflow_eq
  dsimp only [γ, Function.comp_apply] at hflow_eq
  rwa [hleft t] at hflow_eq

/-- Along any orbit where $0 < \alpha \le 1$, the global flows of $\alpha \bullet X$ and $X$
have identical orbits. -/
theorem orbit_toFlow_smul_eq (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (toFlow X hr u x))
    (hle : ∀ u : ℝ, α (toFlow X hr u x) ≤ 1) :
    (toFlow (α • X) hr).orbit x = (toFlow X hr).orbit x := by
  have hsurj := surjective_integralReparam α.contMDiff.continuous hpos hle
  ext y
  simp only [mem_orbit_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hsurj s
    exact ⟨t, by rwa [← toFlow_smul_integralReparam α X hr hpos hle t]⟩
  · exact ⟨integralReparam (toFlow X hr) α x t,
      by rwa [toFlow_smul_integralReparam α X hr hpos hle t]⟩

/-- When $0 < \alpha(x) \le 1$ for every $x \notin \mathrm{Fix}(\mathrm{toFlow}\;X\;hr)$,
`toFlow (α • X) hr` is a time-changed flow from `toFlow X hr` via `integralReparam`. -/
theorem isTimeChangedFlow_toFlow_smul_of_pos_on_compl (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (hα : ∀ x ∉ (toFlow X hr).stationarySet, 0 < α x ∧ α x ≤ 1) :
    IsTimeChangedFlow (toFlow X hr) (toFlow (α • X) hr)
      (fun p ↦ integralReparam (toFlow X hr) α p.1.1 p.2) := by
  let ϕ := toFlow X hr
  have horb : ∀ (x : ↥(ϕ.stationarySet)ᶜ) (u : ℝ), 0 < α (ϕ u x.1) ∧ α (ϕ u x.1) ≤ 1 :=
    fun x u ↦ hα (ϕ u x.1) (isInvariant_compl_stationarySet ϕ u x.2)
  have hθ_cont :
      Continuous (fun p : ↥(ϕ.stationarySet)ᶜ × ℝ ↦ integralReparam ϕ α p.1.1 p.2) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ↥(ϕ.stationarySet)ᶜ × ℝ) (u : ℝ) ↦ (α (ϕ u p.1.1))⁻¹) ?_ continuous_snd
    exact (α.contMDiff.continuous.comp (ϕ.continuous continuous_snd
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).inv₀
      fun q ↦ (horb q.1.1 q.2).1.ne'
  refine ⟨⟨hθ_cont, fun x ↦ ⟨integralReparam_zero ϕ α x.1,
    strictMono_integralReparam α.contMDiff.continuous fun u ↦ (horb x u).1⟩,
    fun x s t ↦ integralReparam_add α.contMDiff.continuous (fun u ↦ (horb x u).1) s t⟩,
    fun x t ↦ toFlow_smul_integralReparam α X hr (fun u ↦ (horb x u).1) (fun u ↦ (horb x u).2) t,
    fun x hx t ↦ ?_⟩
  have hx' : x ∈ (toFlow (α • X) hr).stationarySet := by
    rw [stationarySet_toFlow_smul]
    exact Or.inr hx
  exact hx' t

/-- On a $C^r$ compact boundaryless manifold $M$, when $0 < \alpha(x) \le 1$ for every
$x \notin \mathrm{Fix}(\mathrm{toFlow}\;X\;hr)$, $\alpha \bullet X$ induces a natural time-changed
flow from $X$ via `integralReparam`. -/
theorem isNaturalTimeChangedFlow_smul_of_pos_on_compl [IsManifold I r M]
    (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (hα : ∀ x ∉ (toFlow X hr).stationarySet, 0 < α x ∧ α x ≤ 1) :
    IsNaturalTimeChangedFlow X (α • X) hr
      (fun p ↦ integralReparam (toFlow X hr) α p.1.1 p.2) := by
  let ϕ := toFlow X hr
  let U : Opens M := ⟨(ϕ.stationarySet)ᶜ, ϕ.isClosed_stationarySet.isOpen_compl⟩
  refine ⟨isTimeChangedFlow_toFlow_smul_of_pos_on_compl α X hr hα, ?_⟩
  have hscale : (fun q : U × ℝ ↦ integralReparam ϕ α q.1.1 q.2) =
      fun q : U × ℝ ↦ q.2 * ∫ s in (0 : ℝ)..1, (α (ϕ (q.2 * s) q.1.1))⁻¹ := by
    ext ⟨x, t⟩
    have hmul := intervalIntegral.smul_integral_comp_mul_left
      (f := fun u : ℝ ↦ (α (ϕ u x.1))⁻¹) (a := (0 : ℝ)) (b := 1) t
    simpa [integralReparam_apply, smul_eq_mul] using hmul.symm
  rw [hscale]
  refine contMDiff_snd.mul (fun ⟨x₀, t₀⟩ ↦ ?_)
  let p₀ : M := x₀.1
  let e := extChartAt I p₀
  have hp₀_int : e p₀ ∈ interior e.target :=
    I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I) (x := p₀))
  have hsymm_contAt : ContinuousAt e.symm (e p₀) :=
    (continuousOn_extChartAt_symm p₀).continuousAt
      (mem_of_superset (isOpen_interior.mem_nhds hp₀_int) interior_subset)
  have hU_nhds : e.symm ⁻¹' U.1 ∈ 𝓝 (e p₀) := by
    refine hsymm_contAt.preimage_mem_nhds ?_
    rw [e.left_inv (mem_extChartAt_source p₀)]
    exact U.2.mem_nhds x₀.2
  obtain ⟨V₀, hV₀_sub, hV₀_open, hep₀_V₀⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem (isOpen_interior.mem_nhds hp₀_int) hU_nhds)
  let V : Set (E × ℝ) := V₀ ×ˢ Set.univ
  have hV_open : IsOpen V := hV₀_open.prod isOpen_univ
  let f : (E × ℝ) → ℝ → ℝ := fun wt s ↦ (α (ϕ (wt.2 * s) (e.symm wt.1)))⁻¹
  have hϕ_cr : ContMDiff (𝓘(ℝ).prod I) I r (fun p : ℝ × M ↦ ϕ p.1 p.2) :=
    isCrFlow_iff_contMDiff_uncurry.mp (isCrFlow_toFlow X hr)
  have hf_cmdiff : ContMDiffOn 𝓘(ℝ, (E × ℝ) × ℝ) 𝓘(ℝ) r f.uncurry (V ×ˢ Set.univ) := by
    intro ⟨⟨z, t⟩, s⟩ hzts
    have hzV₀ : z ∈ V₀ := hzts.1.1
    have hz_int : z ∈ interior e.target := (hV₀_sub hzV₀).1
    have hz_U : e.symm z ∈ U.1 := (hV₀_sub hzV₀).2
    have hproj_z : ContMDiff 𝓘(ℝ, (E × ℝ) × ℝ) 𝓘(ℝ, E) r (fun p : (E × ℝ) × ℝ ↦ p.1.1) :=
      ((ContinuousLinearMap.fst ℝ E ℝ).comp
        (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ)).contDiff.contMDiff
    have hproj_ts : ContMDiff 𝓘(ℝ, (E × ℝ) × ℝ) 𝓘(ℝ) r (fun p : (E × ℝ) × ℝ ↦ p.1.2 * p.2) :=
      (((ContinuousLinearMap.snd ℝ E ℝ).comp
        (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ)).contDiff.mul
        (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ).contDiff).contMDiff
    have he_symm : ContMDiffAt 𝓘(ℝ, E) I r e.symm z :=
      (contMDiffOn_extChartAt_symm p₀ z (interior_subset hz_int)).contMDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds hz_int) interior_subset)
    have harg : ContMDiffAt 𝓘(ℝ, (E × ℝ) × ℝ) (𝓘(ℝ).prod I) r
        (fun p : (E × ℝ) × ℝ ↦ (p.1.2 * p.2, e.symm p.1.1)) ((z, t), s) :=
      hproj_ts.contMDiffAt.prodMk (he_symm.comp ((z, t), s) hproj_z.contMDiffAt)
    have hα_at : ContMDiffAt 𝓘(ℝ, (E × ℝ) × ℝ) 𝓘(ℝ) r
        (fun p : (E × ℝ) × ℝ ↦ α (ϕ (p.1.2 * p.2) (e.symm p.1.1))) ((z, t), s) :=
      (α.contMDiff.comp hϕ_cr).contMDiffAt.comp ((z, t), s) harg
    have hne : α (ϕ (t * s) (e.symm z)) ≠ 0 :=
      (hα _ (isInvariant_compl_stationarySet ϕ (t * s) hz_U)).1.ne'
    exact (hα_at.inv₀ hne).contMDiffWithinAt
  have hf_cdiff : ContDiffOn ℝ r f.uncurry (V ×ˢ uIcc (0 : ℝ) 1) :=
    (contMDiffOn_iff_contDiffOn.mp hf_cmdiff).mono (Set.prod_mono_right (subset_univ _))
  have hint_cdiff : ContDiffOn ℝ r (fun wt : E × ℝ ↦ ∫ s in (0 : ℝ)..1, f wt s) V :=
    hf_cdiff.parametric_intervalIntegral hV_open
  have hint_cmdiffAt : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ) r
      (fun wt : E × ℝ ↦ ∫ s in (0 : ℝ)..1, f wt s) (e p₀, t₀) :=
    contMDiffAt_iff_contDiffAt.mpr
      (hint_cdiff.contDiffAt (hV_open.mem_nhds ⟨hep₀_V₀, trivial⟩))
  have hΨ_fst : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E) r (fun q : U × ℝ ↦ e q.1.1) (x₀, t₀) :=
    (contMDiffAt_extChartAt (I := I) (x := p₀)).comp (x₀, t₀)
      (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt
  have hΨ : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E × ℝ) r (fun q : U × ℝ ↦ (e q.1.1, q.2)) (x₀, t₀) :=
    contMDiffWithinAt_univ.mp
      ((contMDiffWithinAt_univ.mpr hΨ_fst).prodMk_space
        (contMDiffWithinAt_univ.mpr contMDiff_snd.contMDiffAt))
  have hcomp := hint_cmdiffAt.comp (x₀, t₀) hΨ
  refine hcomp.congr_of_eventuallyEq ?_
  have hsrc_nhds : (fun q : U × ℝ ↦ q.1.1) ⁻¹' e.source ∈ 𝓝 (x₀, t₀) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds p₀)
  filter_upwards [hsrc_nhds] with ⟨x, t⟩ hx_src
  dsimp only [Function.comp_apply, f]
  simp only [e.left_inv hx_src]

/-- When $0 < \alpha(x) \le 1$ off $\mathrm{Fix}(\mathrm{toFlow}\;X\;hr)$, every point $x \in M$
has the same orbit under `toFlow (α • X) hr` and `toFlow X hr`. -/
theorem orbit_toFlow_smul_eq_of_pos_on_compl (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (hα : ∀ x ∉ (toFlow X hr).stationarySet, 0 < α x ∧ α x ≤ 1) (x : M) :
    (toFlow (α • X) hr).orbit x = (toFlow X hr).orbit x := by
  by_cases hx : x ∈ (toFlow X hr).stationarySet
  · have hx' : (toFlow (α • X) hr).IsStationaryPt x := by
      rw [← mem_stationarySet_iff, stationarySet_toFlow_smul]
      exact Or.inr hx
    rw [((toFlow (α • X) hr).isStationaryPt_iff_orbit_eq_singleton).mp hx',
      ((toFlow X hr).isStationaryPt_iff_orbit_eq_singleton).mp hx]
  · exact orbit_toFlow_smul_eq α X hr
      (fun u ↦ (hα _ (isInvariant_compl_stationarySet (toFlow X hr) u hx)).1)
      (fun u ↦ (hα _ (isInvariant_compl_stationarySet (toFlow X hr) u hx)).2)

/-- Topological transitivity (existence of a dense orbit) transfers from `toFlow X hr` to
`toFlow (α • X) hr` whenever $0 < \alpha \le 1$ off $\mathrm{Fix}(\mathrm{toFlow}\;X\;hr)$. -/
theorem exists_dense_orbit_toFlow_smul_of_pos_on_compl (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (hα : ∀ x ∉ (toFlow X hr).stationarySet, 0 < α x ∧ α x ≤ 1)
    (hdense : ∃ x : M, Dense ((toFlow X hr).orbit x)) :
    ∃ x : M, Dense ((toFlow (α • X) hr).orbit x) := by
  obtain ⟨x, hx⟩ := hdense
  exact ⟨x, (orbit_toFlow_smul_eq_of_pos_on_compl α X hr hα x).symm ▸ hx⟩

end ScalarMultipliedVectorField

/-! ### 4. Weighted invariant and ergodic measure density under time-change -/

section WeightedInvariantMeasure

private lemma lintegral_add_right_volume (g : ℝ → ℝ≥0∞) (c : ℝ) :
    ∫⁻ t : ℝ, g (t + c) ∂volume = ∫⁻ v : ℝ, g v ∂volume := by
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    MeasurableSet.univ
    (f := fun t : ℝ ↦ t + c) (f' := fun _ : ℝ ↦ (1 : ℝ))
    (fun t _ ↦ ((hasDerivAt_id t).add_const c).hasDerivWithinAt)
    (add_left_injective c).injOn g
  have himg : (fun t : ℝ ↦ t + c) '' Set.univ = Set.univ :=
    Set.image_univ.trans (add_right_surjective c).range_eq
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hjac
  simpa using hjac.symm

private lemma lintegral_indicator_Ioc_zero_one_add (c : ℝ) :
    ∫⁻ t : ℝ, (Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (t + c) ∂volume = 1 := by
  rw [lintegral_add_right_volume, lintegral_indicator measurableSet_Ioc]
  simp [Real.volume_Ioc]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

private lemma measurable_integralReparam_const (ϕ : Flow ℝ M) {α : M → ℝ} (hα : Continuous α)
    (c : ℝ) : Measurable (fun q : M ↦ integralReparam ϕ α q c) := by
  have hF : Measurable (fun p : M × ℝ ↦ (α (ϕ p.2 p.1))⁻¹) :=
    ((hα.comp (ϕ.continuous continuous_snd continuous_fst)).measurable).inv
  have h1 : StronglyMeasurable
      (fun q : M ↦ ∫ u in uIoc 0 c, (α (ϕ u q))⁻¹ ∂volume) :=
    hF.stronglyMeasurable.integral_prod_right
  have heq : (fun q : M ↦ integralReparam ϕ α q c) =
      fun q : M ↦ (if (0 : ℝ) ≤ c then (1 : ℝ) else -1) •
        ∫ u in uIoc 0 c, (α (ϕ u q))⁻¹ ∂volume := by
    ext q
    exact intervalIntegral.intervalIntegral_eq_integral_uIoc _ 0 c volume
  rw [heq]
  exact (h1.const_smul (if (0 : ℝ) ≤ c then (1 : ℝ) else -1)).measurable

omit [TopologicalSpace M] [BorelSpace M] in
/-- If $\mu$ is a finite measure on $M$ and $\alpha(q) \le 1$ everywhere, then the weighted
measure $\mu.\mathrm{withDensity}(\alpha)$ is finite. -/
theorem isFiniteMeasure_withDensity_of_le_one {μ : Measure M} [IsFiniteMeasure μ]
    {α : M → ℝ} (hα_le : ∀ q : M, α q ≤ 1) :
    IsFiniteMeasure (μ.withDensity (fun q ↦ ENNReal.ofReal (α q))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ q, ENNReal.ofReal (α q) ∂μ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ :=
    lintegral_mono fun q ↦ ENNReal.ofReal_le_one.mpr (hα_le q)
  rw [lintegral_const, one_mul] at hle
  exact lt_of_le_of_lt hle (measure_lt_top μ Set.univ)

/-- Weighted invariant measure density under time-change: if $\mu$ is a finite
$\psi$-invariant Borel measure concentrated on a measurable $\varphi$-invariant set $\Omega'$
where $\alpha > 0$, `integralReparam ϕ α q` is surjective, and $\psi_{\theta(q, t)}(q) =
\varphi_t(q)$, then $\nu = \mu.\mathrm{withDensity}(\alpha)$ is $\varphi_s$-invariant for every
$s \in \mathbb{R}$. -/
theorem measurePreserving_withDensity_of_timeChange {ϕ ψ : Flow ℝ M} {α : M → ℝ}
    (hα_cont : Continuous α) {Ω' : Set M} (hΩ'_meas : MeasurableSet Ω')
    (hΩ'_ϕ : IsInvariant ϕ Ω') (hα_pos : ∀ q ∈ Ω', 0 < α q)
    (hreparam : ∀ q ∈ Ω', ∀ t : ℝ, ψ (integralReparam ϕ α q t) q = ϕ t q)
    (hsurj : ∀ q ∈ Ω', Function.Surjective (integralReparam ϕ α q))
    {μ : Measure M} [IsFiniteMeasure μ]
    (hμ_mp : ∀ t : ℝ, MeasurePreserving (ψ t) μ μ) (hμ_compl : μ Ω'ᶜ = 0)
    (s₀ : ℝ) :
    MeasurePreserving (ϕ s₀)
      (μ.withDensity (fun q ↦ ENNReal.ofReal (α q)))
      (μ.withDensity (fun q ↦ ENNReal.ofReal (α q))) := by
  let w : M → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (α q)
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp hα_cont.measurable
  have hϕ_meas : Measurable (ϕ s₀) := (ϕ.continuous_toFun s₀).measurable
  have hΩ'_ψ : IsInvariant ψ Ω' := by
    intro t q hq
    obtain ⟨u, rfl⟩ := hsurj q hq t
    rw [hreparam q hq u]
    exact hΩ'_ϕ u hq
  refine ⟨hϕ_meas, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hϕ_meas hB, withDensity_apply _ (hϕ_meas hB), withDensity_apply _ hB,
    ← lintegral_indicator (hϕ_meas hB), ← lintegral_indicator hB]
  let h : M → ℝ≥0∞ := B.indicator 1
  have hh_meas : Measurable h := measurable_const.indicator hB
  have hind_lhs : (ϕ s₀ ⁻¹' B).indicator w = fun q ↦ h (ϕ s₀ q) * w q := by
    ext q
    by_cases hq : ϕ s₀ q ∈ B <;> simp [h, hq]
  have hind_rhs : B.indicator w = fun q ↦ h q * w q := by
    ext q
    by_cases hq : q ∈ B <;> simp [h, hq]
  rw [hind_lhs, hind_rhs]
  have hae_Ω' : ∀ F : M → ℝ≥0∞, ∫⁻ q, F q ∂μ = ∫⁻ q, Ω'.indicator F q ∂μ := by
    intro F
    refine lintegral_congr_ae ?_
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) hμ_compl
    by_cases hmem : q ∈ Ω'
    · exact (hq (indicator_of_mem hmem F).symm).elim
    · exact hmem
  rw [hae_Ω' (fun q ↦ h (ϕ s₀ q) * w q), hae_Ω' (fun q ↦ h q * w q)]
  let χ : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator 1
  have hχ_meas : Measurable χ := measurable_const.indicator measurableSet_Ioc
  have hχ_int : ∫⁻ t : ℝ, χ t ∂volume = 1 := by
    simpa only [add_zero] using lintegral_indicator_Ioc_zero_one_add 0
  let F₀ : M → ℝ≥0∞ := Ω'.indicator (fun q ↦ h (ϕ s₀ q) * w q)
  have hF₀_meas : Measurable F₀ := ((hh_meas.comp hϕ_meas).mul hw_meas).indicator hΩ'_meas
  have step1 : ∫⁻ q, F₀ q ∂μ = ∫⁻ q, (∫⁻ t : ℝ, χ t * F₀ (ψ t q) ∂volume) ∂μ := by
    calc ∫⁻ q, F₀ q ∂μ
        = ∫⁻ q, (∫⁻ t : ℝ, χ t * F₀ q ∂volume) ∂μ := by
          refine lintegral_congr fun q ↦ ?_
          rw [lintegral_mul_const _ hχ_meas, hχ_int, one_mul]
      _ = ∫⁻ t : ℝ, (∫⁻ q, χ t * F₀ q ∂μ) ∂volume := by
          refine lintegral_lintegral_swap ?_
          exact ((hχ_meas.comp measurable_snd).mul (hF₀_meas.comp measurable_fst)).aemeasurable
      _ = ∫⁻ t : ℝ, (∫⁻ q, χ t * F₀ (ψ t q) ∂μ) ∂volume := by
          refine lintegral_congr fun t ↦ ?_
          exact ((hμ_mp t).lintegral_comp
            (f := fun q ↦ χ t * F₀ q) (measurable_const.mul hF₀_meas)).symm
      _ = ∫⁻ q, (∫⁻ t : ℝ, χ t * F₀ (ψ t q) ∂volume) ∂μ := by
          refine lintegral_lintegral_swap ?_
          have hψ_meas : Measurable (fun p : ℝ × M ↦ ψ p.1 p.2) :=
            (ψ.continuous continuous_fst continuous_snd).measurable
          exact ((hχ_meas.comp measurable_fst).mul (hF₀_meas.comp hψ_meas)).aemeasurable
  let G : M × ℝ → ℝ≥0∞ := fun p ↦
    Ω'.indicator (fun q ↦ χ (p.2 + integralReparam ϕ α q (-s₀)) * h q * w q) p.1
  have hG_meas : Measurable G := by
    have hθ_meas : Measurable (fun p : M × ℝ ↦ p.2 + integralReparam ϕ α p.1 (-s₀)) :=
      measurable_snd.add ((measurable_integralReparam_const ϕ hα_cont (-s₀)).comp measurable_fst)
    have hinner : Measurable
        (fun p : M × ℝ ↦ χ (p.2 + integralReparam ϕ α p.1 (-s₀)) * h p.1 * w p.1) :=
      ((hχ_meas.comp hθ_meas).mul (hh_meas.comp measurable_fst)).mul (hw_meas.comp measurable_fst)
    have heqG : G = (Ω' ×ˢ (Set.univ : Set ℝ)).indicator
        (fun p : M × ℝ ↦ χ (p.2 + integralReparam ϕ α p.1 (-s₀)) * h p.1 * w p.1) := by
      ext ⟨q, t⟩
      by_cases hq : q ∈ Ω' <;> simp [G, hq]
    rw [heqG]
    exact hinner.indicator (hΩ'_meas.prod MeasurableSet.univ)
  have step2 : ∀ q : M,
      (∫⁻ t : ℝ, χ t * F₀ (ψ t q) ∂volume) = ∫⁻ t : ℝ, G (ψ t q, t) ∂volume := by
    intro q
    by_cases hq : q ∈ Ω'
    · have hpos_orb : ∀ u : ℝ, 0 < α (ϕ u q) := fun u ↦ hα_pos _ (hΩ'_ϕ u hq)
      obtain ⟨σ, hσ_mono, _, _, hright, hleft, hσ_deriv⟩ :=
        exists_inv_integralReparam hα_cont hpos_orb (hsurj q hq)
      have hψ_eq_ϕ : ∀ t : ℝ, ψ t q = ϕ (σ t) q := fun t ↦ by
        calc ψ t q = ψ (integralReparam ϕ α q (σ t)) q := by rw [hright t]
          _ = ϕ (σ t) q := hreparam q hq (σ t)
      have hσ_img : σ '' Set.univ = Set.univ :=
        Set.image_univ.trans (Function.LeftInverse.surjective hleft).range_eq
      have hjac1 := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        MeasurableSet.univ (f := σ) (f' := fun t ↦ α (ψ t q))
        (fun t _ ↦ by rw [hψ_eq_ϕ t]; exact (hσ_deriv t).hasDerivWithinAt)
        hσ_mono.injective.injOn
        (fun u ↦ χ (integralReparam ϕ α q u) * h (ϕ (s₀ + u) q))
      rw [hσ_img, setLIntegral_univ, setLIntegral_univ] at hjac1
      have hlhs_eq : (∫⁻ t : ℝ, χ t * F₀ (ψ t q) ∂volume) =
          ∫⁻ u : ℝ, χ (integralReparam ϕ α q u) * h (ϕ (s₀ + u) q) ∂volume := by
        rw [hjac1]
        refine lintegral_congr fun t ↦ ?_
        have hψt_mem : ψ t q ∈ Ω' := hΩ'_ψ t hq
        have hα_pos_t : 0 < α (ψ t q) := hα_pos _ hψt_mem
        simp only [F₀, indicator_of_mem hψt_mem, w, abs_of_pos hα_pos_t, hright t]
        rw [hψ_eq_ϕ t, ← ϕ.map_add s₀ (σ t) q]
        ring
      have hshift : (∫⁻ u : ℝ, χ (integralReparam ϕ α q u) * h (ϕ (s₀ + u) q) ∂volume) =
          ∫⁻ v : ℝ, χ (integralReparam ϕ α q (v - s₀)) * h (ϕ v q) ∂volume := by
        have htr := lintegral_add_right_volume
          (fun v ↦ χ (integralReparam ϕ α q (v - s₀)) * h (ϕ v q)) s₀
        simpa [add_comm _ s₀] using htr
      have hjac2 := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        MeasurableSet.univ (f := σ) (f' := fun t ↦ α (ψ t q))
        (fun t _ ↦ by rw [hψ_eq_ϕ t]; exact (hσ_deriv t).hasDerivWithinAt)
        hσ_mono.injective.injOn
        (fun v ↦ χ (integralReparam ϕ α q (v - s₀)) * h (ϕ v q))
      rw [hσ_img, setLIntegral_univ, setLIntegral_univ] at hjac2
      rw [hlhs_eq, hshift, hjac2]
      refine lintegral_congr fun t ↦ ?_
      have hψt_mem : ψ t q ∈ Ω' := hΩ'_ψ t hq
      have hα_pos_t : 0 < α (ψ t q) := hα_pos _ hψt_mem
      have hcoc : integralReparam ϕ α q (σ t - s₀) =
          t + integralReparam ϕ α (ψ t q) (-s₀) := by
        rw [sub_eq_add_neg, integralReparam_add hα_cont hpos_orb (σ t) (-s₀),
          hright t, hψ_eq_ϕ t]
      simp only [G, indicator_of_mem hψt_mem, w, abs_of_pos hα_pos_t, hcoc, ← hψ_eq_ϕ t]
      ring
    · have hnot : ∀ t : ℝ, ψ t q ∉ Ω' := by
        intro t ht
        have hq' := hΩ'_ψ (-t) ht
        rw [← ψ.map_add, neg_add_cancel, ψ.map_zero_apply] at hq'
        exact hq hq'
      simp [F₀, G, hnot]
  have step3 : ∫⁻ q, (∫⁻ t : ℝ, G (ψ t q, t) ∂volume) ∂μ =
      ∫⁻ q, Ω'.indicator (fun q ↦ h q * w q) q ∂μ := by
    calc ∫⁻ q, (∫⁻ t : ℝ, G (ψ t q, t) ∂volume) ∂μ
        = ∫⁻ t : ℝ, (∫⁻ q, G (ψ t q, t) ∂μ) ∂volume := by
          refine lintegral_lintegral_swap ?_
          have hmap : Measurable (fun p : M × ℝ ↦ (ψ p.2 p.1, p.2)) :=
            (ψ.continuous continuous_snd continuous_fst).measurable.prodMk measurable_snd
          exact (hG_meas.comp hmap).aemeasurable
      _ = ∫⁻ t : ℝ, (∫⁻ q, G (q, t) ∂μ) ∂volume := by
          refine lintegral_congr fun t ↦ ?_
          exact (hμ_mp t).lintegral_comp
            (f := fun q ↦ G (q, t)) (hG_meas.comp (measurable_id.prodMk measurable_const))
      _ = ∫⁻ q, (∫⁻ t : ℝ, G (q, t) ∂volume) ∂μ :=
          lintegral_lintegral_swap (hG_meas.comp measurable_swap).aemeasurable
      _ = ∫⁻ q, Ω'.indicator (fun q ↦ h q * w q) q ∂μ := by
          refine lintegral_congr fun q ↦ ?_
          by_cases hq : q ∈ Ω'
          · simp only [G, indicator_of_mem hq, mul_assoc]
            rw [lintegral_mul_const (h q * w q)
              (f := fun t : ℝ ↦ χ (t + integralReparam ϕ α q (-s₀)))
              (hχ_meas.comp (measurable_id.add measurable_const))]
            have hint1 : ∫⁻ t : ℝ, χ (t + integralReparam ϕ α q (-s₀)) ∂volume = 1 :=
              lintegral_indicator_Ioc_zero_one_add (integralReparam ϕ α q (-s₀))
            rw [hint1, one_mul]
          · simp [G, hq]
  rw [step1, lintegral_congr step2, step3]

/-- Positivity of total mass: if $\mu$ is a probability measure with $\mu(\Omega'^c) = 0$
and $\alpha > 0$ on $\Omega'$, then $\mu.\mathrm{withDensity}(\alpha)(\mathrm{univ}) \ne 0$. -/
theorem withDensity_univ_ne_zero_of_pos {μ : Measure M} [IsProbabilityMeasure μ]
    {α : M → ℝ} (hα_cont : Continuous α) {Ω' : Set M} (hα_pos : ∀ q ∈ Ω', 0 < α q)
    (hμ_compl : μ Ω'ᶜ = 0) :
    μ.withDensity (fun q ↦ ENNReal.ofReal (α q)) Set.univ ≠ 0 := by
  intro hzero
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hzero
  have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hα_cont.measurable)).mp hzero
  rw [EventuallyEq, ae_iff] at hae
  have hΩ'_null : μ Ω' = 0 := by
    refine measure_mono_null (fun q hq ↦ ?_) hae
    exact (ENNReal.ofReal_pos.mpr (hα_pos q hq)).ne'
  have huniv_zero : μ Set.univ = 0 := by
    have hunion : (Set.univ : Set M) = Ω' ∪ Ω'ᶜ := (union_compl_self Ω').symm
    rw [hunion]
    exact measure_union_null hΩ'_null hμ_compl
  exact one_ne_zero (measure_univ (μ := μ) ▸ huniv_zero)

/-- Ergodic normalized weighted measure theorem: if $\mu$ is a $\psi$-ergodic Borel
probability measure with $\mu(\Omega'^c) = 0$ on a measurable $\varphi$-invariant set
$\Omega'$ where $0 < \alpha \le 1$ and $\psi_{\theta(q, t)}(q) = \varphi_t(q)$, then the
normalized weighted measure $\nu_0 = \nu(\mathrm{univ})^{-1} \bullet \nu$ (with
$\nu = \mu.\mathrm{withDensity}(\alpha)$) is a $\varphi$-ergodic probability measure. -/
theorem isErgodicProbMeasure_smul_withDensity_of_timeChange {ϕ ψ : Flow ℝ M} {α : M → ℝ}
    (hα_cont : Continuous α) (hα_le : ∀ q : M, α q ≤ 1)
    {Ω' : Set M} (hΩ'_meas : MeasurableSet Ω') (hΩ'_ϕ : IsInvariant ϕ Ω')
    (hα_pos : ∀ q ∈ Ω', 0 < α q)
    (hreparam : ∀ q ∈ Ω', ∀ t : ℝ, ψ (integralReparam ϕ α q t) q = ϕ t q)
    {μ : Measure M} (hμ : IsErgodicProbMeasure ψ μ) (hμ_compl : μ Ω'ᶜ = 0) :
    let ν := μ.withDensity (fun q ↦ ENNReal.ofReal (α q))
    IsErgodicProbMeasure ϕ ((ν Set.univ)⁻¹ • ν) := by
  intro ν
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmp_ψ : ∀ t : ℝ, MeasurePreserving (ψ t) μ μ :=
    (isInvariantProbMeasure_iff_measurePreserving.mp hμ.isInvariantProbMeasure).2
  have hsurj : ∀ q ∈ Ω', Function.Surjective (integralReparam ϕ α q) :=
    fun q hq ↦ surjective_integralReparam hα_cont
      (fun u ↦ hα_pos _ (hΩ'_ϕ u hq)) (fun u ↦ hα_le _)
  have _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_of_le_one hα_le
  have hν_ne_zero : ν Set.univ ≠ 0 := withDensity_univ_ne_zero_of_pos hα_cont hα_pos hμ_compl
  have hν_ne_top : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  let ν₀ : Measure M := (ν Set.univ)⁻¹ • ν
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    simp only [ν₀, smul_apply]
    exact ENNReal.inv_mul_cancel hν_ne_zero hν_ne_top
  have hinv_ν₀ : IsInvariantProbMeasure ϕ ν₀ := by
    rw [isInvariantProbMeasure_iff_measurePreserving]
    refine ⟨hprob_ν₀, fun s ↦ ?_⟩
    have hmp_ν := measurePreserving_withDensity_of_timeChange hα_cont hΩ'_meas hΩ'_ϕ
      hα_pos hreparam hsurj hmp_ψ hμ_compl s
    refine ⟨hmp_ν.measurable, Measure.ext fun B hB ↦ ?_⟩
    dsimp only [ν₀]
    rw [Measure.map_apply hmp_ν.measurable hB, smul_apply, smul_apply,
      ← Measure.map_apply hmp_ν.measurable hB, hmp_ν.map_eq]
  refine ⟨hinv_ν₀, fun A hA_meas hA_inv ↦ ?_⟩
  have hA'_inv : IsInvariant ψ (A ∩ Ω') := by
    intro t q ⟨hqA, hqΩ'⟩
    obtain ⟨u, rfl⟩ := hsurj q hqΩ' t
    rw [hreparam q hqΩ' u]
    exact ⟨hA_inv u hqA, hΩ'_ϕ u hqΩ'⟩
  rcases hμ.eq_zero_or_one (hA_meas.inter hΩ'_meas) hA'_inv with h0 | h1
  · left
    have hμA : μ A = 0 := by
      have hsub : A ⊆ (A ∩ Ω') ∪ Ω'ᶜ := fun q hq ↦ by
        by_cases hqΩ : q ∈ Ω'
        · exact Or.inl ⟨hq, hqΩ⟩
        · exact Or.inr hqΩ
      exact measure_mono_null hsub (measure_union_null h0 hμ_compl)
    have hνA : ν A = 0 := by
      rw [withDensity_apply _ hA_meas, Measure.restrict_eq_zero.mpr hμA, lintegral_zero_measure]
    simp [smul_apply, hνA]
  · right
    have hcompl0 : μ (A ∩ Ω')ᶜ = 0 :=
      (prob_compl_eq_zero_iff (hA_meas.inter hΩ'_meas)).mpr h1
    have hμAc : μ Aᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr inter_subset_left) hcompl0
    have hνAc : ν Aᶜ = 0 := by
      rw [withDensity_apply _ hA_meas.compl, Measure.restrict_eq_zero.mpr hμAc,
        lintegral_zero_measure]
    have hν₀Ac : ν₀ Aᶜ = 0 := by
      dsimp only [ν₀]
      simp [smul_apply, hνAc]
    exact (prob_compl_eq_zero_iff hA_meas).mp hν₀Ac

end WeightedInvariantMeasure

end Papers.arxiv_2408_00285

end
