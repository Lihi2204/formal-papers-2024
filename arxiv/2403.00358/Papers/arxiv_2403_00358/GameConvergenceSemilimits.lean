module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.KohnSerfatyLemma
public import Papers.arxiv_2403_00358.SemijetBridge

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Half-Relaxed Semilimits and Viscosity Inequalities (`thm:ob_conv`, `prop:subsol`)

Semicontinuity, envelope identities, obstacle bounds, compact space-time Taylor expansion, and
viscosity supersolution (`thm:ob_conv`) and subsolution (`prop:subsol`) PDE inequalities for
`underU` and `barU` across `1 ≤ d` and `ν ∈ ℝ` (`arXiv:2403.00358`).

## Main declarations

* `barU_locallyBoundedOn`, `underU_locallyBoundedOn`, `upperSemicontinuousOn_barU`,
  `lowerSemicontinuousOn_underU`, `timeUscEnv_barU`, `timeLscEnv_underU`, `underU_le_barU`.
* `psiMinus_le_underU_of_pos`, `underU_le_psiPlus_of_pos`, `psiMinus_le_barU_of_pos`,
  `barU_le_psiPlus_of_pos`, `space_time_taylor_remainder`.
* `underU_isViscositySupersol_pde` (`thm:ob_conv`), `barU_isViscositySubsol_pde` (`prop:subsol`).

## Source correspondence

* `0_main.tex`: `1821–1951`, `1969–2085`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Matrix Metric Set Topology
open scoped MatrixOrder RealInnerProductSpace

/-! ### Semicontinuity, Envelopes, and Obstacle Bounds for `barU` and `underU` -/

private lemma continuous_locallyBoundedAlong {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {w : X → ℝ} (hw : Continuous w) :
    IsLocallyBoundedAlong (𝓝[>] (0 : ℝ)) Set.univ (Function.const ℝ w) := fun x _ ↦ by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hw.continuousOn
  exact ⟨K, hK_nhds, Set.univ, Filter.univ_mem, M, fun _ _ y hy ↦ by
    simpa only [Function.const_apply, Real.norm_eq_abs] using hM y hy⟩

private lemma barU_underU_locallyBoundedOn_univ {d : ℕ} (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ} (hψm_c : Continuous ψMinus)
    (hψp_c : Continuous ψPlus) (hu0_c : Continuous u0) (hψ : ∀ x, ψMinus x ≤ ψPlus x) :
    IsLocallyBoundedOn (Function.uncurry (barU ν ψMinus ψPlus u0 f)) Set.univ ∧
      IsLocallyBoundedOn (Function.uncurry (underU ν ψMinus ψPlus u0 f)) Set.univ := by
  have hv := gameValue_locallyBoundedAlong (f := f) ν hψm_c hψp_c hu0_c hψ
  have hstep : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ, ∃ W ∈ 𝓝 q, ∃ C : ℝ, ∀ z ∈ W,
      |barU ν ψMinus ψPlus u0 f z.1 z.2| ≤ C ∧ |underU ν ψMinus ψPlus u0 f z.1 z.2| ≤ C :=
    fun q ↦ by
      obtain ⟨U, hU, A, hA, C, hC⟩ := hv q (mem_univ q)
      obtain ⟨W, hWU, hW_open, hqW⟩ := _root_.mem_nhds_iff.mp hU
      refine ⟨W, hW_open.mem_nhds hqW, C, fun z hzW ↦ ?_⟩
      have hev := Filter.prod_mem_prod hA (hW_open.mem_nhds hzW)
      have hhi := upperHalfRelaxedLimit_le_of_eventually_le hv (mem_univ z)
        (Filter.mem_of_superset hev fun p hp ↦ (le_abs_self _).trans (hC p.1 hp.1 p.2 (hWU hp.2)))
      have hlo := le_lowerHalfRelaxedLimit_of_eventually_le hv (mem_univ z)
        (Filter.mem_of_superset hev fun p hp ↦ neg_le_of_abs_le (hC p.1 hp.1 p.2 (hWU hp.2)))
      have hmid := lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit hv (mem_univ z)
      rw [barU_def, underU_def]
      exact ⟨abs_le.mpr ⟨by linarith, hhi⟩, abs_le.mpr ⟨hlo, by linarith⟩⟩
  exact ⟨isLocallyBoundedOn_real_iff.mpr fun q _ ↦
      let ⟨W, hW, C, hC⟩ := hstep q; ⟨W, hW, C, fun z hz ↦ (hC z hz.1).1⟩,
    isLocallyBoundedOn_real_iff.mpr fun q _ ↦
      let ⟨W, hW, C, hC⟩ := hstep q; ⟨W, hW, C, fun z hz ↦ (hC z hz.1).2⟩⟩

/-- Upper half-relaxed limit `barU` is locally bounded on `ℝ^d × [0, ∞)`. -/
theorem barU_locallyBoundedOn {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) :
    IsLocallyBoundedOn (Function.uncurry (barU ν ψMinus ψPlus u0 f)) (univ ×ˢ Ici 0) :=
  (barU_underU_locallyBoundedOn_univ ν hψm hψp hu0 hψ).1.mono (subset_univ _)

/-- Lower half-relaxed limit `underU` is locally bounded on `ℝ^d × [0, ∞)`. -/
theorem underU_locallyBoundedOn {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) :
    IsLocallyBoundedOn (Function.uncurry (underU ν ψMinus ψPlus u0 f)) (univ ×ˢ Ici 0) :=
  (barU_underU_locallyBoundedOn_univ ν hψm hψp hu0 hψ).2.mono (subset_univ _)

/-- Upper half-relaxed limit `barU` is upper semicontinuous on `ℝ^d × [0, ∞)`. -/
theorem upperSemicontinuousOn_barU {d : ℕ} (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : Continuous ψMinus)
    (hψp : Continuous ψPlus) (hu0 : Continuous u0) (hψ : ∀ x, ψMinus x ≤ ψPlus x) :
    UpperSemicontinuousOn (Function.uncurry (barU ν ψMinus ψPlus u0 f)) (univ ×ˢ Ici 0) := by
  rw [show Function.uncurry (barU ν ψMinus ψPlus u0 f) = upperHalfRelaxedLimit (𝓝[>] (0 : ℝ))
    (fun ε q ↦ gameValue ν ψMinus ψPlus u0 f q.1 q.2 ε) from
    funext fun ⟨x, t⟩ ↦ barU_def _ _ _ _ _ x t]
  exact (upperSemicontinuousOn_upperHalfRelaxedLimit isOpen_univ
    (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ)).mono (subset_univ _)

/-- Lower half-relaxed limit `underU` is lower semicontinuous on `ℝ^d × [0, ∞)`. -/
theorem lowerSemicontinuousOn_underU {d : ℕ} (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : Continuous ψMinus)
    (hψp : Continuous ψPlus) (hu0 : Continuous u0) (hψ : ∀ x, ψMinus x ≤ ψPlus x) :
    LowerSemicontinuousOn (Function.uncurry (underU ν ψMinus ψPlus u0 f)) (univ ×ˢ Ici 0) := by
  rw [show Function.uncurry (underU ν ψMinus ψPlus u0 f) = lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ))
    (fun ε q ↦ gameValue ν ψMinus ψPlus u0 f q.1 q.2 ε) from
    funext fun ⟨x, t⟩ ↦ underU_def _ _ _ _ _ x t]
  exact (lowerSemicontinuousOn_lowerHalfRelaxedLimit isOpen_univ
    (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ)).mono (subset_univ _)

/-- `barU` coincides with its space-time upper semicontinuous envelope on `ℝ^d × [0, ∞)`. -/
theorem timeUscEnv_barU {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) :
    ∀ x, ∀ t ≥ 0, timeUscEnv (barU ν ψMinus ψPlus u0 f) x t = barU ν ψMinus ψPlus u0 f x t :=
  fun x t ht ↦ timeUscEnv_def (barU ν ψMinus ψPlus u0 f) x t ▸
    (uscEnvelope_eqOn_iff_upperSemicontinuousOn (barU_locallyBoundedOn ν hψm hψp hu0 hψ)).mpr
      (upperSemicontinuousOn_barU ν hψm hψp hu0 hψ) ⟨trivial, mem_Ici.mpr ht⟩

/-- `underU` coincides with its space-time lower semicontinuous envelope on `ℝ^d × [0, ∞)`. -/
theorem timeLscEnv_underU {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) :
    ∀ x, ∀ t ≥ 0, timeLscEnv (underU ν ψMinus ψPlus u0 f) x t = underU ν ψMinus ψPlus u0 f x t :=
  fun x t ht ↦ timeLscEnv_def (underU ν ψMinus ψPlus u0 f) x t ▸
    (lscEnvelope_eqOn_iff_lowerSemicontinuousOn (underU_locallyBoundedOn ν hψm hψp hu0 hψ)).mpr
      (lowerSemicontinuousOn_underU ν hψm hψp hu0 hψ) ⟨trivial, mem_Ici.mpr ht⟩

/-- Pointwise ordering `underU ≤ barU` everywhere on `ℝ^d × ℝ`. -/
theorem underU_le_barU {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    underU ν ψMinus ψPlus u0 f x t ≤ barU ν ψMinus ψPlus u0 f x t :=
  underU_def ν ψMinus ψPlus u0 f x t ▸ barU_def ν ψMinus ψPlus u0 f x t ▸
    lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit
      (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ) (mem_univ (x, t))

/-- Lower obstacle bound `ψMinus x ≤ underU x t` for `t > 0`. -/
theorem psiMinus_le_underU_of_pos {d : ℕ} (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : Continuous ψMinus)
    (hψp : Continuous ψPlus) (hu0 : Continuous u0) (hψ : ∀ x, ψMinus x ≤ ψPlus x)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    ψMinus x ≤ underU ν ψMinus ψPlus u0 f x t := by
  rw [underU_def]; have hw := hψm.comp (continuous_fst (Y := ℝ))
  have hU : univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (x, t) := (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht⟩
  have hle := lowerHalfRelaxedLimit_mono (continuous_locallyBoundedAlong hw)
    (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ) (mem_univ (x, t))
    (Filter.mem_of_superset (Filter.prod_mem_prod self_mem_nhdsWithin hU) fun p ⟨hε, _, hs⟩ ↦
      psiMinus_le_gameValue_of_pos ν ψMinus ψPlus u0 f p.2.1 hs hε)
  rwa [show Function.const ℝ (ψMinus ∘ Prod.fst) = fun _ ↦ ψMinus ∘ Prod.fst from rfl,
    lowerHalfRelaxedLimit_const hw.continuousAt] at hle

/-- Upper obstacle bound `barU x t ≤ ψPlus x` for `t > 0`. -/
theorem barU_le_psiPlus_of_pos {d : ℕ} (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ} (hψm : Continuous ψMinus)
    (hψp : Continuous ψPlus) (hu0 : Continuous u0) (hψ : ∀ x, ψMinus x ≤ ψPlus x)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    barU ν ψMinus ψPlus u0 f x t ≤ ψPlus x := by
  rw [barU_def]; have hw := hψp.comp (continuous_fst (Y := ℝ))
  have hU : univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (x, t) := (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht⟩
  have hle := upperHalfRelaxedLimit_mono (gameValue_locallyBoundedAlong (f := f) ν hψm hψp hu0 hψ)
    (continuous_locallyBoundedAlong hw) (mem_univ (x, t))
    (Filter.mem_of_superset (Filter.prod_mem_prod self_mem_nhdsWithin hU) fun p ⟨hε, _, hs⟩ ↦
      gameValue_le_psiPlus_of_pos ν hψ u0 f p.2.1 hs hε)
  rwa [show Function.const ℝ (ψPlus ∘ Prod.fst) = fun _ ↦ ψPlus ∘ Prod.fst from rfl,
    upperHalfRelaxedLimit_const hw.continuousAt] at hle

/-- Lower obstacle bound `ψMinus x ≤ barU x t` for `t > 0`. -/
theorem psiMinus_le_barU_of_pos {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    ψMinus x ≤ barU ν ψMinus ψPlus u0 f x t :=
  (psiMinus_le_underU_of_pos ν hψm hψp hu0 hψ x ht).trans (underU_le_barU ν hψm hψp hu0 hψ x t)

/-- Upper obstacle bound `underU x t ≤ ψPlus x` for `t > 0`. -/
theorem underU_le_psiPlus_of_pos {d : ℕ} (ν : ℝ) {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm : Continuous ψMinus) (hψp : Continuous ψPlus) (hu0 : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    underU ν ψMinus ψPlus u0 f x t ≤ ψPlus x :=
  (underU_le_barU ν hψm hψp hu0 hψ x t).trans (barU_le_psiPlus_of_pos ν hψm hψp hu0 hψ x ht)

/-! ### Compact Space-Time Parabolic Taylor Expansion -/

private lemma deriv_time_eq_fderiv_uncurry {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (Function.uncurry φ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fun s ↦ φ x s) t = fderiv ℝ (Function.uncurry φ) (x, t) (0, 1) := by
  have hc : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact (((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hc).deriv

private lemma fderiv_space_eq_uncurry {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (Function.uncurry φ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fderiv ℝ (fun w ↦ φ w t) x = (fderiv ℝ (Function.uncurry φ) (x, t)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) ∧
    ∀ u v : EuclideanSpace ℝ (Fin d), ⟪TauCeti.hessianOperator (fun z ↦ φ z t) x u, v⟫ =
      fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, t) (u, 0) (v, 0) := by
  let ι := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have hf1 : ∀ z, fderiv ℝ (fun w ↦ φ w t) z = (fderiv ℝ (Function.uncurry φ) (z, t)).comp ι :=
    fun z ↦ (((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const t z))).fderiv
  refine ⟨hf1 x, fun u v ↦ ?_⟩
  rw [TauCeti.inner_hessianOperator_left, funext hf1]
  let R : ((EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip ι
  have hd_in : HasFDerivAt (fun z ↦ fderiv ℝ (Function.uncurry φ) (z, t))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, t)).comp ι) x :=
    (((hφ.fderiv_right (m := ⊤) (by simp)).differentiable
      (by simp)).differentiableAt.hasFDerivAt).comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  change (fderiv ℝ (R ∘ fun z ↦ fderiv ℝ (Function.uncurry φ) (z, t)) x u) v = _
  rw [(R.hasFDerivAt.comp x hd_in).fderiv]; rfl

private lemma norm_sub_le_of_fderiv_bound_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : Differentiable ℝ f)
    {L : ℝ} (hL : ∀ z ∈ s, ‖fderiv ℝ f z‖ ≤ L) {p q : E} (hp : p ∈ s) (hq : q ∈ s) :
    ‖f p - f q‖ ≤ L * ‖p - q‖ := by
  let γ : ℝ → E := fun τ ↦ q + τ • (p - q)
  have hγ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ s := fun τ hτ ↦
    (show γ τ = (1 - τ) • q + τ • p by dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel) ▸
      hs hq hp (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt (fun r ↦ f (γ r)) (fderiv ℝ f (γ τ) (p - q)) τ := fun τ ↦
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt τ
      (by simpa [γ] using ((hasDerivAt_id τ).smul_const (p - q)).const_add q)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ _ ↦ (hγ_deriv τ).hasDerivWithinAt)
    (fun τ hτ ↦ ((fderiv ℝ f (γ τ)).le_opNorm (p - q)).trans
      (mul_le_mul_of_nonneg_right (hL (γ τ) (hγ_mem τ hτ)) (norm_nonneg _)))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [γ, zero_smul, add_zero, one_smul, add_sub_cancel, Real.norm_eq_abs,
    sub_zero, abs_one, mul_one] using hmvt

/-- Parabolic Taylor remainder bound on any compact set `K ⊆ ℝ^d × ℝ`: for smooth `φ` and any
segment `[(x, t), (x + Δx, t + Δt)] ⊆ K`, the remainder after subtracting `∂_t φ Δt + ⟪∇φ, Δx⟫ +
(1/2) ⟪Δx, D²φ Δx⟫` is `O(|Δt|² + |Δt| ‖Δx‖ + ‖Δx‖³)` uniformly on `K`. -/
theorem space_time_taylor_remainder {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (Function.uncurry φ)) {K : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x Δx : EuclideanSpace ℝ (Fin d)) (t Δt : ℝ),
      segment ℝ (x, t) (x + Δx, t + Δt) ⊆ K →
      |φ (x + Δx) (t + Δt) - φ x t - (deriv (fun s ↦ φ x s) t * Δt +
        ⟪gradient (fun y ↦ φ y t) x, Δx⟫ +
        (1 / 2 : ℝ) * ⟪Δx, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess φ x t) Δx⟫)| ≤
      C * (|Δt| ^ 2 + |Δt| * ‖Δx‖ + ‖Δx‖ ^ 3) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_pos_norm_le
  let B' : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Metric.closedBall 0 R₀ ×ˢ Set.Icc (-R₀) R₀
  have hB'_comp : IsCompact B' := (isCompact_closedBall 0 R₀).prod isCompact_Icc
  have hB'_conv : Convex ℝ B' := (convex_closedBall 0 R₀).prod (convex_Icc (-R₀) R₀)
  have hKB' : K ⊆ B' := fun q hq ↦
    ⟨by simpa [Metric.mem_closedBall] using (norm_fst_le q).trans (hR₀.2 q hq),
      abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_snd_le q).trans (hR₀.2 q hq))⟩
  let φ_t : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry φ) q (0, 1)
  have hφ_t_cd : ContDiff ℝ ⊤ φ_t := (hφ.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const
  obtain ⟨M₁, hM₁⟩ := hB'_comp.exists_bound_of_continuousOn
    (continuous_norm.comp (hφ_t_cd.fderiv_right (m := 0) (by simp)).continuous).continuousOn
  let L₁ : ℝ := max M₁ 0; have hL₁_nn : 0 ≤ L₁ := le_max_right M₁ 0
  have hφ_t_lip : ∀ p ∈ B', ∀ q ∈ B', |φ_t p - φ_t q| ≤ L₁ * ‖p - q‖ := fun p hp q hq ↦ by
    simpa only [Real.norm_eq_abs] using norm_sub_le_of_fderiv_bound_convex hB'_conv
      (hφ_t_cd.differentiable (by simp)) (fun z hz ↦ (show ‖fderiv ℝ φ_t z‖ ≤ M₁ by
        simpa [Real.norm_eq_abs] using hM₁ z hz).trans (le_max_left M₁ 0)) hp hq
  let D2 := fderiv ℝ (fderiv ℝ (Function.uncurry φ))
  have hD2_cd : ContDiff ℝ ⊤ D2 :=
    (hφ.fderiv_right (m := ⊤) (by simp)).fderiv_right (m := ⊤) (by simp)
  obtain ⟨M₂, hM₂⟩ := hB'_comp.exists_bound_of_continuousOn
    (continuous_norm.comp (hD2_cd.fderiv_right (m := 0) (by simp)).continuous).continuousOn
  let L₂ : ℝ := max M₂ 0; have hL₂_nn : 0 ≤ L₂ := le_max_right M₂ 0
  have hD2_lip : ∀ p ∈ B', ∀ q ∈ B', ‖D2 p - D2 q‖ ≤ L₂ * ‖p - q‖ := fun p hp q hq ↦
    norm_sub_le_of_fderiv_bound_convex hB'_conv (hD2_cd.differentiable (by simp)) (fun z hz ↦ by
      have hbd := hM₂ z hz; rw [Function.comp_apply, Real.norm_eq_abs] at hbd
      exact (le_abs_self _).trans (hbd.trans (le_max_left M₂ 0))) hp hq
  refine ⟨L₁ + L₂, add_nonneg hL₁_nn hL₂_nn, fun x Δx t Δt hseg ↦ ?_⟩
  have h0B : (x, t) ∈ B' := hKB' (hseg (left_mem_segment ℝ _ _))
  have h1B : (x + Δx, t + Δt) ∈ B' := hKB' (hseg (right_mem_segment ℝ _ _))
  have hxΔ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • Δx ∈ Metric.closedBall 0 R₀ := fun τ hτ ↦
    (show x + τ • Δx = (1 - τ) • x + τ • (x + Δx) by rw [sub_smul, one_smul, smul_add]; abel) ▸
      (convex_closedBall 0 R₀) h0B.1 h1B.1 (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have htΔ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, t + τ * Δt ∈ Set.Icc (-R₀) R₀ := fun τ hτ ↦
    (show t + τ * Δt = (1 - τ) * t + τ * (t + Δt) by ring) ▸
      (convex_Icc (-R₀) R₀) h0B.2 h1B.2 (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  let g₁ : ℝ → ℝ := fun τ ↦ φ (x + Δx) (t + τ * Δt) - τ * (φ_t (x, t) * Δt)
  have hg₁_deriv : ∀ τ : ℝ, HasDerivAt g₁ ((φ_t (x + Δx, t + τ * Δt) - φ_t (x, t)) * Δt) τ :=
    fun τ ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ (x + Δx, t + s * Δt)) (0, Δt) τ :=
        (hasDerivAt_const τ (x + Δx)).prodMk
          ((((hasDerivAt_id' τ).mul_const Δt).const_add t).congr_deriv (by ring))
      have hcomp :=
        ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt τ hc
      rw [show fderiv ℝ (Function.uncurry φ) (x + Δx, t + τ * Δt) (0, Δt) =
        φ_t (x + Δx, t + τ * Δt) * Δt by
          rw [show ((0 : EuclideanSpace ℝ (Fin d)), Δt) = Δt • (0, (1 : ℝ)) by simp,
            map_smul, smul_eq_mul, mul_comm]] at hcomp
      exact (hcomp.sub (by simpa using (hasDerivAt_id' τ).mul_const (φ_t (x, t) * Δt))).congr_deriv
        (by ring)
  have hg₁_bd : |φ (x + Δx) (t + Δt) - φ (x + Δx) t - deriv (fun s ↦ φ x s) t * Δt| ≤
      L₁ * (|Δt| ^ 2 + |Δt| * ‖Δx‖) := by
    have hbd : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖(φ_t (x + Δx, t + τ * Δt) - φ_t (x, t)) * Δt‖ ≤ L₁ * (|Δt| ^ 2 + |Δt| * ‖Δx‖) := by
      intro τ hτ
      have hlip := hφ_t_lip (x + Δx, t + τ * Δt) ⟨h1B.1, htΔ_mem τ hτ⟩ (x, t) h0B
      have hnorm : ‖(x + Δx, t + τ * Δt) - (x, t)‖ ≤ ‖Δx‖ + |Δt| := by
        rw [show (x + Δx, t + τ * Δt) - (x, t) = (Δx, τ * Δt) by ext i <;> simp, Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _))
          ((show ‖τ * Δt‖ ≤ |Δt| by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ.1]
            exact mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans
              (le_add_of_nonneg_left (norm_nonneg _)))
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hlip.trans (mul_le_mul_of_nonneg_left hnorm hL₁_nn))
        (abs_nonneg _)).trans_eq (by ring)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ _ ↦ (hg₁_deriv τ).hasDerivWithinAt) hbd
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one,
      show g₁ 1 - g₁ 0 = φ (x + Δx) (t + Δt) - φ (x + Δx) t - deriv (fun s ↦ φ x s) t * Δt by
        simp only [g₁, zero_mul, add_zero, one_mul, deriv_time_eq_fderiv_uncurry hφ x t, φ_t]
        ring] at hmvt
    exact hmvt
  have hφt_cd : ContDiff ℝ ⊤ (fun y ↦ φ y t) := hφ.comp (contDiff_id.prodMk contDiff_const)
  let h : ℝ → ℝ := fun τ ↦ φ (x + τ • Δx) t
  let h1 : ℝ → ℝ := fun τ ↦ ⟪gradient (fun y ↦ φ y t) (x + τ • Δx), Δx⟫
  let h2 : ℝ → ℝ := fun τ ↦ ⟪TauCeti.hessianOperator (fun y ↦ φ y t) (x + τ • Δx) Δx, Δx⟫
  have hh_deriv : ∀ τ : ℝ, HasDerivAt h (h1 τ) τ := fun τ ↦
    ((((hφt_cd.differentiable (by simp)).differentiableAt).hasFDerivAt).comp_hasDerivAt τ
      (by simpa using ((hasDerivAt_id' τ).smul_const Δx).const_add x)).congr_deriv
      (by dsimp only [h1, gradient]; rw [InnerProductSpace.toDual_symm_apply])
  have hh1_deriv : ∀ τ : ℝ, HasDerivAt h1 (h2 τ) τ := fun τ ↦
    ((((hφt_cd.of_le (by simp)).contDiffAt).hasDerivAt_gradient_comp
      (by simpa using ((hasDerivAt_id' τ).smul_const Δx).const_add x)).inner ℝ
      (hasDerivAt_const τ Δx)).congr_deriv (by simp [h2])
  let g₂ : ℝ → ℝ := fun τ ↦ h τ - h 0 - τ * h1 0 - (1 / 2 : ℝ) * τ ^ 2 * h2 0
  let g₂' : ℝ → ℝ := fun τ ↦ h1 τ - h1 0 - τ * h2 0
  have hg₂_deriv : ∀ τ : ℝ, HasDerivAt g₂ (g₂' τ) τ := fun τ ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * h2 0) (τ * h2 0) τ :=
      (((hasDerivAt_pow 2 τ).const_mul (1 / 2 : ℝ)).mul_const (h2 0)).congr_deriv (by ring)
    exact ((((hh_deriv τ).sub_const (h 0)).sub
      (by simpa using (hasDerivAt_id' τ).mul_const (h1 0))).sub hsq).congr_deriv (by ring)
  have hg₂'_deriv : ∀ τ : ℝ, HasDerivAt g₂' (h2 τ - h2 0) τ := fun τ ↦
    (((hh1_deriv τ).sub_const (h1 0)).sub
      (by simpa using (hasDerivAt_id' τ).mul_const (h2 0))).congr_deriv (by ring)
  have hh2_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖h2 τ - h2 0‖ ≤ L₂ * ‖Δx‖ ^ 3 := fun τ hτ ↦ by
    dsimp only [h2]
    rw [zero_smul, add_zero, (fderiv_space_eq_uncurry hφ (x + τ • Δx) t).2 Δx Δx,
      (fderiv_space_eq_uncurry hφ x t).2 Δx Δx, Real.norm_eq_abs]
    have hlip := hD2_lip (x + τ • Δx, t) ⟨hxΔ_mem τ hτ, h0B.2⟩ (x, t) h0B
    have hnorm_v : ‖(Δx, (0 : ℝ))‖ = ‖Δx‖ := by simp [Prod.norm_def]
    have hnorm_diff : ‖(x + τ • Δx, t) - (x, t)‖ ≤ ‖Δx‖ := by
      rw [show (x + τ • Δx, t) - (x, t) = (τ • Δx, 0) by ext i <;> simp, Prod.norm_def, norm_zero,
        max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg hτ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
    have hop1 := ((D2 (x + τ • Δx, t) - D2 (x, t)) (Δx, 0)).le_opNorm (Δx, 0)
    have hop2 := (D2 (x + τ • Δx, t) - D2 (x, t)).le_opNorm (Δx, 0)
    rw [Real.norm_eq_abs, hnorm_v] at hop1; rw [hnorm_v] at hop2
    exact (hop1.trans (mul_le_mul_of_nonneg_right hop2 (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hlip.trans (mul_le_mul_of_nonneg_left hnorm_diff hL₂_nn)) (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring))
  have hg₂'_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖g₂' τ‖ ≤ L₂ * ‖Δx‖ ^ 3 := fun τ hτ ↦ by
    have hmvt := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg₂'_deriv s).hasDerivWithinAt)
      (fun s (hs : s ∈ Set.Icc (0 : ℝ) τ) ↦ hh2_bd s ⟨hs.1, hs.2.trans hτ.2⟩)
      (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
    rw [show g₂' 0 = 0 by simp [g₂'], sub_zero, sub_zero, Real.norm_of_nonneg hτ.1] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (by positivity) hτ.2)
  have hg₂_bd : |g₂ 1| ≤ L₂ * ‖Δx‖ ^ 3 := by
    simpa only [show g₂ 0 = 0 by simp [g₂], sub_zero, Real.norm_eq_abs, abs_one, mul_one] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ _ ↦ (hg₂_deriv τ).hasDerivWithinAt) hg₂'_bd
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hh2_0 : h2 0 = ⟪Δx, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess φ x t) Δx⟫ := by
    dsimp only [h2]; rw [zero_smul, add_zero, spaceHess_def,
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply, real_inner_comm]
  rw [show g₂ 1 = φ (x + Δx) t - φ x t - (⟪gradient (fun y ↦ φ y t) x, Δx⟫ +
      (1 / 2 : ℝ) * ⟪Δx, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess φ x t) Δx⟫) by
    dsimp only [g₂, h, h1]; rw [one_smul, zero_smul, add_zero, hh2_0]; ring] at hg₂_bd
  rw [show φ (x + Δx) (t + Δt) - φ x t - (deriv (fun s ↦ φ x s) t * Δt +
      ⟪gradient (fun y ↦ φ y t) x, Δx⟫ +
      (1 / 2 : ℝ) * ⟪Δx, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess φ x t) Δx⟫) =
      (φ (x + Δx) (t + Δt) - φ (x + Δx) t - deriv (fun s ↦ φ x s) t * Δt) +
      (φ (x + Δx) t - φ x t - (⟪gradient (fun y ↦ φ y t) x, Δx⟫ +
        (1 / 2 : ℝ) * ⟪Δx, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess φ x t) Δx⟫)) by ring]
  have htri := abs_add_le (φ (x + Δx) (t + Δt) - φ (x + Δx) t - deriv (fun s ↦ φ x s) t * Δt)
    (φ (x + Δx) t - φ x t - (⟪gradient (fun y ↦ φ y t) x, Δx⟫ +
      (1 / 2 : ℝ) * ⟪Δx, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess φ x t) Δx⟫))
  nlinarith [show 0 ≤ |Δt| ^ 2 + |Δt| * ‖Δx‖ by positivity, show 0 ≤ ‖Δx‖ ^ 3 by positivity]

/-! ### Perturbation, Smooth Jet Continuity, and Game Exit Infrastructure -/

private def perturbTerm {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := ⟪x - x₀, x - x₀⟫ ^ 2 + (t - t₀) ^ 2

private lemma perturbTerm_self {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    perturbTerm x₀ t₀ x₀ t₀ = 0 := by simp [perturbTerm]

private lemma perturbTerm_annulus_lb {d : ℕ} {x₀ x : EuclideanSpace ℝ (Fin d)} {t₀ t r : ℝ}
    (hr : 0 < r) (hann : r ≤ ‖x - x₀‖ + |t - t₀|) :
    min ((r / 2) ^ 4) ((r / 2) ^ 2) ≤ perturbTerm x₀ t₀ x t := by
  dsimp only [perturbTerm]; rw [real_inner_self_eq_norm_sq, ← pow_mul]
  rcases le_or_gt (r / 2) ‖x - x₀‖ with hx | hx
  · linarith [pow_le_pow_left₀ (by positivity) hx 4, min_le_left ((r / 2) ^ 4) ((r / 2) ^ 2),
      sq_nonneg (t - t₀)]
  · have h2 : (r / 2) ^ 2 ≤ (t - t₀) ^ 2 := by
      rw [← sq_abs (t - t₀)]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [min_le_right ((r / 2) ^ 4) ((r / 2) ^ 2), pow_nonneg (norm_nonneg (x - x₀)) 4]

private lemma perturbTerm_jet_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hφ : ContDiff ℝ ⊤ (Function.uncurry φ)) (s : ℝ) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ φ x t + s * perturbTerm x₀ t₀ x t
    ContDiff ℝ ⊤ (Function.uncurry ψ) ∧ deriv (fun r ↦ ψ x₀ r) t₀ = deriv (fun r ↦ φ x₀ r) t₀ ∧
      gradient (fun y ↦ ψ y t₀) x₀ = gradient (fun y ↦ φ y t₀) x₀ ∧
      spaceHess ψ x₀ t₀ = spaceHess φ x₀ t₀ := by
  intro ψ
  have hP_cd : ContDiff ℝ ⊤ (Function.uncurry (perturbTerm x₀ t₀)) := by
    change ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ⟪q.1 - x₀, q.1 - x₀⟫ ^ 2 + (q.2 - t₀) ^ 2)
    exact ((ContDiff.inner ℝ (contDiff_fst.sub contDiff_const)
      (contDiff_fst.sub contDiff_const)).pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)
  have hdt : deriv (fun r ↦ ψ x₀ r) t₀ = deriv (fun r ↦ φ x₀ r) t₀ := by
    have hdφ := ((hφ.comp ((contDiff_const (c := x₀)).prodMk contDiff_id)).differentiable
      (by simp)).differentiableAt (x := t₀) |>.hasDerivAt
    have hsq : HasDerivAt (fun r ↦ (r - t₀) ^ 2) 0 t₀ :=
      (((hasDerivAt_id' t₀).sub_const t₀).pow 2).congr_deriv (by ring)
    have hdP : HasDerivAt (fun r ↦ s * perturbTerm x₀ t₀ x₀ r) 0 t₀ :=
      ((hsq.const_mul s).congr_deriv (mul_zero s)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [perturbTerm])
    exact ((hdφ.add hdP).congr_deriv (add_zero _)).deriv
  let q4 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪y - x₀, y - x₀⟫ ^ 2
  have hq4_fderiv : ∀ y, HasFDerivAt q4
      ((4 * ⟪y - x₀, y - x₀⟫) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (y - x₀))
      y := fun y ↦ by
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y := (hasFDerivAt_id y).sub_const x₀
    have hq2 : HasFDerivAt (fun z ↦ ⟪z - x₀, z - x₀⟫)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (y - x₀)) y := by
      refine (hsub.inner ℝ hsub).congr_fderiv ?_
      ext v; simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      rw [real_inner_comm v (y - x₀)]; ring
    refine ((hq2.mul hq2).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
      show q4 z = ((fun w ↦ ⟪w - x₀, w - x₀⟫) * fun w ↦ ⟪w - x₀, w - x₀⟫) z from sq _)).congr_fderiv
      ?_
    ext v; simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  have hq4_d1 : fderiv ℝ q4 x₀ = 0 := by simpa using (hq4_fderiv x₀).fderiv
  have hq4_d2 : fderiv ℝ (fderiv ℝ q4) x₀ = 0 := by
    rw [funext fun y ↦ (hq4_fderiv y).fderiv]
    have hf1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ 4 * ⟪y - x₀, y - x₀⟫) x₀ :=
      (((contDiff_const (n := (⊤ : ℕ∞))).mul (ContDiff.inner ℝ (contDiff_id.sub contDiff_const)
        (contDiff_id.sub contDiff_const))).differentiable (by simp)).differentiableAt
    let toDualCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
    have hf2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (y - x₀)) x₀ :=
      (((toDualCLM.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_id.sub contDiff_const)).differentiable (by simp)).differentiableAt
    have hsmul := (hf1.hasFDerivAt.smul hf2.hasFDerivAt).fderiv
    rw [show (fun y ↦ (4 * ⟪y - x₀, y - x₀⟫) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (y - x₀)) =
      (fun y ↦ 4 * ⟪y - x₀, y - x₀⟫) •
        fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (y - x₀) from rfl, hsmul]
    ext u v; simp
  have hφ_cd_x : ContDiff ℝ ⊤ (fun y ↦ φ y t₀) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hq4_cd : ContDiff ℝ ⊤ q4 :=
    (ContDiff.inner ℝ (contDiff_id.sub contDiff_const) (contDiff_id.sub contDiff_const)).pow 2
  have hfd1_eq : ∀ y, fderiv ℝ (fun z ↦ ψ z t₀) y =
      fderiv ℝ (fun z ↦ φ z t₀) y + s • fderiv ℝ q4 y := fun y ↦ by
    rw [show (fun z ↦ ψ z t₀) = fun z ↦ φ z t₀ + s * q4 z by ext z; simp [ψ, perturbTerm, q4]]
    exact (((hφ_cd_x.differentiable (by simp)).differentiableAt).hasFDerivAt.add
      (((hq4_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.const_mul s)).fderiv
  refine ⟨hφ.add (contDiff_const.mul hP_cd), hdt, by simp [gradient, hfd1_eq x₀, hq4_d1], ?_⟩
  rw [spaceHess_def, spaceHess_def, TauCeti.hessianOperator_eq_continuousLinearMapOfBilin,
    TauCeti.hessianOperator_eq_continuousLinearMapOfBilin]
  congr 2; rw [funext hfd1_eq]
  have hd_φ := ((hφ_cd_x.fderiv_right (m := ⊤) (by simp)).differentiable
    (by simp)).differentiableAt (x := x₀)
  have hd_q4 := ((hq4_cd.fderiv_right (m := ⊤) (by simp)).differentiable
    (by simp)).differentiableAt (x := x₀)
  have hadd := hd_φ.hasFDerivAt.add (hd_q4.hasFDerivAt.const_smul s)
  ext u v; change (fderiv ℝ ((fderiv ℝ fun z ↦ φ z t₀) + s • fderiv ℝ q4) x₀ u) v = _
  simpa [hq4_d2] using
    congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hadd.fderiv) u)) v

private lemma continuous_jet_uncurry {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hψ : ContDiff ℝ ⊤ (Function.uncurry ψ)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ ψ q.1 s) q.2) ∧
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun y ↦ ψ y q.2) q.1) ∧
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ spaceHess ψ q.1 q.2) := by
  let ι := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let R : ((EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip ι
  refine ⟨?_, ?_, continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
  · rw [show (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ ψ q.1 s) q.2) =
      fun q ↦ fderiv ℝ (Function.uncurry ψ) q (0, 1) from
      funext fun q ↦ deriv_time_eq_fderiv_uncurry hψ q.1 q.2]
    exact ((hψ.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
  · rw [show (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun y ↦ ψ y q.2) q.1) =
        fun q ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (R (fderiv ℝ (Function.uncurry ψ) q)) from
        funext fun q ↦ by simp [gradient, (fderiv_space_eq_uncurry hψ q.1 q.2).1, R, ι]]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (R.continuous.comp (hψ.fderiv_right (m := 0) (by simp)).continuous)
  · let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hentry : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ, spaceHess ψ q.1 q.2 i j =
        fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) q (ej, 0) (ei, 0) := fun ⟨x, t⟩ ↦ by
      have hclm : ⟪ei, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ x t) ej⟫ =
          spaceHess ψ x t i j := by
        simp [ei, ej, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
          Pi.single_apply]
      rw [← hclm, spaceHess_def, (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply,
        real_inner_comm, (fderiv_space_eq_uncurry hψ x t).2 ej ei]
    rw [funext hentry]
    exact ((((hψ.fderiv_right (m := ⊤) (by simp)).fderiv_right (m := 0)
      (by simp)).continuous).clm_apply continuous_const).clm_apply continuous_const

private lemma taylor_playerStep_bound {d : ℕ} (ν : ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hψ : ContDiff ℝ ⊤ (Function.uncurry ψ))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ δ : ℝ) :
    let K := Metric.closedBall x₀ δ ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)
    ∃ M_hess C_tay : ℝ, 0 ≤ M_hess ∧ 0 ≤ C_tay ∧
      (∀ q ∈ K, ∀ u₁ u₂,
        |⟪u₁, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ q.1 q.2) u₂⟫| ≤ M_hess * ‖u₁‖ * ‖u₂‖) ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (t ε : ℝ), (x, t) ∈ K → 0 ≤ ε → ε ≤ 1 →
        ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
          (b : Fin (d - 1) → Bool), Orthonormal ℝ v → ‖w‖ = 1 →
          (x + playerStep ε ν v w b, t - ε ^ 2) ∈ K →
          |ψ (x + playerStep ε ν v w b) (t - ε ^ 2) - ψ x t -
            (-ε ^ 2 * deriv (fun s ↦ ψ x s) t + Real.sqrt 2 * ε *
                (∑ j : Fin (d - 1), signReal (b j) * ⟪gradient (fun y ↦ ψ y t) x, v j⟫) +
              ν * ε ^ 2 * ⟪gradient (fun y ↦ ψ y t) x, w⟫ +
              ε ^ 2 * ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), signReal (b i) * signReal (b j) *
                ⟪v i, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ x t) (v j)⟫)| ≤
            C_tay * ε ^ 3 := by
  intro K
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ δ).prod isCompact_Icc
  have hK_conv : Convex ℝ K := (convex_closedBall x₀ δ).prod (convex_Icc _ _)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := space_time_taylor_remainder hψ hK_comp
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn
    (continuous_norm.comp (Matrix.continuous_toEuclideanCLM.comp
      (continuous_jet_uncurry hψ).2.2)).continuousOn
  let M_hess : ℝ := max M₀ 0; have hM_nn : 0 ≤ M_hess := le_max_right M₀ 0
  have hM_op : ∀ q ∈ K, ∀ u₁ u₂,
      |⟪u₁, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ q.1 q.2) u₂⟫| ≤ M_hess * ‖u₁‖ * ‖u₂‖ :=
    fun q hq u₁ u₂ ↦ by
      set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ q.1 q.2)
      have hbd : ‖T‖ ≤ M₀ := by simpa [T, Real.norm_eq_abs] using hM₀ q hq
      exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm u₂)
        (norm_nonneg _))).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hbd.trans (le_max_left M₀ 0)) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))
  let C_step : ℝ := Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) + |ν|
  let C_tay : ℝ := C₀ * (1 + C_step + C_step ^ 3) +
    M_hess * (Real.sqrt 2 * |ν| * Real.sqrt ((d - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ν ^ 2)
  refine ⟨M_hess, C_tay, hM_nn, by positivity, hM_op, fun x t ε hq0 hε0 hε1 {v w} b hv hw hq1 ↦ ?_⟩
  set Δx := playerStep ε ν v w b
  have htay := hC₀ x Δx t (-ε ^ 2)
    (hK_conv.segment_subset hq0 (by simpa [sub_eq_add_neg] using hq1))
  rw [← sub_eq_add_neg t (ε ^ 2), abs_neg, abs_of_nonneg (sq_nonneg ε)] at htay
  have hε2_le : ε ^ 2 ≤ ε := by nlinarith
  have hε4_le : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0 hε1 (by omega)
  have hΔx_le : ‖Δx‖ ≤ C_step * ε := (norm_playerStep_le hε0 ν hv hw b).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hε2_le (abs_nonneg ν))).trans_eq
      (by dsimp only [C_step]; ring))
  have hrem_bd : (ε ^ 2) ^ 2 + ε ^ 2 * ‖Δx‖ + ‖Δx‖ ^ 3 ≤ (1 + C_step + C_step ^ 3) * ε ^ 3 := by
    linarith [show (ε ^ 2) ^ 2 ≤ ε ^ 3 by simpa [← pow_mul] using hε4_le,
      (pow_le_pow_left₀ (norm_nonneg _) hΔx_le 3).trans_eq (mul_pow _ _ 3),
      (mul_le_mul_of_nonneg_left hΔx_le (sq_nonneg ε)).trans_eq
        (show ε ^ 2 * (C_step * ε) = C_step * ε ^ 3 by ring)]
  set p := gradient (fun y ↦ ψ y t) x
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ x t)
  set S : EuclideanSpace ℝ (Fin d) := ∑ j : Fin (d - 1), signReal (b j) • v j
  have hS_norm : ‖S‖ ≤ Real.sqrt ((d - 1 : ℕ) : ℝ) := by
    have hsq : ‖S‖ ^ 2 = ((d - 1 : ℕ) : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hterm : ∀ j : Fin (d - 1), ⟪signReal (b j) • v j, S⟫ = 1 := fun j ↦ by
        rw [inner_sum]
        have hij : ∀ k : Fin (d - 1),
            ⟪signReal (b j) • v j, signReal (b k) • v k⟫ = if j = k then 1 else 0 := fun k ↦ by
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, orthonormal_iff_ite.mp hv j k]
          by_cases hjk : j = k
          · subst hjk; simp [← sq, signReal_sq]
          · simp [hjk]
        simp_rw [hij]; simp [Finset.sum_ite_eq]
      simp_rw [hterm]; simp
    rw [← Real.sqrt_sq (norm_nonneg S), hsq]
  have hp_Δx : ⟪p, Δx⟫ =
      Real.sqrt 2 * ε * (∑ j : Fin (d - 1), signReal (b j) * ⟪p, v j⟫) + ν * ε ^ 2 * ⟪p, w⟫ := by
    dsimp only [Δx]
    rw [playerStep_def, inner_add_right, inner_smul_right, inner_smul_right, inner_sum]
    simp_rw [inner_smul_right]
  have hT_symm : ∀ u₁ u₂, ⟪T u₁, u₂⟫ = ⟪u₁, T u₂⟫ := fun u₁ u₂ ↦
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (spaceHess_isSymm hψ x t)) u₁ u₂
  have hSTS : ⟪S, T S⟫ =
      ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫ := by
    dsimp only [S]; rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hquad_split : (1 / 2 : ℝ) * ⟪Δx, T Δx⟫ - ε ^ 2 * ⟪S, T S⟫ =
      Real.sqrt 2 * ν * ε ^ 3 * ⟪S, T w⟫ + (1 / 2 : ℝ) * ν ^ 2 * ε ^ 4 * ⟪w, T w⟫ := by
    rw [show Δx = (Real.sqrt 2 * ε) • S + (ν * ε ^ 2) • w from playerStep_def ε ν v w b,
      map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [show ⟪w, T S⟫ = ⟪S, T w⟫ by rw [← hT_symm, real_inner_comm]]
    linear_combination (1 / 2 : ℝ) * ε ^ 2 * ⟪S, T S⟫ * Real.mul_self_sqrt zero_le_two
  have hquad_err : |(1 / 2 : ℝ) * ⟪Δx, T Δx⟫ - ε ^ 2 * ⟪S, T S⟫| ≤
      M_hess * (Real.sqrt 2 * |ν| * Real.sqrt ((d - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ν ^ 2) * ε ^ 3 := by
    rw [hquad_split]
    have hSw : |⟪S, T w⟫| ≤ M_hess * Real.sqrt ((d - 1 : ℕ) : ℝ) := by
      have h1 := hM_op (x, t) hq0 S w; rw [hw, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hS_norm hM_nn)
    have hww : |⟪w, T w⟫| ≤ M_hess := by
      have h1 := hM_op (x, t) hq0 w w; rwa [hw, mul_one, mul_one] at h1
    have ht1 : |Real.sqrt 2 * ν * ε ^ 3 * ⟪S, T w⟫| ≤
        M_hess * (Real.sqrt 2 * |ν| * Real.sqrt ((d - 1 : ℕ) : ℝ)) * ε ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
        abs_of_nonneg (pow_nonneg hε0 3)]
      exact (mul_le_mul_of_nonneg_left hSw (by positivity)).trans_eq (by ring)
    have ht2 : |(1 / 2 : ℝ) * ν ^ 2 * ε ^ 4 * ⟪w, T w⟫| ≤
        M_hess * ((1 / 2 : ℝ) * ν ^ 2) * ε ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg ν), abs_of_nonneg (pow_nonneg hε0 4)]
      exact (mul_le_mul_of_nonneg_left hww (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε4_le
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ν))) hM_nn).trans_eq (by ring))
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hid : ψ (x + Δx) (t - ε ^ 2) - ψ x t -
      (-ε ^ 2 * deriv (fun s ↦ ψ x s) t +
        Real.sqrt 2 * ε * (∑ j : Fin (d - 1), signReal (b j) * ⟪p, v j⟫) +
        ν * ε ^ 2 * ⟪p, w⟫ + ε ^ 2 * ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
          signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫) =
      (ψ (x + Δx) (t - ε ^ 2) - ψ x t -
        (deriv (fun s ↦ ψ x s) t * (-ε ^ 2) + ⟪p, Δx⟫ + (1 / 2 : ℝ) * ⟪Δx, T Δx⟫)) +
      ((1 / 2 : ℝ) * ⟪Δx, T Δx⟫ - ε ^ 2 * ⟪S, T S⟫) := by rw [hp_Δx, hSTS]; ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add
    (htay.trans (mul_le_mul_of_nonneg_left hrem_bd hC₀_nn)) hquad_err).trans_eq
    (by dsimp only [C_tay]; ring))

private lemma eventually_compact_upperHalfRelaxedLimit_sub_lt {X : Type*} [TopologicalSpace X]
    {v : ℝ → X → ℝ} (hv : IsLocallyBoundedAlong (𝓝[>] (0 : ℝ)) Set.univ v)
    {g : X → ℝ} (hg : Continuous g) {K : Set X} (hK : IsCompact K) {c : ℝ}
    (hlt : ∀ q ∈ K, upperHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v q - g q < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, v ε q - g q < c := by
  have hpt : ∀ x : K, ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
      ∃ A ∈ 𝓝[>] (0 : ℝ), ∀ ε ∈ A, ∀ z ∈ U, v ε z - g z < c := fun ⟨q, hqK⟩ ↦ by
    set uq := upperHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v q
    let η : ℝ := (c - (uq - g q)) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr (hlt q hqK))
    have hlt' : uq < g q + c - η := by dsimp only [η]; linarith [hlt q hqK]
    obtain ⟨p, hp, r, hr, hpr⟩ := Filter.eventually_prod_iff.mp
      (eventually_lt_of_upperHalfRelaxedLimit_lt hv (mem_univ q) hlt')
    obtain ⟨U, hU_sub, hU_open, hqU⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem hr (Metric.tendsto_nhds.mp hg.continuousAt.tendsto η hη))
    refine ⟨U, hU_open, hqU, {ε | p ε}, hp, fun ε hε z hzU ↦ ?_⟩
    obtain ⟨hzr, hzg⟩ := hU_sub hzU; have hzg' : |g z - g q| < η := hzg
    linarith [hpr hε hzr, (abs_lt.mp hzg').1]
  choose U hU_open hxU A hA hAU using hpt
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open
    (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, hxU ⟨q, hq⟩⟩)
  filter_upwards [(Filter.biInter_finset_mem t).mpr fun x _ ↦ hA x] with ε hε q hqK
  obtain ⟨x, hxt, hqU⟩ := mem_iUnion₂.mp (ht hqK)
  exact hAU x ε (mem_iInter₂.mp hε x hxt) q hqU

private lemma discrete_exit_contradiction {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ δ ε step_x L M : ℝ}
    (hε : 0 < ε) (hstep_nn : 0 ≤ step_x) (hstep_small : step_x + ε ^ 2 ≤ δ / 2)
    (hL_nn : 0 ≤ L) (hM_nn : 0 ≤ M)
    {V W : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {Obs : EuclideanSpace ℝ (Fin d) → ℝ}
    (hObs_lip : ∀ x y, |Obs x - Obs y| ≤ L * ‖x - y‖)
    {q₀ : EuclideanSpace ℝ (Fin d) × ℝ} (hq₀ : ‖q₀.1 - x₀‖ + |q₀.2 - t₀| < δ / 2)
    (hgap : L * δ + M * δ + δ * ε < Obs q₀.1 - V q₀)
    (hstep : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ, ‖q.1 - x₀‖ + |q.2 - t₀| < δ / 2 → V q < Obs q.1 →
      ∃ x', ‖x' - q.1‖ ≤ step_x ∧ V (x', q.2 - ε ^ 2) ≤ V q + (M * ε ^ 2 + ε ^ 3) ∧
        W (x', q.2 - ε ^ 2) ≤ W q)
    (hW_ann : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      δ / 2 ≤ ‖q.1 - x₀‖ + |q.2 - t₀| → ‖q.1 - x₀‖ + |q.2 - t₀| ≤ δ → W q₀ < W q) :
    False := by
  classical
  let inHalf : EuclideanSpace ℝ (Fin d) × ℝ → Prop := fun q ↦ ‖q.1 - x₀‖ + |q.2 - t₀| < δ / 2
  let next : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ := fun q ↦
    if h : inHalf q ∧ V q < Obs q.1 then (Classical.choose (hstep q h.1 h.2), q.2 - ε ^ 2)
    else (q.1, q.2 - ε ^ 2)
  have hnext_t : ∀ q, (next q).2 = q.2 - ε ^ 2 := fun q ↦ by dsimp only [next]; split_ifs <;> rfl
  have hnext_x : ∀ q, ‖(next q).1 - q.1‖ ≤ step_x := fun q ↦ by
    dsimp only [next]; split_ifs with h
    · exact (Classical.choose_spec (hstep q h.1 h.2)).1
    · simpa using hstep_nn
  let X : ℕ → EuclideanSpace ℝ (Fin d) × ℝ := fun k ↦ next^[k] q₀
  have hX_succ : ∀ k, X (k + 1) = next (X k) := fun k ↦ Function.iterate_succ_apply' next k q₀
  have hX_t : ∀ k : ℕ, (X k).2 = q₀.2 - (k : ℝ) * ε ^ 2 := fun k ↦ by
    induction k with
    | zero => simp [X]
    | succ k ih => rw [hX_succ, hnext_t, ih, Nat.cast_succ]; ring
  have hex_out : ∃ k : ℕ, ¬ inHalf (X k) := by
    let K_max : ℕ := Nat.ceil (δ / ε ^ 2) + 1; refine ⟨K_max, fun hin ↦ ?_⟩
    have hm := (div_le_iff₀ (sq_pos_of_pos hε)).mp (Nat.le_ceil (δ / ε ^ 2))
    have h1 : (K_max : ℝ) * ε ^ 2 > δ := by
      simpa [K_max] using (show ((Nat.ceil (δ / ε ^ 2) : ℝ) + 1) * ε ^ 2 > δ by
        nlinarith [hm, sq_pos_of_pos hε])
    have ht_diff : |(X K_max).2 - t₀| < δ / 2 :=
      lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hin
    have ht0 : |q₀.2 - t₀| < δ / 2 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hq₀
    rw [hX_t K_max, show q₀.2 - (K_max : ℝ) * ε ^ 2 - t₀ =
      (q₀.2 - t₀) - (K_max : ℝ) * ε ^ 2 by ring] at ht_diff
    linarith [(abs_lt.mp ht_diff).1, (abs_lt.mp ht0).2]
  set k_exit := Nat.find hex_out
  have hk_spec : ¬ inHalf (X k_exit) := Nat.find_spec hex_out
  have hk_min : ∀ j < k_exit, inHalf (X j) := fun j hj ↦ not_not.mp (Nat.find_min hex_out hj)
  have hk_pos : 1 ≤ k_exit := Nat.pos_of_ne_zero fun h0 ↦ hk_spec (by simpa [X, h0] using hq₀)
  have hind : ∀ k ≤ k_exit, V (X k) ≤ V q₀ + (k : ℝ) * (M * ε ^ 2 + ε ^ 3) ∧ W (X k) ≤ W q₀ := by
    intro k; induction k with
    | zero => intro _; simp [X]
    | succ k ih =>
      intro hk_le; have hk_lt := Nat.lt_of_succ_le hk_le
      obtain ⟨ihV, ihW⟩ := ih hk_lt.le; have hin_k : inHalf (X k) := hk_min k hk_lt
      have hdx : ‖(X k).1 - q₀.1‖ ≤ δ := by
        have htri : ‖(X k).1 - q₀.1‖ ≤ ‖(X k).1 - x₀‖ + ‖x₀ - q₀.1‖ := by
          simpa using norm_add_le ((X k).1 - x₀) (x₀ - q₀.1)
        rw [norm_sub_rev x₀ q₀.1] at htri
        linarith [abs_nonneg ((X k).2 - t₀), abs_nonneg (q₀.2 - t₀),
          show ‖(X k).1 - x₀‖ + |(X k).2 - t₀| < δ / 2 from hin_k, hq₀]
      have hdt_k : (k : ℝ) * ε ^ 2 ≤ δ := by
        have h1 : |(X k).2 - q₀.2| ≤ |(X k).2 - t₀| + |q₀.2 - t₀| := by
          rw [show (X k).2 - q₀.2 = ((X k).2 - t₀) - (q₀.2 - t₀) by ring]; exact abs_sub _ _
        have h2 : |(X k).2 - q₀.2| = (k : ℝ) * ε ^ 2 := by
          rw [hX_t k, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
        linarith [norm_nonneg ((X k).1 - x₀), norm_nonneg (q₀.1 - x₀),
          show ‖(X k).1 - x₀‖ + |(X k).2 - t₀| < δ / 2 from hin_k, hq₀]
      have hobs_diff : Obs q₀.1 - Obs (X k).1 ≤ L * δ :=
        ((le_abs_self _).trans (hObs_lip q₀.1 (X k).1)).trans
          (norm_sub_rev q₀.1 (X k).1 ▸ mul_le_mul_of_nonneg_left hdx hL_nn)
      have hM_term : (k : ℝ) * (M * ε ^ 2 + ε ^ 3) ≤ M * δ + δ * ε := by
        nlinarith [mul_le_mul_of_nonneg_left hdt_k hM_nn, mul_le_mul_of_nonneg_right hdt_k hε.le]
      have hact : inHalf (X k) ∧ V (X k) < Obs (X k).1 := ⟨hin_k, by linarith⟩
      rw [hX_succ k]; dsimp only [next]; rw [dite_eq_left_of_eq_true (eq_true hact)]
      obtain ⟨_, hV_next, hW_next⟩ := Classical.choose_spec (hstep (X k) hact.1 hact.2)
      exact ⟨by rw [Nat.cast_succ]; linarith, hW_next.trans ihW⟩
  have hW_le : W (X k_exit) ≤ W q₀ := (hind k_exit le_rfl).2
  have hin_prev : ‖(X (k_exit - 1)).1 - x₀‖ + |(X (k_exit - 1)).2 - t₀| < δ / 2 :=
    hk_min (k_exit - 1) (Nat.sub_lt hk_pos zero_lt_one)
  have hstep_eq : X k_exit = next (X (k_exit - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos]; exact hX_succ (k_exit - 1)
  have hhi : ‖(X k_exit).1 - x₀‖ + |(X k_exit).2 - t₀| ≤ δ := by
    have hx_tri := norm_add_le ((X k_exit).1 - (X (k_exit - 1)).1) ((X (k_exit - 1)).1 - x₀)
    rw [sub_add_sub_cancel] at hx_tri
    have hx_step : ‖(X k_exit).1 - (X (k_exit - 1)).1‖ ≤ step_x := hstep_eq ▸ hnext_x _
    have ht_tri : |(X k_exit).2 - t₀| ≤ |(X (k_exit - 1)).2 - t₀| + ε ^ 2 := by
      rw [hstep_eq, hnext_t, show (X (k_exit - 1)).2 - ε ^ 2 - t₀ =
        ((X (k_exit - 1)).2 - t₀) - ε ^ 2 by ring]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg ε)])
    linarith
  exact (hW_ann (X k_exit) (not_lt.mp hk_spec) hhi).not_ge hW_le

/-! ### Viscosity Supersolution (`thm:ob_conv`) and Subsolution (`prop:subsol`) Inequalities -/

private lemma exists_unit_dir_inner_norm {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d)) :
    ∃ w₀ : EuclideanSpace ℝ (Fin d), ‖w₀‖ = 1 ∧ p = ‖p‖ • w₀ ∧ ⟪p, w₀⟫ = ‖p‖ ∧
      (p ≠ 0 → w₀ = ‖p‖⁻¹ • p) := by
  let w₀ : EuclideanSpace ℝ (Fin d) :=
    if p = 0 then EuclideanSpace.single ⟨0, hd⟩ 1 else ‖p‖⁻¹ • p
  have hw₀ : ‖w₀‖ = 1 := by by_cases hp : p = 0 <;> simp [w₀, hp, norm_smul, norm_inv]
  have hp_eq : p = ‖p‖ • w₀ := by by_cases hp : p = 0 <;> simp [w₀, hp, smul_smul]
  have hp_w₀ : ⟪p, w₀⟫ = ‖p‖ := by
    conv_lhs => rw [hp_eq]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw₀, one_pow, mul_one]
  exact ⟨w₀, hw₀, hp_eq, hp_w₀, fun hp ↦ by simp [w₀, hp]⟩

private lemma exists_supersol_taylor_frame {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ∃ (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w₀ : EuclideanSpace ℝ (Fin d)),
      Orthonormal ℝ v ∧ ‖w₀‖ = 1 ∧ (∀ j, ⟪p, v j⟫ = 0) ∧ ⟪p, w₀⟫ = ‖p‖ ∧
      ∀ b : Fin (d - 1) → Bool, -mcfOpUpper p A ≤ ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        signReal (b i) * signReal (b j) * ⟪v i, Matrix.toEuclideanCLM (𝕜 := ℝ) A (v j)⟫ := by
  obtain ⟨w₀, hw₀, hp_eq, hp_w₀, hw₀_ne⟩ := exists_unit_dir_inner_norm hd p
  obtain ⟨v, hv, hw₀v, hdiag⟩ := exists_eigenframe_orthogonal hd w₀ hw₀ hA
  have hpv : ∀ j, ⟪p, v j⟫ = 0 := fun j ↦ by
    rw [hp_eq, inner_smul_left, RCLike.conj_to_real, hw₀v j, mul_zero]
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  refine ⟨v, w₀, hv, hw₀, hpv, hp_w₀, fun b ↦ ?_⟩
  have hsum_diag : ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
      signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫ = ∑ i : Fin (d - 1), ⟪v i, T (v i)⟫ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ j : Fin (d - 1), signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫ =
        if j = i then ⟪v i, T (v i)⟫ else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [← sq, signReal_sq]
      · simp [hji, hdiag i j (Ne.symm hji)]
    simp_rw [hinner]; simp [Finset.sum_ite_eq']
  have hdef := trace_proj_sub_sum_orthonormal hd hv hw₀ hw₀v w₀ hA
  rw [hsum_diag, show ∑ j : Fin (d - 1), ⟪v j, T (v j)⟫ =
    ((1 - Matrix.vecMulVec w₀.ofLp w₀.ofLp) * A).trace by linarith]
  by_cases hp : p = 0
  · subst hp; rw [mcfOpUpper_zero_eq_sSup hd A]
    have hbdd : BddAbove ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
        -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * A).trace) '' {ξ | ‖ξ‖ = 1}) := ⟨‖T‖ - A.trace, by
      rintro r ⟨ξ, hξ, rfl⟩; have hξn : ‖ξ‖ = 1 := hξ
      have htr : ((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * A).trace = A.trace - ⟪ξ, T ξ⟫ := by
        rw [sub_mul, one_mul, Matrix.trace_sub, trace_vecMulVec_mul ξ hA]
      have hcs : ⟪ξ, T ξ⟫ ≤ ‖T‖ := (le_abs_self _).trans
        ((abs_real_inner_le_norm _ _).trans (by rw [hξn, one_mul]; simpa [hξn] using T.le_opNorm ξ))
      dsimp only; linarith⟩
    have hle := le_csSup hbdd ⟨w₀, hw₀, rfl⟩; dsimp only at hle; linarith
  · rw [mcfOpUpper_of_ne_zero hp A, mcfOp_eq_unit hp A, hw₀_ne hp, neg_neg]

private lemma exists_subsol_zero_taylor_step {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (ε : ℝ)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v) :
    ∃ b : Fin (d - 1) → Bool,
      Real.sqrt 2 * ε * ∑ j : Fin (d - 1), signReal (b j) * ⟪p, v j⟫ +
        ε ^ 2 * ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
          signReal (b i) * signReal (b j) * ⟪v i, Matrix.toEuclideanCLM (𝕜 := ℝ) A (v j)⟫ ≤
      ε ^ 2 * (-mcfOpLower 0 A) := by
  classical
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let flip : Fin (d - 1) → ((Fin (d - 1) → Bool) ≃ (Fin (d - 1) → Bool)) := fun j ↦
    { toFun := fun b ↦ Function.update b j (!b j)
      invFun := fun b ↦ Function.update b j (!b j)
      left_inv := fun b ↦ by ext k; by_cases h : k = j <;> simp [h]
      right_inv := fun b ↦ by ext k; by_cases h : k = j <;> simp [h] }
  have hsign_not : ∀ x : Bool, signReal (!x) = -signReal x := fun x ↦ by cases x <;> simp
  have hsum1 : ∀ j : Fin (d - 1), ∑ b : Fin (d - 1) → Bool, signReal (b j) = 0 := fun j ↦ by
    have h := Equiv.sum_comp (flip j) (fun b : Fin (d - 1) → Bool ↦ signReal (b j))
    simp only [flip, Equiv.coe_fn_mk, Function.update_self, hsign_not, Finset.sum_neg_distrib] at h
    linarith
  have hsum2 : ∀ i j : Fin (d - 1), i ≠ j →
      ∑ b : Fin (d - 1) → Bool, signReal (b i) * signReal (b j) = 0 := fun i j hij ↦ by
    have h := Equiv.sum_comp (flip j) (fun b : Fin (d - 1) → Bool ↦ signReal (b i) * signReal (b j))
    simp only [flip, Equiv.coe_fn_mk, Function.update_of_ne hij, Function.update_self,
      hsign_not, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  let F : (Fin (d - 1) → Bool) → ℝ := fun b ↦
    Real.sqrt 2 * ε * ∑ j : Fin (d - 1), signReal (b j) * ⟪p, v j⟫ + ε ^ 2 * ∑ i : Fin (d - 1),
      ∑ j : Fin (d - 1), if i = j then 0 else signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫
  have hF_sum : ∑ b : Fin (d - 1) → Bool, F b = 0 := by
    dsimp only [F]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hp1 : (∑ b : Fin (d - 1) → Bool, ∑ j : Fin (d - 1), signReal (b j) * ⟪p, v j⟫) = 0 :=
      Finset.sum_comm.trans
        (Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hsum1 j, zero_mul])
    have hp2 : (∑ b : Fin (d - 1) → Bool, ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if i = j then (0 : ℝ) else signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_comm.trans ?_
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, ← Finset.sum_mul, hsum2 i j hij, zero_mul]
    rw [hp1, hp2, mul_zero, mul_zero, add_zero]
  have hex : ∃ b : Fin (d - 1) → Bool, F b ≤ 0 := by
    by_contra! hpos
    linarith [Finset.sum_pos (fun b _ ↦ hpos b) ⟨Function.const _ true, Finset.mem_univ _⟩]
  obtain ⟨b, hb⟩ := hex; refine ⟨b, ?_⟩
  have hsplit : ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
      signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫ = (∑ i : Fin (d - 1), ⟪v i, T (v i)⟫) +
      ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if i = j then 0 else signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∑ j : Fin (d - 1), signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫ =
        ∑ j : Fin (d - 1), ((if i = j then ⟪v i, T (v i)⟫ else 0) +
          if i = j then 0 else signReal (b i) * signReal (b j) * ⟪v i, T (v j)⟫) :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; simp [← sq, signReal_sq]
        · simp [hij]
    rw [hrow, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq]
  obtain ⟨b_ext, _, hw_norm, hwv⟩ := exists_orthonormalBasis_compl hd hv
  have hdef := trace_proj_sub_sum_orthonormal hd hv hw_norm hwv (b_ext none) hA
  have hmcf : mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) A ≤
      -((1 - Matrix.vecMulVec (b_ext none).ofLp (b_ext none).ofLp) * A).trace := by
    rw [mcfOpLower_zero_eq_sInf hd A]
    refine csInf_le ⟨-‖T‖ - A.trace, ?_⟩ ⟨b_ext none, hw_norm, rfl⟩
    rintro r ⟨ξ, hξ, rfl⟩; have hξn : ‖ξ‖ = 1 := hξ
    have htr : ((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * A).trace = A.trace - ⟪ξ, T ξ⟫ := by
      rw [sub_mul, one_mul, Matrix.trace_sub, trace_vecMulVec_mul ξ hA]
    have h1 : |⟪ξ, T ξ⟫| ≤ ‖T‖ := (abs_real_inner_le_norm _ _).trans
      (by rw [hξn, one_mul]; simpa [hξn] using T.le_opNorm ξ)
    linarith [(neg_le_neg h1).trans (neg_abs_le _)]
  have hdiag_le : ε ^ 2 * ∑ i : Fin (d - 1), ⟪v i, T (v i)⟫ ≤ ε ^ 2 * (-mcfOpLower 0 A) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ε)
  dsimp only [F] at hb; rw [hsplit, mul_add]; linarith

private lemma semilimit_exit_contradiction {d : ℕ} (ν : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (ht₀ : 0 < t₀)
    {v_fam : ℝ → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hv_loc : IsLocallyBoundedAlong (𝓝[>] (0 : ℝ)) Set.univ v_fam)
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg_c : Continuous g)
    {Obs : EuclideanSpace ℝ (Fin d) → ℝ} (hObs_c : Continuous Obs)
    {L M_f : ℝ} (hL_nn : 0 ≤ L) (hMf_nn : 0 ≤ M_f)
    (hObs_lip : ∀ x y, |Obs x - Obs y| ≤ L * ‖x - y‖)
    (hstrict : lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v_fam (x₀, t₀) < Obs x₀)
    (hmin_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
      lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v_fam (x₀, t₀) - g (x₀, t₀) +
        perturbTerm x₀ t₀ q.1 q.2 ≤ lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v_fam q - g q)
    {U_nbhd : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hU_nbhd : U_nbhd ∈ 𝓝 (x₀, t₀))
    (hex_step : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ t₀ / 2 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ q : EuclideanSpace ℝ (Fin d) × ℝ, q ∈ U_nbhd →
        q ∈ Metric.closedBall x₀ δ ×ˢ Set.Icc (t₀ - δ) (t₀ + δ) →
        0 < q.2 → 0 < q.2 - ε ^ 2 → 0 < ε → ε ≤ 1 →
        (∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)},
          Orthonormal ℝ v → ‖w‖ = 1 → ∀ b : Fin (d - 1) → Bool,
          (q.1 + playerStep ε ν v w b, q.2 - ε ^ 2) ∈
            Metric.closedBall x₀ δ ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)) →
        v_fam ε q < Obs q.1 →
        ∃ (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
          (b : Fin (d - 1) → Bool), Orthonormal ℝ v ∧ ‖w‖ = 1 ∧
          v_fam ε (q.1 + playerStep ε ν v w b, q.2 - ε ^ 2) ≤
            v_fam ε q + (M_f * ε ^ 2 + ε ^ 3) ∧
          v_fam ε (q.1 + playerStep ε ν v w b, q.2 - ε ^ 2) -
            g (q.1 + playerStep ε ν v w b, q.2 - ε ^ 2) ≤ v_fam ε q - g q) :
    False := by
  set U₀ := lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v_fam (x₀, t₀)
  set gap_obs : ℝ := Obs x₀ - U₀; have hgap_pos : 0 < gap_obs := sub_pos.mpr hstrict
  obtain ⟨r_nhds, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_nbhd hmin_nhds)
  let δ : ℝ := min (min (r_nhds / 2) 1) (min (t₀ / 2) (gap_obs / (4 * (L + M_f + 1))))
  have hδ : 0 < δ := lt_min (lt_min (half_pos hr_pos) zero_lt_one)
    (lt_min (half_pos ht₀) (div_pos hgap_pos (by positivity)))
  have hδ_r : δ < r_nhds :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hδ_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_t₀ : δ ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_gap : (L + M_f + 1) * δ ≤ gap_obs / 4 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * (L + M_f + 1))).mp
      ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ _)]
  have hcyl_mem : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ, ‖q.1 - x₀‖ + |q.2 - t₀| ≤ δ →
      q ∈ U_nbhd ∧ U₀ - g (x₀, t₀) + perturbTerm x₀ t₀ q.1 q.2 ≤
        lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ)) v_fam q - g q := fun q hq ↦ by
    refine hr_sub ?_; rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq]
    exact (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans_lt (hq.trans_lt hδ_r)
  let A_ann : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q | δ / 2 ≤ ‖q.1 - x₀‖ + |q.2 - t₀| ∧ ‖q.1 - x₀‖ + |q.2 - t₀| ≤ δ}
  have hA_comp : IsCompact A_ann := by
    have hbox : IsCompact (Metric.closedBall x₀ δ ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)) :=
      (isCompact_closedBall x₀ δ).prod isCompact_Icc
    have hc_l1 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖q.1 - x₀‖ + |q.2 - t₀|) :=
      ((continuous_fst.sub continuous_const).norm).add ((continuous_snd.sub continuous_const).abs)
    refine hbox.of_isClosed_subset
      ((isClosed_le continuous_const hc_l1).inter (isClosed_le hc_l1 continuous_const)) ?_
    rintro q ⟨_, hhi⟩
    have habs : |q.2 - t₀| ≤ δ := (le_add_of_nonneg_left (norm_nonneg _)).trans hhi
    exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact
        (le_add_of_nonneg_right (abs_nonneg _)).trans hhi,
      by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  set η_ann : ℝ := min ((δ / 4) ^ 4) ((δ / 4) ^ 2)
  have hη_pos : 0 < η_ann := by dsimp only [η_ann]; positivity
  have hev_ann : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ A_ann,
      U₀ - g (x₀, t₀) + η_ann / 2 < v_fam ε q - g q := by
    have hlt_ann : ∀ q ∈ A_ann,
        upperHalfRelaxedLimit (𝓝[>] (0 : ℝ)) (fun ε z ↦ -v_fam ε z) q - (-g q) <
          -(U₀ - g (x₀, t₀)) - η_ann / 2 := fun q hq ↦ by
      rw [upperHalfRelaxedLimit_neg hv_loc (mem_univ q)]
      have hlb : η_ann ≤ perturbTerm x₀ t₀ q.1 q.2 := by
        simpa [η_ann, show δ / 2 / 2 = δ / 4 by ring] using
          perturbTerm_annulus_lb (half_pos hδ) hq.1
      linarith [(hcyl_mem q hq.2).2]
    filter_upwards [eventually_compact_upperHalfRelaxedLimit_sub_lt hv_loc.neg hg_c.neg
      hA_comp hlt_ann] with ε hε q hq
    have hq' := hε q hq; dsimp only [Pi.neg_apply] at hq'; linarith
  let C_step : ℝ := Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) + |ν| + 1
  have hε_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ C_step * ε ≤ δ / 2 ∧ ε ^ 2 ≤ t₀ / 4 := by
    have hC_pos : 0 < C_step := by dsimp only [C_step]; positivity
    let ε_max : ℝ := min 1 (min (δ / (2 * C_step)) (Real.sqrt (t₀ / 4)))
    have hε_max : 0 < ε_max := lt_min zero_lt_one
      (lt_min (div_pos hδ (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
    filter_upwards [Ioo_mem_nhdsGT hε_max] with ε ⟨hε0, hlt⟩
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * C_step)).mp
      (hlt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 : ε ^ 2 ≤ t₀ / 4 :=
      (pow_le_pow_left₀ hε0.le (hlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))) 2)
        |>.trans_eq (Real.sq_sqrt (by positivity))
    exact ⟨hε0, hlt.le.trans (min_le_left _ _), by linarith, h3⟩
  obtain ⟨εSeq, qSeq, hε_lim, hq_lim, hval_lim⟩ :=
    exists_tendsto_of_lowerHalfRelaxedLimit hv_loc (mem_univ (x₀, t₀))
  have hc_l1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖q.1 - x₀‖ + |q.2 - t₀|)
      (x₀, t₀) := (((continuous_fst.sub continuous_const).norm).add
    ((continuous_snd.sub continuous_const).abs)).continuousAt
  have h1 := hε_lim.eventually ((hε_small.and hev_ann).and (hex_step δ hδ hδ_1 hδ_t₀))
  have h2 := hq_lim.eventually (hc_l1.eventually
    (gt_mem_nhds (show ‖x₀ - x₀‖ + |t₀ - t₀| < δ / 2 by simpa using half_pos hδ)))
  have h3 := (hg_c.continuousAt.tendsto.comp hq_lim).eventually
    (Metric.ball_mem_nhds (g (x₀, t₀)) (by positivity : 0 < η_ann / 4))
  have h4 := ((hObs_c.comp continuous_fst).continuousAt.tendsto.comp hq_lim).eventually
    (Metric.ball_mem_nhds (Obs x₀) (by positivity : 0 < gap_obs / 4))
  have h5 := hval_lim.eventually (Metric.ball_mem_nhds U₀
    (lt_min (by positivity : 0 < η_ann / 4) (by positivity : 0 < gap_obs / 4)))
  obtain ⟨n₀, ⟨⟨⟨hε0, hε1, hCstep_δ, hε_t₀⟩, hann_n⟩, hstep_n⟩, hq₀_in, hg_q₀, hObs_q₀, hval_q₀⟩ :=
    (h1.and (h2.and (h3.and (h4.and h5)))).exists
  simp only [Function.comp_apply, Real.dist_eq] at hg_q₀ hObs_q₀ hval_q₀
  set ε := εSeq n₀; set q₀ := qSeq n₀
  let step_x : ℝ := Real.sqrt (2 * ((d - 1 : ℕ) : ℝ)) * ε + |ν| * ε ^ 2
  have hstep_nn : 0 ≤ step_x := by dsimp only [step_x]; positivity
  have hstep_small : step_x + ε ^ 2 ≤ δ / 2 := by
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    exact (by dsimp only [step_x, C_step]; linarith [mul_le_mul_of_nonneg_left hε2 (abs_nonneg ν)] :
      step_x + ε ^ 2 ≤ C_step * ε).trans hCstep_δ
  have hgap_q₀ : L * δ + M_f * δ + δ * ε < Obs q₀.1 - v_fam ε q₀ := by
    linarith [mul_le_of_le_one_right hδ.le hε1, (abs_lt.mp hObs_q₀).1,
      (abs_lt.mp (hval_q₀.trans_le (min_le_right _ _))).2, hδ_gap]
  have hW_q₀ : v_fam ε q₀ - g q₀ < U₀ - g (x₀, t₀) + η_ann / 2 := by
    linarith [(abs_lt.mp (hval_q₀.trans_le (min_le_left _ _))).2, (abs_lt.mp hg_q₀).1]
  refine discrete_exit_contradiction hε0 hstep_nn hstep_small hL_nn hMf_nn hObs_lip hq₀_in hgap_q₀
    (W := fun q ↦ v_fam ε q - g q) (fun q hq_half hVq ↦ ?_)
    (fun q hlo hhi ↦ hW_q₀.trans (hann_n q ⟨hlo, hhi⟩))
  have hq_cyl : ‖q.1 - x₀‖ + |q.2 - t₀| ≤ δ := hq_half.le.trans (by linarith)
  have ht_abs : |q.2 - t₀| ≤ δ := (le_add_of_nonneg_left (norm_nonneg _)).trans hq_cyl
  have ht_ge : t₀ / 2 ≤ q.2 := by
    linarith [(abs_lt.mp (lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hq_half)).1, hδ_t₀]
  have hq_box : q ∈ closedBall x₀ δ ×ˢ Icc (t₀ - δ) (t₀ + δ) :=
    ⟨mem_closedBall.mpr
      (dist_eq_norm q.1 x₀ ▸ (le_add_of_nonneg_right (abs_nonneg _)).trans hq_cyl),
      by linarith [(abs_le.mp ht_abs).1], by linarith [(abs_le.mp ht_abs).2]⟩
  have hnext_box : ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)},
      Orthonormal ℝ v → ‖w‖ = 1 → ∀ b : Fin (d - 1) → Bool,
      (q.1 + playerStep ε ν v w b, q.2 - ε ^ 2) ∈ closedBall x₀ δ ×ˢ Icc (t₀ - δ) (t₀ + δ) :=
    fun {v w} hv hw b ↦ by
      have hdx := norm_playerStep_le hε0.le ν hv hw b
      have htri := norm_add_le (q.1 - x₀) (playerStep ε ν v w b)
      rw [← add_sub_right_comm] at htri
      have ht' : |q.2 - ε ^ 2 - t₀| ≤ δ := by
        have ht1 : |q.2 - ε ^ 2 - t₀| ≤ |q.2 - t₀| + ε ^ 2 :=
          (show q.2 - ε ^ 2 - t₀ = (q.2 - t₀) - ε ^ 2 by ring) ▸
            (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg ε)])
        linarith [norm_nonneg (q.1 - x₀), hstep_nn]
      refine ⟨by rw [mem_closedBall, dist_eq_norm]; linarith [abs_nonneg (q.2 - t₀), sq_nonneg ε],
        by linarith [(abs_le.mp ht').1], by linarith [(abs_le.mp ht').2]⟩
  obtain ⟨v, w, b, hv, hw, hV_le, hW_le⟩ := hstep_n q (hcyl_mem q hq_cyl).1 hq_box
    (by linarith) (by linarith) hε0 hε1 hnext_box hVq
  exact ⟨q.1 + playerStep ε ν v w b,
    by simpa only [add_sub_cancel_left] using norm_playerStep_le hε0.le ν hv hw b, hV_le, hW_le⟩

private lemma max_min_le_of_lt {a b c : ℝ} (hab : a ≤ b) (hlt : max a (min b c) < b) :
    c ≤ max a (min b c) := by
  have hcb : c < b := by
    by_contra! hbc; rw [min_eq_left hbc, max_eq_right hab] at hlt; exact lt_irrefl _ hlt
  rw [min_eq_right hcb.le]; exact le_max_right a c

private lemma le_of_lt_max_min {a b c : ℝ} (hlt : a < max a (min b c)) : max a (min b c) ≤ c := by
  have ham : a < min b c := by by_contra! hle; rw [max_eq_left hle] at hlt; exact lt_irrefl _ hlt
  rw [max_eq_right ham.le]; exact min_le_right b c

private lemma exists_local_abs_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_loc : IsLocallyBoundedOn f Set.univ) (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀), |f q.1| ≤ M_f := by
  obtain ⟨M_f, hMf_nn, hMf_bd⟩ :=
    hf_loc.exists_nonneg_norm_le_of_isCompact (subset_univ _) (isCompact_closedBall x₀ 1)
  refine ⟨M_f, hMf_nn, ?_⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds x₀ zero_lt_one)] with q hq
  simpa [Real.norm_eq_abs] using hMf_bd q.1 (Metric.ball_subset_closedBall hq)

private lemma bddBelow_gameValue_unitDir {d : ℕ} (ν : ℝ)
    (ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {t δ ε M_ψm M_f : ℝ} (ht'_pos : 0 < t - ε ^ 2)
    (hε0 : 0 < ε) (hfx_bd : |f x| ≤ M_f) (hM_ψm : ∀ z ∈ Metric.closedBall x₀ δ, ‖ψMinus z‖ ≤ M_ψm)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hnext : ∀ {w : EuclideanSpace ℝ (Fin d)}, ‖w‖ = 1 → ∀ b : Fin (d - 1) → Bool,
      x + playerStep ε ν v w b ∈ Metric.closedBall x₀ δ) :
    BddBelow (Set.range fun wb : UnitDir d × (Fin (d - 1) → Bool) ↦
      gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν v wb.1.1 wb.2) (t - ε ^ 2) ε +
        ε ^ 2 * f x) := by
  refine ⟨-M_ψm - ε ^ 2 * M_f, ?_⟩; rintro r ⟨wb, rfl⟩
  have hg1 := psiMinus_le_gameValue_of_pos ν ψMinus ψPlus u0 f
    (x + playerStep ε ν v wb.1.1 wb.2) ht'_pos hε0
  have hg2 : -M_ψm ≤ ψMinus (x + playerStep ε ν v wb.1.1 wb.2) :=
    (abs_le.mp (by simpa [Real.norm_eq_abs] using hM_ψm _ (hnext wb.1.2 wb.2))).1
  linarith [show -(ε ^ 2 * M_f) ≤ ε ^ 2 * f x by nlinarith [(abs_le.mp hfx_bd).1, sq_nonneg ε]]

/-- Viscosity supersolution PDE inequality for `underU` (`thm:ob_conv`, `0_main.tex:1821-1951`),
valid across all dimensions `1 ≤ d` and drift signs `ν ∈ ℝ`. -/
theorem underU_isViscositySupersol_pde {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_c : Continuous ψMinus) (hψp_lip : ∃ C, LipschitzWith C ψPlus) (hu0_c : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (hf_loc : IsLocallyBoundedOn f Set.univ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hφ : ContDiff ℝ ⊤ (Function.uncurry φ))
    (x₀ : EuclideanSpace ℝ (Fin d)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmin : IsLocalMinOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        timeLscEnv (underU ν ψMinus ψPlus u0 f) q.1 q.2 - φ q.1 q.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀))
    (hstrict : timeLscEnv (underU ν ψMinus ψPlus u0 f) x₀ t₀ < ψPlus x₀) :
    fLscEnv f x₀ ≤ deriv (fun s ↦ φ x₀ s) t₀ - ν * ‖gradient (fun y ↦ φ y t₀) x₀‖ +
      mcfOpUpper (gradient (fun y ↦ φ y t₀) x₀) (spaceHess φ x₀ t₀) := by
  obtain ⟨C_lip, hC_lip⟩ := hψp_lip; have hψp_c : Continuous ψPlus := hC_lip.continuous
  have henv₀ := timeLscEnv_underU (f := f) ν hψm_c hψp_c hu0_c hψ x₀ t₀ ht₀.le
  rw [henv₀] at hstrict; by_contra! hlt_pde
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ φ x t + (-1 : ℝ) * perturbTerm x₀ t₀ x t
  obtain ⟨hψ_cd, hψ_dt, hψ_grad, hψ_hess⟩ := perturbTerm_jet_zero x₀ t₀ hφ (-1)
  have hψ₀ : ψ x₀ t₀ = φ x₀ t₀ := by simp [ψ, perturbTerm_self]
  rw [← hψ_dt, ← hψ_grad, ← hψ_hess] at hlt_pde
  set θ : ℝ := (fLscEnv f x₀ - (deriv (fun s ↦ ψ x₀ s) t₀ - ν * ‖gradient (fun y ↦ ψ y t₀) x₀‖ +
    mcfOpUpper (gradient (fun y ↦ ψ y t₀) x₀) (spaceHess ψ x₀ t₀))) / 4
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  have hjet_c := continuous_jet_uncurry hψ_cd
  have hG₁_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
      deriv (fun s ↦ ψ q.1 s) q.2 - ν * ‖gradient (fun y ↦ ψ y q.2) q.1‖ <
        (deriv (fun s ↦ ψ x₀ s) t₀ - ν * ‖gradient (fun y ↦ ψ y t₀) x₀‖) + θ / 2 :=
    (hjet_c.1.sub (continuous_const.mul hjet_c.2.1.norm)).continuousAt.eventually
      (gt_mem_nhds (by dsimp only [Function.comp_apply, Function.uncurry, Pi.sub_apply,
        Pi.mul_apply, ψ]; linarith))
  have hG₂_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
      mcfOpUpper (gradient (fun y ↦ ψ y q.2) q.1) (spaceHess ψ q.1 q.2) <
        mcfOpUpper (gradient (fun y ↦ ψ y t₀) x₀) (spaceHess ψ x₀ t₀) + θ / 2 :=
    ((upperSemicontinuous_mcfOpUpper hd).comp (hjet_c.2.1.prodMk hjet_c.2.2))
      (x₀, t₀) _ (by dsimp only [Function.comp_apply, Function.uncurry, ψ]; linarith)
  have hf_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀), fLscEnv f x₀ - θ ≤ f q.1 := by
    have hlt_sup : fLscEnv f x₀ - θ <
        sSup ((fun U ↦ sInf (f '' (U ∩ Set.univ))) '' lscNbhdSet Set.univ f x₀) := by
      rw [← lscEnvelope_apply, ← fLscEnv_def]; linarith
    obtain ⟨r, ⟨U_f, ⟨hU_open, hxU, hU_bdd⟩, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup ((hf_loc.lscNbhdSet_nonempty (mem_univ x₀)).image _) hlt_sup
    filter_upwards [(hU_open.preimage continuous_fst).mem_nhds hxU] with q hq
    exact hr.le.trans (csInf_le hU_bdd ⟨q.1, ⟨hq, trivial⟩, rfl⟩)
  obtain ⟨M_f, hMf_nn, hball_nhds⟩ := exists_local_abs_bound hf_loc x₀ t₀
  have hmin_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
      lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ))
        (fun ε z ↦ gameValue ν ψMinus ψPlus u0 f z.1 z.2 ε) (x₀, t₀) - Function.uncurry ψ (x₀, t₀) +
        perturbTerm x₀ t₀ q.1 q.2 ≤
      lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ))
        (fun ε z ↦ gameValue ν ψMinus ψPlus u0 f z.1 z.2 ε) q - Function.uncurry ψ q := by
    have hopen_pos : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioi
    have hmem₀ : (x₀, t₀) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨trivial, ht₀⟩
    have hmin' := hmin
    rw [IsLocalMinOn, IsMinFilter, nhdsWithin_eq_nhds.mpr (hopen_pos.mem_nhds hmem₀)] at hmin'
    filter_upwards [hmin', hopen_pos.mem_nhds hmem₀] with q hq ⟨_, hqt⟩
    change timeLscEnv (underU ν ψMinus ψPlus u0 f) x₀ t₀ - φ x₀ t₀ ≤
      timeLscEnv (underU ν ψMinus ψPlus u0 f) q.1 q.2 - φ q.1 q.2 at hq
    rw [← underU_def, ← underU_def]
    rw [henv₀, timeLscEnv_underU (f := f) ν hψm_c hψp_c hu0_c hψ q.1 q.2 hqt.le] at hq
    dsimp only [Function.uncurry, ψ] at hψ₀ ⊢; linarith
  have hv_loc := gameValue_locallyBoundedAlong (f := f) ν hψm_c hψp_c hu0_c hψ
  refine semilimit_exit_contradiction ν ht₀ hv_loc (g := Function.uncurry ψ) hψ_cd.continuous
    hψp_c (NNReal.coe_nonneg C_lip) hMf_nn
    (fun x y ↦ by simpa [Real.dist_eq, dist_eq_norm] using hC_lip.dist_le_mul x y)
    (by rwa [← underU_def]) hmin_nhds
    (hG₁_nhds.and (hG₂_nhds.and (hf_nhds.and hball_nhds))) (fun δ _ _ _ ↦ ?_)
  obtain ⟨_, C_tay, _, hCtay_nn, _, htay⟩ := taylor_playerStep_bound ν hψ_cd x₀ t₀ δ
  have hKδ := isCompact_closedBall x₀ δ
  obtain ⟨M_ψm, hM_ψm⟩ := hKδ.exists_bound_of_continuousOn hψm_c.continuousOn
  obtain ⟨M_ψp, hM_ψp⟩ := hKδ.exists_bound_of_continuousOn hψp_c.continuousOn
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos zero_lt_two hθ) (by positivity : 0 < C_tay + 1))]
    with ε ⟨_, hε_θ⟩ q ⟨h1, h2, h3, hfx_bd⟩ hq_box ht_pos ht'_pos hε0 hε1 hnext_box hVq
  have hCtay_θ : (C_tay + 1) * ε ≤ 2 * θ :=
    (mul_comm (C_tay + 1) ε).trans_le ((le_div_iff₀ (by positivity : 0 < C_tay + 1)).mp hε_θ.le)
  set x := q.1; set t := q.2; set p := gradient (fun y ↦ ψ y t) x
  have hpde_q : -f x + 2 * θ ≤
      -deriv (fun s ↦ ψ x s) t + ν * ‖p‖ - mcfOpUpper p (spaceHess ψ x t) := by
    dsimp only [θ, p] at h1 h2 h3 ⊢; linarith
  have hstep_ub : ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)},
      Orthonormal ℝ v → ‖w‖ = 1 → ∀ b : Fin (d - 1) → Bool,
      gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν v w b) (t - ε ^ 2) ε + ε ^ 2 * f x ≤
        M_ψp + ε ^ 2 * M_f := fun {v w} hv hw b ↦ by
    have hg1 := gameValue_le_psiPlus_of_pos ν hψ u0 f (x + playerStep ε ν v w b) ht'_pos hε0
    have hg2 : ψPlus (x + playerStep ε ν v w b) ≤ M_ψp :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_ψp _ (hnext_box hv hw b).1)
    linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hfx_bd) (sq_nonneg ε)]
  obtain ⟨v, w₀, hv, hw₀, hpv, hpw₀, hquad_lb⟩ :=
    exists_supersol_taylor_frame hd p (spaceHess_isSymm hψ_cd x t)
  let b₀ : Fin (d - 1) → Bool := Function.const (Fin (d - 1)) true
  have hex_wb : ∃ (w : EuclideanSpace ℝ (Fin d)) (b : Fin (d - 1) → Bool),
      ‖w‖ = 1 ∧ ν * ε ^ 2 * ‖p‖ ≤ ν * ε ^ 2 * ⟪p, w⟫ ∧
      gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν v w b) (t - ε ^ 2) ε + ε ^ 2 * f x <
        gameValue ν ψMinus ψPlus u0 f x t ε + ε ^ 3 := by
    by_cases hν : 0 ≤ ν
    · have hdpp := gameValue_dpp_nonneg hν ψMinus ψPlus u0 f x ht_pos hε0
      set Q := ⨆ pm : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
        gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν pm.1.1 pm.1.2 b) (t - ε ^ 2) ε +
          ε ^ 2 * f x
      have hVQ := (max_min_le_of_lt (hψ x) (hdpp ▸ hVq)).trans_eq hdpp.symm
      have hbdd : BddAbove (Set.range fun pm : PaulDriftMove d ↦ ⨅ b : Fin (d - 1) → Bool,
          gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν pm.1.1 pm.1.2 b) (t - ε ^ 2) ε +
            ε ^ 2 * f x) := ⟨M_ψp + ε ^ 2 * M_f, by
        rintro r ⟨pm, rfl⟩; exact ciInf_le_of_le (Finite.bddBelow_range _) b₀
          (hstep_ub pm.2.1 pm.2.2 _)⟩
      have : Nonempty (Fin (d - 1) → Bool) := ⟨b₀⟩
      obtain ⟨b, hb⟩ := exists_lt_of_ciInf_lt
        (((le_ciSup hbdd ⟨(v, w₀), hv, hw₀⟩).trans hVQ).trans_lt
          (lt_add_of_pos_right _ (pow_pos hε0 3)))
      exact ⟨w₀, b, hw₀, by rw [hpw₀], hb⟩
    · push Not at hν
      have hdpp := gameValue_dpp_neg hν ψMinus ψPlus u0 f x ht_pos hε0
      set Q := ⨆ vf : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
        gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν vf.1 wb.1.1 wb.2) (t - ε ^ 2) ε +
          ε ^ 2 * f x
      have hVQ : Q ≤ gameValue ν ψMinus ψPlus u0 f x t ε :=
        (max_min_le_of_lt (hψ x) (hdpp ▸ hVq)).trans_eq hdpp.symm
      obtain ⟨u₀_dir⟩ := nonempty_unitDir hd
      have : Nonempty (UnitDir d × (Fin (d - 1) → Bool)) := ⟨(u₀_dir, b₀)⟩
      have hbdd : BddAbove (Set.range fun vf : PaulOrthoFrame d ↦
          ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
            gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν vf.1 wb.1.1 wb.2) (t - ε ^ 2) ε +
              ε ^ 2 * f x) := ⟨M_ψp + ε ^ 2 * M_f, by
        rintro r ⟨vf, rfl⟩; exact ciInf_le_of_le
          (bddBelow_gameValue_unitDir ν ψMinus ψPlus u0 f ht'_pos hε0 hfx_bd hM_ψm
            fun hw' b' ↦ (hnext_box vf.2 hw' b').1) (u₀_dir, b₀) (hstep_ub vf.2 u₀_dir.2 _)⟩
      obtain ⟨⟨w_u, b⟩, hwb⟩ := exists_lt_of_ciInf_lt
        (((le_ciSup hbdd ⟨v, hv⟩).trans hVQ).trans_lt (lt_add_of_pos_right _ (pow_pos hε0 3)))
      have hcs : ⟪p, w_u.1⟫ ≤ ‖p‖ := (le_abs_self _).trans
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [w_u.2, mul_one]))
      exact ⟨w_u.1, b, w_u.2,
        mul_le_mul_of_nonpos_left hcs (mul_nonpos_of_nonpos_of_nonneg hν.le (sq_nonneg ε)), hwb⟩
  obtain ⟨w, b, hw, hν_drift, hV_step⟩ := hex_wb
  refine ⟨v, w, b, hv, hw, by nlinarith [(abs_le.mp hfx_bd).1, sq_nonneg ε], ?_⟩
  have htay_step := htay x t ε hq_box hε0.le hε1 b hv hw (hnext_box hv hw b)
  have hlin0 : ∑ j : Fin (d - 1), signReal (b j) * ⟪p, v j⟫ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hpv j, mul_zero]
  have h1' := (abs_le.mp htay_step).1; rw [hlin0, mul_zero, add_zero] at h1'
  have h3' : (C_tay + 1) * ε ^ 3 ≤ 2 * θ * ε ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hCtay_θ (sq_nonneg ε),
      show (C_tay + 1) * ε * ε ^ 2 = (C_tay + 1) * ε ^ 3 by ring]
  dsimp only [Function.uncurry]
  linarith [mul_le_mul_of_nonneg_left (hquad_lb b) (sq_nonneg ε),
    mul_le_mul_of_nonneg_left hpde_q (sq_nonneg ε)]

/-- Viscosity subsolution PDE inequality for `barU` (`prop:subsol`, `0_main.tex:1969-2085`),
valid across all dimensions `1 ≤ d` and drift signs `ν ∈ ℝ`. -/
theorem barU_isViscositySubsol_pde {d : ℕ} (hd : 1 ≤ d) (ν : ℝ)
    {ψMinus ψPlus u0 f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψm_lip : ∃ C, LipschitzWith C ψMinus) (hψp_c : Continuous ψPlus) (hu0_c : Continuous u0)
    (hψ : ∀ x, ψMinus x ≤ ψPlus x) (hf_loc : IsLocallyBoundedOn f Set.univ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hφ : ContDiff ℝ ⊤ (Function.uncurry φ))
    (x₀ : EuclideanSpace ℝ (Fin d)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmax : IsLocalMaxOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        timeUscEnv (barU ν ψMinus ψPlus u0 f) q.1 q.2 - φ q.1 q.2) (univ ×ˢ Ioi (0 : ℝ)) (x₀, t₀))
    (hstrict : ψMinus x₀ < timeUscEnv (barU ν ψMinus ψPlus u0 f) x₀ t₀) :
    deriv (fun s ↦ φ x₀ s) t₀ - ν * ‖gradient (fun y ↦ φ y t₀) x₀‖ +
      mcfOpLower (gradient (fun y ↦ φ y t₀) x₀) (spaceHess φ x₀ t₀) ≤ fUscEnv f x₀ := by
  obtain ⟨C_lip, hC_lip⟩ := hψm_lip; have hψm_c : Continuous ψMinus := hC_lip.continuous
  have henv₀ := timeUscEnv_barU (f := f) ν hψm_c hψp_c hu0_c hψ x₀ t₀ ht₀.le
  rw [henv₀] at hstrict; by_contra! hgt_pde
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ φ x t + (1 : ℝ) * perturbTerm x₀ t₀ x t
  obtain ⟨hψ_cd, hψ_dt, hψ_grad, hψ_hess⟩ := perturbTerm_jet_zero x₀ t₀ hφ 1
  have hψ₀ : ψ x₀ t₀ = φ x₀ t₀ := by simp [ψ, perturbTerm_self]
  rw [← hψ_dt, ← hψ_grad, ← hψ_hess] at hgt_pde
  set θ : ℝ := (deriv (fun s ↦ ψ x₀ s) t₀ - ν * ‖gradient (fun y ↦ ψ y t₀) x₀‖ +
    mcfOpLower (gradient (fun y ↦ ψ y t₀) x₀) (spaceHess ψ x₀ t₀) - fUscEnv f x₀) / 4
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  have hjet_c := continuous_jet_uncurry hψ_cd
  have hG₁_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
      (deriv (fun s ↦ ψ x₀ s) t₀ - ν * ‖gradient (fun y ↦ ψ y t₀) x₀‖) - θ / 2 <
        deriv (fun s ↦ ψ q.1 s) q.2 - ν * ‖gradient (fun y ↦ ψ y q.2) q.1‖ :=
    (hjet_c.1.sub (continuous_const.mul hjet_c.2.1.norm)).continuousAt.eventually
      (lt_mem_nhds (by dsimp only [Function.comp_apply, Function.uncurry, Pi.sub_apply,
        Pi.mul_apply, ψ]; linarith))
  have hex_nbhd : ∃ U_pde ∈ 𝓝 (x₀, t₀), ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ x t, (x, t) ∈ U_pde → ∀ {M_hess : ℝ}, 0 ≤ M_hess →
        (∀ u₁ u₂, |⟪u₁, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ x t) u₂⟫| ≤
          M_hess * ‖u₁‖ * ‖u₂‖) →
        ∀ {ε : ℝ}, 0 ≤ ε → ∀ {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}, Orthonormal ℝ v →
        ∃ b : Fin (d - 1) → Bool,
          -ε ^ 2 * deriv (fun s ↦ ψ x s) t + Real.sqrt 2 * ε *
              ∑ j : Fin (d - 1), signReal (b j) * ⟪gradient (fun y ↦ ψ y t) x, v j⟫ +
            ν * ε ^ 2 * ‖gradient (fun y ↦ ψ y t) x‖ +
            ε ^ 2 * ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), signReal (b i) * signReal (b j) *
              ⟪v i, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ x t) (v j)⟫ ≤
          ε ^ 2 * (-fUscEnv f x₀ - 3 * θ) + C_err * M_hess ^ 2 * ε ^ 3 := by
    by_cases hp₀ : gradient (fun y ↦ ψ y t₀) x₀ = 0
    · have hG₂_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
          mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) (spaceHess ψ x₀ t₀) - θ / 2 <
            mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) (spaceHess ψ q.1 q.2) :=
        ((lowerSemicontinuous_mcfOpLower hd).comp (continuous_const.prodMk hjet_c.2.2))
          (x₀, t₀) _ (by dsimp only [Function.comp_apply, Function.uncurry, ψ]; linarith)
      refine ⟨_, hG₁_nhds.and hG₂_nhds, 0, le_rfl, fun x t ⟨h1, h2⟩ {_} _ _ {ε} _ {v} hv ↦ ?_⟩
      obtain ⟨b, hb⟩ := exists_subsol_zero_taylor_step hd (gradient (fun y ↦ ψ y t) x)
        (spaceHess_isSymm hψ_cd x t) ε hv
      have hpde_pt : -deriv (fun s ↦ ψ x s) t + ν * ‖gradient (fun y ↦ ψ y t) x‖ -
          mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) (spaceHess ψ x t) ≤ -fUscEnv f x₀ - 3 * θ := by
        dsimp only [θ, ψ] at h1 h2 hp₀ ⊢; rw [hp₀] at h1 h2 ⊢; linarith
      exact ⟨b, by linarith [mul_le_mul_of_nonneg_left hpde_pt (sq_nonneg ε)]⟩
    · set θ₁ : ℝ := ‖gradient (fun y ↦ ψ y t₀) x₀‖ / 2
      have hθ₁ : 0 < θ₁ := half_pos (norm_pos_iff.mpr hp₀)
      have hgrad_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
          θ₁ < ‖gradient (fun y ↦ ψ y q.2) q.1‖ :=
        hjet_c.2.1.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hp₀)))
      have hG₂_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
          mcfOpLower (gradient (fun y ↦ ψ y t₀) x₀) (spaceHess ψ x₀ t₀) - θ / 2 <
            mcfOpLower (gradient (fun y ↦ ψ y q.2) q.1) (spaceHess ψ q.1 q.2) :=
        ((lowerSemicontinuous_mcfOpLower hd).comp (hjet_c.2.1.prodMk hjet_c.2.2))
          (x₀, t₀) _ (by dsimp only [Function.comp_apply, Function.uncurry, ψ]; linarith)
      let K_d : ℝ := 8 * ((d - 1 : ℕ) : ℝ) ^ 2 + 8 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ)
      refine ⟨_, hgrad_nhds.and (hG₁_nhds.and hG₂_nhds), K_d / θ₁, by positivity,
        fun x t ⟨hgp, h1, h2⟩ {M_hess} hM_nn hM {ε} hε {v} hv ↦ ?_⟩
      set p := gradient (fun y ↦ ψ y t) x
      have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgp; linarith
      obtain ⟨b, hb⟩ := exists_subsol_taylor_step hd p (spaceHess_isSymm hψ_cd x t) hM_nn hM hε hv
      simp only [hp_ne, ↓reduceIte] at hb
      have herr : K_d * M_hess ^ 2 * ε ^ 3 / ‖p‖ ≤ (K_d / θ₁) * M_hess ^ 2 * ε ^ 3 :=
        (div_le_div_of_nonneg_left (by positivity) hθ₁ hgp.le).trans_eq (by ring)
      have hpde_pt : -deriv (fun s ↦ ψ x s) t + ν * ‖p‖ - mcfOpLower p (spaceHess ψ x t) ≤
          -fUscEnv f x₀ - 3 * θ := by dsimp only [θ, p] at h1 h2 ⊢; linarith
      dsimp only [K_d] at herr
      exact ⟨b, by linarith [mul_le_mul_of_nonneg_left hpde_pt (sq_nonneg ε)]⟩
  obtain ⟨U_pde, hU_pde, C_err, hCerr_nn, hstep_pde⟩ := hex_nbhd
  have hf_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀), f q.1 ≤ fUscEnv f x₀ + θ := by
    have hlt_inf : sInf ((fun U ↦ sSup (f '' (U ∩ Set.univ))) '' uscNbhdSet Set.univ f x₀) <
        fUscEnv f x₀ + θ := by rw [← uscEnvelope_apply, ← fUscEnv_def]; linarith
    obtain ⟨r, ⟨U_f, ⟨hU_open, hxU, hU_bdd⟩, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt ((hf_loc.uscNbhdSet_nonempty (mem_univ x₀)).image _) hlt_inf
    filter_upwards [(hU_open.preimage continuous_fst).mem_nhds hxU] with q hq
    exact (le_csSup hU_bdd ⟨q.1, ⟨hq, trivial⟩, rfl⟩).trans hr.le
  obtain ⟨M_f, hMf_nn, hball_nhds⟩ := exists_local_abs_bound hf_loc x₀ t₀
  have hv_loc := gameValue_locallyBoundedAlong (f := f) ν hψm_c hψp_c hu0_c hψ
  have hmin_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
      lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ))
        (fun ε z ↦ -gameValue ν ψMinus ψPlus u0 f z.1 z.2 ε) (x₀, t₀) - (-ψ x₀ t₀) +
        perturbTerm x₀ t₀ q.1 q.2 ≤
      lowerHalfRelaxedLimit (𝓝[>] (0 : ℝ))
        (fun ε z ↦ -gameValue ν ψMinus ψPlus u0 f z.1 z.2 ε) q - (-ψ q.1 q.2) := by
    have hopen_pos : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioi
    have hmem₀ : (x₀, t₀) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨trivial, ht₀⟩
    have hmax' := hmax
    rw [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.mpr (hopen_pos.mem_nhds hmem₀)] at hmax'
    filter_upwards [hmax', hopen_pos.mem_nhds hmem₀] with q hq ⟨_, hqt⟩
    change timeUscEnv (barU ν ψMinus ψPlus u0 f) q.1 q.2 - φ q.1 q.2 ≤
      timeUscEnv (barU ν ψMinus ψPlus u0 f) x₀ t₀ - φ x₀ t₀ at hq
    rw [lowerHalfRelaxedLimit_neg hv_loc (mem_univ (x₀, t₀)),
      lowerHalfRelaxedLimit_neg hv_loc (mem_univ q), ← barU_def, ← barU_def]
    rw [henv₀, timeUscEnv_barU (f := f) ν hψm_c hψp_c hu0_c hψ q.1 q.2 hqt.le] at hq
    dsimp only [ψ] at hψ₀ ⊢; linarith
  refine semilimit_exit_contradiction ν ht₀ hv_loc.neg
    (g := fun q ↦ -ψ q.1 q.2) hψ_cd.continuous.neg (Obs := fun x ↦ -ψMinus x) hψm_c.neg
    (NNReal.coe_nonneg C_lip) hMf_nn
    (fun x y ↦ by
      rw [show (-ψMinus x) - (-ψMinus y) = -(ψMinus x - ψMinus y) by ring, abs_neg]
      simpa [Real.dist_eq, dist_eq_norm] using hC_lip.dist_le_mul x y)
    (by rw [lowerHalfRelaxedLimit_neg hv_loc (mem_univ (x₀, t₀)), ← barU_def]; linarith)
    hmin_nhds (Filter.inter_mem hU_pde (hf_nhds.and hball_nhds)) (fun δ _ _ _ ↦ ?_)
  obtain ⟨M_hess, C_tay, hMhess_nn, hCtay_nn, hMhess_op, htay⟩ :=
    taylor_playerStep_bound ν hψ_cd x₀ t₀ δ
  obtain ⟨M_ψm, hM_ψm⟩ :=
    (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn hψm_c.continuousOn
  let C_tot : ℝ := C_err * M_hess ^ 2 + C_tay + 1
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos zero_lt_two hθ) hCtot_pos)]
    with ε ⟨_, hε_θ⟩ q ⟨hq_Upde, hfx_ub, hfx_bd⟩ hq_box ht_pos ht'_pos hε0 hε1 hnext_box hVq
  have hCtot_θ : C_tot * ε ≤ 2 * θ := by linarith [(le_div_iff₀ hCtot_pos).mp hε_θ.le]
  set x := q.1; set t := q.2; set p := gradient (fun y ↦ ψ y t) x
  have hg_gt : ψMinus x < gameValue ν ψMinus ψPlus u0 f x t ε := by linarith
  have hex_vwb : ∃ (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
      (b : Fin (d - 1) → Bool), Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ν * ε ^ 2 * ⟪p, w⟫ ≤ ν * ε ^ 2 * ‖p‖ ∧
      gameValue ν ψMinus ψPlus u0 f x t ε - ε ^ 3 ≤
        gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν v w b) (t - ε ^ 2) ε + ε ^ 2 * f x ∧
      -ε ^ 2 * deriv (fun s ↦ ψ x s) t +
        Real.sqrt 2 * ε * ∑ j : Fin (d - 1), signReal (b j) * ⟪p, v j⟫ + ν * ε ^ 2 * ‖p‖ +
        ε ^ 2 * ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), signReal (b i) * signReal (b j) *
          ⟪v i, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess ψ x t) (v j)⟫ ≤
      ε ^ 2 * (-fUscEnv f x₀ - 3 * θ) + C_err * M_hess ^ 2 * ε ^ 3 := by
    by_cases hν : 0 ≤ ν
    · have hdpp := gameValue_dpp_nonneg hν ψMinus ψPlus u0 f x ht_pos hε0
      set Q := ⨆ pm : PaulDriftMove d, ⨅ b : Fin (d - 1) → Bool,
        gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν pm.1.1 pm.1.2 b) (t - ε ^ 2) ε +
          ε ^ 2 * f x
      have hg_le_Q : gameValue ν ψMinus ψPlus u0 f x t ε ≤ Q :=
        hdpp.trans_le (le_of_lt_max_min (hdpp ▸ hg_gt))
      have : Nonempty (PaulDriftMove d) := nonempty_paulDriftMove hd
      obtain ⟨⟨⟨v, w⟩, hv, hw⟩, hpm⟩ := exists_lt_of_lt_ciSup
        (show gameValue ν ψMinus ψPlus u0 f x t ε - ε ^ 3 < Q by linarith [pow_pos hε0 3])
      obtain ⟨b, hb_pde⟩ := hstep_pde x t hq_Upde hMhess_nn (hMhess_op (x, t) hq_box) hε0.le hv
      have hcs : ⟪p, w⟫ ≤ ‖p‖ := (le_abs_self _).trans
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [hw, mul_one]))
      exact ⟨v, w, b, hv, hw, mul_le_mul_of_nonneg_left hcs (mul_nonneg hν (sq_nonneg ε)),
        hpm.le.trans (ciInf_le (Finite.bddBelow_range _) b), hb_pde⟩
    · push Not at hν
      have hdpp := gameValue_dpp_neg hν ψMinus ψPlus u0 f x ht_pos hε0
      set Q := ⨆ vf : PaulOrthoFrame d, ⨅ wb : UnitDir d × (Fin (d - 1) → Bool),
        gameValue ν ψMinus ψPlus u0 f (x + playerStep ε ν vf.1 wb.1.1 wb.2) (t - ε ^ 2) ε +
          ε ^ 2 * f x
      have hg_le_Q : gameValue ν ψMinus ψPlus u0 f x t ε ≤ Q :=
        hdpp.trans_le (le_of_lt_max_min (hdpp ▸ hg_gt))
      have : Nonempty (PaulOrthoFrame d) := nonempty_paulOrthoFrame hd
      obtain ⟨⟨v, hv⟩, hvf⟩ := exists_lt_of_lt_ciSup
        (show gameValue ν ψMinus ψPlus u0 f x t ε - ε ^ 3 < Q by linarith [pow_pos hε0 3])
      obtain ⟨b, hb_pde⟩ := hstep_pde x t hq_Upde hMhess_nn (hMhess_op (x, t) hq_box) hε0.le hv
      obtain ⟨w, hw, _, hpw, _⟩ := exists_unit_dir_inner_norm hd p
      exact ⟨v, w, b, hv, hw, by rw [hpw],
        hvf.le.trans (ciInf_le (bddBelow_gameValue_unitDir ν ψMinus ψPlus u0 f ht'_pos hε0 hfx_bd
          hM_ψm fun hw' b' ↦ (hnext_box hv hw' b').1) (⟨w, hw⟩, b)), hb_pde⟩
  obtain ⟨v, w, b, hv, hw, hν_drift, hV_step, hb_pde⟩ := hex_vwb
  refine ⟨v, w, b, hv, hw, ?_, ?_⟩
  · linarith [(mul_le_mul_of_nonneg_left ((le_abs_self _).trans hfx_bd) (sq_nonneg ε)).trans_eq
      (show ε ^ 2 * M_f = M_f * ε ^ 2 by ring)]
  · have htay_step := htay x t ε hq_box hε0.le hε1 b hv hw (hnext_box hv hw b)
    have h3' : C_tot * ε ^ 3 ≤ 2 * θ * ε ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hCtot_θ (sq_nonneg ε),
        show C_tot * ε * ε ^ 2 = C_tot * ε ^ 3 by ring]
    dsimp only [C_tot] at h3' ⊢
    linarith [(abs_le.mp htay_step).2, mul_le_mul_of_nonneg_left hfx_ub (sq_nonneg ε)]

end Papers.arxiv_2403_00358
