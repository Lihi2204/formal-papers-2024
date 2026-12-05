module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Patel, Henri Huijberts, Kaspar
   Althoefer, Ketao Zhang, "Mathematical Tri-State Model for Bee Shimmering Propagation
   Dynamics", arXiv:2401.14145 (v1), https://arxiv.org/abs/2401.14145. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14145.Defs
public import Papers.arxiv_2401_14145.Invariance
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Minor Shimmering Equilibrium Stability and Saddle Manifold (Proposition 2)

Formalization of Proposition 2 (`Manuscript.tex` Section 2.5 and Appendix `\label{17}`,
`\label{proof2}`) and the invariant stable manifold `x₂ = 0` at the minor shimmering steady state
`minorShimmeringEquilibrium = (1, 0)` for the planar tri-state IAR model (`\label{4}` /
`\label{16}`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2401.14145»`:

* `isLocallyAsymptoticallyStable_minorShimmeringEquilibrium`,
  `not_isLyapunovStable_minorShimmeringEquilibrium`: local asymptotic stability for `δ < r₂` and
  saddle instability for `r₂ < δ` via the Jacobian `\label{17}` at `(1, 0)`.
* `tendsto_minorShimmeringEquilibrium_on_invariant_line`: convergence to `(1, 0)` along the
  invariant stable manifold `x₂ = 0` for any `r₂, γ, δ : ℝ` when `0 < r₃`.
* `tendsto_minorShimmeringEquilibrium_of_mem_unitSquare`,
  `isGloballyAsymptoticallyStableIn_unitSquare_minorShimmeringEquilibrium`,
  `isLyapunovStableWithin_unitSquare_minorShimmeringEquilibrium`: Proposition 2 establishing
  global attraction on `𝒮 = [0, 1]^2` for `0 ≤ δ ≤ r₂`, global asymptotic stability in `𝒮`
  for `0 ≤ δ < r₂`, and relative-to-`𝒮` Lyapunov stability for `0 ≤ δ ≤ r₂`.

## Source correspondence

- `Manuscript.tex` Section 2.5 (`Proposition 2`, line 308) & Appendix (`\label{17}`,
  `\label{proof2}`, lines 583–607): Jacobian eigenvalues at `(1, 0)`, transcritical stability
  exchange at `r₂ = δ`, convergence along the stable manifold `x₂ = 0`, global attraction on
  `𝒮 = [0, 1]^2` for `0 ≤ δ ≤ r₂`, and relative-to-`𝒮` Lyapunov stability.

## Formalization notes

Proposition 2 explicitly states `0 < r₃`, `0 ≤ δ`, and `0 ≤ γ` (together with `0 < r₂` for
global attraction), proving ambient global asymptotic stability on `unitSquare` for `δ < r₂`
and global attraction plus relative-to-`unitSquare` Lyapunov stability for `δ ≤ r₂` including
the transcritical threshold `r₂ = δ` (see `Papers/arxiv_2401_14145/README.md`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2401_14145

/-! ### Private Auxiliary Lemmas -/

private lemma one_sub_exp_neg_le_self (u : ℝ) : 1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

private lemma one_sub_exp_neg_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ 1 - Real.exp (-u) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

private lemma one_sub_exp_neg_le_one (u : ℝ) : 1 - Real.exp (-u) ≤ 1 := by
  linarith [Real.exp_pos (-u)]

private lemma sub_one_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < u - (1 - Real.exp (-u)) := by
  have hne : -u ≠ 0 := by linarith
  linarith [Real.add_one_lt_exp hne]

private lemma sub_one_sub_exp_neg_monotoneOn :
    MonotoneOn (fun u : ℝ ↦ u - (1 - Real.exp (-u))) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u : ℝ ↦ 1 - Real.exp (-u))
    (convex_Ici 0) (Continuous.continuousOn (by fun_prop)) (fun u _ ↦ ?_) (fun u hu ↦ ?_)
  · have h1 : HasDerivAt (fun s : ℝ ↦ s - (1 - Real.exp (-s))) (1 - Real.exp (-u)) u := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
        simpa using ((hasDerivAt_id' u).neg).exp
      exact ((hasDerivAt_id' u).sub ((hasDerivAt_const u (1 : ℝ)).sub hexp)).congr_deriv (by ring)
    exact h1.hasDerivWithinAt
  · rw [interior_Ici] at hu
    exact one_sub_exp_neg_nonneg hu.le

/-! ### Proposition 2, Saddle Manifold, and Transcritical Dichotomy at `(1, 0)` -/

section MinorShimmeringStability

/-- **Proposition 2 (local asymptotic stability, `Manuscript.tex` Section 2.5 & Appendix)**: when
`0 < r₃` and `δ < r₂`, the linearization matrix `\label{17}` at `(1, 0)` has negative trace and
positive determinant, so `minorShimmeringEquilibrium = (1, 0)` is locally asymptotically
stable. -/
theorem isLocallyAsymptoticallyStable_minorShimmeringEquilibrium {r₂ r₃ γ δ : ℝ}
    (hr₃ : 0 < r₃) (hδr₂ : δ < r₂) :
    ODE.IsLocallyAsymptoticallyStable (iarVectorField r₂ r₃ γ δ) minorShimmeringEquilibrium :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (iarVectorField_minorShimmeringEquilibrium r₂ r₃ γ δ)
    (hasFDerivAt_iarVectorField_minorShimmeringEquilibrium r₂ r₃ γ δ)
    (by rw [iarLinearizationMatrix_trace]; linarith)
    (by rw [iarLinearizationMatrix_det]; nlinarith)

/-- **Transcritical / saddle instability (`Manuscript.tex` Appendix)**: when `0 < r₃` and
`r₂ < δ`, the linearization determinant at `(1, 0)` is strictly negative (`-r₃ * (δ - r₂) < 0`),
so `minorShimmeringEquilibrium = (1, 0)` is not Lyapunov stable. -/
theorem not_isLyapunovStable_minorShimmeringEquilibrium {r₂ r₃ γ δ : ℝ}
    (hr₃ : 0 < r₃) (hr₂δ : r₂ < δ) :
    ¬ ODE.IsLyapunovStable (iarVectorField r₂ r₃ γ δ) minorShimmeringEquilibrium :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (iarVectorField_minorShimmeringEquilibrium r₂ r₃ γ δ)
    ((contDiff_iarVectorField r₂ r₃ γ δ).of_le (by simp)).contDiffAt
    (hasFDerivAt_iarVectorField_minorShimmeringEquilibrium r₂ r₃ γ δ)
    (by rw [iarLinearizationMatrix_det]; nlinarith)

/-- **Stable manifold `x₂ = 0` (`Manuscript.tex` Appendix)**: when `0 < r₃`, any global forward
ODE solution of `iarVectorField r₂ r₃ γ δ` starting on the invariant line `x₀.2 = 0` remains on
`x₂ = 0` for all `t ≥ 0` and converges to `minorShimmeringEquilibrium = (1, 0)` as `t → +∞`, for
arbitrary `r₂, γ, δ : ℝ` (including the saddle regime `r₂ < δ`). -/
theorem tendsto_minorShimmeringEquilibrium_on_invariant_line {r₂ r₃ γ δ : ℝ}
    (hr₃ : 0 < r₃) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (iarVectorField r₂ r₃ γ δ) univ x₀ x)
    (hx₀_snd : x₀.2 = 0) :
    (∀ t ≥ 0, (x t).2 = 0) ∧ Tendsto x atTop (𝓝 minorShimmeringEquilibrium) := by
  let y : ℝ → ℝ × ℝ := fun t ↦ (1 + (x₀.1 - 1) * Real.exp (-r₃ * t), 0)
  have hy : ODE.IsGlobalForwardODESol (iarVectorField r₂ r₃ γ δ) univ x₀ y := by
    refine ⟨Prod.ext (by simp [y]) hx₀_snd.symm, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r₃ * s)) (-r₃ * Real.exp (-r₃ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-r₃)).exp
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + (x₀.1 - 1) * Real.exp (-r₃ * s))
        (-r₃ * ((x₀.1 - 1) * Real.exp (-r₃ * t))) t := by
      simpa only [mul_assoc, mul_left_comm] using
        (hexp.const_mul (x₀.1 - 1)).const_add (1 : ℝ)
    have hd : HasDerivAt y (iarVectorField r₂ r₃ γ δ (y t)) t := by
      refine (hd1.prodMk (hasDerivAt_const t (0 : ℝ))).congr_deriv ?_
      ext <;> simp [y]
    exact hd.hasDerivWithinAt
  have hxy : EqOn x y (Ici 0) :=
    ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_iarVectorField r₂ r₃ γ δ) hx hy
  refine ⟨fun t ht ↦ by simp [hxy ht, y], ?_⟩
  have hy1_lim : Tendsto (fun t : ℝ ↦ 1 + (x₀.1 - 1) * Real.exp (-r₃ * t)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun t : ℝ ↦ -r₃ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr₃)
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsub))
  have hy_lim : Tendsto y atTop (𝓝 minorShimmeringEquilibrium) := by
    rw [minorShimmeringEquilibrium_def]
    exact hy1_lim.prodMk_nhds tendsto_const_nhds
  exact hy_lim.congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hxy ht).symm)

/-- **Proposition 2 (global attraction on `𝒮 = [0, 1]^2`, `Manuscript.tex` Section 2.5,
`\label{proof2}`)**: when `0 < r₂`, `0 ≤ δ`, `δ ≤ r₂`, `0 < r₃`, and `0 ≤ γ`, every global
forward ODE solution of `iarVectorField r₂ r₃ γ δ` starting in `unitSquare` converges to
`minorShimmeringEquilibrium = (1, 0)` as `t → +∞`. -/
theorem tendsto_minorShimmeringEquilibrium_of_mem_unitSquare {r₂ r₃ γ δ : ℝ}
    (hr₂ : 0 < r₂) (hδ0 : 0 ≤ δ) (hδr₂ : δ ≤ r₂) (hr₃ : 0 < r₃) (hγ : 0 ≤ γ)
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (iarVectorField r₂ r₃ γ δ) univ x₀ x)
    (hx₀ : x₀ ∈ unitSquare) :
    Tendsto x atTop (𝓝 minorShimmeringEquilibrium) := by
  have hexp_le : 1 - Real.exp (-δ) ≤ r₂ := (one_sub_exp_neg_le_self δ).trans hδr₂
  have hx_sq : ∀ t ≥ 0, x t ∈ unitSquare := fun t ht ↦
    mem_unitSquare_of_isLocalForwardODESol hr₃.le hγ hδ0 hexp_le (hx.restrict_Icc ht) hx₀ t
      ⟨ht, le_rfl⟩
  have hy2_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 0) := by
    rcases hδ0.eq_or_lt with rfl | hδ
    · refine ODE.tendsto_zero_of_hasDerivWithinAt_mul_neg (neg_lt_zero.mpr hr₂) fun t ht ↦ ?_
      have hd0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hx.hasDerivWithinAt ht)
      refine hd0.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_snd']
      rw [iarVectorField_snd]
      simp
    · let g : ℝ → ℝ := fun u ↦ u - (1 - Real.exp (-u))
      have hy2_d : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ (x s).2)
          (-r₂ * (x t).2 + (x t).1 * (1 - Real.exp (-δ * (x t).2))) (Ici 0) t := fun t ht ↦ by
        have hd0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hx.hasDerivWithinAt ht)
        refine hd0.congr_deriv ?_
        simp only [ContinuousLinearMap.coe_snd']
        rw [iarVectorField_snd]
      have hy2_le_g : ∀ t ≥ 0,
          -r₂ * (x t).2 + (x t).1 * (1 - Real.exp (-δ * (x t).2)) ≤ -g (δ * (x t).2) := by
        intro t ht
        have hsq := mem_unitSquare_iff.mp (hx_sq t ht)
        have h1 : 0 ≤ 1 - Real.exp (-δ * (x t).2) := by
          rw [neg_mul]
          exact one_sub_exp_neg_nonneg (mul_nonneg hδ.le hsq.2.1)
        have hmul : (x t).1 * (1 - Real.exp (-δ * (x t).2)) ≤ 1 - Real.exp (-δ * (x t).2) := by
          nlinarith [hsq.1.2]
        have hr2m : δ * (x t).2 ≤ r₂ * (x t).2 := mul_le_mul_of_nonneg_right hδr₂ hsq.2.1
        have hE : Real.exp (-(δ * (x t).2)) = Real.exp (-δ * (x t).2) := by rw [neg_mul]
        dsimp [g]
        rw [hE]
        linarith
      have hy2_anti : AntitoneOn (fun t ↦ (x t).2) (Ici 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun t ↦ -r₂ * (x t).2 + (x t).1 * (1 - Real.exp (-δ * (x t).2)))
          (convex_Ici 0) (continuous_snd.comp_continuousOn hx.continuousOn)
          (fun t ht ↦ (hy2_d t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
        have ht0 : 0 ≤ t := interior_subset ht
        have hg0 : 0 ≤ g (δ * (x t).2) := by
          dsimp [g]
          linarith [one_sub_exp_neg_le_self (δ * (x t).2)]
        linarith [hy2_le_g t ht0]
      have hy2_bdd : BddBelow ((fun t ↦ (x t).2) '' Ici 0) :=
        ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (mem_unitSquare_iff.mp (hx_sq t ht)).2.1⟩
      let L : ℝ := ⨅ t : Ici (0 : ℝ), (x t.1).2
      have hy2_lim_L : Tendsto (fun t ↦ (x t).2) atTop (𝓝 L) :=
        TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hy2_anti hy2_bdd
      have hL_nonneg : 0 ≤ L :=
        le_ciInf fun t ↦ (mem_unitSquare_iff.mp (hx_sq t.1 t.2)).2.1
      have hL_le : ∀ t ≥ 0, L ≤ (x t).2 := fun t ht ↦ by
        have hbdd_sub : BddBelow (range fun s : Ici (0 : ℝ) ↦ (x s.1).2) :=
          ⟨0, by rintro _ ⟨s, rfl⟩; exact (mem_unitSquare_iff.mp (hx_sq s.1 s.2)).2.1⟩
        exact ciInf_le hbdd_sub ⟨t, ht⟩
      have hL_zero : L = 0 := by
        by_contra hne
        have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
        let c : ℝ := g (δ * L)
        have hc : 0 < c := sub_one_sub_exp_neg_pos (mul_pos hδ hL_pos)
        have hlin_anti : AntitoneOn (fun t ↦ (x t).2 + c * t) (Ici 0) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos
            (f' := fun t ↦ (-r₂ * (x t).2 + (x t).1 * (1 - Real.exp (-δ * (x t).2))) + c)
            (convex_Ici 0)
            ((continuous_snd.comp_continuousOn hx.continuousOn).add
              (Continuous.continuousOn (by fun_prop)))
            (fun t ht ↦ ?_) (fun t ht ↦ ?_)
          · have hd_lin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
              simpa using (hasDerivAt_id' t).const_mul c
            exact ((hy2_d t (interior_subset ht)).mono interior_subset).add
              hd_lin.hasDerivWithinAt
          · have ht0 : 0 ≤ t := interior_subset ht
            have hg_mono : c ≤ g (δ * (x t).2) :=
              sub_one_sub_exp_neg_monotoneOn (mul_nonneg hδ.le hL_nonneg)
                (mul_nonneg hδ.le (hL_nonneg.trans (hL_le t ht0)))
                (mul_le_mul_of_nonneg_left (hL_le t ht0) hδ.le)
            linarith [hy2_le_g t ht0]
        have hx0_nn : 0 ≤ (x 0).2 := (mem_unitSquare_iff.mp (hx_sq 0 le_rfl)).2.1
        have hcontra := hlin_anti le_rfl (show 0 ≤ ((x 0).2 + 1) / c by positivity)
          (show (0 : ℝ) ≤ ((x 0).2 + 1) / c by positivity)
        dsimp only at hcontra
        rw [mul_zero, add_zero, mul_div_cancel₀ _ hc.ne'] at hcontra
        linarith [(mem_unitSquare_iff.mp (hx_sq (((x 0).2 + 1) / c) (by positivity))).2.1]
      exact hL_zero ▸ hy2_lim_L
  let R : ℝ → ℝ := fun t ↦
    -(x t).1 * (x t).2 * (1 - Real.exp (-γ * (x t).2)) - r₃ * (x t).2 -
      (x t).1 * (1 - Real.exp (-δ * (x t).2))
  have hexpγ_lim : Tendsto (fun t ↦ 1 - Real.exp (-γ * (x t).2)) atTop (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ 1 - Real.exp (-γ * u)) := by fun_prop
    simpa [Function.comp_def, neg_mul] using (hc.tendsto 0).comp hy2_lim
  have hexpδ_lim : Tendsto (fun t ↦ 1 - Real.exp (-δ * (x t).2)) atTop (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ 1 - Real.exp (-δ * u)) := by fun_prop
    simpa [Function.comp_def, neg_mul] using (hc.tendsto 0).comp hy2_lim
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun t ↦ (x t).2 * (1 - Real.exp (-γ * (x t).2)) + r₃ * (x t).2 +
        (1 - Real.exp (-δ * (x t).2))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hsq := mem_unitSquare_iff.mp (hx_sq t ht)
      have hg0 : 0 ≤ 1 - Real.exp (-γ * (x t).2) := by
        rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hγ hsq.2.1)
      have hd0 : 0 ≤ 1 - Real.exp (-δ * (x t).2) := by
        rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hδ0 hsq.2.1)
      have hterm_g0 : 0 ≤ (x t).1 * (x t).2 * (1 - Real.exp (-γ * (x t).2)) :=
        mul_nonneg (mul_nonneg hsq.1.1 hsq.2.1) hg0
      have hterm_g1 : (x t).1 * (x t).2 * (1 - Real.exp (-γ * (x t).2)) ≤
          (x t).2 * (1 - Real.exp (-γ * (x t).2)) := by
        nlinarith [hsq.1.2, mul_nonneg hsq.2.1 hg0]
      have hterm_d0 : 0 ≤ (x t).1 * (1 - Real.exp (-δ * (x t).2)) :=
        mul_nonneg hsq.1.1 hd0
      have hterm_d1 : (x t).1 * (1 - Real.exp (-δ * (x t).2)) ≤
          1 - Real.exp (-δ * (x t).2) := by
        nlinarith [hsq.1.2, hd0]
      have hterm_r0 : 0 ≤ r₃ * (x t).2 := mul_nonneg hr₃.le hsq.2.1
      rw [Real.norm_eq_abs, abs_le]
      dsimp [R]
      refine ⟨by linarith, by linarith⟩
    · simpa using
        ((hy2_lim.mul hexpγ_lim).add (tendsto_const_nhds.mul hy2_lim)).add hexpδ_lim
  let V : ℝ → ℝ := fun t ↦ ((x t).1 - 1) ^ 2
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := min (ε / 2) 1
    have hη_pos : 0 < η := lt_min (half_pos hε) zero_lt_one
    have hη_sq : η ^ 2 ≤ ε / 2 := by
      have h1 : η ≤ ε / 2 := min_le_left _ _
      have h2 : η ≤ 1 := min_le_right _ _
      nlinarith
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hR_lim (r₃ * η) (mul_pos hr₃ hη_pos)
    let T : ℝ := max T₀ 0
    have hT : 0 ≤ T := le_max_right _ _
    have hV_cont : ContinuousOn V (Ici T) :=
      (((continuous_fst.comp_continuousOn hx.continuousOn).sub continuousOn_const).pow 2).mono
        (Ici_subset_Ici.mpr hT)
    have hV_d : ∀ t ∈ Ici T,
        HasDerivWithinAt V (2 * ((x t).1 - 1) * (-r₃ * ((x t).1 - 1) + R t)) (Ici t) t := by
      intro t ht
      have hd1 :
          HasDerivWithinAt (fun s ↦ (x s).1 - 1) (-r₃ * ((x t).1 - 1) + R t) (Ici t) t := by
        refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hx.hasDerivWithinAt_Ici (hT.trans ht))).sub_const 1).congr_deriv ?_
        simp only [ContinuousLinearMap.coe_fst']
        rw [iarVectorField_fst]
        dsimp [R]
        ring
      exact (by simpa only [sq] using (hd1.fun_mul hd1).congr_deriv (by ring) :
        HasDerivWithinAt (fun s ↦ ((x s).1 - 1) ^ 2)
          (2 * ((x t).1 - 1) * (-r₃ * ((x t).1 - 1) + R t)) (Ici t) t)
    have hV_le : ∀ t ∈ Ici T,
        2 * ((x t).1 - 1) * (-r₃ * ((x t).1 - 1) + R t) ≤ -r₃ * V t + r₃ * η ^ 2 := by
      intro t ht
      have hRt : |R t| < r₃ * η := by
        simpa [Real.dist_eq] using hT₀ t ((le_max_left T₀ 0).trans ht)
      have h1 := (abs_le.mp hRt.le).1
      have h2 := (abs_le.mp hRt.le).2
      dsimp [V]
      nlinarith [sq_nonneg (((x t).1 - 1) - η), sq_nonneg (((x t).1 - 1) + η), hr₃]
    have hrem_lim : Tendsto (fun t : ℝ ↦ V T * Real.exp (-r₃ * (t - T))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ -r₃ * (t - T)) atTop atBot :=
        (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.mpr hr₃)
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsub)
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hrem_lim (ε / 2) (half_pos hε)
    refine ⟨max T T₁, fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
    have hgron := ODE.le_affine_exp_of_hasDerivWithinAt_le hr₃ hV_cont hV_d hV_le htT
    have hfrac : (r₃ * η ^ 2) / r₃ * (1 - Real.exp (-r₃ * (t - T))) ≤ η ^ 2 := by
      rw [mul_div_cancel_left₀ _ hr₃.ne']
      nlinarith [Real.exp_pos (-r₃ * (t - T)), sq_nonneg η]
    have hvt_nonneg : 0 ≤ V t := sq_nonneg _
    have hvt_lt : V t < ε := by
      have hrem_bd : V T * Real.exp (-r₃ * (t - T)) < ε / 2 := by
        have hdist := hT₁ t htT₁
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans_lt hdist
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hvt_nonneg]
    exact hvt_lt
  have hy1_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (V t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hV_lim
    dsimp only [V] at hsqrt
    have hsub0 : Tendsto (fun t ↦ (x t).1 - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsqrt
    simpa using hsub0.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [minorShimmeringEquilibrium_def]
  exact hy1_lim.prodMk_nhds hy2_lim

/-- **Proposition 2 (global asymptotic stability in `𝒮 = [0, 1]^2`)**: for `0 ≤ δ`, `δ < r₂`,
`0 < r₃`, and `0 ≤ γ`, the minor shimmering equilibrium `(1, 0)` is globally asymptotically
stable in `unitSquare`. -/
theorem isGloballyAsymptoticallyStableIn_unitSquare_minorShimmeringEquilibrium
    {r₂ r₃ γ δ : ℝ} (hδ0 : 0 ≤ δ) (hδr₂ : δ < r₂) (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) :
    ODE.IsGloballyAsymptoticallyStableIn
      (iarVectorField r₂ r₃ γ δ) unitSquare minorShimmeringEquilibrium :=
  ⟨minorShimmeringEquilibrium_mem_unitSquare,
    (isLocallyAsymptoticallyStable_minorShimmeringEquilibrium hr₃ hδr₂).isLyapunovStable,
    fun _ hx hx0 ↦
      tendsto_minorShimmeringEquilibrium_of_mem_unitSquare (lt_of_le_of_lt hδ0 hδr₂) hδ0 hδr₂.le
        hr₃ hγ hx hx0⟩

/-- Relative to the invariant unit square `𝒮 = [0, 1]^2`, the minor shimmering equilibrium
`(1, 0)` is Lyapunov stable for all `0 ≤ δ`, `δ ≤ r₂`, `0 < r₃`, and `0 ≤ γ` (including at the
transcritical bifurcation threshold `r₂ = δ`). -/
theorem isLyapunovStableWithin_unitSquare_minorShimmeringEquilibrium {r₂ r₃ γ δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδr₂ : δ ≤ r₂) (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) :
    ∀ ε > 0, ∃ η > 0, ∀ T ≥ 0, ∀ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (iarVectorField r₂ r₃ γ δ) unitSquare (x 0) T x →
      ‖x 0 - minorShimmeringEquilibrium‖ < η →
      ∀ t ∈ Icc 0 T, ‖x t - minorShimmeringEquilibrium‖ < ε := by
  intro ε hε
  let ε₁ : ℝ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε zero_lt_one
  let C : ℝ := 1 + r₃ + δ
  have hC : 0 < C := by dsimp [C]; positivity
  let η : ℝ := min (ε₁ / 2) (r₃ * ε₁ / (2 * C))
  have hη : 0 < η := lt_min (half_pos hε₁) (by positivity)
  refine ⟨η, hη, fun T hT x hx hinit t ht ↦ ?_⟩
  have hinit1 : |(x 0).1 - 1| < η := by
    rw [minorShimmeringEquilibrium_def] at hinit
    simpa [Real.norm_eq_abs] using (le_max_left |(x 0).1 - 1| |(x 0).2 - 0|).trans_lt hinit
  have hinit2 : |(x 0).2| < η := by
    rw [minorShimmeringEquilibrium_def] at hinit
    simpa [Real.norm_eq_abs] using (le_max_right |(x 0).1 - 1| |(x 0).2 - 0|).trans_lt hinit
  have hx0_sq := mem_unitSquare_iff.mp (hx.mem_domain ⟨le_rfl, hT⟩)
  have hy2_anti : AntitoneOn (fun s ↦ (x s).2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ (iarVectorField r₂ r₃ γ δ (x s)).2) (convex_Icc 0 T)
      (continuous_snd.comp_continuousOn hx.continuousOn) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hx.hasDerivAt hs)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hsq := mem_unitSquare_iff.mp (hx.mem_domain (Ioo_subset_Icc_self hs))
      rw [iarVectorField_snd]
      have h1 : 0 ≤ 1 - Real.exp (-δ * (x s).2) := by
        rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hδ0 hsq.2.1)
      have h2 : 1 - Real.exp (-δ * (x s).2) ≤ δ * (x s).2 := by
        rw [neg_mul]; exact one_sub_exp_neg_le_self (δ * (x s).2)
      nlinarith [hsq.1.2, hsq.2.1]
  have hy2_le : ∀ s ∈ Icc 0 T, (x s).2 ≤ (x 0).2 := fun s hs ↦
    hy2_anti ⟨le_rfl, hT⟩ hs hs.1
  let R : ℝ → ℝ := fun s ↦
    -(x s).1 * (x s).2 * (1 - Real.exp (-γ * (x s).2)) - r₃ * (x s).2 -
      (x s).1 * (1 - Real.exp (-δ * (x s).2))
  have hR_bd : ∀ s ∈ Icc 0 T, |R s| ≤ C * (x 0).2 := by
    intro s hs
    have hsq := mem_unitSquare_iff.mp (hx.mem_domain hs)
    have hg0 : 0 ≤ 1 - Real.exp (-γ * (x s).2) := by
      rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hγ hsq.2.1)
    have hg1 : 1 - Real.exp (-γ * (x s).2) ≤ 1 := by
      rw [neg_mul]; exact one_sub_exp_neg_le_one (γ * (x s).2)
    have hd0 : 0 ≤ 1 - Real.exp (-δ * (x s).2) := by
      rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hδ0 hsq.2.1)
    have hd_le : 1 - Real.exp (-δ * (x s).2) ≤ δ * (x s).2 := by
      rw [neg_mul]; exact one_sub_exp_neg_le_self (δ * (x s).2)
    have hs2_le := hy2_le s hs
    have hterm_g : (x s).1 * (x s).2 * (1 - Real.exp (-γ * (x s).2)) ≤ (x 0).2 := by
      have hprod1 : (x s).1 * (x s).2 ≤ (x s).2 := by nlinarith [hsq.1.2, hsq.2.1]
      have hprod2 : (x s).1 * (x s).2 * (1 - Real.exp (-γ * (x s).2)) ≤ (x s).1 * (x s).2 := by
        nlinarith [mul_nonneg hsq.1.1 hsq.2.1]
      linarith
    have hterm_g0 : 0 ≤ (x s).1 * (x s).2 * (1 - Real.exp (-γ * (x s).2)) :=
      mul_nonneg (mul_nonneg hsq.1.1 hsq.2.1) hg0
    have hterm_d : (x s).1 * (1 - Real.exp (-δ * (x s).2)) ≤ δ * (x 0).2 := by
      have h1 : (x s).1 * (1 - Real.exp (-δ * (x s).2)) ≤ 1 - Real.exp (-δ * (x s).2) := by
        nlinarith [hsq.1.2]
      have h2 : δ * (x s).2 ≤ δ * (x 0).2 := mul_le_mul_of_nonneg_left hs2_le hδ0
      linarith
    have hterm_d0 : 0 ≤ (x s).1 * (1 - Real.exp (-δ * (x s).2)) :=
      mul_nonneg hsq.1.1 hd0
    have hterm_r : r₃ * (x s).2 ≤ r₃ * (x 0).2 := mul_le_mul_of_nonneg_left hs2_le hr₃.le
    have hterm_r0 : 0 ≤ r₃ * (x s).2 := mul_nonneg hr₃.le hsq.2.1
    rw [abs_le]
    dsimp [R, C]
    refine ⟨by linarith, by linarith⟩
  let V : ℝ → ℝ := fun s ↦ ((x s).1 - 1) ^ 2
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    ((continuous_fst.comp_continuousOn hx.continuousOn).sub continuousOn_const).pow 2
  have hV_bound : V t ≤ V 0 + (C * (x 0).2 / r₃) ^ 2 := by
    have hIco : ∀ s ∈ Ico 0 T, V s ≤ V 0 + (C * (x 0).2 / r₃) ^ 2 := by
      intro s hs
      have hV_d : ∀ u ∈ Ico 0 T,
          HasDerivWithinAt V (2 * ((x u).1 - 1) * (-r₃ * ((x u).1 - 1) + R u)) (Ici u) u := by
        intro u hu
        have hd1 : HasDerivWithinAt (fun r ↦ (x r).1 - 1)
            (-r₃ * ((x u).1 - 1) + R u) (Ici u) u := by
          refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
            (hx.hasDerivWithinAt_Ici hu)).sub_const 1).congr_deriv ?_
          simp only [ContinuousLinearMap.coe_fst']
          rw [iarVectorField_fst]
          dsimp [R]
          ring
        exact (by simpa only [sq] using (hd1.fun_mul hd1).congr_deriv (by ring) :
          HasDerivWithinAt (fun r ↦ ((x r).1 - 1) ^ 2)
            (2 * ((x u).1 - 1) * (-r₃ * ((x u).1 - 1) + R u)) (Ici u) u)
      have hV_le : ∀ u ∈ Ico 0 T,
          2 * ((x u).1 - 1) * (-r₃ * ((x u).1 - 1) + R u) ≤
            -r₃ * V u + (C * (x 0).2) ^ 2 / r₃ := by
        intro u hu
        have hRu := abs_le.mp (hR_bd u (Ico_subset_Icc_self hu))
        have hsq_ineq : 2 * ((x u).1 - 1) * R u ≤
            r₃ * ((x u).1 - 1) ^ 2 + (C * (x 0).2) ^ 2 / r₃ := by
          have h1 : 0 ≤ (r₃ * ((x u).1 - 1) - R u) ^ 2 := sq_nonneg _
          have h2 : (R u) ^ 2 ≤ (C * (x 0).2) ^ 2 := by nlinarith [hRu.1, hRu.2, hC, hx0_sq.2.1]
          have h3 : (C * (x 0).2) ^ 2 / r₃ * r₃ = (C * (x 0).2) ^ 2 := div_mul_cancel₀ _ hr₃.ne'
          nlinarith
        dsimp [V]
        linarith
      have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hr₃
        (hV_cont.mono Ico_subset_Icc_self) hV_d hV_le hs
      have h1 : V 0 * Real.exp (-r₃ * s) ≤ V 0 :=
        mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
      have h2 : ((C * (x 0).2) ^ 2 / r₃) / r₃ * (1 - Real.exp (-r₃ * s)) ≤
          (C * (x 0).2 / r₃) ^ 2 := by
        have heq : ((C * (x 0).2) ^ 2 / r₃) / r₃ = (C * (x 0).2 / r₃) ^ 2 := by
          field_simp [hr₃.ne']
        rw [heq]
        nlinarith [Real.exp_pos (-r₃ * s), sq_nonneg (C * (x 0).2 / r₃)]
      linarith
    rcases ht.2.lt_or_eq with hlt | heq
    · exact hIco t ⟨ht.1, hlt⟩
    · rw [heq]
      rcases hT.eq_or_lt with hT0 | hT_pos
      · rw [← hT0]
        nlinarith [sq_nonneg (C * (x 0).2 / r₃)]
      · have hcont' : ContinuousWithinAt V (Ioo 0 T) T :=
          (hV_cont T ⟨hT_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
        have hne' : (𝓝[Ioo 0 T] T).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hT_pos]
          infer_instance
        exact le_of_tendsto hcont'
          (eventually_nhdsWithin_of_forall fun s hs ↦ hIco s (Ioo_subset_Ico_self hs))
  have hx2_lt : |(x t).2| < ε₁ := by
    have hsq := mem_unitSquare_iff.mp (hx.mem_domain ht)
    rw [abs_of_nonneg hsq.2.1]
    have h2 := hy2_le t ht
    rw [abs_of_nonneg hx0_sq.2.1] at hinit2
    linarith [min_le_left (ε₁ / 2) (r₃ * ε₁ / (2 * C)), half_lt_self hε₁]
  have hx1_lt : |(x t).1 - 1| < ε₁ := by
    refine lt_of_pow_lt_pow_left₀ 2 hε₁.le ?_
    rw [sq_abs]
    have h01 : |(x 0).1 - 1| < ε₁ / 2 := hinit1.trans_le (min_le_left _ _)
    have h02 : (x 0).2 < r₃ * ε₁ / (2 * C) := by
      rw [abs_of_nonneg hx0_sq.2.1] at hinit2
      exact hinit2.trans_le (min_le_right _ _)
    have hq1 : V 0 < (ε₁ / 2) ^ 2 := by
      dsimp [V]
      rw [← sq_abs]
      exact pow_lt_pow_left₀ h01 (abs_nonneg _) two_ne_zero
    have hq2 : (C * (x 0).2 / r₃) ^ 2 < (ε₁ / 2) ^ 2 := by
      have hpos : 0 ≤ C * (x 0).2 / r₃ :=
        div_nonneg (mul_nonneg hC.le hx0_sq.2.1) hr₃.le
      have hlt : C * (x 0).2 / r₃ < ε₁ / 2 := by
        rw [div_lt_iff₀ hr₃]
        have hmul : C * (x 0).2 < C * (r₃ * ε₁ / (2 * C)) := mul_lt_mul_of_pos_left h02 hC
        have hcancel : C * (r₃ * ε₁ / (2 * C)) = ε₁ / 2 * r₃ := by field_simp [hC.ne']
        linarith
      exact pow_lt_pow_left₀ hlt hpos two_ne_zero
    change V t < ε₁ ^ 2
    nlinarith
  rw [minorShimmeringEquilibrium_def]
  change max |(x t).1 - 1| |(x t).2 - 0| < ε
  rw [sub_zero]
  exact (max_lt hx1_lt hx2_lt).trans_le (min_le_left ε 1)

end MinorShimmeringStability

end Papers.arxiv_2401_14145
