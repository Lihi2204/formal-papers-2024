module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.BondiGeodesicBounds
import Papers.arxiv_2404_19493.BondiGeodesicClamped
public import Papers.arxiv_2404_19493.RadialAxisAnalysis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Step Radial Timelike Geodesic Evolution with Minimum Bounce Spacing

Establishes shift invariance for `IsBondiGeodesicOn`, axis limit convergence for
`bondiQuadraticForm` and the `geoK` Lyapunov quantity, velocity bounds on the radial axis state
invariant `ValidAxisState`, and the single-step extension `radial_timelike_axis_step` with uniform
minimum bounce spacing `Δ_min < Δ` across `r = 0`, inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `isBondiGeodesicOn_shift_add`, `isBondiGeodesicOn_shift_sub`
- `ValidAxisState`, `validAxisState_iff`
- `radial_timelike_axis_step`

## Source correspondence

Supports Section 1 (`\eqref{me}`) and Section 3 (lines 856–861, future causal geodesic
completeness in Theorem `\ref{M}`) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`).
All results hold under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix NNReal

/-! ### Shift helpers, continuity limits, and valid axis-crossing state invariants -/

private lemma clampBondiVel_eq_self {V_max : ℝ} {v : Fin 4 → ℝ}
    (h0 : |v 0| < V_max) (h1 : |v 1| < V_max) (h2 : v 2 = 0) (h3 : v 3 = 0) :
    clampBondiVel V_max 0 v = v := by
  rw [clampBondiVel_def]
  ext i
  fin_cases i
  · change clampCoord (-V_max) V_max (v 0) = v 0
    rw [clampCoord_def, min_eq_right (abs_lt.mp h0).2.le, max_eq_right (abs_lt.mp h0).1.le]
  · change clampCoord (-V_max) V_max (v 1) = v 1
    rw [clampCoord_def, min_eq_right (abs_lt.mp h1).2.le, max_eq_right (abs_lt.mp h1).1.le]
  · change (if (0 : Fin 3) = 0 then 0 else clampCoord (-V_max) V_max (v 2)) = v 2
    rw [h2]; simp only [↓reduceIte]
  · change (if (0 : Fin 3) = 2 then clampCoord (-V_max) V_max (v 3) else 0) = v 3
    rw [h3]; simp only [Fin.reduceEq, ↓reduceIte]

private lemma hasDerivAt_shift_add {α : ℝ → Fin 4 → ℝ} {a s : ℝ} {v : Fin 4 → ℝ}
    (h : HasDerivAt α v (a + s)) : HasDerivAt (fun t ↦ α (a + t)) v s := by
  have hadd : HasDerivAt (fun t : ℝ ↦ a + t) 1 s := (hasDerivAt_id s).const_add a
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  simpa [Function.comp_def, mul_one] using ((hasDerivAt_pi.mp h) i).comp s hadd

private lemma hasDerivAt_shift_sub {α : ℝ → Fin 4 → ℝ} {a s : ℝ} {v : Fin 4 → ℝ}
    (h : HasDerivAt α v (s - a)) : HasDerivAt (fun t ↦ α (t - a)) v s := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 s := (hasDerivAt_id s).sub_const a
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  simpa [Function.comp_def, mul_one] using ((hasDerivAt_pi.mp h) i).comp s hsub

/-- Left-translation invariance `(fun t ↦ α (a + t))` of `IsBondiGeodesicOn`. -/
theorem isBondiGeodesicOn_shift_add {g q : ℝ → ℝ → ℝ} {α : ℝ → Fin 4 → ℝ}
    {a : ℝ} {U J : Set ℝ} (hU : IsOpen U) (hsub : (fun t ↦ a + t) '' J ⊆ U)
    (hα : IsBondiGeodesicOn g q α U) :
    IsBondiGeodesicOn g q (fun t ↦ α (a + t)) J ∧
      ∀ t ∈ J, deriv (fun s ↦ α (a + s)) t = deriv α (a + t) := by
  obtain ⟨hr_ne, hpole, hdiff, hgeo⟩ := (isBondiGeodesicOn_iff g q α U).mp hα
  have hdeq : ∀ t, a + t ∈ U → HasDerivAt (fun s ↦ α (a + s)) (deriv α (a + t)) t :=
    fun t ht ↦ hasDerivAt_shift_add (hdiff _ ht).1.hasDerivAt
  have hEv : ∀ t ∈ J, deriv (fun s ↦ α (a + s)) =ᶠ[𝓝 t] fun s ↦ deriv α (a + s) :=
    fun t ht ↦ by
      have hnh : (fun s ↦ a + s) ⁻¹' U ∈ 𝓝 t :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (hU.mem_nhds (hsub ⟨t, ht, rfl⟩))
      filter_upwards [hnh] with s hs
      exact (hdeq s hs).deriv
  have hd2 : ∀ t ∈ J,
      HasDerivAt (fun s ↦ deriv α (a + s)) (deriv (deriv α) (a + t)) t :=
    fun t ht ↦ hasDerivAt_shift_add (hdiff _ (hsub ⟨t, ht, rfl⟩)).2.hasDerivAt
  refine ⟨(isBondiGeodesicOn_iff g q _ J).mpr ⟨fun t ht ↦ hr_ne _ (hsub ⟨t, ht, rfl⟩),
    fun t ht hsin ↦ ?_, fun t ht ↦ ?_, fun t ht lam ↦ ?_⟩,
    fun t ht ↦ (hdeq t (hsub ⟨t, ht, rfl⟩)).deriv⟩
  · rw [(hdeq t (hsub ⟨t, ht, rfl⟩)).deriv]; exact hpole _ (hsub ⟨t, ht, rfl⟩) hsin
  · exact ⟨(hdeq t (hsub ⟨t, ht, rfl⟩)).differentiableAt,
      ((hd2 t ht).congr_of_eventuallyEq (hEv t ht)).differentiableAt⟩
  · rw [((hd2 t ht).congr_of_eventuallyEq (hEv t ht)).deriv,
      (hdeq t (hsub ⟨t, ht, rfl⟩)).deriv]
    exact hgeo _ (hsub ⟨t, ht, rfl⟩) lam

/-- Right-translation invariance `(fun s ↦ α (s - a))` of `IsBondiGeodesicOn`. -/
theorem isBondiGeodesicOn_shift_sub {g q : ℝ → ℝ → ℝ} {α : ℝ → Fin 4 → ℝ}
    {a : ℝ} {U J : Set ℝ} (hU : IsOpen U) (hsub : (fun s ↦ s - a) '' J ⊆ U)
    (hα : IsBondiGeodesicOn g q α U) :
    IsBondiGeodesicOn g q (fun s ↦ α (s - a)) J ∧
      ∀ s ∈ J, deriv (fun t ↦ α (t - a)) s = deriv α (s - a) := by
  obtain ⟨hr_ne, hpole, hdiff, hgeo⟩ := (isBondiGeodesicOn_iff g q α U).mp hα
  have hdeq : ∀ s, s - a ∈ U → HasDerivAt (fun t ↦ α (t - a)) (deriv α (s - a)) s :=
    fun s hs ↦ hasDerivAt_shift_sub (hdiff _ hs).1.hasDerivAt
  have hEv : ∀ s ∈ J, deriv (fun t ↦ α (t - a)) =ᶠ[𝓝 s] fun t ↦ deriv α (t - a) :=
    fun s hs ↦ by
      have hnh : (fun t ↦ t - a) ⁻¹' U ∈ 𝓝 s :=
        (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (hU.mem_nhds (hsub ⟨s, hs, rfl⟩))
      filter_upwards [hnh] with t ht
      exact (hdeq t ht).deriv
  have hd2 : ∀ s ∈ J,
      HasDerivAt (fun t ↦ deriv α (t - a)) (deriv (deriv α) (s - a)) s :=
    fun s hs ↦ hasDerivAt_shift_sub (hdiff _ (hsub ⟨s, hs, rfl⟩)).2.hasDerivAt
  refine ⟨(isBondiGeodesicOn_iff g q _ J).mpr ⟨fun s hs ↦ hr_ne _ (hsub ⟨s, hs, rfl⟩),
    fun s hs hsin ↦ ?_, fun s hs ↦ ?_, fun s hs lam ↦ ?_⟩,
    fun s hs ↦ (hdeq s (hsub ⟨s, hs, rfl⟩)).deriv⟩
  · rw [(hdeq s (hsub ⟨s, hs, rfl⟩)).deriv]; exact hpole _ (hsub ⟨s, hs, rfl⟩) hsin
  · exact ⟨(hdeq s (hsub ⟨s, hs, rfl⟩)).differentiableAt,
      ((hd2 s hs).congr_of_eventuallyEq (hEv s hs)).differentiableAt⟩
  · rw [((hd2 s hs).congr_of_eventuallyEq (hEv s hs)).deriv,
      (hdeq s (hsub ⟨s, hs, rfl⟩)).deriv]
    exact hgeo _ (hsub ⟨s, hs, rfl⟩) lam

private lemma tendsto_bondiQuad_and_geoK_axis {ε : ℝ} {h : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry (metricG h)) (Ici 0 ×ˢ Ici 0))
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry (metricQ h)) (Ici 0 ×ˢ Ici 0))
    {l : Filter ℝ} {α V : ℝ → Fin 4 → ℝ} {u₀ θ₀ ψ₀ : ℝ} {v₀ : Fin 4 → ℝ}
    (hu₀ : 0 ≤ u₀)
    (hα_lim : Tendsto α l (𝓝 ![u₀, 0, θ₀, ψ₀]))
    (hV_lim : Tendsto V l (𝓝 v₀))
    (hur_mem : ∀ᶠ s in l, (α s 0, α s 1) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :
    Tendsto (fun s ↦ bondiQuadraticForm (metricG h) (metricQ h) (α s) (V s)) l
        (𝓝 (bondiQuadraticForm (metricG h) (metricQ h) ![u₀, 0, θ₀, ψ₀] v₀)) ∧
      Tendsto (fun s ↦ metricG h (α s 0) (α s 1) *
          (metricQ h (α s 0) (α s 1) * V s 0 + V s 1) *
          Real.exp ((geoCK ε h / (2 * ε)) * (1 + α s 0) ^ (-(2 * ε)))) l
        (𝓝 (metricG h u₀ 0 * (metricQ h u₀ 0 * v₀ 0 + v₀ 1) *
          Real.exp ((geoCK ε h / (2 * ε)) * (1 + u₀) ^ (-(2 * ε))))) := by
  have ca0 : Tendsto (fun s ↦ α s 0) l (𝓝 u₀) := by
    simpa [Function.comp_def] using (continuous_apply 0).continuousAt.tendsto.comp hα_lim
  have cr : Tendsto (fun s ↦ α s 1) l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_apply 1).continuousAt.tendsto.comp hα_lim
  have cth : Tendsto (fun s ↦ α s 2) l (𝓝 θ₀) := by
    simpa [Function.comp_def] using (continuous_apply 2).continuousAt.tendsto.comp hα_lim
  have hur_t : Tendsto (fun s ↦ (α s 0, α s 1)) l (𝓝 (u₀, 0)) := by
    simpa [nhds_prod_eq] using ca0.prodMk cr
  have hg_t : Tendsto (fun s ↦ metricG h (α s 0) (α s 1)) l (𝓝 (metricG h u₀ 0)) :=
    (hg_c1.continuousOn (u₀, 0) ⟨hu₀, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hur_t, hur_mem⟩)
  have hq_t : Tendsto (fun s ↦ metricQ h (α s 0) (α s 1)) l (𝓝 (metricQ h u₀ 0)) :=
    (hq_c1.continuousOn (u₀, 0) ⟨hu₀, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hur_t, hur_mem⟩)
  have hc0 := (continuous_apply 0).continuousAt.tendsto.comp hV_lim
  have hc1 := (continuous_apply 1).continuousAt.tendsto.comp hV_lim
  have hc2 := (continuous_apply 2).continuousAt.tendsto.comp hV_lim
  have hc3 := (continuous_apply 3).continuousAt.tendsto.comp hV_lim
  have csin := Real.continuous_sin.continuousAt.tendsto.comp cth
  refine ⟨?_, ?_⟩
  · have hE := (((((hg_t.neg.mul hq_t).mul (hc0.pow 2)).sub
        ((((tendsto_const_nhds (x := (2 : ℝ))).mul hg_t).mul hc0).mul hc1)).add
        ((cr.pow 2).mul (hc2.pow 2))).add
        (((cr.pow 2).mul (csin.pow 2)).mul (hc3.pow 2)))
    refine hE.congr' (Eventually.of_forall fun s ↦ ?_) |>.trans ?_
    · simp [bondiQuadraticForm_apply]
    · simp [bondiQuadraticForm_apply]
  · have hexp_arg : Tendsto (fun s ↦ (geoCK ε h / (2 * ε)) * (1 + α s 0) ^ (-(2 * ε))) l
        (𝓝 ((geoCK ε h / (2 * ε)) * (1 + u₀) ^ (-(2 * ε)))) :=
      tendsto_const_nhds.mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add ca0).rpow_const (Or.inl (by linarith)))
    exact (hg_t.mul ((hq_t.mul hc0).add hc1)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg)

/-- Outgoing radial axis state invariant tracking conserved energy `E₀` and weighted
Lyapunov bound `K * exp(...) ≤ K_top`. -/
def ValidAxisState (ε : ℝ) (h : ℝ → ℝ → ℝ) (θ₀ ψ₀ E₀ K_top u : ℝ)
    (v : Fin 4 → ℝ) : Prop :=
  0 ≤ u ∧ 0 < v 0 ∧ 0 < v 1 ∧ v 2 = 0 ∧ v 3 = 0 ∧
    bondiQuadraticForm (metricG h) (metricQ h) ![u, 0, θ₀, ψ₀] v = E₀ ∧
    metricG h u 0 * (metricQ h u 0 * v 0 + v 1) *
      Real.exp ((geoCK ε h / (2 * ε)) * (1 + u) ^ (-(2 * ε))) ≤ K_top

/-- Unfolding equivalence for `ValidAxisState`. -/
theorem validAxisState_iff (ε : ℝ) (h : ℝ → ℝ → ℝ) (θ₀ ψ₀ E₀ K_top u : ℝ)
    (v : Fin 4 → ℝ) :
    ValidAxisState ε h θ₀ ψ₀ E₀ K_top u v ↔
      0 ≤ u ∧ 0 < v 0 ∧ 0 < v 1 ∧ v 2 = 0 ∧ v 3 = 0 ∧
        bondiQuadraticForm (metricG h) (metricQ h) ![u, 0, θ₀, ψ₀] v = E₀ ∧
        metricG h u 0 * (metricQ h u 0 * v 0 + v 1) *
          Real.exp ((geoCK ε h / (2 * ε)) * (1 + u) ^ (-(2 * ε))) ≤ K_top := Iff.rfl

private lemma validAxisState_vel_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {θ₀ ψ₀ E₀ K_top u : ℝ} {v : Fin 4 → ℝ}
    (hv : ValidAxisState ε h θ₀ ψ₀ E₀ K_top u v) :
    let k := metricLowerBound ε h
    metricG h u 0 * (metricQ h u 0 * v 0 + v 1) ≤ K_top ∧
      |v 0| ≤ (2 / k ^ 2) * K_top ∧
      |v 1| ≤ (1 / k + 2 / k ^ 2) * K_top := by
  intro k
  obtain ⟨hu, hv0, hv1, _, _, _, hK_inv⟩ := hv
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  have hbd := metricG_and_metricQ_bounds hε₀ hε₁ hh hu le_rfl
  have hg_pos : 0 < metricG h u 0 := hk_pos.trans_le hbd.1
  have hq_pos : 0 < metricQ h u 0 := hk_pos.trans_le hbd.2.2.1
  let K_a := metricG h u 0 * (metricQ h u 0 * v 0 + v 1)
  have hKa_pos : 0 < K_a := mul_pos hg_pos (add_pos (mul_pos hq_pos hv0) hv1)
  have hexp_ge1 : 1 ≤ Real.exp ((geoCK ε h / (2 * ε)) * (1 + u) ^ (-(2 * ε))) :=
    Real.one_le_exp (mul_nonneg (div_nonneg hCK_nn (by positivity))
      (Real.rpow_nonneg (by linarith) _))
  have hKa_le : K_a ≤ K_top :=
    (le_mul_of_one_le_right hKa_pos.le hexp_ge1).trans hK_inv
  have hv0_le : |v 0| ≤ (2 / k ^ 2) * K_top := by
    rw [abs_of_pos hv0, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hk_pos)]
    have hk2 : k ^ 2 ≤ metricG h u 0 * metricQ h u 0 := by nlinarith [hbd.1, hbd.2.2.1]
    have h1 : metricG h u 0 * metricQ h u 0 * v 0 ≤ K_a := by
      dsimp only [K_a]; nlinarith [hg_pos, hv1]
    nlinarith
  have hv1_le : |v 1| ≤ (1 / k + 2 / k ^ 2) * K_top := by
    have h1 : v 1 = K_a / metricG h u 0 - metricQ h u 0 * v 0 := by
      dsimp only [K_a]; field_simp [hg_pos.ne']; ring
    rw [h1]
    have ht1 : |K_a / metricG h u 0| ≤ (1 / k) * K_a := by
      rw [abs_div, abs_of_pos hKa_pos, abs_of_pos hg_pos, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hKa_pos.le hk_pos hbd.1
    have ht2 : |metricQ h u 0 * v 0| ≤ (2 / k ^ 2) * K_top := by
      rw [abs_mul, abs_of_pos hq_pos, abs_of_pos hv0]
      exact (mul_le_of_le_one_left hv0.le hbd.2.2.2).trans (by rwa [← abs_of_pos hv0])
    exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans (by
      nlinarith [one_div_pos.mpr hk_pos, hKa_le])
  exact ⟨hKa_le, hv0_le, hv1_le⟩

private lemma vel_bounds_of_E_K {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {E₀ K_top u r θ ψ : ℝ} (hE0 : E₀ < 0) (hKtop : 0 < K_top)
    (hu : 0 ≤ u) (hr : 0 ≤ r) {v : Fin 4 → ℝ}
    (hv2 : v 2 = 0) (hv3 : v 3 = 0)
    (hfc : IsFutureCausalBondiVec (metricG h) (metricQ h) ![u, r, θ, ψ] v)
    (hE : bondiQuadraticForm (metricG h) (metricQ h) ![u, r, θ, ψ] v = E₀)
    (hK : metricG h u r * (metricQ h u r * v 0 + v 1) ≤ K_top) :
    let k := metricLowerBound ε h
    let V0_bd := (2 / k ^ 2) * K_top
    let V1_bd := (1 / k + 2 / k ^ 2) * K_top
    let V_max := 2 * max V0_bd V1_bd + 2
    2 * ((-E₀ * k) / (4 * K_top)) ≤ v 0 ∧
      |v 0| ≤ V0_bd ∧ |v 1| ≤ V1_bd ∧ ∀ i, |v i| ≤ V_max / 2 := by
  intro k V0_bd V1_bd V_max
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have hbd := metricG_and_metricQ_bounds hε₀ hε₁ hh hu hr
  have hg_pos : 0 < metricG h u r := hk_pos.trans_le hbd.1
  have hq_pos : 0 < metricQ h u r := hk_pos.trans_le hbd.2.2.1
  obtain ⟨_, hv0_nn, hY_nn, _⟩ := (isFutureCausalBondiVec_iff _ _ _ _).mp hfc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hY_nn
  let K_t := metricG h u r * (metricQ h u r * v 0 + v 1)
  have hEt : metricG h u r * v 0 * (metricQ h u r * v 0 + 2 * v 1) = -E₀ := by
    rw [← hE, bondiQuadraticForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv2, hv3,
      zero_pow two_ne_zero, mul_zero, add_zero]; ring
  have hKt_pos : 0 < K_t := by
    by_contra hle; push Not at hle
    have hsum_le : 2 * K_t ≤ 0 := by linarith
    have h2 : 2 * K_t = metricG h u r * (metricQ h u r * v 0 +
        (metricQ h u r * v 0 + 2 * v 1)) := by dsimp [K_t]; ring
    have hnn : 0 ≤ metricG h u r * (metricQ h u r * v 0 +
        (metricQ h u r * v 0 + 2 * v 1)) :=
      mul_nonneg hg_pos.le (add_nonneg (mul_nonneg hq_pos.le hv0_nn) hY_nn)
    have hzero : metricQ h u r * v 0 + (metricQ h u r * v 0 + 2 * v 1) = 0 :=
      (mul_eq_zero.mp (le_antisymm (h2 ▸ hsum_le) hnn)).resolve_left hg_pos.ne'
    have hY0 : metricQ h u r * v 0 + 2 * v 1 = 0 := by
      linarith [mul_nonneg hq_pos.le hv0_nn, hY_nn]
    rw [hY0, mul_zero] at hEt; linarith
  have hY_le : metricG h u r * (metricQ h u r * v 0 + 2 * v 1) ≤ 2 * K_top := by
    have hdiff : 2 * K_t - metricG h u r * (metricQ h u r * v 0 + 2 * v 1) =
        metricG h u r * metricQ h u r * v 0 := by dsimp [K_t]; ring
    have hnn : 0 ≤ metricG h u r * metricQ h u r * v 0 :=
      mul_nonneg (mul_nonneg hg_pos.le hq_pos.le) hv0_nn
    linarith [hK]
  have hv0_lb : 2 * ((-E₀ * k) / (4 * K_top)) ≤ v 0 := by
    have h1 : -E₀ * k ≤ 2 * K_top * (metricG h u r * v 0) := by
      have h1a : -E₀ ≤ v 0 * (2 * K_top) :=
        hEt ▸ (mul_le_mul_of_nonneg_left hY_le hv0_nn).trans_eq' (by ring)
      calc -E₀ * k ≤ (v 0 * (2 * K_top)) * k := mul_le_mul_of_nonneg_right h1a hk_pos.le
        _ ≤ (v 0 * (2 * K_top)) * metricG h u r :=
            mul_le_mul_of_nonneg_left hbd.1 (mul_nonneg hv0_nn (by positivity))
        _ = 2 * K_top * (metricG h u r * v 0) := by ring
    have h2 : 2 * K_top * (metricG h u r * v 0) ≤ 2 * K_top * v 0 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv0_nn hbd.2.1) (by positivity)
    have heq : 2 * ((-E₀ * k) / (4 * K_top)) * (2 * K_top) = -E₀ * k := by
      field_simp [hKtop.ne']; ring
    exact le_of_mul_le_mul_right (heq.symm ▸ (h1.trans h2).trans_eq (mul_comm _ _)) (by positivity)
  have hv0_ub : |v 0| ≤ V0_bd := by
    rw [abs_of_nonneg hv0_nn]
    rw [show V0_bd = (2 / k ^ 2) * K_top from rfl, div_mul_eq_mul_div,
      le_div_iff₀ (sq_pos_of_pos hk_pos)]
    have h1 : k ^ 2 ≤ metricG h u r * metricQ h u r := by nlinarith [hbd.1, hbd.2.2.1]
    have h2 : metricG h u r * metricQ h u r * v 0 ≤ 2 * K_t := by
      have : 2 * K_t - metricG h u r * metricQ h u r * v 0 =
          metricG h u r * (metricQ h u r * v 0 + 2 * v 1) := by dsimp [K_t]; ring
      linarith [mul_nonneg hg_pos.le hY_nn]
    nlinarith [hK]
  have hv1_ub : |v 1| ≤ V1_bd := by
    have h1 : v 1 = K_t / metricG h u r - metricQ h u r * v 0 := by
      dsimp [K_t]; field_simp [hg_pos.ne']; ring
    rw [h1]
    have ht1 : |K_t / metricG h u r| ≤ (1 / k) * K_t := by
      rw [abs_div, abs_of_pos hKt_pos, abs_of_pos hg_pos, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hKt_pos.le hk_pos hbd.1
    have ht2 : |metricQ h u r * v 0| ≤ V0_bd := by
      rw [abs_mul, abs_of_pos hq_pos, abs_of_nonneg hv0_nn]
      exact (mul_le_of_le_one_left hv0_nn hbd.2.2.2).trans (by rwa [← abs_of_nonneg hv0_nn])
    exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans
      (by dsimp [V1_bd, V0_bd]; nlinarith [one_div_pos.mpr hk_pos, hK])
  refine ⟨hv0_lb, hv0_ub, hv1_ub, fun i ↦ ?_⟩
  fin_cases i
  · exact hv0_ub.trans (by dsimp [V_max]; linarith [le_max_left V0_bd V1_bd])
  · exact hv1_ub.trans (by dsimp [V_max]; linarith [le_max_right V0_bd V1_bd])
  · change |v 2| ≤ V_max / 2; rw [hv2, abs_zero]; positivity
  · change |v 3| ≤ V_max / 2; rw [hv3, abs_zero]; positivity

/-! ### Factored step-tail and bounce-spacing lemmas -/

private lemma step_tail_on_S {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry (metricG h)) (Ici 0 ×ˢ Ici 0))
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry (metricQ h)) (Ici 0 ×ˢ Ici 0))
    {θ₀ ψ₀ E₀ K_top V_max u_a δ_u δ₀ δ₁ T S : ℝ}
    (hE0 : E₀ < 0) (hKtop : 0 < K_top) (hu_a : 0 ≤ u_a)
    (hVmax_eq : V_max = 2 * max ((2 / metricLowerBound ε h ^ 2) * K_top)
      ((1 / metricLowerBound ε h + 2 / metricLowerBound ε h ^ 2) * K_top) + 2)
    (hδu_eq : δ_u = (-E₀ * metricLowerBound ε h) / (4 * K_top))
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < δ₀) (hδ₀_le : δ₀ ≤ T) (hS_gt : δ₁ < S) (hS_le : S ≤ T)
    {v_a : Fin 4 → ℝ} (hv_a2 : v_a 2 = 0) (hv_a3 : v_a 3 = 0)
    {α V : ℝ → Fin 4 → ℝ}
    (hα0 : α 0 = ![u_a, 0, θ₀, ψ₀])
    (hαV_d : ∀ s ∈ Ioi (-1 : ℝ),
      HasDerivAt α (clampBondiVel V_max 0 (V s)) s ∧ DifferentiableAt ℝ V s)
    (hα_ang : ∀ s ∈ Ioi (-1 : ℝ), α s 2 = θ₀ ∧ α s 3 = ψ₀ ∧ V s 2 = 0 ∧ V s 3 = 0)
    (hode : ∀ J : Set ℝ, (∀ s ∈ J, 0 ≤ s) →
      (∀ s ∈ J, 0 ≤ α s 0 ∧ 0 < α s 1 ∧ (∀ i, |V s i| < V_max) ∧
        ((0 : Fin 3) = 0 → v_a 2 = 0 ∧ v_a 3 = 0) ∧
        ((0 : Fin 3) = 1 → v_a 3 = 0 ∧ (1 : ℝ) ≤ α s 1) ∧
        ((0 : Fin 3) = 2 → (1 : ℝ) ≤ α s 1 ∧ (1 : ℝ) ≤ |Real.sin (α s 2)|)) →
      IsBondiGeodesicOn (metricG h) (metricQ h) α J ∧ ∀ s ∈ J, deriv α s = V s)
    (hr_pos : ∀ t ∈ Ioo 0 T, 0 < α t 1)
    (hδ₀_props : ∀ t ∈ Ioo 0 δ₀,
      bondiQuadraticForm (metricG h) (metricQ h) (α t) (deriv α t) = E₀ ∧
      IsFutureCausalBondiVec (metricG h) (metricQ h) (α t) (deriv α t) ∧
      geoK (metricG h) (metricQ h) α t *
        Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) ≤ K_top ∧
      2 * δ_u ≤ V t 0 ∧ ∀ i, |V t i| ≤ V_max / 2)
    (h_co : ∀ t ∈ Ico 0 S, 0 < V t 0 ∧ ∀ i, |V t i| < V_max) :
    (∀ t ∈ Ioo 0 S, 0 ≤ α t 0 ∧
      bondiQuadraticForm (metricG h) (metricQ h) (α t) (deriv α t) = E₀ ∧
      IsFutureCausalBondiVec (metricG h) (metricQ h) (α t) (deriv α t) ∧
      2 * δ_u ≤ V t 0 ∧ (∀ i, |V t i| ≤ V_max / 2) ∧
      deriv α t = V t ∧
      geoK (metricG h) (metricQ h) α t *
        Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) ≤ K_top) ∧
    (0 ≤ α S 0 ∧ 2 * δ_u ≤ V S 0 ∧ ∀ i, |V S i| ≤ V_max / 2) ∧
    IsBondiGeodesicOn (metricG h) (metricQ h) α (Ioo 0 S) := by
  have hk_pos : 0 < metricLowerBound ε h := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  have hS_pos : 0 < S := hδ₁_pos.trans hS_gt
  have hderiv_co : ∀ t ∈ Ico 0 S, HasDerivAt α (V t) t := fun t ht ↦ by
    have hang := hα_ang t (lt_of_lt_of_le (by norm_num) ht.1)
    have hcl := clampBondiVel_eq_self ((h_co t ht).2 0) ((h_co t ht).2 1) hang.2.2.1 hang.2.2.2
    exact hcl ▸ (hαV_d t (lt_of_lt_of_le (by norm_num) ht.1)).1
  have hα0_cc : ∀ t ∈ Icc 0 S, 0 ≤ α t 0 := fun t ht ↦ by
    have hmono : MonotoneOn (fun s ↦ α s 0) (Icc 0 S) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 S)
        (fun s hs ↦ ((hasDerivAt_pi.mp (hαV_d s
          (lt_of_lt_of_le (by norm_num) hs.1)).1) 0).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hasDerivAt_pi.mp (hderiv_co s ⟨hs.1.le, hs.2⟩))
            0).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [((hasDerivAt_pi.mp (hderiv_co s ⟨hs.1.le, hs.2⟩)) 0).deriv]
          exact (h_co s ⟨hs.1.le, hs.2⟩).1.le
    have hle : α 0 0 ≤ α t 0 := hmono ⟨le_rfl, hS_pos.le⟩ ht ht.1
    rw [hα0] at hle; exact hu_a.trans hle
  have hS_geo : IsBondiGeodesicOn (metricG h) (metricQ h) α (Ioo 0 S) ∧
      ∀ t ∈ Ioo 0 S, deriv α t = V t :=
    hode (Ioo 0 S) (fun _ ht ↦ ht.1.le) fun t ht ↦
      ⟨hα0_cc t ⟨ht.1.le, ht.2.le⟩, hr_pos t ⟨ht.1, ht.2.trans_le hS_le⟩,
        (h_co t ⟨ht.1.le, ht.2⟩).2, fun _ ↦ ⟨hv_a2, hv_a3⟩,
        fun h0 ↦ absurd h0 (by decide), fun h0 ↦ absurd h0 (by decide)⟩
  have hδ₁_mem : δ₁ ∈ Ioo 0 S := ⟨hδ₁_pos, hS_gt⟩
  have hδ₁_sub : δ₁ ∈ Ioo 0 δ₀ := ⟨hδ₁_pos, hδ₁_lt⟩
  have hδ₁_props := hδ₀_props δ₁ hδ₁_sub
  have hδ₁_dom : ∀ t ∈ Ioo 0 S, 0 ≤ α t 0 ∧ 0 ≤ α t 1 ∧ metricG h (α t 0) (α t 1) ≠ 0 :=
    fun t ht ↦ ⟨hα0_cc t ⟨ht.1.le, ht.2.le⟩,
      (hr_pos t ⟨ht.1, ht.2.trans_le hS_le⟩).le, (metricG_pos h _ _).ne'⟩
  have htail : ∀ t ∈ Ioo δ₁ S,
      bondiQuadraticForm (metricG h) (metricQ h) (α t) (deriv α t) = E₀ ∧
      IsFutureCausalBondiVec (metricG h) (metricQ h) (α t) (deriv α t) ∧
      2 * δ_u ≤ V t 0 ∧ (∀ i, |V t i| ≤ V_max / 2) ∧
      geoK (metricG h) (metricQ h) α t *
        Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) ≤ K_top := by
    intro t ht
    have ht_oo : t ∈ Ioo 0 S := ⟨hδ₁_pos.trans ht.1, ht.2⟩
    have hang := hα_ang t (lt_trans (by norm_num) ht_oo.1)
    have hE_eq : bondiQuadraticForm (metricG h) (metricQ h) (α t) (deriv α t) = E₀ :=
      (bondiQuadraticForm_conserved hg_c1 hq_c1 (convex_Ioo 0 S) hS_geo.1 hδ₁_dom
        ht_oo hδ₁_mem).trans hδ₁_props.1
    have hg_pos : 0 < metricG h (α t 0) (α t 1) := metricG_pos h _ _
    have hVt0 : 0 < V t 0 := (h_co t ⟨ht_oo.1.le, ht_oo.2⟩).1
    have hEt_f : -metricG h (α t 0) (α t 1) * V t 0 *
        (metricQ h (α t 0) (α t 1) * V t 0 + 2 * V t 1) = E₀ := by
      rw [← hE_eq, hS_geo.2 t ht_oo, bondiQuadraticForm_apply]
      simp only [hang.2.2.1, hang.2.2.2, zero_pow two_ne_zero, mul_zero, add_zero]
      ring
    have hY_nn : 0 ≤ metricQ h (α t 0) (α t 1) * V t 0 + 2 * V t 1 := by
      by_contra hlt; push Not at hlt
      have hneg : -metricG h (α t 0) (α t 1) * V t 0 < 0 := by
        have hm := mul_pos hg_pos hVt0; linarith only [hm]
      have hprod : 0 < -metricG h (α t 0) (α t 1) * V t 0 *
          (metricQ h (α t 0) (α t 1) * V t 0 + 2 * V t 1) :=
        mul_pos_of_neg_of_neg hneg hlt
      linarith only [hEt_f, hE0, hprod]
    have hfc_t : IsFutureCausalBondiVec (metricG h) (metricQ h) (α t) (deriv α t) := by
      rw [isFutureCausalBondiVec_iff, hS_geo.2 t ht_oo]
      exact ⟨by rw [← hS_geo.2 t ht_oo, hE_eq]; exact hE0.le, hVt0.le, hY_nn,
        fun h0 ↦ hVt0.ne' (congrFun h0 0)⟩
    have hKt_le : geoK (metricG h) (metricQ h) α t *
        Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) ≤ K_top := by
      have hsh := isBondiGeodesicOn_shift_add isOpen_Ioo (a := δ₁) (J := Icc 0 (t - δ₁))
        (fun _ ⟨σ, hσ, hx⟩ ↦ hx ▸ ⟨hδ₁_pos.trans_le (by linarith [hσ.1]),
          (by linarith [hσ.2] : δ₁ + σ ≤ t).trans_lt ht.2⟩) hS_geo.1
      have hgeo_s := geodesic_geoK_psi_le hε₀ hε₁ hh hsol (convex_Icc 0 (t - δ₁))
        ⟨le_rfl, sub_nonneg.mpr ht.1.le⟩ (fun _ hs ↦ hs.1) hsh.1
        (fun σ hσ ↦ hα0_cc (δ₁ + σ) ⟨hδ₁_pos.le.trans (by linarith [hσ.1]),
          by linarith [hσ.2, ht.2]⟩)
        (by simpa using hr_pos δ₁ ⟨hδ₁_pos, hδ₁_lt.trans_le hδ₀_le⟩)
        (by
          rw [add_zero, hsh.2 0 ⟨le_rfl, sub_nonneg.mpr ht.1.le⟩, add_zero]
          exact hδ₁_props.2.1)
        (t - δ₁) ⟨sub_nonneg.mpr ht.1.le, le_rfl⟩
      have hdeq0 := hsh.2 0 ⟨le_rfl, sub_nonneg.mpr ht.1.le⟩
      have hdeqt := hsh.2 (t - δ₁) ⟨sub_nonneg.mpr ht.1.le, le_rfl⟩
      simp only [add_zero, add_sub_cancel] at hdeq0 hdeqt
      rw [geoK_def, geoK_def, hdeq0, hdeqt, add_zero, add_sub_cancel] at hgeo_s
      rw [geoK_def]
      exact hgeo_s.trans (by simpa [geoK_def] using hδ₁_props.2.2.1)
    have hαt_eq : ![α t 0, α t 1, α t 2, α t 3] = α t := by ext i; fin_cases i <;> rfl
    have hq_t := hk_pos.trans_le (metricG_and_metricQ_bounds hε₀ hε₁ hh
      (hα0_cc t ⟨ht_oo.1.le, ht_oo.2.le⟩) (hr_pos t ⟨ht_oo.1, ht_oo.2.trans_le hS_le⟩).le
      ).2.2.1
    have hexp_ge1 : 1 ≤ Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) :=
      Real.one_le_exp (mul_nonneg (div_nonneg hCK_nn (by positivity))
        (Real.rpow_nonneg (by linarith [hα0_cc t ⟨ht_oo.1.le, ht_oo.2.le⟩]) _))
    have hK_nn : 0 ≤ geoK (metricG h) (metricQ h) α t := by
      rw [geoK_def, hS_geo.2 t ht_oo]
      have h2K : 2 * (metricG h (α t 0) (α t 1) *
          (metricQ h (α t 0) (α t 1) * V t 0 + V t 1)) =
          metricG h (α t 0) (α t 1) * (metricQ h (α t 0) (α t 1) * V t 0 +
            (metricQ h (α t 0) (α t 1) * V t 0 + 2 * V t 1)) := by ring
      have hnn : 0 ≤ metricG h (α t 0) (α t 1) * (metricQ h (α t 0) (α t 1) * V t 0 +
          (metricQ h (α t 0) (α t 1) * V t 0 + 2 * V t 1)) :=
        mul_nonneg hg_pos.le (add_nonneg (mul_nonneg hq_t.le hVt0.le) hY_nn)
      linarith only [h2K, hnn]
    have hK_t' : metricG h (α t 0) (α t 1) *
        (metricQ h (α t 0) (α t 1) * V t 0 + V t 1) ≤ K_top := by
      rw [← hS_geo.2 t ht_oo, ← geoK_def]
      exact (le_mul_of_one_le_right hK_nn hexp_ge1).trans hKt_le
    obtain ⟨hv0_lb, _, _, hV_half⟩ := vel_bounds_of_E_K hε₀ hε₁ hh hE0 hKtop
      (hα0_cc t ⟨ht_oo.1.le, ht_oo.2.le⟩) (hr_pos t ⟨ht_oo.1, ht_oo.2.trans_le hS_le⟩).le
      hang.2.2.1 hang.2.2.2 (by rwa [hαt_eq, ← hS_geo.2 t ht_oo])
      (by rwa [hαt_eq, ← hS_geo.2 t ht_oo]) hK_t'
    rw [← hδu_eq] at hv0_lb
    rw [← hVmax_eq] at hV_half
    exact ⟨hE_eq, hfc_t, hv0_lb, hV_half, hKt_le⟩
  have hV_S_cont := (hαV_d S (lt_trans (by norm_num) hS_pos)).2.continuousAt
  have hV_S0 : 2 * δ_u ≤ V S 0 := ge_of_tendsto
    (((continuous_apply 0).continuousAt.comp hV_S_cont).mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT hS_gt) fun t ht ↦ (htail t ht).2.2.1)
  have hV_S_half : ∀ i, |V S i| ≤ V_max / 2 := fun i ↦ le_of_tendsto
    ((((continuous_apply i).continuousAt.comp hV_S_cont).abs).mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT hS_gt) fun t ht ↦ (htail t ht).2.2.2.1 i)
  refine ⟨fun t ht ↦ ?_, ⟨hα0_cc S ⟨hS_pos.le, le_rfl⟩, hV_S0, hV_S_half⟩, hS_geo.1⟩
  rcases lt_or_ge δ₁ t with hdt | htd
  · have hp := htail t ⟨hdt, ht.2⟩
    exact ⟨hα0_cc t ⟨ht.1.le, ht.2.le⟩, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      hS_geo.2 t ht, hp.2.2.2.2⟩
  · have ht0 : t ∈ Ioo 0 δ₀ := ⟨ht.1, htd.trans_lt hδ₁_lt⟩
    have hp := hδ₀_props t ht0
    exact ⟨hα0_cc t ⟨ht.1.le, ht.2.le⟩, hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2,
      hS_geo.2 t ht, hp.2.2.1⟩

private lemma bounce_spacing_gt_min {g q : ℝ → ℝ → ℝ} {A B V_max Δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hΔ_pos : 0 < Δ)
    {α V : ℝ → Fin 4 → ℝ}
    (hα_cont : ContinuousOn α (Icc 0 Δ))
    (hα0_r : α 0 1 = 0) (hαΔ_r : α Δ 1 = 0)
    (hr_pos : ∀ t ∈ Ioo 0 Δ, 0 < α t 1)
    (hderiv_cc : ∀ t ∈ Icc 0 Δ, HasDerivAt α (V t) t)
    (hV_diff : ∀ t ∈ Ioc 0 Δ, DifferentiableAt ℝ V t)
    (hgeo : IsBondiGeodesicOn g q α (Ioo 0 Δ))
    (hprop : ∀ t ∈ Ioo 0 Δ, 0 ≤ α t 0 ∧ deriv α t = V t ∧
      |V t 0| ≤ V_max ∧ |V t 1| ≤ V_max ∧ V t 2 = 0 ∧ V t 3 = 0)
    (hvin1_neg : V Δ 1 < 0)
    (hacc : ∀ {J : Set ℝ} {γ : ℝ → Fin 4 → ℝ},
      IsBondiGeodesicOn g q γ J →
      ∀ s ∈ J, 0 ≤ γ s 0 → 0 < γ s 1 →
      |deriv γ s 0| ≤ V_max → |deriv γ s 1| ≤ V_max →
      deriv γ s 2 = 0 → deriv γ s 3 = 0 →
      |deriv (deriv γ) s 1| ≤ A * γ s 1 + B * |deriv γ s 1|) :
    min (1 / (2 * B + 1)) (1 / Real.sqrt (2 * A + 1)) < Δ := by
  have hr_cont : ContinuousOn (fun t ↦ α t 1) (Icc 0 Δ) :=
    (continuous_apply 1).comp_continuousOn hα_cont
  obtain ⟨m, hm_cc, hm_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hΔ_pos.le) hr_cont
  have hm_pos_r : 0 < α m 1 :=
    (hr_pos (Δ / 2) ⟨half_pos hΔ_pos, half_lt_self hΔ_pos⟩).trans_le
      (hm_max ⟨by linarith, by linarith⟩)
  have hm_gt0 : 0 < m := lt_of_le_of_ne hm_cc.1 fun h0 ↦ by
    have := hm_pos_r; rw [← h0, hα0_r] at this; exact lt_irrefl 0 this
  have hm_ltΔ : m < Δ := lt_of_le_of_ne hm_cc.2 fun hΔm ↦ by
    have := hm_pos_r; rw [hΔm, hαΔ_r] at this; exact lt_irrefl 0 this
  have hVm1 : V m 1 = 0 := by
    have hd1 : HasDerivAt (fun t ↦ α t 1) (V m 1) m := (hasDerivAt_pi.mp (hderiv_cc m hm_cc)) 1
    have hloc : IsLocalMax (fun t ↦ α t 1) m := hm_max.isLocalMax (Icc_mem_nhds hm_gt0 hm_ltΔ)
    exact hd1.deriv ▸ hloc.deriv_eq_zero
  have hV1_cont : ContinuousOn (fun t ↦ |V t 1|) (Icc m Δ) := fun t ht ↦
    ((continuous_apply 1).continuousAt.comp
      (hV_diff t ⟨hm_gt0.trans_le ht.1, ht.2⟩).continuousAt).abs.continuousWithinAt
  obtain ⟨s_v, hsv_cc, hsv_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hm_ltΔ.le) hV1_cont
  let M := α m 1
  let S := |V s_v 1|
  have hS_pos : 0 < S :=
    (abs_pos.mpr hvin1_neg.ne).trans_le (hsv_max ⟨hm_ltΔ.le, le_rfl⟩)
  have hM_le : M ≤ S * (Δ - m) := by
    have hmono : MonotoneOn (fun t ↦ α t 1 + S * t) (Icc m Δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc m Δ)
        (fun t ht ↦ ((continuous_apply 1).continuousAt.comp
          (hderiv_cc t ⟨hm_gt0.le.trans ht.1, ht.2⟩).continuousAt).add
            (continuous_const.mul continuous_id).continuousAt |>.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (((hasDerivAt_pi.mp (hderiv_cc t ⟨(hm_gt0.trans ht.1).le, ht.2.le⟩))
            1).add ((hasDerivAt_id t).const_mul S)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have hd := ((hasDerivAt_pi.mp (hderiv_cc t ⟨(hm_gt0.trans ht.1).le, ht.2.le⟩))
            1).add ((hasDerivAt_id t).const_mul S)
          have hdeq : deriv (fun t ↦ α t 1 + S * t) t = V t 1 + S * 1 := hd.deriv
          rw [hdeq]
          have hS : |V t 1| ≤ S := hsv_max ⟨ht.1.le, ht.2.le⟩
          linarith [(abs_le.mp hS).1]
    have hle := hmono ⟨le_rfl, hm_ltΔ.le⟩ ⟨hm_ltΔ.le, le_rfl⟩ hm_ltΔ.le
    dsimp only at hle
    dsimp only [M]
    rw [hαΔ_r, zero_add] at hle
    linarith
  have hS_le : S ≤ (A * M + B * S) * (Δ - m) := by
    let C := A * M + B * S
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hderiv_V : ∀ t ∈ Ioo m Δ, |deriv (fun τ ↦ V τ 1) t| ≤ C := fun t ht ↦ by
      have ht_oo : t ∈ Ioo 0 Δ := ⟨hm_gt0.trans ht.1, ht.2⟩
      have hp := hprop t ht_oo
      have hev : deriv α =ᶠ[𝓝 t] V := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with τ hτ
        exact (hprop τ hτ).2.1
      have hdV1 : deriv (fun τ ↦ V τ 1) t = deriv (deriv α) t 1 := by
        have hd_a : HasDerivAt (fun τ ↦ deriv α τ 1) (deriv (deriv α) t 1) t := by
          have hdiff2 := ((isBondiGeodesicOn_iff g q α (Ioo 0 Δ)).mp hgeo).2.2.1 t ht_oo
          exact (hasDerivAt_pi.mp hdiff2.2.hasDerivAt) 1
        have hev1 : (fun τ ↦ deriv α τ 1) =ᶠ[𝓝 t] fun τ ↦ V τ 1 :=
          hev.mono fun τ hτ ↦ congrFun hτ 1
        exact (hd_a.congr_of_eventuallyEq hev1.symm).deriv
      have ha := hacc hgeo t ht_oo hp.1 (hr_pos t ht_oo)
        (by rw [hp.2.1]; exact hp.2.2.1) (by rw [hp.2.1]; exact hp.2.2.2.1)
        (by rw [hp.2.1]; exact hp.2.2.2.2.1) (by rw [hp.2.1]; exact hp.2.2.2.2.2)
      rw [hdV1]
      refine ha.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (hm_max ⟨ht_oo.1.le, ht_oo.2.le⟩) hA
      · rw [hp.2.1]
        exact mul_le_mul_of_nonneg_left (hsv_max ⟨ht.1.le, ht.2.le⟩) hB
    have hV1_diff : ∀ t ∈ Icc m s_v, DifferentiableAt ℝ (fun τ ↦ V τ 1) t := fun t ht ↦
      ((hasDerivAt_pi.mp (hV_diff t ⟨hm_gt0.trans_le ht.1, ht.2.trans hsv_cc.2⟩).hasDerivAt)
        1).differentiableAt
    have hup : MonotoneOn (fun t ↦ V t 1 + C * t) (Icc m s_v) :=
      monotoneOn_of_deriv_nonneg (convex_Icc m s_v)
        (fun t ht ↦ ((hV1_diff t ht).continuousAt.add
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
        (fun t ht ↦ ((hV1_diff t (interior_subset ht)).add
          ((differentiableAt_const C).mul differentiableAt_id)).differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have hd := ((hV1_diff t ⟨ht.1.le, ht.2.le⟩).hasDerivAt).add
            ((hasDerivAt_id t).const_mul C)
          have hdeq : deriv (fun t ↦ V t 1 + C * t) t = deriv (fun τ ↦ V τ 1) t + C * 1 :=
            hd.deriv
          rw [hdeq]
          have hle := hderiv_V t ⟨ht.1, ht.2.trans_le hsv_cc.2⟩
          linarith [(abs_le.mp hle).1]
    have hdn : AntitoneOn (fun t ↦ V t 1 - C * t) (Icc m s_v) :=
      antitoneOn_of_deriv_nonpos (convex_Icc m s_v)
        (fun t ht ↦ ((hV1_diff t ht).continuousAt.sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
        (fun t ht ↦ ((hV1_diff t (interior_subset ht)).sub
          ((differentiableAt_const C).mul differentiableAt_id)).differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have hd := ((hV1_diff t ⟨ht.1.le, ht.2.le⟩).hasDerivAt).sub
            ((hasDerivAt_id t).const_mul C)
          have hdeq : deriv (fun t ↦ V t 1 - C * t) t = deriv (fun τ ↦ V τ 1) t - C * 1 :=
            hd.deriv
          rw [hdeq]
          have hle := hderiv_V t ⟨ht.1, ht.2.trans_le hsv_cc.2⟩
          linarith [(abs_le.mp hle).2]
    have h1 := hup ⟨le_rfl, hsv_cc.1⟩ ⟨hsv_cc.1, le_rfl⟩ hsv_cc.1
    have h2 := hdn ⟨le_rfl, hsv_cc.1⟩ ⟨hsv_cc.1, le_rfl⟩ hsv_cc.1
    dsimp only at h1 h2
    have hdiff_abs : |V s_v 1| ≤ C * (s_v - m) := by
      rw [hVm1] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact hdiff_abs.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hsv_cc.2 m) hC_nn)
  let d := Δ - m
  have hd_pos : 0 < d := sub_pos.mpr hm_ltΔ
  have hquad : 1 ≤ A * d ^ 2 + B * d := by
    have h1 : S ≤ S * (A * d ^ 2 + B * d) := by
      calc S ≤ (A * M + B * S) * d := hS_le
        _ ≤ (A * (S * d) + B * S) * d :=
            mul_le_mul_of_nonneg_right (add_le_add
              (mul_le_mul_of_nonneg_left hM_le hA) le_rfl) hd_pos.le
        _ = S * (A * d ^ 2 + B * d) := by ring
    nlinarith only [hS_pos, h1]
  have hmin_lt_d : min (1 / (2 * B + 1)) (1 / Real.sqrt (2 * A + 1)) < d := by
    by_contra hle; push Not at hle
    have hdB : d ≤ 1 / (2 * B + 1) := hle.trans (min_le_left _ _)
    have hdA : d ≤ 1 / Real.sqrt (2 * A + 1) := hle.trans (min_le_right _ _)
    have hB_lt : B * d < 1 / 2 := by
      have h1 : B * d ≤ B / (2 * B + 1) :=
        (mul_le_mul_of_nonneg_left hdB hB).trans_eq (by ring)
      have h2 : B / (2 * B + 1) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
      exact h1.trans_lt h2
    have hA_lt : A * d ^ 2 < 1 / 2 := by
      have hsq : d ^ 2 ≤ 1 / (2 * A + 1) := by
        have h1 := pow_le_pow_left₀ hd_pos.le hdA 2
        rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
      have h1 : A * d ^ 2 ≤ A / (2 * A + 1) :=
        (mul_le_mul_of_nonneg_left hsq hA).trans_eq (by ring)
      have h2 : A / (2 * A + 1) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
      exact h1.trans_lt h2
    linarith only [hquad, hA_lt, hB_lt]
  linarith only [hmin_lt_d, hm_gt0]

/-! ### Single-step timelike radial axis crossing with uniform minimum bounce spacing -/

/-- Single-step extension of a radial timelike outgoing geodesic from `r = 0`: either extends
globally on `(0, ∞)` without returning to `r = 0`, or returns to `r = 0` at `Δ > Δ_min` with
left incoming velocity limit `v_in` (`v_in 1 < 0`) and transmitted `v_out = transmitAxisVel ...`
preserving `ValidAxisState`. -/
theorem radial_timelike_axis_step {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {θ₀ ψ₀ E₀ K_top A B : ℝ} (hE0 : E₀ < 0) (hKtop : 0 < K_top) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hacc : ∀ {J : Set ℝ} {γ : ℝ → Fin 4 → ℝ},
      IsBondiGeodesicOn (metricG h) (metricQ h) γ J →
      ∀ s ∈ J, 0 ≤ γ s 0 → 0 < γ s 1 →
      |deriv γ s 0| ≤ (2 * max ((2 / metricLowerBound ε h ^ 2) * K_top)
        ((1 / metricLowerBound ε h + 2 / metricLowerBound ε h ^ 2) * K_top) + 2) →
      |deriv γ s 1| ≤ (2 * max ((2 / metricLowerBound ε h ^ 2) * K_top)
        ((1 / metricLowerBound ε h + 2 / metricLowerBound ε h ^ 2) * K_top) + 2) →
      deriv γ s 2 = 0 → deriv γ s 3 = 0 →
      |deriv (deriv γ) s 1| ≤ A * γ s 1 + B * |deriv γ s 1|)
    {u_a : ℝ} {v_a : Fin 4 → ℝ} (hvalid : ValidAxisState ε h θ₀ ψ₀ E₀ K_top u_a v_a) :
    let Δ_min := min (1 / (2 * B + 1)) (1 / Real.sqrt (2 * A + 1))
    ∃ (α : ℝ → Fin 4 → ℝ) (did_hit : Bool) (Δ u_next : ℝ) (v_in v_out : Fin 4 → ℝ),
      α 0 = ![u_a, 0, θ₀, ψ₀] ∧
      HasDerivAt α v_a 0 ∧
      Tendsto (deriv α) (𝓝[>] 0) (𝓝 v_a) ∧
      ContinuousOn α (Ici 0) ∧
      (∀ s ≥ 0, α s 2 = θ₀ ∧ α s 3 = ψ₀) ∧
      (did_hit = false →
        IsBondiGeodesicOn (metricG h) (metricQ h) α (Ioi 0) ∧
        MonotoneOn (fun s ↦ α s 0) (Ici 0) ∧
        ∀ s > 0, 0 ≤ α s 0 ∧ 0 < α s 1 ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h) (α s) (deriv α s)) ∧
      (did_hit = true →
        Δ_min < Δ ∧
        IsBondiGeodesicOn (metricG h) (metricQ h) α (Ioo 0 Δ) ∧
        MonotoneOn (fun s ↦ α s 0) (Icc 0 Δ) ∧
        (∀ s ∈ Ioo 0 Δ, 0 ≤ α s 0 ∧ 0 < α s 1 ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h) (α s) (deriv α s)) ∧
        α Δ = ![u_next, 0, θ₀, ψ₀] ∧
        HasDerivAt α v_in Δ ∧
        Tendsto (deriv α) (𝓝[<] Δ) (𝓝 v_in) ∧
        v_in 1 < 0 ∧ v_in 2 = 0 ∧ v_in 3 = 0 ∧
        v_out = transmitAxisVel (metricG h) u_next v_in ∧
        ValidAxisState ε h θ₀ ψ₀ E₀ K_top u_next v_out) := by
  intro Δ_min
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  have hg_ne : ∀ u ≥ 0, ∀ r ≥ 0, g u r ≠ 0 := fun u _ r _ ↦ (metricG_pos h u r).ne'
  let V0_bd := (2 / k ^ 2) * K_top
  let V1_bd := (1 / k + 2 / k ^ 2) * K_top
  let V_max := 2 * max V0_bd V1_bd + 2
  have hV_pos : 0 < V_max := by dsimp [V_max, V0_bd, V1_bd]; positivity
  let δ_u := (-E₀ * k) / (4 * K_top)
  have hnegE : 0 < -E₀ := neg_pos.mpr hE0
  have hδu_pos : 0 < δ_u := by dsimp [δ_u]; positivity
  have hvalid' := hvalid
  obtain ⟨hu_a, hv_a0, hv_a1, hv_a2, hv_a3, hE_a, hK_a_inv⟩ := hvalid
  obtain ⟨hKa_le, hva0_bd, hva1_bd⟩ := validAxisState_vel_bounds hε₀ hε₁ hh hvalid'
  have hVa_half : ∀ i, |v_a i| ≤ V_max / 2 := fun i ↦ by
    fin_cases i
    · exact hva0_bd.trans (by dsimp [V_max, V0_bd]; linarith [le_max_left V0_bd V1_bd])
    · exact hva1_bd.trans (by dsimp [V_max, V1_bd]; linarith [le_max_right V0_bd V1_bd])
    · change |v_a 2| ≤ V_max / 2; rw [hv_a2, abs_zero]; positivity
    · change |v_a 3| ≤ V_max / 2; rw [hv_a3, abs_zero]; positivity
  have hVa_lt : ∀ i, |v_a i| < V_max := fun i ↦ (hVa_half i).trans_lt (half_lt_self hV_pos)
  obtain ⟨α, V, hα0, hV0, hαV_d, hm0, _, hode⟩ :=
    exists_clamped_bondi_system hg_c1 hq_c1 hg_ne ![u_a, 0, θ₀, ψ₀] v_a hu_a le_rfl
      hV_pos one_pos one_pos 0
  have hα_ang : ∀ s ∈ Ioi (-1 : ℝ), α s 2 = θ₀ ∧ α s 3 = ψ₀ ∧ V s 2 = 0 ∧ V s 3 = 0 :=
    fun s hs ↦ by
      have hm := hm0 rfl hv_a2 hv_a3 s hs
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  have hα_cont_ge0 : ContinuousOn α (Ici 0) := fun s hs ↦
    (hαV_d s (lt_of_lt_of_le (by norm_num) (mem_Ici.mp hs))).1.continuousAt.continuousWithinAt
  have hα_d0 : HasDerivAt α v_a 0 := by
    have hcl := clampBondiVel_eq_self (hVa_lt 0) (hVa_lt 1) hv_a2 hv_a3
    simpa [hV0, hcl] using (hαV_d 0 (by norm_num)).1
  have hV_cont0 : ContinuousAt V 0 := (hαV_d 0 (by norm_num)).2.continuousAt
  have hV_ev0 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < V t 0 ∧ 0 < V t 1 ∧ ∀ i, |V t i| < V_max := by
    have hcVi := continuousAt_pi.mp hV_cont0
    refine ((hcVi 0).eventually (lt_mem_nhds (by change 0 < V 0 0; rw [hV0]; exact hv_a0))).and
      (((hcVi 1).eventually (lt_mem_nhds (by change 0 < V 0 1; rw [hV0]; exact hv_a1))).and
        (eventually_all.mpr fun i ↦ (hcVi i).abs.eventually (gt_mem_nhds
          (by change |V 0 i| < V_max; rw [hV0]; exact hVa_lt i))))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hV_ev0
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
  have hδ₀_ball : ∀ t ∈ Ico 0 δ₀, 0 < V t 0 ∧ 0 < V t 1 ∧ ∀ i, |V t i| < V_max := fun t ht ↦ by
    have hmem : t ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2
    exact hδ₀_sub hmem
  have hδ₀_deriv : ∀ t ∈ Ico 0 δ₀, HasDerivAt α (V t) t := fun t ht ↦ by
    have hgood := hδ₀_ball t ht
    have hang := hα_ang t (lt_of_lt_of_le (by norm_num) ht.1)
    have hcl := clampBondiVel_eq_self (hgood.2.2 0) (hgood.2.2 1) hang.2.2.1 hang.2.2.2
    exact hcl ▸ (hαV_d t (lt_of_lt_of_le (by norm_num) ht.1)).1
  have hδ₀_u : ∀ t ∈ Ico 0 δ₀, 0 ≤ α t 0 := fun t ht ↦ by
    have hmono : MonotoneOn (fun s ↦ α s 0) (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs ↦ ((hasDerivAt_pi.mp (hδ₀_deriv s ⟨hs.1, hs.2.trans_lt ht.2⟩))
          0).continuousAt.continuousWithinAt)
        (fun s hs ↦ ((hasDerivAt_pi.mp (hδ₀_deriv s ⟨(interior_subset hs).1,
          (interior_subset hs).2.trans_lt ht.2⟩)) 0).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs' := interior_subset hs
          rw [((hasDerivAt_pi.mp (hδ₀_deriv s ⟨hs'.1, hs'.2.trans_lt ht.2⟩)) 0).deriv]
          exact (hδ₀_ball s ⟨hs'.1, hs'.2.trans_lt ht.2⟩).1.le
    have hle : α 0 0 ≤ α t 0 := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    rw [hα0] at hle; exact hu_a.trans hle
  have hδ₀_r : ∀ t ∈ Ioo 0 δ₀, 0 < α t 1 := fun t ht ↦ by
    have hmono : StrictMonoOn (fun s ↦ α s 1) (Icc 0 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t)
        (fun s hs ↦ ((hasDerivAt_pi.mp (hδ₀_deriv s ⟨hs.1, hs.2.trans_lt ht.2⟩))
          1).continuousAt.continuousWithinAt)
        fun s hs ↦ by
          have hs' := interior_subset hs
          rw [((hasDerivAt_pi.mp (hδ₀_deriv s ⟨hs'.1, hs'.2.trans_lt ht.2⟩)) 1).deriv]
          exact (hδ₀_ball s ⟨hs'.1, hs'.2.trans_lt ht.2⟩).2.1
    have hlt : α 0 1 < α t 1 := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    rw [hα0] at hlt; simpa using hlt
  have hδ₀_geo : IsBondiGeodesicOn g q α (Ioo 0 δ₀) ∧ ∀ t ∈ Ioo 0 δ₀, deriv α t = V t :=
    hode (Ioo 0 δ₀) (fun _ ht ↦ ht.1.le) fun t ht ↦
      ⟨hδ₀_u t ⟨ht.1.le, ht.2⟩, hδ₀_r t ht, (hδ₀_ball t ⟨ht.1.le, ht.2⟩).2.2,
        fun _ ↦ ⟨hv_a2, hv_a3⟩, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  have hα_lim0 : Tendsto (deriv α) (𝓝[>] 0) (𝓝 v_a) := by
    have hc := hV_cont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [hV0] at hc
    exact hc.congr' (eventually_of_mem (Ioo_mem_nhdsGT hδ₀_pos) fun t ht ↦
      (hδ₀_geo.2 t ht).symm)
  have hδ₀_props : ∀ t ∈ Ioo 0 δ₀,
      bondiQuadraticForm g q (α t) (deriv α t) = E₀ ∧
      IsFutureCausalBondiVec g q (α t) (deriv α t) ∧
      geoK g q α t * Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) ≤ K_top ∧
      2 * δ_u ≤ V t 0 ∧ ∀ i, |V t i| ≤ V_max / 2 := fun t ht ↦ by
    have hdom_oo : ∀ s ∈ Ioo 0 δ₀, 0 ≤ α s 0 ∧ 0 ≤ α s 1 ∧ g (α s 0) (α s 1) ≠ 0 :=
      fun s hs ↦ ⟨hδ₀_u s ⟨hs.1.le, hs.2⟩, (hδ₀_r s hs).le, (metricG_pos h _ _).ne'⟩
    have hE_const : ∀ s ∈ Ioo 0 δ₀,
        bondiQuadraticForm g q (α s) (V s) = bondiQuadraticForm g q (α t) (deriv α t) :=
      fun s hs ↦ by
        rw [← hδ₀_geo.2 s hs]
        exact bondiQuadraticForm_conserved hg_c1 hq_c1 (convex_Ioo 0 δ₀) hδ₀_geo.1 hdom_oo hs ht
    have hα_lim_r : Tendsto α (𝓝[>] 0) (𝓝 ![u_a, 0, θ₀, ψ₀]) := by
      rw [← hα0]
      exact (hαV_d 0 (by norm_num)).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hV_lim_r : Tendsto V (𝓝[>] 0) (𝓝 v_a) := by
      rw [← hV0]; exact hV_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 := tendsto_bondiQuad_and_geoK_axis (ε := ε) hg_c1 hq_c1 hu_a
      hα_lim_r hV_lim_r (eventually_of_mem (Ioo_mem_nhdsGT hδ₀_pos) fun s hs ↦
        ⟨hδ₀_u s ⟨hs.1.le, hs.2⟩, (hδ₀_r s hs).le⟩)
    have hE_eq : bondiQuadraticForm g q (α t) (deriv α t) = E₀ := by
      have hconst : Tendsto (fun s ↦ bondiQuadraticForm g q (α s) (V s)) (𝓝[>] 0)
          (𝓝 (bondiQuadraticForm g q (α t) (deriv α t))) :=
        tendsto_const_nhds.congr'
          (eventually_of_mem (Ioo_mem_nhdsGT hδ₀_pos) fun s hs ↦ (hE_const s hs).symm)
      exact tendsto_nhds_unique hconst (hlim0.1.trans_eq (by rw [hE_a]))
    have hang := hα_ang t (lt_trans (by norm_num) ht.1)
    have hV_t := hδ₀_ball t ⟨ht.1.le, ht.2⟩
    have hq_t_pos : 0 < q (α t 0) (α t 1) := hk_pos.trans_le
      (metricG_and_metricQ_bounds hε₀ hε₁ hh (hδ₀_u t ⟨ht.1.le, ht.2⟩) (hδ₀_r t ht).le).2.2.1
    have hfc_t : IsFutureCausalBondiVec g q (α t) (deriv α t) := by
      rw [isFutureCausalBondiVec_iff, hδ₀_geo.2 t ht]
      exact ⟨by rw [← hδ₀_geo.2 t ht, hE_eq]; exact hE0.le, hV_t.1.le,
        add_nonneg (mul_nonneg hq_t_pos.le hV_t.1.le) (mul_nonneg zero_le_two hV_t.2.1.le),
        fun h0 ↦ hV_t.1.ne' (congrFun h0 0)⟩
    have hKt_le : geoK g q α t *
        Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) ≤ K_top := by
      have hsub_le : ∀ τ ∈ Ioo 0 t,
          geoK g q α t * Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) ≤
            g (α τ 0) (α τ 1) * (q (α τ 0) (α τ 1) * V τ 0 + V τ 1) *
              Real.exp ((geoCK ε h / (2 * ε)) * (1 + α τ 0) ^ (-(2 * ε))) := fun τ hτ ↦ by
        have hsh := isBondiGeodesicOn_shift_add isOpen_Ioo
          (a := τ) (J := Icc 0 (t - τ))
          (fun _ ⟨σ, hσ, hx⟩ ↦ hx ▸ ⟨hτ.1.trans_le (by linarith [hσ.1]),
            (by linarith [hσ.2] : τ + σ ≤ t).trans_lt ht.2⟩)
          hδ₀_geo.1
        have hgeo_τ := geodesic_geoK_psi_le hε₀ hε₁ hh hsol (convex_Icc 0 (t - τ))
          ⟨le_rfl, sub_nonneg.mpr hτ.2.le⟩ (fun _ hs ↦ hs.1) hsh.1
          (fun σ hσ ↦ hδ₀_u (τ + σ) ⟨hτ.1.le.trans (by linarith [hσ.1]),
            (by linarith [hσ.2] : τ + σ ≤ t).trans_lt ht.2⟩)
          (by simpa using hδ₀_r τ ⟨hτ.1, hτ.2.trans ht.2⟩)
          (by
            rw [add_zero, hsh.2 0 ⟨le_rfl, sub_nonneg.mpr hτ.2.le⟩, add_zero]
            have hVτ := hδ₀_ball τ ⟨hτ.1.le, hτ.2.trans ht.2⟩
            have hqτ := hk_pos.trans_le (metricG_and_metricQ_bounds hε₀ hε₁ hh
              (hδ₀_u τ ⟨hτ.1.le, hτ.2.trans ht.2⟩) (hδ₀_r τ ⟨hτ.1, hτ.2.trans ht.2⟩).le).2.2.1
            have hEτ := hE_const τ ⟨hτ.1, hτ.2.trans ht.2⟩
            rw [hδ₀_geo.2 τ ⟨hτ.1, hτ.2.trans ht.2⟩, isFutureCausalBondiVec_iff]
            exact ⟨by linarith [hEτ, hE_eq, hE0], hVτ.1.le,
              add_nonneg (mul_nonneg hqτ.le hVτ.1.le) (mul_nonneg zero_le_two hVτ.2.1.le),
              fun h0 ↦ hVτ.1.ne' (congrFun h0 0)⟩)
          (t - τ) ⟨sub_nonneg.mpr hτ.2.le, le_rfl⟩
        have hdeq_0 := hsh.2 0 ⟨le_rfl, sub_nonneg.mpr hτ.2.le⟩
        have hdeq_t := hsh.2 (t - τ) ⟨sub_nonneg.mpr hτ.2.le, le_rfl⟩
        simp only [add_zero, add_sub_cancel] at hdeq_0 hdeq_t
        rw [geoK_def, geoK_def, hdeq_0, hdeq_t, add_zero, add_sub_cancel,
          hδ₀_geo.2 τ ⟨hτ.1, hτ.2.trans ht.2⟩] at hgeo_τ
        rw [geoK_def]
        simpa [g, q] using hgeo_τ
      exact (ge_of_tendsto hlim0.2 (eventually_of_mem (Ioo_mem_nhdsGT ht.1) hsub_le)).trans
        hK_a_inv
    have hαt_eq : ![α t 0, α t 1, α t 2, α t 3] = α t := by ext i; fin_cases i <;> rfl
    have hexp_ge1 : 1 ≤ Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) :=
      Real.one_le_exp (mul_nonneg (div_nonneg hCK_nn (by positivity))
        (Real.rpow_nonneg (by linarith [hδ₀_u t ⟨ht.1.le, ht.2⟩]) _))
    have hK_nn : 0 ≤ geoK g q α t := by
      rw [geoK_def, hδ₀_geo.2 t ht]
      have hg_pos := metricG_pos h (α t 0) (α t 1)
      exact mul_nonneg hg_pos.le (add_nonneg (mul_nonneg hq_t_pos.le hV_t.1.le) hV_t.2.1.le)
    have hK_t' : g (α t 0) (α t 1) * (q (α t 0) (α t 1) * V t 0 + V t 1) ≤ K_top := by
      rw [← hδ₀_geo.2 t ht, ← geoK_def]
      exact (le_mul_of_one_le_right hK_nn hexp_ge1).trans hKt_le
    obtain ⟨hv0_lb, _, _, hV_half⟩ := vel_bounds_of_E_K hε₀ hε₁ hh hE0 hKtop
      (hδ₀_u t ⟨ht.1.le, ht.2⟩) (hδ₀_r t ht).le hang.2.2.1 hang.2.2.2
      (by rwa [hαt_eq, ← hδ₀_geo.2 t ht]) (by rwa [hαt_eq, ← hδ₀_geo.2 t ht]) hK_t'
    exact ⟨hE_eq, hfc_t, hKt_le, hv0_lb, hV_half⟩
  have hfc_a : IsFutureCausalBondiVec g q ![u_a, 0, θ₀, ψ₀] v_a := by
    rw [isFutureCausalBondiVec_iff]
    refine ⟨hE_a ▸ hE0.le, hv_a0.le, ?_, fun h0 ↦ hv_a0.ne' (congrFun h0 0)⟩
    have hq_a := hk_pos.trans_le (metricG_and_metricQ_bounds hε₀ hε₁ hh hu_a le_rfl).2.2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact add_nonneg (mul_nonneg hq_a.le hv_a0.le) (mul_nonneg zero_le_two hv_a1.le)
  have hVa_2du : 2 * δ_u ≤ v_a 0 :=
    (vel_bounds_of_E_K hε₀ hε₁ hh hE0 hKtop hu_a le_rfl hv_a2 hv_a3 hfc_a hE_a hKa_le).1
  have hgood_on : ∀ T > 0, (∀ t ∈ Ioo 0 T, 0 < α t 1) →
      (∀ t ∈ Ioo 0 T, 0 ≤ α t 0 ∧
        bondiQuadraticForm g q (α t) (deriv α t) = E₀ ∧
        IsFutureCausalBondiVec g q (α t) (deriv α t) ∧
        2 * δ_u ≤ V t 0 ∧ (∀ i, |V t i| ≤ V_max / 2) ∧
        deriv α t = V t ∧
        geoK g q α t * Real.exp ((geoCK ε h / (2 * ε)) * (1 + α t 0) ^ (-(2 * ε))) ≤ K_top) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ α t 0 ∧ 2 * δ_u ≤ V t 0 ∧ ∀ i, |V t i| ≤ V_max / 2) ∧
      IsBondiGeodesicOn g q α (Ioo 0 T) := by
    intro T hT hr_pos
    rcases lt_or_ge T δ₀ with hT_lt | hδ₀_le
    · have hsub_oo : Ioo 0 T ⊆ Ioo 0 δ₀ := fun _ ht ↦ ⟨ht.1, ht.2.trans hT_lt⟩
      have hgeo_T : IsBondiGeodesicOn g q α (Ioo 0 T) := by
        obtain ⟨hr_ne, hpole, hdiff, hgeo⟩ := (isBondiGeodesicOn_iff g q α (Ioo 0 δ₀)).mp hδ₀_geo.1
        exact (isBondiGeodesicOn_iff g q α (Ioo 0 T)).mpr ⟨fun t ht ↦ hr_ne t (hsub_oo ht),
          fun t ht ↦ hpole t (hsub_oo ht), fun t ht ↦ hdiff t (hsub_oo ht),
          fun t ht ↦ hgeo t (hsub_oo ht)⟩
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, hgeo_T⟩
      · have hp := hδ₀_props t (hsub_oo ht)
        exact ⟨hδ₀_u t ⟨ht.1.le, ht.2.trans hT_lt⟩, hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2,
          hδ₀_geo.2 t (hsub_oo ht), hp.2.2.1⟩
      · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · exact ⟨by rw [hα0]; exact hu_a, by rw [hV0]; exact hVa_2du, by rw [hV0]; exact hVa_half⟩
        · have ht0 : t ∈ Ioo 0 δ₀ := ⟨ht_pos, ht.2.trans_lt hT_lt⟩
          have hp := hδ₀_props t ht0
          exact ⟨hδ₀_u t ⟨ht.1, ht0.2⟩, hp.2.2.2.1, hp.2.2.2.2⟩
    · have hδ₁_lt_δ₀ : δ₁ < δ₀ := half_lt_self hδ₀_pos
      let Bad := {t ∈ Icc δ₁ T | V t 0 ≤ δ_u ∨ ∃ i, V_max ≤ |V t i|}
      have hV_cont_cc : ContinuousOn V (Icc δ₁ T) := fun t ht ↦
        (hαV_d t (lt_of_lt_of_le (by norm_num) (hδ₁_pos.le.trans ht.1))).2.continuousAt
          |>.continuousWithinAt
      have hBad_eq : Bad = {t ∈ Icc δ₁ T | V t 0 ≤ δ_u} ∪
          ⋃ i : Fin 4, {t ∈ Icc δ₁ T | V_max ≤ |V t i|} := by
        ext t; simp only [Bad, mem_union, mem_iUnion, mem_ofPred_eq]; tauto
      have hBad_closed : IsClosed Bad := by
        rw [hBad_eq]
        refine (isClosed_Icc.isClosed_le ((continuous_apply 0).comp_continuousOn hV_cont_cc)
          continuousOn_const).union (isClosed_iUnion_of_finite fun i ↦
            isClosed_Icc.isClosed_le continuousOn_const
              (((continuous_apply i).comp_continuousOn hV_cont_cc).abs))
      have hBad_empty : Bad = ∅ := by
        by_contra hne
        have hBad_ne : Bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        have hBad_bdd : BddBelow Bad := ⟨δ₁, fun _ ht ↦ ht.1.1⟩
        let t₀ := sInf Bad
        have ht₀_mem : t₀ ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
        have hδ₀_le_t₀ : δ₀ ≤ t₀ := by
          refine le_csInf hBad_ne fun t ht ↦ ?_
          by_contra hlt; push Not at hlt
          have ht0 : t ∈ Ioo 0 δ₀ := ⟨hδ₁_pos.trans_le ht.1.1, hlt⟩
          have hp := hδ₀_props t ht0
          rcases ht.2 with h0 | ⟨i, hi⟩
          · linarith [hp.2.2.2.1]
          · linarith [hp.2.2.2.2 i, half_lt_self hV_pos]
        have ht₀_gt : δ₁ < t₀ := hδ₁_lt_δ₀.trans_le hδ₀_le_t₀
        have hco : ∀ t ∈ Ico 0 t₀, 0 < V t 0 ∧ ∀ i, |V t i| < V_max := fun t ht ↦ by
          rcases lt_or_ge t δ₁ with hlt | hge
          · have hb := hδ₀_ball t ⟨ht.1, hlt.trans hδ₁_lt_δ₀⟩
            exact ⟨hb.1, hb.2.2⟩
          · have hnot : t ∉ Bad := fun hm ↦ not_lt_of_ge (csInf_le hBad_bdd hm) ht.2
            simp only [Bad, mem_ofPred_eq, not_and, not_or, not_le, not_exists] at hnot
            have hgood := hnot ⟨hge, ht.2.le.trans ht₀_mem.1.2⟩
            exact ⟨hδu_pos.trans hgood.1, hgood.2⟩
        have hS := step_tail_on_S hε₀ hε₁ hh hsol hg_c1 hq_c1 hE0 hKtop hu_a rfl rfl
          hδ₁_pos hδ₁_lt_δ₀ hδ₀_le ht₀_gt ht₀_mem.1.2 hv_a2 hv_a3 hα0 hαV_d hα_ang hode
          hr_pos hδ₀_props hco
        rcases ht₀_mem.2 with h0 | ⟨i, hi⟩
        · linarith [hS.2.1.2.1]
        · linarith [hS.2.1.2.2 i, half_lt_self hV_pos]
      have hco_T : ∀ t ∈ Ico 0 T, 0 < V t 0 ∧ ∀ i, |V t i| < V_max := fun t ht ↦ by
        rcases lt_or_ge t δ₁ with hlt | hge
        · have hb := hδ₀_ball t ⟨ht.1, hlt.trans hδ₁_lt_δ₀⟩
          exact ⟨hb.1, hb.2.2⟩
        · have hnot : t ∉ Bad := by rw [hBad_empty]; exact notMem_empty t
          simp only [Bad, mem_ofPred_eq, not_and, not_or, not_le, not_exists] at hnot
          have hgood := hnot ⟨hge, ht.2.le⟩
          exact ⟨hδu_pos.trans hgood.1, hgood.2⟩
      have hS := step_tail_on_S hε₀ hε₁ hh hsol hg_c1 hq_c1 hE0 hKtop hu_a rfl rfl
        hδ₁_pos hδ₁_lt_δ₀ hδ₀_le (hδ₁_lt_δ₀.trans_le hδ₀_le) le_rfl hv_a2 hv_a3 hα0 hαV_d hα_ang
        hode hr_pos hδ₀_props hco_T
      refine ⟨hS.1, fun t ht ↦ ?_, hS.2.2⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact ⟨by rw [hα0]; exact hu_a, by rw [hV0]; exact hVa_2du, by rw [hV0]; exact hVa_half⟩
      · rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
        · have hp := hS.1 t ⟨ht_pos, ht_lt⟩
          exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
        · exact hS.2.1
  by_cases hr_all : ∀ s > 0, 0 < α s 1
  · refine ⟨α, false, 0, 0, 0, 0, hα0, hα_d0, hα_lim0, hα_cont_ge0, fun s hs ↦ ?_,
      fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    · have hm := hα_ang s (lt_of_lt_of_le (by norm_num) hs); exact ⟨hm.1, hm.2.1⟩
    · have hgeo_all : IsBondiGeodesicOn g q α (Ioi 0) := by
        rw [isBondiGeodesicOn_iff]
        refine ⟨fun s hs ↦ (hr_all s hs).ne', fun s hs hsin ↦ ?_, fun s hs ↦ ?_,
          fun s hs lam ↦ ?_⟩
        · exact ((isBondiGeodesicOn_iff g q α (Ioo 0 (s + 1))).mp
            (hgood_on (s + 1) (by linarith [mem_Ioi.mp hs]) fun t ht ↦ hr_all t ht.1).2.2
            ).2.1 s ⟨hs, by linarith⟩ hsin
        · exact ((isBondiGeodesicOn_iff g q α (Ioo 0 (s + 1))).mp
            (hgood_on (s + 1) (by linarith [mem_Ioi.mp hs]) fun t ht ↦ hr_all t ht.1).2.2
            ).2.2.1 s ⟨hs, by linarith⟩
        · exact ((isBondiGeodesicOn_iff g q α (Ioo 0 (s + 1))).mp
            (hgood_on (s + 1) (by linarith [mem_Ioi.mp hs]) fun t ht ↦ hr_all t ht.1).2.2
            ).2.2.2 s ⟨hs, by linarith⟩ lam
      have hmono_u : MonotoneOn (fun s ↦ α s 0) (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s hs ↦ ((continuous_apply 0).comp_continuousOn hα_cont_ge0 s hs))
          (fun s hs ↦ by
            rw [interior_Ici] at hs
            exact ((hasDerivAt_pi.mp (((isBondiGeodesicOn_iff g q α (Ioi 0)).mp hgeo_all).2.2.1 s
              hs).1.hasDerivAt) 0).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [interior_Ici] at hs
            have hg := (hgood_on (s + 1) (by linarith [mem_Ioi.mp hs])
              fun t ht ↦ hr_all t ht.1).1 s ⟨hs, by linarith⟩
            have hdeq : deriv (fun τ ↦ α τ 0) s = deriv α s 0 :=
              ((hasDerivAt_pi.mp (((isBondiGeodesicOn_iff g q α (Ioi 0)).mp hgeo_all).2.2.1 s
                hs).1.hasDerivAt) 0).deriv
            rw [hdeq, hg.2.2.2.2.2.1]; linarith [hg.2.2.2.1]
      refine ⟨hgeo_all, hmono_u, fun s hs ↦ ?_⟩
      have hg := (hgood_on (s + 1) (by linarith) fun t ht ↦ hr_all t ht.1).1 s ⟨hs, by linarith⟩
      exact ⟨hg.1, hr_all s hs, hg.2.2.1⟩
  · push Not at hr_all
    obtain ⟨s_bad, hs_bad_pos, hs_bad_le⟩ := hr_all
    let Z := {s ∈ Ici δ₁ | α s 1 ≤ 0}
    have hδ₁_le_bad : δ₁ ≤ s_bad := by
      by_contra hlt; push Not at hlt
      have hlt0 : s_bad < δ₀ := hlt.trans (half_lt_self hδ₀_pos)
      linarith [hδ₀_r s_bad ⟨hs_bad_pos, hlt0⟩]
    have hZ_ne : Z.Nonempty := ⟨s_bad, hδ₁_le_bad, hs_bad_le⟩
    have hZ_bdd : BddBelow Z := ⟨δ₁, fun _ ht ↦ ht.1⟩
    let Δ := sInf Z
    have hα1_cont : ContinuousOn (fun s ↦ α s 1) (Ici δ₁) := fun s hs ↦
      ((continuous_apply 1).continuousAt.comp
        (hαV_d s (lt_of_lt_of_le (by norm_num) (hδ₁_pos.le.trans hs))).1.continuousAt
        ).continuousWithinAt
    have hΔ_mem : Δ ∈ Z := (isClosed_Ici.isClosed_le hα1_cont continuousOn_const).csInf_mem
      hZ_ne hZ_bdd
    have hΔ_pos : 0 < Δ := hδ₁_pos.trans_le hΔ_mem.1
    have hr_pos_Δ : ∀ t ∈ Ioo 0 Δ, 0 < α t 1 := fun t ht ↦ by
      by_contra hle; push Not at hle
      have hdt : δ₁ ≤ t := by
        by_contra hlt; push Not at hlt
        linarith [hδ₀_r t ⟨ht.1, hlt.trans (half_lt_self hδ₀_pos)⟩]
      exact not_lt_of_ge (csInf_le hZ_bdd ⟨hdt, hle⟩) ht.2
    have hαΔ_1 : α Δ 1 = 0 := by
      refine le_antisymm hΔ_mem.2 (ge_of_tendsto ?_
        (eventually_of_mem (Ioo_mem_nhdsLT hΔ_pos) fun t ht ↦ (hr_pos_Δ t ht).le))
      exact ((continuous_apply 1).continuousAt.comp
        ((hαV_d Δ (lt_trans (by norm_num) hΔ_pos)).1.continuousAt)).mono_left nhdsWithin_le_nhds
    have hgΔ := hgood_on Δ hΔ_pos hr_pos_Δ
    let u_next := α Δ 0
    have hu_next : 0 ≤ u_next := (hgΔ.2.1 Δ ⟨hΔ_pos.le, le_rfl⟩).1
    let v_in := V Δ
    have hangΔ := hα_ang Δ (lt_trans (by norm_num) hΔ_pos)
    have hVin_hd : HasDerivAt α v_in Δ := by
      have hb := (hgΔ.2.1 Δ ⟨hΔ_pos.le, le_rfl⟩).2.2
      have hlt0 : |v_in 0| < V_max := (hb 0).trans_lt (half_lt_self hV_pos)
      have hlt1 : |v_in 1| < V_max := (hb 1).trans_lt (half_lt_self hV_pos)
      have hcl := clampBondiVel_eq_self hlt0 hlt1 hangΔ.2.2.1 hangΔ.2.2.2
      exact hcl ▸ (hαV_d Δ (lt_trans (by norm_num) hΔ_pos)).1
    have hVin_lim : Tendsto (deriv α) (𝓝[<] Δ) (𝓝 v_in) := by
      have hcV := (hαV_d Δ (lt_trans (by norm_num) hΔ_pos)).2.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio Δ))
      refine hcV.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hΔ_pos] with t ht
      exact (hgΔ.1 t ht).2.2.2.2.2.1.symm
    have hvin1_neg : v_in 1 < 0 := by
      refine radial_incoming_vel_limit_neg hε₀ hε₁ hh hsol hΔ_pos hV_pos.le hgΔ.2.2
        (fun t ht ↦ ?_) ?_ hαΔ_1 hVin_hd.hasDerivWithinAt hVin_lim
      · have hp := hgΔ.1 t ht
        have hangt := hα_ang t (lt_trans (by norm_num) ht.1)
        refine ⟨hp.1, hr_pos_Δ t ht, ?_, ?_, ?_, ?_⟩
        · rw [hp.2.2.2.2.2.1]
          exact (hp.2.2.2.2.1 0).trans (half_le_self hV_pos.le)
        · rw [hp.2.2.2.2.2.1]
          exact (hp.2.2.2.2.1 1).trans (half_le_self hV_pos.le)
        · rw [hp.2.2.2.2.2.1]; exact hangt.2.2.1
        · rw [hp.2.2.2.2.2.1]; exact hangt.2.2.2
      · exact ((continuous_apply 1).continuousAt.comp
          ((hαV_d Δ (lt_trans (by norm_num) hΔ_pos)).1.continuousAt)).continuousWithinAt
    have hαΔ_vec : α Δ = ![u_next, 0, θ₀, ψ₀] := by
      ext i; fin_cases i <;> simp [u_next, hαΔ_1, hangΔ.1, hangΔ.2.1]
    have hlimΔ := tendsto_bondiQuad_and_geoK_axis (ε := ε) hg_c1 hq_c1 hu_next
      (by
        have hc := ((hαV_d Δ (lt_trans (by norm_num) hΔ_pos)).1.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio Δ)))
        rwa [hαΔ_vec] at hc)
      ((hαV_d Δ (lt_trans (by norm_num) hΔ_pos)).2.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio Δ)))
      (eventually_of_mem (Ioo_mem_nhdsLT hΔ_pos) fun t ht ↦
        ⟨(hgΔ.1 t ht).1, (hr_pos_Δ t ht).le⟩)
    have hE_in : bondiQuadraticForm g q ![u_next, 0, θ₀, ψ₀] v_in = E₀ := by
      have hconst : Tendsto (fun t ↦ bondiQuadraticForm g q (α t) (V t)) (𝓝[<] Δ) (𝓝 E₀) :=
        tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT hΔ_pos) fun t ht ↦ by
          have hp := hgΔ.1 t ht
          have he := hp.2.1; rw [hp.2.2.2.2.2.1] at he; exact he.symm)
      exact tendsto_nhds_unique hlimΔ.1 hconst
    have hK_in : g u_next 0 * (q u_next 0 * v_in 0 + v_in 1) *
        Real.exp ((geoCK ε h / (2 * ε)) * (1 + u_next) ^ (-(2 * ε))) ≤ K_top :=
      le_of_tendsto hlimΔ.2 (eventually_of_mem (Ioo_mem_nhdsLT hΔ_pos) fun t ht ↦ by
        have hp := hgΔ.1 t ht
        simpa [geoK_def, hp.2.2.2.2.2.1] using hp.2.2.2.2.2.2)
    have hv_in0_pos : 0 < v_in 0 := by
      linarith [(hgΔ.2.1 Δ ⟨hΔ_pos.le, le_rfl⟩).2.1, hδu_pos]
    have hY_in : 0 ≤ q u_next 0 * v_in 0 + 2 * v_in 1 := by
      have hg_pos := metricG_pos h u_next 0
      have hEt : -g u_next 0 * v_in 0 * (q u_next 0 * v_in 0 + 2 * v_in 1) = E₀ := by
        rw [← hE_in, bondiQuadraticForm_apply]
        simp only [v_in, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hangΔ.2.2.1, hangΔ.2.2.2, zero_pow two_ne_zero, mul_zero, add_zero]
        ring
      by_contra hlt; push Not at hlt
      have hneg : -g u_next 0 * v_in 0 < 0 := by
        have hm := mul_pos hg_pos hv_in0_pos; linarith only [hm]
      have hprod : 0 < -g u_next 0 * v_in 0 * (q u_next 0 * v_in 0 + 2 * v_in 1) :=
        mul_pos_of_neg_of_neg hneg hlt
      linarith only [hEt, hE0, hprod]
    have hq_u : q u_next 0 = g u_next 0 := by simp [q, g, metricQ_def]
    let v_out := transmitAxisVel g u_next v_in
    have htr := transmitAxisVel_preserves (θ := θ₀) (ψ := ψ₀) (metricG_pos h u_next 0) hq_u
      hangΔ.2.2.1 hangΔ.2.2.2 hvin1_neg hY_in (hE_in.symm ▸ hE0.le)
    have hK_eq : metricG h u_next 0 * (metricQ h u_next 0 * v_out 0 + v_out 1) =
        g u_next 0 * (q u_next 0 * v_in 0 + v_in 1) := htr.2.2.2.2.2.2.2.2.2
    have hvalid_next : ValidAxisState ε h θ₀ ψ₀ E₀ K_top u_next v_out :=
      ⟨hu_next, htr.2.2.1.mp (hE_in.symm ▸ hE0), htr.2.2.2.2.1, htr.2.2.2.2.2.1,
        htr.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.1.trans hE_in, by rw [hK_eq]; exact hK_in⟩
    have hΔ_min_lt : Δ_min < Δ := by
      refine bounce_spacing_gt_min hA hB hΔ_pos (hα_cont_ge0.mono Icc_subset_Ici_self)
        (by simp [hα0]) hαΔ_1 hr_pos_Δ (fun t ht ↦ ?_)
        (fun t ht ↦ (hαV_d t (lt_trans (by norm_num) ht.1)).2) hgΔ.2.2 (fun t ht ↦ ?_)
        hvin1_neg fun hγ s hs hu hr h0 h1 h2 h3 ↦ hacc hγ s hs hu hr h0 h1 h2 h3
      · have hb := (hgΔ.2.1 t ht).2.2
        have hang := hα_ang t (lt_of_lt_of_le (by norm_num) ht.1)
        have hcl := clampBondiVel_eq_self ((hb 0).trans_lt (half_lt_self hV_pos))
          ((hb 1).trans_lt (half_lt_self hV_pos)) hang.2.2.1 hang.2.2.2
        exact hcl ▸ (hαV_d t (lt_of_lt_of_le (by norm_num) ht.1)).1
      · have hp := hgΔ.1 t ht
        have hang := hα_ang t (lt_trans (by norm_num) ht.1)
        exact ⟨hp.1, hp.2.2.2.2.2.1, (hp.2.2.2.2.1 0).trans (half_le_self hV_pos.le),
          (hp.2.2.2.2.1 1).trans (half_le_self hV_pos.le), hang.2.2.1, hang.2.2.2⟩
    refine ⟨α, true, Δ, u_next, v_in, v_out, hα0, hα_d0, hα_lim0, hα_cont_ge0, fun s hs ↦ ?_,
      fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    · have hm := hα_ang s (lt_of_lt_of_le (by norm_num) hs); exact ⟨hm.1, hm.2.1⟩
    · refine ⟨hΔ_min_lt, hgΔ.2.2, ?_, fun s hs ↦ ?_, hαΔ_vec, hVin_hd, hVin_lim,
        hvin1_neg, hangΔ.2.2.1, hangΔ.2.2.2, rfl, hvalid_next⟩
      · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Δ)
          ((continuous_apply 0).comp_continuousOn (hα_cont_ge0.mono Icc_subset_Ici_self))
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact ((hasDerivAt_pi.mp (((isBondiGeodesicOn_iff g q α (Ioo 0 Δ)).mp
              hgΔ.2.2).2.2.1 s hs).1.hasDerivAt) 0).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [interior_Icc] at hs
            have hp := hgΔ.1 s hs
            have hdeq : deriv (fun τ ↦ α τ 0) s = deriv α s 0 :=
              ((hasDerivAt_pi.mp (((isBondiGeodesicOn_iff g q α (Ioo 0 Δ)).mp
                hgΔ.2.2).2.2.1 s hs).1.hasDerivAt) 0).deriv
            rw [hdeq, hp.2.2.2.2.2.1]; linarith [hp.2.2.2.1]
      · have hp := hgΔ.1 s hs
        exact ⟨hp.1, hr_pos_Δ s hs, hp.2.2.1⟩

end Papers.arxiv_2404_19493
