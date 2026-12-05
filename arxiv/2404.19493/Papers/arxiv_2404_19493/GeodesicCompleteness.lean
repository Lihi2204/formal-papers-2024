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
import Papers.arxiv_2404_19493.RadialGeodesicContinuation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Future Causal Geodesic Completeness of the Bondi–Sachs Spacetime

Proves future causal geodesic completeness for classical solutions `h ∈ InSpaceX ε` (`0 < ε < 1`)
of the reduced spherically symmetric Einstein–scalar-field equations, inside
`Papers.«arxiv-2404.19493»`.

## Main declarations

- `future_causal_geodesic_completeness`: global future extension on `[0, ∞)` (for non-radial
  geodesics `L > 0`, or radial geodesics avoiding `r = 0`) and finite-time center arrival at `r = 0`
  with strict incoming velocity limit `v_in 1 < 0` and global piecewise/reflected continuation via
  `transmitAxisVel` preserving causal norm and `geoK` across isolated crossings.

## Source correspondence

Formalizes Section 1 (`\eqref{me}`) and Section 3 (lines 856–861, future causal geodesic
completeness in Theorem `\ref{M}`) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`).
All results hold under standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix NNReal

/-! ### Future causal geodesic completeness (`Theorem 1.1` / Section 3 lines 856–861) -/

private lemma isBondiGeodesicOn_subset {g q : ℝ → ℝ → ℝ} {γ : ℝ → Fin 4 → ℝ} {I J : Set ℝ}
    (hγ : IsBondiGeodesicOn g q γ J) (hIJ : I ⊆ J) : IsBondiGeodesicOn g q γ I := by
  obtain ⟨hr, hp, hd, hg⟩ := (isBondiGeodesicOn_iff g q γ J).mp hγ
  exact (isBondiGeodesicOn_iff g q γ I).mpr
    ⟨fun s hs ↦ hr s (hIJ hs), fun s hs ↦ hp s (hIJ hs),
     fun s hs ↦ hd s (hIJ hs), fun s hs ↦ hg s (hIJ hs)⟩

private lemma radial_incoming_null_u_lb {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hJ_nn : ∀ t ∈ J, 0 ≤ t)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J)
    (hu_nn : ∀ t ∈ J, 0 ≤ γ t 0) (hr0 : 0 < γ 0 1)
    (hv2 : deriv γ 0 2 = 0) (hv3 : deriv γ 0 3 = 0)
    (hnull : metricQ h (γ 0 0) (γ 0 1) * deriv γ 0 0 + 2 * deriv γ 0 1 = 0)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) (γ 0) (deriv γ 0)) :
    ∀ t ∈ J, 2 * (geoK (metricG h) (metricQ h) γ 0 * Real.exp (-(geoCK ε h / (2 * ε)))) ≤
      deriv γ t 0 := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  have hap := geodesic_apriori_on_convex hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ hu_nn hr0 hfc0
  obtain ⟨_, _, hdiff, _⟩ := (isBondiGeodesicOn_iff g q γ J).mp hγ
  let K_lo := geoK g q γ 0 * Real.exp (-(geoCK ε h / (2 * ε)))
  have hKlo_pos : 0 < K_lo := mul_pos hap.2.1 (Real.exp_pos _)
  have hL_zero : ∀ t ∈ J, (γ t 1) ^ 2 * (deriv γ t 2) ^ 2 +
      (γ t 1) ^ 2 * Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 = 0 := fun t ht ↦ by
    have hLc := bondiAngularMomentumSq_conserved hJ hγ ht h0
    rw [bondiAngularMomentumSq_apply, bondiAngularMomentumSq_apply, hv2, hv3] at hLc
    have hr_ne := (hap.2.2.1 t ht).1.ne'
    have h4 : (γ t 1) ^ 4 * ((deriv γ t 2) ^ 2 + Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2) = 0 :=
      by simpa using hLc
    have h2 : (deriv γ t 2) ^ 2 + Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 = 0 :=
      (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 4 hr_ne)
    calc (γ t 1) ^ 2 * (deriv γ t 2) ^ 2 +
          (γ t 1) ^ 2 * Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2
        = (γ t 1) ^ 2 * ((deriv γ t 2) ^ 2 + Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2) := by ring
      _ = 0 := by rw [h2, mul_zero]
  have hE_zero : ∀ t ∈ J,
      g (γ t 0) (γ t 1) * deriv γ t 0 * (q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1) =
        0 := fun t ht ↦ by
    have hEc := bondiQuadraticForm_conserved hg_c1 hq_c1 hJ hγ
      (fun τ hτ ↦ ⟨hu_nn τ hτ, (hap.2.2.1 τ hτ).1.le, (metricG_pos h _ _).ne'⟩) ht h0
    rw [bondiQuadraticForm_apply, bondiQuadraticForm_apply] at hEc
    have hE0 : -g (γ 0 0) (γ 0 1) * q (γ 0 0) (γ 0 1) * (deriv γ 0 0) ^ 2 -
        2 * g (γ 0 0) (γ 0 1) * deriv γ 0 0 * deriv γ 0 1 +
        (γ 0 1) ^ 2 * (deriv γ 0 2) ^ 2 +
        (γ 0 1) ^ 2 * Real.sin (γ 0 2) ^ 2 * (deriv γ 0 3) ^ 2 = 0 := by
      rw [hv2, hv3]
      have h0eq : -g (γ 0 0) (γ 0 1) * q (γ 0 0) (γ 0 1) * (deriv γ 0 0) ^ 2 -
          2 * g (γ 0 0) (γ 0 1) * deriv γ 0 0 * deriv γ 0 1 =
          -g (γ 0 0) (γ 0 1) * deriv γ 0 0 *
            (q (γ 0 0) (γ 0 1) * deriv γ 0 0 + 2 * deriv γ 0 1) := by ring
      rw [zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, add_zero, h0eq, hnull, mul_zero]
    linarith [hL_zero t ht, hE0,
      show g (γ t 0) (γ t 1) * deriv γ t 0 *
        (q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1) =
        -(-g (γ t 0) (γ t 1) * q (γ t 0) (γ t 1) * (deriv γ t 0) ^ 2 -
          2 * g (γ t 0) (γ t 1) * deriv γ t 0 * deriv γ t 1) from by ring]
  let Y := fun t ↦ q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1
  have hY_cont : ContinuousOn Y J := by
    have hcont_γ : ContinuousOn γ J := fun t ht ↦ (hdiff t ht).1.continuousAt.continuousWithinAt
    have hcont_v : ContinuousOn (deriv γ) J :=
      fun t ht ↦ (hdiff t ht).2.continuousAt.continuousWithinAt
    have hcont_ur : ContinuousOn (fun t ↦ (γ t 0, γ t 1)) J :=
      ((continuous_apply 0).comp_continuousOn hcont_γ).prodMk
        ((continuous_apply 1).comp_continuousOn hcont_γ)
    have hcont_q := hq_c1.continuousOn.comp hcont_ur
      fun t ht ↦ ⟨hu_nn t ht, (hap.2.2.1 t ht).1.le⟩
    exact (hcont_q.mul ((continuous_apply 0).comp_continuousOn hcont_v)).add
      (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hcont_v))
  have hY_dich : ∀ t ∈ J, Y t = 0 ∨ K_lo ≤ Y t := fun t ht ↦ by
    have hg_pos : 0 < g (γ t 0) (γ t 1) := metricG_pos h _ _
    have hprod := hE_zero t ht
    rcases mul_eq_zero.mp hprod with hgu | hYt
    · have hu0 : deriv γ t 0 = 0 := (mul_eq_zero.mp hgu).resolve_left hg_pos.ne'
      right
      have hK_eq : geoK g q γ t = g (γ t 0) (γ t 1) * (Y t / 2) := by
        dsimp only [Y]; rw [geoK_def, hu0]; ring
      have hg_le1 : g (γ t 0) (γ t 1) ≤ 1 := metricG_le_one h _ (hap.2.2.1 t ht).1.le
      have hK_ge : K_lo ≤ geoK g q γ t := (hap.2.2.1 t ht).2.2.2.2.2.1
      have hY_nn : 0 ≤ Y t := ((isFutureCausalBondiVec_iff g q _ _).mp (hap.2.2.1 t ht).2.1).2.2.1
      have hY_ge : 2 * K_lo ≤ Y t := by nlinarith
      linarith
    · left; exact hYt
  have hY_zero : ∀ t ∈ J, Y t = 0 := fun t ht ↦ by
    by_contra hne
    have hge : K_lo ≤ Y t := (hY_dich t ht).resolve_left hne
    have hsub_J : Set.uIcc 0 t ⊆ J := hJ.ordConnected.uIcc_subset h0 ht
    have hmem_uIcc : K_lo / 2 ∈ Set.uIcc (Y 0) (Y t) := by
      refine Set.mem_uIcc.mpr (Or.inl ⟨?_, ?_⟩)
      · dsimp only [Y]; rw [hnull]; linarith
      · linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc (hY_cont.mono hsub_J) hmem_uIcc
    rcases hY_dich c (hsub_J hc_mem) with hc0 | hcK
    · linarith
    · linarith
  intro t ht
  have hK_ge : K_lo ≤ geoK g q γ t := (hap.2.2.1 t ht).2.2.2.2.2.1
  have hK_eq : 2 * geoK g q γ t = g (γ t 0) (γ t 1) * q (γ t 0) (γ t 1) * deriv γ t 0 := by
    have hy0 := hY_zero t ht; dsimp only [Y] at hy0
    have hr1 : deriv γ t 1 = -(q (γ t 0) (γ t 1) * deriv γ t 0) / 2 := by linarith
    rw [geoK_def, hr1]; ring
  have hbd := metricG_and_metricQ_bounds hε₀ hε₁ hh (hu_nn t ht) (hap.2.2.1 t ht).1.le
  have hgq_le1 : g (γ t 0) (γ t 1) * q (γ t 0) (γ t 1) ≤ 1 := by
    nlinarith [hbd.2.1, hbd.2.2.2, hk_pos.le.trans hbd.1]
  have hu'_nn := (hap.2.2.1 t ht).2.2.1
  nlinarith

private lemma future_causal_geodesic_mode0 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {x₀ v₀ : Fin 4 → ℝ} (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 < x₀ 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) x₀ v₀)
    (hv2 : v₀ 2 = 0) (hv3 : v₀ 3 = 0) :
    (∃ γ : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
        IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ici 0) ∧
        ∀ s ≥ 0, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s)) ∨
    (∃ (s₀ : ℝ) (γ : ℝ → Fin 4 → ℝ), 0 < s₀ ∧ γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
        IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ico 0 s₀) ∧
        (∀ s ∈ Ico 0 s₀, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s)) ∧
        γ s₀ = ![γ s₀ 0, 0, x₀ 2, x₀ 3] ∧
        ContinuousWithinAt γ (Iic s₀) s₀ ∧
        Tendsto (fun s ↦ γ s 0) (𝓝[<] s₀) (𝓝 (γ s₀ 0)) ∧
        Tendsto (fun s ↦ γ s 1) (𝓝[<] s₀) (𝓝 0) ∧
        BddAbove ((fun s ↦ |γ s 0|) '' Ico 0 s₀) ∧
        (∀ i : Fin 4, BddAbove ((fun s ↦ |deriv γ s i|) '' Ico 0 s₀)) ∧
        ∃ (v_in : Fin 4 → ℝ) (γ_out : ℝ → Fin 4 → ℝ),
          HasDerivWithinAt γ v_in (Iic s₀) s₀ ∧
          Tendsto (deriv γ) (𝓝[<] s₀) (𝓝 v_in) ∧
          v_in 1 < 0 ∧ v_in 2 = 0 ∧ v_in 3 = 0 ∧
          let v_out := transmitAxisVel (metricG h) (γ s₀ 0) v_in
          γ_out s₀ = ![γ s₀ 0, 0, x₀ 2, x₀ 3] ∧
          ContinuousOn γ_out (Ici s₀) ∧
          HasDerivWithinAt γ_out v_out (Ici s₀) s₀ ∧
          Tendsto (deriv γ_out) (𝓝[>] s₀) (𝓝 v_out) ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h) ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_out ∧
          0 < v_out 1 ∧ v_out 2 = 0 ∧ v_out 3 = 0 ∧
          bondiQuadraticForm (metricG h) (metricQ h) ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_out =
            bondiQuadraticForm (metricG h) (metricQ h) ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_in ∧
          metricG h (γ s₀ 0) 0 * (metricQ h (γ s₀ 0) 0 * v_out 0 + v_out 1) =
            metricG h (γ s₀ 0) 0 * (metricQ h (γ s₀ 0) 0 * v_in 0 + v_in 1) ∧
          MonotoneOn (fun s ↦ γ_out s 0) (Ici s₀) ∧
          (∀ s ≥ s₀, 0 ≤ γ_out s 0 ∧ 0 ≤ γ_out s 1 ∧
            γ_out s 2 = x₀ 2 ∧ γ_out s 3 = x₀ 3) ∧
          IsBondiGeodesicOn (metricG h) (metricQ h) γ_out {s ∈ Ioi s₀ | 0 < γ_out s 1} ∧
          (∀ s ∈ Ioi s₀, 0 < γ_out s 1 →
            IsFutureCausalBondiVec (metricG h) (metricQ h) (γ_out s) (deriv γ_out s)) ∧
          (∀ T ≥ s₀, Set.Finite {s ∈ Icc s₀ T | γ_out s 1 = 0}) ∧
          (∀ t > s₀, γ_out t 1 = 0 →
            ∃ v_t_in : Fin 4 → ℝ,
              HasDerivWithinAt γ_out v_t_in (Iic t) t ∧
              Tendsto (deriv γ_out) (𝓝[<] t) (𝓝 v_t_in) ∧
              v_t_in 1 < 0 ∧ v_t_in 2 = 0 ∧ v_t_in 3 = 0 ∧
              let v_t_out := transmitAxisVel (metricG h) (γ_out t 0) v_t_in
              HasDerivWithinAt γ_out v_t_out (Ici t) t ∧
              Tendsto (deriv γ_out) (𝓝[>] t) (𝓝 v_t_out) ∧
              IsFutureCausalBondiVec (metricG h) (metricQ h)
                ![γ_out t 0, 0, x₀ 2, x₀ 3] v_t_out ∧
              0 < v_t_out 1 ∧ v_t_out 2 = 0 ∧ v_t_out 3 = 0 ∧
              bondiQuadraticForm (metricG h) (metricQ h) ![γ_out t 0, 0, x₀ 2, x₀ 3] v_t_out =
                bondiQuadraticForm (metricG h) (metricQ h) ![γ_out t 0, 0, x₀ 2, x₀ 3] v_t_in ∧
              metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_out 0 + v_t_out 1) =
                metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_in 0 + v_t_in 1))) := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  obtain ⟨hE0, hv0_nn, hY0_nn, hv0_ne⟩ := (isFutureCausalBondiVec_iff g q x₀ v₀).mp hfc0
  rcases eq_or_lt_of_le hv0_nn with hv0_z | hv0_pos
  · exact Or.inl
      (radial_outgoing_null_geodesic hε₀ hε₁ hh hsol hx₀_u hx₀_r hfc0 hv0_z.symm hv2 hv3)
  · let K₀ := g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + v₀ 1)
    have hpole0 : Real.sin (x₀ 2) = 0 → v₀ 3 = 0 := fun _ ↦ hv3
    have hK0_pos := geo_K0_pos_of_futureCausal hε₀ hε₁ hh hx₀_u hx₀_r hfc0 hpole0
    let K_top := K₀ * Real.exp (geoCK ε h / (2 * ε))
    let K_lo := K₀ * Real.exp (-(geoCK ε h / (2 * ε)))
    have hK0_le : K₀ ≤ K_top :=
      le_mul_of_one_le_right hK0_pos.le (Real.one_le_exp (div_nonneg hCK_nn (by positivity)))
    have hK_top_pos : 0 < K_top := hK0_pos.trans_le hK0_le
    have hKlo_pos : 0 < K_lo := mul_pos hK0_pos (Real.exp_pos _)
    have hKlo_le : K_lo ≤ K₀ := mul_le_of_le_one_right hK0_pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hCK_nn (by positivity))))
    let V0_bd := (2 / k ^ 2) * K_top
    let V1_bd := (1 / k + 2 / k ^ 2) * K_top
    let V_max := 2 * max V0_bd V1_bd + 2
    have hV_pos : 0 < V_max := by dsimp only [V_max, V0_bd, V1_bd]; positivity
    have hbd0 := metricG_and_metricQ_bounds hε₀ hε₁ hh hx₀_u hx₀_r.le
    have hg0_pos : 0 < g (x₀ 0) (x₀ 1) := hk_pos.trans_le hbd0.1
    have hq0_pos : 0 < q (x₀ 0) (x₀ 1) := hk_pos.trans_le hbd0.2.2.1
    have hv0_0_bd : v₀ 0 ≤ V0_bd := by
      have h1 : k ^ 2 ≤ g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) := by nlinarith [hbd0.1, hbd0.2.2.1]
      have h2 : g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) * v₀ 0 ≤ 2 * K₀ := by
        have : 2 * K₀ - g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) * v₀ 0 =
            g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1) := by dsimp only [K₀]; ring
        nlinarith [mul_nonneg hg0_pos.le hY0_nn]
      rw [show V0_bd = (2 / k ^ 2) * K_top from rfl, div_mul_eq_mul_div,
        le_div_iff₀ (sq_pos_of_pos hk_pos)]
      nlinarith
    have hv0_1_bd : |v₀ 1| ≤ V1_bd := by
      have h1 : v₀ 1 = K₀ / g (x₀ 0) (x₀ 1) - q (x₀ 0) (x₀ 1) * v₀ 0 := by
        dsimp only [K₀]; field_simp [hg0_pos.ne']; ring
      rw [h1]
      have ht1 : |K₀ / g (x₀ 0) (x₀ 1)| ≤ (1 / k) * K₀ := by
        rw [abs_div, abs_of_pos hK0_pos, abs_of_pos hg0_pos, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left hK0_pos.le hk_pos hbd0.1
      have ht2 : |q (x₀ 0) (x₀ 1) * v₀ 0| ≤ V0_bd := by
        rw [abs_mul, abs_of_pos hq0_pos, abs_of_pos hv0_pos]
        exact (mul_le_of_le_one_left hv0_pos.le hbd0.2.2.2).trans hv0_0_bd
      exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans
        (by dsimp only [V1_bd, V0_bd]; nlinarith [one_div_pos.mpr hk_pos])
    have hV0 : ∀ i, |v₀ i| ≤ V_max / 2 := fun i ↦ by
      fin_cases i
      · change |v₀ 0| ≤ V_max / 2
        rw [abs_of_pos hv0_pos]
        exact hv0_0_bd.trans (by dsimp only [V_max]; linarith [le_max_left V0_bd V1_bd])
      · change |v₀ 1| ≤ V_max / 2
        exact hv0_1_bd.trans (by dsimp only [V_max]; linarith [le_max_right V0_bd V1_bd])
      · change |v₀ 2| ≤ V_max / 2; rw [hv2, abs_zero]; positivity
      · change |v₀ 3| ≤ V_max / 2; rw [hv3, abs_zero]; positivity
    have hV_bound : ∀ s ≥ 0, ∃ δ_u > 0, (∀ (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ),
        Convex ℝ J → (0 : ℝ) ∈ J → (∀ t ∈ J, t ∈ Icc 0 s) →
        IsBondiGeodesicOn g q γ J → γ 0 = x₀ → deriv γ 0 = v₀ →
        (∀ t ∈ J, 0 ≤ γ t 0 ∧ 0 < γ t 1) →
        ∀ t ∈ J, (∀ i, |deriv γ t i| ≤ V_max / 2) ∧ 2 * δ_u ≤ deriv γ t 0 ∧
          ((0 : Fin 3) = 1 → 2 * (1 : ℝ) ≤ γ t 1) ∧
          ((0 : Fin 3) = 2 → 2 * (1 : ℝ) ≤ γ t 1 ∧ 2 * (1 : ℝ) ≤ |Real.sin (γ t 2)|)) := by
      intro s hs
      have hδu_exists : ∃ δ_u > 0, ∀ (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ),
          Convex ℝ J → (0 : ℝ) ∈ J → (∀ t ∈ J, t ∈ Icc 0 s) →
          IsBondiGeodesicOn g q γ J → γ 0 = x₀ → deriv γ 0 = v₀ →
          (∀ t ∈ J, 0 ≤ γ t 0 ∧ 0 < γ t 1) →
          ∀ t ∈ J, 2 * δ_u ≤ deriv γ t 0 := by
        rcases eq_or_lt_of_le hY0_nn with hY0_z | hY0_pos
        · refine ⟨K_lo, hKlo_pos, fun J γ hJ h0 hJ_sub hγ hγ0 hdγ0 hdom t ht ↦ ?_⟩
          have hu_nn : ∀ τ ∈ J, 0 ≤ γ τ 0 := fun τ hτ ↦ (hdom τ hτ).1
          have hr0 : 0 < γ 0 1 := hγ0 ▸ hx₀_r
          have hfc_γ0 : IsFutureCausalBondiVec g q (γ 0) (deriv γ 0) := by
            rw [hγ0, hdγ0]; exact hfc0
          have hlb := radial_incoming_null_u_lb hε₀ hε₁ hh hsol hJ h0
            (fun τ hτ ↦ (hJ_sub τ hτ).1) hγ hu_nn hr0
            (hdγ0 ▸ hv2) (hdγ0 ▸ hv3) (by rw [hγ0, hdγ0]; exact hY0_z.symm) hfc_γ0 t ht
          rw [geoK_def] at hlb
          simpa only [hγ0, hdγ0] using hlb
        · have hE_neg : 0 < -bondiQuadraticForm g q x₀ v₀ := by
            rw [bondiQuadraticForm_apply, hv2, hv3]
            have hEeq : -(-g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) * (v₀ 0) ^ 2 -
                2 * g (x₀ 0) (x₀ 1) * v₀ 0 * v₀ 1 +
                (x₀ 1) ^ 2 * 0 ^ 2 + (x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * 0 ^ 2) =
                g (x₀ 0) (x₀ 1) * v₀ 0 * (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1) := by ring
            rw [hEeq]
            exact mul_pos (mul_pos hg0_pos hv0_pos) hY0_pos
          let δ_u := (-bondiQuadraticForm g q x₀ v₀ * k) / (4 * K_top)
          have hδu_pos : 0 < δ_u := by dsimp only [δ_u]; positivity
          refine ⟨δ_u, hδu_pos, fun J γ hJ h0 hJ_sub hγ hγ0 hdγ0 hdom t ht ↦ ?_⟩
          have hu_nn : ∀ τ ∈ J, 0 ≤ γ τ 0 := fun τ hτ ↦ (hdom τ hτ).1
          have hr0 : 0 < γ 0 1 := hγ0 ▸ hx₀_r
          have hfc_γ0 : IsFutureCausalBondiVec g q (γ 0) (deriv γ 0) := by
            rw [hγ0, hdγ0]; exact hfc0
          have hap := geodesic_apriori_on_convex hε₀ hε₁ hh hsol hJ h0
            (fun τ hτ ↦ (hJ_sub τ hτ).1) hγ hu_nn hr0 hfc_γ0
          obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
          have hEc := bondiQuadraticForm_conserved hg_c1 hq_c1 hJ hγ
            (fun τ hτ ↦ ⟨hu_nn τ hτ, (hap.2.2.1 τ hτ).1.le, (metricG_pos h _ _).ne'⟩) ht h0
          have hLc := bondiAngularMomentumSq_conserved hJ hγ ht h0
          rw [bondiAngularMomentumSq_apply, bondiAngularMomentumSq_apply, hγ0, hdγ0,
            hv2, hv3] at hLc
          have h2 : (deriv γ t 2) ^ 2 + Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 = 0 :=
            (mul_eq_zero.mp (by simpa using hLc)).resolve_left
              (pow_ne_zero 4 (hap.2.2.1 t ht).1.ne')
          have hL0 : (γ t 1) ^ 2 * (deriv γ t 2) ^ 2 +
              (γ t 1) ^ 2 * Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 = 0 := by
            calc (γ t 1) ^ 2 * (deriv γ t 2) ^ 2 +
                  (γ t 1) ^ 2 * Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2
                = (γ t 1) ^ 2 * ((deriv γ t 2) ^ 2 + Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2) :=
                  by ring
              _ = 0 := by rw [h2, mul_zero]
          rw [bondiQuadraticForm_apply, bondiQuadraticForm_apply] at hEc
          have hEt : g (γ t 0) (γ t 1) * deriv γ t 0 *
              (q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1) =
              -bondiQuadraticForm g q x₀ v₀ := by
            rw [bondiQuadraticForm_apply, ← hγ0, ← hdγ0]; linarith [hL0]
          have hK_le : geoK g q γ t ≤ K_top := by
            have h1 := (hap.2.2.1 t ht).2.2.2.2.2.2.1
            rw [geoK_def, geoK_def] at h1
            have hK0eq :
                g (γ 0 0) (γ 0 1) * (q (γ 0 0) (γ 0 1) * deriv γ 0 0 + deriv γ 0 1) = K₀ := by
              simp [hγ0, hdγ0, K₀]
            rw [hK0eq] at h1
            rw [geoK_def]; exact h1
          have hbd_t := metricG_and_metricQ_bounds hε₀ hε₁ hh (hu_nn t ht) (hap.2.2.1 t ht).1.le
          have hg_t : k ≤ g (γ t 0) (γ t 1) := hbd_t.1
          have hq_t : 0 ≤ q (γ t 0) (γ t 1) := hk_pos.le.trans hbd_t.2.2.1
          have hu'_nn : 0 ≤ deriv γ t 0 := (hap.2.2.1 t ht).2.2.1
          let Y_t := q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1
          have hY_le : g (γ t 0) (γ t 1) * Y_t ≤ 2 * K_top := by
            have hdiff : 2 * geoK g q γ t - g (γ t 0) (γ t 1) * Y_t =
                g (γ t 0) (γ t 1) * q (γ t 0) (γ t 1) * deriv γ t 0 := by
              dsimp only [Y_t]; rw [geoK_def]; ring
            have hnonneg : 0 ≤ g (γ t 0) (γ t 1) * q (γ t 0) (γ t 1) * deriv γ t 0 :=
              mul_nonneg (mul_nonneg (hk_pos.le.trans hg_t) hq_t) hu'_nn
            linarith [hK_le]
          have hE_ge_k : -bondiQuadraticForm g q x₀ v₀ * k ≤
              2 * K_top * (g (γ t 0) (γ t 1) * deriv γ t 0) := by
            have h1 : -bondiQuadraticForm g q x₀ v₀ =
                deriv γ t 0 * (g (γ t 0) (γ t 1) * Y_t) := by
              dsimp only [Y_t]; linarith [hEt]
            have h2 : deriv γ t 0 * (g (γ t 0) (γ t 1) * Y_t) ≤
                deriv γ t 0 * (2 * K_top) :=
              mul_le_mul_of_nonneg_left hY_le hu'_nn
            have h3 : (deriv γ t 0 * (2 * K_top)) * k ≤
                (deriv γ t 0 * (2 * K_top)) * g (γ t 0) (γ t 1) :=
              mul_le_mul_of_nonneg_left hg_t (mul_nonneg hu'_nn (by positivity))
            have h4 : -bondiQuadraticForm g q x₀ v₀ * k ≤
                (deriv γ t 0 * (2 * K_top)) * k :=
              mul_le_mul_of_nonneg_right (h1.symm ▸ h2) hk_pos.le
            exact (h4.trans h3).trans_eq (by ring)
          have h2δ : 2 * δ_u * (2 * K_top) = -bondiQuadraticForm g q x₀ v₀ * k := by
            dsimp only [δ_u]; field_simp [hK_top_pos.ne']; ring
          have hg_le1 : g (γ t 0) (γ t 1) ≤ 1 := hbd_t.2.1
          have hgd_le : g (γ t 0) (γ t 1) * deriv γ t 0 ≤ deriv γ t 0 :=
            mul_le_of_le_one_left hu'_nn hg_le1
          have h2Kd : 2 * K_top * (g (γ t 0) (γ t 1) * deriv γ t 0) ≤ 2 * K_top * deriv γ t 0 :=
            mul_le_mul_of_nonneg_left hgd_le (by positivity)
          have h2δ_le : 2 * δ_u * (2 * K_top) ≤ deriv γ t 0 * (2 * K_top) :=
            h2δ.symm ▸ hE_ge_k.trans (h2Kd.trans_eq (mul_comm _ _))
          exact le_of_mul_le_mul_right h2δ_le (by positivity)
      obtain ⟨δ_u, hδu_pos, hδu_prop⟩ := hδu_exists
      refine ⟨δ_u, hδu_pos, fun J γ hJ h0 hJ_sub hγ hγ0 hdγ0 hdom t ht ↦ ?_⟩
      have hu_nn : ∀ τ ∈ J, 0 ≤ γ τ 0 := fun τ hτ ↦ (hdom τ hτ).1
      have hr0 : 0 < γ 0 1 := hγ0 ▸ hx₀_r
      have hfc_γ0 : IsFutureCausalBondiVec g q (γ 0) (deriv γ 0) := by
        rw [hγ0, hdγ0]; exact hfc0
      have hap := geodesic_apriori_on_convex hε₀ hε₁ hh hsol hJ h0
        (fun τ hτ ↦ (hJ_sub τ hτ).1) hγ hu_nn hr0 hfc_γ0
      have hK_le : geoK g q γ t ≤ K_top := by
        have h1 := (hap.2.2.1 t ht).2.2.2.2.2.2.1
        rw [geoK_def, geoK_def] at h1
        have hK0eq : g (γ 0 0) (γ 0 1) * (q (γ 0 0) (γ 0 1) * deriv γ 0 0 + deriv γ 0 1) = K₀ := by
          simp [hγ0, hdγ0, K₀]
        rw [hK0eq] at h1
        rw [geoK_def]; exact h1
      have hLc := bondiAngularMomentumSq_conserved hJ hγ ht h0
      rw [bondiAngularMomentumSq_apply, bondiAngularMomentumSq_apply, hγ0, hdγ0, hv2, hv3] at hLc
      have h2 : (deriv γ t 2) ^ 2 + Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 = 0 :=
        (mul_eq_zero.mp (by simpa using hLc)).resolve_left (pow_ne_zero 4 (hap.2.2.1 t ht).1.ne')
      have hv2_t : deriv γ t 2 = 0 := by
        have hsq_nn : 0 ≤ Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 := by positivity
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hv3_t : deriv γ t 3 = 0 := by
        obtain ⟨_, hpole, _, _⟩ := (isBondiGeodesicOn_iff g q γ J).mp hγ
        by_cases hsin : Real.sin (γ t 2) = 0
        · exact hpole t ht hsin
        · have hsq3 : Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 = 0 := by
            rw [hv2_t, zero_pow two_ne_zero, zero_add] at h2; exact h2
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq3).resolve_left (pow_ne_zero 2 hsin))
      refine ⟨fun i ↦ ?_, hδu_prop J γ hJ h0 hJ_sub hγ hγ0 hdγ0 hdom t ht,
        fun h01 ↦ absurd h01 (by decide), fun h02 ↦ absurd h02 (by decide)⟩
      fin_cases i
      · change |deriv γ t 0| ≤ V_max / 2
        rw [abs_of_nonneg (hap.2.2.1 t ht).2.2.1]
        have hle := (hap.2.2.1 t ht).2.2.2.2.2.2.2.2.1
        have h1 : deriv γ t 0 ≤ V0_bd :=
          hle.trans (mul_le_mul_of_nonneg_left hK_le (by positivity))
        have h2' : V0_bd ≤ V_max / 2 := by
          dsimp only [V_max, V0_bd]; linarith [le_max_left V0_bd V1_bd]
        exact h1.trans h2'
      · change |deriv γ t 1| ≤ V_max / 2
        have hle := (hap.2.2.1 t ht).2.2.2.2.2.2.2.2.2
        have h1 : |deriv γ t 1| ≤ V1_bd :=
          hle.trans (mul_le_mul_of_nonneg_left hK_le (by positivity))
        have h2' : V1_bd ≤ V_max / 2 := by
          dsimp only [V_max, V1_bd]; linarith [le_max_right V0_bd V1_bd]
        exact h1.trans h2'
      · change |deriv γ t 2| ≤ V_max / 2; rw [hv2_t, abs_zero]; positivity
      · change |deriv γ t 3| ≤ V_max / 2; rw [hv3_t, abs_zero]; positivity
    obtain ⟨γ, V, hγ0, hV_init, hγd, hboot⟩ :=
      geodesic_clamped_bootstrap hε₀ hε₁ hh hsol hx₀_u hx₀_r hV_pos one_pos one_pos hV0 0
        ⟨fun _ ↦ ⟨hv2, hv3⟩, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        hV_bound
    by_cases hr_all : ∀ s ≥ 0, 0 < γ s 1
    · have hgd : ∀ s ≥ 0, 0 ≤ γ s 0 ∧ IsBondiGeodesicOn g q γ (Icc 0 s) ∧
          (∀ t ∈ Icc 0 s, deriv γ t = V t ∧ |V t 0| < V_max ∧ |V t 1| < V_max ∧
            |V t 2| < V_max ∧ |V t 3| < V_max) := fun s hs ↦ by
        have hb := hboot s hs (fun t ht ↦ hr_all t ht.1)
        exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
      have hderiv0 : deriv γ 0 = v₀ :=
        ((hgd 0 le_rfl).2.2 0 ⟨le_rfl, le_rfl⟩).1.trans hV_init
      have hgeo_Ici : IsBondiGeodesicOn g q γ (Ici 0) := by
        rw [isBondiGeodesicOn_iff]
        refine ⟨fun s hs ↦ (hr_all s hs).ne', fun s hs hsin ↦ ?_,
          fun s hs ↦ ((isBondiGeodesicOn_iff g q γ (Icc 0 (s + 1))).mp
            (hgd (s + 1) (by linarith [mem_Ici.mp hs])).2.1).2.2.1 s ⟨hs, by linarith⟩,
          fun s hs lam ↦ ((isBondiGeodesicOn_iff g q γ (Icc 0 (s + 1))).mp
            (hgd (s + 1) (by linarith [mem_Ici.mp hs])).2.1).2.2.2 s ⟨hs, by linarith⟩ lam⟩
        exact ((isBondiGeodesicOn_iff g q γ (Icc 0 (s + 1))).mp
          (hgd (s + 1) (by linarith [mem_Ici.mp hs])).2.1).2.1 s ⟨hs, by linarith⟩ hsin
      have hap := geodesic_apriori_on_convex hε₀ hε₁ hh hsol (convex_Ici 0) (mem_Ici.mpr le_rfl)
        (fun _ hs ↦ hs) hgeo_Ici (fun s hs ↦ (hgd s hs).1) (hγ0 ▸ hx₀_r)
        (by rw [hγ0, hderiv0]; exact hfc0)
      exact Or.inl ⟨γ, hγ0, hderiv0, hgeo_Ici, fun s hs ↦
        ⟨(hgd s hs).1, hr_all s hs, (hap.2.2.1 s hs).2.1⟩⟩
    · push Not at hr_all
      obtain ⟨s_bad, hs_bad_nn, hs_bad_r⟩ := hr_all
      let Z := {s ∈ Ici (0 : ℝ) | γ s 1 ≤ 0}
      have hZ_ne : Z.Nonempty := ⟨s_bad, hs_bad_nn, hs_bad_r⟩
      have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
      let s₀ := sInf Z
      have hγ_cont : ContinuousOn (fun t ↦ γ t 1) (Ici 0) := fun t ht ↦
        ((hasDerivAt_pi.mp (hγd t (lt_of_lt_of_le (by norm_num) ht)).1)
          1).continuousAt.continuousWithinAt
      have hs₀_mem : s₀ ∈ Z := (isClosed_Ici.isClosed_le hγ_cont continuousOn_const).csInf_mem
        hZ_ne hZ_bdd
      have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h0 ↦ by
        have := hs₀_mem.2; rw [← h0, hγ0] at this; linarith
      have hr_pos_before : ∀ t ∈ Ico 0 s₀, 0 < γ t 1 := fun t ht ↦ by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hZ_bdd ⟨ht.1, hle⟩) ht.2
      have hγs0_r : γ s₀ 1 = 0 := by
        refine le_antisymm hs₀_mem.2 (ge_of_tendsto ?_
          (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun t ht ↦ (hr_pos_before t ht).le))
        exact (((hasDerivAt_pi.mp (hγd s₀ (lt_of_lt_of_le (by norm_num) hs₀_mem.1)).1)
          1).continuousAt).mono_left nhdsWithin_le_nhds
      have hgd_cc : ∀ s ∈ Ico 0 s₀, 0 ≤ γ s 0 ∧ IsBondiGeodesicOn g q γ (Icc 0 s) ∧
          (∀ t ∈ Icc 0 s, deriv γ t = V t ∧ |V t 0| < V_max ∧ |V t 1| < V_max ∧
            |V t 2| < V_max ∧ |V t 3| < V_max) := fun s hs ↦ by
        have hb := hboot s hs.1 (fun t ht ↦ hr_pos_before t ⟨ht.1, ht.2.trans_lt hs.2⟩)
        exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
      have hγ_ang : ∀ s ∈ Ico 0 s₀, γ s 2 = x₀ 2 ∧ γ s 3 = x₀ 3 := fun s hs ↦ by
        have hb := hboot s hs.1 (fun t ht ↦ hr_pos_before t ⟨ht.1, ht.2.trans_lt hs.2⟩)
        have hm0 := hb.2.2.2.1 rfl s ⟨hs.1, le_rfl⟩
        exact ⟨hm0.1, hm0.2.1⟩
      have hderiv0 : deriv γ 0 = v₀ :=
        ((hgd_cc 0 ⟨le_rfl, hs₀_pos⟩).2.2 0 ⟨le_rfl, le_rfl⟩).1.trans hV_init
      have hgeo_Ico : IsBondiGeodesicOn g q γ (Ico 0 s₀) := by
        rw [isBondiGeodesicOn_iff]
        refine ⟨fun s hs ↦ (hr_pos_before s hs).ne', fun s hs hsin ↦ ?_, fun s hs ↦ ?_,
          fun s hs lam ↦ ?_⟩
        · exact ((isBondiGeodesicOn_iff g q γ (Icc 0 s)).mp
            (hgd_cc s hs).2.1).2.1 s ⟨hs.1, le_rfl⟩ hsin
        · exact ((isBondiGeodesicOn_iff g q γ (Icc 0 s)).mp
            (hgd_cc s hs).2.1).2.2.1 s ⟨hs.1, le_rfl⟩
        · exact ((isBondiGeodesicOn_iff g q γ (Icc 0 s)).mp
            (hgd_cc s hs).2.1).2.2.2 s ⟨hs.1, le_rfl⟩ lam
      have hap_Ico := geodesic_apriori_on_convex hε₀ hε₁ hh hsol (convex_Ico 0 s₀)
        ⟨le_rfl, hs₀_pos⟩ (fun _ hs ↦ hs.1) hgeo_Ico (fun s hs ↦ (hgd_cc s hs).1) (hγ0 ▸ hx₀_r)
        (by rw [hγ0, hderiv0]; exact hfc0)
      have hγs0_c : ContinuousAt γ s₀ :=
        (hγd s₀ (lt_of_lt_of_le (by norm_num) hs₀_mem.1)).1.continuousAt
      have hγs0_2 : γ s₀ 2 = x₀ 2 := tendsto_nhds_unique
        (((continuous_apply 2).continuousAt.comp hγs0_c).mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun t ht ↦
          (hγ_ang t ht).1.symm))
      have hγs0_3 : γ s₀ 3 = x₀ 3 := tendsto_nhds_unique
        (((continuous_apply 3).continuousAt.comp hγs0_c).mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun t ht ↦
          (hγ_ang t ht).2.symm))
      have hγs0_vec : γ s₀ = ![γ s₀ 0, 0, x₀ 2, x₀ 3] := by
        ext i; fin_cases i <;> simp [hγs0_r, hγs0_2, hγs0_3]
      have hγ_cwa : ContinuousWithinAt γ (Iic s₀) s₀ := hγs0_c.continuousWithinAt
      have hlim_u : Tendsto (fun s ↦ γ s 0) (𝓝[<] s₀) (𝓝 (γ s₀ 0)) :=
        ((continuous_apply 0).continuousAt.comp hγs0_c).mono_left nhdsWithin_le_nhds
      have hlim_r : Tendsto (fun s ↦ γ s 1) (𝓝[<] s₀) (𝓝 0) := by
        rw [← hγs0_r]
        exact (((hasDerivAt_pi.mp (hγd s₀ (lt_of_lt_of_le (by norm_num) hs₀_mem.1)).1)
          1).continuousAt).mono_left nhdsWithin_le_nhds
      have hγ0_cont : ContinuousOn (fun s ↦ |γ s 0|) (Icc 0 s₀) :=
        ContinuousOn.abs fun s hs ↦ ((hasDerivAt_pi.mp
          (hγd s (lt_of_lt_of_le (by norm_num) hs.1)).1) 0).continuousAt.continuousWithinAt
      obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ0_cont
      have hbdd_u : BddAbove ((fun s ↦ |γ s 0|) '' Ico 0 s₀) :=
        ⟨M_u, by rintro y ⟨t, ht, rfl⟩; simpa [Real.norm_eq_abs] using hM_u t ⟨ht.1, ht.2.le⟩⟩
      have hbdd_v : ∀ i : Fin 4, BddAbove ((fun s ↦ |deriv γ s i|) '' Ico 0 s₀) := fun i ↦
        ⟨V_max, by
          rintro y ⟨t, ht, rfl⟩
          have hvt := (hgd_cc t ht).2.2 t ⟨ht.1, le_rfl⟩
          change |deriv γ t i| ≤ V_max
          rw [hvt.1]
          fin_cases i
          · exact hvt.2.1.le
          · exact hvt.2.2.1.le
          · exact hvt.2.2.2.1.le
          · exact hvt.2.2.2.2.le⟩
      have hus0_nn : 0 ≤ γ s₀ 0 := ge_of_tendsto
        ((((hasDerivAt_pi.mp (hγd s₀ (lt_of_lt_of_le (by norm_num) hs₀_mem.1)).1)
          0).continuousAt).mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun t ht ↦ (hgd_cc t ht).1)
      let v_in : Fin 4 → ℝ := V s₀
      obtain ⟨δ_u, hδu_pos, hδu_prop⟩ := hV_bound s₀ hs₀_mem.1
      have h_ico_bd := hδu_prop (Ico 0 s₀) γ (convex_Ico 0 s₀) ⟨le_rfl, hs₀_pos⟩
        (fun t ht ↦ ⟨ht.1, ht.2.le⟩) hgeo_Ico hγ0 hderiv0
        (fun t ht ↦ ⟨(hgd_cc t ht).1, hr_pos_before t ht⟩)
      have hV_ico : ∀ t ∈ Ico 0 s₀, (∀ i, |V t i| ≤ V_max / 2) ∧ 2 * δ_u ≤ V t 0 ∧
          V t 2 = 0 ∧ V t 3 = 0 := fun t ht ↦ by
        have hvt := (hgd_cc t ht).2.2 t ⟨ht.1, le_rfl⟩
        have hb := hboot t ht.1 (fun τ hτ ↦ hr_pos_before τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩)
        have hm0 := hb.2.2.2.1 rfl t ⟨ht.1, le_rfl⟩
        have hbd := h_ico_bd t ht
        exact ⟨fun i ↦ by rw [← hvt.1]; exact hbd.1 i, by rw [← hvt.1]; exact hbd.2.1,
          hm0.2.2.1, hm0.2.2.2⟩
      have hcV : ContinuousAt V s₀ :=
        (hγd s₀ (lt_of_lt_of_le (by norm_num) hs₀_mem.1)).2.continuousAt
      have hcVi := continuousAt_pi.mp hcV
      have hvin_half : ∀ i, |v_in i| ≤ V_max / 2 := fun i ↦
        le_of_tendsto ((hcVi i).abs.mono_left (nhdsWithin_le_nhds (s := Iio s₀)))
          (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun t ht ↦ (hV_ico t ht).1 i)
      have hvin_lt : ∀ i, |v_in i| < V_max := fun i ↦
        (hvin_half i).trans_lt (half_lt_self hV_pos)
      have hvin0_pos : 0 < v_in 0 := by
        have hle : 2 * δ_u ≤ v_in 0 :=
          ge_of_tendsto ((hcVi 0).mono_left (nhdsWithin_le_nhds (s := Iio s₀)))
            (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun t ht ↦ (hV_ico t ht).2.1)
        linarith
      have hvin2 : v_in 2 = 0 := tendsto_nhds_unique
        ((hcVi 2).mono_left (nhdsWithin_le_nhds (s := Iio s₀)))
        (tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun t ht ↦
          (hV_ico t ht).2.2.1.symm))
      have hvin3 : v_in 3 = 0 := tendsto_nhds_unique
        ((hcVi 3).mono_left (nhdsWithin_le_nhds (s := Iio s₀)))
        (tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun t ht ↦
          (hV_ico t ht).2.2.2.symm))
      have hclamp_vin : clampBondiVel V_max 0 v_in = v_in := by
        rw [clampBondiVel_def]
        ext i; fin_cases i
        · change clampCoord (-V_max) V_max (v_in 0) = v_in 0
          rw [clampCoord_def, min_eq_right (abs_lt.mp (hvin_lt 0)).2.le,
            max_eq_right (abs_lt.mp (hvin_lt 0)).1.le]
        · change clampCoord (-V_max) V_max (v_in 1) = v_in 1
          rw [clampCoord_def, min_eq_right (abs_lt.mp (hvin_lt 1)).2.le,
            max_eq_right (abs_lt.mp (hvin_lt 1)).1.le]
        · simp [hvin2]
        · simp [hvin3]
      have hvin_hd : HasDerivAt γ v_in s₀ :=
        hclamp_vin ▸ (hγd s₀ (lt_of_lt_of_le (by norm_num) hs₀_mem.1)).1
      have hvin_lim : Tendsto (deriv γ) (𝓝[<] s₀) (𝓝 v_in) := by
        refine (hcV.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s₀))).congr' ?_
        filter_upwards [Ico_mem_nhdsLT hs₀_pos] with t ht
        exact ((hgd_cc t ht).2.2 t ⟨ht.1, le_rfl⟩).1.symm
      have hvin1_neg : v_in 1 < 0 := by
        refine radial_incoming_vel_limit_neg hε₀ hε₁ hh hsol hs₀_pos hV_pos.le
          (isBondiGeodesicOn_subset hgeo_Ico Ioo_subset_Ico_self) (fun s hs ↦ ?_)
          (((continuous_apply 1).continuousAt.comp hγs0_c).continuousWithinAt)
          hγs0_r hvin_hd.hasDerivWithinAt hvin_lim
        have hs' := Ioo_subset_Ico_self hs
        have hvt := ((hgd_cc s hs').2.2 s ⟨hs'.1, le_rfl⟩).1
        have hVi := hV_ico s hs'
        exact ⟨(hgd_cc s hs').1, hr_pos_before s hs',
          by rw [hvt]; exact (hVi.1 0).trans (half_le_self hV_pos.le),
          by rw [hvt]; exact (hVi.1 1).trans (half_le_self hV_pos.le),
          by rw [hvt]; exact hVi.2.2.1,
          by rw [hvt]; exact hVi.2.2.2⟩
      obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
      have hq_cont : Tendsto (fun s ↦ q (γ s 0) (γ s 1)) (𝓝[<] s₀) (𝓝 (q (γ s₀ 0) 0)) := by
        have hsur : Tendsto (fun s ↦ (γ s 0, γ s 1)) (𝓝[<] s₀) (𝓝 (γ s₀ 0, 0)) := by
          simpa [nhds_prod_eq] using hlim_u.prodMk hlim_r
        refine (hq_c1.continuousOn (γ s₀ 0, 0) ⟨hus0_nn, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hsur, ?_⟩)
        filter_upwards [Ico_mem_nhdsLT hs₀_pos] with s hs
        exact ⟨(hgd_cc s hs).1, (hr_pos_before s hs).le⟩
      have hg_cont : Tendsto (fun s ↦ g (γ s 0) (γ s 1)) (𝓝[<] s₀) (𝓝 (g (γ s₀ 0) 0)) := by
        have hsur : Tendsto (fun s ↦ (γ s 0, γ s 1)) (𝓝[<] s₀) (𝓝 (γ s₀ 0, 0)) := by
          simpa [nhds_prod_eq] using hlim_u.prodMk hlim_r
        refine (hg_c1.continuousOn (γ s₀ 0, 0) ⟨hus0_nn, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hsur, ?_⟩)
        filter_upwards [Ico_mem_nhdsLT hs₀_pos] with s hs
        exact ⟨(hgd_cc s hs).1, (hr_pos_before s hs).le⟩
      have hd0_lim := (continuous_apply 0).continuousAt.tendsto.comp hvin_lim
      have hd1_lim := (continuous_apply 1).continuousAt.tendsto.comp hvin_lim
      have hd2_lim := (continuous_apply 2).continuousAt.tendsto.comp hvin_lim
      have hd3_lim := (continuous_apply 3).continuousAt.tendsto.comp hvin_lim
      have hth_lim : Tendsto (fun s ↦ γ s 2) (𝓝[<] s₀) (𝓝 (x₀ 2)) :=
        tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun s hs ↦
          (hγ_ang s hs).1.symm)
      have hsin_lim := Real.continuous_sin.continuousAt.tendsto.comp hth_lim
      have hY_lim : Tendsto (fun s ↦ q (γ s 0) (γ s 1) * deriv γ s 0 + 2 * deriv γ s 1)
          (𝓝[<] s₀) (𝓝 (q (γ s₀ 0) 0 * v_in 0 + 2 * v_in 1)) :=
        (hq_cont.mul hd0_lim).add (tendsto_const_nhds.mul hd1_lim)
      have hY_in_nn : 0 ≤ q (γ s₀ 0) 0 * v_in 0 + 2 * v_in 1 :=
        ge_of_tendsto hY_lim (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun s hs ↦
          ((isFutureCausalBondiVec_iff g q _ _).mp (hap_Ico.2.2.1 s hs).2.1).2.2.1)
      have hE_lim : Tendsto (fun s ↦ bondiQuadraticForm g q (γ s) (deriv γ s))
          (𝓝[<] s₀) (𝓝 (bondiQuadraticForm g q ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_in)) := by
        have hE' := (((((hg_cont.neg.mul hq_cont).mul (hd0_lim.pow 2)).sub
          ((((tendsto_const_nhds (x := (2 : ℝ))).mul hg_cont).mul hd0_lim).mul hd1_lim)).add
          ((hlim_r.pow 2).mul (hd2_lim.pow 2))).add
          (((hlim_r.pow 2).mul (hsin_lim.pow 2)).mul (hd3_lim.pow 2)))
        refine hE'.congr' (Eventually.of_forall fun s ↦ ?_) |>.trans ?_
        · simp [bondiQuadraticForm_apply]
        · simp [bondiQuadraticForm_apply]
      have hE_in_le : bondiQuadraticForm g q ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_in ≤ 0 :=
        le_of_tendsto hE_lim (eventually_of_mem (Ico_mem_nhdsLT hs₀_pos) fun s hs ↦
          ((isFutureCausalBondiVec_iff g q _ _).mp (hap_Ico.2.2.1 s hs).2.1).1)
      have hq_eq : q (γ s₀ 0) 0 = g (γ s₀ 0) 0 := by simp [q, g, metricQ_def]
      let v_out := transmitAxisVel g (γ s₀ 0) v_in
      obtain ⟨_, htr_eq0, htr_lt0, _, htr_v1, htr_v2, htr_v3, htr_fc, htr_E, htr_K⟩ :=
        transmitAxisVel_preserves (θ := x₀ 2) (ψ := x₀ 3) (metricG_pos h (γ s₀ 0) 0)
          hq_eq hvin2 hvin3 hvin1_neg hY_in_nn hE_in_le
      refine Or.inr ⟨s₀, γ, hs₀_pos, hγ0, hderiv0, hgeo_Ico,
        fun s hs ↦ ⟨(hgd_cc s hs).1, hr_pos_before s hs, (hap_Ico.2.2.1 s hs).2.1⟩,
        hγs0_vec, hγ_cwa, hlim_u, hlim_r, hbdd_u, hbdd_v, v_in, ?_⟩
      rcases lt_or_eq_of_le hE_in_le with hE_lt | hE_eq
      · have hv_out0_pos : 0 < v_out 0 := htr_lt0.mp hE_lt
        have hE_out_lt : bondiQuadraticForm g q ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_out < 0 :=
          htr_E.symm ▸ hE_lt
        obtain ⟨γ_out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          radial_global_axis_continuation hε₀ hε₁ hh hsol hus0_nn hE_out_lt hv_out0_pos
            htr_v1 htr_v2 htr_v3
        exact ⟨γ_out, hvin_hd.hasDerivWithinAt, hvin_lim, hvin1_neg, hvin2, hvin3,
          h1, h2, h3, h4, htr_fc, htr_v1, htr_v2, htr_v3, htr_E, htr_K, h5, h6, h7, h8, h9, h10⟩
      · have hv_out0_z : v_out 0 = 0 := htr_eq0.mp hE_eq
        have hv_out_vec : ![0, v_out 1, 0, 0] = v_out := by
          ext i; fin_cases i
          · exact hv_out0_z.symm
          · rfl
          · exact htr_v2.symm
          · exact htr_v3.symm
        obtain ⟨γ_out, hs0_eq, hcont_out, hd_out, hlim_out, hgeo_out, hall_out⟩ :=
          radial_null_axis_escape hε₀ hε₁ hh hsol hus0_nn htr_v1 (x₀ 2) (x₀ 3) s₀
        rw [hv_out_vec] at hd_out hlim_out
        refine ⟨γ_out, hvin_hd.hasDerivWithinAt, hvin_lim, hvin1_neg, hvin2, hvin3,
          hs0_eq, hcont_out, hd_out, hlim_out, htr_fc, htr_v1, htr_v2, htr_v3, htr_E, htr_K,
          ?_, ?_, isBondiGeodesicOn_subset hgeo_out fun _ hs ↦ hs.1,
          fun s hs _ ↦ (hall_out s hs).2.2.2.2, ?_, ?_⟩
        · intro s₁ hs₁ s₂ hs₂ _
          have hval : ∀ s ∈ Ici s₀, γ_out s 0 = γ s₀ 0 := fun s hs ↦ by
            rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
            · rw [hs0_eq]; rfl
            · exact (hall_out s hgt).1
          dsimp only; rw [hval s₁ hs₁, hval s₂ hs₂]
        · intro s hs
          rcases eq_or_lt_of_le hs with rfl | hgt
          · rw [hs0_eq]; exact ⟨hus0_nn, le_rfl, rfl, rfl⟩
          · exact ⟨(hall_out s hgt).1 ▸ hus0_nn, (hall_out s hgt).2.1.le,
              (hall_out s hgt).2.2.1, (hall_out s hgt).2.2.2.1⟩
        · intro T _
          refine (Set.finite_singleton s₀).subset fun s hs ↦ ?_
          rcases eq_or_lt_of_le hs.1.1 with rfl | hgt
          · exact Set.mem_singleton s₀
          · exact absurd hs.2 (hall_out s hgt).2.1.ne'
        · intro t ht htr0
          exact absurd htr0 (hall_out t ht).2.1.ne'

private lemma nonradial_clamped_ext {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {x₀ v₀ : Fin 4 → ℝ} (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 < x₀ 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) x₀ v₀)
    (hpole : Real.sin (x₀ 2) = 0 → v₀ 3 = 0)
    (hL_pos : 0 < bondiAngularMomentumSq x₀ v₀) (mode : Fin 3)
    (hmode_ne0 : mode ≠ 0)
    {δ_r δ_sin : ℝ} (hδr : 0 < δ_r) (hδs : 0 < δ_sin)
    (hmode_init : (mode = 1 → v₀ 3 = 0 ∧ 2 * δ_r ≤ x₀ 1) ∧
      (mode = 2 → 2 * δ_r ≤ x₀ 1 ∧ 2 * δ_sin ≤ |Real.sin (x₀ 2)|))
    (h_extra_bounds : ∀ (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ), Convex ℝ J → (0 : ℝ) ∈ J →
      (∀ t ∈ J, 0 ≤ t) → IsBondiGeodesicOn (metricG h) (metricQ h) γ J →
      γ 0 = x₀ → deriv γ 0 = v₀ → (∀ t ∈ J, 0 ≤ γ t 0 ∧ 0 < γ t 1) →
      ∀ t ∈ J, (mode = 1 → 2 * δ_r ≤ γ t 1) ∧
        (mode = 2 → 2 * δ_r ≤ γ t 1 ∧ 2 * δ_sin ≤ |Real.sin (γ t 2)|)) :
    ∃ γ : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
      IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s) := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  obtain ⟨hE0, hv0_nn, hY0_nn, hv0_ne⟩ := (isFutureCausalBondiVec_iff g q x₀ v₀).mp hfc0
  have hv0_pos : 0 < v₀ 0 := by
    by_contra hle; push Not at hle
    have hv0_z : v₀ 0 = 0 := le_antisymm hle hv0_nn
    rw [bondiQuadraticForm_apply, hv0_z, zero_pow two_ne_zero] at hE0
    have hL_le : bondiAngularMomentumSq x₀ v₀ ≤ 0 := by
      rw [bondiAngularMomentumSq_apply]
      have hsq : (x₀ 1) ^ 2 * (v₀ 2) ^ 2 +
          (x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * (v₀ 3) ^ 2 ≤ 0 := by linarith
      calc (x₀ 1) ^ 4 * ((v₀ 2) ^ 2 + Real.sin (x₀ 2) ^ 2 * (v₀ 3) ^ 2)
          = (x₀ 1) ^ 2 * ((x₀ 1) ^ 2 * (v₀ 2) ^ 2 +
              (x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * (v₀ 3) ^ 2) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hsq
    linarith
  let K₀ := g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + v₀ 1)
  have hK0_pos := geo_K0_pos_of_futureCausal hε₀ hε₁ hh hx₀_u hx₀_r hfc0 hpole
  let K_top := K₀ * Real.exp (geoCK ε h / (2 * ε))
  have hK0_le : K₀ ≤ K_top :=
    le_mul_of_one_le_right hK0_pos.le (Real.one_le_exp (div_nonneg hCK_nn (by positivity)))
  have hK_top_pos : 0 < K_top := hK0_pos.trans_le hK0_le
  let r_min := Real.sqrt (bondiAngularMomentumSq x₀ v₀) * k / (2 * K_top)
  have hrmin_pos : 0 < r_min := by
    dsimp only [r_min]; positivity
  let V0_bd := (2 / k ^ 2) * K_top
  let V1_bd := (1 / k + 2 / k ^ 2) * K_top
  let V2_bd := Real.sqrt (bondiAngularMomentumSq x₀ v₀) / r_min ^ 2
  let V3_bd := Real.sqrt (bondiAngularMomentumSq x₀ v₀) / (r_min ^ 2 * δ_sin)
  let V_max := 2 * max (max V0_bd V1_bd) (max V2_bd V3_bd) + 2
  have hV_pos : 0 < V_max := by dsimp only [V_max, V0_bd, V1_bd, V2_bd, V3_bd]; positivity
  have hbd0 := metricG_and_metricQ_bounds hε₀ hε₁ hh hx₀_u hx₀_r.le
  have hg0_pos : 0 < g (x₀ 0) (x₀ 1) := hk_pos.trans_le hbd0.1
  have hq0_pos : 0 < q (x₀ 0) (x₀ 1) := hk_pos.trans_le hbd0.2.2.1
  have hrmin_le0 : r_min ≤ x₀ 1 :=
    (geo_r_min_le_init hε₀ hε₁ hh hx₀_u hx₀_r hfc0 hpole).2.2
  have hV0 : ∀ i, |v₀ i| ≤ V_max / 2 := fun i ↦ by
    have hv0_0_bd : v₀ 0 ≤ V0_bd := by
      have h1 : k ^ 2 ≤ g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) := by nlinarith [hbd0.1, hbd0.2.2.1]
      have h2 : g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) * v₀ 0 ≤ 2 * K₀ := by
        have : 2 * K₀ - g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) * v₀ 0 =
            g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1) := by dsimp only [K₀]; ring
        nlinarith [mul_nonneg hg0_pos.le hY0_nn]
      rw [show V0_bd = (2 / k ^ 2) * K_top from rfl, div_mul_eq_mul_div,
        le_div_iff₀ (sq_pos_of_pos hk_pos)]
      nlinarith
    have hv0_1_bd : |v₀ 1| ≤ V1_bd := by
      have h1 : v₀ 1 = K₀ / g (x₀ 0) (x₀ 1) - q (x₀ 0) (x₀ 1) * v₀ 0 := by
        dsimp only [K₀]; field_simp [hg0_pos.ne']; ring
      rw [h1]
      have ht1 : |K₀ / g (x₀ 0) (x₀ 1)| ≤ (1 / k) * K₀ := by
        rw [abs_div, abs_of_pos hK0_pos, abs_of_pos hg0_pos, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left hK0_pos.le hk_pos hbd0.1
      have ht2 : |q (x₀ 0) (x₀ 1) * v₀ 0| ≤ V0_bd := by
        rw [abs_mul, abs_of_pos hq0_pos, abs_of_pos hv0_pos]
        exact (mul_le_of_le_one_left hv0_pos.le hbd0.2.2.2).trans hv0_0_bd
      exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans
        (by dsimp only [V1_bd, V0_bd]; nlinarith [one_div_pos.mpr hk_pos])
    have hv0_2_bd : |v₀ 2| ≤ V2_bd := by
      have hsq : (x₀ 1 ^ 2 * |v₀ 2|) ^ 2 ≤ bondiAngularMomentumSq x₀ v₀ := by
        rw [bondiAngularMomentumSq_apply, mul_pow, sq_abs]
        nlinarith [sq_nonneg (v₀ 3 * Real.sin (x₀ 2))]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt
      have hx2 : r_min ^ 2 ≤ x₀ 1 ^ 2 := pow_le_pow_left₀ hrmin_pos.le hrmin_le0 2
      have h1 : |v₀ 2| ≤ Real.sqrt (bondiAngularMomentumSq x₀ v₀) / x₀ 1 ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hx₀_r)).mpr (by linarith)
      exact h1.trans
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sq_pos_of_pos hrmin_pos) hx2)
    have hv0_3_bd : |v₀ 3| ≤ V3_bd := by
      by_cases hm2 : mode = 2
      · have hs0 : 2 * δ_sin ≤ |Real.sin (x₀ 2)| := (hmode_init.2 hm2).2
        have hsq : (x₀ 1 ^ 2 * |Real.sin (x₀ 2)| * |v₀ 3|) ^ 2 ≤
            bondiAngularMomentumSq x₀ v₀ := by
          rw [bondiAngularMomentumSq_apply, mul_pow, mul_pow, sq_abs, sq_abs]
          nlinarith [sq_nonneg (v₀ 2)]
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity)] at hrt
        have hden : r_min ^ 2 * δ_sin ≤ x₀ 1 ^ 2 * |Real.sin (x₀ 2)| :=
          mul_le_mul (pow_le_pow_left₀ hrmin_pos.le hrmin_le0 2)
            (by linarith) hδs.le (sq_nonneg _)
        have h1 : |v₀ 3| ≤
            Real.sqrt (bondiAngularMomentumSq x₀ v₀) / (x₀ 1 ^ 2 * |Real.sin (x₀ 2)|) :=
          (le_div_iff₀ (mul_pos (sq_pos_of_pos hx₀_r) (by linarith))).mpr (by linarith)
        exact h1.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
          (mul_pos (sq_pos_of_pos hrmin_pos) hδs) hden)
      · have hm1 : mode = 1 := by
          fin_cases mode
          · exact absurd rfl hmode_ne0
          · rfl
          · exact absurd rfl hm2
        rw [(hmode_init.1 hm1).1, abs_zero]; dsimp only [V3_bd]; positivity
    fin_cases i
    · change |v₀ 0| ≤ V_max / 2; rw [abs_of_pos hv0_pos]
      exact hv0_0_bd.trans (by
        dsimp only [V_max]
        linarith [le_max_left V0_bd V1_bd, le_max_left (max V0_bd V1_bd) (max V2_bd V3_bd)])
    · change |v₀ 1| ≤ V_max / 2
      exact hv0_1_bd.trans (by
        dsimp only [V_max]
        linarith [le_max_right V0_bd V1_bd, le_max_left (max V0_bd V1_bd) (max V2_bd V3_bd)])
    · change |v₀ 2| ≤ V_max / 2
      exact hv0_2_bd.trans (by
        dsimp only [V_max]
        linarith [le_max_left V2_bd V3_bd, le_max_right (max V0_bd V1_bd) (max V2_bd V3_bd)])
    · change |v₀ 3| ≤ V_max / 2
      exact hv0_3_bd.trans (by
        dsimp only [V_max]
        linarith [le_max_right V2_bd V3_bd, le_max_right (max V0_bd V1_bd) (max V2_bd V3_bd)])
  have hV_bound : ∀ s ≥ 0, ∃ δ_u > 0, (∀ (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ),
      Convex ℝ J → (0 : ℝ) ∈ J → (∀ t ∈ J, t ∈ Icc 0 s) →
      IsBondiGeodesicOn g q γ J → γ 0 = x₀ → deriv γ 0 = v₀ →
      (∀ t ∈ J, 0 ≤ γ t 0 ∧ 0 < γ t 1) →
      ∀ t ∈ J, (∀ i, |deriv γ t i| ≤ V_max / 2) ∧ 2 * δ_u ≤ deriv γ t 0 ∧
        (mode = 1 → 2 * δ_r ≤ γ t 1) ∧
        (mode = 2 → 2 * δ_r ≤ γ t 1 ∧ 2 * δ_sin ≤ |Real.sin (γ t 2)|)) := by
    intro s hs
    let R_top := x₀ 1 + (V_max / 2) * s + 1
    let δ_u := bondiAngularMomentumSq x₀ v₀ / (4 * K_top * R_top ^ 2)
    have hδu_pos : 0 < δ_u := by dsimp only [δ_u, R_top]; positivity
    refine ⟨δ_u, hδu_pos, fun J γ hJ h0 hJ_sub hγ hγ0 hdγ0 hdom t ht ↦ ?_⟩
    have hu_nn : ∀ τ ∈ J, 0 ≤ γ τ 0 := fun τ hτ ↦ (hdom τ hτ).1
    have hr0 : 0 < γ 0 1 := hγ0 ▸ hx₀_r
    have hfc_γ0 : IsFutureCausalBondiVec g q (γ 0) (deriv γ 0) := by rw [hγ0, hdγ0]; exact hfc0
    have hap := geodesic_apriori_on_convex hε₀ hε₁ hh hsol hJ h0
      (fun τ hτ ↦ (hJ_sub τ hτ).1) hγ hu_nn hr0 hfc_γ0
    have hK_le : geoK g q γ t ≤ K_top := by
      have h1 := (hap.2.2.1 t ht).2.2.2.2.2.2.1
      rw [geoK_def, geoK_def, hγ0, hdγ0] at h1
      rw [geoK_def]; exact h1
    have hr_ge : r_min ≤ γ t 1 := by
      have h1 := hap.2.2.2 (by rwa [hγ0, hdγ0]) t ht
      rw [geoK_def, hγ0, hdγ0] at h1
      dsimp only [r_min, K_top, K₀]; exact h1
    have hLc := bondiAngularMomentumSq_conserved hJ hγ ht h0
    rw [bondiAngularMomentumSq_apply, bondiAngularMomentumSq_apply, hγ0, hdγ0] at hLc
    have hext := h_extra_bounds J γ hJ h0 (fun τ hτ ↦ (hJ_sub τ hτ).1) hγ hγ0 hdγ0 hdom t ht
    have hv_bds : ∀ i, |deriv γ t i| ≤ V_max / 2 := fun i ↦ by
      fin_cases i
      · change |deriv γ t 0| ≤ V_max / 2
        rw [abs_of_nonneg (hap.2.2.1 t ht).2.2.1]
        exact ((hap.2.2.1 t ht).2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hK_le
          (by positivity))).trans (by
            dsimp only [V_max, V0_bd]
            linarith [le_max_left V0_bd V1_bd, le_max_left (max V0_bd V1_bd) (max V2_bd V3_bd)])
      · change |deriv γ t 1| ≤ V_max / 2
        exact ((hap.2.2.1 t ht).2.2.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hK_le
          (by positivity))).trans (by
            dsimp only [V_max, V1_bd]
            linarith [le_max_right V0_bd V1_bd, le_max_left (max V0_bd V1_bd) (max V2_bd V3_bd)])
      · change |deriv γ t 2| ≤ V_max / 2
        have hsq : ((γ t 1) ^ 2 * |deriv γ t 2|) ^ 2 ≤ bondiAngularMomentumSq x₀ v₀ := by
          rw [bondiAngularMomentumSq_apply, ← hLc]
          have h1 : ((γ t 1) ^ 2 * |deriv γ t 2|) ^ 2 = (γ t 1) ^ 4 * (deriv γ t 2) ^ 2 := by
            rw [mul_pow, sq_abs]; ring
          have h2 : (deriv γ t 2) ^ 2 ≤ (deriv γ t 2) ^ 2 +
              Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 :=
            le_add_of_nonneg_right (by positivity)
          have hr4 : 0 ≤ (γ t 1) ^ 4 := by positivity
          exact h1.symm ▸ mul_le_mul_of_nonneg_left h2 hr4
        have hrt := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq (by positivity)] at hrt
        have hx2 : r_min ^ 2 ≤ (γ t 1) ^ 2 := pow_le_pow_left₀ hrmin_pos.le hr_ge 2
        have h1 : |deriv γ t 2| ≤ Real.sqrt (bondiAngularMomentumSq x₀ v₀) / (γ t 1) ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos (hap.2.2.1 t ht).1)).mpr (by linarith)
        exact (h1.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sq_pos_of_pos hrmin_pos)
          hx2)).trans (by
            dsimp only [V_max, V2_bd]
            linarith [le_max_left V2_bd V3_bd, le_max_right (max V0_bd V1_bd) (max V2_bd V3_bd)])
      · change |deriv γ t 3| ≤ V_max / 2
        by_cases hm2 : mode = 2
        · have hs2 : 2 * δ_sin ≤ |Real.sin (γ t 2)| := (hext.2 hm2).2
          have hsq : ((γ t 1) ^ 2 * |Real.sin (γ t 2)| * |deriv γ t 3|) ^ 2 ≤
              bondiAngularMomentumSq x₀ v₀ := by
            rw [bondiAngularMomentumSq_apply, ← hLc]
            have h1 : ((γ t 1) ^ 2 * |Real.sin (γ t 2)| * |deriv γ t 3|) ^ 2 =
                (γ t 1) ^ 4 * (Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2) := by
              rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
            have h2 : Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 ≤
                (deriv γ t 2) ^ 2 + Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 :=
              le_add_of_nonneg_left (sq_nonneg _)
            have hr4 : 0 ≤ (γ t 1) ^ 4 := by positivity
            exact h1.symm ▸ mul_le_mul_of_nonneg_left h2 hr4
          have hrt := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq (by positivity)] at hrt
          have hden : r_min ^ 2 * δ_sin ≤ (γ t 1) ^ 2 * |Real.sin (γ t 2)| :=
            mul_le_mul (pow_le_pow_left₀ hrmin_pos.le hr_ge 2) (by linarith) hδs.le (sq_nonneg _)
          have h1 : |deriv γ t 3| ≤
              Real.sqrt (bondiAngularMomentumSq x₀ v₀) / ((γ t 1) ^ 2 * |Real.sin (γ t 2)|) :=
            (le_div_iff₀ (mul_pos (sq_pos_of_pos (hap.2.2.1 t ht).1)
              (by linarith))).mpr (by linarith)
          exact (h1.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
            (mul_pos (sq_pos_of_pos hrmin_pos) hδs) hden)).trans
            (by
              dsimp only [V_max, V3_bd]
              linarith [le_max_right V2_bd V3_bd,
                le_max_right (max V0_bd V1_bd) (max V2_bd V3_bd)])
        · have hm1 : mode = 1 := by
            fin_cases mode
            · exact absurd rfl hmode_ne0
            · rfl
            · exact absurd rfl hm2
          have hd3z : deriv γ t 3 = 0 := by
            have haz := bondiAzimuthalMomentum_conserved hJ hγ ht h0
            rw [hγ0, hdγ0, (hmode_init.1 hm1).1, mul_zero] at haz
            have hr_ne : γ t 1 ≠ 0 := (hap.2.2.1 t ht).1.ne'
            by_cases hsin : Real.sin (γ t 2) = 0
            · exact ((isBondiGeodesicOn_iff g q γ J).mp hγ).2.1 t ht hsin
            · exact (mul_eq_zero.mp haz).resolve_left
                (mul_ne_zero (pow_ne_zero 2 hr_ne) (pow_ne_zero 2 hsin))
          rw [hd3z, abs_zero]; positivity
    have hr_le_R : γ t 1 ≤ R_top := by
      obtain ⟨_, _, hdiff, _⟩ := (isBondiGeodesicOn_iff g q γ J).mp hγ
      have hsub : Icc 0 t ⊆ J := hJ.ordConnected.out h0 ht
      have hdiff1 : ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (fun τ ↦ γ τ 1) τ := fun τ hτ ↦
        ((hasDerivAt_pi.mp (hdiff τ (hsub hτ)).1.hasDerivAt) 1).differentiableAt
      have hmvt : γ t 1 - γ 0 1 ≤ V1_bd * t := by
        have hle := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le
          (fun τ hτ ↦ (hdiff1 τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ ↦ (hdiff1 τ (interior_subset hτ)).differentiableWithinAt)
          (fun τ hτ ↦ by
            have hKτ : geoK g q γ τ ≤ K_top := by
              have h1 := (hap.2.2.1 τ (hsub (interior_subset hτ))).2.2.2.2.2.2.1
              rw [geoK_def, geoK_def, hγ0, hdγ0] at h1
              rw [geoK_def]; exact h1
            have hdeq : deriv (fun x ↦ γ x 1) τ = deriv γ τ 1 :=
              ((hasDerivAt_pi.mp (hdiff τ (hsub (interior_subset hτ))).1.hasDerivAt) 1).deriv
            have habs := (hap.2.2.1 τ (hsub (interior_subset hτ))).2.2.2.2.2.2.2.2.2.trans
              (mul_le_mul_of_nonneg_left hKτ (by positivity))
            rw [hdeq]; exact (le_abs_self _).trans habs)
          0 (left_mem_Icc.mpr (hJ_sub t ht).1) t (right_mem_Icc.mpr (hJ_sub t ht).1)
          (hJ_sub t ht).1
        simpa only [sub_zero] using hle
      have hV1 : V1_bd ≤ V_max / 2 := by
        dsimp only [V_max, V1_bd]; linarith [le_max_right V0_bd V1_bd,
          le_max_left (max V0_bd V1_bd) (max V2_bd V3_bd)]
      rw [hγ0] at hmvt
      have hV1_t : V1_bd * t ≤ (V_max / 2) * s :=
        mul_le_mul hV1 (hJ_sub t ht).2 (hJ_sub t ht).1 (by positivity)
      dsimp only [R_top]; linarith
    have hu_lb : 2 * δ_u ≤ deriv γ t 0 := by
      have hEt := ((isFutureCausalBondiVec_iff g q _ _).mp (hap.2.2.1 t ht).2.1).1
      rw [bondiQuadraticForm_apply] at hEt
      have hL_div : bondiAngularMomentumSq x₀ v₀ / (γ t 1) ^ 2 ≤
          g (γ t 0) (γ t 1) * deriv γ t 0 *
            (q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1) := by
        have hdiv : bondiAngularMomentumSq x₀ v₀ / (γ t 1) ^ 2 =
            (γ t 1) ^ 2 * (deriv γ t 2) ^ 2 +
              (γ t 1) ^ 2 * Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2 := by
          rw [bondiAngularMomentumSq_apply, ← hLc]; field_simp [(hap.2.2.1 t ht).1.ne']
        rw [hdiv]; linarith
      have h2K : g (γ t 0) (γ t 1) * deriv γ t 0 *
          (q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1) ≤
          2 * deriv γ t 0 * K_top := by
        have hbd_t := metricG_and_metricQ_bounds hε₀ hε₁ hh (hu_nn t ht) (hap.2.2.1 t ht).1.le
        have hq_nn : 0 ≤ q (γ t 0) (γ t 1) := hk_pos.le.trans hbd_t.2.2.1
        have hg_nn : 0 ≤ g (γ t 0) (γ t 1) := hk_pos.le.trans hbd_t.1
        have hdiff : 2 * deriv γ t 0 * geoK g q γ t -
            g (γ t 0) (γ t 1) * deriv γ t 0 *
              (q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1) =
            g (γ t 0) (γ t 1) * q (γ t 0) (γ t 1) * (deriv γ t 0) ^ 2 := by
          rw [geoK_def]; ring
        have h1 : g (γ t 0) (γ t 1) * deriv γ t 0 *
            (q (γ t 0) (γ t 1) * deriv γ t 0 + 2 * deriv γ t 1) ≤
            2 * deriv γ t 0 * geoK g q γ t := by
          have hnn : 0 ≤ g (γ t 0) (γ t 1) * q (γ t 0) (γ t 1) * (deriv γ t 0) ^ 2 :=
            mul_nonneg (mul_nonneg hg_nn hq_nn) (sq_nonneg _)
          linarith [hdiff, hnn]
        exact h1.trans (mul_le_mul_of_nonneg_left hK_le
          (mul_nonneg zero_le_two (hap.2.2.1 t ht).2.2.1))
      have hr2 : (γ t 1) ^ 2 ≤ R_top ^ 2 := pow_le_pow_left₀ (hap.2.2.1 t ht).1.le hr_le_R 2
      have hdiv_r : bondiAngularMomentumSq x₀ v₀ / R_top ^ 2 ≤
          bondiAngularMomentumSq x₀ v₀ / (γ t 1) ^ 2 :=
        div_le_div_of_nonneg_left hL_pos.le (sq_pos_of_pos (hap.2.2.1 t ht).1) hr2
      have hR_top_pos : 0 < R_top := by dsimp only [R_top]; positivity
      have h2δ : 2 * δ_u * (2 * K_top) = bondiAngularMomentumSq x₀ v₀ / R_top ^ 2 := by
        dsimp only [δ_u]; field_simp [hK_top_pos.ne', hR_top_pos.ne']; ring
      have hle_prod : (2 * δ_u) * (2 * K_top) ≤ deriv γ t 0 * (2 * K_top) :=
        h2δ.symm ▸ (hdiv_r.trans (hL_div.trans h2K)).trans_eq (by ring)
      exact le_of_mul_le_mul_right hle_prod (by positivity)
    exact ⟨hv_bds, hu_lb, hext.1, hext.2⟩
  obtain ⟨γ, V, hγ0, hV_init, hγd, hboot⟩ :=
    geodesic_clamped_bootstrap hε₀ hε₁ hh hsol hx₀_u hx₀_r hV_pos hδr hδs hV0 mode
      ⟨fun hm0 ↦ absurd hm0 hmode_ne0, hmode_init.1, hmode_init.2⟩ hV_bound
  have h_all_pos : ∀ s ≥ 0, (∀ t ∈ Icc 0 s, 0 < γ t 1) ∧ 0 ≤ γ s 0 ∧
      IsBondiGeodesicOn g q γ (Icc 0 s) := by
    intro s hs
    have hr_pos_s : ∀ t ∈ Icc 0 s, 0 < γ t 1 := by
      by_contra hnot; push Not at hnot
      obtain ⟨t_bad, ht_bad, ht_le0⟩ := hnot
      let Z := {t ∈ Icc 0 s | γ t 1 ≤ 0}
      have hZ_ne : Z.Nonempty := ⟨t_bad, ht_bad, ht_le0⟩
      have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1.1⟩
      let t₀ := sInf Z
      have ht₀_mem : t₀ ∈ Icc 0 s :=
        ⟨le_csInf hZ_ne fun _ ht ↦ ht.1.1, (csInf_le hZ_bdd ⟨ht_bad, ht_le0⟩).trans ht_bad.2⟩
      have hγ1_cont : ContinuousOn (fun t ↦ γ t 1) (Icc 0 s) := fun t ht ↦
        ((hasDerivAt_pi.mp (hγd t (lt_of_lt_of_le (by norm_num) ht.1)).1)
          1).continuousAt.continuousWithinAt
      have ht₀_in_Z : t₀ ∈ Z :=
        (isClosed_Icc.isClosed_le hγ1_cont continuousOn_const).csInf_mem hZ_ne hZ_bdd
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
        have := ht₀_in_Z.2; rw [← h0, hγ0] at this; linarith
      have hr_pos_co : ∀ t ∈ Ico 0 t₀, 0 < γ t 1 := fun t ht ↦ by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_mem.2⟩, hle⟩) ht.2
      have hgd_co : ∀ t ∈ Ico 0 t₀, 0 ≤ γ t 0 ∧ IsBondiGeodesicOn g q γ (Icc 0 t) ∧
          (∀ τ ∈ Icc 0 t, deriv γ τ = V τ ∧ |V τ 0| < V_max ∧ |V τ 1| < V_max ∧
            |V τ 2| < V_max ∧ |V τ 3| < V_max) := fun t ht ↦ by
        have hb := hboot t ht.1 (fun τ hτ ↦ hr_pos_co τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩)
        exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
      have hderiv0 : deriv γ 0 = v₀ :=
        ((hgd_co 0 ⟨le_rfl, ht₀_pos⟩).2.2 0 ⟨le_rfl, le_rfl⟩).1.trans hV_init
      have hgeo_co : IsBondiGeodesicOn g q γ (Ico 0 t₀) := by
        rw [isBondiGeodesicOn_iff]
        refine ⟨fun t ht ↦ (hr_pos_co t ht).ne', fun t ht hsin ↦ ?_, fun t ht ↦ ?_,
          fun t ht lam ↦ ?_⟩
        · exact ((isBondiGeodesicOn_iff g q γ (Icc 0 t)).mp
            (hgd_co t ht).2.1).2.1 t ⟨ht.1, le_rfl⟩ hsin
        · exact ((isBondiGeodesicOn_iff g q γ (Icc 0 t)).mp
            (hgd_co t ht).2.1).2.2.1 t ⟨ht.1, le_rfl⟩
        · exact ((isBondiGeodesicOn_iff g q γ (Icc 0 t)).mp
            (hgd_co t ht).2.1).2.2.2 t ⟨ht.1, le_rfl⟩ lam
      have hext_co : ∀ t ∈ Ico 0 t₀, 2 * δ_r ≤ γ t 1 := fun t ht ↦ by
        have he := h_extra_bounds (Ico 0 t₀) γ (convex_Ico 0 t₀) ⟨le_rfl, ht₀_pos⟩
          (fun τ hτ ↦ hτ.1) hgeo_co hγ0 hderiv0
          (fun τ hτ ↦ ⟨(hgd_co τ hτ).1, hr_pos_co τ hτ⟩) t ht
        rcases eq_or_ne mode 1 with hm1 | hm1
        · exact he.1 hm1
        · have hm2 : mode = 2 := by
            fin_cases mode
            · exact absurd rfl hmode_ne0
            · exact absurd rfl hm1
            · rfl
          exact (he.2 hm2).1
      have hge_lim : 2 * δ_r ≤ γ t₀ 1 := ge_of_tendsto
        (((hasDerivAt_pi.mp (hγd t₀ (lt_of_lt_of_le (by norm_num) ht₀_mem.1)).1)
          1).continuousAt.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ico_mem_nhdsLT ht₀_pos) hext_co)
      linarith [ht₀_in_Z.2]
    have hb := hboot s hs hr_pos_s
    exact ⟨hr_pos_s, hb.1, hb.2.1⟩
  have hderiv0 : deriv γ 0 = v₀ :=
    ((hboot 0 le_rfl (fun t ht ↦ (h_all_pos 0 le_rfl).1 t ht)).2.2.1 0 ⟨le_rfl, le_rfl⟩).1.trans
      hV_init
  have hgeo_Ici : IsBondiGeodesicOn g q γ (Ici 0) := by
    rw [isBondiGeodesicOn_iff]
    refine ⟨fun s hs ↦ ((h_all_pos s hs).1 s ⟨hs, le_rfl⟩).ne',
      fun s hs hsin ↦ ((isBondiGeodesicOn_iff g q γ (Icc 0 (s + 1))).mp
        (h_all_pos (s + 1) (by linarith [mem_Ici.mp hs])).2.2).2.1 s ⟨hs, by linarith⟩ hsin,
      fun s hs ↦ ((isBondiGeodesicOn_iff g q γ (Icc 0 (s + 1))).mp
        (h_all_pos (s + 1) (by linarith [mem_Ici.mp hs])).2.2).2.2.1 s ⟨hs, by linarith⟩,
      fun s hs lam ↦ ((isBondiGeodesicOn_iff g q γ (Icc 0 (s + 1))).mp
        (h_all_pos (s + 1) (by linarith [mem_Ici.mp hs])).2.2).2.2.2 s ⟨hs, by linarith⟩ lam⟩
  have hap := geodesic_apriori_on_convex hε₀ hε₁ hh hsol (convex_Ici 0) (mem_Ici.mpr le_rfl)
    (fun _ hs ↦ hs) hgeo_Ici (fun s hs ↦ (h_all_pos s hs).2.1) (hγ0 ▸ hx₀_r)
    (by rw [hγ0, hderiv0]; exact hfc0)
  exact ⟨γ, hγ0, hderiv0, hgeo_Ici, fun s hs ↦
    ⟨(h_all_pos s hs).2.1, (h_all_pos s hs).1 s ⟨hs, le_rfl⟩, (hap.2.2.1 s hs).2.1⟩⟩

private lemma future_causal_geodesic_mode1 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {x₀ v₀ : Fin 4 → ℝ} (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 < x₀ 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) x₀ v₀)
    (hL_pos : 0 < bondiAngularMomentumSq x₀ v₀) (hv3 : v₀ 3 = 0) :
    ∃ γ : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
      IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s) := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  let K₀ := g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + v₀ 1)
  have hpole : Real.sin (x₀ 2) = 0 → v₀ 3 = 0 := fun _ ↦ hv3
  let K_top := K₀ * Real.exp (geoCK ε h / (2 * ε))
  let r_min := Real.sqrt (bondiAngularMomentumSq x₀ v₀) * k / (2 * K_top)
  have hrmin_pos : 0 < r_min := by
    have hK0 := geo_K0_pos_of_futureCausal hε₀ hε₁ hh hx₀_u hx₀_r hfc0 hpole
    have hKt := mul_pos hK0 (Real.exp_pos (geoCK ε h / (2 * ε)))
    dsimp only [r_min]; positivity
  refine nonradial_clamped_ext hε₀ hε₁ hh hsol hx₀_u hx₀_r hfc0 hpole hL_pos 1 (by decide)
    (half_pos hrmin_pos) one_pos
    ⟨fun _ ↦ ⟨hv3, by linarith [(geo_r_min_le_init hε₀ hε₁ hh hx₀_u hx₀_r hfc0 hpole).2.2]⟩,
      fun h ↦ absurd h (by decide)⟩
    fun J γ hJ h0 hJ_nn hγ hγ0 hdγ0 hdom t ht ↦
      ⟨fun _ ↦ by
        have hap := geodesic_apriori_on_convex hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ
          (fun τ hτ ↦ (hdom τ hτ).1) (hγ0 ▸ hx₀_r) (by rw [hγ0, hdγ0]; exact hfc0)
        have h1 := hap.2.2.2 (by rwa [hγ0, hdγ0]) t ht
        rw [geoK_def, hγ0, hdγ0] at h1
        change 2 * (r_min / 2) ≤ γ t 1
        dsimp only [r_min, K_top, K₀]; linarith,
       fun h ↦ absurd h (by decide)⟩

private lemma future_causal_geodesic_mode2 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {x₀ v₀ : Fin 4 → ℝ} (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 < x₀ 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) x₀ v₀)
    (hL_pos : 0 < bondiAngularMomentumSq x₀ v₀)
    (hsin0 : Real.sin (x₀ 2) ≠ 0) (hv3 : v₀ 3 ≠ 0) :
    ∃ γ : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
      IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s) := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  let K₀ := g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + v₀ 1)
  have hpole : Real.sin (x₀ 2) = 0 → v₀ 3 = 0 := fun hsin ↦ absurd hsin hsin0
  let K_top := K₀ * Real.exp (geoCK ε h / (2 * ε))
  let r_min := Real.sqrt (bondiAngularMomentumSq x₀ v₀) * k / (2 * K_top)
  let sin_min :=
    |(x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * v₀ 3| / Real.sqrt (bondiAngularMomentumSq x₀ v₀)
  have hrmin_pos : 0 < r_min := by
    have hK0 := geo_K0_pos_of_futureCausal hε₀ hε₁ hh hx₀_u hx₀_r hfc0 hpole
    have hKt := mul_pos hK0 (Real.exp_pos (geoCK ε h / (2 * ε)))
    dsimp only [r_min]; positivity
  have hsin_pos : 0 < sin_min := by
    dsimp only [sin_min]
    exact div_pos (abs_pos.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx₀_r.ne')
      (pow_ne_zero 2 hsin0)) hv3)) (Real.sqrt_pos.mpr hL_pos)
  refine nonradial_clamped_ext hε₀ hε₁ hh hsol hx₀_u hx₀_r hfc0 hpole hL_pos 2 (by decide)
    (half_pos hrmin_pos) (half_pos hsin_pos)
    ⟨fun h ↦ absurd h (by decide),
      fun _ ↦ ⟨by linarith [(geo_r_min_le_init hε₀ hε₁ hh hx₀_u hx₀_r hfc0 hpole).2.2],
        by linarith [geo_sin_min_le_init x₀ v₀ hL_pos]⟩⟩
    fun J γ hJ h0 hJ_nn hγ hγ0 hdγ0 hdom t ht ↦
      ⟨fun h ↦ absurd h (by decide), fun _ ↦ by
        have hap := geodesic_apriori_on_convex hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ
          (fun τ hτ ↦ (hdom τ hτ).1) (hγ0 ▸ hx₀_r) (by rw [hγ0, hdγ0]; exact hfc0)
        have h1 := hap.2.2.2 (by rwa [hγ0, hdγ0]) t ht
        rw [geoK_def, hγ0, hdγ0] at h1
        have hr_ge : 2 * (r_min / 2) ≤ γ t 1 := by
          dsimp only [r_min, K_top, K₀]; linarith
        have hL_eq : bondiAngularMomentumSq x₀ v₀ =
            (γ t 1) ^ 4 * ((deriv γ t 2) ^ 2 + Real.sin (γ t 2) ^ 2 * (deriv γ t 3) ^ 2) := by
          have hc := bondiAngularMomentumSq_conserved hJ hγ h0 ht
          rw [hγ0, hdγ0] at hc; nth_rw 2 [bondiAngularMomentumSq_apply] at hc; exact hc
        have haz : (γ t 1) ^ 2 * Real.sin (γ t 2) ^ 2 * deriv γ t 3 =
            (x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * v₀ 3 := by
          have hc := bondiAzimuthalMomentum_conserved hJ hγ ht h0
          rwa [hγ0, hdγ0] at hc
        have hsq : ((γ t 1) ^ 2 * Real.sin (γ t 2) ^ 2 * deriv γ t 3) ^ 2 ≤
            bondiAngularMomentumSq x₀ v₀ * Real.sin (γ t 2) ^ 2 := by
          rw [hL_eq]; nlinarith [sq_nonneg ((γ t 1) ^ 2 * Real.sin (γ t 2) * deriv γ t 2)]
        have hrt := Real.sqrt_le_sqrt hsq
        rw [haz, Real.sqrt_sq_eq_abs, Real.sqrt_mul hL_pos.le, Real.sqrt_sq_eq_abs] at hrt
        have hsin_ge : sin_min ≤ |Real.sin (γ t 2)| := by
          dsimp only [sin_min]
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hL_pos)]
          exact hrt.trans_eq (mul_comm _ _)
        exact ⟨hr_ge, by linarith⟩⟩

/--
Future causal geodesic completeness of the Bondi–Sachs spacetime `(g, q) = (metricG h, metricQ h)`
for any classical solution `h ∈ InSpaceX ε` (`0 < ε < 1`) of `IsReducedESFSolution h`.
-/
theorem future_causal_geodesic_completeness {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h) :
    (∀ {J : Set ℝ} {γ : ℝ → Fin 4 → ℝ}, Convex ℝ J → (0 : ℝ) ∈ J → (∀ s ∈ J, 0 ≤ s) →
      IsBondiGeodesicOn (metricG h) (metricQ h) γ J →
      (∀ s ∈ J, 0 ≤ γ s 0) → 0 < γ 0 1 →
      IsFutureCausalBondiVec (metricG h) (metricQ h) (γ 0) (deriv γ 0) →
      MonotoneOn (fun s ↦ γ s 0) J ∧ 0 < geoK (metricG h) (metricQ h) γ 0 ∧
        (∀ s ∈ J, 0 < γ s 1 ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s) ∧
          0 ≤ deriv γ s 0 ∧
          deriv γ s 0 ≤ deriv γ 0 0 *
            Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) ∧
          metricG h (γ s 0) (γ s 1) * deriv γ s 0 ≤
            metricG h (γ 0 0) (γ 0 1) * deriv γ 0 0 *
              Real.exp ((geoCgr ε h + geoCgu ε h + geoCgr ε h * metricLowerBound ε h) /
                (2 * ε * metricLowerBound ε h)) ∧
          geoK (metricG h) (metricQ h) γ 0 * Real.exp (-(geoCK ε h / (2 * ε))) ≤
            geoK (metricG h) (metricQ h) γ s ∧
          geoK (metricG h) (metricQ h) γ s ≤
            geoK (metricG h) (metricQ h) γ 0 * Real.exp (geoCK ε h / (2 * ε)) ∧
          geoK (metricG h) (metricQ h) γ s ≤
            geoK (metricG h) (metricQ h) γ 0 *
              Real.exp ((geoCK ε h * deriv γ 0 0 *
                Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) + 1) * s) ∧
          deriv γ s 0 ≤ (2 / metricLowerBound ε h ^ 2) * geoK (metricG h) (metricQ h) γ s ∧
          |deriv γ s 1| ≤ (1 / metricLowerBound ε h + 2 / metricLowerBound ε h ^ 2) *
            geoK (metricG h) (metricQ h) γ s) ∧
        (0 < bondiAngularMomentumSq (γ 0) (deriv γ 0) → ∀ s ∈ J,
          Real.sqrt (bondiAngularMomentumSq (γ 0) (deriv γ 0)) * metricLowerBound ε h /
            (2 * (geoK (metricG h) (metricQ h) γ 0 * Real.exp (geoCK ε h / (2 * ε)))) ≤
            γ s 1)) ∧
    (∀ (x₀ v₀ : Fin 4 → ℝ), 0 ≤ x₀ 0 → 0 < x₀ 1 →
      (Real.sin (x₀ 2) = 0 → v₀ 3 = 0) →
      IsFutureCausalBondiVec (metricG h) (metricQ h) x₀ v₀ →
      (0 < bondiAngularMomentumSq x₀ v₀ →
        ∃ γ : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
          IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ici 0) ∧
          ∀ s ≥ 0, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
            IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s)) ∧
      (bondiAngularMomentumSq x₀ v₀ = 0 →
        (∃ γ : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
            IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ici 0) ∧
            ∀ s ≥ 0, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
              IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s)) ∨
        (∃ (s₀ : ℝ) (γ : ℝ → Fin 4 → ℝ), 0 < s₀ ∧ γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
            IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ico 0 s₀) ∧
            (∀ s ∈ Ico 0 s₀, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
              IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s)) ∧
            γ s₀ = ![γ s₀ 0, 0, x₀ 2, x₀ 3] ∧
            ContinuousWithinAt γ (Iic s₀) s₀ ∧
            Tendsto (fun s ↦ γ s 0) (𝓝[<] s₀) (𝓝 (γ s₀ 0)) ∧
            Tendsto (fun s ↦ γ s 1) (𝓝[<] s₀) (𝓝 0) ∧
            BddAbove ((fun s ↦ |γ s 0|) '' Ico 0 s₀) ∧
            (∀ i : Fin 4, BddAbove ((fun s ↦ |deriv γ s i|) '' Ico 0 s₀)) ∧
            ∃ (v_in : Fin 4 → ℝ) (γ_out : ℝ → Fin 4 → ℝ),
              HasDerivWithinAt γ v_in (Iic s₀) s₀ ∧
              Tendsto (deriv γ) (𝓝[<] s₀) (𝓝 v_in) ∧
              v_in 1 < 0 ∧ v_in 2 = 0 ∧ v_in 3 = 0 ∧
              let v_out := transmitAxisVel (metricG h) (γ s₀ 0) v_in
              γ_out s₀ = ![γ s₀ 0, 0, x₀ 2, x₀ 3] ∧
              ContinuousOn γ_out (Ici s₀) ∧
              HasDerivWithinAt γ_out v_out (Ici s₀) s₀ ∧
              Tendsto (deriv γ_out) (𝓝[>] s₀) (𝓝 v_out) ∧
              IsFutureCausalBondiVec (metricG h) (metricQ h)
                ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_out ∧
              0 < v_out 1 ∧ v_out 2 = 0 ∧ v_out 3 = 0 ∧
              bondiQuadraticForm (metricG h) (metricQ h) ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_out =
                bondiQuadraticForm (metricG h) (metricQ h) ![γ s₀ 0, 0, x₀ 2, x₀ 3] v_in ∧
              metricG h (γ s₀ 0) 0 * (metricQ h (γ s₀ 0) 0 * v_out 0 + v_out 1) =
                metricG h (γ s₀ 0) 0 * (metricQ h (γ s₀ 0) 0 * v_in 0 + v_in 1) ∧
              MonotoneOn (fun s ↦ γ_out s 0) (Ici s₀) ∧
              (∀ s ≥ s₀, 0 ≤ γ_out s 0 ∧ 0 ≤ γ_out s 1 ∧
                γ_out s 2 = x₀ 2 ∧ γ_out s 3 = x₀ 3) ∧
              IsBondiGeodesicOn (metricG h) (metricQ h) γ_out {s ∈ Ioi s₀ | 0 < γ_out s 1} ∧
              (∀ s ∈ Ioi s₀, 0 < γ_out s 1 →
                IsFutureCausalBondiVec (metricG h) (metricQ h) (γ_out s) (deriv γ_out s)) ∧
              (∀ T ≥ s₀, Set.Finite {s ∈ Icc s₀ T | γ_out s 1 = 0}) ∧
              (∀ t > s₀, γ_out t 1 = 0 →
                ∃ v_t_in : Fin 4 → ℝ,
                  HasDerivWithinAt γ_out v_t_in (Iic t) t ∧
                  Tendsto (deriv γ_out) (𝓝[<] t) (𝓝 v_t_in) ∧
                  v_t_in 1 < 0 ∧ v_t_in 2 = 0 ∧ v_t_in 3 = 0 ∧
                  let v_t_out := transmitAxisVel (metricG h) (γ_out t 0) v_t_in
                  HasDerivWithinAt γ_out v_t_out (Ici t) t ∧
                  Tendsto (deriv γ_out) (𝓝[>] t) (𝓝 v_t_out) ∧
                  IsFutureCausalBondiVec (metricG h) (metricQ h)
                    ![γ_out t 0, 0, x₀ 2, x₀ 3] v_t_out ∧
                  0 < v_t_out 1 ∧ v_t_out 2 = 0 ∧ v_t_out 3 = 0 ∧
                  bondiQuadraticForm (metricG h) (metricQ h)
                    ![γ_out t 0, 0, x₀ 2, x₀ 3] v_t_out =
                    bondiQuadraticForm (metricG h) (metricQ h)
                      ![γ_out t 0, 0, x₀ 2, x₀ 3] v_t_in ∧
                  metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_out 0 + v_t_out 1) =
                    metricG h (γ_out t 0) 0 *
                      (metricQ h (γ_out t 0) 0 * v_t_in 0 + v_t_in 1))))) := by
  refine ⟨fun hJ h0 hJ_nn hγ hu_nn hr0 hfc0 ↦
    geodesic_apriori_on_convex hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ hu_nn hr0 hfc0,
    fun x₀ v₀ hx₀_u hx₀_r hpole hfc0 ↦ ⟨fun hL_pos ↦ ?_, fun hL_zero ↦ ?_⟩⟩
  · by_cases hv3 : v₀ 3 = 0
    · exact future_causal_geodesic_mode1 hε₀ hε₁ hh hsol hx₀_u hx₀_r hfc0 hL_pos hv3
    · have hsin0 : Real.sin (x₀ 2) ≠ 0 := fun hsin ↦ hv3 (hpole hsin)
      exact future_causal_geodesic_mode2 hε₀ hε₁ hh hsol hx₀_u hx₀_r hfc0 hL_pos hsin0 hv3
  · rw [bondiAngularMomentumSq_apply] at hL_zero
    have hsum : (v₀ 2) ^ 2 + Real.sin (x₀ 2) ^ 2 * (v₀ 3) ^ 2 = 0 :=
      (mul_eq_zero.mp hL_zero).resolve_left (pow_ne_zero 4 hx₀_r.ne')
    have hv2 : v₀ 2 = 0 := by nlinarith [sq_nonneg (Real.sin (x₀ 2) * v₀ 3)]
    have hv3 : v₀ 3 = 0 := by
      by_cases hsin : Real.sin (x₀ 2) = 0
      · exact hpole hsin
      · have hsq : Real.sin (x₀ 2) ^ 2 * (v₀ 3) ^ 2 = 0 := by nlinarith [sq_nonneg (v₀ 2)]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hsin))
    exact future_causal_geodesic_mode0 hε₀ hε₁ hh hsol hx₀_u hx₀_r hfc0 hv2 hv3

end Papers.arxiv_2404_19493
