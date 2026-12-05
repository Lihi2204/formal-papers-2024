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

public import Papers.arxiv_2404_19493.BondiGeometryAndMass
public import Papers.arxiv_2404_19493.GeodesicCompleteness
public import Papers.arxiv_2404_19493.GlobalExistence
public import Papers.arxiv_2404_19493.UniquenessAndScaling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Theorem (`Theorem \ref{M}`) and Scale-Dependent Decay Counterexample

Assembles the unit-scale global classical existence (`unitScale_global_existence_of_lt`),
global uniqueness (`global_uniqueness_inSpaceX`), scaling invariance (`rescaleInit`, `rescaleSol`),
future causal geodesic completeness (`future_causal_geodesic_completeness`), and vanishing of the
final Bondi mass (`hasFinalBondiMass_zero_of_half_lt`) to prove the main result (`Theorem \ref{M}`,
here `theorem_1_1` and `theorem_1_1_full_system`) for the reduced spherically symmetric
Einstein–scalar-field system (`\eqref{D}`), inside `Papers.«arxiv-2404.19493»`. Also provides a
non-degenerate intended-domain witness (`theorem_1_1_sample_witness`) and formalizes the
counterexamples (`counterexample_decay_const_depends_on_scale`,
`counterexample_deriv_decay_const_depends_on_scale`) to the source claim that the spacetime decay
constant `C` depends on `ε` alone.

## Main declarations

- `smallDataDelta`, `smallDataDelta_def`, `smallDataDelta_pos`
- `inSpaceX_of_decay_bounds`
- `theorem_1_1`, `theorem_1_1_full_system`, `theorem_1_1_sample_witness`
- `counterexample_decay_const_depends_on_scale`, `counterexample_deriv_decay_const_depends_on_scale`

## Source correspondence

Formalizes Theorem `\ref{M}` (lines 290–306) and its proof in Section 3 (lines 834–892) of Chuxiao
Liu and Xiao Zhang, *Spherically symmetric Einstein-scalar-field equations for slowly particle-like
decaying null infinity*, `sesf-lz241221-final.tex`
(`arXiv:2404.19493v1`, `CC0 1.0`), under standard Lean axioms.

## Formalization notes

At lines 301–304 (Theorem `\ref{M}`) and lines 853–855 (`Proof of Theorem \ref{M}`), the preprint
states that the decay constant `C` in `|h(u, r)| ≤ C / (1 + u + r)^ε` and
`|∂_r h(u, r)| ≤ C / (1 + u + r)^{1+ε}` depends only on `ε`. Because the rescaling
`h(u, r) = \hat h(u / a, r / a)` introduces a scale factor `max (a^ε) (max 1 a⁻¹)` between
`‖h‖_X` and `‖\hat h‖_X`, `C` necessarily depends on both `ε` and the initial-data scale `a` (as
disproved by `counterexample_decay_const_depends_on_scale` and
`counterexample_deriv_decay_const_depends_on_scale`).
-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Smallness threshold and decay-to-`InSpaceX` equivalence -/

/-- Small-data threshold `δ(ε) = Φ(C(ε), \tilde x(ε))` depending only on `ε ∈ (0, 1)`. -/
noncomputable def smallDataDelta (ε : ℝ) : ℝ := barrierPhi (iterStepConst ε) (xTilde ε)

/-- Unconditional defining equation for `smallDataDelta`. -/
theorem smallDataDelta_def (ε : ℝ) :
    smallDataDelta ε = barrierPhi (iterStepConst ε) (xTilde ε) := by rw [smallDataDelta]

/-- Positivity of `smallDataDelta ε` for `0 < ε < 1`. -/
theorem smallDataDelta_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < smallDataDelta ε :=
  barrierPhi_xTilde_pos hε₀ hε₁

/-- Any `C¹` field on `[0, ∞) × [0, ∞)` satisfying the weighted pointwise decay bounds belongs to
`InSpaceX ε`. -/
theorem inSpaceX_of_decay_bounds {ε : ℝ} {h : ℝ → ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 (uncurry h) (Ici 0 ×ˢ Ici 0))
    (hbd : ∃ C : ℝ, ∀ u ≥ 0, ∀ r ≥ 0,
      |h u r| ≤ C / (1 + u + r) ^ ε ∧
        |derivWithin (h u) (Ici 0) r| ≤ C / (1 + u + r) ^ (1 + ε)) :
    InSpaceX ε h := by
  obtain ⟨C, hC⟩ := hbd
  refine ⟨hc, ⟨2 * C, ?_⟩⟩
  rintro _ ⟨u, hu, r, hr, rfl⟩
  have hur : 0 < 1 + u + r := by linarith
  have hp1 : 0 < (1 + u + r) ^ ε := Real.rpow_pos_of_pos hur ε
  have hp2 : 0 < (1 + u + r) ^ (1 + ε) := Real.rpow_pos_of_pos hur (1 + ε)
  have ht1 : (1 + u + r) ^ ε * |h u r| ≤ C := by
    calc (1 + u + r) ^ ε * |h u r|
        ≤ (1 + u + r) ^ ε * (C / (1 + u + r) ^ ε) :=
          mul_le_mul_of_nonneg_left (hC u hu r hr).1 hp1.le
      _ = C := mul_div_cancel₀ C hp1.ne'
  have ht2 : (1 + u + r) ^ (1 + ε) * |derivWithin (h u) (Ici 0) r| ≤ C := by
    calc (1 + u + r) ^ (1 + ε) * |derivWithin (h u) (Ici 0) r|
        ≤ (1 + u + r) ^ (1 + ε) * (C / (1 + u + r) ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left (hC u hu r hr).2 hp2.le
      _ = C := mul_div_cancel₀ C hp2.ne'
  rw [xPointwise_def]
  linarith

/-! ### Main global existence, uniqueness, geodesic completeness, and Bondi mass theorem -/

/-- Global classical existence, uniqueness in the weighted `C¹` space, weighted decay estimates,
future causal geodesic completeness, and vanishing of the final Bondi mass for `1 / 2 < ε < 1`
under small scale-invariant initial data `HasSmallInitData ε (smallDataDelta ε) h₀`. -/
theorem theorem_1_1 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hsmall : HasSmallInitData ε (smallDataDelta ε) h₀) :
    ∃ h : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (uncurry h) (Ici 0 ×ˢ Ici 0) ∧
      IsReducedESFSolution h ∧
      IsFullReducedESFSolution (fun u r ↦ radialAvg (h u) r) h (metricG h) (metricQ h) ∧
      (∀ r ≥ 0, h 0 r = h₀ r) ∧
      InSpaceX ε h ∧
      (∃ C > 0, xNorm ε h ≤ C ∧ ∀ u ≥ 0, ∀ r ≥ 0,
        |h u r| ≤ C / (1 + u + r) ^ ε ∧
          |derivWithin (h u) (Ici 0) r| ≤ C / (1 + u + r) ^ (1 + ε)) ∧
      (∀ h' : ℝ → ℝ → ℝ,
        ContDiffOn ℝ 1 (uncurry h') (Ici 0 ×ˢ Ici 0) →
        (∃ C' : ℝ, ∀ u ≥ 0, ∀ r ≥ 0,
          |h' u r| ≤ C' / (1 + u + r) ^ ε ∧
            |derivWithin (h' u) (Ici 0) r| ≤ C' / (1 + u + r) ^ (1 + ε)) →
        IsReducedESFSolution h' → (∀ r ≥ 0, h' 0 r = h₀ r) →
        ∀ u ≥ 0, ∀ r ≥ 0, h' u r = h u r) ∧
      (∀ h' : ℝ → ℝ → ℝ, InSpaceX ε h' → IsReducedESFSolution h' →
        (∀ r ≥ 0, h' 0 r = h₀ r) → ∀ u ≥ 0, ∀ r ≥ 0, h' u r = h u r) ∧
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
                        (metricQ h (γ_out t 0) 0 * v_t_in 0 + v_t_in 1))))) ∧
      (1 / 2 < ε → HasFinalBondiMass h 0 ∧ HasFinalBCMass h 0 ∧
        ∀ u ≥ 0, bcMassAt h u = bondiMassAt h u) := by
  obtain ⟨a, ha, hbdd_a, hlt_a⟩ := hsmall
  have hhat_c1 : ContDiffOn ℝ 1 (rescaleInit a h₀) (Ici 0) := contDiffOn_rescaleInit ha hh₀
  obtain ⟨hbdd_iff, hnorm_eq⟩ := initScaleNorm_rescaleInit_one_eq (ε := ε) ha hh₀
  have hbdd_1 : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε (rescaleInit a h₀) 1 r } :=
    hbdd_iff.mp hbdd_a
  have hlt_1 : initScaleNorm ε (rescaleInit a h₀) 1 < barrierPhi (iterStepConst ε) (xTilde ε) := by
    rw [hnorm_eq]; exact hlt_a
  obtain ⟨x, hx, hhat_inX, hhat_norm, hhat_sol, hhat_init⟩ :=
    unitScale_global_existence_of_lt hε₀ hε₁ hhat_c1 hbdd_1 hlt_1
  let h := rescaleSol a (iterLimit (rescaleInit a h₀))
  have hsol : IsReducedESFSolution h := isReducedESFSolution_rescaleSol ha hhat_sol
  obtain ⟨hinX, hx_le⟩ := inSpaceX_rescaleSol hε₀ ha hhat_inX
  have hinit : ∀ r ≥ 0, h 0 r = h₀ r := fun r hr ↦ by
    dsimp [h]
    rw [rescaleSol_def, zero_div, hhat_init (r / a) (div_nonneg hr ha.le), rescaleInit_def,
      mul_div_cancel₀ r ha.ne']
  let K : ℝ := max (a ^ ε) (max 1 a⁻¹)
  have hK_ge1 : 1 ≤ K := (le_max_left 1 a⁻¹).trans (le_max_right _ _)
  let C : ℝ := K * x
  have hC_pos : 0 < C := mul_pos (zero_lt_one.trans_le hK_ge1) hx.1
  have hx_C : xNorm ε h ≤ C :=
    hx_le.trans (mul_le_mul_of_nonneg_left hhat_norm (zero_le_one.trans hK_ge1))
  have hdec : ∀ u ≥ 0, ∀ r ≥ 0,
      |h u r| ≤ C / (1 + u + r) ^ ε ∧
        |derivWithin (h u) (Ici 0) r| ≤ C / (1 + u + r) ^ (1 + ε) := fun u hu r hr ↦
    ⟨(abs_apply_le_of_inSpaceX hinX hu hr).trans
        (div_le_div_of_nonneg_right hx_C (Real.rpow_nonneg (by linarith) _)),
      (abs_derivWithin_le_of_inSpaceX hinX hu hr).trans
        (div_le_div_of_nonneg_right hx_C (Real.rpow_nonneg (by linarith) _))⟩
  have huniq_X : ∀ h' : ℝ → ℝ → ℝ, InSpaceX ε h' → IsReducedESFSolution h' →
      (∀ r ≥ 0, h' 0 r = h₀ r) → ∀ u ≥ 0, ∀ r ≥ 0, h' u r = h u r :=
    fun h' hh' hsol' hinit' ↦ global_uniqueness_inSpaceX hε₀ hε₁ hh' hinX hsol' hsol
      fun r hr ↦ (hinit' r hr).trans (hinit r hr).symm
  have huniq_dec : ∀ h' : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (uncurry h') (Ici 0 ×ˢ Ici 0) →
      (∃ C' : ℝ, ∀ u ≥ 0, ∀ r ≥ 0,
        |h' u r| ≤ C' / (1 + u + r) ^ ε ∧
          |derivWithin (h' u) (Ici 0) r| ≤ C' / (1 + u + r) ^ (1 + ε)) →
      IsReducedESFSolution h' → (∀ r ≥ 0, h' 0 r = h₀ r) →
      ∀ u ≥ 0, ∀ r ≥ 0, h' u r = h u r := fun h' hc' hbd' hsol' hinit' ↦
    huniq_X h' (inSpaceX_of_decay_bounds hc' hbd') hsol' hinit'
  refine ⟨h, hsol.1, hsol, (isFullReducedESFSolution_iff_of_canonical h).mpr hsol, hinit,
    hinX, ⟨C, hC_pos, hx_C, hdec⟩, huniq_dec, huniq_X,
    (future_causal_geodesic_completeness hε₀ hε₁ hinX hsol).2, fun hhalf ↦ ?_⟩
  exact ⟨hasFinalBondiMass_zero_of_half_lt hhalf hε₁ hinX,
    hasFinalBCMass_zero_of_half_lt hhalf hε₁ hinX,
    fun u hu ↦ (bcMass_eq_bondiMass_of_half_lt hhalf hε₁ hinX hu).2⟩

/-- Full four-field system `(φ, h, g, q)` version together with the quantitative a priori causal
geodesic bounds from `future_causal_geodesic_completeness`. -/
theorem theorem_1_1_full_system {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    (hsmall : HasSmallInitData ε (smallDataDelta ε) h₀) :
    ∃ h : ℝ → ℝ → ℝ,
      IsFullReducedESFSolution (fun u r ↦ radialAvg (h u) r) h (metricG h) (metricQ h) ∧
      (∀ r ≥ 0, h 0 r = h₀ r) ∧
      InSpaceX ε h ∧
      (∀ h' : ℝ → ℝ → ℝ, InSpaceX ε h' → IsReducedESFSolution h' →
        (∀ r ≥ 0, h' 0 r = h₀ r) → ∀ u ≥ 0, ∀ r ≥ 0, h' u r = h u r) ∧
      (∀ {J : Set ℝ} {γ : ℝ → Fin 4 → ℝ}, Convex ℝ J → (0 : ℝ) ∈ J → (∀ s ∈ J, 0 ≤ s) →
        IsBondiGeodesicOn (metricG h) (metricQ h) γ J →
        (∀ s ∈ J, 0 ≤ γ s 0) → 0 < γ 0 1 →
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ 0) (deriv γ 0) →
        MonotoneOn (fun s ↦ γ s 0) J ∧ 0 < geoK (metricG h) (metricQ h) γ 0 ∧
          (∀ s ∈ J, 0 < γ s 1 ∧
            IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s))) ∧
      (1 / 2 < ε → HasFinalBondiMass h 0 ∧ HasFinalBCMass h 0 ∧
        ∀ u ≥ 0, bcMassAt h u = bondiMassAt h u) := by
  obtain ⟨h, _, hsol, hfull, hinit, hinX, _, _, huniq, _, hmass⟩ :=
    theorem_1_1 hε₀ hε₁ hh₀ hsmall
  refine ⟨h, hfull, hinit, hinX, huniq, fun hJ h0 hJ_nn hγ hu_nn hr0 hfc0 ↦ ?_, hmass⟩
  obtain ⟨hmono, hK0, hall, _⟩ :=
    (future_causal_geodesic_completeness hε₀ hε₁ hinX hsol).1 hJ h0 hJ_nn hγ hu_nn hr0 hfc0
  exact ⟨hmono, hK0, fun s hs ↦ ⟨(hall s hs).1, (hall s hs).2.1⟩⟩

/-- Concrete non-vacuous intended-domain instantiation on `sampleInitialData η` (`η / (1 + r)²`)
for `1 / 2 < ε < 1` and `0 < η < smallDataDelta ε / 3`: verifies joint non-degenerate smallness
`0 < initInfNorm ε (sampleInitialData η) < smallDataDelta ε` and full global solution conclusions
including vanishing final Bondi mass. -/
theorem theorem_1_1_sample_witness {ε η : ℝ} (hε₀ : 1 / 2 < ε) (hε₁ : ε < 1)
    (hη₀ : 0 < η) (hηδ : η < smallDataDelta ε / 3) :
    0 < initInfNorm ε (sampleInitialData η) ∧
      initInfNorm ε (sampleInitialData η) < smallDataDelta ε ∧
      ∃ h : ℝ → ℝ → ℝ,
        ContDiffOn ℝ 1 (uncurry h) (Ici 0 ×ˢ Ici 0) ∧
        IsReducedESFSolution h ∧
        (∀ r ≥ 0, h 0 r = sampleInitialData η r) ∧
        InSpaceX ε h ∧
        HasFinalBondiMass h 0 ∧
        HasFinalBCMass h 0 := by
  have hε_pos : 0 < ε := by linarith
  obtain ⟨hinf_pos, hinf_lt⟩ := initInfNorm_sampleInitialData_mem_Ioo hε_pos hε₁ hη₀ hηδ
  have hsmall := hasSmallInitData_sampleInitialData hε_pos hε₁ hη₀ hηδ
  obtain ⟨h, hc1, hsol, _, hinit, hinX, _, _, _, _, hmass⟩ :=
    theorem_1_1 hε_pos hε₁ (contDiffOn_sampleInitialData η) hsmall
  obtain ⟨hmb, hmbc, _⟩ := hmass hε₀
  exact ⟨hinf_pos, hinf_lt, h, hc1, hsol, hinit, hinX, hmb, hmbc⟩

/-! ### Source erratum counterexamples: decay constant `C` depends on initial-data scale `a` -/

private lemma derivWithin_sampleInitialData_div {η a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    derivWithin (fun s ↦ sampleInitialData η (s / a)) (Ici 0) r =
      a⁻¹ * derivWithin (sampleInitialData η) (Ici 0) (r / a) := by
  have hg : HasDerivWithinAt (fun s : ℝ ↦ s / a) a⁻¹ (Ici 0) r := by
    simpa [div_eq_inv_mul] using ((hasDerivAt_id r).div_const a).hasDerivWithinAt
  have hf : HasDerivWithinAt (sampleInitialData η)
      (derivWithin (sampleInitialData η) (Ici 0) (r / a)) (Ici 0) (r / a) :=
    ((contDiffOn_sampleInitialData η).differentiableOn one_ne_zero _
      (div_nonneg hr ha.le)).hasDerivWithinAt
  have hcomp := hf.comp r hg fun s hs ↦ div_nonneg hs ha.le
  rw [show (fun s ↦ sampleInitialData η (s / a)) = sampleInitialData η ∘ (fun s ↦ s / a) from rfl,
    hcomp.derivWithin (uniqueDiffOn_Ici 0 r hr), mul_comm]

private lemma initSlicePointwise_sampleInitialData_scaled_le {ε η a b r : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    initSlicePointwise ε (fun s ↦ sampleInitialData η (s / a)) b r ≤
      (1 + a / b) ^ ε * η + (1 + a / b) ^ (1 + ε) * (2 * (b / a) * η) := by
  have hc0 : 0 ≤ 1 + a / b := by positivity
  have h1r : 1 ≤ 1 + r / a := by linarith [div_nonneg hr ha.le]
  have hdiv : 1 + r / b ≤ (1 + a / b) * (1 + r / a) := by
    have hdiff : (1 + a / b) * (1 + r / a) - (1 + r / b) = a / b + r / a := by
      field_simp [ha.ne', hb.ne']; ring
    linarith [div_pos ha hb, div_nonneg hr ha.le]
  have hpow1 : (1 + r / b) ^ ε ≤ (1 + a / b) ^ ε * (1 + r / a) ^ 2 := by
    calc (1 + r / b) ^ ε
        ≤ ((1 + a / b) * (1 + r / a)) ^ ε :=
          Real.rpow_le_rpow (add_nonneg zero_le_one (div_nonneg hr hb.le)) hdiv hε₀.le
      _ = (1 + a / b) ^ ε * (1 + r / a) ^ ε := Real.mul_rpow hc0 (by linarith)
      _ ≤ (1 + a / b) ^ ε * (1 + r / a) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1r (by linarith))
            (by positivity)
      _ = (1 + a / b) ^ ε * (1 + r / a) ^ 2 := by norm_num
  have hpow2 : (1 + r / b) ^ (1 + ε) ≤ (1 + a / b) ^ (1 + ε) * (1 + r / a) ^ 3 := by
    calc (1 + r / b) ^ (1 + ε)
        ≤ ((1 + a / b) * (1 + r / a)) ^ (1 + ε) :=
          Real.rpow_le_rpow (add_nonneg zero_le_one (div_nonneg hr hb.le)) hdiv (by linarith)
      _ = (1 + a / b) ^ (1 + ε) * (1 + r / a) ^ (1 + ε) := Real.mul_rpow hc0 (by linarith)
      _ ≤ (1 + a / b) ^ (1 + ε) * (1 + r / a) ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1r (by linarith))
            (by positivity)
      _ = (1 + a / b) ^ (1 + ε) * (1 + r / a) ^ 3 := by norm_num
  have hderiv : derivWithin (fun s ↦ sampleInitialData η (s / a)) (Ici 0) r =
      a⁻¹ * derivWithin (sampleInitialData η) (Ici 0) (r / a) :=
    derivWithin_sampleInitialData_div ha hr
  have habs0 : |sampleInitialData η (r / a)| = η / (1 + r / a) ^ 2 := by
    rw [sampleInitialData_def, abs_of_pos (div_pos hη (by positivity))]
  have habs1 : |b * derivWithin (fun s ↦ sampleInitialData η (s / a)) (Ici 0) r| =
      2 * (b / a) * η / (1 + r / a) ^ 3 := by
    rw [hderiv, derivWithin_sampleInitialData η (div_nonneg hr ha.le),
      show b * (a⁻¹ * (-2 * η / (1 + r / a) ^ 3)) =
        -(2 * (b / a) * η / (1 + r / a) ^ 3) from by ring,
      abs_neg, abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
  rw [initSlicePointwise_def, habs0, habs1]
  have ht1 : (1 + r / b) ^ ε * (η / (1 + r / a) ^ 2) ≤ (1 + a / b) ^ ε * η := by
    calc (1 + r / b) ^ ε * (η / (1 + r / a) ^ 2)
        ≤ ((1 + a / b) ^ ε * (1 + r / a) ^ 2) * (η / (1 + r / a) ^ 2) := by gcongr
      _ = (1 + a / b) ^ ε * η := by field_simp
  have ht2 : (1 + r / b) ^ (1 + ε) * (2 * (b / a) * η / (1 + r / a) ^ 3) ≤
      (1 + a / b) ^ (1 + ε) * (2 * (b / a) * η) := by
    calc (1 + r / b) ^ (1 + ε) * (2 * (b / a) * η / (1 + r / a) ^ 3)
        ≤ ((1 + a / b) ^ (1 + ε) * (1 + r / a) ^ 3) * (2 * (b / a) * η / (1 + r / a) ^ 3) := by
          gcongr
      _ = (1 + a / b) ^ (1 + ε) * (2 * (b / a) * η) := by field_simp
  exact add_le_add ht1 ht2

private lemma scaled_sampleInitialData_small_and_pos {ε η δ a : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη₀ : 0 < η) (hηδ : η < δ / 3) (ha : 0 < a) :
    let h₀ : ℝ → ℝ := fun r ↦ sampleInitialData η (r / a)
    ContDiffOn ℝ 1 h₀ (Ici 0) ∧ HasSmallInitData ε δ h₀ ∧
      0 < initInfNorm ε h₀ ∧ initInfNorm ε h₀ < δ := by
  intro h₀
  have hc1 : ContDiffOn ℝ 1 h₀ (Ici 0) :=
    (contDiffOn_rescaleInit (inv_pos.mpr ha) (contDiffOn_sampleInitialData η)).congr
      fun _ _ ↦ by simp [h₀, rescaleInit_def, div_eq_inv_mul]
  have hbdd_a : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ a r } := by
    refine ⟨(1 + 1 : ℝ) ^ ε * η + (1 + 1 : ℝ) ^ (1 + ε) * (2 * 1 * η), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    simpa [div_self ha.ne'] using
      initSlicePointwise_sampleInitialData_scaled_le hε₀ hε₁ hη₀ ha ha hr
  have hnorm_a : initScaleNorm ε h₀ a ≤ 3 * η := by
    refine csSup_le ⟨initSlicePointwise ε h₀ a 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hle : initSlicePointwise ε h₀ a r ≤ 1 ^ ε * η + 1 ^ (1 + ε) * (2 * (a / a) * η) := by
      have h1r : 1 ≤ 1 + r / a := by linarith [div_nonneg hr ha.le]
      have hpow1 : (1 + r / a) ^ ε ≤ (1 + r / a) ^ 2 := by
        calc (1 + r / a) ^ ε ≤ (1 + r / a) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1r (by linarith)
          _ = (1 + r / a) ^ 2 := by norm_num
      have hpow2 : (1 + r / a) ^ (1 + ε) ≤ (1 + r / a) ^ 3 := by
        calc (1 + r / a) ^ (1 + ε) ≤ (1 + r / a) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1r (by linarith)
          _ = (1 + r / a) ^ 3 := by norm_num
      have hderiv : derivWithin h₀ (Ici 0) r =
          a⁻¹ * derivWithin (sampleInitialData η) (Ici 0) (r / a) :=
        derivWithin_sampleInitialData_div ha hr
      have habs0 : |h₀ r| = η / (1 + r / a) ^ 2 := by
        dsimp [h₀]; rw [sampleInitialData_def, abs_of_pos (div_pos hη₀ (by positivity))]
      have habs1 : |a * derivWithin h₀ (Ici 0) r| = 2 * η / (1 + r / a) ^ 3 := by
        rw [hderiv, derivWithin_sampleInitialData η (div_nonneg hr ha.le),
          show a * (a⁻¹ * (-2 * η / (1 + r / a) ^ 3)) =
            -(2 * η / (1 + r / a) ^ 3) from by field_simp [ha.ne'],
          abs_neg, abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
      rw [initSlicePointwise_def, habs0, habs1, div_self ha.ne']
      have ht1 : (1 + r / a) ^ ε * (η / (1 + r / a) ^ 2) ≤ 1 ^ ε * η := by
        rw [Real.one_rpow, one_mul]
        calc (1 + r / a) ^ ε * (η / (1 + r / a) ^ 2)
            ≤ (1 + r / a) ^ 2 * (η / (1 + r / a) ^ 2) := by gcongr
          _ = η := by field_simp
      have ht2 : (1 + r / a) ^ (1 + ε) * (2 * η / (1 + r / a) ^ 3) ≤
          1 ^ (1 + ε) * (2 * 1 * η) := by
        rw [Real.one_rpow, one_mul, mul_one]
        calc (1 + r / a) ^ (1 + ε) * (2 * η / (1 + r / a) ^ 3)
            ≤ (1 + r / a) ^ 3 * (2 * η / (1 + r / a) ^ 3) := by gcongr
          _ = 2 * η := by field_simp
      exact add_le_add ht1 ht2
    simp only [Real.one_rpow, div_self ha.ne', one_mul, mul_one] at hle
    linarith
  have hsmall : HasSmallInitData ε δ h₀ := ⟨a, ha, hbdd_a, by linarith⟩
  have hinf_pos : 0 < initInfNorm ε h₀ := by
    refine hη₀.trans_le (le_csInf ⟨initScaleNorm ε h₀ a, a, ha, rfl⟩ ?_)
    rintro _ ⟨b, hb, rfl⟩
    have hbdd_b : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h₀ b r } :=
      ⟨(1 + a / b) ^ ε * η + (1 + a / b) ^ (1 + ε) * (2 * (b / a) * η),
        fun _ ⟨_, hr, hv⟩ ↦
          hv ▸ initSlicePointwise_sampleInitialData_scaled_le hε₀ hε₁ hη₀ ha hb hr⟩
    have h0 : η ≤ initSlicePointwise ε h₀ b 0 := by
      rw [initSlicePointwise_def, zero_div, add_zero, Real.one_rpow, one_mul]
      have hh0 : |h₀ 0| = η := by
        dsimp [h₀]; rw [zero_div, sampleInitialData_def, add_zero, one_pow, div_one, abs_of_pos hη₀]
      linarith [mul_nonneg (Real.rpow_nonneg zero_le_one (1 + ε))
        (abs_nonneg (b * derivWithin h₀ (Ici 0) 0))]
    exact h0.trans (le_csSup hbdd_b ⟨0, le_rfl, rfl⟩)
  exact ⟨hc1, hsmall, hinf_pos, hsmall.initInfNorm_lt⟩

/-- Disproof of a `C(ε)`-only decay constant for `h`: for any `0 < ε < 1`, any smallness radius
`δ > 0`, and any proposed constant `C : ℝ`, rescaling `sampleInitialData` at a sufficiently large
scale `a > 0` gives valid small `C¹` initial data `h₀` (`HasSmallInitData ε δ h₀` and
`0 < initInfNorm ε h₀ < δ`) for which every function `h` matching `h₀` on `u = 0` violates
`|h 0 r| ≤ C / (1 + 0 + r)^ε` at `r = a`. -/
theorem counterexample_decay_const_depends_on_scale {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hδ : 0 < δ) (C : ℝ) :
    ∃ h₀ : ℝ → ℝ, ContDiffOn ℝ 1 h₀ (Ici 0) ∧
      HasSmallInitData ε δ h₀ ∧
      0 < initInfNorm ε h₀ ∧ initInfNorm ε h₀ < δ ∧
      ∀ h : ℝ → ℝ → ℝ, (∀ r ≥ 0, h 0 r = h₀ r) →
        ∃ r ≥ 0, C / (1 + 0 + r) ^ ε < |h 0 r| := by
  let η : ℝ := δ / 6
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ / 3 := by dsimp [η]; linarith
  have htend : Tendsto (fun a : ℝ ↦ (1 + a) ^ ε * (η / 4)) atTop atTop :=
    ((tendsto_rpow_atTop hε₀).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).atTop_mul_const (by positivity)
  obtain ⟨a, ha_C, ha_pos⟩ :=
    ((htend.eventually (eventually_gt_atTop C)).and (eventually_gt_atTop (0 : ℝ))).exists
  let h₀ : ℝ → ℝ := fun r ↦ sampleInitialData η (r / a)
  obtain ⟨hc1, hsmall, hinf_pos, hinf_lt⟩ :=
    scaled_sampleInitialData_small_and_pos hε₀ hε₁ hη₀ hηδ ha_pos
  refine ⟨h₀, hc1, hsmall, hinf_pos, hinf_lt, fun h hinit ↦ ⟨a, ha_pos.le, ?_⟩⟩
  rw [hinit a ha_pos.le]
  have hh_a : |h₀ a| = η / 4 := by
    dsimp [h₀]
    rw [div_self ha_pos.ne', sampleInitialData_def, abs_of_pos (by positivity)]
    norm_num
  rw [hh_a, add_zero, div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  linarith [ha_C]

/-- Disproof of a `C(ε)`-only decay constant for `∂_r h`: for any `0 < ε < 1`, any smallness radius
`δ > 0`, and any proposed constant `C : ℝ`, rescaling `sampleInitialData` at a sufficiently small
scale `a > 0` gives valid small `C¹` initial data `h₀` (`HasSmallInitData ε δ h₀` and
`0 < initInfNorm ε h₀ < δ`) for which every function `h` matching `h₀` on `u = 0` violates
`|∂_r h(0, r)| ≤ C / (1 + 0 + r)^{1+ε}` at `r = 0`. -/
theorem counterexample_deriv_decay_const_depends_on_scale {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hδ : 0 < δ) (C : ℝ) :
    ∃ h₀ : ℝ → ℝ, ContDiffOn ℝ 1 h₀ (Ici 0) ∧
      HasSmallInitData ε δ h₀ ∧
      0 < initInfNorm ε h₀ ∧ initInfNorm ε h₀ < δ ∧
      ∀ h : ℝ → ℝ → ℝ, (∀ r ≥ 0, h 0 r = h₀ r) →
        ∃ r ≥ 0, C / (1 + 0 + r) ^ (1 + ε) < |derivWithin (h 0) (Ici 0) r| := by
  let η : ℝ := δ / 6
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ / 3 := by dsimp [η]; linarith
  let a : ℝ := η / (max C 0 + 1)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let h₀ : ℝ → ℝ := fun r ↦ sampleInitialData η (r / a)
  obtain ⟨hc1, hsmall, hinf_pos, hinf_lt⟩ :=
    scaled_sampleInitialData_small_and_pos hε₀ hε₁ hη₀ hηδ ha_pos
  refine ⟨h₀, hc1, hsmall, hinf_pos, hinf_lt, fun h hinit ↦ ⟨0, le_rfl, ?_⟩⟩
  have hdr_eq : derivWithin (h 0) (Ici 0) 0 = derivWithin h₀ (Ici 0) 0 :=
    derivWithin_congr (fun r hr ↦ hinit r hr) (hinit 0 le_rfl)
  have hderiv0 : derivWithin h₀ (Ici 0) 0 = a⁻¹ * (-2 * η) := by
    dsimp [h₀]
    rw [derivWithin_sampleInitialData_div ha_pos le_rfl, zero_div,
      derivWithin_sampleInitialData η le_rfl, add_zero, one_pow, div_one]
  rw [hdr_eq, hderiv0, abs_mul, abs_of_pos (inv_pos.mpr ha_pos),
    show (-2 : ℝ) * η = -(2 * η) from by ring, abs_neg, abs_of_pos (by positivity),
    add_zero, add_zero, Real.one_rpow, div_one]
  have hlt : max C 0 + 1 < 2 * (max C 0 + 1) := by linarith [le_max_right C 0]
  have hval : a⁻¹ * (2 * η) = 2 * (max C 0 + 1) := by
    dsimp [a]; field_simp [hη₀.ne']
  linarith [le_max_left C 0]

end Papers.arxiv_2404_19493
