module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.Taming
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.EulerPerturbation

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Sup

/-!
# tIPLAu and tIPLAc Algorithms, Rescaled Dynamics, and Continuous Interpolations

Time-rescaled Brownian motion (`B_t^{j,λ} := B_{λt}^j / √λ`), Gaussian increment laws and past
independence, discrete iterates, rescaled iterates, and continuous-time piecewise-linear Euler
interpolations for Algorithms 1 (`tIPLAu`) and 2 (`tIPLAc`) of Tim Johnston, Nikolaos Makras, and
Sotirios Sabanis, *Taming the Interacting Particle Langevin Algorithm: The Superlinear case*
(`arXiv:2403.19587`, `tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.tIplaVecToFinBM`, `Papers.arxiv_2403_19587.tIplaFinToVecBM`,
  `Papers.arxiv_2403_19587.isStandardBrownianVec_map_equiv`,
  `Papers.arxiv_2403_19587.tIplaScaledBM`,
  `Papers.arxiv_2403_19587.isStandardBrownianVec_tIplaScaledBM`,
  `Papers.arxiv_2403_19587.tIplaBMIncrement`,
  `Papers.arxiv_2403_19587.tIplaScaledBM_sub_nat`,
  `Papers.arxiv_2403_19587.hasIndepIncrements_of_isStandardBrownianVec`,
  `Papers.arxiv_2403_19587.iIndepFun_tIplaBMIncrement`,
  `Papers.arxiv_2403_19587.indepFun_tIplaBMIncrement`,
  `Papers.arxiv_2403_19587.hasLaw_tIplaBMIncrement_stdGaussian`,
  `Papers.arxiv_2403_19587.integral_tIplaBMIncrement_eq_zero`,
  `Papers.arxiv_2403_19587.integral_norm_sq_tIplaBMIncrement`.
* `Papers.arxiv_2403_19587.tIplaUDrift`, `Papers.arxiv_2403_19587.tIplaURescaleDrift`,
  `Papers.arxiv_2403_19587.tIplaUIter`, `Papers.arxiv_2403_19587.tIplaURescaleIter`,
  `Papers.arxiv_2403_19587.tIplaRescale_tIplaUIter`,
  `Papers.arxiv_2403_19587.tIplaUInterp`, `Papers.arxiv_2403_19587.tIplaURescaleInterp`,
  `Papers.arxiv_2403_19587.tIplaURescaleInterp_eq_tIplaRescale_tIplaUInterp`,
  `Papers.arxiv_2403_19587.tIplaURescaleInterp_nat`,
  `Papers.arxiv_2403_19587.isAdditiveNoiseProcess_tIplaURescaleInterp`,
  `Papers.arxiv_2403_19587.measurable_tIplaURescaleInterp`.
* `Papers.arxiv_2403_19587.tIplaCDrift`, `Papers.arxiv_2403_19587.tIplaCRescaleDrift`,
  `Papers.arxiv_2403_19587.tIplaCIter`, `Papers.arxiv_2403_19587.tIplaCRescaleIter`,
  `Papers.arxiv_2403_19587.tIplaRescale_tIplaCIter`,
  `Papers.arxiv_2403_19587.tIplaCInterp`, `Papers.arxiv_2403_19587.tIplaCRescaleInterp`,
  `Papers.arxiv_2403_19587.tIplaCRescaleInterp_eq_tIplaRescale_tIplaCInterp`,
  `Papers.arxiv_2403_19587.tIplaCRescaleInterp_nat`,
  `Papers.arxiv_2403_19587.isAdditiveNoiseProcess_tIplaCRescaleInterp`,
  `Papers.arxiv_2403_19587.measurable_tIplaCRescaleInterp`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 2.2 (`\eqref{eq:07}`–`\eqref{eq:08}`, `\eqref{eq:09}`–`\eqref{eq:000}`,
    `\hyperref[algo1]{tIPLAu}`, `\hyperref[algo2]{tIPLAc}`, lines 162–196):
    `tIplaUDrift`, `tIplaUIter`, `tIplaCDrift`, `tIplaCIter`.
  * Section 3.3 (`\eqref{eq:002}`–`\eqref{eq:003}`, `\eqref{eq:006}`–`\eqref{eq:007}`,
    `B_t^{j,\lambda}`, lines 265–291): `tIplaScaledBM`, `tIplaUInterp`, `tIplaCInterp`.
  * Appendix A (`\eqref{rescale1}`, `\eqref{rescale31}`, `\eqref{rescale_cord}`,
    `\eqref{rescale2_cord}`, lines 889–891, 1218–1220): `tIplaURescaleDrift`, `tIplaURescaleIter`,
    `tIplaURescaleInterp`, `tIplaCRescaleDrift`, `tIplaCRescaleIter`, `tIplaCRescaleInterp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))
local notation3 "tFin(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin (dθ + N * dx))

/-! ### Part 1: Time-rescaled Brownian motion and increment independence -/

section TimeRescaledBM

variable {dθ dx N : ℕ} {Ω : Type*}

private lemma tIplaStateEquivFin_apply_eq (v : tState(dθ, dx, N)) (q : Fin (dθ + N * dx)) :
    tIplaStateEquivFin dθ dx N v q = v ((tIplaStateFinEquiv dθ dx N).symm q) := rfl

private lemma tIplaStateEquivFin_symm_apply_eq (v : tFin(dθ, dx, N))
    (p : Fin dθ ⊕ (Fin N × Fin dx)) :
    (tIplaStateEquivFin dθ dx N).symm v p = v (tIplaStateFinEquiv dθ dx N p) := by
  have hv : tIplaStateEquivFin dθ dx N
      (WithLp.toLp 2 (fun q ↦ v (tIplaStateFinEquiv dθ dx N q))) = v := by
    ext r; rw [tIplaStateEquivFin_apply_eq]; simp
  simpa using congrArg (fun w ↦ (tIplaStateEquivFin dθ dx N).symm w p) hv.symm

/-- Transport a process on `tState(dθ, dx, N)` to `tFin(dθ, dx, N)` via `tIplaStateEquivFin`. -/
def tIplaVecToFinBM (B : ℝ → Ω → tState(dθ, dx, N)) (t : ℝ) (ω : Ω) : tFin(dθ, dx, N) :=
  tIplaStateEquivFin dθ dx N (B t ω)

/-- Transport a process on `tFin(dθ, dx, N)` to `tState(dθ, dx, N)` via
`(tIplaStateEquivFin dθ dx N).symm`. -/
def tIplaFinToVecBM (W : ℝ → Ω → tFin(dθ, dx, N)) (t : ℝ) (ω : Ω) : tState(dθ, dx, N) :=
  (tIplaStateEquivFin dθ dx N).symm (W t ω)

/-- Evaluation of `tIplaVecToFinBM`. -/
@[simp, grind =] theorem tIplaVecToFinBM_apply
    (B : ℝ → Ω → tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tIplaVecToFinBM B t ω = tIplaStateEquivFin dθ dx N (B t ω) := rfl

/-- Evaluation of `tIplaFinToVecBM`. -/
@[simp, grind =] theorem tIplaFinToVecBM_apply
    (W : ℝ → Ω → tFin(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tIplaFinToVecBM W t ω = (tIplaStateEquivFin dθ dx N).symm (W t ω) := rfl

/-- `tIplaFinToVecBM` is a left inverse to `tIplaVecToFinBM`. -/
@[grind =] theorem tIplaFinToVecBM_tIplaVecToFinBM
    (B : ℝ → Ω → tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tIplaFinToVecBM (tIplaVecToFinBM B) t ω = B t ω := by simp

/-- `tIplaVecToFinBM` is a left inverse to `tIplaFinToVecBM`. -/
@[grind =] theorem tIplaVecToFinBM_tIplaFinToVecBM
    (W : ℝ → Ω → tFin(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tIplaVecToFinBM (tIplaFinToVecBM W) t ω = W t ω := by simp

/-- Permuting coordinates by `e : Fin D ≃ Fin D'` preserves `IsStandardBrownianVec`. -/
theorem isStandardBrownianVec_map_equiv [MeasurableSpace Ω] {P : Measure Ω} {D D' : ℕ}
    (e : Fin D ≃ Fin D') {W : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hW : IsStandardBrownianVec W P) :
    IsStandardBrownianVec
      (fun t ω ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (W t ω)) P where
  init_zero ω := by simp [hW.init_zero ω]
  continuous_path ω :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).continuous.comp (hW.continuous_path ω)
  measurable_eval t :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).continuous.measurable.comp (hW.measurable_eval t)
  coord_preBrownian j := by
    simpa [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] using
      hW.coord_preBrownian (e.symm j)
  coord_indep := by
    simpa [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] using
      hW.coord_indep.precomp e.symm.injective

/-- Time-rescaled Brownian motion `B_t^{j,λ} := B_{λ t}^j / √λ`. -/
def tIplaScaledBM (lam : ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tState(dθ, dx, N) := (Real.sqrt lam)⁻¹ • B (lam * t) ω

/-- Definitional formula for `tIplaScaledBM`. -/
theorem tIplaScaledBM_def (lam : ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tIplaScaledBM lam B t ω = (Real.sqrt lam)⁻¹ • B (lam * t) ω := rfl

/-- Evaluation of `tIplaScaledBM`. -/
@[simp, grind =] theorem tIplaScaledBM_apply
    (lam : ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tIplaScaledBM lam B t ω = (Real.sqrt lam)⁻¹ • B (lam * t) ω := rfl

/-- Transport of `tIplaScaledBM lam B` under `tIplaVecToFinBM`. -/
theorem tIplaVecToFinBM_tIplaScaledBM (lam : ℝ) (B : ℝ → Ω → tState(dθ, dx, N))
    (t : ℝ) (ω : Ω) : tIplaVecToFinBM (tIplaScaledBM lam B) t ω =
      (Real.sqrt lam)⁻¹ • tIplaVecToFinBM B (lam * t) ω := by simp [map_smul]

/-- For `0 < lam`, Brownian time-rescaling preserves `IsStandardBrownianVec` on `Fin D`. -/
theorem isStandardBrownianVec_finScaledBM [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ}
    {lam : ℝ} (hlam : 0 < lam) {W : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hW : IsStandardBrownianVec W P) :
    IsStandardBrownianVec (fun t ω ↦ (Real.sqrt lam)⁻¹ • W (lam * t) ω) P where
  init_zero ω := by simp [hW.init_zero ω]
  continuous_path ω := (continuous_const (y := (Real.sqrt lam)⁻¹)).smul
    ((hW.continuous_path ω).comp ((continuous_const (y := lam)).mul continuous_id))
  measurable_eval t := (hW.measurable_eval (lam * t)).const_smul (Real.sqrt lam)⁻¹
  coord_preBrownian i := by
    set c : ℝ≥0 := ⟨lam, hlam.le⟩
    have hc : c ≠ 0 := fun h ↦ hlam.ne' (congrArg NNReal.toReal h)
    have hval : (c : ℝ) = lam := rfl
    simpa only [NNReal.coe_mul, hval, PiLp.smul_apply, smul_eq_mul] using
      (hW.coord_preBrownian i).smul hc
  coord_indep := by
    set c : ℝ≥0 := ⟨lam, hlam.le⟩
    have hval : (c : ℝ) = lam := rfl
    have hmeas : ∀ _ : Fin D,
        Measurable (fun (f : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ (Real.sqrt (c : ℝ))⁻¹ * f (c * t)) :=
      fun _ ↦ .of_eval fun t ↦ measurable_const.mul (measurable_pi_apply (c * t))
    simpa only [Function.comp_def, NNReal.coe_mul, hval, PiLp.smul_apply, smul_eq_mul] using
      hW.coord_indep.comp _ hmeas

/-- For `0 < lam`, `tIplaScaledBM lam B` is standard Brownian whenever `B` is. -/
theorem isStandardBrownianVec_tIplaScaledBM [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ}
    (hlam : 0 < lam) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    IsStandardBrownianVec (tIplaVecToFinBM (tIplaScaledBM lam B)) P := by
  have heq : tIplaVecToFinBM (tIplaScaledBM lam B) =
      fun t ω ↦ (Real.sqrt lam)⁻¹ • tIplaVecToFinBM B (lam * t) ω := by ext t ω q; simp
  exact heq ▸ isStandardBrownianVec_finScaledBM hlam hB

/-- Path independence from `z₀` is preserved under `tIplaScaledBM lam`. -/
theorem indepFun_tIplaScaledBM [MeasurableSpace Ω] {P : Measure Ω} {α : Type*}
    [MeasurableSpace α] {z₀ : Ω → α} (lam : ℝ) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) :
    IndepFun z₀ (fun ω (t : ℝ) ↦ tIplaScaledBM lam B t ω) P :=
  hzB.comp measurable_id
    (.of_eval fun t ↦ (measurable_pi_apply (lam * t)).const_smul (Real.sqrt lam)⁻¹)

/-- Unit-time increment `W (n + 1) - W n` of a state-valued process `W`. -/
def tIplaBMIncrement (W : ℝ → Ω → tState(dθ, dx, N)) (n : ℕ) (ω : Ω) : tState(dθ, dx, N) :=
  W ((n : ℝ) + 1) ω - W (n : ℝ) ω

/-- Evaluation of `tIplaBMIncrement`. -/
@[simp, grind =] theorem tIplaBMIncrement_apply (W : ℝ → Ω → tState(dθ, dx, N))
    (n : ℕ) (ω : Ω) : tIplaBMIncrement W n ω = W ((n : ℝ) + 1) ω - W (n : ℝ) ω := rfl

/-- Unit-step increment expansion for `tIplaScaledBM lam B`. -/
theorem tIplaScaledBM_sub_nat (lam : ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (n : ℕ) (ω : Ω) :
    tIplaScaledBM lam B ((n : ℝ) + 1) ω - tIplaScaledBM lam B (n : ℝ) ω =
      (Real.sqrt lam)⁻¹ • (B (lam * ((n : ℝ) + 1)) ω - B (lam * (n : ℝ)) ω) := by
  simp only [tIplaScaledBM_apply, smul_sub]

/-- Parameter-block projection of `tIplaBMIncrement W n ω`. -/
@[grind =] theorem tIplaStateTheta_tIplaBMIncrement
    (W : ℝ → Ω → tState(dθ, dx, N)) (n : ℕ) (ω : Ω) : tIplaStateTheta (tIplaBMIncrement W n ω) =
      tIplaStateTheta (W ((n : ℝ) + 1) ω) - tIplaStateTheta (W (n : ℝ) ω) := by simp

/-- Particle-`i` projection of `tIplaBMIncrement W n ω`. -/
@[grind =] theorem tIplaStateParticle_tIplaBMIncrement
    (W : ℝ → Ω → tState(dθ, dx, N)) (n : ℕ) (ω : Ω) (i : Fin N) :
    tIplaStateParticle (tIplaBMIncrement W n ω) i =
      tIplaStateParticle (W ((n : ℝ) + 1) ω) i - tIplaStateParticle (W (n : ℝ) ω) i := by simp

/-- Measurability of `tIplaBMIncrement W n` when `tIplaVecToFinBM W` is standard Brownian. -/
theorem measurable_tIplaBMIncrement [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) : Measurable (tIplaBMIncrement W n) := by
  have hm : ∀ t, Measurable (W t) := fun t ↦ by
    have heq : W t = fun ω ↦ (tIplaStateEquivFin dθ dx N).symm (tIplaVecToFinBM W t ω) :=
      funext fun ω ↦ (tIplaFinToVecBM_tIplaVecToFinBM W t ω).symm
    exact heq ▸ (tIplaStateEquivFin dθ dx N).symm.continuous.measurable.comp (hW.measurable_eval t)
  exact (hm ((n : ℝ) + 1)).sub (hm (n : ℝ))

/-- Any standard multivariate Brownian motion `W` has independent increments on `ℝ≥0`. -/
theorem hasIndepIncrements_of_isStandardBrownianVec [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hW : IsStandardBrownianVec W P) :
    HasIndepIncrements (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  intro m t ht
  let Δ : Fin m → Fin D → Ω → ℝ :=
    fun k i ω ↦ W (t k.succ : ℝ) ω i - W (t k.castSucc : ℝ) ω i
  have hΔ_meas : ∀ k i, Measurable (Δ k i) := fun k i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) i).measurable.comp
      (hW.measurable_eval (t k.succ))).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) i).measurable.comp
        (hW.measurable_eval (t k.castSucc)))
  have hind_prod : iIndepFun (fun (p : Fin m × Fin D) ω ↦ Δ p.1 p.2 ω) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets; classical
    let T : Fin D → Finset (Fin m) := fun i ↦ Finset.univ.filter fun k ↦ (k, i) ∈ S
    have hsplit : (⋂ p ∈ S, (fun ω ↦ Δ p.1 p.2 ω) ⁻¹' sets p) =
        ⋂ i : Fin D, ⋂ k ∈ T i, (fun ω ↦ Δ k i ω) ⁻¹' sets (k, i) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun h i k hk ↦ h (k, i) hk, fun h ⟨k, i⟩ hk ↦ h i k hk⟩
    have hcoord_ev : ∀ i : Fin D,
        MeasurableSet[MeasurableSpace.pi.comap (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω i)]
          (⋂ k ∈ T i, (fun ω ↦ Δ k i ω) ⁻¹' sets (k, i)) := fun i ↦
      MeasurableSet.biInter (T i).countable_toSet fun k hk ↦ ⟨_,
        ((measurable_pi_apply (t k.succ)).sub (measurable_pi_apply (t k.castSucc)))
          (hsets (k, i) (by simpa [T] using hk)), rfl⟩
    rw [hsplit, hW.coord_indep.meas_iInter hcoord_ev]
    have hcoord_prod : ∀ i : Fin D, P (⋂ k ∈ T i, (fun ω ↦ Δ k i ω) ⁻¹' sets (k, i)) =
        ∏ k ∈ T i, P ((fun ω ↦ Δ k i ω) ⁻¹' sets (k, i)) := fun i ↦
      ((hW.coord_preBrownian i).hasIndepIncrements m t ht).measure_inter_preimage_eq_mul
        (T i) fun k hk ↦ hsets (k, i) (by simpa [T] using hk)
    simp_rw [hcoord_prod]
    let g : Fin m × Fin D → ℝ≥0∞ :=
      fun p ↦ if p ∈ S then P ((fun ω ↦ Δ p.1 p.2 ω) ⁻¹' sets p) else 1
    calc ∏ i : Fin D, ∏ k ∈ T i, P ((fun ω ↦ Δ k i ω) ⁻¹' sets (k, i))
        = ∏ i : Fin D, ∏ k : Fin m, g (k, i) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_filter _ _
      _ = ∏ k : Fin m, ∏ i : Fin D, g (k, i) := Finset.prod_comm
      _ = ∏ p : Fin m × Fin D, g p := (Fintype.prod_prod_type g).symm
      _ = ∏ p ∈ S, P ((fun ω ↦ Δ p.1 p.2 ω) ⁻¹' sets p) := by simp [g, Finset.prod_ite_mem]
  let rect : Fin m → Set (Set Ω) := fun k ↦
    {A : Set Ω | ∃ c ∈ squareCylinders (fun _ : Fin D ↦ {s : Set ℝ | MeasurableSet s}),
      (fun ω i ↦ Δ k i ω) ⁻¹' c = A}
  have hind_vec : iIndepFun (fun (k : Fin m) ω (i : Fin D) ↦ Δ k i ω) P := by
    refine iIndepSets.iIndep (fun k ↦ (measurable_pi_iff.mpr fun i ↦ hΔ_meas k i).comap_le)
      rect (fun k ↦ (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        (by simp)).comap _) (fun k ↦ by
        rw [generateFrom_squareCylinders.symm, MeasurableSpace.comap_generateFrom]; rfl) ?_
    rw [iIndepSets_iff]; intro I s hs
    simp only [rect, squareCylinders, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const,
      ↓existsAndEq, and_true] at hs
    choose! J u hu hsu using hs
    let S' : Finset (Fin m × Fin D) := Finset.univ.filter fun p ↦ p.1 ∈ I ∧ p.2 ∈ J p.1
    have hS : (⋂ k ∈ I, s k) = ⋂ p ∈ S', (fun ω ↦ Δ p.1 p.2 ω) ⁻¹' u p.1 p.2 := by
      ext ω
      simp only [Set.mem_iInter, S', Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage]
      refine ⟨fun h p hp ↦ ?_, fun h k hk ↦ ?_⟩
      · have hk := h p.1 hp.1; rw [← hsu p.1 hp.1] at hk; exact Set.mem_preimage.mp hk p.2 hp.2
      · rw [← hsu k hk]; intro i hi; exact h (k, i) ⟨hk, hi⟩
    have hSk : ∀ k ∈ I, s k = ⋂ i ∈ J k, (fun ω ↦ Δ k i ω) ⁻¹' u k i := fun k hk ↦ by
      rw [← hsu k hk]; ext ω; simp
    rw [hS, hind_prod.measure_inter_preimage_eq_mul S'
      (fun p hp ↦ hu p.1 (Finset.mem_filter.mp hp).2.1 p.2),
      Finset.prod_finset_product' S' I J (fun _ ↦ by simp [S'])
        (f := fun k i ↦ P ((fun ω ↦ Δ k i ω) ⁻¹' u k i))]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_ind := hind_prod.precomp (g := fun i : Fin D ↦ (k, i)) fun _ _ h ↦ (Prod.mk.inj h).2
    rw [hSk k hk, hk_ind.measure_inter_preimage_eq_mul (J k) fun i _ ↦ hu k hk i]
  have hwrap : (fun (k : Fin m) ω ↦ W (t k.succ : ℝ) ω - W (t k.castSucc : ℝ) ω) =
      fun k ↦ (WithLp.toLp 2) ∘ (fun ω i ↦ Δ k i ω) := by ext k ω i; rfl
  exact hwrap ▸ hind_vec.comp (fun _ ↦ WithLp.toLp 2)
    (fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin D ↦ ℝ)).measurable)

/-- Unit-time increments `tIplaBMIncrement W` of a standard Brownian motion are mutually
independent. -/
theorem iIndepFun_tIplaBMIncrement [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P) :
    iIndepFun (tIplaBMIncrement W) P := by
  have hinc_vec : HasIndepIncrements (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω) P := by
    simpa [tIplaVecToFinBM_apply] using
      (hasIndepIncrements_of_isStandardBrownianVec hW).map
        (tIplaStateEquivFin dθ dx N).symm.toContinuousLinearMap
  convert hinc_vec.nat (t := fun n : ℕ ↦ (n : ℝ≥0)) fun _ _ h ↦ Nat.cast_le.mpr h using 2
  ext ω p; simp [NNReal.coe_natCast]

/-- **Joint past-and-initial independence of Brownian increments**: if `W` is standard Brownian
and `z₀` is measurable and independent of the path of `W`, then for every `n : ℕ`,
`(z₀, (tIplaBMIncrement W k)_{k < n})` is independent of `tIplaBMIncrement W n`. -/
theorem indepFun_tIplaBMIncrement {mΩ : MeasurableSpace Ω} {P : Measure Ω} {α : Type*}
    [MeasurableSpace α] {z₀ : Ω → α} (hz₀ : Measurable z₀)
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (hzW : IndepFun z₀ (fun ω (t : ℝ) ↦ W t ω) P) (n : ℕ) :
    IndepFun (fun ω ↦ (z₀ ω, fun k : Fin n ↦ tIplaBMIncrement W k ω))
      (tIplaBMIncrement W n) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hinc_meas : ∀ k, Measurable (tIplaBMIncrement W k) := measurable_tIplaBMIncrement hW
  have hpref := (iIndepFun_tIplaBMIncrement hW).indepFun_prefix hinc_meas n
  let φ : (ℝ → tState(dθ, dx, N)) → (Fin n → tState(dθ, dx, N)) :=
    fun f k ↦ f ((k : ℝ) + 1) - f (k : ℝ)
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hψ : Measurable (fun f : ℝ → tState(dθ, dx, N) ↦ f ((n : ℝ) + 1) - f (n : ℝ)) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hm₁W : MeasurableSpace.comap (fun ω (k : Fin n) ↦ tIplaBMIncrement W k ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : ℝ) ↦ W t ω) inferInstance := by
    change MeasurableSpace.comap (φ ∘ fun ω (t : ℝ) ↦ W t ω) MeasurableSpace.pi ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hφ.comap_le
  have hmW : MeasurableSpace.comap (tIplaBMIncrement W n) inferInstance ≤
      MeasurableSpace.comap (fun ω (t : ℝ) ↦ W t ω) inferInstance := by
    change MeasurableSpace.comap ((fun f : ℝ → tState(dθ, dx, N) ↦
      f ((n : ℝ) + 1) - f (n : ℝ)) ∘ fun ω (t : ℝ) ↦ W t ω) _ ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hψ.comap_le
  have hsup := Indep.sup_left hpref (indep_of_indep_of_le_right hzW (sup_le hm₁W hmW))
    (measurable_pi_iff.mpr fun k : Fin n ↦ hinc_meas k).comap_le hz₀.comap_le (hinc_meas n).comap_le
  exact indep_of_indep_of_le_left hsup (((comap_measurable z₀).mono le_sup_right le_rfl |>.prodMk
    ((comap_measurable (fun ω (k : Fin n) ↦ tIplaBMIncrement W k ω)).mono
      le_sup_left le_rfl)).comap_le)

/-- Each unit increment `tIplaBMIncrement W n` has standard Gaussian law on state space. -/
theorem hasLaw_tIplaBMIncrement_stdGaussian [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) : HasLaw (tIplaBMIncrement W n) (stdGaussian tState(dθ, dx, N)) P := by
  have hfin : HasLaw (fun ω ↦ tIplaVecToFinBM W ((n : ℝ) + 1) ω - tIplaVecToFinBM W (n : ℝ) ω)
      (stdGaussian tFin(dθ, dx, N)) P := by
    simpa [add_sub_cancel_left] using
      hW.hasLaw_sub (s := (n : ℝ)) (t := (n : ℝ) + 1) (Nat.cast_nonneg n) (by linarith)
  have heq : tIplaBMIncrement W n = (fun v ↦ (tIplaStateEquivFin dθ dx N).symm v) ∘
      (fun ω ↦ tIplaVecToFinBM W ((n : ℝ) + 1) ω - tIplaVecToFinBM W (n : ℝ) ω) := by
    ext ω p; simp [map_sub]
  exact heq ▸ HasLaw.comp ⟨(tIplaStateEquivFin dθ dx N).symm.continuous.aemeasurable,
    stdGaussian_map (tIplaStateEquivFin dθ dx N).symm⟩ hfin

/-- Every unit increment `tIplaBMIncrement W n` has all finite moments `MemLp _ p P` (`p ≠ ∞`). -/
theorem memLp_tIplaBMIncrement [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (tIplaBMIncrement W n) p P := by
  have hlaw := hasLaw_tIplaBMIncrement_stdGaussian hW n
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp
    (hlaw.map_eq ▸ IsGaussian.memLp_id _ p hp)

/-- Every unit increment `tIplaBMIncrement W n` has mean zero. -/
theorem integral_tIplaBMIncrement_eq_zero [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) : ∫ ω, tIplaBMIncrement W n ω ∂P = 0 := by
  rw [(hasLaw_tIplaBMIncrement_stdGaussian hW n).integral_eq]; exact integral_id_stdGaussian

/-- Parameter-block projection of `tIplaBMIncrement W n` has mean zero. -/
theorem integral_tIplaStateTheta_tIplaBMIncrement_eq_zero [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) : ∫ ω, tIplaStateTheta (tIplaBMIncrement W n ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hint := (memLp_tIplaBMIncrement hW n 1 (by simp)).integrable le_rfl
  change ∫ ω, (tIplaStateThetaCLM dθ dx N) (tIplaBMIncrement W n ω) ∂P = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hint, integral_tIplaBMIncrement_eq_zero hW n,
    map_zero]

/-- Particle-`i` projection of `tIplaBMIncrement W n` has mean zero. -/
theorem integral_tIplaStateParticle_tIplaBMIncrement_eq_zero [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) (i : Fin N) : ∫ ω, tIplaStateParticle (tIplaBMIncrement W n ω) i ∂P = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hint := (memLp_tIplaBMIncrement hW n 1 (by simp)).integrable le_rfl
  change ∫ ω, (tIplaStateParticleCLM dθ dx N i) (tIplaBMIncrement W n ω) ∂P = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hint, integral_tIplaBMIncrement_eq_zero hW n,
    map_zero]

/-- Exact second moment `∫ ‖tIplaBMIncrement W n‖^2 = dθ + N * dx`. -/
theorem integral_norm_sq_tIplaBMIncrement [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) : ∫ ω, ‖tIplaBMIncrement W n ω‖ ^ 2 ∂P = (dθ : ℝ) + (N : ℝ) * (dx : ℝ) := by
  have hone : ∀ v : tFin(dθ, dx, N),
      Matrix.toEuclideanLin (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ) v = v :=
    fun v ↦ by ext i; simp [Matrix.toEuclideanLin]
  have hnorm : ∀ ω, ‖tIplaBMIncrement W n ω‖ =
      ‖Matrix.toEuclideanLin (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ)
        (tIplaVecToFinBM W ((n : ℝ) + 1) ω - tIplaVecToFinBM W (n : ℝ) ω)‖ := fun ω ↦ by
    rw [hone]; simp only [tIplaVecToFinBM_apply, ← map_sub, LinearIsometryEquiv.norm_map]; rfl
  simp_rw [hnorm]
  rw [hW.integral_norm_toEuclideanLin_sub_sq 1 (Nat.cast_nonneg n) (by linarith)]; simp

private lemma integral_coord_sq_tIplaBMIncrement [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) (p : Fin dθ ⊕ (Fin N × Fin dx)) : ∫ ω, (tIplaBMIncrement W n ω p) ^ 2 ∂P = 1 := by
  let q := tIplaStateFinEquiv dθ dx N p
  have hcoord : ∀ ω, tIplaBMIncrement W n ω p =
      tIplaVecToFinBM W ((n : ℝ) + 1) ω q - tIplaVecToFinBM W (n : ℝ) ω q := fun ω ↦ by
    simp [tIplaBMIncrement_apply, tIplaVecToFinBM_apply, tIplaStateEquivFin_apply_eq, q]
  simp_rw [hcoord]
  have hs :=
    hW.hasLaw_coord_sub (s := (n : ℝ)) (t := (n : ℝ) + 1) (Nat.cast_nonneg n) (by linarith) q
  have h1 : (⟨(n : ℝ) + 1 - (n : ℝ), sub_nonneg.mpr (by linarith)⟩ : ℝ≥0) = 1 := by ext; simp
  rw [h1] at hs
  have hint : ∫ ω, (tIplaVecToFinBM W ((n : ℝ) + 1) ω q - tIplaVecToFinBM W (n : ℝ) ω q) ^ 2 ∂P =
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 :=
    hs.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
  have hv : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simp only [id_eq, integral_id_gaussianReal, sub_zero] at h
    simpa using h
  exact hint.trans hv

/-- Exact second moment `∫ ‖tIplaStateTheta (tIplaBMIncrement W n)‖^2 = dθ`. -/
theorem integral_norm_sq_tIplaStateTheta_tIplaBMIncrement [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) : ∫ ω, ‖tIplaStateTheta (tIplaBMIncrement W n ω)‖ ^ 2 ∂P = (dθ : ℝ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hint : ∀ k : Fin dθ, Integrable (fun ω ↦ (tIplaBMIncrement W n ω (Sum.inl k)) ^ 2) P :=
    fun k ↦ by
      have hmem := (memLp_tIplaBMIncrement hW n 2 (by simp)).continuousLinearMap_comp
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl k : Fin dθ ⊕ (Fin N × Fin dx)))
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  simp_rw [fun ω ↦ show ‖tIplaStateTheta (tIplaBMIncrement W n ω)‖ ^ 2 =
    ∑ k : Fin dθ, (tIplaBMIncrement W n ω (Sum.inl k)) ^ 2 by simp [EuclideanSpace.real_norm_sq_eq]]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [integral_coord_sq_tIplaBMIncrement hW n]; simp

/-- Exact second moment `∫ ‖tIplaStateParticle (tIplaBMIncrement W n) i‖^2 = dx`. -/
theorem integral_norm_sq_tIplaStateParticle_tIplaBMIncrement [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    (n : ℕ) (i : Fin N) :
    ∫ ω, ‖tIplaStateParticle (tIplaBMIncrement W n ω) i‖ ^ 2 ∂P = (dx : ℝ) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hint : ∀ j : Fin dx,
      Integrable (fun ω ↦ (tIplaBMIncrement W n ω (Sum.inr (i, j))) ^ 2) P := fun j ↦ by
    have hmem := (memLp_tIplaBMIncrement hW n 2 (by simp)).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (i, j) : Fin dθ ⊕ (Fin N × Fin dx)))
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  simp_rw [fun ω ↦ show ‖tIplaStateParticle (tIplaBMIncrement W n ω) i‖ ^ 2 =
    ∑ j : Fin dx, (tIplaBMIncrement W n ω (Sum.inr (i, j))) ^ 2 by
    simp [EuclideanSpace.real_norm_sq_eq]]
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  simp_rw [integral_coord_sq_tIplaBMIncrement hW n]; simp

end TimeRescaledBM

/-! ### Shared block-diagonal diffusion, discrete-scheme, and Euler interpolation helpers -/

section EulerBridgeHelpers

variable {dθ dx N : ℕ}

/-- Block-diagonal diffusion matrix in `Fin (dθ + N * dx)` scaling parameter coordinates by `cθ`
and particle coordinates by `cx`. -/
def tIplaBlockDiagMatrix (dθ dx N : ℕ) (cθ cx : ℝ) :
    Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ :=
  Matrix.diagonal fun q ↦ match (tIplaStateFinEquiv dθ dx N).symm q with
    | Sum.inl _ => cθ | Sum.inr _ => cx

/-- When `cθ = cx = c`, `tIplaBlockDiagMatrix dθ dx N c c = c • 1`. -/
@[simp, grind =] theorem tIplaBlockDiagMatrix_same (dθ dx N : ℕ) (c : ℝ) :
    tIplaBlockDiagMatrix dθ dx N c c =
      c • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ) := by
  ext p q; rcases eq_or_ne p q with rfl | hpq
  · simp [tIplaBlockDiagMatrix]; split <;> rfl
  · simp [tIplaBlockDiagMatrix, Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]

/-- Action of `tIplaBlockDiagMatrix dθ dx N cθ cx` pulled back through `tIplaStateEquivFin`. -/
theorem tIplaStateEquivFin_symm_toEuclideanLin_tIplaBlockDiagMatrix (cθ cx : ℝ)
    (v : tState(dθ, dx, N)) :
    (tIplaStateEquivFin dθ dx N).symm
        (Matrix.toEuclideanLin (tIplaBlockDiagMatrix dθ dx N cθ cx)
          (tIplaStateEquivFin dθ dx N v)) =
      tIplaState (cθ • tIplaStateTheta v) (fun i ↦ cx • tIplaStateParticle v i) := by
  ext p; rw [tIplaStateEquivFin_symm_apply_eq]
  rcases p with k | ⟨i, j⟩ <;> simp [tIplaBlockDiagMatrix, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec_diagonal, tIplaStateEquivFin_apply_eq]

private lemma continuous_tIplaState {α : Type*} [TopologicalSpace α]
    {fθ : α → EuclideanSpace ℝ (Fin dθ)} {fx : Fin N → α → EuclideanSpace ℝ (Fin dx)}
    (hfθ : Continuous fθ) (hfx : ∀ i, Continuous (fx i)) :
    Continuous (fun a : α ↦ tIplaState (fθ a) (fun i ↦ fx i a)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
  rcases q with k | ⟨i, j⟩
  · exact (PiLp.continuous_apply 2 _ k).comp hfθ
  · exact (PiLp.continuous_apply 2 _ j).comp (hfx i)

private lemma measurable_tIplaState {α : Type*} [MeasurableSpace α]
    {fθ : α → EuclideanSpace ℝ (Fin dθ)} {fx : Fin N → α → EuclideanSpace ℝ (Fin dx)}
    (hfθ : Measurable fθ) (hfx : ∀ i, Measurable (fx i)) :
    Measurable (fun a : α ↦ tIplaState (fθ a) (fun i ↦ fx i a)) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun q ↦ ?_)
  rcases q with k | ⟨i, j⟩
  · exact (PiLp.continuous_apply 2 _ k).measurable.comp hfθ
  · exact (PiLp.continuous_apply 2 _ j).measurable.comp (hfx i)

private def tIplaSchemeIter (stepDrift : tState(dθ, dx, N) → tState(dθ, dx, N))
    (cθ cx : ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) :
    ℕ → tState(dθ, dx, N)
  | 0 => s₀
  | n + 1 => tIplaSchemeIter stepDrift cθ cx w s₀ n +
      stepDrift (tIplaSchemeIter stepDrift cθ cx w s₀ n) +
      tIplaState (cθ • tIplaStateTheta (w n)) (fun i ↦ cx • tIplaStateParticle (w n) i)

private lemma tIplaSchemeIter_congr_lt (stepDrift : tState(dθ, dx, N) → tState(dθ, dx, N))
    (cθ cx : ℝ) {w₁ w₂ : ℕ → tState(dθ, dx, N)} (s₀ : tState(dθ, dx, N)) (n : ℕ)
    (hw : ∀ k < n, w₁ k = w₂ k) :
    tIplaSchemeIter stepDrift cθ cx w₁ s₀ n = tIplaSchemeIter stepDrift cθ cx w₂ s₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tIplaSchemeIter, ih fun k hk ↦ hw k (Nat.lt_succ_of_lt hk),
      hw n (Nat.lt_succ_self n)]

private lemma measurable_tIplaSchemeIter_prefix
    {stepDrift : tState(dθ, dx, N) → tState(dθ, dx, N)} (hdrift : Measurable stepDrift)
    (cθ cx : ℝ) (n : ℕ) :
    Measurable (fun q : tState(dθ, dx, N) × (Fin n → tState(dθ, dx, N)) ↦
      tIplaSchemeIter stepDrift cθ cx (fun k ↦ if h : k < n then q.2 ⟨k, h⟩ else 0) q.1 n) := by
  induction n with
  | zero => simpa [tIplaSchemeIter] using measurable_fst
  | succ n ih =>
    let lift : tState(dθ, dx, N) × (Fin (n + 1) → tState(dθ, dx, N)) →
        tState(dθ, dx, N) × (Fin n → tState(dθ, dx, N)) := fun q ↦ (q.1, fun k ↦ q.2 k.castSucc)
    have hlift : Measurable lift := measurable_fst.prodMk
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.castSucc).comp measurable_snd)
    have hprev : (fun q : tState(dθ, dx, N) × (Fin (n + 1) → tState(dθ, dx, N)) ↦
          tIplaSchemeIter stepDrift cθ cx
            (fun k ↦ if h : k < n + 1 then q.2 ⟨k, h⟩ else 0) q.1 n) =
        (fun r ↦ tIplaSchemeIter stepDrift cθ cx
          (fun k ↦ if h : k < n then r.2 ⟨k, h⟩ else 0) r.1 n) ∘ lift :=
      funext fun q ↦ tIplaSchemeIter_congr_lt stepDrift cθ cx q.1 n fun k hk ↦ by
        simp [lift, hk, Nat.lt_succ_of_lt hk]
    have hm_prev := hprev ▸ ih.comp hlift
    have hm_wn : Measurable (fun q : tState(dθ, dx, N) × (Fin (n + 1) → tState(dθ, dx, N)) ↦
      q.2 ⟨n, Nat.lt_succ_self n⟩) := (measurable_pi_apply _).comp measurable_snd
    have hm_noise := measurable_tIplaState ((measurable_tIplaStateTheta.comp hm_wn).const_smul cθ)
      fun i ↦ ((tIplaStateParticleCLM dθ dx N i).continuous.measurable.comp hm_wn).const_smul cx
    simp_rw [tIplaSchemeIter, Nat.lt_succ_self, dite_true]
    exact (hm_prev.add (hdrift.comp hm_prev)).add hm_noise

private lemma measurable_tIplaSchemeIter {Ω : Type*} [MeasurableSpace Ω]
    {stepDrift : tState(dθ, dx, N) → tState(dθ, dx, N)} (hdrift : Measurable stepDrift)
    (cθ cx : ℝ) {w : ℕ → Ω → tState(dθ, dx, N)} (hw : ∀ k, Measurable (w k))
    {s₀ : Ω → tState(dθ, dx, N)} (hs₀ : Measurable s₀) (n : ℕ) :
    Measurable (fun ω ↦ tIplaSchemeIter stepDrift cθ cx (fun k ↦ w k ω) (s₀ ω) n) := by
  have heq : (fun ω ↦ tIplaSchemeIter stepDrift cθ cx (fun k ↦ w k ω) (s₀ ω) n) =
      fun ω ↦ tIplaSchemeIter stepDrift cθ cx
        (fun k ↦ if h : k < n then w k ω else 0) (s₀ ω) n :=
    funext fun ω ↦ tIplaSchemeIter_congr_lt _ _ _ (s₀ ω) n fun k hk ↦ by simp [hk]
  exact heq ▸ (measurable_tIplaSchemeIter_prefix hdrift cθ cx n).comp
    (hs₀.prodMk (measurable_pi_iff.mpr fun k ↦ hw k))

private lemma indepFun_tIplaRescaleSchemeIter_tIplaBMIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (N : ℕ) {stepDrift : tState(dθ, dx, N) → tState(dθ, dx, N)}
    (hdrift : Measurable stepDrift) (cθ cx : ℝ) {W : ℝ → Ω → tState(dθ, dx, N)}
    (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P) {z₀ : Ω → tState(dθ, dx, N)}
    (hz₀ : Measurable z₀) (hzW : IndepFun z₀ (fun ω (t : ℝ) ↦ W t ω) P) (n : ℕ) :
    IndepFun (fun ω ↦ tIplaRescale N (tIplaSchemeIter stepDrift cθ cx
      (fun k ↦ tIplaBMIncrement W k ω) (tIplaUnrescale N (z₀ ω)) n))
      (tIplaBMIncrement W n) P := by
  let ψ : tState(dθ, dx, N) × (Fin n → tState(dθ, dx, N)) → tState(dθ, dx, N) :=
    fun q ↦ tIplaRescale N (tIplaSchemeIter stepDrift cθ cx
      (fun k ↦ if h : k < n then q.2 ⟨k, h⟩ else 0) (tIplaUnrescale N q.1) n)
  have hψ : Measurable ψ := (tIplaRescale N).continuous.measurable.comp
    ((measurable_tIplaSchemeIter_prefix hdrift cθ cx n).comp
      (((tIplaUnrescale N).continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  have heq : (fun ω ↦ tIplaRescale N (tIplaSchemeIter stepDrift cθ cx
      (fun k ↦ tIplaBMIncrement W k ω) (tIplaUnrescale N (z₀ ω)) n)) =
      ψ ∘ (fun ω ↦ (z₀ ω, fun k : Fin n ↦ tIplaBMIncrement W k ω)) := funext fun ω ↦ by
    simp only [Function.comp_apply, ψ]; congr 1
    exact tIplaSchemeIter_congr_lt _ _ _ (tIplaUnrescale N (z₀ ω)) n fun k hk ↦ by simp [hk]
  exact heq ▸ (indepFun_tIplaBMIncrement hz₀ hW hzW n).comp hψ measurable_id

private lemma tIplaRescale_noise_eq {N : ℕ} (cθ cx c : ℝ) (hcθ : cθ = c)
    (hcx : (Real.sqrt N)⁻¹ * cx = c) (v : tState(dθ, dx, N)) :
    tIplaRescale N (tIplaState (cθ • tIplaStateTheta v) (fun i ↦ cx • tIplaStateParticle v i)) =
      c • v := by
  ext q; rcases q with k | ⟨i, j⟩
  · simp [tIplaRescale_apply_inl, hcθ]
  · simp only [tIplaRescale_apply_inr, tIplaState_apply_inr, PiLp.smul_apply, smul_eq_mul,
      tIplaStateParticle_apply]
    rw [← mul_assoc, hcx]

private lemma tIplaSchemeInterp_nat {Ω : Type*} (stepDrift : tState(dθ, dx, N) → tState(dθ, dx, N))
    (cθ cx lam : ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) (ω : Ω) :
    (tIplaStateEquivFin dθ dx N).symm
        (eulerProcess 1
          ((tIplaStateEquivFin dθ dx N) ∘ stepDrift ∘ (tIplaStateEquivFin dθ dx N).symm)
          (tIplaBlockDiagMatrix dθ dx N cθ cx) (tIplaVecToFinBM (tIplaScaledBM lam B))
          (tIplaStateEquivFin dθ dx N s₀) (n : ℝ) ω) =
      tIplaSchemeIter stepDrift cθ cx
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) s₀ n := by
  rw [eulerProcess_apply, show (n : ℝ) = (n : ℝ) * 1 from (mul_one _).symm,
    eulerProcessPath_nat_mul one_pos]
  induction n with
  | zero => simp [tIplaSchemeIter]
  | succ n ih =>
    simp only [eulerGridState_succ, one_smul, map_add, Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply, ih]
    rw [tIplaVecToFinBM_apply, tIplaVecToFinBM_apply, ← map_sub,
      tIplaStateEquivFin_symm_toEuclideanLin_tIplaBlockDiagMatrix]
    simp [tIplaSchemeIter]

private lemma eulerGridState_equiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (f_orig f_res B_orig B_res : E → E) (w : ℝ → E)
    (hf : ∀ x, f_res (T x) = T (f_orig x)) (hB : ∀ v, B_res v = T (B_orig v))
    (s₀ : E) (k : ℕ) {d : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Bmat_orig Bmat_res : Matrix (Fin d) (Fin d) ℝ)
    (hBo : ∀ v, e.symm (Matrix.toEuclideanLin Bmat_orig (e v)) = B_orig v)
    (hBr : ∀ v, e.symm (Matrix.toEuclideanLin Bmat_res (e v)) = B_res v) :
    e.symm (eulerGridState 1 (e ∘ f_res ∘ e.symm) Bmat_res (fun s ↦ e (w s)) (e (T s₀)) k) =
      T (e.symm (eulerGridState 1 (e ∘ f_orig ∘ e.symm) Bmat_orig (fun s ↦ e (w s))
        (e s₀) k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [eulerGridState_succ, one_smul, Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply, map_add, ih, hf, ← map_sub]
    rw [hBr, hBo, hB]

private lemma tIplaRescaleSchemeInterp_eq {Ω : Type*} (N : ℕ) (lam cθ cx c : ℝ)
    (drift rdrift : tState(dθ, dx, N) → tState(dθ, dx, N))
    (hdrift : ∀ s, rdrift (tIplaRescale N s) = tIplaRescale N (drift s))
    (hcθ : cθ = c) (hcx : (Real.sqrt N)⁻¹ * cx = c)
    (B : ℝ → Ω → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    (tIplaStateEquivFin dθ dx N).symm (eulerProcess 1
        ((tIplaStateEquivFin dθ dx N) ∘ (fun z ↦ lam • rdrift z) ∘
          (tIplaStateEquivFin dθ dx N).symm)
        (c • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
        (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N (tIplaRescale N s₀))
        t ω) =
      tIplaRescale N ((tIplaStateEquivFin dθ dx N).symm (eulerProcess 1
        ((tIplaStateEquivFin dθ dx N) ∘ (fun s ↦ lam • drift s) ∘
          (tIplaStateEquivFin dθ dx N).symm)
        (tIplaBlockDiagMatrix dθ dx N cθ cx)
        (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N s₀) t ω)) := by
  rw [eulerProcess_apply, eulerProcess_apply, ← tIplaBlockDiagMatrix_same dθ dx N c]
  simp only [eulerProcessPath_def, map_add, map_smul, Function.comp_apply,
    LinearIsometryEquiv.symm_apply_apply, tIplaVecToFinBM_apply]
  rw [eulerGridState_equiv_comm (tIplaRescale N) (fun s ↦ lam • drift s) (fun z ↦ lam • rdrift z)
    (fun v ↦ tIplaState (cθ • tIplaStateTheta v) (fun i ↦ cx • tIplaStateParticle v i))
    (fun v ↦ c • v) (fun s ↦ tIplaScaledBM lam B s ω) (fun s ↦ by simp [hdrift])
    (fun v ↦ (tIplaRescale_noise_eq cθ cx c hcθ hcx v).symm) s₀ ⌊t / 1⌋₊
    (tIplaStateEquivFin dθ dx N) _ _
    (fun v ↦ tIplaStateEquivFin_symm_toEuclideanLin_tIplaBlockDiagMatrix _ _ v)
    (fun v ↦ by
      rw [tIplaStateEquivFin_symm_toEuclideanLin_tIplaBlockDiagMatrix]
      ext q; rcases q with k | ⟨i, j⟩ <;> simp)]
  simp [hdrift, tIplaStateEquivFin_symm_toEuclideanLin_tIplaBlockDiagMatrix,
    tIplaRescale_noise_eq cθ cx c hcθ hcx, smul_sub]
  simp only [smul_comm c (Real.sqrt lam)⁻¹]

private lemma isAdditiveNoiseProcess_tIplaFinEuler {Ω : Type*} (T lam : ℝ)
    (stepDrift : tState(dθ, dx, N) → tState(dθ, dx, N))
    (Bmat : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ)
    {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB0 : ∀ ω, B 0 ω = 0) (hB_cont : ∀ ω, Continuous (fun t ↦ B t ω))
    (x₀ : tState(dθ, dx, N)) (Y : ℝ → Ω → tState(dθ, dx, N))
    (hY : ∀ t ω, Y t ω = (tIplaStateEquivFin dθ dx N).symm (eulerProcess 1
      ((tIplaStateEquivFin dθ dx N) ∘ stepDrift ∘ (tIplaStateEquivFin dθ dx N).symm)
      Bmat (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N x₀) t ω)) :
    IsAdditiveNoiseProcess T (fun _ ↦ tIplaStateEquivFin dθ dx N x₀)
      ((tIplaStateEquivFin dθ dx N) ∘ stepDrift ∘ (tIplaStateEquivFin dθ dx N).symm)
      (eulerGridFloor 1) Bmat (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaVecToFinBM Y) := by
  have heq : tIplaVecToFinBM Y = eulerProcess 1
      ((tIplaStateEquivFin dθ dx N) ∘ stepDrift ∘ (tIplaStateEquivFin dθ dx N).symm)
      Bmat (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N x₀) := by
    ext t ω q; simp [hY t ω]
  rw [heq]
  refine isAdditiveNoiseProcess_eulerProcess one_pos _ _ (fun ω ↦ by simp [hB0 ω]) (fun ω ↦ ?_) _
  have hc : Continuous (fun t ↦ tIplaScaledBM lam B t ω) := by
    simp_rw [tIplaScaledBM_apply]
    exact (continuous_const (y := (Real.sqrt lam)⁻¹)).smul
      ((hB_cont ω).comp ((continuous_const (y := lam)).mul continuous_id))
  exact (tIplaStateEquivFin dθ dx N).continuous.comp hc

private lemma measurable_tIplaFinEuler {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ} (hlam : 0 < lam) {stepDrift : tState(dθ, dx, N) → tState(dθ, dx, N)}
    (hdrift : Measurable stepDrift) (Bmat : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (x₀ : tState(dθ, dx, N)) :
    Measurable (Function.uncurry fun t ω ↦ (tIplaStateEquivFin dθ dx N).symm
      (eulerProcess 1
        ((tIplaStateEquivFin dθ dx N) ∘ stepDrift ∘ (tIplaStateEquivFin dθ dx N).symm)
        Bmat (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N x₀) t ω)) :=
  (tIplaStateEquivFin dθ dx N).symm.continuous.measurable.comp (measurable_uncurry_eulerProcess 1
    ((tIplaStateEquivFin dθ dx N).continuous.measurable.comp
      (hdrift.comp (tIplaStateEquivFin dθ dx N).symm.continuous.measurable))
    Bmat (isStandardBrownianVec_tIplaScaledBM hlam hB) _)

end EulerBridgeHelpers

/-! ### Part 2: Algorithm 1 (`tIPLAu`) -/

section UniformTamedAlgorithm

variable {dθ dx : ℕ}

/-- Full `N`-particle drift of `tIPLAu` on `tState(dθ, dx, N)`. -/
def tIplaUDrift (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (s : tState(dθ, dx, N)) : tState(dθ, dx, N) :=
  tIplaState (-(N : ℝ) ^ (-(p + 1)) •
      ∑ i : Fin N, tIplaPairTheta (tameUniformGrad μ lam p N U (tIplaStatePair s i)))
    (fun i ↦ -(N : ℝ) ^ (-p) • tIplaPairX (tameUniformGrad μ lam p N U (tIplaStatePair s i)))

/-- Parameter-block projection of `tIplaUDrift`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaUDrift (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tIplaStateTheta (tIplaUDrift μ lam p N U s) = -(N : ℝ) ^ (-(p + 1)) •
      ∑ i : Fin N, tIplaPairTheta (tameUniformGrad μ lam p N U (tIplaStatePair s i)) := by
  simp [tIplaUDrift]

/-- Particle-`i` projection of `tIplaUDrift`. -/
@[simp, grind =] theorem tIplaStateParticle_tIplaUDrift (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) (i : Fin N) :
    tIplaStateParticle (tIplaUDrift μ lam p N U s) i =
      -(N : ℝ) ^ (-p) • tIplaPairX (tameUniformGrad μ lam p N U (tIplaStatePair s i)) := by
  simp [tIplaUDrift]

/-- Continuity of `tIplaUDrift μ lam p N U` whenever `U` is `C¹`. -/
theorem continuous_tIplaUDrift (μ lam p : ℝ) (N : ℕ)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tIplaUDrift μ lam p N U : tState(dθ, dx, N) → tState(dθ, dx, N)) := by
  have hp : ∀ i : Fin N, Continuous fun s : tState(dθ, dx, N) ↦
      tameUniformGrad μ lam p N U (tIplaStatePair s i) :=
    fun i ↦ (continuous_tameUniformGrad μ lam p N hU).comp (tIplaStatePairCLM dθ dx N i).continuous
  exact continuous_tIplaState
    ((continuous_finsetSum Finset.univ fun i _ ↦ continuous_tIplaPairTheta.comp (hp i)).const_smul
      (-(N : ℝ) ^ (-(p + 1))))
    fun i ↦ (continuous_tIplaPairX.comp (hp i)).const_smul (-(N : ℝ) ^ (-p))

/-- Borel measurability of `tIplaUDrift μ lam p N U`. -/
theorem measurable_tIplaUDrift (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    Measurable (tIplaUDrift μ lam p N U : tState(dθ, dx, N) → tState(dθ, dx, N)) := by
  have hp : ∀ i : Fin N, Measurable fun s : tState(dθ, dx, N) ↦
      tameUniformGrad μ lam p N U (tIplaStatePair s i) := fun i ↦
    (measurable_tameUniformGrad μ lam p N U).comp
      (tIplaStatePairCLM dθ dx N i).continuous.measurable
  exact measurable_tIplaState
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_tIplaPairTheta.comp (hp i)).const_smul
      (-(N : ℝ) ^ (-(p + 1))))
    fun i ↦ (measurable_tIplaPairX.comp (hp i)).const_smul (-(N : ℝ) ^ (-p))

/-- Rescaled drift `tIplaRescale N ∘ tIplaUDrift μ lam p N U ∘ tIplaUnrescale N`. -/
def tIplaURescaleDrift (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (z : tState(dθ, dx, N)) : tState(dθ, dx, N) :=
  tIplaRescale N (tIplaUDrift μ lam p N U (tIplaUnrescale N z))

/-- Rescaling commutation for `tIplaURescaleDrift` when `0 < N`. -/
theorem tIplaURescaleDrift_tIplaRescale (μ lam p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tIplaURescaleDrift μ lam p N U (tIplaRescale N s) =
      tIplaRescale N (tIplaUDrift μ lam p N U s) := by
  rw [tIplaURescaleDrift, tIplaUnrescale_tIplaRescale hN]

/-- Parameter-block projection of `tIplaURescaleDrift`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaURescaleDrift (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    tIplaStateTheta (tIplaURescaleDrift μ lam p N U z) =
      -(N : ℝ) ^ (-(p + 1)) • ∑ i : Fin N,
        tIplaPairTheta (tameUniformGrad μ lam p N U (tIplaStatePair (tIplaUnrescale N z) i)) := by
  simp [tIplaURescaleDrift]

/-- Particle-`i` projection of `tIplaURescaleDrift`. -/
@[simp, grind =] theorem tIplaStateParticle_tIplaURescaleDrift (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) (i : Fin N) :
    tIplaStateParticle (tIplaURescaleDrift μ lam p N U z) i = (Real.sqrt N)⁻¹ •
      (-(N : ℝ) ^ (-p) •
        tIplaPairX (tameUniformGrad μ lam p N U (tIplaStatePair (tIplaUnrescale N z) i))) := by
  simp [tIplaURescaleDrift]

/-- Continuity of `tIplaURescaleDrift μ lam p N U` whenever `U` is `C¹`. -/
theorem continuous_tIplaURescaleDrift (μ lam p : ℝ) (N : ℕ)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tIplaURescaleDrift μ lam p N U : tState(dθ, dx, N) → tState(dθ, dx, N)) :=
  (tIplaRescale N).continuous.comp
    ((continuous_tIplaUDrift μ lam p N hU).comp (tIplaUnrescale N).continuous)

/-- Borel measurability of `tIplaURescaleDrift μ lam p N U`. -/
theorem measurable_tIplaURescaleDrift (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    Measurable (tIplaURescaleDrift μ lam p N U : tState(dθ, dx, N) → tState(dθ, dx, N)) :=
  (tIplaRescale N).continuous.measurable.comp
    ((measurable_tIplaUDrift μ lam p N U).comp (tIplaUnrescale N).continuous.measurable)

/-- Discrete iterates of Algorithm 1 (`tIPLAu`, `\eqref{eq:07}–\eqref{eq:08}`). -/
def tIplaUIter (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) : ℕ → tState(dθ, dx, N)
  | 0 => s₀
  | n + 1 => tIplaUIter μ lam p N U w s₀ n +
      lam • tIplaUDrift μ lam p N U (tIplaUIter μ lam p N U w s₀ n) +
      tIplaState (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) • tIplaStateTheta (w n))
        (fun i ↦ Real.sqrt (2 * lam / (N : ℝ) ^ p) • tIplaStateParticle (w n) i)

/-- Initial step of `tIplaUIter`. -/
@[simp, grind =] theorem tIplaUIter_zero (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) :
    tIplaUIter μ lam p N U w s₀ 0 = s₀ := rfl

/-- Recursive step of `tIplaUIter`. -/
@[simp, grind =] theorem tIplaUIter_succ (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaUIter μ lam p N U w s₀ (n + 1) =
      tIplaUIter μ lam p N U w s₀ n +
        lam • tIplaUDrift μ lam p N U (tIplaUIter μ lam p N U w s₀ n) +
        tIplaState (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) • tIplaStateTheta (w n))
          (fun i ↦ Real.sqrt (2 * lam / (N : ℝ) ^ p) • tIplaStateParticle (w n) i) := rfl

private lemma tIplaUIter_eq_scheme (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaUIter μ lam p N U w s₀ n = tIplaSchemeIter (fun s ↦ lam • tIplaUDrift μ lam p N U s)
      (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1))) (Real.sqrt (2 * lam / (N : ℝ) ^ p)) w s₀ n := by
  induction n with | zero => rfl | succ n ih => simp [tIplaSchemeIter, ih]

/-- Parameter-block update of `tIPLAu` (`\eqref{eq:07}`). -/
@[grind =] theorem tIplaStateTheta_tIplaUIter_succ (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaStateTheta (tIplaUIter μ lam p N U w s₀ (n + 1)) =
      tIplaStateTheta (tIplaUIter μ lam p N U w s₀ n) - (lam / (N : ℝ) ^ (p + 1)) • ∑ i : Fin N,
        tIplaPairTheta (tameUniformGrad μ lam p N U
          (tIplaStatePair (tIplaUIter μ lam p N U w s₀ n) i)) +
        Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) • tIplaStateTheta (w n) := by
  simp only [tIplaUIter_succ, tIplaStateTheta_add, tIplaStateTheta_smul,
    tIplaStateTheta_tIplaUDrift, tIplaStateTheta_tIplaState, smul_neg, neg_smul, smul_smul,
    Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv, sub_eq_add_neg]

/-- Particle-`i` update of `tIPLAu` (`\eqref{eq:08}`). -/
@[grind =] theorem tIplaStateParticle_tIplaUIter_succ (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N))
    (n : ℕ) (i : Fin N) :
    tIplaStateParticle (tIplaUIter μ lam p N U w s₀ (n + 1)) i =
      tIplaStateParticle (tIplaUIter μ lam p N U w s₀ n) i - (lam / (N : ℝ) ^ p) •
        tIplaPairX (tameUniformGrad μ lam p N U
          (tIplaStatePair (tIplaUIter μ lam p N U w s₀ n) i)) +
        Real.sqrt (2 * lam / (N : ℝ) ^ p) • tIplaStateParticle (w n) i := by
  simp only [tIplaUIter_succ, tIplaStateParticle_add, tIplaStateParticle_smul,
    tIplaStateParticle_tIplaUDrift, tIplaStateParticle_tIplaState, smul_neg, neg_smul, smul_smul,
    Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv, sub_eq_add_neg]

/-- `tIplaUIter ... n` depends only on noise increments `w k` with `k < n`. -/
theorem tIplaUIter_congr_lt (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    {w₁ w₂ : ℕ → tState(dθ, dx, N)} (s₀ : tState(dθ, dx, N)) (n : ℕ)
    (hw : ∀ k < n, w₁ k = w₂ k) :
    tIplaUIter μ lam p N U w₁ s₀ n = tIplaUIter μ lam p N U w₂ s₀ n := by
  simp_rw [tIplaUIter_eq_scheme]; exact tIplaSchemeIter_congr_lt _ _ _ s₀ n hw

/-- Measurability of random `tIplaUIter` iterates. -/
theorem measurable_tIplaUIter {Ω : Type*} [MeasurableSpace Ω] (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) {w : ℕ → Ω → tState(dθ, dx, N)} (hw : ∀ k, Measurable (w k))
    {s₀ : Ω → tState(dθ, dx, N)} (hs₀ : Measurable s₀) (n : ℕ) :
    Measurable (fun ω ↦ tIplaUIter μ lam p N U (fun k ↦ w k ω) (s₀ ω) n) := by
  simp_rw [tIplaUIter_eq_scheme]
  exact measurable_tIplaSchemeIter
    ((measurable_tIplaUDrift μ lam p N U).const_smul lam) _ _ hw hs₀ n

/-- Rescaled discrete iterates `Z_n^{λ,u}` (`\eqref{rescale1}`) of `tIPLAu`. -/
def tIplaURescaleIter (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (n : ℕ) : tState(dθ, dx, N) :=
  tIplaRescale N (tIplaUIter μ lam p N U w (tIplaUnrescale N z₀) n)

/-- Initial step of `tIplaURescaleIter` when `0 < N`. -/
@[simp, grind =] theorem tIplaURescaleIter_zero (μ lam p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) :
    tIplaURescaleIter μ lam p N U w z₀ 0 = z₀ := by simp [tIplaURescaleIter, hN]

private lemma tIplaRescale_uSqrt {N : ℕ} (hN : 0 < N) (lam p : ℝ) :
    (Real.sqrt N)⁻¹ * Real.sqrt (2 * lam / (N : ℝ) ^ p) =
      Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) := by
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_one]
  congr 1; ring

/-- Recursive step of `tIplaURescaleIter` (`0 < N`). -/
theorem tIplaURescaleIter_succ (μ lam p : ℝ) {N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaURescaleIter μ lam p N U w z₀ (n + 1) =
      tIplaURescaleIter μ lam p N U w z₀ n +
        lam • tIplaURescaleDrift μ lam p N U (tIplaURescaleIter μ lam p N U w z₀ n) +
        Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) • w n := by
  simp only [tIplaURescaleIter, tIplaUIter_succ, map_add, map_smul,
    tIplaURescaleDrift_tIplaRescale μ lam p hN,
    tIplaRescale_noise_eq _ _ _ rfl (tIplaRescale_uSqrt hN lam p)]

/-- Rescaling commutation for `tIplaUIter` when `0 < N`. -/
theorem tIplaRescale_tIplaUIter (μ lam p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaRescale N (tIplaUIter μ lam p N U w s₀ n) =
      tIplaURescaleIter μ lam p N U w (tIplaRescale N s₀) n := by
  rw [tIplaURescaleIter, tIplaUnrescale_tIplaRescale hN]

/-- The parameter component of `tIplaURescaleIter` equals that of `tIplaUIter`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaURescaleIter (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaStateTheta (tIplaURescaleIter μ lam p N U w z₀ n) =
      tIplaStateTheta (tIplaUIter μ lam p N U w (tIplaUnrescale N z₀) n) := by
  simp [tIplaURescaleIter]

/-- Measurability of random `tIplaURescaleIter` iterates. -/
theorem measurable_tIplaURescaleIter {Ω : Type*} [MeasurableSpace Ω] (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) {w : ℕ → Ω → tState(dθ, dx, N)} (hw : ∀ k, Measurable (w k))
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀) (n : ℕ) :
    Measurable (fun ω ↦ tIplaURescaleIter μ lam p N U (fun k ↦ w k ω) (z₀ ω) n) :=
  (tIplaRescale N).continuous.measurable.comp
    (measurable_tIplaUIter μ lam p N U hw ((tIplaUnrescale N).continuous.measurable.comp hz₀) n)

/-- Independence of step-`n` `tIplaURescaleIter` from the next Brownian increment. -/
theorem indepFun_tIplaURescaleIter_tIplaBMIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀)
    (hzW : IndepFun z₀ (fun ω (t : ℝ) ↦ W t ω) P) (n : ℕ) :
    IndepFun (fun ω ↦ tIplaURescaleIter μ lam p N U (fun k ↦ tIplaBMIncrement W k ω) (z₀ ω) n)
      (tIplaBMIncrement W n) P := by
  have hm : Measurable (fun s ↦ lam • tIplaUDrift μ lam p N U s) :=
    (measurable_tIplaUDrift μ lam p N U).const_smul lam
  simpa only [tIplaURescaleIter, tIplaUIter_eq_scheme] using
    indepFun_tIplaRescaleSchemeIter_tIplaBMIncrement N hm _ _ hW hz₀ hzW n

/-- Continuous-time piecewise-linear Euler interpolation of `tIPLAu`
(`\eqref{eq:002}–\eqref{eq:003}`). -/
def tIplaUInterp {Ω : Type*} (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tState(dθ, dx, N) :=
  (tIplaStateEquivFin dθ dx N).symm (eulerProcess 1
    ((tIplaStateEquivFin dθ dx N) ∘ (fun s ↦ lam • tIplaUDrift μ lam p N U s) ∘
      (tIplaStateEquivFin dθ dx N).symm)
    (tIplaBlockDiagMatrix dθ dx N
      (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1))) (Real.sqrt (2 * lam / (N : ℝ) ^ p)))
    (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N s₀) t ω)

/-- Rescaled continuous-time interpolation `\overline{Z}_t^{λ,u}` (`\eqref{rescale31}`)
of `tIPLAu`. -/
def tIplaURescaleInterp {Ω : Type*} (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tState(dθ, dx, N) :=
  (tIplaStateEquivFin dθ dx N).symm (eulerProcess 1
    ((tIplaStateEquivFin dθ dx N) ∘ (fun z ↦ lam • tIplaURescaleDrift μ lam p N U z) ∘
      (tIplaStateEquivFin dθ dx N).symm)
    (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) •
      (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
    (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N z₀) t ω)

/-- Exact grid-point coincidence `tIplaUInterp ... (n : ℝ) ω = tIplaUIter ... n`. -/
theorem tIplaUInterp_nat {Ω : Type*} (μ lam p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) (ω : Ω) :
    tIplaUInterp μ lam p N U B s₀ (n : ℝ) ω =
      tIplaUIter μ lam p N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) s₀ n := by
  rw [tIplaUIter_eq_scheme]
  exact tIplaSchemeInterp_nat (fun s ↦ lam • tIplaUDrift μ lam p N U s) _ _ lam B s₀ n ω

/-- Rescaling commutation between `tIplaURescaleInterp` and `tIplaUInterp` (`0 < N`). -/
theorem tIplaURescaleInterp_eq_tIplaRescale_tIplaUInterp {Ω : Type*} (μ lam p : ℝ) {N : ℕ}
    (hN : 0 < N) (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N))
    (s₀ : tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tIplaURescaleInterp μ lam p N U B (tIplaRescale N s₀) t ω =
      tIplaRescale N (tIplaUInterp μ lam p N U B s₀ t ω) :=
  tIplaRescaleSchemeInterp_eq N lam _ _ _ (tIplaUDrift μ lam p N U)
    (tIplaURescaleDrift μ lam p N U) (tIplaURescaleDrift_tIplaRescale μ lam p hN U) rfl
    (tIplaRescale_uSqrt hN lam p) B s₀ t ω

/-- Exact grid-point coincidence `tIplaURescaleInterp ... (n : ℝ) ω = tIplaURescaleIter ... n`
(`0 < N`). -/
theorem tIplaURescaleInterp_nat {Ω : Type*} (μ lam p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N))
    (n : ℕ) (ω : Ω) :
    tIplaURescaleInterp μ lam p N U B z₀ (n : ℝ) ω =
      tIplaURescaleIter μ lam p N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) z₀ n := by
  have hz : z₀ = tIplaRescale N (tIplaUnrescale N z₀) := (tIplaRescale_tIplaUnrescale hN z₀).symm
  conv_lhs => rw [hz]
  rw [tIplaURescaleInterp_eq_tIplaRescale_tIplaUInterp μ lam p hN, tIplaUInterp_nat,
    tIplaRescale_tIplaUIter μ lam p hN, ← hz]

/-- Exact grid-point parameter coincidence `θ_n^{λ,u} = \overline{θ}_n^{λ,u}` (`0 < N`). -/
theorem tIplaStateTheta_tIplaURescaleInterp_nat {Ω : Type*} (μ lam p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N))
    (n : ℕ) (ω : Ω) :
    tIplaStateTheta (tIplaURescaleInterp μ lam p N U B (tIplaRescale N s₀) (n : ℝ) ω) =
      tIplaStateTheta (tIplaUIter μ lam p N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) s₀ n) := by
  rw [tIplaURescaleInterp_eq_tIplaRescale_tIplaUInterp μ lam p hN, tIplaStateTheta_tIplaRescale,
    tIplaUInterp_nat]

/-- `tIplaUInterp` satisfies `IsAdditiveNoiseProcess T` on `Fin (dθ + N * dx)`. -/
theorem isAdditiveNoiseProcess_tIplaUInterp {Ω : Type*} (T μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) {B : ℝ → Ω → tState(dθ, dx, N)} (hB0 : ∀ ω, B 0 ω = 0)
    (hB_cont : ∀ ω, Continuous (fun t ↦ B t ω)) (s₀ : tState(dθ, dx, N)) :
    IsAdditiveNoiseProcess T (fun _ ↦ tIplaStateEquivFin dθ dx N s₀)
      ((tIplaStateEquivFin dθ dx N) ∘ (fun s ↦ lam • tIplaUDrift μ lam p N U s) ∘
        (tIplaStateEquivFin dθ dx N).symm) (eulerGridFloor 1)
      (tIplaBlockDiagMatrix dθ dx N
        (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1))) (Real.sqrt (2 * lam / (N : ℝ) ^ p)))
      (tIplaVecToFinBM (tIplaScaledBM lam B))
      (tIplaVecToFinBM (tIplaUInterp μ lam p N U B s₀)) :=
  isAdditiveNoiseProcess_tIplaFinEuler T lam _ _ hB0 hB_cont s₀ _ fun _ _ ↦ rfl

/-- `tIplaURescaleInterp` satisfies `IsAdditiveNoiseProcess T` on `Fin (dθ + N * dx)`. -/
theorem isAdditiveNoiseProcess_tIplaURescaleInterp {Ω : Type*} (T μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) {B : ℝ → Ω → tState(dθ, dx, N)} (hB0 : ∀ ω, B 0 ω = 0)
    (hB_cont : ∀ ω, Continuous (fun t ↦ B t ω)) (z₀ : tState(dθ, dx, N)) :
    IsAdditiveNoiseProcess T (fun _ ↦ tIplaStateEquivFin dθ dx N z₀)
      ((tIplaStateEquivFin dθ dx N) ∘ (fun z ↦ lam • tIplaURescaleDrift μ lam p N U z) ∘
        (tIplaStateEquivFin dθ dx N).symm) (eulerGridFloor 1)
      (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) •
        (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
      (tIplaVecToFinBM (tIplaScaledBM lam B))
      (tIplaVecToFinBM (tIplaURescaleInterp μ lam p N U B z₀)) :=
  isAdditiveNoiseProcess_tIplaFinEuler T lam _ _ hB0 hB_cont z₀ _ fun _ _ ↦ rfl

/-- Joint measurability of `(t, ω) ↦ tIplaUInterp μ lam p N U B s₀ t ω` (`0 < lam`). -/
theorem measurable_tIplaUInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (μ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (s₀ : tState(dθ, dx, N)) : Measurable (Function.uncurry (tIplaUInterp μ lam p N U B s₀)) :=
  measurable_tIplaFinEuler hlam ((measurable_tIplaUDrift μ lam p N U).const_smul lam) _ hB s₀

/-- Joint measurability of `(t, ω) ↦ tIplaURescaleInterp μ lam p N U B z₀ t ω` (`0 < lam`). -/
theorem measurable_tIplaURescaleInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (μ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (z₀ : tState(dθ, dx, N)) :
    Measurable (Function.uncurry (tIplaURescaleInterp μ lam p N U B z₀)) :=
  measurable_tIplaFinEuler hlam ((measurable_tIplaURescaleDrift μ lam p N U).const_smul lam) _ hB z₀

end UniformTamedAlgorithm

/-! ### Part 3: Algorithm 2 (`tIPLAc`) -/

section CoordTamedAlgorithm

variable {dθ dx : ℕ}

/-- Full `N`-particle drift of `tIPLAc` on `tState(dθ, dx, N)`. -/
def tIplaCDrift (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tState(dθ, dx, N) :=
  tIplaState (-(N : ℝ)⁻¹ •
      ∑ i : Fin N, tIplaPairTheta (tameCoordGrad μ lam U (tIplaStatePair s i)))
    (fun i ↦ -tIplaPairX (tameCoordGrad μ lam U (tIplaStatePair s i)))

/-- Parameter-block projection of `tIplaCDrift`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaCDrift (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tIplaStateTheta (tIplaCDrift μ lam N U s) =
      -(N : ℝ)⁻¹ • ∑ i : Fin N, tIplaPairTheta (tameCoordGrad μ lam U (tIplaStatePair s i)) := by
  simp [tIplaCDrift]

/-- Particle-`i` projection of `tIplaCDrift`. -/
@[simp, grind =] theorem tIplaStateParticle_tIplaCDrift (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) (i : Fin N) :
    tIplaStateParticle (tIplaCDrift μ lam N U s) i =
      -tIplaPairX (tameCoordGrad μ lam U (tIplaStatePair s i)) := by simp [tIplaCDrift]

/-- Continuity of `tIplaCDrift μ lam N U` whenever `U` is `C¹`. -/
theorem continuous_tIplaCDrift (μ lam : ℝ) (N : ℕ)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tIplaCDrift μ lam N U : tState(dθ, dx, N) → tState(dθ, dx, N)) := by
  have hp : ∀ i : Fin N, Continuous fun s : tState(dθ, dx, N) ↦
      tameCoordGrad μ lam U (tIplaStatePair s i) :=
    fun i ↦ (continuous_tameCoordGrad μ lam hU).comp (tIplaStatePairCLM dθ dx N i).continuous
  exact continuous_tIplaState
    ((continuous_finsetSum Finset.univ fun i _ ↦ continuous_tIplaPairTheta.comp (hp i)).const_smul
      (-(N : ℝ)⁻¹))
    fun i ↦ (continuous_tIplaPairX.comp (hp i)).neg

/-- Borel measurability of `tIplaCDrift μ lam N U`. -/
theorem measurable_tIplaCDrift (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    Measurable (tIplaCDrift μ lam N U : tState(dθ, dx, N) → tState(dθ, dx, N)) := by
  have hp : ∀ i : Fin N, Measurable fun s : tState(dθ, dx, N) ↦
      tameCoordGrad μ lam U (tIplaStatePair s i) := fun i ↦
    (measurable_tameCoordGrad μ lam U).comp (tIplaStatePairCLM dθ dx N i).continuous.measurable
  exact measurable_tIplaState
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_tIplaPairTheta.comp (hp i)).const_smul
      (-(N : ℝ)⁻¹))
    fun i ↦ (measurable_tIplaPairX.comp (hp i)).neg

/-- Rescaled drift `tIplaRescale N ∘ tIplaCDrift μ lam N U ∘ tIplaUnrescale N`. -/
def tIplaCRescaleDrift (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (z : tState(dθ, dx, N)) : tState(dθ, dx, N) :=
  tIplaRescale N (tIplaCDrift μ lam N U (tIplaUnrescale N z))

/-- Rescaling commutation for `tIplaCRescaleDrift` when `0 < N`. -/
theorem tIplaCRescaleDrift_tIplaRescale (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tIplaCRescaleDrift μ lam N U (tIplaRescale N s) =
      tIplaRescale N (tIplaCDrift μ lam N U s) := by
  rw [tIplaCRescaleDrift, tIplaUnrescale_tIplaRescale hN]

/-- Parameter-block projection of `tIplaCRescaleDrift`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaCRescaleDrift (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    tIplaStateTheta (tIplaCRescaleDrift μ lam N U z) = -(N : ℝ)⁻¹ • ∑ i : Fin N,
      tIplaPairTheta (tameCoordGrad μ lam U (tIplaStatePair (tIplaUnrescale N z) i)) := by
  simp [tIplaCRescaleDrift]

/-- Particle-`i` projection of `tIplaCRescaleDrift`. -/
@[simp, grind =] theorem tIplaStateParticle_tIplaCRescaleDrift (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) (i : Fin N) :
    tIplaStateParticle (tIplaCRescaleDrift μ lam N U z) i = -(Real.sqrt N)⁻¹ •
      tIplaPairX (tameCoordGrad μ lam U (tIplaStatePair (tIplaUnrescale N z) i)) := by
  simp [tIplaCRescaleDrift]

/-- Continuity of `tIplaCRescaleDrift μ lam N U` whenever `U` is `C¹`. -/
theorem continuous_tIplaCRescaleDrift (μ lam : ℝ) (N : ℕ)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tIplaCRescaleDrift μ lam N U : tState(dθ, dx, N) → tState(dθ, dx, N)) :=
  (tIplaRescale N).continuous.comp
    ((continuous_tIplaCDrift μ lam N hU).comp (tIplaUnrescale N).continuous)

/-- Borel measurability of `tIplaCRescaleDrift μ lam N U`. -/
theorem measurable_tIplaCRescaleDrift (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    Measurable (tIplaCRescaleDrift μ lam N U : tState(dθ, dx, N) → tState(dθ, dx, N)) :=
  (tIplaRescale N).continuous.measurable.comp
    ((measurable_tIplaCDrift μ lam N U).comp (tIplaUnrescale N).continuous.measurable)

/-- Discrete iterates of Algorithm 2 (`tIPLAc`, `\eqref{eq:09}–\eqref{eq:000}`). -/
def tIplaCIter (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) : ℕ → tState(dθ, dx, N)
  | 0 => s₀
  | n + 1 => tIplaCIter μ lam N U w s₀ n +
      lam • tIplaCDrift μ lam N U (tIplaCIter μ lam N U w s₀ n) +
      tIplaState (Real.sqrt (2 * lam / (N : ℝ)) • tIplaStateTheta (w n))
        (fun i ↦ Real.sqrt (2 * lam) • tIplaStateParticle (w n) i)

/-- Initial step of `tIplaCIter`. -/
@[simp, grind =] theorem tIplaCIter_zero (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) :
    tIplaCIter μ lam N U w s₀ 0 = s₀ := rfl

/-- Recursive step of `tIplaCIter`. -/
@[simp, grind =] theorem tIplaCIter_succ (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaCIter μ lam N U w s₀ (n + 1) =
      tIplaCIter μ lam N U w s₀ n +
        lam • tIplaCDrift μ lam N U (tIplaCIter μ lam N U w s₀ n) +
        tIplaState (Real.sqrt (2 * lam / (N : ℝ)) • tIplaStateTheta (w n))
          (fun i ↦ Real.sqrt (2 * lam) • tIplaStateParticle (w n) i) := rfl

private lemma tIplaCIter_eq_scheme (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaCIter μ lam N U w s₀ n = tIplaSchemeIter (fun s ↦ lam • tIplaCDrift μ lam N U s)
      (Real.sqrt (2 * lam / (N : ℝ))) (Real.sqrt (2 * lam)) w s₀ n := by
  induction n with | zero => rfl | succ n ih => simp [tIplaSchemeIter, ih]

/-- Parameter-block update of `tIPLAc` (`\eqref{eq:09}`). -/
@[grind =] theorem tIplaStateTheta_tIplaCIter_succ (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaStateTheta (tIplaCIter μ lam N U w s₀ (n + 1)) =
      tIplaStateTheta (tIplaCIter μ lam N U w s₀ n) - (lam / (N : ℝ)) • ∑ i : Fin N,
        tIplaPairTheta (tameCoordGrad μ lam U (tIplaStatePair (tIplaCIter μ lam N U w s₀ n) i)) +
        Real.sqrt (2 * lam / (N : ℝ)) • tIplaStateTheta (w n) := by
  simp only [tIplaCIter_succ, tIplaStateTheta_add, tIplaStateTheta_smul,
    tIplaStateTheta_tIplaCDrift, tIplaStateTheta_tIplaState, smul_neg, neg_smul, smul_smul,
    div_eq_mul_inv, sub_eq_add_neg]

/-- Particle-`i` update of `tIPLAc` (`\eqref{eq:000}`). -/
@[grind =] theorem tIplaStateParticle_tIplaCIter_succ (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N))
    (n : ℕ) (i : Fin N) :
    tIplaStateParticle (tIplaCIter μ lam N U w s₀ (n + 1)) i =
      tIplaStateParticle (tIplaCIter μ lam N U w s₀ n) i - lam •
        tIplaPairX (tameCoordGrad μ lam U (tIplaStatePair (tIplaCIter μ lam N U w s₀ n) i)) +
        Real.sqrt (2 * lam) • tIplaStateParticle (w n) i := by
  simp only [tIplaCIter_succ, tIplaStateParticle_add, tIplaStateParticle_smul,
    tIplaStateParticle_tIplaCDrift, tIplaStateParticle_tIplaState, smul_neg, sub_eq_add_neg]

/-- `tIplaCIter ... n` depends only on noise increments `w k` with `k < n`. -/
theorem tIplaCIter_congr_lt (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    {w₁ w₂ : ℕ → tState(dθ, dx, N)} (s₀ : tState(dθ, dx, N)) (n : ℕ)
    (hw : ∀ k < n, w₁ k = w₂ k) :
    tIplaCIter μ lam N U w₁ s₀ n = tIplaCIter μ lam N U w₂ s₀ n := by
  simp_rw [tIplaCIter_eq_scheme]; exact tIplaSchemeIter_congr_lt _ _ _ s₀ n hw

/-- Measurability of random `tIplaCIter` iterates. -/
theorem measurable_tIplaCIter {Ω : Type*} [MeasurableSpace Ω] (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) {w : ℕ → Ω → tState(dθ, dx, N)} (hw : ∀ k, Measurable (w k))
    {s₀ : Ω → tState(dθ, dx, N)} (hs₀ : Measurable s₀) (n : ℕ) :
    Measurable (fun ω ↦ tIplaCIter μ lam N U (fun k ↦ w k ω) (s₀ ω) n) := by
  simp_rw [tIplaCIter_eq_scheme]
  exact measurable_tIplaSchemeIter ((measurable_tIplaCDrift μ lam N U).const_smul lam) _ _ hw hs₀ n

/-- Rescaled discrete iterates `Z_n^{λ,c}` (`\eqref{rescale_cord}`) of `tIPLAc`. -/
def tIplaCRescaleIter (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (n : ℕ) : tState(dθ, dx, N) :=
  tIplaRescale N (tIplaCIter μ lam N U w (tIplaUnrescale N z₀) n)

/-- Initial step of `tIplaCRescaleIter` when `0 < N`. -/
@[simp, grind =] theorem tIplaCRescaleIter_zero (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) :
    tIplaCRescaleIter μ lam N U w z₀ 0 = z₀ := by simp [tIplaCRescaleIter, hN]

private lemma tIplaRescale_cSqrt (N : ℕ) (lam : ℝ) :
    (Real.sqrt N)⁻¹ * Real.sqrt (2 * lam) = Real.sqrt (2 * lam / (N : ℝ)) := by
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1; ring

/-- Recursive step of `tIplaCRescaleIter` (`0 < N`). -/
theorem tIplaCRescaleIter_succ (μ lam : ℝ) {N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaCRescaleIter μ lam N U w z₀ (n + 1) =
      tIplaCRescaleIter μ lam N U w z₀ n +
        lam • tIplaCRescaleDrift μ lam N U (tIplaCRescaleIter μ lam N U w z₀ n) +
        Real.sqrt (2 * lam / (N : ℝ)) • w n := by
  simp only [tIplaCRescaleIter, tIplaCIter_succ, map_add, map_smul,
    tIplaCRescaleDrift_tIplaRescale μ lam hN,
    tIplaRescale_noise_eq _ _ _ rfl (tIplaRescale_cSqrt N lam)]

/-- Rescaling commutation for `tIplaCIter` when `0 < N`. -/
theorem tIplaRescale_tIplaCIter (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaRescale N (tIplaCIter μ lam N U w s₀ n) =
      tIplaCRescaleIter μ lam N U w (tIplaRescale N s₀) n := by
  rw [tIplaCRescaleIter, tIplaUnrescale_tIplaRescale hN]

/-- The parameter component of `tIplaCRescaleIter` equals that of `tIplaCIter`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaCRescaleIter (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (w : ℕ → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaStateTheta (tIplaCRescaleIter μ lam N U w z₀ n) =
      tIplaStateTheta (tIplaCIter μ lam N U w (tIplaUnrescale N z₀) n) := by
  simp [tIplaCRescaleIter]

/-- Measurability of random `tIplaCRescaleIter` iterates. -/
theorem measurable_tIplaCRescaleIter {Ω : Type*} [MeasurableSpace Ω] (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) {w : ℕ → Ω → tState(dθ, dx, N)} (hw : ∀ k, Measurable (w k))
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀) (n : ℕ) :
    Measurable (fun ω ↦ tIplaCRescaleIter μ lam N U (fun k ↦ w k ω) (z₀ ω) n) :=
  (tIplaRescale N).continuous.measurable.comp
    (measurable_tIplaCIter μ lam N U hw ((tIplaUnrescale N).continuous.measurable.comp hz₀) n)

/-- Independence of step-`n` `tIplaCRescaleIter` from the next Brownian increment. -/
theorem indepFun_tIplaCRescaleIter_tIplaBMIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    {W : ℝ → Ω → tState(dθ, dx, N)} (hW : IsStandardBrownianVec (tIplaVecToFinBM W) P)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀)
    (hzW : IndepFun z₀ (fun ω (t : ℝ) ↦ W t ω) P) (n : ℕ) :
    IndepFun (fun ω ↦ tIplaCRescaleIter μ lam N U (fun k ↦ tIplaBMIncrement W k ω) (z₀ ω) n)
      (tIplaBMIncrement W n) P := by
  have hm : Measurable (fun s ↦ lam • tIplaCDrift μ lam N U s) :=
    (measurable_tIplaCDrift μ lam N U).const_smul lam
  simpa only [tIplaCRescaleIter, tIplaCIter_eq_scheme] using
    indepFun_tIplaRescaleSchemeIter_tIplaBMIncrement N hm _ _ hW hz₀ hzW n

/-- Continuous-time piecewise-linear Euler interpolation of `tIPLAc`
(`\eqref{eq:006}–\eqref{eq:007}`). -/
def tIplaCInterp {Ω : Type*} (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tState(dθ, dx, N) :=
  (tIplaStateEquivFin dθ dx N).symm (eulerProcess 1
    ((tIplaStateEquivFin dθ dx N) ∘ (fun s ↦ lam • tIplaCDrift μ lam N U s) ∘
      (tIplaStateEquivFin dθ dx N).symm)
    (tIplaBlockDiagMatrix dθ dx N (Real.sqrt (2 * lam / (N : ℝ))) (Real.sqrt (2 * lam)))
    (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N s₀) t ω)

/-- Rescaled continuous-time interpolation `\overline{Z}_t^{λ,c}` (`\eqref{rescale2_cord}`)
of `tIPLAc`. -/
def tIplaCRescaleInterp {Ω : Type*} (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tState(dθ, dx, N) :=
  (tIplaStateEquivFin dθ dx N).symm (eulerProcess 1
    ((tIplaStateEquivFin dθ dx N) ∘ (fun z ↦ lam • tIplaCRescaleDrift μ lam N U z) ∘
      (tIplaStateEquivFin dθ dx N).symm)
    (Real.sqrt (2 * lam / (N : ℝ)) •
      (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
    (tIplaVecToFinBM (tIplaScaledBM lam B)) (tIplaStateEquivFin dθ dx N z₀) t ω)

/-- Exact grid-point coincidence `tIplaCInterp ... (n : ℝ) ω = tIplaCIter ... n`. -/
theorem tIplaCInterp_nat {Ω : Type*} (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) (ω : Ω) :
    tIplaCInterp μ lam N U B s₀ (n : ℝ) ω =
      tIplaCIter μ lam N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) s₀ n := by
  rw [tIplaCIter_eq_scheme]
  exact tIplaSchemeInterp_nat (fun s ↦ lam • tIplaCDrift μ lam N U s) _ _ lam B s₀ n ω

/-- Rescaling commutation between `tIplaCRescaleInterp` and `tIplaCInterp` (`0 < N`). -/
theorem tIplaCRescaleInterp_eq_tIplaRescale_tIplaCInterp {Ω : Type*} (μ lam : ℝ) {N : ℕ}
    (hN : 0 < N) (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N))
    (s₀ : tState(dθ, dx, N)) (t : ℝ) (ω : Ω) :
    tIplaCRescaleInterp μ lam N U B (tIplaRescale N s₀) t ω =
      tIplaRescale N (tIplaCInterp μ lam N U B s₀ t ω) :=
  tIplaRescaleSchemeInterp_eq N lam _ _ _ (tIplaCDrift μ lam N U)
    (tIplaCRescaleDrift μ lam N U) (tIplaCRescaleDrift_tIplaRescale μ lam hN U) rfl
    (tIplaRescale_cSqrt N lam) B s₀ t ω

/-- Exact grid-point coincidence `tIplaCRescaleInterp ... (n : ℝ) ω = tIplaCRescaleIter ... n`
(`0 < N`). -/
theorem tIplaCRescaleInterp_nat {Ω : Type*} (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (z₀ : tState(dθ, dx, N))
    (n : ℕ) (ω : Ω) :
    tIplaCRescaleInterp μ lam N U B z₀ (n : ℝ) ω =
      tIplaCRescaleIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) z₀ n := by
  have hz : z₀ = tIplaRescale N (tIplaUnrescale N z₀) := (tIplaRescale_tIplaUnrescale hN z₀).symm
  conv_lhs => rw [hz]
  rw [tIplaCRescaleInterp_eq_tIplaRescale_tIplaCInterp μ lam hN, tIplaCInterp_nat,
    tIplaRescale_tIplaCIter μ lam hN, ← hz]

/-- Exact grid-point parameter coincidence `θ_n^{λ,c} = \overline{θ}_n^{λ,c}` (`0 < N`). -/
theorem tIplaStateTheta_tIplaCRescaleInterp_nat {Ω : Type*} (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N))
    (n : ℕ) (ω : Ω) :
    tIplaStateTheta (tIplaCRescaleInterp μ lam N U B (tIplaRescale N s₀) (n : ℝ) ω) =
      tIplaStateTheta (tIplaCIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) s₀ n) := by
  rw [tIplaCRescaleInterp_eq_tIplaRescale_tIplaCInterp μ lam hN, tIplaStateTheta_tIplaRescale,
    tIplaCInterp_nat]

/-- `tIplaCInterp` satisfies `IsAdditiveNoiseProcess T` on `Fin (dθ + N * dx)`. -/
theorem isAdditiveNoiseProcess_tIplaCInterp {Ω : Type*} (T μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) {B : ℝ → Ω → tState(dθ, dx, N)} (hB0 : ∀ ω, B 0 ω = 0)
    (hB_cont : ∀ ω, Continuous (fun t ↦ B t ω)) (s₀ : tState(dθ, dx, N)) :
    IsAdditiveNoiseProcess T (fun _ ↦ tIplaStateEquivFin dθ dx N s₀)
      ((tIplaStateEquivFin dθ dx N) ∘ (fun s ↦ lam • tIplaCDrift μ lam N U s) ∘
        (tIplaStateEquivFin dθ dx N).symm) (eulerGridFloor 1)
      (tIplaBlockDiagMatrix dθ dx N (Real.sqrt (2 * lam / (N : ℝ))) (Real.sqrt (2 * lam)))
      (tIplaVecToFinBM (tIplaScaledBM lam B))
      (tIplaVecToFinBM (tIplaCInterp μ lam N U B s₀)) :=
  isAdditiveNoiseProcess_tIplaFinEuler T lam _ _ hB0 hB_cont s₀ _ fun _ _ ↦ rfl

/-- `tIplaCRescaleInterp` satisfies `IsAdditiveNoiseProcess T` on `Fin (dθ + N * dx)`. -/
theorem isAdditiveNoiseProcess_tIplaCRescaleInterp {Ω : Type*} (T μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) {B : ℝ → Ω → tState(dθ, dx, N)} (hB0 : ∀ ω, B 0 ω = 0)
    (hB_cont : ∀ ω, Continuous (fun t ↦ B t ω)) (z₀ : tState(dθ, dx, N)) :
    IsAdditiveNoiseProcess T (fun _ ↦ tIplaStateEquivFin dθ dx N z₀)
      ((tIplaStateEquivFin dθ dx N) ∘ (fun z ↦ lam • tIplaCRescaleDrift μ lam N U z) ∘
        (tIplaStateEquivFin dθ dx N).symm) (eulerGridFloor 1)
      (Real.sqrt (2 * lam / (N : ℝ)) •
        (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
      (tIplaVecToFinBM (tIplaScaledBM lam B))
      (tIplaVecToFinBM (tIplaCRescaleInterp μ lam N U B z₀)) :=
  isAdditiveNoiseProcess_tIplaFinEuler T lam _ _ hB0 hB_cont z₀ _ fun _ _ ↦ rfl

/-- Joint measurability of `(t, ω) ↦ tIplaCInterp μ lam N U B s₀ t ω` (`0 < lam`). -/
theorem measurable_tIplaCInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (μ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (s₀ : tState(dθ, dx, N)) : Measurable (Function.uncurry (tIplaCInterp μ lam N U B s₀)) :=
  measurable_tIplaFinEuler hlam ((measurable_tIplaCDrift μ lam N U).const_smul lam) _ hB s₀

/-- Joint measurability of `(t, ω) ↦ tIplaCRescaleInterp μ lam N U B z₀ t ω` (`0 < lam`). -/
theorem measurable_tIplaCRescaleInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (μ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (z₀ : tState(dθ, dx, N)) :
    Measurable (Function.uncurry (tIplaCRescaleInterp μ lam N U B z₀)) :=
  measurable_tIplaFinEuler hlam ((measurable_tIplaCRescaleDrift μ lam N U).const_smul lam) _ hB z₀

end CoordTamedAlgorithm

end Papers.arxiv_2403_19587

end
end
