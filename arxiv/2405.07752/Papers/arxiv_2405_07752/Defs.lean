module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Coupled Degrade-and-Fire Oscillators with Common Activator: Core Definitions

This module formalizes Section 2.1 and the global existence and uniqueness of trajectories in
Section 2.2.1 of Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of the stability
of cluster periodic orbits in populations of degrade-and-fire oscillators with common activator*
(`arXiv:2405.07752v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.prefixSupNorm`: maximum absolute value over the first `m`
  coordinates of a vector in `Fin N → ℝ` (`‖x‖_m` in Section 2.1).
* `Papers.arxiv_2405_07752.supNormOn` and `Papers.arxiv_2405_07752.supNormShiftDiff`:
  supremum norm `‖A|_I‖₀` on an interval `I` and shifted-window supremum distance.
* `Papers.arxiv_2405_07752.meanConc`: mean repressor concentration `m = (1 / N) ∑ᵢ xᵢ`.
* `Papers.arxiv_2405_07752.phiFlow`: variation-of-constants activator evolution operator
  `ϕ_m^t(A₀)`, unifying forward formula `(Eq:EvforA)` and backward formula `(BCKVC)`.
* `Papers.arxiv_2405_07752.firingSeq`: sequence of firing instants `(tᵢᵏ)_{k ≥ 1}` of a single
  degrade-and-fire oscillator driven by activator profile `A`.
* `Papers.arxiv_2405_07752.IsDFTrajectory`: coupled continuous-time trajectory predicate for
  equations `(ODE1)`–`(ODE2)`, together with firing-set, reset-limit, and continuity properties.

## Source correspondence

* Section 2.1 (`Sec:DefSec`, equations `ODE1`, `ODE2`, and norms): `meanConc`, `prefixSupNorm`,
  `supNormOn`, `IsDFTrajectory`.
* Section 2.2.1 (equations `Eq:EvforA`, `BCKVC`): `phiFlow`, `phiFlow_neg_eq_bwd`,
  `phiFlow_affine`, `firingSeq`.

## Formalization Notes

None in this module; see `Papers/arxiv_2405_07752/README.md` (`## Formalization Notes`) for
downstream notes.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral
open scoped Topology NNReal

/-! ### Norms and Mean Concentration -/

/-- Maximum absolute value over the first `m` coordinates of `x : Fin N → ℝ` (`m ≤ N`),
representing `‖x‖_m = max_{1 ≤ i ≤ m} |xᵢ|` on vectors in `ℝ^N`. -/
noncomputable def prefixSupNorm (m : ℕ) {N : ℕ} (hm : m ≤ N) (x : Fin N → ℝ) : ℝ :=
  ‖fun i : Fin m ↦ x (Fin.castLE hm i)‖

theorem prefixSupNorm_def (m : ℕ) {N : ℕ} (hm : m ≤ N) (x : Fin N → ℝ) :
    prefixSupNorm m hm x = ‖fun i : Fin m ↦ x (Fin.castLE hm i)‖ := by rfl

@[simp]
theorem prefixSupNorm_zero {N : ℕ} (hm : 0 ≤ N) (x : Fin N → ℝ) :
    prefixSupNorm 0 hm x = 0 := by
  rw [prefixSupNorm]
  exact norm_eq_zero.mpr (Subsingleton.elim _ _)

theorem prefixSupNorm_nonneg (m : ℕ) {N : ℕ} (hm : m ≤ N) (x : Fin N → ℝ) :
    0 ≤ prefixSupNorm m hm x := by
  rw [prefixSupNorm]
  exact norm_nonneg _

theorem abs_le_prefixSupNorm {m N : ℕ} (hm : m ≤ N) (x : Fin N → ℝ) (i : Fin m) :
    |x (Fin.castLE hm i)| ≤ prefixSupNorm m hm x := by
  rw [prefixSupNorm]
  have h := norm_le_pi_norm (fun j : Fin m ↦ x (Fin.castLE hm j)) i
  rwa [Real.norm_eq_abs] at h

theorem prefixSupNorm_le_iff {m N : ℕ} (hm : m ≤ N) {x : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    prefixSupNorm m hm x ≤ C ↔ ∀ i : Fin m, |x (Fin.castLE hm i)| ≤ C := by
  simpa [prefixSupNorm, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg (x := fun i : Fin m ↦ x (Fin.castLE hm i)) hC)

theorem prefixSupNorm_sub_comm (m : ℕ) {N : ℕ} (hm : m ≤ N) (x y : Fin N → ℝ) :
    prefixSupNorm m hm (x - y) = prefixSupNorm m hm (y - x) := by
  simp only [prefixSupNorm]
  rw [← norm_neg]
  congr 1
  ext i
  simp

theorem prefixSupNorm_triangle (m : ℕ) {N : ℕ} (hm : m ≤ N) (x y z : Fin N → ℝ) :
    prefixSupNorm m hm (x - z) ≤ prefixSupNorm m hm (x - y) + prefixSupNorm m hm (y - z) := by
  rw [prefixSupNorm, prefixSupNorm, prefixSupNorm]
  have hsub : (fun i : Fin m ↦ (x - z) (Fin.castLE hm i)) =
      (fun i : Fin m ↦ (x - y) (Fin.castLE hm i)) +
      (fun i : Fin m ↦ (y - z) (Fin.castLE hm i)) := by
    ext i
    simp [Pi.sub_apply]
  rw [hsub]
  exact norm_add_le _ _

/-- Supremum norm `‖A|_I‖₀ := sup_{t ∈ I} |A(t)|` of a real-valued profile `A` on a set `I`. -/
noncomputable def supNormOn (A : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sSup ((fun t ↦ |A t|) '' I)

theorem supNormOn_def (A : ℝ → ℝ) (I : Set ℝ) :
    supNormOn A I = sSup ((fun t ↦ |A t|) '' I) := by rfl

theorem abs_le_supNormOn {A : ℝ → ℝ} {I : Set ℝ}
    (hBdd : BddAbove ((fun t ↦ |A t|) '' I)) {t : ℝ} (ht : t ∈ I) :
    |A t| ≤ supNormOn A I := by
  rw [supNormOn]
  exact le_csSup hBdd ⟨t, ht, rfl⟩

theorem supNormOn_nonneg {A : ℝ → ℝ} {I : Set ℝ} (hI : I.Nonempty)
    (hBdd : BddAbove ((fun t ↦ |A t|) '' I)) :
    0 ≤ supNormOn A I := by
  rcases hI with ⟨t, ht⟩
  exact (abs_nonneg (A t)).trans (abs_le_supNormOn hBdd ht)

theorem supNormOn_le_iff {A : ℝ → ℝ} {I : Set ℝ} (hI : I.Nonempty)
    (hBdd : BddAbove ((fun t ↦ |A t|) '' I)) {C : ℝ} :
    supNormOn A I ≤ C ↔ ∀ t ∈ I, |A t| ≤ C := by
  rw [supNormOn, csSup_le_iff hBdd (hI.image _)]
  constructor
  · intro h t ht
    exact h |A t| ⟨t, ht, rfl⟩
  · rintro h _ ⟨t, ht, rfl⟩
    exact h t ht

theorem bddAbove_abs_image_of_continuousOn {A : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn A (Icc a b)) :
    BddAbove ((fun t ↦ |A t|) '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hcont)).bddAbove

/-- Shifted-window supremum distance `sup_{s ∈ [-τ, 0]} |A(t_R + s) - A'(t_R' + s)|` comparing
two activator profiles on `[t_R - τ, t_R]` and `[t_R' - τ, t_R']`. -/
noncomputable def supNormShiftDiff (A : ℝ → ℝ) (tR : ℝ) (A' : ℝ → ℝ) (tR' τ : ℝ) : ℝ :=
  supNormOn (fun s ↦ A (tR + s) - A' (tR' + s)) (Icc (-τ) 0)

theorem supNormShiftDiff_def (A : ℝ → ℝ) (tR : ℝ) (A' : ℝ → ℝ) (tR' τ : ℝ) :
    supNormShiftDiff A tR A' tR' τ =
      supNormOn (fun s ↦ A (tR + s) - A' (tR' + s)) (Icc (-τ) 0) := by rfl

/-- Mean repressor concentration `(1 / N) ∑_{i=1}^N x_i` of `N` oscillators. -/
noncomputable def meanConc {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, x i) / (N : ℝ)

theorem meanConc_def {N : ℕ} (x : Fin N → ℝ) :
    meanConc x = (∑ i : Fin N, x i) / (N : ℝ) := by rfl

@[simp]
theorem meanConc_zero (N : ℕ) : meanConc (0 : Fin N → ℝ) = 0 := by
  simp [meanConc]

theorem meanConc_nonneg {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ meanConc x := by
  rw [meanConc]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hx i) (Nat.cast_nonneg N)

theorem meanConc_le_of_forall_le {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} {B : ℝ}
    (hx : ∀ i, x i ≤ B) :
    meanConc x ≤ B := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [meanConc, div_le_iff₀ hN']
  calc
    ∑ i : Fin N, x i ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ ↦ hx i
    _ = B * N := by simp [mul_comm]

theorem abs_meanConc_sub_le {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) :
    |meanConc x - meanConc y| ≤ ‖x - y‖ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [meanConc, meanConc, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN',
    div_le_iff₀ hN']
  calc
    |∑ i : Fin N, (x i - y i)| ≤ ∑ i : Fin N, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, ‖x - y‖ :=
      Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
    _ = ‖x - y‖ * N := by simp [mul_comm]

/-! ### Variation-of-Constants Flow `ϕ_m^t(A)` -/

/-- Variation-of-constants evolution operator `ϕ_m^t(A₀) = (A₀ + ∫₀^t e^{β s} m(s) ds) e^{-β t}`
for the activator ODE `Ȧ = m(t) - β A`. Using oriented interval integrals, `phiFlow β m (-t) A₀`
coincides identically with the backward formula `(BCKVC)`. -/
noncomputable def phiFlow (β : ℝ) (m : ℝ → ℝ) (t A₀ : ℝ) : ℝ :=
  (A₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * m s) * Real.exp (-β * t)

theorem phiFlow_def (β : ℝ) (m : ℝ → ℝ) (t A₀ : ℝ) :
    phiFlow β m t A₀ = (A₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * m s) * Real.exp (-β * t) := by
  rfl

@[simp]
theorem phiFlow_zero (β : ℝ) (m : ℝ → ℝ) (A₀ : ℝ) :
    phiFlow β m 0 A₀ = A₀ := by
  simp [phiFlow]

/-- Equivalence between `phiFlow β m (-t) A₀` and the backward-time variation-of-constants formula
`ϕ_m^{-t}(A₀) = (A₀ - ∫₀^t e^{-β s} m(-s) ds) e^{β t}` (`BCKVC`). -/
theorem phiFlow_neg_eq_bwd (β : ℝ) (m : ℝ → ℝ) (t A₀ : ℝ) :
    phiFlow β m (-t) A₀ =
      (A₀ - ∫ s in (0 : ℝ)..t, Real.exp (-β * s) * m (-s)) * Real.exp (β * t) := by
  have hchg : ∫ s in (0 : ℝ)..(-t), Real.exp (β * s) * m s =
      -∫ u in (0 : ℝ)..t, Real.exp (-β * u) * m (-u) := by
    have h1 := integral_comp_neg (fun s ↦ Real.exp (β * s) * m s) (a := (0 : ℝ)) (b := t)
    simp only [neg_zero] at h1
    rw [integral_symm (-t) 0, ← h1]
    congr 1
    refine integral_congr fun u _ ↦ ?_
    ring_nf
  rw [phiFlow, hchg]
  have hexp : Real.exp (-β * -t) = Real.exp (β * t) := by ring_nf
  rw [hexp]
  ring

theorem phiFlow_nonneg {β t A₀ : ℝ} {m : ℝ → ℝ} (ht : 0 ≤ t) (hA₀ : 0 ≤ A₀)
    (hm : ∀ s ∈ Icc 0 t, 0 ≤ m s) :
    0 ≤ phiFlow β m t A₀ := by
  rw [phiFlow]
  refine mul_nonneg (add_nonneg hA₀ ?_) (Real.exp_nonneg _)
  exact integral_nonneg ht fun s hs ↦ mul_nonneg (Real.exp_nonneg _) (hm s hs)

/-- Semigroup cocycle identity `ϕ_m^{t₁ + t₂}(A₀) = ϕ_{m(t₁ + ·)}^{t₂}(ϕ_m^{t₁}(A₀))`. -/
theorem phiFlow_add {β : ℝ} {m : ℝ → ℝ} {t₁ t₂ : ℝ} (A₀ : ℝ)
    (h1 : IntervalIntegrable (fun s ↦ Real.exp (β * s) * m s) volume 0 t₁)
    (h2 : IntervalIntegrable (fun s ↦ Real.exp (β * s) * m s) volume t₁ (t₁ + t₂)) :
    phiFlow β m (t₁ + t₂) A₀ =
      phiFlow β (fun s ↦ m (t₁ + s)) t₂ (phiFlow β m t₁ A₀) := by
  simp only [phiFlow]
  rw [← integral_add_adjacent_intervals h1 h2]
  have hshift : ∫ s in t₁..(t₁ + t₂), Real.exp (β * s) * m s =
      Real.exp (β * t₁) * ∫ u in (0 : ℝ)..t₂, Real.exp (β * u) * m (t₁ + u) := by
    have hc := integral_comp_add_left (fun s ↦ Real.exp (β * s) * m s) t₁ (a := (0 : ℝ)) (b := t₂)
    simp only [add_zero] at hc
    rw [← hc, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun u _ ↦ ?_
    rw [mul_add, Real.exp_add]
    ring
  rw [hshift]
  have hexp1 : Real.exp (-β * t₁) * Real.exp (β * t₁) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp2 : Real.exp (-β * (t₁ + t₂)) = Real.exp (-β * t₁) * Real.exp (-β * t₂) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp2]
  calc
    (A₀ + ((∫ s in (0 : ℝ)..t₁, Real.exp (β * s) * m s) +
        Real.exp (β * t₁) * ∫ u in (0 : ℝ)..t₂, Real.exp (β * u) * m (t₁ + u))) *
        (Real.exp (-β * t₁) * Real.exp (-β * t₂))
      = ((A₀ + ∫ s in (0 : ℝ)..t₁, Real.exp (β * s) * m s) * Real.exp (-β * t₁) +
          (Real.exp (-β * t₁) * Real.exp (β * t₁)) *
            ∫ u in (0 : ℝ)..t₂, Real.exp (β * u) * m (t₁ + u)) * Real.exp (-β * t₂) := by ring
    _ = ((A₀ + ∫ s in (0 : ℝ)..t₁, Real.exp (β * s) * m s) * Real.exp (-β * t₁) +
          ∫ u in (0 : ℝ)..t₂, Real.exp (β * u) * m (t₁ + u)) * Real.exp (-β * t₂) := by
        rw [hexp1, one_mul]

/-- Explicit closed-form formula for `phiFlow β (fun s ↦ c - s) t A₀` when the mean repressor
concentration decays linearly as `m(s) = c - s` (`β ≠ 0`). -/
theorem phiFlow_affine {β : ℝ} (hβ : β ≠ 0) (c t A₀ : ℝ) :
    phiFlow β (fun s ↦ c - s) t A₀ =
      A₀ * Real.exp (-β * t) + (c / β + 1 / β ^ 2) * (1 - Real.exp (-β * t)) - t / β := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (β * s) * ((c - s) / β + 1 / β ^ 2)
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (β * s) * (c - s)) s := by
    intro s _
    have hd1 : HasDerivAt (fun u ↦ Real.exp (β * u)) (Real.exp (β * s) * β) s :=
      ((hasDerivAt_id' s).const_mul β).exp.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u ↦ (c - u) / β + 1 / β ^ 2) ((-1) / β) s :=
      ((((hasDerivAt_const s c).sub (hasDerivAt_id' s)).div_const β).add
        (hasDerivAt_const s (1 / β ^ 2))).congr_deriv (by ring)
    exact (hd1.mul hd2).congr_deriv (by field_simp [hβ]; ring)
  have hint : IntervalIntegrable (fun s ↦ Real.exp (β * s) * (c - s)) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub continuous_id)).intervalIntegrable 0 t
  have hFTC := integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [phiFlow, hFTC]
  simp only [F, mul_zero, Real.exp_zero, sub_zero, one_mul]
  have hexp : Real.exp (β * t) * Real.exp (-β * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    (A₀ + (Real.exp (β * t) * ((c - t) / β + 1 / β ^ 2) - (c / β + 1 / β ^ 2))) *
        Real.exp (-β * t)
      = A₀ * Real.exp (-β * t) +
          (Real.exp (β * t) * Real.exp (-β * t)) * ((c - t) / β + 1 / β ^ 2) -
          (c / β + 1 / β ^ 2) * Real.exp (-β * t) := by ring
    _ = A₀ * Real.exp (-β * t) + ((c - t) / β + 1 / β ^ 2) -
          (c / β + 1 / β ^ 2) * Real.exp (-β * t) := by rw [hexp, one_mul]
    _ = A₀ * Real.exp (-β * t) + (c / β + 1 / β ^ 2) * (1 - Real.exp (-β * t)) - t / β := by
        field_simp [hβ]
        ring

/-- Backward affine evaluation `ϕ_m^{-t}(A₀)` when `m(s) = c - s` (so `m(-s) = c + s`). -/
theorem phiFlow_bwd_affine {β : ℝ} (hβ : β ≠ 0) (c t A₀ : ℝ) :
    phiFlow β (fun s ↦ c - s) (-t) A₀ =
      A₀ * Real.exp (β * t) - (c / β + 1 / β ^ 2) * (Real.exp (β * t) - 1) + t / β := by
  rw [phiFlow_affine hβ c (-t) A₀]
  have hexp : Real.exp (-β * -t) = Real.exp (β * t) := by ring_nf
  rw [hexp]
  ring

/-- Differentiability of `t ↦ phiFlow β m t A₀` at points where `m` is continuous on an open
neighborhood, solving `Ȧ(t) = m(t) - β A(t)`. -/
theorem hasDerivAt_phiFlow_of_continuousOn {β t A₀ : ℝ} {m : ℝ → ℝ} {U : Set ℝ}
    (hint : IntervalIntegrable (fun s ↦ Real.exp (β * s) * m s) volume 0 t)
    (hU : IsOpen U) (htU : t ∈ U) (hcont : ContinuousOn m U) :
    HasDerivAt (fun u ↦ phiFlow β m u A₀) (m t - β * phiFlow β m t A₀) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (β * s) * m s
  have hg_contOn : ContinuousOn g U :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hcont
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter hU hg_contOn t htU
  have hg_contAt : ContinuousAt g t := hg_contOn.continuousAt (hU.mem_nhds htU)
  have h1 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    integral_hasDerivAt_right hint hg_meas hg_contAt
  have hd_int : HasDerivAt (fun u ↦ A₀ + ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    ((hasDerivAt_const t A₀).add h1).congr_deriv (zero_add _)
  have hd_exp : HasDerivAt (fun u ↦ Real.exp (-β * u)) (Real.exp (-β * t) * (-β)) t :=
    ((hasDerivAt_id' t).const_mul (-β)).exp.congr_deriv (by ring)
  have hexp : Real.exp (β * t) * Real.exp (-β * t) = 1 := by
    rw [← Real.exp_add]
    simp
  refine (hd_int.mul hd_exp).congr_deriv ?_
  simp only [phiFlow, g]
  calc
    Real.exp (β * t) * m t * Real.exp (-β * t) +
        (A₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * m s) * (Real.exp (-β * t) * -β)
      = (Real.exp (β * t) * Real.exp (-β * t)) * m t -
          β * ((A₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * m s) * Real.exp (-β * t)) := by ring
    _ = m t - β * ((A₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * m s) * Real.exp (-β * t)) := by
        rw [hexp, one_mul]

/-- Left-derivative of `t ↦ phiFlow β m t A₀` at `t` when `m` is continuous on `(a, t]`. -/
theorem hasDerivWithinAt_Iic_phiFlow {β a t A₀ : ℝ} {m : ℝ → ℝ} (hat : a < t)
    (hint : IntervalIntegrable (fun s ↦ Real.exp (β * s) * m s) volume 0 t)
    (hcont : ContinuousOn m (Ioc a t)) :
    HasDerivWithinAt (fun u ↦ phiFlow β m u A₀) (m t - β * phiFlow β m t A₀) (Iic t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (β * s) * m s
  have hg_cont : ContinuousOn g (Ioc a t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hcont
  have hmem : Ioc a t ∈ 𝓝[Iic t] t := by
    rw [mem_nhdsWithin]
    refine ⟨Ioi a, isOpen_Ioi, hat, ?_⟩
    intro u hu
    exact ⟨hu.1, hu.2⟩
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Iic t] t) volume :=
    ⟨Ioc a t, hmem, hg_cont.aestronglyMeasurable measurableSet_Ioc⟩
  have hg_within : ContinuousWithinAt g (Iic t) t :=
    (hg_cont t ⟨hat, le_rfl⟩).mono_of_mem_nhdsWithin hmem
  have h1 : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Iic t) t :=
    integral_hasDerivWithinAt_right (s := Iic t) (t := Iic t) hint hmeas hg_within
  have hd_int : HasDerivWithinAt (fun u ↦ A₀ + ∫ s in (0 : ℝ)..u, g s) (g t) (Iic t) t :=
    ((hasDerivWithinAt_const t (Iic t) A₀).add h1).congr_deriv (zero_add _)
  have hd_exp : HasDerivWithinAt (fun u ↦ Real.exp (-β * u))
      (Real.exp (-β * t) * (-β)) (Iic t) t :=
    (((hasDerivAt_id' t).const_mul (-β)).exp).hasDerivWithinAt.congr_deriv (by ring)
  have hexp : Real.exp (β * t) * Real.exp (-β * t) = 1 := by
    rw [← Real.exp_add]
    simp
  refine (hd_int.mul hd_exp).congr_deriv ?_
  simp only [phiFlow, g]
  calc
    Real.exp (β * t) * m t * Real.exp (-β * t) +
        (A₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * m s) * (Real.exp (-β * t) * -β)
      = (Real.exp (β * t) * Real.exp (-β * t)) * m t -
          β * ((A₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * m s) * Real.exp (-β * t)) := by ring
    _ = m t - β * ((A₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * m s) * Real.exp (-β * t)) := by
        rw [hexp, one_mul]

/-! ### Firing Sequences and Coupled Trajectories -/

/-- Sequence of firing instants of an oscillator starting at `x₀_i ≥ 0` driven by activator `A`:
`firingSeq R ν τ x₀_i A 0 = x₀_i` is the first firing (`t_i^1`), and
`firingSeq R ν τ x₀_i A (k + 1) = firingSeq R ν τ x₀_i A k + R + ν * A (t_i^k - τ)`. -/
noncomputable def firingSeq (R ν τ x₀_i : ℝ) (A : ℝ → ℝ) : ℕ → ℝ
  | 0 => x₀_i
  | k + 1 => firingSeq R ν τ x₀_i A k + R + ν * A (firingSeq R ν τ x₀_i A k - τ)

@[simp]
theorem firingSeq_zero (R ν τ x₀_i : ℝ) (A : ℝ → ℝ) :
    firingSeq R ν τ x₀_i A 0 = x₀_i := by rfl

@[simp]
theorem firingSeq_succ (R ν τ x₀_i : ℝ) (A : ℝ → ℝ) (k : ℕ) :
    firingSeq R ν τ x₀_i A (k + 1) =
      firingSeq R ν τ x₀_i A k + R + ν * A (firingSeq R ν τ x₀_i A k - τ) := by rfl

theorem firingSeq_nonneg {R ν τ x₀_i : ℝ} {A : ℝ → ℝ} (hR : 0 ≤ R) (hν : 0 ≤ ν)
    (hx₀ : 0 ≤ x₀_i) (hA : ∀ s, -τ ≤ s → 0 ≤ A s) :
    ∀ k : ℕ, 0 ≤ firingSeq R ν τ x₀_i A k
  | 0 => by simpa using hx₀
  | k + 1 => by
    have hk := firingSeq_nonneg hR hν hx₀ hA k
    have hAk : 0 ≤ A (firingSeq R ν τ x₀_i A k - τ) := hA _ (by linarith)
    rw [firingSeq_succ]
    linarith [mul_nonneg hν hAk]

theorem firingSeq_step_ge_R {R ν τ x₀_i : ℝ} {A : ℝ → ℝ} (hR : 0 ≤ R) (hν : 0 ≤ ν)
    (hx₀ : 0 ≤ x₀_i) (hA : ∀ s, -τ ≤ s → 0 ≤ A s) (k : ℕ) :
    firingSeq R ν τ x₀_i A k + R ≤ firingSeq R ν τ x₀_i A (k + 1) := by
  have hk := firingSeq_nonneg hR hν hx₀ hA k
  have hAk : 0 ≤ A (firingSeq R ν τ x₀_i A k - τ) := hA _ (by linarith)
  rw [firingSeq_succ]
  linarith [mul_nonneg hν hAk]

theorem firingSeq_strictMono {R ν τ x₀_i : ℝ} {A : ℝ → ℝ} (hR : 0 < R) (hν : 0 ≤ ν)
    (hx₀ : 0 ≤ x₀_i) (hA : ∀ s, -τ ≤ s → 0 ≤ A s) :
    StrictMono (firingSeq R ν τ x₀_i A) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hstep := firingSeq_step_ge_R hR.le hν hx₀ hA k
    linarith

theorem firingSeq_ge_add_mul_R {R ν τ x₀_i : ℝ} {A : ℝ → ℝ} (hR : 0 ≤ R) (hν : 0 ≤ ν)
    (hx₀ : 0 ≤ x₀_i) (hA : ∀ s, -τ ≤ s → 0 ≤ A s) :
    ∀ k : ℕ, x₀_i + k * R ≤ firingSeq R ν τ x₀_i A k
  | 0 => by simp
  | k + 1 => by
    have hk := firingSeq_ge_add_mul_R hR hν hx₀ hA k
    have hstep := firingSeq_step_ge_R hR hν hx₀ hA k
    push_cast
    linarith

theorem tendsto_firingSeq_atTop {R ν τ x₀_i : ℝ} {A : ℝ → ℝ} (hR : 0 < R) (hν : 0 ≤ ν)
    (hx₀ : 0 ≤ x₀_i) (hA : ∀ s, -τ ≤ s → 0 ≤ A s) :
    Tendsto (firingSeq R ν τ x₀_i A) atTop atTop := by
  refine tendsto_atTop_mono (firingSeq_ge_add_mul_R hR.le hν hx₀ hA) ?_
  exact tendsto_atTop_add_const_left atTop x₀_i
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hR)

/-- Declarative trajectory predicate for the coupled degrade-and-fire oscillator population
`(ODE1)`–`(ODE2)` on `[0, +∞)` with initial concentrations `x₀` and activator history `A_init`
on `[-τ, 0]`. -/
structure IsDFTrajectory (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (A : ℝ → ℝ) : Prop where
  /-- Initial repressor concentrations at `t = 0`. -/
  init_x : x 0 = x₀
  /-- Initial activator history on `[-τ, 0]`. -/
  init_A : ∀ s ∈ Icc (-τ) 0, A s = A_init s
  /-- Non-negativity of repressor concentrations on `[0, +∞)`. -/
  x_nonneg : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i
  /-- Non-negativity of activator concentration on `[-τ, +∞)`. -/
  A_nonneg : ∀ s, -τ ≤ s → 0 ≤ A s
  /-- Linear decay `xᵢ(t) = xᵢ⁰ - t` prior to and at the first firing `tᵢ¹ = xᵢ⁰`. -/
  x_before_first : ∀ i t, 0 ≤ t → t ≤ x₀ i → x t i = x₀ i - t
  /-- Piecewise-linear left-continuous decay `xᵢ(t) = tᵢ^{k+1} - t` on `(tᵢᵏ, tᵢ^{k+1}]`. -/
  x_between_firings : ∀ i k t,
    firingSeq R ν τ (x₀ i) A k < t → t ≤ firingSeq R ν τ (x₀ i) A (k + 1) →
    x t i = firingSeq R ν τ (x₀ i) A (k + 1) - t
  /-- Integrability of `e^{β s} m(s)` on `[0, t]` for all `t ≥ 0`. -/
  mean_integrable : ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s ↦ Real.exp (β * s) * meanConc (x s)) volume 0 t
  /-- Variation-of-constants evolution `(Eq:EvforA)` for `A(t)` on `[0, +∞)`. -/
  evol_A : ∀ t, 0 ≤ t → A t = phiFlow β (fun s ↦ meanConc (x s)) t (A 0)

section TrajectoryProperties

variable {R β ν τ : ℝ} {N : ℕ} {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
  {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}

/-- At every firing instant `tᵢᵏ`, the repressor concentration `xᵢ(tᵢᵏ)` vanishes. -/
theorem IsDFTrajectory.x_at_firingSeq (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hR : 0 < R) (hν : 0 ≤ ν) (i : Fin N) (k : ℕ) :
    x (firingSeq R ν τ (x₀ i) A k) i = 0 := by
  have hx₀ : 0 ≤ x₀ i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  cases k with
  | zero =>
    simpa using htraj.x_before_first i (x₀ i) hx₀ le_rfl
  | succ k =>
    have hlt := (firingSeq_strictMono hR hν hx₀ htraj.A_nonneg) (Nat.lt_succ_self k)
    simpa using htraj.x_between_firings i k (firingSeq R ν τ (x₀ i) A (k + 1)) hlt le_rfl

/-- Characterization of firing times: for `t ≥ 0`, `xᵢ(t) = 0` iff `t` belongs to `firingSeq`. -/
theorem IsDFTrajectory.x_eq_zero_iff_exists_firingSeq
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A) (hR : 0 < R) (hν : 0 ≤ ν)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    x t i = 0 ↔ ∃ k : ℕ, t = firingSeq R ν τ (x₀ i) A k := by
  have hx₀ : 0 ≤ x₀ i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  constructor
  · intro hzero
    by_cases hle : t ≤ x₀ i
    · refine ⟨0, ?_⟩
      have h := htraj.x_before_first i t ht hle
      linarith [firingSeq_zero R ν τ (x₀ i) A]
    · classical
      push Not at hle
      have hunb := tendsto_firingSeq_atTop hR hν hx₀ htraj.A_nonneg
      have hex : ∃ m : ℕ, t ≤ firingSeq R ν τ (x₀ i) A m :=
        (Tendsto.eventually_ge_atTop hunb t).exists
      let m := Nat.find hex
      have hm_le : t ≤ firingSeq R ν τ (x₀ i) A m := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm0', firingSeq_zero] at hm_le
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hle_succ : t ≤ firingSeq R ν τ (x₀ i) A (k + 1) := by
        have hm_eq : m = k + 1 := hk
        rwa [← hm_eq]
      have hgt : firingSeq R ν τ (x₀ i) A k < t := by
        by_contra hle'
        push Not at hle'
        have hlt_m : k < m := by omega
        exact Nat.find_min hex hlt_m hle'
      have h := htraj.x_between_firings i k t hgt hle_succ
      exact ⟨k + 1, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact htraj.x_at_firingSeq hR hν i k

/-- Right-limit reset condition `xᵢ((tᵢᵏ)⁺) = R + ν A(tᵢᵏ - τ)` at each firing instant. -/
theorem IsDFTrajectory.tendsto_right_firingSeq (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hR : 0 < R) (hν : 0 ≤ ν) (i : Fin N) (k : ℕ) :
    Tendsto (fun s ↦ x s i) (𝓝[>] firingSeq R ν τ (x₀ i) A k)
      (𝓝 (R + ν * A (firingSeq R ν τ (x₀ i) A k - τ))) := by
  have hx₀ : 0 ≤ x₀ i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  let tk := firingSeq R ν τ (x₀ i) A k
  let tk1 := firingSeq R ν τ (x₀ i) A (k + 1)
  have hlt : tk < tk1 := firingSeq_strictMono hR hν hx₀ htraj.A_nonneg (Nat.lt_succ_self k)
  have heq : (fun s ↦ x s i) =ᶠ[𝓝[>] tk] (fun s ↦ tk1 - s) := by
    filter_upwards [Ioc_mem_nhdsGT hlt] with s hs
    exact htraj.x_between_firings i k s hs.1 hs.2
  rw [tendsto_congr' heq]
  have hcont : Tendsto (fun s ↦ tk1 - s) (𝓝[>] tk) (𝓝 (tk1 - tk)) :=
    (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdiff : tk1 - tk = R + ν * A (tk - τ) := by
    change firingSeq R ν τ (x₀ i) A (k + 1) - tk = R + ν * A (tk - τ)
    rw [firingSeq_succ]
    ring
  rwa [hdiff] at hcont

/-- Continuity of the activator concentration `A` on `[0, +∞)` along any trajectory. -/
theorem IsDFTrajectory.continuousOn_A (htraj : IsDFTrajectory R β ν τ x₀ A_init x A) :
    ContinuousOn A (Ici 0) := by
  intro t₀ ht₀
  have ht₀' : 0 ≤ t₀ := ht₀
  let T : ℝ := t₀ + 1
  have hT : 0 ≤ T := by linarith
  have hint_ioc : IntegrableOn (fun s ↦ Real.exp (β * s) * meanConc (x s)) (Ioc 0 T) volume := by
    simpa [uIoc_of_le hT] using intervalIntegrable_iff.mp (htraj.mean_integrable T hT)
  have hint : IntegrableOn (fun s ↦ Real.exp (β * s) * meanConc (x s)) (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact hint_ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hprim : ContinuousOn
      (fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (β * s) * meanConc (x s)) (Icc 0 T) := by
    simpa [uIcc_of_le hT] using continuousOn_primitive_interval hint
  have hphi : ContinuousOn (fun u ↦ phiFlow β (fun s ↦ meanConc (x s)) u (A 0)) (Icc 0 T) := by
    simp only [phiFlow_def]
    exact (continuousOn_const.add hprim).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hA_Icc : ContinuousOn A (Icc 0 T) :=
    hphi.congr fun u hu ↦ htraj.evol_A u hu.1
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio T, isOpen_Iio, by simp [T], ?_⟩
    intro u hu
    exact ⟨hu.2, hu.1.le⟩
  exact (hA_Icc t₀ ⟨ht₀', by simp [T]⟩).mono_of_mem_nhdsWithin hnhds

end TrajectoryProperties

end Papers.arxiv_2405_07752
