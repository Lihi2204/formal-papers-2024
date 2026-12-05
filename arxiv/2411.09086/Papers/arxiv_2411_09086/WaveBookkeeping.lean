module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.JumpResidual

/-!
# Wave Bookkeeping, Interactions, Accelerated Collapse, and Overlap Avoidance

Wave-front bookkeeping records, consistent wave sequences, strength variation and residual measures,
pairwise/self-collapse interaction geometry, monotone accelerated collapse of compressions, and
virtual-width reduction for overlap avoidance from Sections 4.1 and 4.3–4.5 of Manas Bhatnagar and
Robin Young, *Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`),
formalized on `EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* Bookkeeping: `WaveFront`, `WaveFront.pos`, `WaveFront.widthAt`, `WaveFront.leftEdge`,
  `WaveFront.rightEdge`, `WaveFront.vectorResidual`, `WaveSequence`, `IsConsistentWaveSequence`,
  `WaveSequence.variation`, `WaveSequence.residual`, `WaveSequence.residual_variation_le`,
  `WaveSequence.residual_variation_of_injective`.
* Pairwise interaction and self-collapse: `interactTime`, `interactPos`,
  `interactTime_eq_weighted`, `interactPos_eq_weighted`, `pos_interactTime_eq`,
  `pos_lt_iff_lt_interactTime`, `selfCollapseTime`, `selfCollapseTime_gt`,
  `widthAt_selfCollapseTime_eq_zero`.
* Accelerated collapse and overlap avoidance: `NeedsAcceleratedCollapse`, `accelerateCollapseStep`,
  `accelerateCollapseLoop`, `accelerateCollapseLoop_terminates`, `WaveFront.reduceWidthAt`,
  `avoidOverlap_rightNeighbor`, `avoidOverlap_leftNeighbor`,
  `noOverlap_persists_of_rightEdge_le_leftEdge`.

## Source correspondence

* Wave sequence bookkeeping (`\eqref{wave}`, `\eqref{RGam}`, `\eqref{Vdef}`): `WaveFront`,
  `WaveSequence`, `IsConsistentWaveSequence`, `WaveSequence.variation`, `WaveSequence.residual`.
* Pairwise interaction and self-collapse (`\eqref{xp}`, `\eqref{xt!}`): `interactTime`,
  `interactPos`, `interactTime_eq_weighted`, `interactPos_eq_weighted`, `pos_interactTime_eq`,
  `pos_lt_iff_lt_interactTime`, `selfCollapseTime`, `widthAt_selfCollapseTime_eq_zero`.
* Accelerated collapse and overlap avoidance (`\eqref{wid}`, `\eqref{noOL}`):
  `NeedsAcceleratedCollapse`, `accelerateCollapseLoop`, `accelerateCollapseLoop_terminates`,
  `WaveFront.reduceWidthAt`, `avoidOverlap_rightNeighbor`, `avoidOverlap_leftNeighbor`,
  `noOverlap_persists_of_rightEdge_le_leftEdge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Wave Sequence Bookkeeping -/

section Bookkeeping

/-- Bookkeeping record for a single front in the modified front tracking scheme: strength
$\zeta_j$, family $k_j$, adjacent levels $u_{j-1}, u_j$, speed $s_j$, virtual width $w_j(t_0)$ at
reference time $t_0$, virtual center $(x_j^c, t_j^c)$, expansion rate $\dot{w}_j$, next interaction
time $t_j^!$, and preconditioner $A_j$. -/
structure WaveFront (N : ℕ) where
  /-- Wave strength $\zeta_j$. -/
  strength : ℝ
  /-- Characteristic family $k_j \in \mathrm{Fin}\,N$. -/
  family : Fin N
  /-- Left adjacent state $u_{j-1}$. -/
  leftLevel : EuclideanSpace ℝ (Fin N)
  /-- Right adjacent state $u_j$. -/
  rightLevel : EuclideanSpace ℝ (Fin N)
  /-- Assigned propagation speed $s_j$. -/
  speed : ℝ
  /-- Virtual width $w_j(t_0)$ at the reference time `widthRefTime`. -/
  width : ℝ
  /-- Reference time $t_0$ for `width`. -/
  widthRefTime : ℝ
  /-- Virtual center position $x_j^c$ (or origin position for a shock/contact). -/
  centerPos : ℝ
  /-- Virtual center time $t_j^c$ (or origin time for a shock/contact). -/
  centerTime : ℝ
  /-- Virtual-width expansion rate $\dot{w}_j = \lambda_{k_j}(u_j) - \lambda_{k_j}(u_{j-1})$. -/
  widthRate : ℝ
  /-- Next scheduled interaction or self-collapse time $t_j^!$. -/
  nextInteractTime : WithTop ℝ
  /-- Preconditioning linear operator $A_j$. -/
  precond : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)

namespace WaveFront

variable {N : ℕ}

/-- Trajectory position $x_j^p(t) = x_j^c + s_j (t - t_j^c)$. -/
def pos (γ : WaveFront N) (t : ℝ) : ℝ := γ.centerPos + γ.speed * (t - γ.centerTime)

@[simp] theorem pos_apply (γ : WaveFront N) (t : ℝ) :
    γ.pos t = γ.centerPos + γ.speed * (t - γ.centerTime) := by rfl

/-- Virtual width $w_j(t) = w_j(t_0) + \dot{w}_j (t - t_0)$ at time $t$. -/
def widthAt (γ : WaveFront N) (t : ℝ) : ℝ := γ.width + γ.widthRate * (t - γ.widthRefTime)

@[simp] theorem widthAt_apply (γ : WaveFront N) (t : ℝ) :
    γ.widthAt t = γ.width + γ.widthRate * (t - γ.widthRefTime) := by rfl

/-- Left virtual edge $x_j^{e-}(t) = x_j^c + \lambda_{k_j}(u_{j-1})(t - t_j^c)$. -/
def leftEdge (γ : WaveFront N) (L : ConservationLaw N) (t : ℝ) : ℝ :=
  γ.centerPos + L.eigenval γ.family γ.leftLevel * (t - γ.centerTime)

@[simp] theorem leftEdge_apply (γ : WaveFront N) (L : ConservationLaw N) (t : ℝ) :
    γ.leftEdge L t = γ.centerPos + L.eigenval γ.family γ.leftLevel * (t - γ.centerTime) := by
  rfl

/-- Right virtual edge $x_j^{e+}(t) = x_j^c + \lambda_{k_j}(u_j)(t - t_j^c)$. -/
def rightEdge (γ : WaveFront N) (L : ConservationLaw N) (t : ℝ) : ℝ :=
  γ.centerPos + L.eigenval γ.family γ.rightLevel * (t - γ.centerTime)

@[simp] theorem rightEdge_apply (γ : WaveFront N) (L : ConservationLaw N) (t : ℝ) :
    γ.rightEdge L t = γ.centerPos + L.eigenval γ.family γ.rightLevel * (t - γ.centerTime) := by
  rfl

/-- Difference of right and left virtual edges equals
$(\lambda_k(u_R) - \lambda_k(u_L))(t - t^c)$. -/
theorem rightEdge_sub_leftEdge (γ : WaveFront N) (L : ConservationLaw N) (t : ℝ) :
    γ.rightEdge L t - γ.leftEdge L t =
      (L.eigenval γ.family γ.rightLevel - L.eigenval γ.family γ.leftLevel) *
        (t - γ.centerTime) := by
  simp only [rightEdge_apply, leftEdge_apply]; ring

/-- Preconditioned vector residual $R_j = A_j ([f]_j - s_j [q]_j)$ of a single wave front. -/
def vectorResidual (γ : WaveFront N) (L : ConservationLaw N) : EuclideanSpace ℝ (Fin N) :=
  γ.precond (jumpResidualVec L.conserved L.flux γ.leftLevel γ.rightLevel γ.speed)

@[simp] theorem vectorResidual_apply (γ : WaveFront N) (L : ConservationLaw N) :
    γ.vectorResidual L =
      γ.precond (jumpResidualVec L.conserved L.flux γ.leftLevel γ.rightLevel γ.speed) := by rfl

end WaveFront

/-- Finite ordered sequence $\Gamma = \{\gamma_1, \dots, \gamma_n\}$ of wave fronts. -/
structure WaveSequence (N : ℕ) where
  /-- Number of waves $n$. -/
  count : ℕ
  /-- Indexed family of wave fronts. -/
  waves : Fin count → WaveFront N

/-- Consistency invariants for a wave sequence $\Gamma$ at time $t$: adjacent levels agree, states
lie in $\mathcal{U}$, virtual widths are non-negative with exact expansion rates, each front lies on
the appropriate elementary or simple wave curve with zero width on shocks/contacts, preconditioners
are invertible, and positions are non-decreasing. -/
def IsConsistentWaveSequence {N : ℕ} (L : ConservationLaw N) (W : WaveCurveFamily L)
    (Γ : WaveSequence N) (t : ℝ) : Prop :=
  (∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
    (Γ.waves j).rightLevel = (Γ.waves ⟨j.val + 1, hj⟩).leftLevel) ∧
  (∀ j : Fin Γ.count, (Γ.waves j).leftLevel ∈ L.domain ∧ (Γ.waves j).rightLevel ∈ L.domain) ∧
  (∀ j : Fin Γ.count, 0 ≤ (Γ.waves j).widthAt t) ∧
  (∀ j : Fin Γ.count,
    (Γ.waves j).widthRate =
      L.eigenval (Γ.waves j).family (Γ.waves j).rightLevel -
        L.eigenval (Γ.waves j).family (Γ.waves j).leftLevel) ∧
  (∀ j : Fin Γ.count,
    ((Γ.waves j).width = 0 ∧
      (Γ.waves j).strength ∈ W.elemDomain (Γ.waves j).family (Γ.waves j).leftLevel ∧
      (Γ.waves j).rightLevel =
        W.elemCurve (Γ.waves j).family (Γ.waves j).leftLevel (Γ.waves j).strength) ∨
    (0 < (Γ.waves j).width ∧ L.IsGenuinelyNonlinear (Γ.waves j).family ∧
      (Γ.waves j).strength ∈ W.simpleDomain (Γ.waves j).family (Γ.waves j).leftLevel ∧
      (Γ.waves j).rightLevel =
        W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel (Γ.waves j).strength)) ∧
  (∀ j : Fin Γ.count, IsUnit (Γ.waves j).precond) ∧
  Monotone (fun j : Fin Γ.count ↦ (Γ.waves j).pos t)

/-- Definitional characterization of `IsConsistentWaveSequence`. -/
theorem isConsistentWaveSequence_def {N : ℕ} (L : ConservationLaw N) (W : WaveCurveFamily L)
    (Γ : WaveSequence N) (t : ℝ) :
    IsConsistentWaveSequence L W Γ t ↔
      (∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
        (Γ.waves j).rightLevel = (Γ.waves ⟨j.val + 1, hj⟩).leftLevel) ∧
      (∀ j : Fin Γ.count,
        (Γ.waves j).leftLevel ∈ L.domain ∧ (Γ.waves j).rightLevel ∈ L.domain) ∧
      (∀ j : Fin Γ.count, 0 ≤ (Γ.waves j).widthAt t) ∧
      (∀ j : Fin Γ.count,
        (Γ.waves j).widthRate =
          L.eigenval (Γ.waves j).family (Γ.waves j).rightLevel -
            L.eigenval (Γ.waves j).family (Γ.waves j).leftLevel) ∧
      (∀ j : Fin Γ.count,
        ((Γ.waves j).width = 0 ∧
          (Γ.waves j).strength ∈ W.elemDomain (Γ.waves j).family (Γ.waves j).leftLevel ∧
          (Γ.waves j).rightLevel =
            W.elemCurve (Γ.waves j).family (Γ.waves j).leftLevel (Γ.waves j).strength) ∨
        (0 < (Γ.waves j).width ∧ L.IsGenuinelyNonlinear (Γ.waves j).family ∧
          (Γ.waves j).strength ∈ W.simpleDomain (Γ.waves j).family (Γ.waves j).leftLevel ∧
          (Γ.waves j).rightLevel =
            W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel (Γ.waves j).strength)) ∧
      (∀ j : Fin Γ.count, IsUnit (Γ.waves j).precond) ∧
      Monotone (fun j : Fin Γ.count ↦ (Γ.waves j).pos t) := Iff.rfl

namespace WaveSequence

variable {N : ℕ}

/-- Strength variation $\mathcal{V}(\Gamma) := \sum_{j=1}^n |\zeta_j|$. -/
def variation (Γ : WaveSequence N) : ℝ := ∑ j : Fin Γ.count, |(Γ.waves j).strength|

theorem variation_def (Γ : WaveSequence N) :
    Γ.variation = ∑ j : Fin Γ.count, |(Γ.waves j).strength| := by rfl

theorem variation_nonneg (Γ : WaveSequence N) : 0 ≤ Γ.variation :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Preconditioned Dirac-sum residual measure
$\mathcal{R}(\Gamma) = \sum_{j=1}^n A_j ([f]_j - s_j [q]_j) \delta_{x_j^p(t)}$. -/
noncomputable def residual (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ) :
    VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)) :=
  ∑ j : Fin Γ.count, VectorMeasure.dirac ((Γ.waves j).pos t) ((Γ.waves j).vectorResidual L)

theorem residual_def (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ) :
    Γ.residual L t =
      ∑ j : Fin Γ.count, VectorMeasure.dirac ((Γ.waves j).pos t) ((Γ.waves j).vectorResidual L) :=
  by rfl

/-- Triangle-inequality upper bound on the total variation of `WaveSequence.residual`. -/
theorem residual_variation_le (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ) :
    (Γ.residual L t).variation.real Set.univ ≤
      ∑ j : Fin Γ.count, ‖(Γ.waves j).vectorResidual L‖ := by
  have hle := variation_sum_dirac_le (fun j : Fin Γ.count ↦ (Γ.waves j).pos t)
    (fun j ↦ (Γ.waves j).vectorResidual L)
  have hfin : (∑ j : Fin Γ.count, ‖(Γ.waves j).vectorResidual L‖ₑ) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun j _ ↦ eNorm_lt_top (x := (Γ.waves j).vectorResidual L)).ne
  rw [Measure.real_def, residual_def]
  exact (ENNReal.toReal_mono hfin hle).trans_eq
    ((ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top).trans
      (Finset.sum_congr rfl fun _ _ ↦ toReal_eNorm _))

/-- Exact total variation of `WaveSequence.residual` when front positions are pairwise distinct. -/
theorem residual_variation_of_injective (L : ConservationLaw N) (Γ : WaveSequence N) {t : ℝ}
    (hinj : Function.Injective fun j : Fin Γ.count ↦ (Γ.waves j).pos t) :
    (Γ.residual L t).variation.real Set.univ =
      ∑ j : Fin Γ.count, ‖(Γ.waves j).vectorResidual L‖ := by
  rw [Measure.real_def, residual_def, variation_sum_dirac_of_injective hinj,
    ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top]
  exact Finset.sum_congr rfl fun _ _ ↦ toReal_eNorm _

end WaveSequence

end Bookkeeping

/-! ### 2. Pairwise Interactions, Accelerated Collapse, and Overlap Avoidance -/

section InteractionsAndOverlaps

variable {N : ℕ}

/-- Pairwise interaction time $t^!$ of two fronts $\gamma_L, \gamma_R$ with speeds
$s_L \ne s_R$. -/
noncomputable def interactTime (γL γR : WaveFront N) : ℝ :=
  ((γL.speed * γL.centerTime - γL.centerPos) - (γR.speed * γR.centerTime - γR.centerPos)) /
    (γL.speed - γR.speed)

theorem interactTime_def (γL γR : WaveFront N) :
    interactTime γL γR =
      ((γL.speed * γL.centerTime - γL.centerPos) - (γR.speed * γR.centerTime - γR.centerPos)) /
        (γL.speed - γR.speed) := by rfl

/-- Pairwise interaction position $x^!$ of two fronts $\gamma_L, \gamma_R$ with speeds
$s_L \ne s_R$. -/
noncomputable def interactPos (γL γR : WaveFront N) : ℝ :=
  (γL.speed * (γR.centerPos - γR.speed * γR.centerTime) -
    γR.speed * (γL.centerPos - γL.speed * γL.centerTime)) / (γL.speed - γR.speed)

theorem interactPos_def (γL γR : WaveFront N) :
    interactPos γL γR =
      (γL.speed * (γR.centerPos - γR.speed * γR.centerTime) -
        γR.speed * (γL.centerPos - γL.speed * γL.centerTime)) / (γL.speed - γR.speed) := by rfl

/-- Weighted formula for `interactTime` when $s_L \ne 0$, $s_R \ne 0$, and $s_L \ne s_R$. -/
theorem interactTime_eq_weighted (γL γR : WaveFront N) (hL : γL.speed ≠ 0) (hR : γR.speed ≠ 0)
    (hne : γL.speed ≠ γR.speed) :
    interactTime γL γR =
      (γL.speed / (γL.speed - γR.speed)) * (γL.centerTime - γL.centerPos / γL.speed) +
        (-γR.speed / (γL.speed - γR.speed)) * (γR.centerTime - γR.centerPos / γR.speed) := by
  have hsub : γL.speed - γR.speed ≠ 0 := sub_ne_zero.mpr hne
  rw [interactTime_def]; field_simp [hL, hR, hsub]; ring

/-- Weighted formula for `interactPos` when $s_L \ne s_R$. -/
theorem interactPos_eq_weighted (γL γR : WaveFront N) (hne : γL.speed ≠ γR.speed) :
    interactPos γL γR =
      (γL.speed / (γL.speed - γR.speed)) * (γR.centerPos - γR.speed * γR.centerTime) +
        (-γR.speed / (γL.speed - γR.speed)) * (γL.centerPos - γL.speed * γL.centerTime) := by
  have hsub : γL.speed - γR.speed ≠ 0 := sub_ne_zero.mpr hne
  rw [interactPos_def]; field_simp [hsub]; ring

/-- Exact trajectory intersection $x_L^p(t^!) = x_R^p(t^!) = x^!$ for $s_L \ne s_R$. -/
theorem pos_interactTime_eq (γL γR : WaveFront N) (hne : γL.speed ≠ γR.speed) :
    γL.pos (interactTime γL γR) = interactPos γL γR ∧
      γR.pos (interactTime γL γR) = interactPos γL γR := by
  have hsub : γL.speed - γR.speed ≠ 0 := sub_ne_zero.mpr hne
  constructor <;>
    (rw [WaveFront.pos_apply, interactTime_def, interactPos_def]; field_simp [hsub]; ring)

/-- Strict spatial ordering $x_L^p(t) < x_R^p(t) \iff t < t^!$ when $s_L > s_R$. -/
theorem pos_lt_iff_lt_interactTime (γL γR : WaveFront N) (hspd : γR.speed < γL.speed) (t : ℝ) :
    γL.pos t < γR.pos t ↔ t < interactTime γL γR := by
  have hpos : 0 < γL.speed - γR.speed := sub_pos.mpr hspd
  rw [WaveFront.pos_apply, WaveFront.pos_apply, interactTime_def, lt_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Self-collapse time $t^! = t_0 - w(t_0) / \dot{w}$ of a simple compression. -/
noncomputable def selfCollapseTime (γ : WaveFront N) : ℝ :=
  γ.widthRefTime - γ.width / γ.widthRate

theorem selfCollapseTime_def (γ : WaveFront N) :
    selfCollapseTime γ = γ.widthRefTime - γ.width / γ.widthRate := by rfl

/-- A compression with positive width $w(t_0) > 0$ and negative expansion rate $\dot{w} < 0$
collapses strictly after $t_0$. -/
theorem selfCollapseTime_gt (γ : WaveFront N) (hw : 0 < γ.width) (hwr : γ.widthRate < 0) :
    γ.widthRefTime < selfCollapseTime γ := by
  rw [selfCollapseTime_def]
  linarith [div_neg_of_pos_of_neg hw hwr]

/-- Virtual width vanishes at `selfCollapseTime` whenever $\dot{w} \ne 0$. -/
theorem widthAt_selfCollapseTime_eq_zero (γ : WaveFront N) (hwr : γ.widthRate ≠ 0) :
    γ.widthAt (selfCollapseTime γ) = 0 := by
  rw [WaveFront.widthAt_apply, selfCollapseTime_def]; field_simp [hwr]; ring

/-- Predicate flagging a positive-width genuinely nonlinear compression whose strength lies outside
$[-\varepsilon^{e_c}, -\varepsilon^{e_w}]$. -/
def NeedsAcceleratedCollapse (L : ConservationLaw N) (εc εw : ℝ) (w ζ : Fin N → ℝ)
    (k : Fin N) : Prop :=
  0 < w k ∧ L.IsGenuinelyNonlinear k ∧ (ζ k < -εc ∨ (-εw < ζ k ∧ ζ k < 0))

theorem needsAcceleratedCollapse_def (L : ConservationLaw N) (εc εw : ℝ) (w ζ : Fin N → ℝ)
    (k : Fin N) :
    NeedsAcceleratedCollapse L εc εw w ζ k ↔
      0 < w k ∧ L.IsGenuinelyNonlinear k ∧ (ζ k < -εc ∨ (-εw < ζ k ∧ ζ k < 0)) := Iff.rfl

/-- Single monotone width-zeroing step for accelerated collapse. -/
noncomputable def accelerateCollapseStep (L : ConservationLaw N) (εc εw : ℝ)
    (solve : (Fin N → ℝ) → Fin N → ℝ) (w : Fin N → ℝ) : Fin N → ℝ := by
  classical
  exact if h : ∃ k : Fin N, NeedsAcceleratedCollapse L εc εw w (solve w) k then
    Function.update w h.choose 0
  else w

/-- Bounded iteration of `accelerateCollapseStep` for `fuel` steps. -/
noncomputable def accelerateCollapseLoop (L : ConservationLaw N) (εc εw : ℝ)
    (solve : (Fin N → ℝ) → Fin N → ℝ) : ℕ → (Fin N → ℝ) → Fin N → ℝ
  | 0, w => w
  | fuel + 1, w =>
      accelerateCollapseLoop L εc εw solve fuel (accelerateCollapseStep L εc εw solve w)

/-- **Termination of monotone accelerated collapse**: starting from any admissible widths `w₀`,
after `fuel ≥ #{k | 0 < w₀ k}` steps (in particular `fuel = N`, or `fuel = N - 1` when at least one
initial width vanishes), `accelerateCollapseLoop` produces admissible widths `w'` obtained solely
by zeroing entries of `w₀` such that every remaining positive-width GNL compression lies in
$[-\varepsilon^{e_c}, -\varepsilon^{e_w}]$. -/
theorem accelerateCollapseLoop_terminates (L : ConservationLaw N) (εc εw : ℝ)
    (solve : (Fin N → ℝ) → Fin N → ℝ) {w₀ : Fin N → ℝ} (hadm : IsAdmissibleGRPWidths L w₀)
    {fuel : ℕ} (hfuel : (Finset.univ.filter fun k : Fin N ↦ 0 < w₀ k).card ≤ fuel) :
    let w' := accelerateCollapseLoop L εc εw solve fuel w₀
    (∀ k : Fin N, w' k = 0 ∨ w' k = w₀ k) ∧
    IsAdmissibleGRPWidths L w' ∧
    (∀ k : Fin N, ¬ NeedsAcceleratedCollapse L εc εw w' (solve w') k) := by
  classical
  induction fuel generalizing w₀ with
  | zero =>
    have hempty : (Finset.univ.filter fun k : Fin N ↦ 0 < w₀ k) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    refine ⟨fun _ ↦ Or.inr rfl, hadm, fun k hk ↦ ?_⟩
    have hmem : k ∈ Finset.univ.filter fun j : Fin N ↦ 0 < w₀ j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.1⟩
    rw [hempty] at hmem; exact Finset.notMem_empty k hmem
  | succ fuel ih =>
    dsimp only [accelerateCollapseLoop]
    by_cases hex : ∃ k : Fin N, NeedsAcceleratedCollapse L εc εw w₀ (solve w₀) k
    · have hstep : accelerateCollapseStep L εc εw solve w₀ = Function.update w₀ hex.choose 0 := by
        simp [accelerateCollapseStep, hex]
      let w₁ := Function.update w₀ hex.choose 0
      have hadm₁ : IsAdmissibleGRPWidths L w₁ := by
        refine ⟨fun k ↦ ?_, fun k hld ↦ ?_⟩
        · by_cases h : k = hex.choose
          · simp [w₁, h]
          · simp [w₁, h, hadm.1 k]
        · by_cases h : k = hex.choose
          · simp [w₁, h]
          · simp [w₁, h, hadm.2 k hld]
      have hcard : (Finset.univ.filter fun k : Fin N ↦ 0 < w₁ k).card <
          (Finset.univ.filter fun k : Fin N ↦ 0 < w₀ k).card := by
        refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          by_cases h : k = hex.choose
          · subst h; simp [w₁] at hk
          · simpa [w₁, h] using hk
        · have hm0 : hex.choose ∈ Finset.univ.filter fun k : Fin N ↦ 0 < w₀ k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec.1⟩
          have hm1 := Finset.mem_filter.mp (hsub hm0)
          simp [w₁] at hm1
      have hrec := ih hadm₁ (Nat.le_of_lt_succ (hcard.trans_le hfuel))
      rw [hstep]
      refine ⟨fun k ↦ ?_, hrec.2.1, hrec.2.2⟩
      rcases hrec.1 k with h0 | h1
      · exact Or.inl h0
      · by_cases h : k = hex.choose
        · exact Or.inl (h1.trans (by simp [w₁, h]))
        · exact Or.inr (h1.trans (by simp [w₁, h]))
    · have hstep : accelerateCollapseStep L εc εw solve w₀ = w₀ := by
        simp [accelerateCollapseStep, hex]
      have hfix : ∀ n : ℕ, accelerateCollapseLoop L εc εw solve n w₀ = w₀ := fun n ↦ by
        induction n with
        | zero => rfl
        | succ m ihm => dsimp only [accelerateCollapseLoop]; rw [hstep, ihm]
      rw [hstep, hfix fuel]
      exact ⟨fun _ ↦ Or.inr rfl, hadm, fun k hk ↦ hex ⟨k, hk⟩⟩

/-- Discontinuous virtual-width reduction of `γ` at time `tInt` by factor `ρ`, preserving the
trajectory `γ.pos t` and speed `γ.speed` while scaling $t^! - t^c$ by $\rho$. -/
def WaveFront.reduceWidthAt (γ : WaveFront N) (tInt ρ : ℝ) : WaveFront N :=
  { γ with
    width := ρ * γ.widthAt tInt
    widthRefTime := tInt
    centerTime := tInt - ρ * (tInt - γ.centerTime)
    centerPos := γ.pos tInt - ρ * γ.speed * (tInt - γ.centerTime) }

@[simp] theorem WaveFront.reduceWidthAt_strength (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).strength = γ.strength := by rfl

@[simp] theorem WaveFront.reduceWidthAt_family (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).family = γ.family := by rfl

@[simp] theorem WaveFront.reduceWidthAt_leftLevel (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).leftLevel = γ.leftLevel := by rfl

@[simp] theorem WaveFront.reduceWidthAt_rightLevel (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).rightLevel = γ.rightLevel := by rfl

@[simp] theorem WaveFront.reduceWidthAt_speed (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).speed = γ.speed := by rfl

@[simp] theorem WaveFront.reduceWidthAt_width (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).width = ρ * γ.widthAt tInt := by rfl

@[simp] theorem WaveFront.reduceWidthAt_widthRefTime (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).widthRefTime = tInt := by rfl

@[simp] theorem WaveFront.reduceWidthAt_centerTime (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).centerTime = tInt - ρ * (tInt - γ.centerTime) := by rfl

@[simp] theorem WaveFront.reduceWidthAt_centerPos (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).centerPos = γ.pos tInt - ρ * γ.speed * (tInt - γ.centerTime) := by
  rfl

@[simp] theorem WaveFront.reduceWidthAt_widthRate (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).widthRate = γ.widthRate := by rfl

@[simp] theorem WaveFront.reduceWidthAt_nextInteractTime (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).nextInteractTime = γ.nextInteractTime := by rfl

@[simp] theorem WaveFront.reduceWidthAt_precond (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).precond = γ.precond := by rfl

/-- `WaveFront.reduceWidthAt` leaves the wave trajectory $x^p(t)$ unchanged for all $t$. -/
theorem WaveFront.reduceWidthAt_pos (γ : WaveFront N) (tInt ρ t : ℝ) :
    (γ.reduceWidthAt tInt ρ).pos t = γ.pos t := by
  simp only [reduceWidthAt_centerPos, reduceWidthAt_speed, reduceWidthAt_centerTime, pos_apply]
  ring

/-- `WaveFront.reduceWidthAt` scales the virtual width at $t^!$ by $\rho$. -/
theorem WaveFront.reduceWidthAt_widthAt (γ : WaveFront N) (tInt ρ : ℝ) :
    (γ.reduceWidthAt tInt ρ).widthAt tInt = ρ * γ.widthAt tInt := by
  simp only [widthAt_apply, reduceWidthAt_width, reduceWidthAt_widthRate,
    reduceWidthAt_widthRefTime, sub_self, mul_zero, add_zero]

/-- **Right-neighbor overlap avoidance**: for an adjacent right simple wave $\gamma$ with
$x^{e-}(t^!-) < x^p(t^!)$, reducing its width at $t^!$ by factor $\rho$ moves its left virtual edge
strictly right of $x^!$ iff $\rho < (x^p(t^!) - x^!) / (x^p(t^!) - x^{e-}(t^!-))$, and when
$x^{e-}(t^!-) \le x^! < x^p(t^!)$ this threshold lies in $(0, 1]$. -/
theorem avoidOverlap_rightNeighbor (L : ConservationLaw N) (γ : WaveFront N) (xInt tInt ρ : ℝ)
    (hgap : γ.leftEdge L tInt < γ.pos tInt) :
    (xInt < (γ.reduceWidthAt tInt ρ).leftEdge L tInt ↔
      ρ < (γ.pos tInt - xInt) / (γ.pos tInt - γ.leftEdge L tInt)) ∧
    (γ.leftEdge L tInt ≤ xInt → xInt < γ.pos tInt →
      0 < (γ.pos tInt - xInt) / (γ.pos tInt - γ.leftEdge L tInt) ∧
        (γ.pos tInt - xInt) / (γ.pos tInt - γ.leftEdge L tInt) ≤ 1) := by
  have hden : 0 < γ.pos tInt - γ.leftEdge L tInt := sub_pos.mpr hgap
  have hedge : γ.pos tInt - (γ.reduceWidthAt tInt ρ).leftEdge L tInt =
      ρ * (γ.pos tInt - γ.leftEdge L tInt) := by
    simp only [WaveFront.leftEdge_apply, WaveFront.reduceWidthAt_centerPos,
      WaveFront.reduceWidthAt_family, WaveFront.reduceWidthAt_leftLevel,
      WaveFront.reduceWidthAt_centerTime, WaveFront.pos_apply]
    ring
  refine ⟨?_, fun h1 h2 ↦
    ⟨div_pos (sub_pos.mpr h2) hden, (div_le_one hden).mpr (by linarith)⟩⟩
  rw [lt_div_iff₀ hden, ← hedge]
  constructor <;> intro h <;> linarith

/-- **Left-neighbor overlap avoidance** (symmetric to `avoidOverlap_rightNeighbor`): for an adjacent
left simple wave $\gamma$ with $x^p(t^!) < x^{e+}(t^!-)$, reducing its width at $t^!$ by factor
$\rho$ moves its right virtual edge strictly left of $x^!$ iff
$\rho < (x^! - x^p(t^!)) / (x^{e+}(t^!-) - x^p(t^!))$. -/
theorem avoidOverlap_leftNeighbor (L : ConservationLaw N) (γ : WaveFront N) (xInt tInt ρ : ℝ)
    (hgap : γ.pos tInt < γ.rightEdge L tInt) :
    ((γ.reduceWidthAt tInt ρ).rightEdge L tInt < xInt ↔
      ρ < (xInt - γ.pos tInt) / (γ.rightEdge L tInt - γ.pos tInt)) ∧
    (γ.pos tInt < xInt → xInt ≤ γ.rightEdge L tInt →
      0 < (xInt - γ.pos tInt) / (γ.rightEdge L tInt - γ.pos tInt) ∧
        (xInt - γ.pos tInt) / (γ.rightEdge L tInt - γ.pos tInt) ≤ 1) := by
  have hden : 0 < γ.rightEdge L tInt - γ.pos tInt := sub_pos.mpr hgap
  have hedge : (γ.reduceWidthAt tInt ρ).rightEdge L tInt - γ.pos tInt =
      ρ * (γ.rightEdge L tInt - γ.pos tInt) := by
    simp only [WaveFront.rightEdge_apply, WaveFront.reduceWidthAt_centerPos,
      WaveFront.reduceWidthAt_family, WaveFront.reduceWidthAt_rightLevel,
      WaveFront.reduceWidthAt_centerTime, WaveFront.pos_apply]
    ring
  refine ⟨?_, fun h1 h2 ↦
    ⟨div_pos (sub_pos.mpr h1) hden, (div_le_one hden).mpr (by linarith)⟩⟩
  rw [lt_div_iff₀ hden, ← hedge]
  constructor <;> intro h <;> linarith

/-- Persistence of non-overlap: two same-family simple waves sharing an intermediate state have
parallel adjacent edges, so ${x'}^{e+}(t^!) \le x^{e-}(t^!)$ persists for all $t \in \mathbb{R}$. -/
theorem noOverlap_persists_of_rightEdge_le_leftEdge (L : ConservationLaw N) (γ₁ γ₂ : WaveFront N)
    (hfam : γ₁.family = γ₂.family) (hmid : γ₁.rightLevel = γ₂.leftLevel) {tInt : ℝ}
    (hle : γ₁.rightEdge L tInt ≤ γ₂.leftEdge L tInt) (t : ℝ) :
    γ₁.rightEdge L t ≤ γ₂.leftEdge L t := by
  have h1 : γ₁.rightEdge L t =
      γ₁.rightEdge L tInt + L.eigenval γ₁.family γ₁.rightLevel * (t - tInt) := by
    simp only [WaveFront.rightEdge_apply]; ring
  have h2 : γ₂.leftEdge L t =
      γ₂.leftEdge L tInt + L.eigenval γ₂.family γ₂.leftLevel * (t - tInt) := by
    simp only [WaveFront.leftEdge_apply]; ring
  rw [h1, h2, hfam, hmid]; linarith

end InteractionsAndOverlaps

end Papers.arxiv_2411_09086
