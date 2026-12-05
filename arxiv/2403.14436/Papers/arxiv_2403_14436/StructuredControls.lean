module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ales Wodecki, Jakub Marecek, Vyacheslav
   Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura, "Spectral Methods for Quantum
   Optimal Control: Artificial Boundary Conditions", arXiv:2403.14436 (v1),
   https://arxiv.org/abs/2403.14436v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2403_14436.MildSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Driven Harmonic Oscillator Corrections, Structured Control Sets, and Extensions

Formalization of the second part of Section 2.1 and Section 2.2 of
`main.tex` (`arXiv:2403.14436v1`) under standard Lean axioms,
covering the driven quantum harmonic oscillator potential, the exterior boundary-correction
counterexample and sharp repair, the structured control set $C_{\mathrm{spec}} \subseteq
L^2(\mathbb{R}_0^+)$ with affine convexity, concrete driven-harmonic-oscillator instantiation,
global Duhamel mild-solution existence and uniqueness for structured controls, problem-dependent
non-convexity counterexample, and the magnetic-field momentum operator extension.

## Main declarations

- `Papers.arxiv_2403_14436.drivenHarmonicPotential`,
  `Papers.arxiv_2403_14436.drivenHarmonicPotential_apply`,
  `Papers.arxiv_2403_14436.paperHarmonicCorrection`,
  `Papers.arxiv_2403_14436.paperHarmonicCorrection_not_exterior_constant`,
  `Papers.arxiv_2403_14436.repairedHarmonicCorrection`,
  `Papers.arxiv_2403_14436.repairedHarmonicCorrection_exterior_constant`,
  `Papers.arxiv_2403_14436.isExteriorConstantPotential_repairedHarmonic`
- `Papers.arxiv_2403_14436.toPotentialTrajectory`,
  `Papers.arxiv_2403_14436.toPotentialTrajectory_injective`,
  `Papers.arxiv_2403_14436.structuredControlSet`,
  `Papers.arxiv_2403_14436.mem_structuredControlSet_iff`,
  `Papers.arxiv_2403_14436.convex_structuredControlSet_of_affine`,
  `Papers.arxiv_2403_14436.canonicalStructuredPotential`,
  `Papers.arxiv_2403_14436.convex_canonicalStructuredControlSet`,
  `Papers.arxiv_2403_14436.clampedPositionLInf`,
  `Papers.arxiv_2403_14436.drivenHarmonicStructuredPotential`,
  `Papers.arxiv_2403_14436.convex_drivenHarmonicStructuredControlSet`,
  `Papers.arxiv_2403_14436.exists_ne_zero_mem_drivenHarmonicStructuredControlSet`,
  `Papers.arxiv_2403_14436.existsUnique_mildSchrodingerSol_of_mem_structuredControlSet`,
  `Papers.arxiv_2403_14436.not_convex_structuredControlSet_witness`
- `Papers.arxiv_2403_14436.magneticMomentumOp`,
  `Papers.arxiv_2403_14436.magneticMomentumOp_def`,
  `Papers.arxiv_2403_14436.magneticMomentumOp_zero_field`,
  `Papers.arxiv_2403_14436.magneticMomentumOp_const_mul`,
  `Papers.arxiv_2403_14436.magneticMomentumOp_add`

## Source correspondence

- `main.tex` (`arXiv:2403.14436v1`), Section 2.1:
  - `\label{driven_harmonic_oscilator_potential}`: `drivenHarmonicPotential`,
    `drivenHarmonicPotential_apply`.
  - `\label{correction_term}`: `paperHarmonicCorrection`,
    `paperHarmonicCorrection_not_exterior_constant`, `repairedHarmonicCorrection`,
    `repairedHarmonicCorrection_exterior_constant`,
    `isExteriorConstantPotential_repairedHarmonic`.
  - `\label{control_2}`: `toPotentialTrajectory`, `structuredControlSet`,
    `mem_structuredControlSet_iff`, `convex_structuredControlSet_of_affine`,
    `canonicalStructuredPotential`, `convex_canonicalStructuredControlSet`,
    `drivenHarmonicStructuredPotential`, `convex_drivenHarmonicStructuredControlSet`,
    `existsUnique_mildSchrodingerSol_of_mem_structuredControlSet`,
    `not_convex_structuredControlSet_witness`.
- `main.tex` (`arXiv:2403.14436v1`), Section 2.2:
  - `\label{sec_extensions}`: `magneticMomentumOp`, `magneticMomentumOp_def`,
    `magneticMomentumOp_zero_field`, `magneticMomentumOp_const_mul`, `magneticMomentumOp_add`.

## Formalization Notes

- In `main.tex` (`arXiv:2403.14436v1`), Section 2.1,
  `\label{correction_term}` specifies the exterior drive correction
  $R(x, t) = \frac{1}{x(t)} \left[ x_{r,l} + \frac{\omega^2(t) x^2(t)}{2m} J(t) \right]$ on
  $(-\infty, x_l)$ and $(x_r, +\infty)$. Substituting $q(x, t) = x$ and
  $\widetilde{J}(x, t) = J(t) + R(x, t)$ into `\label{driven_harmonic_oscilator_potential}`
  yields $V(x, t) = \frac{\omega^2(t) x^2}{2m}(1 - J(t)) - J(t) x - x_{r,l}$, which fails to be
  spatially constant on $(x_r, +\infty)$ and $(-\infty, x_l)$ (disproved explicitly for
  $(x_l, x_r, m, \omega, J) = (-1, 1, 1, 1, 0)$ in
  `paperHarmonicCorrection_not_exterior_constant`). Setting
  $R(x, t) = \frac{1}{x} \left(\frac{\omega^2(t) x^2}{2m} - V_{r,l}(t)\right) - J(t)$ on
  $(x_r, +\infty)$ and $(-\infty, x_l)$ restores $V(x, t) = V_{r,l}(t)$ on the exterior rays
  whenever $m > 0$ and $x_l \le 0 \le x_r$ (`repairedHarmonicCorrection_exterior_constant`).
-/

public section

namespace Papers.arxiv_2403_14436

open Filter MeasureTheory Set Topology

/-! ### 1. Driven Harmonic Oscillator Potential and Boundary Correction -/

/-- Potential of the driven quantum harmonic oscillator:
$V(x, t) = \frac{\omega^2(t) q^2(x, t)}{2m} - \widetilde{J}(x, t) q(x, t)$. -/
noncomputable def drivenHarmonicPotential
    (ω : ℝ → ℝ) (q J_tilde : ℝ → ℝ → ℝ) (m x t : ℝ) : ℝ :=
  ω t ^ 2 * q x t ^ 2 / (2 * m) - J_tilde x t * q x t

/-- Function-level unfolding of `drivenHarmonicPotential`. -/
theorem drivenHarmonicPotential_def (ω : ℝ → ℝ) (q J_tilde : ℝ → ℝ → ℝ) (m : ℝ) :
    drivenHarmonicPotential ω q J_tilde m =
      fun x t ↦ ω t ^ 2 * q x t ^ 2 / (2 * m) - J_tilde x t * q x t := by
  rfl

/-- Pointwise evaluation of `drivenHarmonicPotential`. -/
@[simp, grind =]
theorem drivenHarmonicPotential_apply
    (ω : ℝ → ℝ) (q J_tilde : ℝ → ℝ → ℝ) (m x t : ℝ) :
    drivenHarmonicPotential ω q J_tilde m x t =
      ω t ^ 2 * q x t ^ 2 / (2 * m) - J_tilde x t * q x t := by
  rfl

/-- Exterior drive correction term $R(x, t)$ as written in `arXiv:2403.14436v1` Section 2.1:
$\frac{1}{x} \left[ x_{r,l} + \frac{\omega^2(t) x^2}{2m} J(t) \right]$ on $(x_r, +\infty)$ and
$(-\infty, x_l)$, and $0$ on $[x_l, x_r]$. -/
noncomputable def paperHarmonicCorrection
    (ω J : ℝ → ℝ) (m x_l x_r x t : ℝ) : ℝ :=
  if x_r < x then
    (1 / x) * (x_r + ω t ^ 2 * x ^ 2 / (2 * m) * J t)
  else if x < x_l then
    (1 / x) * (x_l + ω t ^ 2 * x ^ 2 / (2 * m) * J t)
  else
    0

/-- Pointwise evaluation of `paperHarmonicCorrection`. -/
@[simp, grind =]
theorem paperHarmonicCorrection_apply
    (ω J : ℝ → ℝ) (m x_l x_r x t : ℝ) :
    paperHarmonicCorrection ω J m x_l x_r x t =
      if x_r < x then
        (1 / x) * (x_r + ω t ^ 2 * x ^ 2 / (2 * m) * J t)
      else if x < x_l then
        (1 / x) * (x_l + ω t ^ 2 * x ^ 2 / (2 * m) * J t)
      else
        0 := by
  rfl

/-- Counterexample showing that `paperHarmonicCorrection` does not yield a spatially constant
potential on $(1, +\infty)$ for $(x_l, x_r, m, \omega, J) = (-1, 1, 1, 1, 0)$ (taking values $1$ at
$x = 2$ and $7/2$ at $x = 3$), and hence violates `IsExteriorConstantPotential`. -/
theorem paperHarmonicCorrection_not_exterior_constant :
    let ω : ℝ → ℝ := fun _ ↦ 1
    let J : ℝ → ℝ := fun _ ↦ 0
    let V : ℝ → ℝ → ℝ := fun x t ↦
      drivenHarmonicPotential ω (fun y _ ↦ y)
        (fun y s ↦ J s + paperHarmonicCorrection ω J 1 (-1) 1 y s) 1 x t
    (2 : ℝ) ∈ Set.Ioi (1 : ℝ) ∧ (3 : ℝ) ∈ Set.Ioi (1 : ℝ) ∧
      V 2 0 ≠ V 3 0 ∧ ¬ IsExteriorConstantPotential V (-1) 1 := by
  intro ω J V
  have h2_mem : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  have h3_mem : (3 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  have hV2 : V 2 0 = 1 := by
    dsimp [V, ω, J]
    rw [drivenHarmonicPotential_apply, paperHarmonicCorrection_apply]
    norm_num
  have hV3 : V 3 0 = 7 / 2 := by
    dsimp [V, ω, J]
    rw [drivenHarmonicPotential_apply, paperHarmonicCorrection_apply]
    norm_num
  have hne : V 2 0 ≠ V 3 0 := by
    rw [hV2, hV3]
    norm_num
  refine ⟨h2_mem, h3_mem, hne, ?_⟩
  intro hext
  rw [isExteriorConstantPotential_iff] at hext
  obtain ⟨_, ⟨c_r, hc_r⟩⟩ := hext 0 le_rfl
  exact hne ((hc_r 2 h2_mem).trans (hc_r 3 h3_mem).symm)

/-- Repaired exterior drive correction term $R(x, t)$ producing prescribed exterior potentials
$V_l(t)$ on $(-\infty, x_l)$ and $V_r(t)$ on $(x_r, +\infty)$:
$R(x, t) = \frac{1}{x} \left(\frac{\omega^2(t) x^2}{2m} - V_{r,l}(t)\right) - J(t)$. -/
noncomputable def repairedHarmonicCorrection
    (ω J V_l V_r : ℝ → ℝ) (m x_l x_r x t : ℝ) : ℝ :=
  if x_r < x then
    (1 / x) * (ω t ^ 2 * x ^ 2 / (2 * m) - V_r t) - J t
  else if x < x_l then
    (1 / x) * (ω t ^ 2 * x ^ 2 / (2 * m) - V_l t) - J t
  else
    0

/-- Pointwise evaluation of `repairedHarmonicCorrection`. -/
@[simp, grind =]
theorem repairedHarmonicCorrection_apply
    (ω J V_l V_r : ℝ → ℝ) (m x_l x_r x t : ℝ) :
    repairedHarmonicCorrection ω J V_l V_r m x_l x_r x t =
      if x_r < x then
        (1 / x) * (ω t ^ 2 * x ^ 2 / (2 * m) - V_r t) - J t
      else if x < x_l then
        (1 / x) * (ω t ^ 2 * x ^ 2 / (2 * m) - V_l t) - J t
      else
        0 := by
  rfl

/-- When $m > 0$ and $x_l \le 0 \le x_r$, substituting `repairedHarmonicCorrection` into
`drivenHarmonicPotential` with $q(x, t) = x$ yields $V_r(t)$ for all $x > x_r$ and $V_l(t)$ for
all $x < x_l$. -/
theorem repairedHarmonicCorrection_exterior_constant
    {ω J V_l V_r : ℝ → ℝ} {m x_l x_r : ℝ}
    (hm : 0 < m) (hxl : x_l ≤ 0) (hxr : 0 ≤ x_r) (t : ℝ) :
    (∀ x : ℝ, x_r < x →
      drivenHarmonicPotential ω (fun y _ ↦ y)
        (fun y s ↦ J s + repairedHarmonicCorrection ω J V_l V_r m x_l x_r y s)
        m x t = V_r t) ∧
    (∀ x : ℝ, x < x_l →
      drivenHarmonicPotential ω (fun y _ ↦ y)
        (fun y s ↦ J s + repairedHarmonicCorrection ω J V_l V_r m x_l x_r y s)
        m x t = V_l t) := by
  have hm2 : (2 * m : ℝ) ≠ 0 := by positivity
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_ne : x ≠ 0 := (lt_of_le_of_lt hxr hx).ne'
    simp only [drivenHarmonicPotential_apply, repairedHarmonicCorrection_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    apply mul_left_cancel₀ hm2
    field_simp [hx_ne, hm2]
    ring
  · have hx_ne : x ≠ 0 := (lt_of_lt_of_le hx hxl).ne
    have hnot : ¬ (x_r < x) := not_lt.mpr (le_trans (le_trans hx.le hxl) hxr)
    simp only [drivenHarmonicPotential_apply, repairedHarmonicCorrection_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    apply mul_left_cancel₀ hm2
    field_simp [hx_ne, hm2]
    ring

/-- The driven harmonic oscillator potential with `repairedHarmonicCorrection` satisfies
`IsExteriorConstantPotential` whenever $m > 0$ and $x_l \le 0 \le x_r$. -/
theorem isExteriorConstantPotential_repairedHarmonic
    {ω J V_l V_r : ℝ → ℝ} {m x_l x_r : ℝ}
    (hm : 0 < m) (hxl : x_l ≤ 0) (hxr : 0 ≤ x_r) :
    IsExteriorConstantPotential
      (fun x t ↦ drivenHarmonicPotential ω (fun y _ ↦ y)
        (fun y s ↦ J s + repairedHarmonicCorrection ω J V_l V_r m x_l x_r y s)
        m x t)
      x_l x_r := by
  rw [isExteriorConstantPotential_iff]
  intro t _
  obtain ⟨hr, hl⟩ := repairedHarmonicCorrection_exterior_constant hm hxl hxr t
  exact ⟨⟨V_l t, hl⟩, ⟨V_r t, hr⟩⟩

/-! ### 2. Structured Control Sets, Driven Harmonic Synthesis, and Mild Solutions -/

/-- Embeds a continuous trajectory $W \in C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ into
`PotentialTrajectorySpace`. -/
noncomputable def toPotentialTrajectory (W : ControlPotentialSpace) : PotentialTrajectorySpace :=
  MeasureTheory.AEEqFun.mk
    (fun t : ℝ ↦ if ht : 0 ≤ t then W ⟨t, ht⟩ else 0)
    ((by
      rw [continuousOn_iff_continuous_domRestrict]
      convert W.continuous using 1
      funext t
      dsimp [Set.domRestrict]
      split_ifs
      · rfl
      · exact absurd t.2 ‹_› :
      ContinuousOn (fun t : ℝ ↦ if ht : 0 ≤ t then W ⟨t, ht⟩ else 0)
        (Set.Ici (0 : ℝ))).aestronglyMeasurable measurableSet_Ici)

/-- Almost-everywhere evaluation of `toPotentialTrajectory` on $[0, \infty)$. -/
theorem coeFn_toPotentialTrajectory (W : ControlPotentialSpace) :
    (toPotentialTrajectory W : ℝ → SpatialLInfSpace) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))]
      fun t : ℝ ↦ if ht : 0 ≤ t then W ⟨t, ht⟩ else 0 := by
  exact MeasureTheory.AEEqFun.coeFn_mk _ _

private lemma dite_nonneg_eq {α : Type*} [Zero α] (f : Set.Ici (0 : ℝ) → α) {t : ℝ}
    (ht : 0 ≤ t) : (if h : 0 ≤ t then f ⟨t, h⟩ else 0) = f ⟨t, ht⟩ := by
  split_ifs
  rfl

private lemma toPotentialTrajectory_add (W₁ W₂ : ControlPotentialSpace) :
    toPotentialTrajectory (W₁ + W₂) = toPotentialTrajectory W₁ + toPotentialTrajectory W₂ := by
  apply MeasureTheory.AEEqFun.ext
  have h0 := coeFn_toPotentialTrajectory (W₁ + W₂)
  have h1 := coeFn_toPotentialTrajectory W₁
  have h2 := coeFn_toPotentialTrajectory W₂
  have hadd := MeasureTheory.AEEqFun.coeFn_add
    (toPotentialTrajectory W₁) (toPotentialTrajectory W₂)
  filter_upwards [h0, h1, h2, hadd] with t ht0 ht1 ht2 htadd
  rw [ht0, htadd, Pi.add_apply, ht1, ht2]
  split_ifs <;> simp

private lemma toPotentialTrajectory_smul (a : ℝ) (W : ControlPotentialSpace) :
    toPotentialTrajectory (a • W) = a • toPotentialTrajectory W := by
  apply MeasureTheory.AEEqFun.ext
  have h0 := coeFn_toPotentialTrajectory (a • W)
  have h1 := coeFn_toPotentialTrajectory W
  have hsmul := MeasureTheory.AEEqFun.coeFn_smul a (toPotentialTrajectory W)
  filter_upwards [h0, h1, hsmul] with t ht0 ht1 htsmul
  rw [ht0, htsmul, Pi.smul_apply, ht1]
  split_ifs <;> simp

private lemma exists_mem_Ioo_of_ae {μ : MeasureTheory.Measure ℝ} {a b : ℝ}
    (hpos : 0 < μ (Set.Ioo a b)) {p : ℝ → Prop} (hp : ∀ᵐ t ∂μ, p t) :
    ∃ t ∈ Set.Ioo a b, p t := by
  have hne : μ.restrict (Set.Ioo a b) ≠ 0 := by
    intro h
    have h0 : μ (Set.Ioo a b) = 0 := by
      simpa [h] using (MeasureTheory.Measure.restrict_apply_self μ (Set.Ioo a b)).symm
    exact hpos.ne' h0
  have hmem := MeasureTheory.ae_restrict_mem
    (μ := μ) (measurableSet_Ioo : MeasurableSet (Set.Ioo a b))
  obtain ⟨t, ht_mem, hpt⟩ :=
    @Filter.Eventually.exists ℝ _ (MeasureTheory.ae (μ.restrict (Set.Ioo a b)))
      (MeasureTheory.ae_neBot.2 hne) (hmem.and (MeasureTheory.ae_restrict_of_ae hp))
  exact ⟨t, ht_mem, hpt⟩

private lemma eq_of_forall_dist_lt {α : Type*} [MetricSpace α] {x y : α}
    (h : ∀ ε > 0, dist x y < ε) : x = y := by
  rw [← dist_eq_zero]
  by_contra hne
  exact (h (dist x y) (lt_of_le_of_ne dist_nonneg (Ne.symm hne))).false

/-- Continuous potential trajectories are uniquely determined by their `PotentialTrajectorySpace`
equivalence classes. -/
theorem toPotentialTrajectory_injective : Function.Injective toPotentialTrajectory := by
  intro W₁ W₂ hW
  apply ContinuousMap.ext
  intro t₀
  refine eq_of_forall_dist_lt fun ε hε ↦ ?_
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))
  have hae : ∀ᵐ t ∂μ₀, (if ht : 0 ≤ t then W₁ ⟨t, ht⟩ else 0) =
      (if ht : 0 ≤ t then W₂ ⟨t, ht⟩ else 0) := by
    filter_upwards [coeFn_toPotentialTrajectory W₁, coeFn_toPotentialTrajectory W₂,
      MeasureTheory.AEEqFun.ext_iff.1 hW] with t h1 h2 heq
    rw [← h1, heq, h2]
  obtain ⟨δ₁, hδ₁, hW₁_ball⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (W₁.continuous.continuousAt (x := t₀)).tendsto (ε / 2) (half_pos hε))
  obtain ⟨δ₂, hδ₂, hW₂_ball⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (W₂.continuous.continuousAt (x := t₀)).tendsto (ε / 2) (half_pos hε))
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hmeas_pos : 0 < μ₀ (Set.Ioo t₀.1 (t₀.1 + δ)) := by
    have hsub : Set.Ioo t₀.1 (t₀.1 + δ) ⊆ Set.Ici (0 : ℝ) :=
      fun _ ht ↦ le_trans (Set.mem_Ici.mp t₀.2) ht.1.le
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨t, ht_Ioo, ht_eq⟩ := exists_mem_Ioo_of_ae hmeas_pos hae
  have ht₀ : 0 ≤ t := le_trans (Set.mem_Ici.mp t₀.2) ht_Ioo.1.le
  have ht_val : W₁ ⟨t, ht₀⟩ = W₂ ⟨t, ht₀⟩ := by
    rwa [dite_nonneg_eq W₁ ht₀, dite_nonneg_eq W₂ ht₀] at ht_eq
  have hd_sub : dist (⟨t, ht₀⟩ : Set.Ici (0 : ℝ)) t₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_Ioo.1)]
    linarith [ht_Ioo.2]
  have hd1 : dist (W₁ t₀) (W₁ ⟨t, ht₀⟩) < ε / 2 :=
    dist_comm (W₁ ⟨t, ht₀⟩) (W₁ t₀) ▸ hW₁_ball (hd_sub.trans_le (min_le_left _ _))
  have hd2 : dist (W₂ ⟨t, ht₀⟩) (W₂ t₀) < ε / 2 :=
    hW₂_ball (hd_sub.trans_le (min_le_right _ _))
  rw [ht_val] at hd1
  simpa [add_halves] using (dist_triangle _ _ _).trans_lt (add_lt_add hd1 hd2)

/-- Structured control set $C_{\mathrm{spec}} \subseteq L^2(\mathbb{R}_0^+)$ associated with a
potential synthesis map
$V : L^2(\mathbb{R}_0^+) \times L^\infty(\mathbb{R}_0^+, L^\infty(\mathbb{R})) \to
L^0_{\mathrm{ae}}(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$:
those controls $J \in L^2(\mathbb{R}_0^+)$ for which there exists a bounded correction $R$ making
$V(J, R)$ belong to $C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$. -/
def structuredControlSet
    (V : ControlTimeL2Space × CorrectionFieldSpace → PotentialTrajectorySpace) :
    Set ControlTimeL2Space :=
  {J | ∃ R : CorrectionFieldSpace, ∃ W : ControlPotentialSpace,
    toPotentialTrajectory W = V (J, R)}

/-- Set-builder unfolding of `structuredControlSet`. -/
theorem structuredControlSet_def
    (V : ControlTimeL2Space × CorrectionFieldSpace → PotentialTrajectorySpace) :
    structuredControlSet V =
      {J | ∃ R : CorrectionFieldSpace, ∃ W : ControlPotentialSpace,
        toPotentialTrajectory W = V (J, R)} := by
  rfl

/-- Membership characterization for `structuredControlSet`. -/
@[simp, grind =]
theorem mem_structuredControlSet_iff
    (V : ControlTimeL2Space × CorrectionFieldSpace → PotentialTrajectorySpace)
    (J : ControlTimeL2Space) :
    J ∈ structuredControlSet V ↔
      ∃ R : CorrectionFieldSpace, ∃ W : ControlPotentialSpace,
        toPotentialTrajectory W = V (J, R) := by
  rfl

/-- Every structured control $J \in C_{\mathrm{spec}}(V)$ admits a witnessing continuous potential
trajectory $W \in C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ with a unique global Duhamel mild
solution in $C(\mathbb{R}_0^+, L^2(\mathbb{R}))$. -/
theorem existsUnique_mildSchrodingerSol_of_mem_structuredControlSet
    {V : ControlTimeL2Space × CorrectionFieldSpace → PotentialTrajectorySpace}
    {J : ControlTimeL2Space} (hJ : J ∈ structuredControlSet V)
    (ψ_ini : SpatialL2Space) :
    ∃ (R : CorrectionFieldSpace) (W : ControlPotentialSpace),
      toPotentialTrajectory W = V (J, R) ∧
      ∃! ψ : WaveTrajectorySpace, IsMildSchrodingerSol W ψ_ini ψ := by
  obtain ⟨R, W, hW⟩ := (mem_structuredControlSet_iff V J).1 hJ
  exact ⟨R, W, hW, existsUnique_mildSchrodingerSol W ψ_ini⟩

/-- Whenever the structured potential map $V(J, R)$ is affine in $(J, R)$, the structured control
set $C_{\mathrm{spec}}(V)$ is convex. -/
theorem convex_structuredControlSet_of_affine
    (V : ControlTimeL2Space × CorrectionFieldSpace →ᵃ[ℝ] PotentialTrajectorySpace) :
    Convex ℝ (structuredControlSet V) := by
  intro J₁ hJ₁ J₂ hJ₂ a b _ _ hab
  obtain ⟨R₁, W₁, hW₁⟩ := (mem_structuredControlSet_iff V J₁).1 hJ₁
  obtain ⟨R₂, W₂, hW₂⟩ := (mem_structuredControlSet_iff V J₂).1 hJ₂
  rw [mem_structuredControlSet_iff]
  refine ⟨a • R₁ + b • R₂, a • W₁ + b • W₂, ?_⟩
  rw [toPotentialTrajectory_add, toPotentialTrajectory_smul, toPotentialTrajectory_smul, hW₁, hW₂]
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  subst ha
  have hpair : (((1 - b) • J₁ + b • J₂, (1 - b) • R₁ + b • R₂) :
      ControlTimeL2Space × CorrectionFieldSpace) =
      AffineMap.lineMap (J₁, R₁) (J₂, R₂) b := by
    ext <;> simp [AffineMap.lineMap_apply_module, sub_smul, one_smul]
  rw [hpair, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]

private noncomputable def liftDriveLinear (L : ℝ →L[ℝ] SpatialLInfSpace) :
    ControlTimeL2Space × CorrectionFieldSpace →ₗ[ℝ] PotentialTrajectorySpace where
  toFun p :=
    MeasureTheory.AEEqFun.mk (fun t ↦ L ((p.1 : ℝ → ℝ) t))
      (L.continuous.comp_aestronglyMeasurable
        (MeasureTheory.Lp.aestronglyMeasurable p.1)) +
      (p.2 : PotentialTrajectorySpace)
  map_add' p q := by
    have hJ : MeasureTheory.AEEqFun.mk
        (fun t ↦ L (((p.1 + q.1 : ControlTimeL2Space) : ℝ → ℝ) t))
        (L.continuous.comp_aestronglyMeasurable
          (MeasureTheory.Lp.aestronglyMeasurable (p.1 + q.1))) =
        MeasureTheory.AEEqFun.mk (fun t ↦ L ((p.1 : ℝ → ℝ) t))
          (L.continuous.comp_aestronglyMeasurable
            (MeasureTheory.Lp.aestronglyMeasurable p.1)) +
        MeasureTheory.AEEqFun.mk (fun t ↦ L ((q.1 : ℝ → ℝ) t))
          (L.continuous.comp_aestronglyMeasurable
            (MeasureTheory.Lp.aestronglyMeasurable q.1)) := by
      apply MeasureTheory.AEEqFun.ext
      have hadd_lp := MeasureTheory.Lp.coeFn_add p.1 q.1
      have h0 := MeasureTheory.AEEqFun.coeFn_mk
        (fun t ↦ L (((p.1 + q.1 : ControlTimeL2Space) : ℝ → ℝ) t))
        (L.continuous.comp_aestronglyMeasurable
          (MeasureTheory.Lp.aestronglyMeasurable (p.1 + q.1)))
      have h1 := MeasureTheory.AEEqFun.coeFn_mk (fun t ↦ L ((p.1 : ℝ → ℝ) t))
        (L.continuous.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable p.1))
      have h2 := MeasureTheory.AEEqFun.coeFn_mk (fun t ↦ L ((q.1 : ℝ → ℝ) t))
        (L.continuous.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable q.1))
      have hadd_ae := MeasureTheory.AEEqFun.coeFn_add
        (MeasureTheory.AEEqFun.mk (fun t ↦ L ((p.1 : ℝ → ℝ) t))
          (L.continuous.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable p.1)))
        (MeasureTheory.AEEqFun.mk (fun t ↦ L ((q.1 : ℝ → ℝ) t))
          (L.continuous.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable q.1)))
      filter_upwards [hadd_lp, h0, h1, h2, hadd_ae] with t htlp ht0 ht1 ht2 htae
      rw [ht0, htae, Pi.add_apply, ht1, ht2, htlp, Pi.add_apply, map_add]
    have hR : (((p.2 + q.2 : CorrectionFieldSpace) : PotentialTrajectorySpace)) =
        (p.2 : PotentialTrajectorySpace) + (q.2 : PotentialTrajectorySpace) := rfl
    simp only [Prod.fst_add, Prod.snd_add, hJ, hR]
    abel
  map_smul' r p := by
    have hJ : MeasureTheory.AEEqFun.mk
        (fun t ↦ L (((r • p.1 : ControlTimeL2Space) : ℝ → ℝ) t))
        (L.continuous.comp_aestronglyMeasurable
          (MeasureTheory.Lp.aestronglyMeasurable (r • p.1))) =
        r • MeasureTheory.AEEqFun.mk (fun t ↦ L ((p.1 : ℝ → ℝ) t))
          (L.continuous.comp_aestronglyMeasurable
            (MeasureTheory.Lp.aestronglyMeasurable p.1)) := by
      apply MeasureTheory.AEEqFun.ext
      have hsmul_lp := MeasureTheory.Lp.coeFn_smul r p.1
      have h0 := MeasureTheory.AEEqFun.coeFn_mk
        (fun t ↦ L (((r • p.1 : ControlTimeL2Space) : ℝ → ℝ) t))
        (L.continuous.comp_aestronglyMeasurable
          (MeasureTheory.Lp.aestronglyMeasurable (r • p.1)))
      have h1 := MeasureTheory.AEEqFun.coeFn_mk (fun t ↦ L ((p.1 : ℝ → ℝ) t))
        (L.continuous.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable p.1))
      have hsmul_ae := MeasureTheory.AEEqFun.coeFn_smul r
        (MeasureTheory.AEEqFun.mk (fun t ↦ L ((p.1 : ℝ → ℝ) t))
          (L.continuous.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable p.1)))
      filter_upwards [hsmul_lp, h0, h1, hsmul_ae] with t htlp ht0 ht1 htae
      rw [ht0, htae, Pi.smul_apply, ht1, htlp, Pi.smul_apply, map_smul]
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, hJ, smul_add]
    rfl

/-- The canonical additive potential synthesis map $(J, R) \mapsto J + R$ sending
$(J, R) \in L^2(\mathbb{R}_0^+) \times L^\infty(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ to
`PotentialTrajectorySpace`. -/
noncomputable def canonicalStructuredPotential :
    ControlTimeL2Space × CorrectionFieldSpace →ᵃ[ℝ] PotentialTrajectorySpace :=
  (liftDriveLinear constSpaceLInfCLM).toAffineMap

/-- For the canonical additive synthesis map $V(J, R) = J + R$, the structured control set
$C_{\mathrm{spec}}$ is convex. -/
theorem convex_canonicalStructuredControlSet :
    Convex ℝ (structuredControlSet canonicalStructuredPotential) :=
  convex_structuredControlSet_of_affine canonicalStructuredPotential

private lemma memLp_clampedPosition (x_l x_r : ℝ) :
    MeasureTheory.MemLp (fun x : ℝ ↦ max x_l (min x_r x)) ⊤ MeasureTheory.volume := by
  have hcont : Continuous (fun x : ℝ ↦ max x_l (min x_r x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine MeasureTheory.memLp_top_of_bound hcont.aestronglyMeasurable (|x_l| + |x_r|)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le x_l, abs_nonneg x_r, le_max_left x_l (min x_r x)]
  · have hmin : min x_r x ≤ |x_l| + |x_r| :=
      (min_le_left x_r x).trans (by linarith [le_abs_self x_r, abs_nonneg x_l])
    exact max_le (by linarith [le_abs_self x_l, abs_nonneg x_r]) hmin

/-- Exterior-clamped position profile $x \mapsto \max(x_l, \min(x_r, x))$ in $L^\infty(\mathbb{R})$,
agreeing with $x$ on $[x_l, x_r]$ and constant on $(-\infty, x_l)$ and $(x_r, +\infty)$. -/
noncomputable def clampedPositionLInf (x_l x_r : ℝ) : SpatialLInfSpace :=
  (memLp_clampedPosition x_l x_r).toLp (fun x : ℝ ↦ max x_l (min x_r x))

/-- Almost-everywhere evaluation of `clampedPositionLInf`. -/
theorem coeFn_clampedPositionLInf (x_l x_r : ℝ) :
    (clampedPositionLInf x_l x_r : ℝ → ℝ) =ᵐ[MeasureTheory.volume]
      fun x : ℝ ↦ max x_l (min x_r x) := by
  exact MeasureTheory.MemLp.coeFn_toLp (memLp_clampedPosition x_l x_r)

/-- Concrete affine synthesis map for the exterior-corrected driven harmonic oscillator:
$(J, R) \mapsto V_{\mathrm{trap}} - J(t)\,q_{\mathrm{trunc}}(x) + R(x, t)$ in
`PotentialTrajectorySpace`, where $V_{\mathrm{trap}}$ is the exterior-clamped harmonic trap
background and $q_{\mathrm{trunc}} = \mathrm{clampedPositionLInf}(x_l, x_r)$. -/
noncomputable def drivenHarmonicStructuredPotential
    (x_l x_r : ℝ) (V_trap : PotentialTrajectorySpace) :
    ControlTimeL2Space × CorrectionFieldSpace →ᵃ[ℝ] PotentialTrajectorySpace where
  toFun p :=
    V_trap + liftDriveLinear
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (-clampedPositionLInf x_l x_r)) p
  linear :=
    liftDriveLinear ((ContinuousLinearMap.id ℝ ℝ).smulRight (-clampedPositionLInf x_l x_r))
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

/-- Convexity of the structured control set $C_{\mathrm{spec}}$ for the exterior-corrected driven
harmonic oscillator synthesis map `drivenHarmonicStructuredPotential`. -/
theorem convex_drivenHarmonicStructuredControlSet
    (x_l x_r : ℝ) (V_trap : PotentialTrajectorySpace) :
    Convex ℝ (structuredControlSet (drivenHarmonicStructuredPotential x_l x_r V_trap)) :=
  convex_structuredControlSet_of_affine (drivenHarmonicStructuredPotential x_l x_r V_trap)

private noncomputable def tentRamp (t : ℝ) : ℝ :=
  max 0 (1 - |2 * t - 1|)

private lemma continuous_tentRamp : Continuous tentRamp := by
  change Continuous (fun t : ℝ ↦ max 0 (1 - |2 * t - 1|))
  fun_prop

private lemma hasCompactSupport_tentRamp : HasCompactSupport tentRamp := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)) fun t ht ↦ ?_
  rw [Function.mem_support] at ht
  dsimp [tentRamp] at ht
  have hpos : 0 < 1 - |2 * t - 1| := by
    by_contra hle
    push Not at hle
    exact ht (max_eq_left hle)
  obtain ⟨h1, h2⟩ := abs_lt.1 (sub_pos.1 hpos)
  exact ⟨by linarith, by linarith⟩

private lemma memLp_tentRamp :
    MeasureTheory.MemLp tentRamp 2 (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) :=
  (continuous_tentRamp.memLp_of_hasCompactSupport hasCompactSupport_tentRamp).mono_measure
    MeasureTheory.Measure.restrict_le_self

/-- Non-triviality of `structuredControlSet` for `drivenHarmonicStructuredPotential` whenever the
harmonic trap background $V_{\mathrm{trap}}$ comes from a continuous potential trajectory: there
exists a non-zero drive $J \in L^2(\mathbb{R}_0^+)$ belonging to $C_{\mathrm{spec}}$. -/
theorem exists_ne_zero_mem_drivenHarmonicStructuredControlSet
    (x_l x_r : ℝ) (W_trap : ControlPotentialSpace) :
    ∃ J ∈ structuredControlSet
        (drivenHarmonicStructuredPotential x_l x_r (toPotentialTrajectory W_trap)),
      J ≠ 0 := by
  let J : ControlTimeL2Space := memLp_tentRamp.toLp tentRamp
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (-clampedPositionLInf x_l x_r)
  let W_drive : ControlPotentialSpace :=
    { toFun := fun t ↦ L (tentRamp t.1)
      continuous_toFun := L.continuous.comp (continuous_tentRamp.comp continuous_subtype_val) }
  refine ⟨J, ?_, ?_⟩
  · rw [mem_structuredControlSet_iff]
    refine ⟨0, W_trap + W_drive, ?_⟩
    rw [toPotentialTrajectory_add]
    refine congrArg (toPotentialTrajectory W_trap + ·) (Eq.trans ?_ (add_zero _).symm)
    apply MeasureTheory.AEEqFun.ext
    have hW := coeFn_toPotentialTrajectory W_drive
    have hmk := MeasureTheory.AEEqFun.coeFn_mk (fun t ↦ L ((J : ℝ → ℝ) t))
      (L.continuous.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable J))
    have hJ := MeasureTheory.MemLp.coeFn_toLp memLp_tentRamp
    have hIci := MeasureTheory.ae_restrict_mem
      (μ := MeasureTheory.volume) (s := Set.Ici (0 : ℝ)) measurableSet_Ici
    filter_upwards [hW, hmk, hJ, hIci] with t htW htmk htJ ht0
    rw [htW, dite_nonneg_eq W_drive ht0, htmk, htJ]
    rfl
  · intro hJ0
    have hmeas :
        0 < (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo (1 / 4) (3 / 4)) := by
      have hsub : Set.Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ici (0 : ℝ) :=
        fun _ ht ↦ le_trans (by norm_num) ht.1.le
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))), tentRamp t = 0 := by
      filter_upwards [MeasureTheory.MemLp.coeFn_toLp memLp_tentRamp,
        hJ0 ▸ MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))]
        with t ht1 ht0
      exact ht1.symm.trans ht0
    obtain ⟨t, ht_mem, ht_zero⟩ := exists_mem_Ioo_of_ae hmeas hae
    have hpos : 0 < tentRamp t := by
      dsimp [tentRamp]
      refine lt_max_of_lt_right ?_
      rw [sub_pos, abs_lt]
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    exact hpos.ne' ht_zero

private noncomputable def signedTentRamp (t : ℝ) : ℝ :=
  if t < 1 / 2 then tentRamp t else -tentRamp t

private lemma memLp_signedTentRamp :
    MeasureTheory.MemLp signedTentRamp 2
      (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) := by
  refine memLp_tentRamp.of_le ?_ ?_
  · exact Measurable.aestronglyMeasurable
      (Measurable.ite measurableSet_Iio continuous_tentRamp.measurable
        continuous_tentRamp.neg.measurable)
  · filter_upwards with t
    dsimp [signedTentRamp]
    split_ifs <;> simp

private lemma constSpaceLInfCLM_ne_zero {c : ℝ} (hc : c ≠ 0) :
    constSpaceLInfCLM c ≠ 0 := by
  intro hzero
  have hnorm := norm_constSpaceLInfCLM c
  rw [hzero, norm_zero, eq_comm, norm_eq_zero] at hnorm
  exact hc hnorm

/-- Counterexample demonstrating that convexity of $C_{\mathrm{spec}}$ is problem-dependent: for
the quadratic synthesis map $V(J, R)(t) = J(t)^2 \cdot \mathbf{1}_{\mathbb{R}}$, the symmetric tent
controls $J_1(t) = \max(0, 1 - |2t - 1|)$ and $J_2(t) = \pm J_1(t)$ (changing sign at $t = 1/2$)
both belong to $C_{\mathrm{spec}}$ since $J_1(t)^2 = J_2(t)^2$ is continuous on $[0, \infty)$,
whereas their midpoint $\frac{1}{2}(J_1 + J_2) = \mathbf{1}_{[0, 1/2)} J_1$ has a jump
discontinuity at $t = 1/2$ and lies outside $C_{\mathrm{spec}}$. -/
theorem not_convex_structuredControlSet_witness :
    ∃ V : ControlTimeL2Space × CorrectionFieldSpace → PotentialTrajectorySpace,
      ¬ Convex ℝ (structuredControlSet V) := by
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))
  let sqMap : ℝ → SpatialLInfSpace := fun r ↦ constSpaceLInfCLM (r ^ 2)
  have hsq_cont : Continuous sqMap :=
    constSpaceLInfCLM.continuous.comp (continuous_pow 2)
  let V : ControlTimeL2Space × CorrectionFieldSpace → PotentialTrajectorySpace := fun p ↦
    MeasureTheory.AEEqFun.mk (fun t ↦ sqMap ((p.1 : ℝ → ℝ) t))
      (hsq_cont.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable p.1))
  refine ⟨V, fun hconv ↦ ?_⟩
  let J₁ : ControlTimeL2Space := memLp_tentRamp.toLp tentRamp
  let J₂ : ControlTimeL2Space := memLp_signedTentRamp.toLp signedTentRamp
  let W₀ : ControlPotentialSpace :=
    { toFun := fun t ↦ sqMap (tentRamp t.1)
      continuous_toFun := hsq_cont.comp (continuous_tentRamp.comp continuous_subtype_val) }
  have hJ₁_mem : J₁ ∈ structuredControlSet V := by
    rw [mem_structuredControlSet_iff]
    refine ⟨0, W₀, ?_⟩
    apply MeasureTheory.AEEqFun.ext
    have hW := coeFn_toPotentialTrajectory W₀
    have hV := MeasureTheory.AEEqFun.coeFn_mk
      (fun t ↦ sqMap ((J₁ : ℝ → ℝ) t))
      (hsq_cont.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable J₁))
    have hJ₁_ae := MeasureTheory.MemLp.coeFn_toLp memLp_tentRamp
    have hIci := MeasureTheory.ae_restrict_mem
      (μ := MeasureTheory.volume) (s := Set.Ici (0 : ℝ)) measurableSet_Ici
    filter_upwards [hW, hV, hJ₁_ae, hIci] with t htW htV htJ₁ ht_nonneg
    rw [htW, dite_nonneg_eq W₀ ht_nonneg, htV, htJ₁]
    rfl
  have hJ₂_mem : J₂ ∈ structuredControlSet V := by
    rw [mem_structuredControlSet_iff]
    refine ⟨0, W₀, ?_⟩
    apply MeasureTheory.AEEqFun.ext
    have hW := coeFn_toPotentialTrajectory W₀
    have hV := MeasureTheory.AEEqFun.coeFn_mk
      (fun t ↦ sqMap ((J₂ : ℝ → ℝ) t))
      (hsq_cont.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable J₂))
    have hJ₂_ae := MeasureTheory.MemLp.coeFn_toLp memLp_signedTentRamp
    have hIci := MeasureTheory.ae_restrict_mem
      (μ := MeasureTheory.volume) (s := Set.Ici (0 : ℝ)) measurableSet_Ici
    filter_upwards [hW, hV, hJ₂_ae, hIci] with t htW htV htJ₂ ht_nonneg
    rw [htW, dite_nonneg_eq W₀ ht_nonneg, htV, htJ₂]
    dsimp [W₀, sqMap, signedTentRamp]
    split_ifs <;> simp
  have hmid_mem : ((1 / 2 : ℝ) • J₁ + (1 / 2 : ℝ) • J₂) ∈ structuredControlSet V :=
    hconv hJ₁_mem hJ₂_mem (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, W, hW_eq⟩ := (mem_structuredControlSet_iff V _).1 hmid_mem
  have hW_ae := coeFn_toPotentialTrajectory W
  have hV_ae := MeasureTheory.AEEqFun.coeFn_mk
    (fun t ↦ sqMap ((((1 / 2 : ℝ) • J₁ + (1 / 2 : ℝ) • J₂ : ControlTimeL2Space) : ℝ → ℝ) t))
    (hsq_cont.comp_aestronglyMeasurable
      (MeasureTheory.Lp.aestronglyMeasurable ((1 / 2 : ℝ) • J₁ + (1 / 2 : ℝ) • J₂)))
  have hcongr := MeasureTheory.AEEqFun.ext_iff.1 hW_eq
  have hadd_lp := MeasureTheory.Lp.coeFn_add ((1 / 2 : ℝ) • J₁) ((1 / 2 : ℝ) • J₂)
  have hsmul1_lp := MeasureTheory.Lp.coeFn_smul (1 / 2 : ℝ) J₁
  have hsmul2_lp := MeasureTheory.Lp.coeFn_smul (1 / 2 : ℝ) J₂
  have hJ₁_ae := MeasureTheory.MemLp.coeFn_toLp memLp_tentRamp
  have hJ₂_ae := MeasureTheory.MemLp.coeFn_toLp memLp_signedTentRamp
  have hae_mid : ∀ᵐ t ∂μ₀, (if ht : 0 ≤ t then W ⟨t, ht⟩ else 0) =
      sqMap ((1 / 2 : ℝ) * tentRamp t + (1 / 2 : ℝ) * signedTentRamp t) := by
    filter_upwards [hW_ae, hV_ae, hcongr, hadd_lp, hsmul1_lp, hsmul2_lp, hJ₁_ae, hJ₂_ae] with
      t htW htV htcongr htadd hts1 hts2 ht1 ht2
    rw [← htW, htcongr, htV, htadd, Pi.add_apply, hts1, hts2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, ht1, ht2]
  let t₀ : Set.Ici (0 : ℝ) := ⟨1 / 2, by norm_num⟩
  have hleft : W t₀ = sqMap 1 := by
    refine eq_of_forall_dist_lt fun ε hε ↦ ?_
    have hcontW := (W.continuous.continuousAt (x := t₀)).tendsto
    have hcontS : Filter.Tendsto (fun t : ℝ ↦ sqMap (2 * t))
        (nhds (1 / 2)) (nhds (sqMap 1)) := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦ sqMap (2 * t))
          (nhds (1 / 2)) (nhds (sqMap (2 * (1 / 2)))) :=
        (hsq_cont.continuousAt.comp (continuous_const.mul continuous_id).continuousAt).tendsto
      simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using h1
    obtain ⟨δ₁, hδ₁, hW_ball⟩ :=
      Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hcontW (ε / 2) (half_pos hε))
    obtain ⟨δ₂, hδ₂, hS_ball⟩ :=
      Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hcontS (ε / 2) (half_pos hε))
    let a := max (0 : ℝ) (1 / 2 - min δ₁ δ₂)
    have ha_lt : a < 1 / 2 := max_lt (by norm_num) (by linarith [lt_min hδ₁ hδ₂])
    have hmeas_pos : 0 < μ₀ (Set.Ioo a (1 / 2)) := by
      have hsub : Set.Ioo a (1 / 2) ⊆ Set.Ici (0 : ℝ) := fun t ht ↦
        le_trans (le_max_left _ _) ht.1.le
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)
    obtain ⟨t, ht_Ioo, ht_eq⟩ := exists_mem_Ioo_of_ae hmeas_pos hae_mid
    have ht_nonneg : 0 ≤ t := le_trans (le_max_left _ _) ht_Ioo.1.le
    have ht_lt_half : t < 1 / 2 := ht_Ioo.2
    have hdist_t : dist (⟨t, ht_nonneg⟩ : Set.Ici (0 : ℝ)) t₀ < δ₁ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt_half)]
      have : 1 / 2 - min δ₁ δ₂ ≤ a := le_max_right _ _
      linarith [ht_Ioo.1, min_le_left δ₁ δ₂]
    have hdist_r : dist t (1 / 2 : ℝ) < δ₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt_half)]
      have : 1 / 2 - min δ₁ δ₂ ≤ a := le_max_right _ _
      linarith [ht_Ioo.1, min_le_right δ₁ δ₂]
    have hWt_eq : W ⟨t, ht_nonneg⟩ = sqMap (2 * t) := by
      rw [← dite_nonneg_eq W ht_nonneg, ht_eq]
      congr 1
      dsimp [signedTentRamp, tentRamp]
      have habs_eq : |2 * t - 1| = 1 - 2 * t := by
        rw [abs_of_neg (by linarith)]; ring
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_lt_half h, habs_eq,
        show (1 : ℝ) - (1 - 2 * t) = 2 * t by ring, max_eq_right (by linarith)]
      ring
    have hd1 : dist (W t₀) (W ⟨t, ht_nonneg⟩) < ε / 2 :=
      dist_comm (W ⟨t, ht_nonneg⟩) (W t₀) ▸ hW_ball hdist_t
    have hd2 : dist (sqMap (2 * t)) (sqMap 1) < ε / 2 := hS_ball hdist_r
    rw [hWt_eq] at hd1
    simpa [add_halves] using (dist_triangle _ _ _).trans_lt (add_lt_add hd1 hd2)
  have hright : W t₀ = 0 := by
    refine eq_of_forall_dist_lt fun ε hε ↦ ?_
    have hcontW := (W.continuous.continuousAt (x := t₀)).tendsto
    obtain ⟨δ, hδ, hW_ball⟩ :=
      Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hcontW ε hε)
    have hmeas_pos : 0 < μ₀ (Set.Ioo (1 / 2) (1 / 2 + δ)) := by
      have hsub : Set.Ioo (1 / 2) (1 / 2 + δ) ⊆ Set.Ici (0 : ℝ) :=
        fun _ ht ↦ le_trans (by norm_num) ht.1.le
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    obtain ⟨t, ht_Ioo, ht_eq⟩ := exists_mem_Ioo_of_ae hmeas_pos hae_mid
    have ht_nonneg : 0 ≤ t := by linarith [ht_Ioo.1]
    have ht_not_lt : ¬ (t < 1 / 2) := not_lt.mpr ht_Ioo.1.le
    have hdist_t : dist (⟨t, ht_nonneg⟩ : Set.Ici (0 : ℝ)) t₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_Ioo.1)]
      linarith [ht_Ioo.2]
    have hWt_eq : W ⟨t, ht_nonneg⟩ = 0 := by
      rw [← dite_nonneg_eq W ht_nonneg, ht_eq]
      dsimp [signedTentRamp, sqMap]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_not_lt,
        show (1 / 2 : ℝ) * tentRamp t + 1 / 2 * -tentRamp t = 0 by ring]
      simp
    have hd : dist (W t₀) (W ⟨t, ht_nonneg⟩) < ε :=
      dist_comm (W ⟨t, ht_nonneg⟩) (W t₀) ▸ hW_ball hdist_t
    rwa [hWt_eq] at hd
  exact constSpaceLInfCLM_ne_zero (by norm_num : (1 : ℝ) ^ 2 ≠ 0) (hleft.symm.trans hright)

/-! ### 3. Magnetic-Field Momentum Operator Extension -/

/-- Extended spatial differential operator $\frac{\partial^2}{\partial x^2} + \eta A(x, t)$
incorporating a vector potential $A$ with controllable magnetic field strength $\eta$. -/
noncomputable def magneticMomentumOp
    (A : ℝ → ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (deriv (fun y ↦ ψ y t)) x + ((η * A x t : ℝ) : ℂ) * ψ x t

/-- Pointwise evaluation of `magneticMomentumOp`. -/
theorem magneticMomentumOp_def
    (A : ℝ → ℝ → ℝ) (η : ℝ) (ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    magneticMomentumOp A η ψ x t =
      deriv (deriv (fun y ↦ ψ y t)) x + ((η * A x t : ℝ) : ℂ) * ψ x t := by
  rfl

/-- When the magnetic field strength $\eta = 0$, the extended momentum operator reduces to the
standard second spatial derivative $\frac{\partial^2}{\partial x^2}$. -/
@[simp, grind =]
theorem magneticMomentumOp_zero_field
    (A : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    magneticMomentumOp A 0 ψ x t = deriv (deriv (fun y ↦ ψ y t)) x := by
  simp [magneticMomentumOp_def]

/-- Complex scalar homogeneity of `magneticMomentumOp` in the wavefunction $\psi$. -/
theorem magneticMomentumOp_const_mul
    (A : ℝ → ℝ → ℝ) (η : ℝ) (c : ℂ) (ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    magneticMomentumOp A η (fun y s ↦ c * ψ y s) x t = c * magneticMomentumOp A η ψ x t := by
  rw [magneticMomentumOp_def, magneticMomentumOp_def]
  have h1 : deriv (fun z ↦ c * ψ z t) = fun y ↦ c * deriv (fun z ↦ ψ z t) y :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [h1, deriv_const_mul_field c]
  ring

/-- Additivity of `magneticMomentumOp` in $\psi$ at points where both wavefunctions are spatially
differentiable on a neighborhood of $x$ and twice spatially differentiable at $x$. -/
theorem magneticMomentumOp_add
    (A : ℝ → ℝ → ℝ) (η : ℝ) {ψ₁ ψ₂ : ℝ → ℝ → ℂ} {x t : ℝ}
    (h₁_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ ψ₁ z t) y)
    (h₂_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ ψ₂ z t) y)
    (h₁_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ₁ z t) y) x)
    (h₂_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ₂ z t) y) x) :
    magneticMomentumOp A η (fun y s ↦ ψ₁ y s + ψ₂ y s) x t =
      magneticMomentumOp A η ψ₁ x t + magneticMomentumOp A η ψ₂ x t := by
  rw [magneticMomentumOp_def, magneticMomentumOp_def, magneticMomentumOp_def]
  have hev : deriv (fun z ↦ ψ₁ z t + ψ₂ z t) =ᶠ[nhds x]
      deriv (fun z ↦ ψ₁ z t) + deriv (fun z ↦ ψ₂ z t) := by
    filter_upwards [h₁_nhds, h₂_nhds] with y hy₁ hy₂
    exact deriv_add hy₁ hy₂
  rw [hev.deriv_eq, deriv_add h₁_xx h₂_xx]
  ring

end Papers.arxiv_2403_14436
