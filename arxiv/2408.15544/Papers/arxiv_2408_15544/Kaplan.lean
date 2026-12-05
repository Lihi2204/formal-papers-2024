module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain, "Sharp
   radius of concavity for certain classes of analytic functions", arXiv:2408.15544,
   https://arxiv.org/abs/2408.15544v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15544.RootsAndMeromorphic
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.Dieudonne

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Kaplan Classes and Sharp Radius of Concavity

This module formalizes the normalized analytic class $\mathcal{A}_0$, the rotated Carathéodory
class $\mathcal{H}$, the Kaplan power classes $\mathcal{H}^\alpha$, the boundary Kaplan classes
$\mathcal{K}(0, \gamma)$, the general Kaplan classes $\mathcal{K}(\alpha, \beta)$
($0 \le \alpha \le \beta$), logarithmic-derivative disc distortion bounds on $\mathcal{H}$,
$\mathcal{K}(0, \gamma)$, and $\mathcal{K}(\alpha, \beta)$, the rotated extremal map
$f_{\alpha,\beta}$ with $f_{\alpha,\beta}'(z) = (1 - z)^\alpha / (1 + z)^\beta$, and the sharp
radius of concavity of $\{f \in \mathcal{A} : f' \in \mathcal{K}(\alpha, \beta)\}$ for
*Sharp radius of concavity for certain classes of analytic functions* (M. B. Ahamed and
R. Hossain, `arXiv:2408.15544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15544.IsNormalizedFromOne`,
  `Papers.arxiv_2408_15544.IsRotatedCaratheodory`,
  `Papers.arxiv_2408_15544.IsKaplanPower`,
  `Papers.arxiv_2408_15544.IsKaplanZero`,
  `Papers.arxiv_2408_15544.IsKaplan`,
  `Papers.arxiv_2408_15544.IsDerivInKaplan`: the classes $\mathcal{A}_0$, $\mathcal{H}$,
  $\mathcal{H}^\alpha$, $\mathcal{K}(0, \gamma)$, $\mathcal{K}(\alpha, \beta)$, and
  $\{f \in \mathcal{A} : f' \in \mathcal{K}(\alpha, \beta)\}$, with `@[simp, grind =]` and
  congruence APIs plus non-vacuity and non-tautology witnesses (`isDerivInKaplan_id`,
  `not_isDerivInKaplan_const`).
- `Papers.arxiv_2408_15544.norm_mul_deriv_div_le_of_isRotatedCaratheodory`,
  `Papers.arxiv_2408_15544.norm_mul_deriv_div_sub_le_of_isKaplanZero`,
  `Papers.arxiv_2408_15544.norm_one_add_mul_deriv_deriv_div_sub_le_of_isDerivInKaplan`,
  `Papers.arxiv_2408_15544.re_one_add_mul_deriv_deriv_div_le_of_isDerivInKaplan`: sharp disc
  and real-part bounds for logarithmic derivatives and pre-Schwarzian expressions on $\mathcal{H}$,
  $\mathcal{K}(0, \gamma)$, and $\mathcal{K}(\alpha, \beta)$.
- `Papers.arxiv_2408_15544.kaplanPhi2`, `Papers.arxiv_2408_15544.kaplanRadius`,
  `Papers.arxiv_2408_15544.kaplanRadius_spec`: the radius polynomial $\Phi_2$, the unique root
  $R_{\alpha,\beta,\mathrm{Co}(A)} \in (0, 1)$, and its sign-splitting characterization for all
  $1 < A$ and $0 \le \alpha \le \beta$.
- `Papers.arxiv_2408_15544.kaplanExtremal`,
  `Papers.arxiv_2408_15544.isDerivInKaplan_kaplanExtremal`,
  `Papers.arxiv_2408_15544.re_concavityFun_kaplanExtremal_neg_ofReal_lt_zero`,
  `Papers.arxiv_2408_15544.radiusOfConcavity_derivInKaplan`: the extremal function
  $f_{\alpha,\beta} \in \mathcal{K}(\alpha, \beta)$, negative-real radial negativity above
  $R_{\alpha,\beta,\mathrm{Co}(A)}$, and the sharp radius-of-concavity theorem.
- `Papers.arxiv_2408_15544.not_isDerivInKaplan_paperCandidate_zero_three`,
  `Papers.arxiv_2408_15544.re_concavityFun_paperCandidate_zero_one_pos`,
  `Papers.arxiv_2408_15544.exists_isKaplan_not_isConcaveAtRadius_kaplanRadius`: counterexamples
  showing that the unrotated candidate $z / (1 - z)^{\beta - \alpha}$ fails membership for
  $(\alpha, \beta) = (0, 3)$ and fails radial negativity for $(\alpha, \beta) = (0, 1)$, and that
  the literal hypothesis $f \in \mathcal{K}(0, 2)$ (rather than $f' \in \mathcal{K}(0, 2)$) fails
  concavity on $B(0, R_{0,2,\mathrm{Co}(2)})$.

## Source correspondence

In `main.tex` (Section 3, lines 254–320):

- Lines 255–272 (classes $\mathcal{A}_0$, $\mathcal{H}$, $\mathcal{H}^\alpha$,
  $\mathcal{K}(0, \gamma)$, and $\mathcal{K}(\alpha, \beta)$): `IsNormalizedFromOne`,
  `IsRotatedCaratheodory`, `IsKaplanPower`, `IsKaplanZero`, `IsKaplan`, `IsDerivInKaplan`.
- Theorem 3.1 and `\label{Eq-3.1}` (lines 281–314):
  `norm_mul_deriv_div_le_of_isRotatedCaratheodory`,
  `norm_mul_deriv_div_sub_le_of_isKaplanZero`,
  `norm_one_add_mul_deriv_deriv_div_sub_le_of_isDerivInKaplan`,
  `re_one_add_mul_deriv_deriv_div_le_of_isDerivInKaplan`, `kaplanPhi2`, `kaplanRadius`,
  `kaplanRadius_spec`, `radiusOfConcavity_derivInKaplan`,
  `exists_isKaplan_not_isConcaveAtRadius_kaplanRadius`.
- Sharpness extremal and candidate discrepancy (lines 315–319): `kaplanExtremal`,
  `isDerivInKaplan_kaplanExtremal`, `re_concavityFun_kaplanExtremal_neg_ofReal_lt_zero`,
  `not_isDerivInKaplan_paperCandidate_zero_three`,
  `re_concavityFun_paperCandidate_zero_one_pos`.

## Formalization Notes

- On line 282 of `arXiv:2408.15544v1`, Theorem 3.1 writes $f \in \mathcal{K}(\alpha, \beta)$
  rather than $f' \in \mathcal{K}(\alpha, \beta)$ (as used in the proof on line 289 citing
  Ravichandran–Rønning–Shanmugam 2007); literally for $f \in \mathcal{K}(0, 2)$, the
  non-constant function $g(z) = (1 + z)^{-2} \in \mathcal{K}(0, 2)$ satisfies $g'(z) \ne 0$ on
  $\mathbb{D}$ yet fails concavity inside $B(0, R_{0,2,\mathrm{Co}(2)})$ at $z = -1/10$
  (`exists_isKaplan_not_isConcaveAtRadius_kaplanRadius`).
- On line 315 of `arXiv:2408.15544v1`, the sharpness proof writes the unrotated extremal
  candidate $f_0(z) = z / (1 - z)^{\beta - \alpha}$ instead of the rotated extremal satisfying
  $f_{\alpha,\beta}'(z) = (1 - z)^\alpha / (1 + z)^\beta$: for $(\alpha, \beta) = (0, 3)$ the
  unrotated candidate has $f_0'(-1/2) = 0$ and so does not belong to $\mathcal{K}(0, 3)$, while
  for $(\alpha, \beta) = (0, 1)$ one has $f_0(z) = z / (1 - z)$ and
  $\mathrm{Re}\, T_{f_0}(-r) = (1 - r)/(1 + r) > 0$ for every $r \in (0, 1)$.
- On line 310 of `arXiv:2408.15544v1`, the root existence check evaluates $\Phi_2(1) = -4\beta < 0$
  only for $\beta > 0$; for $\alpha = \beta = 0$, $\Phi_2(r) = ((A + 3)r - (A - 1))(r - 1)$ still
  has the unique root $(A - 1)/(A + 3) \in (0, 1)$.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2408_15544

private lemma deriv_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

/-! ### Kaplan classes $\mathcal{A}_0$, $\mathcal{H}$, $\mathcal{H}^\alpha$, and $\mathcal{K}$ -/

section KaplanClasses

/-- The normalized analytic class $\mathcal{A}_0$ on `Metric.ball (0 : ℂ) 1`: functions complex
differentiable on $B(0, 1)$ with $g(0) = 1$. -/
def IsNormalizedFromOne (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 1

/-- Definitional unfolding of `IsNormalizedFromOne`. -/
theorem isNormalizedFromOne_def (g : ℂ → ℂ) :
    IsNormalizedFromOne g ↔ DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 1 := by rfl

/-- Simp characterization of `IsNormalizedFromOne`. -/
@[simp, grind =]
theorem isNormalizedFromOne_iff {g : ℂ → ℂ} :
    IsNormalizedFromOne g ↔ DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 1 := by rfl

theorem IsNormalizedFromOne.differentiableOn {g : ℂ → ℂ} (hg : IsNormalizedFromOne g) :
    DifferentiableOn ℂ g (Metric.ball 0 1) := hg.1

theorem IsNormalizedFromOne.map_zero {g : ℂ → ℂ} (hg : IsNormalizedFromOne g) : g 0 = 1 := hg.2

theorem IsNormalizedFromOne.congr {g₁ g₂ : ℂ → ℂ} (hg : IsNormalizedFromOne g₁)
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) : IsNormalizedFromOne g₂ :=
  ⟨hg.differentiableOn.congr heq.symm, (heq (mem_ball_self one_pos)).symm.trans hg.map_zero⟩

theorem isNormalizedFromOne_one : IsNormalizedFromOne (fun _ ↦ 1) :=
  ⟨differentiableOn_const 1, rfl⟩

/-- The rotated Carathéodory class $\mathcal{H}$ on `Metric.ball (0 : ℂ) 1`: functions in
`IsNormalizedFromOne` such that `0 < (Complex.exp ((δ : ℂ) * Complex.I) * g z).re` throughout
$B(0, 1)$ for some rotation angle `δ : ℝ`. -/
def IsRotatedCaratheodory (g : ℂ → ℂ) : Prop :=
  IsNormalizedFromOne g ∧
    ∃ δ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Complex.exp ((δ : ℂ) * Complex.I) * g z).re

/-- Definitional unfolding of `IsRotatedCaratheodory`. -/
theorem isRotatedCaratheodory_def (g : ℂ → ℂ) :
    IsRotatedCaratheodory g ↔
      IsNormalizedFromOne g ∧
        ∃ δ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Complex.exp ((δ : ℂ) * Complex.I) * g z).re := by
  rfl

/-- Simp characterization of `IsRotatedCaratheodory`. -/
@[simp, grind =]
theorem isRotatedCaratheodory_iff {g : ℂ → ℂ} :
    IsRotatedCaratheodory g ↔
      IsNormalizedFromOne g ∧
        ∃ δ : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Complex.exp ((δ : ℂ) * Complex.I) * g z).re := by
  rfl

theorem IsRotatedCaratheodory.isNormalizedFromOne {g : ℂ → ℂ} (hg : IsRotatedCaratheodory g) :
    IsNormalizedFromOne g := hg.1

theorem IsRotatedCaratheodory.ne_zero {g : ℂ → ℂ} (hg : IsRotatedCaratheodory g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : g z ≠ 0 := by
  obtain ⟨_, δ, hδ⟩ := hg
  intro h0
  have hpos := hδ z hz
  rw [h0, mul_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem IsRotatedCaratheodory.congr {g₁ g₂ : ℂ → ℂ} (hg : IsRotatedCaratheodory g₁)
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) : IsRotatedCaratheodory g₂ := by
  obtain ⟨hg0, δ, hδ⟩ := hg
  refine ⟨hg0.congr heq, δ, fun z hz ↦ ?_⟩
  rw [← heq hz]
  exact hδ z hz

theorem isRotatedCaratheodory_one : IsRotatedCaratheodory (fun _ ↦ 1) :=
  ⟨isNormalizedFromOne_one, 0, fun _ _ ↦ by simp⟩

/-- The Kaplan power class $\mathcal{H}^\alpha$ (`0 < α`) on `Metric.ball (0 : ℂ) 1`: nonvanishing
functions `g ∈ IsNormalizedFromOne` whose logarithmic derivative equals `α` times that of some
nonvanishing `h ∈ IsRotatedCaratheodory`. -/
def IsKaplanPower (α : ℝ) (g : ℂ → ℂ) : Prop :=
  0 < α ∧ IsNormalizedFromOne g ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
    ∃ h : ℂ → ℂ, IsRotatedCaratheodory h ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, h z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z * deriv g z / g z = (α : ℂ) * (z * deriv h z / h z)

/-- Definitional unfolding of `IsKaplanPower`. -/
theorem isKaplanPower_def (α : ℝ) (g : ℂ → ℂ) :
    IsKaplanPower α g ↔
      0 < α ∧ IsNormalizedFromOne g ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
        ∃ h : ℂ → ℂ, IsRotatedCaratheodory h ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, h z ≠ 0) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, z * deriv g z / g z = (α : ℂ) * (z * deriv h z / h z) := by
  rfl

/-- Simp characterization of `IsKaplanPower`. -/
@[simp, grind =]
theorem isKaplanPower_iff {α : ℝ} {g : ℂ → ℂ} :
    IsKaplanPower α g ↔
      0 < α ∧ IsNormalizedFromOne g ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
        ∃ h : ℂ → ℂ, IsRotatedCaratheodory h ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, h z ≠ 0) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, z * deriv g z / g z = (α : ℂ) * (z * deriv h z / h z) := by
  rfl

theorem IsKaplanPower.pos {α : ℝ} {g : ℂ → ℂ} (hg : IsKaplanPower α g) : 0 < α := hg.1

theorem IsKaplanPower.isNormalizedFromOne {α : ℝ} {g : ℂ → ℂ} (hg : IsKaplanPower α g) :
    IsNormalizedFromOne g := hg.2.1

theorem IsKaplanPower.ne_zero {α : ℝ} {g : ℂ → ℂ} (hg : IsKaplanPower α g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : g z ≠ 0 := hg.2.2.1 z hz

theorem isKaplanPower_one {α : ℝ} (hα : 0 < α) : IsKaplanPower α (fun _ ↦ 1) :=
  ⟨hα, isNormalizedFromOne_one, fun _ _ ↦ one_ne_zero, fun _ ↦ 1, isRotatedCaratheodory_one,
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ by simp⟩

/-- The boundary Kaplan class $\mathcal{K}(0, \gamma)$ (`0 ≤ γ`) on `Metric.ball (0 : ℂ) 1`:
nonvanishing functions `g ∈ IsNormalizedFromOne` with `-(γ / 2) ≤ (z * deriv g z / g z).re`
throughout $B(0, 1)$. -/
def IsKaplanZero (γ : ℝ) (g : ℂ → ℂ) : Prop :=
  IsNormalizedFromOne g ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, -(γ / 2) ≤ (z * deriv g z / g z).re

/-- Definitional unfolding of `IsKaplanZero`. -/
theorem isKaplanZero_def (γ : ℝ) (g : ℂ → ℂ) :
    IsKaplanZero γ g ↔
      IsNormalizedFromOne g ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, -(γ / 2) ≤ (z * deriv g z / g z).re := by rfl

/-- Simp characterization of `IsKaplanZero`. -/
@[simp, grind =]
theorem isKaplanZero_iff {γ : ℝ} {g : ℂ → ℂ} :
    IsKaplanZero γ g ↔
      IsNormalizedFromOne g ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, -(γ / 2) ≤ (z * deriv g z / g z).re := by rfl

theorem IsKaplanZero.isNormalizedFromOne {γ : ℝ} {g : ℂ → ℂ} (hg : IsKaplanZero γ g) :
    IsNormalizedFromOne g := hg.1

theorem IsKaplanZero.ne_zero {γ : ℝ} {g : ℂ → ℂ} (hg : IsKaplanZero γ g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : g z ≠ 0 := hg.2.1 z hz

theorem IsKaplanZero.re_ge {γ : ℝ} {g : ℂ → ℂ} (hg : IsKaplanZero γ g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : -(γ / 2) ≤ (z * deriv g z / g z).re := hg.2.2 z hz

theorem IsKaplanZero.nonneg {γ : ℝ} {g : ℂ → ℂ} (hg : IsKaplanZero γ g) : 0 ≤ γ := by
  have h0 := hg.re_ge (mem_ball_self one_pos)
  simp at h0
  linarith

theorem IsKaplanZero.congr {γ : ℝ} {g₁ g₂ : ℂ → ℂ} (hg : IsKaplanZero γ g₁)
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) : IsKaplanZero γ g₂ := by
  obtain ⟨hg0, hne, hre⟩ := hg
  have hd := deriv_eqOn_ball heq
  refine ⟨hg0.congr heq, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← heq hz]
    exact hne z hz
  · rw [← heq hz, ← hd hz]
    exact hre z hz

theorem isKaplanZero_one {γ : ℝ} (hγ : 0 ≤ γ) : IsKaplanZero γ (fun _ ↦ 1) := by
  refine ⟨isNormalizedFromOne_one, fun _ _ ↦ one_ne_zero, fun _ _ ↦ ?_⟩
  simp
  linarith

/-- The Kaplan class $\mathcal{K}(\alpha, \beta)$ (`0 ≤ α`, `α ≤ β`) on `Metric.ball (0 : ℂ) 1`:
$\mathcal{K}(0, \beta)$ when `α = 0`, and $\mathcal{H}^\alpha \cdot \mathcal{K}(0, \beta - \alpha)$
when `0 < α`. -/
def IsKaplan (α β : ℝ) (g : ℂ → ℂ) : Prop :=
  0 ≤ α ∧ α ≤ β ∧
    if α = 0 then IsKaplanZero β g
    else ∃ h₁ h₂ : ℂ → ℂ, IsKaplanPower α h₁ ∧ IsKaplanZero (β - α) h₂ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = h₁ z * h₂ z

/-- Definitional unfolding of `IsKaplan`. -/
theorem isKaplan_def (α β : ℝ) (g : ℂ → ℂ) :
    IsKaplan α β g ↔
      0 ≤ α ∧ α ≤ β ∧
        if α = 0 then IsKaplanZero β g
        else ∃ h₁ h₂ : ℂ → ℂ, IsKaplanPower α h₁ ∧ IsKaplanZero (β - α) h₂ ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = h₁ z * h₂ z := by rfl

/-- Simp characterization of `IsKaplan`. -/
@[simp, grind =]
theorem isKaplan_iff {α β : ℝ} {g : ℂ → ℂ} :
    IsKaplan α β g ↔
      0 ≤ α ∧ α ≤ β ∧
        if α = 0 then IsKaplanZero β g
        else ∃ h₁ h₂ : ℂ → ℂ, IsKaplanPower α h₁ ∧ IsKaplanZero (β - α) h₂ ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = h₁ z * h₂ z := by rfl

theorem IsKaplan.isNormalizedFromOne {α β : ℝ} {g : ℂ → ℂ} (hg : IsKaplan α β g) :
    IsNormalizedFromOne g := by
  obtain ⟨_, _, hbody⟩ := hg
  split_ifs at hbody with h0
  · exact hbody.isNormalizedFromOne
  · obtain ⟨h₁, h₂, hh₁, hh₂, heq⟩ := hbody
    exact ⟨(hh₁.isNormalizedFromOne.differentiableOn.mul
        hh₂.isNormalizedFromOne.differentiableOn).congr fun z hz ↦ heq z hz,
      by rw [heq 0 (mem_ball_self one_pos), hh₁.isNormalizedFromOne.map_zero,
        hh₂.isNormalizedFromOne.map_zero, mul_one]⟩

theorem IsKaplan.ne_zero {α β : ℝ} {g : ℂ → ℂ} (hg : IsKaplan α β g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : g z ≠ 0 := by
  obtain ⟨_, _, hbody⟩ := hg
  split_ifs at hbody with h0
  · exact hbody.ne_zero hz
  · obtain ⟨h₁, h₂, hh₁, hh₂, heq⟩ := hbody
    rw [heq z hz]
    exact mul_ne_zero (hh₁.ne_zero hz) (hh₂.ne_zero hz)

theorem IsKaplan.congr {α β : ℝ} {g₁ g₂ : ℂ → ℂ} (hg : IsKaplan α β g₁)
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) : IsKaplan α β g₂ := by
  obtain ⟨hα, hαβ, hbody⟩ := hg
  refine ⟨hα, hαβ, ?_⟩
  split_ifs at hbody ⊢ with h0
  · exact hbody.congr heq
  · obtain ⟨h₁, h₂, hh₁, hh₂, hprod⟩ := hbody
    exact ⟨h₁, h₂, hh₁, hh₂, fun z hz ↦ (heq hz).symm.trans (hprod z hz)⟩

/-- Normalized analytic functions `f` whose derivative `deriv f` belongs to the Kaplan class
`IsKaplan α β`. -/
def IsDerivInKaplan (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ IsKaplan α β (deriv f)

/-- Definitional unfolding of `IsDerivInKaplan`. -/
theorem isDerivInKaplan_def (α β : ℝ) (f : ℂ → ℂ) :
    IsDerivInKaplan α β f ↔ Complex.IsNormalizedAnalytic f ∧ IsKaplan α β (deriv f) := by rfl

/-- Simp characterization of `IsDerivInKaplan`. -/
@[simp, grind =]
theorem isDerivInKaplan_iff {α β : ℝ} {f : ℂ → ℂ} :
    IsDerivInKaplan α β f ↔ Complex.IsNormalizedAnalytic f ∧ IsKaplan α β (deriv f) := by rfl

theorem IsDerivInKaplan.isNormalizedAnalytic {α β : ℝ} {f : ℂ → ℂ} (hf : IsDerivInKaplan α β f) :
    Complex.IsNormalizedAnalytic f := hf.1

theorem IsDerivInKaplan.isKaplan {α β : ℝ} {f : ℂ → ℂ} (hf : IsDerivInKaplan α β f) :
    IsKaplan α β (deriv f) := hf.2

theorem IsDerivInKaplan.deriv_ne_zero {α β : ℝ} {f : ℂ → ℂ} (hf : IsDerivInKaplan α β f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.ne_zero hz

theorem IsDerivInKaplan.congr {α β : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsDerivInKaplan α β f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsDerivInKaplan α β f₂ :=
  ⟨hf.1.congr heq, hf.2.congr (deriv_eqOn_ball heq)⟩

/-- Positive non-vacuity witness: the identity map belongs to `IsDerivInKaplan α β` whenever
`0 ≤ α` and `α ≤ β`. -/
theorem isDerivInKaplan_id {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) : IsDerivInKaplan α β id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  refine ⟨Complex.isNormalizedAnalytic_id, hα, hαβ, ?_⟩
  split_ifs with h0
  · rw [hd]
    exact isKaplanZero_one (by linarith)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, isKaplanPower_one hα_pos, isKaplanZero_one (by linarith),
      fun _ _ ↦ ?_⟩
    rw [hd]
    ring

/-- Negative non-tautology witness: no constant function belongs to `IsDerivInKaplan α β`. -/
theorem not_isDerivInKaplan_const (α β : ℝ) (c : ℂ) : ¬ IsDerivInKaplan α β (fun _ ↦ c) :=
  fun hf ↦ Complex.not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

end KaplanClasses

/-! ### Logarithmic-derivative and pre-Schwarzian distortion bounds -/

section KaplanDistortion

private lemma re_rotated_moebius_denom_identity (δ : ℝ) (w : ℂ) :
    (Complex.exp ((δ : ℂ) * Complex.I) * (1 - starRingEnd ℂ w) *
        (1 + Complex.exp (-(2 * (δ : ℂ) * Complex.I)) * w)).re =
      Real.cos δ * (1 - ‖w‖ ^ 2) := by
  have hexp : Complex.exp ((δ : ℂ) * Complex.I) * Complex.exp (-(2 * (δ : ℂ) * Complex.I)) =
      Complex.exp (-(δ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h1 : Complex.exp ((δ : ℂ) * Complex.I) * (1 - starRingEnd ℂ w) *
      (1 + Complex.exp (-(2 * (δ : ℂ) * Complex.I)) * w) =
      Complex.exp ((δ : ℂ) * Complex.I) +
        (Complex.exp (-(δ : ℂ) * Complex.I) * w -
          Complex.exp ((δ : ℂ) * Complex.I) * starRingEnd ℂ w) -
        Complex.exp (-(δ : ℂ) * Complex.I) * (starRingEnd ℂ w * w) := by
    calc Complex.exp ((δ : ℂ) * Complex.I) * (1 - starRingEnd ℂ w) *
          (1 + Complex.exp (-(2 * (δ : ℂ) * Complex.I)) * w)
        = Complex.exp ((δ : ℂ) * Complex.I) +
            (Complex.exp ((δ : ℂ) * Complex.I) * Complex.exp (-(2 * (δ : ℂ) * Complex.I))) * w -
            Complex.exp ((δ : ℂ) * Complex.I) * starRingEnd ℂ w -
            (Complex.exp ((δ : ℂ) * Complex.I) * Complex.exp (-(2 * (δ : ℂ) * Complex.I))) *
              (starRingEnd ℂ w * w) := by ring
      _ = _ := by
          rw [hexp]
          ring
  have hneg_δ : -(δ : ℂ) * Complex.I = ((-δ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hmid : (Complex.exp (-(δ : ℂ) * Complex.I) * w -
      Complex.exp ((δ : ℂ) * Complex.I) * starRingEnd ℂ w).re = 0 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.conj_re, Complex.conj_im, hneg_δ,
      Real.cos_neg, Real.sin_neg]
    ring
  rw [h1, Complex.sub_re, Complex.add_re, hmid, add_zero, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.exp_ofReal_mul_I_re, hneg_δ,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg]
  ring

private lemma norm_one_add_exp_neg_two_mul_I (δ : ℝ) :
    ‖1 + Complex.exp (-(2 * (δ : ℂ) * Complex.I))‖ = 2 * |Real.cos δ| := by
  have he1 : Complex.exp (-(δ : ℂ) * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -(δ : ℂ) * Complex.I + (δ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have he2 : Complex.exp (-(δ : ℂ) * Complex.I) * Complex.exp (-(δ : ℂ) * Complex.I) =
      Complex.exp (-(2 * (δ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hid : 1 + Complex.exp (-(2 * (δ : ℂ) * Complex.I)) =
      Complex.exp (-(δ : ℂ) * Complex.I) *
        (Complex.exp ((δ : ℂ) * Complex.I) + Complex.exp (-(δ : ℂ) * Complex.I)) := by
    rw [mul_add, he1, he2]
  have hneg_δ : -(δ : ℂ) * Complex.I = ((-δ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hsum : Complex.exp ((δ : ℂ) * Complex.I) + Complex.exp (-(δ : ℂ) * Complex.I) =
      ((2 * Real.cos δ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, hneg_δ,
        Real.cos_neg, Complex.ofReal_re]
      ring
    · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, hneg_δ,
        Real.sin_neg, Complex.ofReal_im]
      ring
  have hnorm_unit : ‖Complex.exp (-(δ : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hid, hsum, norm_mul, hnorm_unit, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos two_pos]

/-- Sharp logarithmic-derivative bound on the rotated Carathéodory class $\mathcal{H}$: for every
`h ∈ IsRotatedCaratheodory` and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r`,
`‖z * deriv h z / h z‖ ≤ 2 * r / (1 - r ^ 2)`. -/
theorem norm_mul_deriv_div_le_of_isRotatedCaratheodory {h : ℂ → ℂ}
    (hh : IsRotatedCaratheodory h) {r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hr : ‖z‖ = r) : ‖z * deriv h z / h z‖ ≤ 2 * r / (1 - r ^ 2) := by
  obtain ⟨hh0, δ, hδ⟩ := hh
  have hcos_pos : 0 < Real.cos δ := by
    simpa [hh0.map_zero] using hδ 0 (mem_ball_self one_pos)
  let p : ℂ → ℂ := fun w ↦
    (Complex.exp ((δ : ℂ) * Complex.I) * h w - (Real.sin δ : ℂ) * Complex.I) /
      (Real.cos δ : ℂ)
  have hp_norm : Complex.IsNormalizedCaratheodory p := by
    rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
    refine ⟨⟨(((differentiableOn_const _).mul hh0.differentiableOn).sub
        (differentiableOn_const _)).div_const _, fun w hw ↦ ?_⟩, ?_⟩
    · dsimp only [p]
      have him : ((Real.sin δ : ℂ) * Complex.I).re = 0 := by simp
      rw [Complex.div_ofReal_re, Complex.sub_re, him, sub_zero]
      exact div_nonneg (hδ w hw).le hcos_pos.le
    · dsimp only [p]
      have hexp0 : Complex.exp ((δ : ℂ) * Complex.I) - (Real.sin δ : ℂ) * Complex.I =
          (Real.cos δ : ℂ) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [hh0.map_zero, mul_one, hexp0, div_self (Complex.ofReal_ne_zero.mpr hcos_pos.ne')]
  obtain ⟨ω, hω_diff, _, hω_norm, hp_eq⟩ :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mp hp_norm
  let c : ℂ := Complex.exp (-(2 * (δ : ℂ) * Complex.I))
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    rw [Complex.norm_exp]
    simp
  have hω_lt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ω w‖ < 1 :=
    fun w hw ↦ (hω_norm w hw).trans_lt (mem_ball_zero_iff.mp hw)
  have h1ω_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - ω w ≠ 0 :=
    fun w hw ↦ (isUnit_one_sub_of_norm_lt_one (hω_lt w hw)).ne_zero
  have h1cω_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 + c * ω w ≠ 0 := by
    intro w hw h0
    have hnorm : ‖c * ω w‖ < 1 := by
      rw [norm_mul, hc_norm, one_mul]
      exact hω_lt w hw
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hh_rep : Set.EqOn h (fun w ↦ (1 + c * ω w) / (1 - ω w)) (Metric.ball 0 1) := by
    intro w hw
    have hexp_euler : Complex.exp ((δ : ℂ) * Complex.I) =
        (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hneg_add : (δ : ℂ) * Complex.I + -(2 * (δ : ℂ) * Complex.I) =
        ((-δ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hexp_conj : Complex.exp ((δ : ℂ) * Complex.I) * c =
        (Real.cos δ : ℂ) - (Real.sin δ : ℂ) * Complex.I := by
      dsimp [c]
      rw [← Complex.exp_add, hneg_add, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have h1 : Complex.exp ((δ : ℂ) * Complex.I) * h w =
        (Real.cos δ : ℂ) * ((1 + ω w) / (1 - ω w)) + (Real.sin δ : ℂ) * Complex.I := by
      have hdiv := congrArg (fun u : ℂ ↦ u * (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * Complex.I)
        (hp_eq w hw)
      dsimp only [p] at hdiv
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hcos_pos.ne'), sub_add_cancel] at hdiv
      exact hdiv.trans (by ring)
    have h1ω := h1ω_ne w hw
    refine mul_left_cancel₀ (Complex.exp_ne_zero ((δ : ℂ) * Complex.I)) ?_
    dsimp only
    rw [h1, mul_div_assoc', mul_div_assoc', eq_div_iff h1ω, add_mul, div_mul_cancel₀ _ h1ω]
    linear_combination -hexp_euler - ω w * hexp_conj
  have hd_eq : deriv h z = (1 + c) * deriv ω z / (1 - ω z) ^ 2 := by
    rw [(hh_rep.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hω_at : HasDerivAt ω (deriv ω z) z :=
      (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hnum : HasDerivAt (fun w ↦ 1 + c * ω w) (c * deriv ω z) z := by
      simpa using (hω_at.const_mul c).const_add 1
    have hden : HasDerivAt (fun w ↦ 1 - ω w) (-deriv ω z) z := by
      simpa using hω_at.const_sub 1
    rw [(hnum.fun_div hden (h1ω_ne z hz)).deriv]
    have h1ω := h1ω_ne z hz
    field_simp [h1ω]
    ring
  have hlog_eq : deriv h z / h z = (1 + c) * deriv ω z / ((1 - ω z) * (1 + c * ω z)) := by
    rw [hd_eq, hh_rep hz]
    have h1ω := h1ω_ne z hz
    have h1cω := h1cω_ne z hz
    field_simp [h1ω, h1cω]
  have hden_ge : Real.cos δ * (1 - ‖ω z‖ ^ 2) ≤ ‖(1 - ω z) * (1 + c * ω z)‖ := by
    have hnorm_eq : ‖Complex.exp ((δ : ℂ) * Complex.I) * (1 - starRingEnd ℂ (ω z)) *
        (1 + c * ω z)‖ = ‖(1 - ω z) * (1 + c * ω z)‖ := by
      have hexp1 : ‖Complex.exp ((δ : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      have hconj : ‖1 - starRingEnd ℂ (ω z)‖ = ‖1 - ω z‖ := by
        rw [← Complex.norm_conj, map_sub, map_one, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
      rw [norm_mul, norm_mul, hexp1, one_mul, hconj, norm_mul]
    rw [← re_rotated_moebius_denom_identity δ (ω z), ← hnorm_eq]
    exact Complex.re_le_norm _
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hω_diff
    (fun w hw ↦ mem_ball_zero_iff.mpr (hω_lt w hw)) hz
  have h1ω2_pos : 0 < 1 - ‖ω z‖ ^ 2 := by nlinarith [hω_lt z hz, norm_nonneg (ω z)]
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hderiv_le : ‖deriv ω z‖ ≤ (1 - ‖ω z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
    rw [div_le_div_iff₀ h1ω2_pos h1z2_pos, one_mul] at hsp
    exact (le_div_iff₀ h1z2_pos).mpr hsp
  have hdiv_le : ‖deriv h z / h z‖ ≤ 2 / (1 - ‖z‖ ^ 2) := by
    rw [hlog_eq, norm_div, norm_mul, norm_one_add_exp_neg_two_mul_I, abs_of_pos hcos_pos]
    calc 2 * Real.cos δ * ‖deriv ω z‖ / ‖(1 - ω z) * (1 + c * ω z)‖
        ≤ 2 * Real.cos δ * ((1 - ‖ω z‖ ^ 2) / (1 - ‖z‖ ^ 2)) /
            (Real.cos δ * (1 - ‖ω z‖ ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hderiv_le (by positivity))
            (mul_pos hcos_pos h1ω2_pos) hden_ge
      _ = 2 / (1 - ‖z‖ ^ 2) := by field_simp [hcos_pos.ne', h1ω2_pos.ne', h1z2_pos.ne']
  rw [← hr, mul_div_assoc, norm_mul]
  calc ‖z‖ * ‖deriv h z / h z‖
      ≤ ‖z‖ * (2 / (1 - ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg z)
    _ = 2 * ‖z‖ / (1 - ‖z‖ ^ 2) := by ring

private lemma norm_sub_sq_le_mul_norm_one_sub {w : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hw : ‖w‖ ≤ r) : ‖w - (r : ℂ) ^ 2‖ ≤ r * ‖1 - w‖ := by
  have hns : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hdiff : (r * ‖1 - w‖) ^ 2 - ‖w - (r : ℂ) ^ 2‖ ^ 2 = (1 - r ^ 2) * (r ^ 2 - ‖w‖ ^ 2) := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hns]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hprod : 0 ≤ (1 - r ^ 2) * (r ^ 2 - ‖w‖ ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg w])
  have hsq_le : ‖w - (r : ℂ) ^ 2‖ ^ 2 ≤ (r * ‖1 - w‖) ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr0 (norm_nonneg _))).mp hsq_le

/-- Sharp logarithmic-derivative disc bound on $\mathcal{K}(0, \gamma)$: for every
`k ∈ IsKaplanZero γ` and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r`,
`‖z * deriv k z / k z - ((γ * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ)‖ ≤ γ * r / (1 - r ^ 2)`. -/
theorem norm_mul_deriv_div_sub_le_of_isKaplanZero {γ : ℝ} {k : ℂ → ℂ} (hk : IsKaplanZero γ k)
    {r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hr : ‖z‖ = r) :
    ‖z * deriv k z / k z - ((γ * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ)‖ ≤ γ * r / (1 - r ^ 2) := by
  have hk_diff : DifferentiableOn ℂ (deriv k) (Metric.ball 0 1) :=
    hk.isNormalizedFromOne.differentiableOn.deriv isOpen_ball
  rcases hk.nonneg.eq_or_lt with rfl | hγ
  · let g : ℂ → ℂ := fun w ↦ -(w * deriv k w / k w)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      ((differentiableOn_id.mul hk_diff).div hk.isNormalizedFromOne.differentiableOn
        fun _ hw ↦ hk.ne_zero hw).neg
    have hg_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, (g w).re ≤ (0 : ℂ).re := fun w hw ↦ by
      have hre := hk.re_ge hw
      norm_num at hre
      simp only [g, Complex.neg_re, Complex.zero_re]
      linarith
    have hconst := Complex.eqOn_const_of_differentiableOn_re_le hg_diff (by simp [g]) hg_le hz
    dsimp only [g, Function.const_apply] at hconst
    simp [neg_eq_zero.mp hconst]
  · let q : ℂ → ℂ := fun w ↦ 1 + ((2 / γ : ℝ) : ℂ) * (w * deriv k w / k w)
    have hq_norm : Complex.IsNormalizedCaratheodory q := by
      rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
      refine ⟨⟨(differentiableOn_const 1).add ((differentiableOn_const _).mul
          ((differentiableOn_id.mul hk_diff).div hk.isNormalizedFromOne.differentiableOn
            fun _ hw ↦ hk.ne_zero hw)), fun w hw ↦ ?_⟩, by simp [q]⟩
      dsimp only [q]
      rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
      have hmul : -1 ≤ (2 / γ) * (w * deriv k w / k w).re := by
        calc -1 = (2 / γ) * -(γ / 2) := by field_simp [hγ.ne']
          _ ≤ (2 / γ) * (w * deriv k w / k w).re :=
            mul_le_mul_of_nonneg_left (hk.re_ge hw) (div_nonneg zero_le_two hγ.le)
      linarith
    obtain ⟨ω, _, _, hω_norm, hq_eq⟩ :=
      Complex.isNormalizedCaratheodory_iff_exists_schwarz.mp hq_norm
    have hωz_le : ‖ω z‖ ≤ r := hr ▸ hω_norm z hz
    have hr0 : 0 ≤ r := hr ▸ norm_nonneg z
    have hr1 : r < 1 := hr ▸ mem_ball_zero_iff.mp hz
    have h1ω_ne : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (hωz_le.trans_lt hr1)).ne_zero
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hlog_eq : z * deriv k z / k z = (γ : ℂ) * ω z / (1 - ω z) := by
      have hqz := hq_eq z hz
      dsimp only [q] at hqz
      have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
      have h2γ : ((2 / γ : ℝ) : ℂ) ≠ 0 := by
        push_cast
        exact div_ne_zero two_ne_zero hγC
      have hsub : ((2 / γ : ℝ) : ℂ) * (z * deriv k z / k z) = (1 + ω z) / (1 - ω z) - 1 :=
        eq_sub_of_add_eq' hqz
      apply mul_left_cancel₀ h2γ
      rw [hsub]
      push_cast
      field_simp [hγC, h1ω_ne]
      ring
    have hdiff_eq : z * deriv k z / k z - ((γ * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ) =
        (γ : ℂ) * ((ω z - (r : ℂ) ^ 2) / ((1 - ω z) * ((1 - r ^ 2 : ℝ) : ℂ))) := by
      rw [hlog_eq]
      have h1r2C : 1 - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1r2_pos.ne'
      push_cast
      field_simp [h1ω_ne, h1r2C]
      ring
    rw [hdiff_eq, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le,
      Complex.norm_real, Real.norm_of_nonneg h1r2_pos.le]
    have h1ω_pos : 0 < ‖1 - ω z‖ := norm_pos_iff.mpr h1ω_ne
    calc γ * (‖ω z - (r : ℂ) ^ 2‖ / (‖1 - ω z‖ * (1 - r ^ 2)))
        ≤ γ * ((r * ‖1 - ω z‖) / (‖1 - ω z‖ * (1 - r ^ 2))) := by
          gcongr
          exact norm_sub_sq_le_mul_norm_one_sub hr0 hr1 hωz_le
      _ = γ * r / (1 - r ^ 2) := by field_simp [h1ω_pos.ne', h1r2_pos.ne']

/-- Pre-Schwarzian disc bound on `IsDerivInKaplan α β`: for every `f ∈ IsDerivInKaplan α β` and
`z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r`,
`‖1 + z * deriv (deriv f) z / deriv f z - (((1 + (β - α - 1) * r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ)‖`
is at most `(α + β) * r / (1 - r ^ 2)`. -/
theorem norm_one_add_mul_deriv_deriv_div_sub_le_of_isDerivInKaplan {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsDerivInKaplan α β f) {r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hr : ‖z‖ = r) :
    ‖1 + z * deriv (deriv f) z / deriv f z -
        (((1 + (β - α - 1) * r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ)‖ ≤
      (α + β) * r / (1 - r ^ 2) := by
  have hr1 : r < 1 := hr ▸ mem_ball_zero_iff.mp hz
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr ▸ norm_nonneg z]
  have h1r2C : 1 - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1r2
  obtain ⟨-, hαβ, hbody⟩ := hf.isKaplan
  split_ifs at hbody with h0
  · subst h0
    have hid : 1 + z * deriv (deriv f) z / deriv f z -
        (((1 + (β - 0 - 1) * r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ) =
        z * deriv (deriv f) z / deriv f z - ((β * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ) := by
      push_cast
      field_simp [h1r2C]
      ring
    rw [hid, zero_add]
    exact norm_mul_deriv_div_sub_le_of_isKaplanZero hbody hz hr
  · obtain ⟨h₁, h₂, hh₁, hh₂, hprod⟩ := hbody
    obtain ⟨hα_pos, hh₁_norm, hh₁_ne, h, hh, _, hlog₁⟩ := hh₁
    have hd2_eq : deriv (deriv f) z = deriv h₁ z * h₂ z + h₁ z * deriv h₂ z := by
      rw [((Set.EqOn.eventuallyEq_of_mem hprod (isOpen_ball.mem_nhds hz))).deriv_eq]
      have hd₁ : HasDerivAt h₁ (deriv h₁ z) z :=
        (hh₁_norm.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hd₂ : HasDerivAt h₂ (deriv h₂ z) z :=
        (hh₂.isNormalizedFromOne.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hz)).hasDerivAt
      exact (hd₁.fun_mul hd₂).deriv
    have hlog_split : z * deriv (deriv f) z / deriv f z =
        z * deriv h₁ z / h₁ z + z * deriv h₂ z / h₂ z := by
      rw [hd2_eq, hprod z hz]
      have h1z := hh₁_ne z hz
      have h2z := hh₂.ne_zero hz
      field_simp [h1z, h2z]
    have hid : 1 + z * deriv (deriv f) z / deriv f z -
        (((1 + (β - α - 1) * r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ) =
        z * deriv h₁ z / h₁ z +
          (z * deriv h₂ z / h₂ z - (((β - α) * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ)) := by
      rw [hlog_split]
      push_cast
      field_simp [h1r2C]
      ring
    have hb₁ : ‖z * deriv h₁ z / h₁ z‖ ≤ 2 * α * r / (1 - r ^ 2) := by
      rw [hlog₁ z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
      calc α * ‖z * deriv h z / h z‖
          ≤ α * (2 * r / (1 - r ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (norm_mul_deriv_div_le_of_isRotatedCaratheodory hh hz hr) hα_pos.le
        _ = 2 * α * r / (1 - r ^ 2) := by ring
    rw [hid]
    calc ‖z * deriv h₁ z / h₁ z +
            (z * deriv h₂ z / h₂ z - (((β - α) * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ))‖
        ≤ ‖z * deriv h₁ z / h₁ z‖ +
            ‖z * deriv h₂ z / h₂ z - (((β - α) * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ 2 * α * r / (1 - r ^ 2) + (β - α) * r / (1 - r ^ 2) :=
          add_le_add hb₁ (norm_mul_deriv_div_sub_le_of_isKaplanZero hh₂ hz hr)
      _ = (α + β) * r / (1 - r ^ 2) := by ring

/-- Sharp real-part upper bound for `1 + z * f''(z) / f'(z)` on `IsDerivInKaplan α β`: for every
`f ∈ IsDerivInKaplan α β` and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r`,
`(1 + z * deriv (deriv f) z / deriv f z).re` is at most
`(1 + (α + β) * r + (β - α - 1) * r ^ 2) / (1 - r ^ 2)`. -/
theorem re_one_add_mul_deriv_deriv_div_le_of_isDerivInKaplan {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsDerivInKaplan α β f) {r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hr : ‖z‖ = r) :
    (1 + z * deriv (deriv f) z / deriv f z).re ≤
      (1 + (α + β) * r + (β - α - 1) * r ^ 2) / (1 - r ^ 2) := by
  have hnorm := norm_one_add_mul_deriv_deriv_div_sub_le_of_isDerivInKaplan hf hz hr
  have hre : (1 + z * deriv (deriv f) z / deriv f z -
      (((1 + (β - α - 1) * r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ)).re ≤
      ‖1 + z * deriv (deriv f) z / deriv f z -
        (((1 + (β - α - 1) * r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ)‖ :=
    Complex.re_le_norm _
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  have hsum : (1 + (β - α - 1) * r ^ 2) / (1 - r ^ 2) + (α + β) * r / (1 - r ^ 2) =
      (1 + (α + β) * r + (β - α - 1) * r ^ 2) / (1 - r ^ 2) := by ring
  linarith

end KaplanDistortion

/-! ### Radius polynomial $\Phi_2$, unique root $R_{\alpha,\beta,\mathrm{Co}(A)}$, and extremal -/

section KaplanRadiusAndExtremal

/-- The radius polynomial
$$\Phi_2(r) = (A + 3 + 2\alpha - 2\beta) r^2 - 2(A + 1 + \alpha + \beta) r + A - 1$$
governing the sharp radius of concavity of $\mathcal{K}(\alpha, \beta)$ (Theorem 3.1,
`main.tex:L281-L287`). -/
def kaplanPhi2 (A α β r : ℝ) : ℝ :=
  (A + 3 + 2 * α - 2 * β) * r ^ 2 - 2 * (A + 1 + α + β) * r + A - 1

/-- Definitional unfolding of `kaplanPhi2`. -/
theorem kaplanPhi2_def (A α β r : ℝ) :
    kaplanPhi2 A α β r =
      (A + 3 + 2 * α - 2 * β) * r ^ 2 - 2 * (A + 1 + α + β) * r + A - 1 := by rfl

/-- Simp characterization of `kaplanPhi2`. -/
@[simp, grind =]
theorem kaplanPhi2_apply (A α β r : ℝ) :
    kaplanPhi2 A α β r =
      (A + 3 + 2 * α - 2 * β) * r ^ 2 - 2 * (A + 1 + α + β) * r + A - 1 := by rfl

/-- The radius of concavity $R_{\alpha,\beta,\mathrm{Co}(A)}$ defined as the infimum of roots of
`kaplanPhi2 A α β` in `Set.Ioo 0 1` (Theorem 3.1, `main.tex:L281-L287`). -/
noncomputable def kaplanRadius (A α β : ℝ) : ℝ :=
  sInf {r ∈ Set.Ioo 0 1 | kaplanPhi2 A α β r = 0}

/-- Definitional unfolding of `kaplanRadius`. -/
theorem kaplanRadius_def (A α β : ℝ) :
    kaplanRadius A α β = sInf {r ∈ Set.Ioo 0 1 | kaplanPhi2 A α β r = 0} := by rfl

/-- Existence, uniqueness, least-root property, and sign-splitting of `kaplanRadius A α β` on
`Set.Ioo 0 1` for every `1 < A`, `0 ≤ α`, and `α ≤ β` (including `α = β = 0`). -/
theorem kaplanRadius_spec {A α β : ℝ} (hA : 1 < A) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    kaplanRadius A α β ∈ Set.Ioo 0 1 ∧
      IsLeast {r ∈ Set.Ioo 0 1 | kaplanPhi2 A α β r = 0} (kaplanRadius A α β) ∧
      (∀ r ∈ Set.Ioo 0 1, kaplanPhi2 A α β r = 0 ↔ r = kaplanRadius A α β) ∧
      (∀ r ∈ Set.Ico 0 (kaplanRadius A α β), 0 < kaplanPhi2 A α β r) ∧
      ∀ r ∈ Set.Ioo (kaplanRadius A α β) 1, kaplanPhi2 A α β r < 0 := by
  rcases (hα.trans hαβ).eq_or_lt with rfl | hβ
  · have hα0 : α = 0 := le_antisymm hαβ hα
    subst hα0
    have hA3 : 0 < A + 3 := by linarith
    let r₀ : ℝ := (A - 1) / (A + 3)
    have hr₀ : r₀ ∈ Set.Ioo 0 1 :=
      ⟨div_pos (sub_pos.mpr hA) hA3, (div_lt_one hA3).mpr (by linarith)⟩
    have hfac : ∀ r : ℝ, kaplanPhi2 A 0 0 r = ((A + 3) * r - (A - 1)) * (r - 1) := fun r ↦ by
      dsimp [kaplanPhi2]
      ring
    have huniq : ∀ r ∈ Set.Ioo 0 1, kaplanPhi2 A 0 0 r = 0 ↔ r = r₀ := by
      intro r hr
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ (eq_div_iff hA3.ne').mpr (by linarith))
        (fun h2 ↦ absurd h2 hr.2.ne), fun h ↦ Or.inl ?_⟩
      dsimp [r₀] at h
      rw [h, mul_div_cancel₀ _ hA3.ne']
    have hset : {r ∈ Set.Ioo 0 1 | kaplanPhi2 A 0 0 r = 0} = {r₀} := by
      ext r
      simp only [Set.mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ (huniq r h.1).mp h.2, fun h ↦ h ▸ ⟨hr₀, (huniq r₀ hr₀).mpr rfl⟩⟩
    have hR_eq : kaplanRadius A 0 0 = r₀ := by rw [kaplanRadius_def, hset, csInf_singleton]
    rw [hR_eq]
    refine ⟨hr₀, hset ▸ isLeast_singleton, huniq, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hfac]
      have hlt := (lt_div_iff₀ hA3).mp hr.2
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith [hr.2.trans hr₀.2])
    · rw [hfac]
      have hgt := (div_lt_iff₀ hA3).mp hr.1
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith [hr.2])
  · have ha : 0 < (A + 3 + 2 * α - 2 * β) * 0 ^ 2 + (-2 * (A + 1 + α + β)) * 0 + (A - 1) := by
      linarith
    have hb : (A + 3 + 2 * α - 2 * β) * 1 ^ 2 + (-2 * (A + 1 + α + β)) * 1 + (A - 1) < 0 := by
      linarith
    have hquad : (fun r ↦ (A + 3 + 2 * α - 2 * β) * r ^ 2 + (-2 * (A + 1 + α + β)) * r +
        (A - 1)) = kaplanPhi2 A α β := funext fun r ↦ by
      dsimp [kaplanPhi2]
      ring
    obtain ⟨r₀, hr₀, hleast, huniq, hpos, hneg⟩ :=
      exists_unique_isLeast_root_Ioo_quadratic zero_lt_one ha hb
    rw [hquad] at hleast huniq hpos hneg
    rw [kaplanRadius_def, hleast.csInf_eq]
    exact ⟨hr₀, hleast, huniq, hpos, fun r hr ↦ hneg r ⟨hr.1, hr.2.le⟩⟩

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_add_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : -z.re < 1 := by
    simpa using (Complex.re_le_norm (-z)).trans_lt (by simpa using mem_ball_zero_iff.mp hz)
  simp only [Complex.add_re, Complex.one_re]
  linarith

private lemma hasDerivAt_one_sub_cpow {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (c : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) ^ c) (-c * (1 - z) ^ (c - 1)) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
  exact (hsub.cpow_const (one_sub_mem_slitPlane_of_mem_ball hz)).congr_deriv (by ring)

private lemma hasDerivAt_one_add_cpow {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (c : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (1 + w) ^ c) (c * (1 + z) ^ (c - 1)) z := by
  have hadd : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by simpa using (hasDerivAt_id z).const_add 1
  exact (hadd.cpow_const (one_add_mem_slitPlane_of_mem_ball hz)).congr_deriv (by ring)

/-- Complex differentiability of `z ↦ (1 - z) ^ α / (1 + z) ^ β` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_kaplanExtremalDeriv (α β : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ((1 - z) ^ (α : ℂ)) / ((1 + z) ^ (β : ℂ)))
      (Metric.ball 0 1) := fun _ hz ↦
  ((hasDerivAt_one_sub_cpow hz (α : ℂ)).differentiableAt.div
    (hasDerivAt_one_add_cpow hz (β : ℂ)).differentiableAt
    (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.slitPlane_ne_zero
        (one_add_mem_slitPlane_of_mem_ball hz))))).differentiableWithinAt

/-- Existence of the holomorphic primitive `F` on `Metric.ball (0 : ℂ) 1` with `F 0 = 0` and
derivative `(1 - z) ^ α / (1 + z) ^ β`. -/
theorem exists_kaplanExtremal (α β : ℝ) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt F (((1 - z) ^ (α : ℂ)) / ((1 + z) ^ (β : ℂ))) z := by
  obtain ⟨F₀, hF₀⟩ := (differentiableOn_kaplanExtremalDeriv α β).isExactOn_ball
  exact ⟨fun z ↦ F₀ z - F₀ 0, sub_self _, fun z hz ↦ (hF₀ z hz).sub_const (F₀ 0)⟩

/-- The rotated extremal function $f_{\alpha,\beta}$ normalized by $f_{\alpha,\beta}(0) = 0$ and
$f_{\alpha,\beta}'(z) = (1 - z)^\alpha / (1 + z)^\beta$ on `Metric.ball (0 : ℂ) 1` (Theorem 3.1,
`main.tex:L281-L287`). -/
noncomputable def kaplanExtremal (α β : ℝ) : ℂ → ℂ :=
  (exists_kaplanExtremal α β).choose

/-- `kaplanExtremal α β` vanishes at the origin. -/
theorem kaplanExtremal_zero (α β : ℝ) : kaplanExtremal α β 0 = 0 :=
  (exists_kaplanExtremal α β).choose_spec.1

/-- Complex derivative of `kaplanExtremal α β` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_kaplanExtremal (α β : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (kaplanExtremal α β) (((1 - z) ^ (α : ℂ)) / ((1 + z) ^ (β : ℂ))) z :=
  (exists_kaplanExtremal α β).choose_spec.2 z hz

/-- Formula for `deriv (kaplanExtremal α β) z` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_kaplanExtremal (α β : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (kaplanExtremal α β) z = ((1 - z) ^ (α : ℂ)) / ((1 + z) ^ (β : ℂ)) :=
  (hasDerivAt_kaplanExtremal α β hz).deriv

/-- The Cayley Möbius map `z ↦ (1 - z) / (1 + z)` belongs to `IsRotatedCaratheodory`. -/
theorem isRotatedCaratheodory_one_sub_div_one_add :
    IsRotatedCaratheodory (fun z : ℂ ↦ (1 - z) / (1 + z)) := by
  have h1pz_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 :=
    fun _ hz ↦ Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
  refine ⟨⟨((differentiableOn_const 1).sub differentiableOn_id).div
      ((differentiableOn_const 1).add differentiableOn_id) h1pz_ne, by simp⟩, 0,
    fun z hz ↦ ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hneg_ball : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hre := Complex.re_one_add_div_one_sub_ge hneg_ball
  have hnorm : ‖-z‖ < 1 := mem_ball_zero_iff.mp hneg_ball
  have hpos : 0 < (1 - ‖-z‖) / (1 + ‖-z‖) :=
    div_pos (sub_pos.mpr hnorm) (by linarith [norm_nonneg (-z)])
  have heq : (1 + -z) / (1 - -z) = (1 - z) / (1 + z) := by ring
  rw [heq] at hre
  exact hpos.trans_le hre

/-- For `0 < α`, the power factor `z ↦ (1 - z) ^ α * (1 + z) ^ (-α)` belongs to
`IsKaplanPower α`. -/
theorem isKaplanPower_extremal_factor {α : ℝ} (hα : 0 < α) :
    IsKaplanPower α (fun z : ℂ ↦ (1 - z) ^ (α : ℂ) * (1 + z) ^ (-(α : ℂ))) := by
  let h₁ : ℂ → ℂ := fun z ↦ (1 - z) ^ (α : ℂ) * (1 + z) ^ (-(α : ℂ))
  let h : ℂ → ℂ := fun z ↦ (1 - z) / (1 + z)
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 :=
    fun _ hz ↦ Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  have h1pz_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 :=
    fun _ hz ↦ Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
  have hh₁_at : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt h₁
      ((-(α : ℂ) * (1 - z) ^ ((α : ℂ) - 1)) * (1 + z) ^ (-(α : ℂ)) +
        (1 - z) ^ (α : ℂ) * (-(α : ℂ) * (1 + z) ^ (-(α : ℂ) - 1))) z :=
    fun z hz ↦ (hasDerivAt_one_sub_cpow hz (α : ℂ)).fun_mul (hasDerivAt_one_add_cpow hz (-(α : ℂ)))
  have hh_at : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt h (-2 / (1 + z) ^ 2) z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    have hadd : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by simpa using (hasDerivAt_id z).const_add 1
    exact (hsub.fun_div hadd (h1pz_ne z hz)).congr_deriv (by ring)
  have hh_rot : IsRotatedCaratheodory h := isRotatedCaratheodory_one_sub_div_one_add
  refine ⟨hα, ⟨fun z hz ↦ (hh₁_at z hz).differentiableAt.differentiableWithinAt, by simp⟩,
    fun z hz ↦ mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (h1z_ne z hz)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (h1pz_ne z hz))),
    h, hh_rot, fun z hz ↦ hh_rot.ne_zero hz, fun z hz ↦ ?_⟩
  rw [(hh₁_at z hz).deriv, (hh_at z hz).deriv,
    Complex.cpow_sub _ _ (h1z_ne z hz), Complex.cpow_sub _ _ (h1pz_ne z hz)]
  simp only [Complex.cpow_one]
  dsimp only [h₁, h]
  have ha : (1 - z) ^ (α : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (h1z_ne z hz))
  have hb : (1 + z) ^ (-(α : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (h1pz_ne z hz))
  have h1z := h1z_ne z hz
  have h1pz := h1pz_ne z hz
  field_simp [ha, hb, h1z, h1pz]
  ring

/-- For `0 ≤ γ`, the factor `z ↦ (1 + z) ^ (-γ)` belongs to `IsKaplanZero γ`. -/
theorem isKaplanZero_extremal_factor {γ : ℝ} (hγ : 0 ≤ γ) :
    IsKaplanZero γ (fun z : ℂ ↦ (1 + z) ^ (-(γ : ℂ))) := by
  have h1pz_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 :=
    fun _ hz ↦ Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
  refine ⟨⟨fun z hz ↦
      (hasDerivAt_one_add_cpow hz (-(γ : ℂ))).differentiableAt.differentiableWithinAt, by simp⟩,
    fun z hz ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (h1pz_ne z hz)), fun z hz ↦ ?_⟩
  rw [(hasDerivAt_one_add_cpow hz (-(γ : ℂ))).deriv, Complex.cpow_sub _ _ (h1pz_ne z hz)]
  simp only [Complex.cpow_one]
  have hb : (1 + z) ^ (-(γ : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (h1pz_ne z hz))
  have h1pz := h1pz_ne z hz
  have hlog_eq : z * (-(γ : ℂ) * ((1 + z) ^ (-(γ : ℂ)) / (1 + z))) / (1 + z) ^ (-(γ : ℂ)) =
      -((γ : ℂ) * (z / (1 + z))) := by field_simp [hb, h1pz]
  rw [hlog_eq, Complex.neg_re, Complex.re_ofReal_mul]
  have hneg_ball : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hre_ge := Complex.re_one_add_div_one_sub_ge hneg_ball
  have hid_div : (1 + -z) / (1 - -z) = 1 - 2 * (z / (1 + z)) := by
    field_simp [h1pz]
    ring
  rw [hid_div] at hre_ge
  have hre2 : (1 - (2 : ℂ) * (z / (1 + z))).re = 1 - 2 * (z / (1 + z)).re := by simp
  rw [hre2] at hre_ge
  have hpos : 0 ≤ (1 - ‖-z‖) / (1 + ‖-z‖) :=
    div_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hneg_ball).le) (by positivity)
  have hdiv_le : (z / (1 + z)).re ≤ 1 / 2 := by linarith
  nlinarith

/-- For every `0 ≤ α` and `α ≤ β`, `kaplanExtremal α β` belongs to `IsDerivInKaplan α β`. -/
theorem isDerivInKaplan_kaplanExtremal {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    IsDerivInKaplan α β (kaplanExtremal α β) := by
  have hf_norm : Complex.IsNormalizedAnalytic (kaplanExtremal α β) := by
    rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨fun z hz ↦ (hasDerivAt_kaplanExtremal α β hz).differentiableAt.differentiableWithinAt,
      kaplanExtremal_zero α β, ?_⟩
    rw [deriv_kaplanExtremal α β (mem_ball_self one_pos)]
    simp
  refine ⟨hf_norm, hα, hαβ, ?_⟩
  split_ifs with h0
  · subst h0
    refine (isKaplanZero_extremal_factor (by linarith)).congr fun z hz ↦ ?_
    rw [deriv_kaplanExtremal 0 β hz, Complex.ofReal_zero, Complex.cpow_zero, one_div,
      ← Complex.cpow_neg]
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
    refine ⟨fun z : ℂ ↦ (1 - z) ^ (α : ℂ) * (1 + z) ^ (-(α : ℂ)),
      fun z : ℂ ↦ (1 + z) ^ (-((β - α : ℝ) : ℂ)),
      isKaplanPower_extremal_factor hα_pos, isKaplanZero_extremal_factor (by linarith),
      fun z hz ↦ ?_⟩
    have h1pz_ne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
    have hexp_sum : -(α : ℂ) + -((β - α : ℝ) : ℂ) = -(β : ℂ) := by
      push_cast
      ring
    rw [deriv_kaplanExtremal α β hz, mul_assoc, ← Complex.cpow_add _ _ h1pz_ne,
      hexp_sum, Complex.cpow_neg, div_eq_mul_inv]

/-- Exact radial evaluation and strict negativity of
`(concavityFun A (kaplanExtremal α β) (-(r : ℂ))).re` for `r ∈ Set.Ioo (kaplanRadius A α β) 1`
when `1 < A`, `0 ≤ α`, and `α ≤ β`. -/
theorem re_concavityFun_kaplanExtremal_neg_ofReal_lt_zero {A α β r : ℝ} (hA : 1 < A) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hr : r ∈ Set.Ioo (kaplanRadius A α β) 1) :
    (concavityFun A (kaplanExtremal α β) (-(r : ℂ))).re =
        kaplanPhi2 A α β r / ((A - 1) * (1 - r ^ 2)) ∧
      (concavityFun A (kaplanExtremal α β) (-(r : ℂ))).re < 0 := by
  have hspec := kaplanRadius_spec hA hα hαβ
  have hr_pos : 0 < r := hspec.1.1.trans hr.1
  have hz : -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr.2
  have hd_eqOn : Set.EqOn (deriv (kaplanExtremal α β))
      (fun w : ℂ ↦ ((1 - w) ^ (α : ℂ)) / ((1 + w) ^ (β : ℂ))) (Metric.ball 0 1) :=
    fun w hw ↦ deriv_kaplanExtremal α β hw
  have h1z_ne : 1 - -(r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  have h1pz_ne : 1 + -(r : ℂ) ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
  have hden_ne : (1 + -(r : ℂ)) ^ (β : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1pz_ne)
  have hd2_at : HasDerivAt (fun w : ℂ ↦ ((1 - w) ^ (α : ℂ)) / ((1 + w) ^ (β : ℂ)))
      (((-(α : ℂ) * (1 - -(r : ℂ)) ^ ((α : ℂ) - 1)) * (1 + -(r : ℂ)) ^ (β : ℂ) -
          (1 - -(r : ℂ)) ^ (α : ℂ) * ((β : ℂ) * (1 + -(r : ℂ)) ^ ((β : ℂ) - 1))) /
        ((1 + -(r : ℂ)) ^ (β : ℂ)) ^ 2) (-(r : ℂ)) :=
    (hasDerivAt_one_sub_cpow hz (α : ℂ)).fun_div (hasDerivAt_one_add_cpow hz (β : ℂ)) hden_ne
  have hd2_eq : deriv (deriv (kaplanExtremal α β)) (-(r : ℂ)) =
      ((-(α : ℂ) * (1 - -(r : ℂ)) ^ ((α : ℂ) - 1)) * (1 + -(r : ℂ)) ^ (β : ℂ) -
        (1 - -(r : ℂ)) ^ (α : ℂ) * ((β : ℂ) * (1 + -(r : ℂ)) ^ ((β : ℂ) - 1))) /
      ((1 + -(r : ℂ)) ^ (β : ℂ)) ^ 2 := by
    rw [(hd_eqOn.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, hd2_at.deriv]
  have hpre : 1 + (-(r : ℂ)) *
      (deriv (deriv (kaplanExtremal α β)) (-(r : ℂ)) / deriv (kaplanExtremal α β) (-(r : ℂ))) =
      (((1 + α * r / (1 + r) + β * r / (1 - r) : ℝ)) : ℂ) := by
    rw [hd2_eq, deriv_kaplanExtremal α β hz, Complex.cpow_sub _ _ h1z_ne,
      Complex.cpow_sub _ _ h1pz_ne]
    simp only [Complex.cpow_one]
    have ha : (1 - -(r : ℂ)) ^ (α : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1z_ne)
    have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by simpa [sub_neg_eq_add] using h1z_ne
    have h1mr : (1 : ℂ) - (r : ℂ) ≠ 0 := by
      rw [sub_eq_add_neg]
      exact h1pz_ne
    push_cast
    field_simp [ha, hden_ne, h1z_ne, h1pz_ne, h1r, h1mr]
    ring
  have hA1 : A - 1 ≠ 0 := by linarith
  have h1r : 1 + r ≠ 0 := by linarith
  have h1mr : 1 - r ≠ 0 := by linarith [hr.2]
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.2]
  have heq : (concavityFun A (kaplanExtremal α β) (-(r : ℂ))).re =
      kaplanPhi2 A α β r / ((A - 1) * (1 - r ^ 2)) := by
    rw [re_concavityFun_neg_ofReal hr_pos.le hr.2 A (kaplanExtremal α β), hpre, Complex.ofReal_re]
    dsimp only [kaplanPhi2]
    field_simp [hA1, h1r, h1mr, h1r2]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_neg_of_neg_of_pos (hspec.2.2.2.2 r hr) (mul_pos (by linarith) (by nlinarith [hr.2]))

/-- **Sharp radius of concavity of the Kaplan class $\mathcal{K}(\alpha, \beta)$** (Theorem 3.1,
`main.tex:L281-L287`). For every `1 < A`, `0 ≤ α`, and `α ≤ β`, the radius of concavity of
`{f : ℂ → ℂ | IsDerivInKaplan α β f}` is equal to `kaplanRadius A α β`, every
`f ∈ IsDerivInKaplan α β` satisfies `IsConcaveAtRadius` at `kaplanRadius A α β`, and no radius
`r ∈ Set.Ioc (kaplanRadius A α β) 1` is admissible. -/
theorem radiusOfConcavity_derivInKaplan {A α β : ℝ} (hA : 1 < A) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    radiusOfConcavity A {f : ℂ → ℂ | IsDerivInKaplan α β f} = kaplanRadius A α β ∧
      (∀ f : ℂ → ℂ, IsDerivInKaplan α β f → IsConcaveAtRadius A f (kaplanRadius A α β)) ∧
      ∀ r ∈ Set.Ioc (kaplanRadius A α β) 1,
        ¬ ∀ f : ℂ → ℂ, IsDerivInKaplan α β f → IsConcaveAtRadius A f r := by
  have hspec := kaplanRadius_spec hA hα hαβ
  have hconc : ∀ f ∈ {f : ℂ → ℂ | IsDerivInKaplan α β f},
      IsConcaveAtRadius A f (kaplanRadius A α β) := by
    intro f hf
    rw [Set.mem_ofPred_eq] at hf
    refine isConcaveAtRadius_of_upper_bound
      (U := fun s ↦ (1 + (α + β) * s + (β - α - 1) * s ^ 2) / (1 - s ^ 2)) hA hspec.1.2.le
      (fun z hz ↦ hf.deriv_ne_zero (Metric.ball_subset_ball hspec.1.2.le hz))
      (fun z hz ↦ by
        rw [← mul_div_assoc]
        exact re_one_add_mul_deriv_deriv_div_le_of_isDerivInKaplan hf
          (Metric.ball_subset_ball hspec.1.2.le hz) rfl)
      fun s hs ↦ ?_
    have hs1 : s < 1 := hs.2.trans hspec.1.2
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have h1ms : 0 < 1 - s := by linarith
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
    have hphi : 0 < kaplanPhi2 A α β s := hspec.2.2.2.1 s hs
    rw [div_lt_iff₀ h1s2]
    dsimp only [kaplanPhi2] at hphi
    have hid : (A + 1) * (1 - s) * (1 - s ^ 2) -
        2 * (1 + (α + β) * s + (β - α - 1) * s ^ 2) * (1 + s) =
        (1 + s) * ((A + 3 + 2 * α - 2 * β) * s ^ 2 - 2 * (A + 1 + α + β) * s + A - 1) := by ring
    have hpos_rhs : 0 < (1 + s) *
        ((A + 3 + 2 * α - 2 * β) * s ^ 2 - 2 * (A + 1 + α + β) * s + A - 1) :=
      mul_pos h1s hphi
    by_contra hle
    push Not at hle
    have h1 : (A + 1) * (1 - s) * (1 - s ^ 2) =
        2 * (1 + s) * ((A + 1) / 2 * ((1 - s) / (1 + s)) * (1 - s ^ 2)) := by
      field_simp [h1s.ne']
    have h2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (1 + s))
    linarith
  obtain ⟨h1, h2, h3⟩ := radiusOfConcavity_eq_of_extremal_neg_radial hspec.1 le_rfl hconc
    (isDerivInKaplan_kaplanExtremal hα hαβ)
    fun s hs ↦ (re_concavityFun_kaplanExtremal_neg_ofReal_lt_zero hA hα hαβ hs).2
  exact ⟨h1, fun f hf ↦ h2 f hf, fun r hr hall ↦ h3 r hr fun f hf ↦ hall f hf⟩

end KaplanRadiusAndExtremal

/-! ### Counterexamples to the unrotated extremal candidate $z / (1 - z)^{\beta - \alpha}$ -/

section CandidateCounterexamples

/-- For `(α, β) = (0, 3)`, the unrotated candidate `z ↦ z / (1 - z) ^ (3 : ℂ)` has vanishing
derivative at `-1 / 2` and therefore does not belong to `IsDerivInKaplan 0 3`. -/
theorem not_isDerivInKaplan_paperCandidate_zero_three :
    ¬ IsDerivInKaplan 0 3 (fun z : ℂ ↦ z / (1 - z) ^ (3 : ℂ)) := by
  intro hf
  have hz : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h1z_ne : (1 : ℂ) - (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have hev : (fun z : ℂ ↦ z / (1 - z) ^ (3 : ℂ)) =ᶠ[𝓝 (-1 / 2 : ℂ)]
      fun z : ℂ ↦ z / (1 - z) ^ 3 :=
    Filter.Eventually.of_forall fun z ↦ by simp [Complex.cpow_ofNat]
  have hd_rat : HasDerivAt (fun z : ℂ ↦ z / (1 - z) ^ 3)
      ((1 * (1 - (-1 / 2 : ℂ)) ^ 3 - (-1 / 2 : ℂ) * (3 * (1 - (-1 / 2 : ℂ)) ^ 2 * (-1))) /
        ((1 - (-1 / 2 : ℂ)) ^ 3) ^ 2) (-1 / 2 : ℂ) := by
    have hpow : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ 3)
        (3 * (1 - (-1 / 2 : ℂ)) ^ 2 * (-1)) (-1 / 2) := by
      simpa using (((hasDerivAt_id (-1 / 2 : ℂ)).const_sub 1).fun_pow 3)
    exact (hasDerivAt_id (-1 / 2 : ℂ)).fun_div hpow (pow_ne_zero 3 h1z_ne)
  have hd0 : deriv (fun z : ℂ ↦ z / (1 - z) ^ (3 : ℂ)) (-1 / 2 : ℂ) = 0 := by
    rw [hev.deriv_eq, hd_rat.deriv]
    norm_num
  exact hf.deriv_ne_zero hz hd0

/-- For `(α, β) = (0, 1)` and every `1 < A`, the unrotated candidate `z ↦ z / (1 - z)` satisfies
`0 < (concavityFun A (fun z : ℂ ↦ z / (1 - z)) (-(r : ℂ))).re` for all `r ∈ Set.Ioo 0 1`, so it
never violates boundary concavity along the negative real axis. -/
theorem re_concavityFun_paperCandidate_zero_one_pos {A r : ℝ} (hA : 1 < A) (hr : r ∈ Set.Ioo 0 1) :
    0 < (concavityFun A (fun z : ℂ ↦ z / (1 - z)) (-(r : ℂ))).re := by
  have hne : -(r : ℂ) ≠ 1 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [hr.1]
  rw [concavityFun_div_one_sub hA.ne' hne, Complex.re_one_add_div_one_sub_neg_ofReal hr.1.le hr.2]
  exact div_pos (sub_pos.mpr hr.2) (by linarith [hr.1])

/-- Counterexample to the literal hypothesis $f \in \mathcal{K}(\alpha, \beta)$ (rather than
$f' \in \mathcal{K}(\alpha, \beta)$) in Theorem 3.1: for $A = 2$ and $(\alpha, \beta) = (0, 2)$,
the non-constant function $g(z) = (1 + z)^{-2}$ belongs to `IsKaplan 0 2` and has nonvanishing
derivative throughout `Metric.ball 0 1`, yet fails `IsConcaveAtRadius 2 g (kaplanRadius 2 0 2)`
at $z = -1/10$. -/
theorem exists_isKaplan_not_isConcaveAtRadius_kaplanRadius :
    ∃ g : ℂ → ℂ, IsKaplan 0 2 g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z ≠ 0) ∧
      ¬ IsConcaveAtRadius 2 g (kaplanRadius 2 0 2) := by
  let g : ℂ → ℂ := fun z ↦ 1 / (1 + z) ^ 2
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz h0 ↦ by
    have hz' : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [mem_ball_zero_iff, hz', norm_neg, norm_one] at hz
    exact lt_irrefl 1 hz
  have hdg : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g (-2 / (1 + z) ^ 3) z := fun z hz ↦ by
    have hne := h1z z hz
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ 2) (2 * (1 + z) ^ 1 * 1) z := by
      simpa using ((hasDerivAt_id z).const_add (1 : ℂ)).fun_pow 2
    have hdiv := (hasDerivAt_const z (1 : ℂ)).fun_div hpow (pow_ne_zero 2 hne)
    refine hdiv.congr_deriv ?_
    field_simp [hne]
    ring
  have hddg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ -2 / (1 + w) ^ 3) (6 / (1 + z) ^ 4) z := fun z hz ↦ by
    have hne := h1z z hz
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ 3) (3 * (1 + z) ^ 2 * 1) z := by
      simpa using ((hasDerivAt_id z).const_add (1 : ℂ)).fun_pow 3
    have hdiv := (hasDerivAt_const z (-2 : ℂ)).fun_div hpow (pow_ne_zero 3 hne)
    refine hdiv.congr_deriv ?_
    field_simp [hne]
    ring
  have hkap : IsKaplan 0 2 g := by
    refine ⟨le_rfl, by norm_num, ?_⟩
    simp only [↓reduceIte]
    refine ⟨⟨fun z hz ↦ (hdg z hz).differentiableAt.differentiableWithinAt, by simp [g]⟩,
      fun z hz ↦ div_ne_zero one_ne_zero (pow_ne_zero 2 (h1z z hz)), fun z hz ↦ ?_⟩
    have hne := h1z z hz
    rw [(hdg z hz).deriv]
    have hratio : z * (-2 / (1 + z) ^ 3) / g z = -2 + 2 / (1 + z) := by
      dsimp only [g]
      field_simp [hne]
      ring
    rw [hratio, Complex.add_re, Complex.neg_re, Complex.re_ofNat]
    have hdiv_re : (2 / (1 + z)).re = 2 * (1 + z.re) / Complex.normSq (1 + z) := by
      simp [Complex.div_re]
    have hns_lt : Complex.normSq (1 + z) < 2 * (1 + z.re) := by
      have hz_sq : z.re ^ 2 + z.im ^ 2 < 1 := by
        have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hsq : Complex.normSq z < 1 := by
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg z]
        simpa [Complex.normSq_apply, sq] using hsq
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith
    have hns_pos : 0 < Complex.normSq (1 + z) := Complex.normSq_pos.mpr hne
    have h1_lt : (1 : ℝ) < 2 * (1 + z.re) / Complex.normSq (1 + z) := by
      rw [one_lt_div hns_pos]
      exact hns_lt
    linarith [hdiv_re]
  have hdne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z ≠ 0 := fun z hz ↦ by
    rw [(hdg z hz).deriv]
    exact div_ne_zero (by norm_num) (pow_ne_zero 3 (h1z z hz))
  refine ⟨g, hkap, hdne, fun hconc ↦ ?_⟩
  have hspec := kaplanRadius_spec (A := 2) (α := 0) (β := 2) (by norm_num) le_rfl (by norm_num)
  have hr_lt : (1 / 10 : ℝ) < kaplanRadius 2 0 2 := by
    by_contra hle
    push Not at hle
    have hphi_pos : 0 < kaplanPhi2 2 0 2 (1 / 10) := by
      rw [kaplanPhi2_apply]
      norm_num
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hphi_pos.ne' (heq ▸ hspec.2.1.1.2)
    · exact absurd (hspec.2.2.2.2 (1 / 10) ⟨hlt, by norm_num⟩) (not_lt_of_gt hphi_pos)
  let z₀ : ℂ := -((1 / 10 : ℝ) : ℂ)
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) (kaplanRadius 2 0 2) := by
    rw [mem_ball_zero_iff]
    simpa [z₀] using hr_lt
  have hz₀_unit : z₀ ∈ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball hspec.1.2.le hz₀_ball
  have hpos := hconc.re_concavityFun_pos hz₀_ball
  have hd1 : deriv g z₀ = -2 / (1 + z₀) ^ 3 := (hdg z₀ hz₀_unit).deriv
  have hd2 : deriv (deriv g) z₀ = 6 / (1 + z₀) ^ 4 := by
    have hev : deriv g =ᶠ[𝓝 z₀] fun w ↦ -2 / (1 + w) ^ 3 := by
      filter_upwards [isOpen_ball.mem_nhds hz₀_unit] with w hw
      exact (hdg w hw).deriv
    rw [hev.deriv_eq, (hddg z₀ hz₀_unit).deriv]
  have hval : (concavityFun 2 g z₀).re = -7 / 33 := by
    rw [concavityFun_apply, hd1, hd2]
    dsimp only [z₀]
    norm_num [Complex.div_re, Complex.normSq_apply]
  linarith

end CandidateCounterexamples

end Papers.arxiv_2408_15544
