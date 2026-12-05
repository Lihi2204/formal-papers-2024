module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Moving-Boundary Geometry, Operators, Boundary Conditions, and Witnesses (`arXiv:2406.18793`)

Moving-boundary domain geometry (`\label{101}`, `\label{102}`, `\label{105}`), cylindrical
diffeomorphisms (`\label{201}`–`\label{204}`), transformed PDE coefficients (`\label{207}`,
`\label{eq57}`), partial-derivative and HNLS operator pullback/pushforward chain rules
(`\label{208}`, `\label{209}`), three-BC and eight-BC boundary conditions (`\label{eq47}`–
`\label{eq50}`), stability weight `stabWeight` (`\label{eq58}`), and smooth polynomial witnesses
`quarticBubble` and `quinticBubble`, verified under standard Lean axioms. Note: Section 2.1
(lines 377–383) writes `+\alpha'\mathbf{p} + x(\ln \mathbf{p})'` before adjusting at line 400 to
`-\alpha'\mathbf{p} + x(\ln \mathbf{p})'`; `coeffL` uses the true chain-rule sign verified by
`hasDerivAt_movingToCyl_fst` and `coeffL_sign_erratum_counterexample`.
-/

public section
namespace Papers.arxiv_2406_18793
open Set
open scoped ContDiff

section Domain
variable {α β : ℝ → ℝ} {α₀ β₀ T : ℝ}

/-- The open spatial interval `(α τ, β τ)` at time `τ`. -/
def movingInterval (α β : ℝ → ℝ) (τ : ℝ) : Set ℝ := Ioo (α τ) (β τ)
theorem movingInterval_def (α β : ℝ → ℝ) (τ : ℝ) : movingInterval α β τ = Ioo (α τ) (β τ) := by rfl
@[simp, grind =] theorem mem_movingInterval_iff {ξ τ : ℝ} :
    ξ ∈ movingInterval α β τ ↔ α τ < ξ ∧ ξ < β τ := by rfl

/-- The moving-boundary space-time domain `Q_T = {(ξ, τ) ∈ ℝ² | α τ < ξ < β τ, 0 < τ < T}`. -/
def movingDomain (α β : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ movingInterval α β p.2 ∧ p.2 ∈ Ioo 0 T}
theorem movingDomain_def (α β : ℝ → ℝ) (T : ℝ) :
    movingDomain α β T = {p | p.1 ∈ movingInterval α β p.2 ∧ p.2 ∈ Ioo 0 T} := by rfl
@[simp, grind =] theorem mem_movingDomain_iff {p : ℝ × ℝ} :
    p ∈ movingDomain α β T ↔ p.1 ∈ movingInterval α β p.2 ∧ p.2 ∈ Ioo 0 T := by rfl

/-- Closed moving space-time domain `{(ξ, τ) ∈ ℝ² | τ ∈ [0, T], ξ ∈ [α τ, β τ]}`. -/
def movingClosure (α β : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc (α p.2) (β p.2)}
theorem movingClosure_def (α β : ℝ → ℝ) (T : ℝ) :
    movingClosure α β T = {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc (α p.2) (β p.2)} := by rfl
@[simp, grind =] theorem mem_movingClosure_iff {p : ℝ × ℝ} :
    p ∈ movingClosure α β T ↔ p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc (α p.2) (β p.2) := by rfl

/-- The cylindrical space-time domain `Q = (0, 1) × (0, T)`. -/
def cylindricalDomain (T : ℝ) : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo 0 T
theorem cylindricalDomain_def (T : ℝ) : cylindricalDomain T = Ioo (0 : ℝ) 1 ×ˢ Ioo 0 T := by rfl
@[simp, grind =] theorem mem_cylindricalDomain_iff {p : ℝ × ℝ} :
    p ∈ cylindricalDomain T ↔ p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 T := by rfl

/-- The lateral boundary `Σ_T = {(ξ, τ) | 0 < τ < T ∧ (ξ = α τ ∨ ξ = β τ)}` of `Q_T`. -/
def lateralBoundary (α β : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo 0 T ∧ (p.1 = α p.2 ∨ p.1 = β p.2)}
theorem lateralBoundary_def (α β : ℝ → ℝ) (T : ℝ) :
    lateralBoundary α β T = {p | p.2 ∈ Ioo 0 T ∧ (p.1 = α p.2 ∨ p.1 = β p.2)} := by rfl
@[simp, grind =] theorem mem_lateralBoundary_iff {p : ℝ × ℝ} :
    p ∈ lateralBoundary α β T ↔ p.2 ∈ Ioo 0 T ∧ (p.1 = α p.2 ∨ p.1 = β p.2) := by rfl

/-- Uniform positive width bounds `0 < α₀ ≤ β τ - α τ ≤ β₀` for all `τ ≥ 0`. -/
def IsBoundedMovingWidth (α β : ℝ → ℝ) (α₀ β₀ : ℝ) : Prop :=
  0 < α₀ ∧ ∀ τ ≥ 0, α₀ ≤ β τ - α τ ∧ β τ - α τ ≤ β₀
theorem isBoundedMovingWidth_def (α β : ℝ → ℝ) (α₀ β₀ : ℝ) :
    IsBoundedMovingWidth α β α₀ β₀ = (0 < α₀ ∧ ∀ τ ≥ 0, α₀ ≤ β τ - α τ ∧ β τ - α τ ≤ β₀) := by rfl
@[simp, grind =] theorem isBoundedMovingWidth_iff :
    IsBoundedMovingWidth α β α₀ β₀ ↔ 0 < α₀ ∧ ∀ τ ≥ 0, α₀ ≤ β τ - α τ ∧ β τ - α τ ≤ β₀ := by rfl

/-- Reciprocal moving-interval width `p(t) = (β t - α t)⁻¹`. -/
noncomputable def widthInv (α β : ℝ → ℝ) (t : ℝ) : ℝ := (β t - α t)⁻¹
theorem widthInv_def (α β : ℝ → ℝ) (t : ℝ) : widthInv α β t = (β t - α t)⁻¹ := by rfl
@[simp, grind =] theorem widthInv_apply (α β : ℝ → ℝ) (t : ℝ) :
    widthInv α β t = (β t - α t)⁻¹ := by rfl
theorem widthInv_pos_of_lt {t : ℝ} (h : α t < β t) : 0 < widthInv α β t := inv_pos.2 (sub_pos.2 h)
theorem widthInv_ne_zero {t : ℝ} (h : β t - α t ≠ 0) : widthInv α β t ≠ 0 := inv_ne_zero h
theorem mul_widthInv_self {t : ℝ} (h : β t - α t ≠ 0) : (β t - α t) * widthInv α β t = 1 :=
  mul_inv_cancel₀ h
theorem widthInv_mul_self {t : ℝ} (h : β t - α t ≠ 0) : widthInv α β t * (β t - α t) = 1 :=
  inv_mul_cancel₀ h
theorem IsBoundedMovingWidth.pos_β₀ (h : IsBoundedMovingWidth α β α₀ β₀) : 0 < β₀ := by
  have h0 := h.2 0 le_rfl; linarith [h.1, h0.1, h0.2]
theorem lt_of_isBoundedMovingWidth (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    α τ < β τ := by have hτ' := h.2 τ hτ; linarith [h.1, hτ'.1]
theorem IsBoundedMovingWidth.sub_ne_zero (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : β τ - α τ ≠ 0 := ne_of_gt (sub_pos.2 (lt_of_isBoundedMovingWidth h hτ))
theorem IsBoundedMovingWidth.widthInv_pos (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 < widthInv α β τ := widthInv_pos_of_lt (lt_of_isBoundedMovingWidth h hτ)
theorem IsBoundedMovingWidth.widthInv_le (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : widthInv α β τ ≤ α₀⁻¹ := inv_anti₀ h.1 (h.2 τ hτ).1
theorem IsBoundedMovingWidth.le_widthInv (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : β₀⁻¹ ≤ widthInv α β τ :=
  inv_anti₀ (sub_pos.2 (lt_of_isBoundedMovingWidth h hτ)) (h.2 τ hτ).2

/-- Change of variables `g(ξ, τ) = ((ξ - α τ) / (β τ - α τ), τ)` from `Q_T` to `Q`. -/
noncomputable def movingToCyl (α β : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - α p.2) * widthInv α β p.2, p.2)
theorem movingToCyl_def (α β : ℝ → ℝ) (p : ℝ × ℝ) :
    movingToCyl α β p = ((p.1 - α p.2) * widthInv α β p.2, p.2) := by rfl
@[simp, grind =] theorem movingToCyl_apply (α β : ℝ → ℝ) (p : ℝ × ℝ) :
    movingToCyl α β p = ((p.1 - α p.2) * widthInv α β p.2, p.2) := by rfl

/-- Inverse change of variables `g⁻¹(x, t) = (α t + (β t - α t) * x, t)` from `Q` to `Q_T`. -/
def cylToMoving (α β : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (α p.2 + (β p.2 - α p.2) * p.1, p.2)
theorem cylToMoving_def (α β : ℝ → ℝ) (p : ℝ × ℝ) :
    cylToMoving α β p = (α p.2 + (β p.2 - α p.2) * p.1, p.2) := by rfl
@[simp, grind =] theorem cylToMoving_apply (α β : ℝ → ℝ) (p : ℝ × ℝ) :
    cylToMoving α β p = (α p.2 + (β p.2 - α p.2) * p.1, p.2) := by rfl
theorem movingToCyl_cylToMoving {p : ℝ × ℝ} (h : β p.2 - α p.2 ≠ 0) :
    movingToCyl α β (cylToMoving α β p) = p := by
  refine Prod.ext ?_ rfl
  simp only [movingToCyl_apply, cylToMoving_apply, widthInv_apply, add_sub_cancel_left]
  field_simp [h]
theorem cylToMoving_movingToCyl {p : ℝ × ℝ} (h : β p.2 - α p.2 ≠ 0) :
    cylToMoving α β (movingToCyl α β p) = p := by
  refine Prod.ext ?_ rfl
  simp only [cylToMoving_apply, movingToCyl_apply, widthInv_apply]; field_simp [h]; ring
theorem mapsTo_movingToCyl (h : ∀ τ ∈ Ioo 0 T, α τ < β τ) :
    MapsTo (movingToCyl α β) (movingDomain α β T) (cylindricalDomain T) := fun p hp ↦ by
  have hlt := h p.2 hp.2; have hinv := widthInv_pos_of_lt hlt
  refine ⟨⟨mul_pos (sub_pos.2 hp.1.1) hinv, ?_⟩, hp.2⟩
  calc (p.1 - α p.2) * widthInv α β p.2 < (β p.2 - α p.2) * widthInv α β p.2 :=
        mul_lt_mul_of_pos_right (sub_lt_sub_right hp.1.2 (α p.2)) hinv
    _ = 1 := mul_widthInv_self (sub_pos.2 hlt).ne'
theorem mapsTo_cylToMoving (h : ∀ τ ∈ Ioo 0 T, α τ < β τ) :
    MapsTo (cylToMoving α β) (cylindricalDomain T) (movingDomain α β T) := fun p hp ↦ by
  have hpos : 0 < β p.2 - α p.2 := sub_pos.2 (h p.2 hp.2)
  exact ⟨⟨by simp only [cylToMoving_apply]; linarith [mul_pos hpos hp.1.1],
    by simp only [cylToMoving_apply]; linarith [mul_lt_mul_of_pos_left hp.1.2 hpos]⟩, hp.2⟩
theorem bijOn_movingToCyl (h : ∀ τ ∈ Ioo 0 T, α τ < β τ) :
    BijOn (movingToCyl α β) (movingDomain α β T) (cylindricalDomain T) :=
  ⟨mapsTo_movingToCyl h, fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hb := congrArg (cylToMoving α β) heq
    rwa [cylToMoving_movingToCyl (sub_pos.2 (h p₁.2 hp₁.2)).ne',
      cylToMoving_movingToCyl (sub_pos.2 (h p₂.2 hp₂.2)).ne'] at hb,
    fun q hq ↦ ⟨cylToMoving α β q, mapsTo_cylToMoving h hq,
      movingToCyl_cylToMoving (sub_pos.2 (h q.2 hq.2)).ne'⟩⟩
theorem bijOn_cylToMoving (h : ∀ τ ∈ Ioo 0 T, α τ < β τ) :
    BijOn (cylToMoving α β) (cylindricalDomain T) (movingDomain α β T) :=
  ⟨mapsTo_cylToMoving h, fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hb := congrArg (movingToCyl α β) heq
    rwa [movingToCyl_cylToMoving (sub_pos.2 (h p₁.2 hp₁.2)).ne',
      movingToCyl_cylToMoving (sub_pos.2 (h p₂.2 hp₂.2)).ne'] at hb,
    fun q hq ↦ ⟨movingToCyl α β q, mapsTo_movingToCyl h hq,
      cylToMoving_movingToCyl (sub_pos.2 (h q.2 hq.2)).ne'⟩⟩
theorem contDiffOn_movingToCyl {n : WithTop ℕ∞}
    (hα : ContDiffOn ℝ n α (Ioo 0 T)) (hβ : ContDiffOn ℝ n β (Ioo 0 T))
    (hne : ∀ τ ∈ Ioo 0 T, β τ - α τ ≠ 0) :
    ContDiffOn ℝ n (movingToCyl α β) (movingDomain α β T) := by
  have hsnd : ContDiffOn ℝ n (Prod.snd : ℝ × ℝ → ℝ) (movingDomain α β T) := contDiff_snd.contDiffOn
  have hαs := hα.comp hsnd fun _ hp ↦ hp.2
  exact ((contDiff_fst.contDiffOn.sub hαs).mul
    (((hβ.comp hsnd fun _ hp ↦ hp.2).sub hαs).inv fun p hp ↦ hne p.2 hp.2)).prodMk hsnd
theorem contDiffOn_cylToMoving {n : WithTop ℕ∞}
    (hα : ContDiffOn ℝ n α (Ioo 0 T)) (hβ : ContDiffOn ℝ n β (Ioo 0 T)) :
    ContDiffOn ℝ n (cylToMoving α β) (cylindricalDomain T) := by
  have hsnd : ContDiffOn ℝ n (Prod.snd : ℝ × ℝ → ℝ) (cylindricalDomain T) :=
    contDiff_snd.contDiffOn
  have hαs := hα.comp hsnd fun _ hp ↦ hp.2
  exact (hαs.add
    (((hβ.comp hsnd fun _ hp ↦ hp.2).sub hαs).mul contDiff_fst.contDiffOn)).prodMk hsnd
theorem movingToCyl_left (α β : ℝ → ℝ) (τ : ℝ) : movingToCyl α β (α τ, τ) = (0, τ) := by simp
theorem movingToCyl_right {τ : ℝ} (h : β τ - α τ ≠ 0) :
    movingToCyl α β (β τ, τ) = (1, τ) := by simp [mul_inv_cancel₀ h]
theorem cylToMoving_zero (α β : ℝ → ℝ) (t : ℝ) : cylToMoving α β (0, t) = (α t, t) := by simp
theorem cylToMoving_one (α β : ℝ → ℝ) (t : ℝ) : cylToMoving α β (1, t) = (β t, t) := by simp

/-- Pullback `u(x, t) = v(α t + (β t - α t) * x, t)` from the moving domain to the cylinder. -/
def pullbackMoving (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := v (α t + (β t - α t) * x) t
theorem pullbackMoving_def (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (x t : ℝ) :
    pullbackMoving α β v x t = v (α t + (β t - α t) * x) t := by rfl
@[simp, grind =] theorem pullbackMoving_apply (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (x t : ℝ) :
    pullbackMoving α β v x t = v (α t + (β t - α t) * x) t := by rfl
theorem pullbackMoving_zero (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (t : ℝ) :
    pullbackMoving α β v 0 t = v (α t) t := by simp
theorem pullbackMoving_one (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (t : ℝ) :
    pullbackMoving α β v 1 t = v (β t) t := by simp

/-- Pushforward `v(ξ, τ) = u((ξ - α τ) * widthInv α β τ, τ)` from cylinder to moving domain. -/
noncomputable def pushforwardCyl (α β : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (ξ τ : ℝ) : ℂ :=
  u ((ξ - α τ) * widthInv α β τ) τ
theorem pushforwardCyl_def (α β : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    pushforwardCyl α β u ξ τ = u ((ξ - α τ) * widthInv α β τ) τ := by rfl
@[simp, grind =] theorem pushforwardCyl_apply (α β : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    pushforwardCyl α β u ξ τ = u ((ξ - α τ) * widthInv α β τ) τ := by rfl
theorem pushforwardCyl_left (α β : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (τ : ℝ) :
    pushforwardCyl α β u (α τ) τ = u 0 τ := by simp
theorem pushforwardCyl_right {u : ℝ → ℝ → ℂ} {τ : ℝ} (h : β τ - α τ ≠ 0) :
    pushforwardCyl α β u (β τ) τ = u 1 τ := by simp [mul_inv_cancel₀ h]
theorem pushforwardCyl_pullbackMoving {v : ℝ → ℝ → ℂ} {ξ τ : ℝ} (h : β τ - α τ ≠ 0) :
    pushforwardCyl α β (pullbackMoving α β v) ξ τ = v ξ τ := by
  simpa only [pushforwardCyl_apply, pullbackMoving_apply, cylToMoving_apply, movingToCyl_apply]
    using congrArg (fun z ↦ v z τ) (congrArg Prod.fst (cylToMoving_movingToCyl (p := (ξ, τ)) h))
theorem pullbackMoving_pushforwardCyl {u : ℝ → ℝ → ℂ} {x t : ℝ} (h : β t - α t ≠ 0) :
    pullbackMoving α β (pushforwardCyl α β u) x t = u x t := by
  simpa only [pullbackMoving_apply, pushforwardCyl_apply, movingToCyl_apply, cylToMoving_apply]
    using congrArg (fun z ↦ u z t) (congrArg Prod.fst (movingToCyl_cylToMoving (p := (x, t)) h))
end Domain

section CoefficientsAndOperators
variable {α β : ℝ → ℝ} {α₀ β₀ γ χ T : ℝ} {u v : ℝ → ℝ → ℂ} {u₀ : ℝ → ℂ}

/-- Third-order dispersive coefficient `𝔓(t) = p(t)³ = (β t - α t)⁻³`. -/
noncomputable def coeffB (α β : ℝ → ℝ) (t : ℝ) : ℝ := (widthInv α β t) ^ 3
theorem coeffB_def (α β : ℝ → ℝ) (t : ℝ) : coeffB α β t = (widthInv α β t) ^ 3 := by rfl
@[simp, grind =] theorem coeffB_apply (α β : ℝ → ℝ) (t : ℝ) :
    coeffB α β t = (widthInv α β t) ^ 3 := by rfl

/-- Second-order dispersive coefficient `ℭ(t) = p(t)² = (β t - α t)⁻²`. -/
noncomputable def coeffC (α β : ℝ → ℝ) (t : ℝ) : ℝ := (widthInv α β t) ^ 2
theorem coeffC_def (α β : ℝ → ℝ) (t : ℝ) : coeffC α β t = (widthInv α β t) ^ 2 := by rfl
@[simp, grind =] theorem coeffC_apply (α β : ℝ → ℝ) (t : ℝ) :
    coeffC α β t = (widthInv α β t) ^ 2 := by rfl
theorem IsBoundedMovingWidth.coeffB_pos (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 < coeffB α β τ := pow_pos (h.widthInv_pos hτ) 3
theorem IsBoundedMovingWidth.le_coeffB (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : β₀⁻¹ ^ 3 ≤ coeffB α β τ :=
  pow_le_pow_left₀ (inv_nonneg.2 h.pos_β₀.le) (h.le_widthInv hτ) 3
theorem IsBoundedMovingWidth.coeffB_le (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : coeffB α β τ ≤ α₀⁻¹ ^ 3 :=
  pow_le_pow_left₀ (h.widthInv_pos hτ).le (h.widthInv_le hτ) 3
theorem IsBoundedMovingWidth.coeffC_pos (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 < coeffC α β τ := pow_pos (h.widthInv_pos hτ) 2
theorem IsBoundedMovingWidth.le_coeffC (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : β₀⁻¹ ^ 2 ≤ coeffC α β τ :=
  pow_le_pow_left₀ (inv_nonneg.2 h.pos_β₀.le) (h.le_widthInv hτ) 2
theorem IsBoundedMovingWidth.coeffC_le (h : IsBoundedMovingWidth α β α₀ β₀) {τ : ℝ}
    (hτ : 0 ≤ τ) : coeffC α β τ ≤ α₀⁻¹ ^ 2 :=
  pow_le_pow_left₀ (h.widthInv_pos hτ).le (h.widthInv_le hτ) 2

/-- Advection coefficient `L(x, t) = -α'(t) p(t) - x (β'(t) - α'(t)) p(t)`. -/
noncomputable def coeffL (α β : ℝ → ℝ) (x t : ℝ) : ℝ :=
  -deriv α t * widthInv α β t - x * (deriv β t - deriv α t) * widthInv α β t
theorem coeffL_def (α β : ℝ → ℝ) (x t : ℝ) : coeffL α β x t =
    -deriv α t * widthInv α β t - x * (deriv β t - deriv α t) * widthInv α β t := by rfl
@[simp, grind =] theorem coeffL_apply (α β : ℝ → ℝ) (x t : ℝ) : coeffL α β x t =
    -deriv α t * widthInv α β t - x * (deriv β t - deriv α t) * widthInv α β t := by rfl

/-- Imaginary drift coefficient `I(x, t) = i L(x, t)` in the transformed HNLS equation. -/
noncomputable def coeffI (α β : ℝ → ℝ) (x t : ℝ) : ℂ := Complex.I * (coeffL α β x t : ℂ)
theorem coeffI_def (α β : ℝ → ℝ) (x t : ℝ) :
    coeffI α β x t = Complex.I * (coeffL α β x t : ℂ) := by rfl
@[simp, grind =] theorem coeffI_apply (α β : ℝ → ℝ) (x t : ℝ) :
    coeffI α β x t = Complex.I * (coeffL α β x t : ℂ) := by rfl
theorem coeffI_re (α β : ℝ → ℝ) (x t : ℝ) : (coeffI α β x t).re = 0 := by
  rw [coeffI_apply, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
theorem coeffI_im (α β : ℝ → ℝ) (x t : ℝ) : (coeffI α β x t).im = coeffL α β x t := by
  rw [coeffI_apply, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring
theorem star_coeffI (α β : ℝ → ℝ) (x t : ℝ) : star (coeffI α β x t) = -coeffI α β x t := by
  rw [coeffI_apply, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
theorem norm_coeffI (α β : ℝ → ℝ) (x t : ℝ) : ‖coeffI α β x t‖ = |coeffL α β x t| := by
  rw [coeffI_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
theorem hasDerivAt_widthInv {t : ℝ} (hα : DifferentiableAt ℝ α t)
    (hβ : DifferentiableAt ℝ β t) (hne : β t - α t ≠ 0) :
    HasDerivAt (widthInv α β) (-(deriv β t - deriv α t) * (widthInv α β t) ^ 2) t := by
  have hsub : HasDerivAt (fun s ↦ β s - α s) (deriv β t - deriv α t) t :=
    hβ.hasDerivAt.sub hα.hasDerivAt
  refine (hsub.inv hne).congr_deriv ?_; rw [widthInv_apply]; field_simp [hne]
theorem hasDerivAt_log_widthInv {t : ℝ} (hα : DifferentiableAt ℝ α t)
    (hβ : DifferentiableAt ℝ β t) (hpos : 0 < β t - α t) :
    HasDerivAt (fun s ↦ Real.log (widthInv α β s)) (-(deriv β t - deriv α t) * widthInv α β t) t :=
  have hne := widthInv_ne_zero hpos.ne'
  ((hasDerivAt_widthInv hα hβ hpos.ne').log hne).congr_deriv (by field_simp [hne])
theorem coeffL_eq_add_mul_deriv_log_widthInv {x t : ℝ} (hα : DifferentiableAt ℝ α t)
    (hβ : DifferentiableAt ℝ β t) (hpos : 0 < β t - α t) : coeffL α β x t =
      -deriv α t * widthInv α β t + x * deriv (fun s ↦ Real.log (widthInv α β s)) t := by
  rw [(hasDerivAt_log_widthInv hα hβ hpos).deriv, coeffL_apply]; ring
theorem hasDerivAt_movingToCyl_fst {ξ t : ℝ} (hα : DifferentiableAt ℝ α t)
    (hβ : DifferentiableAt ℝ β t) (hne : β t - α t ≠ 0) :
    HasDerivAt (fun τ ↦ (ξ - α τ) * widthInv α β τ)
      (coeffL α β ((ξ - α t) * widthInv α β t) t) t := by
  have h1 : HasDerivAt (fun τ ↦ ξ - α τ) (-deriv α t) t :=
    ((hasDerivAt_const t ξ).sub hα.hasDerivAt).congr_deriv (by ring)
  exact (h1.mul (hasDerivAt_widthInv hα hβ hne)).congr_deriv (by rw [coeffL_apply]; ring)
theorem coeffL_sign_erratum_counterexample :
    let α : ℝ → ℝ := fun t ↦ t
    let β : ℝ → ℝ := fun t ↦ t + 1
    coeffL α β 0 0 = -1 ∧
      deriv α 0 * widthInv α β 0 + 0 * deriv (fun s ↦ Real.log (widthInv α β s)) 0 = 1 := by
  dsimp only; have hα : deriv (fun t : ℝ ↦ t) 0 = 1 := by simp
  simp [coeffL_apply, widthInv_apply, hα]
theorem continuousOn_widthInv {s : Set ℝ} (hα : ContinuousOn α s) (hβ : ContinuousOn β s)
    (hne : ∀ t ∈ s, β t - α t ≠ 0) : ContinuousOn (widthInv α β) s := (hβ.sub hα).inv₀ hne
theorem continuousOn_coeffB {s : Set ℝ} (hα : ContinuousOn α s) (hβ : ContinuousOn β s)
    (hne : ∀ t ∈ s, β t - α t ≠ 0) : ContinuousOn (coeffB α β) s :=
  (continuousOn_widthInv hα hβ hne).pow 3
theorem continuousOn_coeffC {s : Set ℝ} (hα : ContinuousOn α s) (hβ : ContinuousOn β s)
    (hne : ∀ t ∈ s, β t - α t ≠ 0) : ContinuousOn (coeffC α β) s :=
  (continuousOn_widthInv hα hβ hne).pow 2
theorem continuousOn_coeffL {s : Set ℝ} (hα : ContinuousOn α s) (hβ : ContinuousOn β s)
    (hα' : ContinuousOn (deriv α) s) (hβ' : ContinuousOn (deriv β) s)
    (hne : ∀ t ∈ s, β t - α t ≠ 0) :
    ContinuousOn (Function.uncurry (coeffL α β)) (Set.univ ×ˢ s) := by
  have hmaps : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Set.univ ×ˢ s) s := fun _ hp ↦ hp.2
  have hw := (continuousOn_widthInv hα hβ hne).comp continuousOn_snd hmaps
  have hdα := hα'.comp continuousOn_snd hmaps
  exact (hdα.neg.mul hw).sub
    ((continuousOn_fst.mul ((hβ'.comp continuousOn_snd hmaps).sub hdα)).mul hw)

/-- First spatial partial derivative `∂_x u(x, t)` of `u : ℝ → ℝ → ℂ`. -/
noncomputable def dx (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := deriv (fun y ↦ u y t) x
theorem dx_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : dx u x t = deriv (fun y ↦ u y t) x := by rfl
@[simp, grind =] theorem dx_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dx u x t = deriv (fun y ↦ u y t) x := by rfl
/-- Second spatial partial derivative `∂_x² u(x, t)` of `u : ℝ → ℝ → ℂ`. -/
noncomputable def dxx (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := iteratedDeriv 2 (fun y ↦ u y t) x
theorem dxx_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxx u x t = iteratedDeriv 2 (fun y ↦ u y t) x := by rfl
@[simp, grind =] theorem dxx_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxx u x t = iteratedDeriv 2 (fun y ↦ u y t) x := by rfl
/-- Third spatial partial derivative `∂_x³ u(x, t)` of `u : ℝ → ℝ → ℂ`. -/
noncomputable def dxxx (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := iteratedDeriv 3 (fun y ↦ u y t) x
theorem dxxx_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxxx u x t = iteratedDeriv 3 (fun y ↦ u y t) x := by rfl
@[simp, grind =] theorem dxxx_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxxx u x t = iteratedDeriv 3 (fun y ↦ u y t) x := by rfl
/-- Time partial derivative `∂_t u(x, t)` of `u : ℝ → ℝ → ℂ`. -/
noncomputable def dt (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := deriv (fun s ↦ u x s) t
theorem dt_def (u : ℝ → ℝ → ℂ) (x t : ℝ) : dt u x t = deriv (fun s ↦ u x s) t := by rfl
@[simp, grind =] theorem dt_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dt u x t = deriv (fun s ↦ u x s) t := by rfl
theorem dxx_eq_deriv_dx (u : ℝ → ℝ → ℂ) (x t : ℝ) : dxx u x t = deriv (fun y ↦ dx u y t) x := by
  simp only [dxx_apply, dx_apply, iteratedDeriv_succ, iteratedDeriv_zero]
theorem dxxx_eq_deriv_dxx (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxxx u x t = deriv (fun y ↦ dxx u y t) x := by
  simp only [dxxx_apply, dxx_apply, iteratedDeriv_succ]

/-- Transformed cylindrical HNLS operator. -/
noncomputable def hnlsOp (α β : ℝ → ℝ) (γ χ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * dt u x t + Complex.I * (χ : ℂ) * (coeffB α β t : ℂ) * dxxx u x t +
    (γ : ℂ) * (coeffC α β t : ℂ) * dxx u x t + coeffI α β x t * dx u x t -
    ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t
theorem hnlsOp_def (α β : ℝ → ℝ) (γ χ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : hnlsOp α β γ χ u x t =
    Complex.I * dt u x t + Complex.I * (χ : ℂ) * (coeffB α β t : ℂ) * dxxx u x t +
      (γ : ℂ) * (coeffC α β t : ℂ) * dxx u x t + coeffI α β x t * dx u x t -
      ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t := by rfl
@[simp, grind =] theorem hnlsOp_apply (α β : ℝ → ℝ) (γ χ : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    hnlsOp α β γ χ u x t =
      Complex.I * dt u x t + Complex.I * (χ : ℂ) * (coeffB α β t : ℂ) * dxxx u x t +
        (γ : ℂ) * (coeffC α β t : ℂ) * dxx u x t + coeffI α β x t * dx u x t -
        ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t := by rfl

/-- Original moving-boundary HNLS operator `i v_τ + γ v_{ξξ} + i χ v_{ξξξ} - |v|² v`. -/
noncomputable def movingHnlsOp (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (ξ τ : ℝ) : ℂ :=
  Complex.I * dt v ξ τ + (γ : ℂ) * dxx v ξ τ + Complex.I * (χ : ℂ) * dxxx v ξ τ -
    ((‖v ξ τ‖ ^ 2 : ℝ) : ℂ) * v ξ τ
theorem movingHnlsOp_def (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (ξ τ : ℝ) : movingHnlsOp γ χ v ξ τ =
    Complex.I * dt v ξ τ + (γ : ℂ) * dxx v ξ τ + Complex.I * (χ : ℂ) * dxxx v ξ τ -
      ((‖v ξ τ‖ ^ 2 : ℝ) : ℂ) * v ξ τ := by rfl
@[simp, grind =] theorem movingHnlsOp_apply (γ χ : ℝ) (v : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    movingHnlsOp γ χ v ξ τ =
      Complex.I * dt v ξ τ + (γ : ℂ) * dxx v ξ τ + Complex.I * (χ : ℂ) * dxxx v ξ τ -
        ((‖v ξ τ‖ ^ 2 : ℝ) : ℂ) * v ξ τ := by rfl

private lemma deriv_const_mul_uncond {c : ℂ} (hc : c ≠ 0) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y ↦ c * f y) x = c * deriv f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact deriv_const_mul c hf
  · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦
      hf ((show (fun y ↦ c⁻¹ * (c * f y)) = f from funext fun y ↦ by simp [hc]) ▸ h.const_mul c⁻¹)
    rw [deriv_zero_of_not_differentiableAt hcf, deriv_zero_of_not_differentiableAt hf, mul_zero]
private lemma deriv_comp_affine_uncond {a c : ℝ} (hc : c ≠ 0) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y ↦ f (a + c * y)) x = (c : ℂ) * deriv f (a + c * x) := by
  have haff : HasDerivAt (fun y : ℝ ↦ a + c * y) c x :=
    ((hasDerivAt_const x a).add ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)
  by_cases hf : DifferentiableAt ℝ f (a + c * x)
  · simpa only [Function.comp_def, Complex.real_smul] using
      (HasDerivAt.scomp x hf.hasDerivAt haff).deriv
  · have hcomp : ¬ DifferentiableAt ℝ (fun y ↦ f (a + c * y)) x := fun hg ↦ by
      have hinv : DifferentiableAt ℝ (fun z : ℝ ↦ (z - a) * c⁻¹) (a + c * x) :=
        (differentiableAt_id.sub (differentiableAt_const a)).mul (differentiableAt_const c⁻¹)
      have heq : ((fun y ↦ f (a + c * y)) ∘ fun z : ℝ ↦ (z - a) * c⁻¹) = f := by
        funext z; simp only [Function.comp_apply]; congr 1; field_simp [hc]; ring
      exact hf (heq ▸ ((show (a + c * x - a) * c⁻¹ = x by field_simp [hc]; ring) ▸ hg).comp
        (a + c * x) hinv)
    rw [deriv_zero_of_not_differentiableAt hcomp, deriv_zero_of_not_differentiableAt hf, mul_zero]
private lemma iteratedDeriv_comp_affine {a c : ℝ} (hc : c ≠ 0) (f : ℝ → ℂ) :
    ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun y ↦ f (a + c * y)) x = ((c : ℂ) ^ n) * iteratedDeriv n f (a + c * x)
  | 0, x => by simp
  | n + 1, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv n (fun y ↦ f (a + c * y)) =
        fun y ↦ ((c : ℂ) ^ n) * iteratedDeriv n f (a + c * y) from
          funext (iteratedDeriv_comp_affine hc f n),
      deriv_const_mul_uncond (pow_ne_zero n (Complex.ofReal_ne_zero.2 hc)),
      deriv_comp_affine_uncond hc]; ring

theorem dx_pullbackMoving {v : ℝ → ℝ → ℂ} {x τ : ℝ} (h : β τ - α τ ≠ 0) :
    dx (pullbackMoving α β v) x τ = ((β τ - α τ : ℝ) : ℂ) * dx v (α τ + (β τ - α τ) * x) τ := by
  simpa only [dx_apply, pullbackMoving_apply] using deriv_comp_affine_uncond (a := α τ) h (v · τ) x
theorem dxx_pullbackMoving {v : ℝ → ℝ → ℂ} {x τ : ℝ} (h : β τ - α τ ≠ 0) :
    dxx (pullbackMoving α β v) x τ =
      (((β τ - α τ : ℝ) : ℂ) ^ 2) * dxx v (α τ + (β τ - α τ) * x) τ := by
  simpa only [dxx_apply, pullbackMoving_apply] using
    iteratedDeriv_comp_affine (a := α τ) h (v · τ) 2 x
theorem dxxx_pullbackMoving {v : ℝ → ℝ → ℂ} {x τ : ℝ} (h : β τ - α τ ≠ 0) :
    dxxx (pullbackMoving α β v) x τ =
      (((β τ - α τ : ℝ) : ℂ) ^ 3) * dxxx v (α τ + (β τ - α τ) * x) τ := by
  simpa only [dxxx_apply, pullbackMoving_apply] using
    iteratedDeriv_comp_affine (a := α τ) h (v · τ) 3 x
theorem dx_eq_dx_pullbackMoving_mul_widthInv {v : ℝ → ℝ → ℂ} {x τ : ℝ} (h : β τ - α τ ≠ 0) :
    dx v (α τ + (β τ - α τ) * x) τ = dx (pullbackMoving α β v) x τ * (widthInv α β τ : ℂ) := by
  rw [dx_pullbackMoving h, widthInv_apply, Complex.ofReal_inv]
  have hc : ((β τ - α τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h; field_simp [hc]
theorem dxx_eq_dxx_pullbackMoving_mul_coeffC {v : ℝ → ℝ → ℂ} {x τ : ℝ} (h : β τ - α τ ≠ 0) :
    dxx v (α τ + (β τ - α τ) * x) τ = dxx (pullbackMoving α β v) x τ * (coeffC α β τ : ℂ) := by
  rw [dxx_pullbackMoving h, coeffC_apply, widthInv_apply, Complex.ofReal_pow, Complex.ofReal_inv]
  have hc : ((β τ - α τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h; field_simp [hc]
theorem dxxx_eq_dxxx_pullbackMoving_mul_coeffB {v : ℝ → ℝ → ℂ} {x τ : ℝ} (h : β τ - α τ ≠ 0) :
    dxxx v (α τ + (β τ - α τ) * x) τ = dxxx (pullbackMoving α β v) x τ * (coeffB α β τ : ℂ) := by
  rw [dxxx_pullbackMoving h, coeffB_apply, widthInv_apply, Complex.ofReal_pow, Complex.ofReal_inv]
  have hc : ((β τ - α τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h; field_simp [hc]

private lemma deriv_comp_curve_uncurry {f : ℝ → ℝ → ℂ} {g : ℝ → ℝ} {g' t₀ : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (g t₀, t₀)) (hg : HasDerivAt g g' t₀) :
    deriv (fun s ↦ f (g s) s) t₀ = (g' : ℂ) * dx f (g t₀) t₀ + dt f (g t₀) t₀ := by
  set L := fderiv ℝ (Function.uncurry f) (g t₀, t₀)
  have hF : HasFDerivAt (Function.uncurry f) L (g t₀, t₀) := hf.hasFDerivAt
  have hdx : dx f (g t₀) t₀ = L (1, 0) := by
    have hc : HasDerivAt (fun y : ℝ ↦ (y, t₀)) ((1 : ℝ), (0 : ℝ)) (g t₀) :=
      (hasDerivAt_id' (g t₀)).prodMk (hasDerivAt_const (g t₀) t₀)
    simpa [dx_apply, Function.comp_def] using (hF.comp_hasDerivAt (g t₀) hc).deriv
  have hdt : dt f (g t₀) t₀ = L (0, 1) := by
    have hc : HasDerivAt (fun s : ℝ ↦ (g t₀, s)) ((0 : ℝ), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ (g t₀)).prodMk (hasDerivAt_id' t₀)
    simpa [dt_apply, Function.comp_def] using (hF.comp_hasDerivAt t₀ hc).deriv
  let γc : ℝ → ℝ × ℝ := fun s ↦ (g s, s)
  have hcurve : HasDerivAt γc (g', (1 : ℝ)) t₀ := hg.prodMk (hasDerivAt_id' t₀)
  have hF' : HasFDerivAt (Function.uncurry f) L (γc t₀) := hF
  have hcomp : deriv (fun s ↦ f (g s) s) t₀ = L (g', 1) := by
    simpa only [Function.comp_def, γc, Function.uncurry_apply_pair] using
      (hF'.comp_hasDerivAt t₀ hcurve).deriv
  rw [hcomp, show (g', (1 : ℝ)) = g' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, Complex.real_smul, hdx, hdt]

theorem dt_eq_dt_pullbackMoving_add {v : ℝ → ℝ → ℂ} {x τ : ℝ}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (α τ + (β τ - α τ) * x, τ))
    (hα : DifferentiableAt ℝ α τ) (hβ : DifferentiableAt ℝ β τ) (h : β τ - α τ ≠ 0) :
    dt v (α τ + (β τ - α τ) * x) τ =
      dt (pullbackMoving α β v) x τ + (coeffL α β x τ : ℂ) * dx (pullbackMoving α β v) x τ := by
  set a := deriv α τ + (deriv β τ - deriv α τ) * x
  have hdtu : dt (pullbackMoving α β v) x τ =
      (a : ℂ) * dx v (α τ + (β τ - α τ) * x) τ + dt v (α τ + (β τ - α τ) * x) τ :=
    deriv_comp_curve_uncurry hv (hα.hasDerivAt.add ((hβ.hasDerivAt.sub hα.hasDerivAt).mul_const x))
  have hcoeff : (a : ℂ) * (widthInv α β τ : ℂ) = -(coeffL α β x τ : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]; congr 1; simp only [a, coeffL_apply]; ring
  rw [hdtu, dx_eq_dx_pullbackMoving_mul_widthInv h]
  linear_combination -dx (pullbackMoving α β v) x τ * hcoeff

theorem movingHnlsOp_eq_hnlsOp_pullbackMoving {v : ℝ → ℝ → ℂ} {x τ : ℝ}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (α τ + (β τ - α τ) * x, τ))
    (hα : DifferentiableAt ℝ α τ) (hβ : DifferentiableAt ℝ β τ) (h : β τ - α τ ≠ 0) :
    movingHnlsOp γ χ v (α τ + (β τ - α τ) * x) τ = hnlsOp α β γ χ (pullbackMoving α β v) x τ := by
  rw [movingHnlsOp_apply, hnlsOp_apply, dt_eq_dt_pullbackMoving_add hv hα hβ h,
    dxx_eq_dxx_pullbackMoving_mul_coeffC h, dxxx_eq_dxxx_pullbackMoving_mul_coeffB h,
    coeffI_apply, pullbackMoving_apply]; ring

private lemma iteratedDeriv_pushforwardCyl {u : ℝ → ℝ → ℂ} {ξ τ : ℝ} (h : β τ - α τ ≠ 0)
    (n : ℕ) : iteratedDeriv n (fun y ↦ pushforwardCyl α β u y τ) ξ =
      iteratedDeriv n (fun z ↦ u z τ) ((ξ - α τ) * widthInv α β τ) *
        ((widthInv α β τ : ℂ) ^ n) := by
  have heq : (fun y ↦ pushforwardCyl α β u y τ) =
      fun y ↦ u (-α τ * widthInv α β τ + widthInv α β τ * y) τ := by
    funext y; simp only [pushforwardCyl_apply]; congr 1; ring
  rw [heq, iteratedDeriv_comp_affine (a := -α τ * widthInv α β τ) (widthInv_ne_zero h)
    (fun z ↦ u z τ) n ξ, show -α τ * widthInv α β τ + widthInv α β τ * ξ =
      (ξ - α τ) * widthInv α β τ by ring, mul_comm]

theorem dx_pushforwardCyl {u : ℝ → ℝ → ℂ} {ξ τ : ℝ} (h : β τ - α τ ≠ 0) :
    dx (pushforwardCyl α β u) ξ τ = dx u ((ξ - α τ) * widthInv α β τ) τ * (widthInv α β τ : ℂ) := by
  simpa only [iteratedDeriv_one, pow_one, dx_apply] using iteratedDeriv_pushforwardCyl (u := u) h 1
theorem dxx_pushforwardCyl {u : ℝ → ℝ → ℂ} {ξ τ : ℝ} (h : β τ - α τ ≠ 0) :
    dxx (pushforwardCyl α β u) ξ τ = dxx u ((ξ - α τ) * widthInv α β τ) τ * (coeffC α β τ : ℂ) := by
  simpa only [dxx_apply, coeffC_apply, Complex.ofReal_pow] using
    iteratedDeriv_pushforwardCyl (u := u) h 2
theorem dxxx_pushforwardCyl {u : ℝ → ℝ → ℂ} {ξ τ : ℝ} (h : β τ - α τ ≠ 0) :
    dxxx (pushforwardCyl α β u) ξ τ =
      dxxx u ((ξ - α τ) * widthInv α β τ) τ * (coeffB α β τ : ℂ) := by
  simpa only [dxxx_apply, coeffB_apply, Complex.ofReal_pow] using
    iteratedDeriv_pushforwardCyl (u := u) h 3
theorem dt_pushforwardCyl {u : ℝ → ℝ → ℂ} {ξ τ : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) ((ξ - α τ) * widthInv α β τ, τ))
    (hα : DifferentiableAt ℝ α τ) (hβ : DifferentiableAt ℝ β τ) (h : β τ - α τ ≠ 0) :
    dt (pushforwardCyl α β u) ξ τ = dt u ((ξ - α τ) * widthInv α β τ) τ +
      (coeffL α β ((ξ - α τ) * widthInv α β τ) τ : ℂ) * dx u ((ξ - α τ) * widthInv α β τ) τ := by
  rw [dt_apply, show (fun s ↦ pushforwardCyl α β u ξ s) =
    fun s ↦ u ((ξ - α s) * widthInv α β s) s from rfl,
    deriv_comp_curve_uncurry hu (hasDerivAt_movingToCyl_fst hα hβ h), add_comm]
theorem movingHnlsOp_pushforwardCyl {u : ℝ → ℝ → ℂ} {ξ τ : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) ((ξ - α τ) * widthInv α β τ, τ))
    (hα : DifferentiableAt ℝ α τ) (hβ : DifferentiableAt ℝ β τ) (h : β τ - α τ ≠ 0) :
    movingHnlsOp γ χ (pushforwardCyl α β u) ξ τ =
      hnlsOp α β γ χ u ((ξ - α τ) * widthInv α β τ) τ := by
  rw [movingHnlsOp_apply, hnlsOp_apply, dt_pushforwardCyl hu hα hβ h,
    dxx_pushforwardCyl h, dxxx_pushforwardCyl h, coeffI_apply, pushforwardCyl_apply]; ring

/-- Initial-datum compatibility `u₀ 0 = 0 ∧ u₀ 1 = 0 ∧ deriv u₀ 1 = 0` for the three-BC problem. -/
def IsThreeBCCompatible (u₀ : ℝ → ℂ) : Prop := u₀ 0 = 0 ∧ u₀ 1 = 0 ∧ deriv u₀ 1 = 0
theorem isThreeBCCompatible_def (u₀ : ℝ → ℂ) :
    IsThreeBCCompatible u₀ = (u₀ 0 = 0 ∧ u₀ 1 = 0 ∧ deriv u₀ 1 = 0) := by rfl
@[simp, grind =] theorem isThreeBCCompatible_iff :
    IsThreeBCCompatible u₀ ↔ u₀ 0 = 0 ∧ u₀ 1 = 0 ∧ deriv u₀ 1 = 0 := by rfl
theorem isThreeBCCompatible_zero : IsThreeBCCompatible 0 := by simp

/-- Standard three-boundary-condition set `u(0, t) = u(1, t) = u_x(1, t) = 0` on `[0, T]`. -/
def HasThreeBC (u : ℝ → ℝ → ℂ) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, u 0 t = 0 ∧ u 1 t = 0 ∧ dx u 1 t = 0
theorem hasThreeBC_def (u : ℝ → ℝ → ℂ) (T : ℝ) :
    HasThreeBC u T = (∀ t ∈ Icc 0 T, u 0 t = 0 ∧ u 1 t = 0 ∧ dx u 1 t = 0) := by rfl
@[simp, grind =] theorem hasThreeBC_iff :
    HasThreeBC u T ↔ ∀ t ∈ Icc 0 T, u 0 t = 0 ∧ u 1 t = 0 ∧ dx u 1 t = 0 := by rfl

/-- Overdetermined eight-boundary-condition set on `[0, 1] × [0, T]`. -/
def HasEightBC (u : ℝ → ℝ → ℂ) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, u 0 t = 0 ∧ dx u 0 t = 0 ∧ dxx u 0 t = 0 ∧ dxxx u 0 t = 0 ∧
    u 1 t = 0 ∧ dx u 1 t = 0 ∧ dxx u 1 t = 0 ∧ dxxx u 1 t = 0
theorem hasEightBC_def (u : ℝ → ℝ → ℂ) (T : ℝ) : HasEightBC u T = (∀ t ∈ Icc 0 T, u 0 t = 0 ∧
    dx u 0 t = 0 ∧ dxx u 0 t = 0 ∧ dxxx u 0 t = 0 ∧ u 1 t = 0 ∧ dx u 1 t = 0 ∧
    dxx u 1 t = 0 ∧ dxxx u 1 t = 0) := by rfl
@[simp, grind =] theorem hasEightBC_iff : HasEightBC u T ↔ ∀ t ∈ Icc 0 T, u 0 t = 0 ∧
    dx u 0 t = 0 ∧ dxx u 0 t = 0 ∧ dxxx u 0 t = 0 ∧ u 1 t = 0 ∧ dx u 1 t = 0 ∧
    dxx u 1 t = 0 ∧ dxxx u 1 t = 0 := by rfl

/-- Overdetermined eight-boundary-condition set on the moving boundary `α(τ), β(τ)`. -/
def HasMovingEightBC (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (T : ℝ) : Prop :=
  ∀ τ ∈ Icc 0 T, v (α τ) τ = 0 ∧ dx v (α τ) τ = 0 ∧ dxx v (α τ) τ = 0 ∧ dxxx v (α τ) τ = 0 ∧
    v (β τ) τ = 0 ∧ dx v (β τ) τ = 0 ∧ dxx v (β τ) τ = 0 ∧ dxxx v (β τ) τ = 0
theorem hasMovingEightBC_def (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (T : ℝ) : HasMovingEightBC α β v T =
    (∀ τ ∈ Icc 0 T, v (α τ) τ = 0 ∧ dx v (α τ) τ = 0 ∧ dxx v (α τ) τ = 0 ∧ dxxx v (α τ) τ = 0 ∧
      v (β τ) τ = 0 ∧ dx v (β τ) τ = 0 ∧ dxx v (β τ) τ = 0 ∧ dxxx v (β τ) τ = 0) := by rfl
@[simp, grind =] theorem hasMovingEightBC_iff : HasMovingEightBC α β v T ↔
    ∀ τ ∈ Icc 0 T, v (α τ) τ = 0 ∧ dx v (α τ) τ = 0 ∧ dxx v (α τ) τ = 0 ∧ dxxx v (α τ) τ = 0 ∧
      v (β τ) τ = 0 ∧ dx v (β τ) τ = 0 ∧ dxx v (β τ) τ = 0 ∧ dxxx v (β τ) τ = 0 := by rfl

/-- Three-boundary-condition set `v(α τ, τ) = v(β τ, τ) = v_ξ(β τ, τ) = 0` on `[0, T]`. -/
def HasMovingThreeBC (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (T : ℝ) : Prop :=
  ∀ τ ∈ Icc 0 T, v (α τ) τ = 0 ∧ v (β τ) τ = 0 ∧ dx v (β τ) τ = 0
theorem hasMovingThreeBC_def (α β : ℝ → ℝ) (v : ℝ → ℝ → ℂ) (T : ℝ) : HasMovingThreeBC α β v T =
    (∀ τ ∈ Icc 0 T, v (α τ) τ = 0 ∧ v (β τ) τ = 0 ∧ dx v (β τ) τ = 0) := by rfl
@[simp, grind =] theorem hasMovingThreeBC_iff : HasMovingThreeBC α β v T ↔
    ∀ τ ∈ Icc 0 T, v (α τ) τ = 0 ∧ v (β τ) τ = 0 ∧ dx v (β τ) τ = 0 := by rfl
theorem HasEightBC.hasThreeBC (h : HasEightBC u T) : HasThreeBC u T := fun t ht ↦
  let ⟨h1, _, _, _, h5, h6, _, _⟩ := h t ht; ⟨h1, h5, h6⟩
theorem HasMovingEightBC.hasMovingThreeBC (h : HasMovingEightBC α β v T) :
    HasMovingThreeBC α β v T := fun τ hτ ↦ let ⟨h1, _, _, _, h5, h6, _, _⟩ := h τ hτ; ⟨h1, h5, h6⟩
theorem hasEightBC_pullbackMoving_iff (hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0) :
    HasEightBC (pullbackMoving α β v) T ↔ HasMovingEightBC α β v T := forall₂_congr fun τ hτ ↦ by
  have h := hne τ hτ; have hc : ((β τ - α τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  simp only [pullbackMoving_zero, pullbackMoving_one, dx_pullbackMoving h, dxx_pullbackMoving h,
    dxxx_pullbackMoving h, mul_zero, add_zero, mul_one, add_sub_cancel, mul_eq_zero, hc,
    pow_eq_zero_iff', ne_eq, OfNat.ofNat_ne_zero, false_and, false_or]
theorem hasThreeBC_pullbackMoving_iff (hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0) :
    HasThreeBC (pullbackMoving α β v) T ↔ HasMovingThreeBC α β v T := forall₂_congr fun τ hτ ↦ by
  have h := hne τ hτ; have hc : ((β τ - α τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  simp only [pullbackMoving_zero, pullbackMoving_one, dx_pullbackMoving h, mul_one,
    add_sub_cancel, mul_eq_zero, hc, false_or]
theorem hasMovingEightBC_pushforwardCyl_iff (hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0) :
    HasMovingEightBC α β (pushforwardCyl α β u) T ↔ HasEightBC u T := forall₂_congr fun τ hτ ↦ by
  have h := hne τ hτ; have hw : (widthInv α β τ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (widthInv_ne_zero h)
  simp only [pushforwardCyl_left, pushforwardCyl_right h, dx_pushforwardCyl h,
    dxx_pushforwardCyl h, dxxx_pushforwardCyl h, sub_self, zero_mul, mul_widthInv_self h,
    coeffC_apply, coeffB_apply, Complex.ofReal_pow, mul_eq_zero, hw, pow_eq_zero_iff', ne_eq,
    OfNat.ofNat_ne_zero, false_and, or_false]
theorem hasMovingThreeBC_pushforwardCyl_iff (hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0) :
    HasMovingThreeBC α β (pushforwardCyl α β u) T ↔ HasThreeBC u T := forall₂_congr fun τ hτ ↦ by
  have h := hne τ hτ; have hw : (widthInv α β τ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (widthInv_ne_zero h)
  simp only [pushforwardCyl_left, pushforwardCyl_right h, dx_pushforwardCyl h,
    mul_widthInv_self h, mul_eq_zero, hw, or_false]

/-- Polynomial stability multiplier weight `q(x) = 1 + 4 x - x³`. -/
def stabWeight (x : ℝ) : ℝ := 1 + 4 * x - x ^ 3
theorem stabWeight_def (x : ℝ) : stabWeight x = 1 + 4 * x - x ^ 3 := by rfl
@[simp, grind =] theorem stabWeight_apply (x : ℝ) : stabWeight x = 1 + 4 * x - x ^ 3 := by rfl
theorem contDiff_stabWeight : ContDiff ℝ ⊤ stabWeight :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).sub (contDiff_id.pow 3)
theorem hasDerivAt_stabWeight (x : ℝ) : HasDerivAt stabWeight (4 - 3 * x ^ 2) x :=
  (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).const_mul 4)).congr_deriv (by ring)).sub
    ((hasDerivAt_pow 3 x).congr_deriv (by norm_num))
theorem deriv_stabWeight (x : ℝ) : deriv stabWeight x = 4 - 3 * x ^ 2 :=
  (hasDerivAt_stabWeight x).deriv
theorem iteratedDeriv_two_stabWeight (x : ℝ) : iteratedDeriv 2 stabWeight x = -6 * x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_stabWeight]
  exact (((hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3)).congr_deriv
    (by push_cast; ring)).deriv
theorem iteratedDeriv_three_stabWeight (x : ℝ) : iteratedDeriv 3 stabWeight x = -6 := by
  rw [iteratedDeriv_succ, funext iteratedDeriv_two_stabWeight]
  exact (((hasDerivAt_id' x).const_mul (-6 : ℝ)).congr_deriv (by ring)).deriv
theorem one_le_stabWeight {x : ℝ} (hx : x ∈ Icc 0 1) : 1 ≤ stabWeight x := by
  rw [stabWeight_apply]; nlinarith [hx.1, hx.2, sq_nonneg x]
theorem stabWeight_le_four {x : ℝ} (hx : x ∈ Icc 0 1) : stabWeight x ≤ 4 := by
  rw [stabWeight_apply]; linarith [mul_nonneg (show 0 ≤ 1 - x by linarith [hx.2])
    (show 0 ≤ (1 - x) + (2 - x ^ 2) by nlinarith [hx.1, hx.2])]
theorem one_le_deriv_stabWeight {x : ℝ} (hx : x ∈ Icc 0 1) : 1 ≤ deriv stabWeight x := by
  rw [deriv_stabWeight]; nlinarith [hx.1, hx.2]
theorem deriv_stabWeight_le_four (x : ℝ) : deriv stabWeight x ≤ 4 := by
  rw [deriv_stabWeight]; nlinarith [sq_nonneg x]

private lemma contDiff_infty_deriv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (deriv g) := (show ContDiff ℝ (∞ + 1) g by simpa using hg).deriv'
private lemma deriv_sub_pow_mul {c : ℝ} {n : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    deriv (fun x : ℝ ↦ (((x - c) ^ (n + 1) : ℝ) : ℂ) * g x) = fun x : ℝ ↦
      (((x - c) ^ n : ℝ) : ℂ) * (((n + 1 : ℕ) : ℂ) * g x + ((x - c : ℝ) : ℂ) * deriv g x) := by
  ext x
  have hsub : HasDerivAt (fun y : ℝ ↦ y - c) 1 x :=
    ((hasDerivAt_id' x).sub_const c).congr_deriv (by ring)
  have hpow : HasDerivAt (fun y : ℝ ↦ (y - c) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (x - c) ^ n) x :=
    (hsub.pow (n + 1)).congr_deriv (by simp)
  have hx : HasDerivAt (fun y : ℝ ↦ (((y - c) ^ (n + 1) : ℝ) : ℂ))
      ((((n + 1 : ℕ) : ℝ) * (x - c) ^ n : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hpow
  exact ((hx.mul (hg.differentiable (by simp)).differentiableAt.hasDerivAt).congr_deriv
    (by push_cast; ring)).deriv
private lemma iteratedDeriv_sub_pow_mul :
    ∀ {k n : ℕ} {c : ℝ} {g : ℝ → ℂ}, ContDiff ℝ ∞ g → k ≤ n →
      iteratedDeriv k (fun x : ℝ ↦ (((x - c) ^ n : ℝ) : ℂ) * g x) c =
        if k = n then (Nat.factorial n : ℂ) * g c else 0
  | 0, 0, _, _, _, _ => by simp
  | 0, _ + 1, _, _, _, _ => by simp
  | k + 1, 0, _, _, _, hk => absurd hk (Nat.not_succ_le_zero k)
  | k + 1, n + 1, c, g, hg, hk => by
    have hg' : ContDiff ℝ ∞
        (fun x : ℝ ↦ ((n + 1 : ℕ) : ℂ) * g x + ((x - c : ℝ) : ℂ) * deriv g x) :=
      (contDiff_const.mul hg).add ((Complex.ofRealCLM.contDiff.comp
        (contDiff_id.sub contDiff_const)).mul (contDiff_infty_deriv hg))
    rw [iteratedDeriv_succ', deriv_sub_pow_mul hg,
      iteratedDeriv_sub_pow_mul hg' (Nat.le_of_succ_le_succ hk)]
    simp only [Nat.succ.injEq]; split_ifs with h
    · subst h; rw [Nat.factorial_succ, Nat.cast_mul]; simp; ring
    · rfl

/-- Smooth nontrivial witness `x ↦ x⁴ (1 - x)⁴`. -/
def quarticBubble (x : ℝ) : ℂ := ((x ^ 4 * (1 - x) ^ 4 : ℝ) : ℂ)
theorem quarticBubble_def (x : ℝ) : quarticBubble x = ((x ^ 4 * (1 - x) ^ 4 : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem quarticBubble_apply (x : ℝ) :
    quarticBubble x = ((x ^ 4 * (1 - x) ^ 4 : ℝ) : ℂ) := by rfl
theorem contDiff_quarticBubble : ContDiff ℝ ⊤ quarticBubble :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 4).mul ((contDiff_const.sub contDiff_id).pow 4))
theorem iteratedDeriv_quarticBubble_zero {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k quarticBubble 0 = 0 := by
  rw [show quarticBubble = fun x : ℝ ↦ (((x - 0) ^ 4 : ℝ) : ℂ) * (((1 - x) ^ 4 : ℝ) : ℂ) from
    funext fun x ↦ by simp [quarticBubble_apply],
    iteratedDeriv_sub_pow_mul (g := fun x : ℝ ↦ (((1 - x) ^ 4 : ℝ) : ℂ))
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_id).pow 4)).of_le le_top)
      (by omega)]; split_ifs with h <;> first | omega | rfl
theorem iteratedDeriv_quarticBubble_one {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k quarticBubble 1 = 0 := by
  rw [show quarticBubble = fun x : ℝ ↦ (((x - 1) ^ 4 : ℝ) : ℂ) * ((x ^ 4 : ℝ) : ℂ) from
    funext fun x ↦ by simp [quarticBubble_apply]; ring,
    iteratedDeriv_sub_pow_mul (g := fun x : ℝ ↦ ((x ^ 4 : ℝ) : ℂ))
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.pow 4)).of_le le_top) (by omega)]
  split_ifs with h <;> first | omega | rfl
theorem quarticBubble_zero : quarticBubble 0 = 0 := by simp
theorem quarticBubble_one : quarticBubble 1 = 0 := by simp
theorem deriv_quarticBubble_zero : deriv quarticBubble 0 = 0 := by
  simpa using iteratedDeriv_quarticBubble_zero (k := 1) (by decide)
theorem deriv_quarticBubble_one : deriv quarticBubble 1 = 0 := by
  simpa using iteratedDeriv_quarticBubble_one (k := 1) (by decide)
theorem iteratedDeriv_four_quarticBubble_zero : iteratedDeriv 4 quarticBubble 0 = 24 := by
  rw [show quarticBubble = fun x : ℝ ↦ (((x - 0) ^ 4 : ℝ) : ℂ) * (((1 - x) ^ 4 : ℝ) : ℂ) from
    funext fun x ↦ by simp [quarticBubble_apply],
    iteratedDeriv_sub_pow_mul (g := fun x : ℝ ↦ (((1 - x) ^ 4 : ℝ) : ℂ))
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_id).pow 4)).of_le le_top)
      le_rfl]; norm_num
theorem quarticBubble_half_ne_zero : quarticBubble (1 / 2) ≠ 0 := by
  rw [quarticBubble_apply, ne_eq, Complex.ofReal_eq_zero]; norm_num
theorem isThreeBCCompatible_quarticBubble : IsThreeBCCompatible quarticBubble :=
  ⟨quarticBubble_zero, quarticBubble_one, deriv_quarticBubble_one⟩

/-- Smooth witness `x ↦ x⁵ (1 - x)⁵` vanishing to order `4` at `0` and `1`. -/
def quinticBubble (x : ℝ) : ℂ := ((x ^ 5 * (1 - x) ^ 5 : ℝ) : ℂ)
theorem quinticBubble_def (x : ℝ) : quinticBubble x = ((x ^ 5 * (1 - x) ^ 5 : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem quinticBubble_apply (x : ℝ) :
    quinticBubble x = ((x ^ 5 * (1 - x) ^ 5 : ℝ) : ℂ) := by rfl
theorem contDiff_quinticBubble : ContDiff ℝ ⊤ quinticBubble :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 5).mul ((contDiff_const.sub contDiff_id).pow 5))
theorem quinticBubble_half_ne_zero : quinticBubble (1 / 2) ≠ 0 := by
  rw [quinticBubble_apply, ne_eq, Complex.ofReal_eq_zero]; norm_num
theorem iteratedDeriv_quinticBubble_zero {k : ℕ} (hk : k ≤ 4) :
    iteratedDeriv k quinticBubble 0 = 0 := by
  rw [show quinticBubble = fun x : ℝ ↦ (((x - 0) ^ 5 : ℝ) : ℂ) * (((1 - x) ^ 5 : ℝ) : ℂ) from
    funext fun x ↦ by simp [quinticBubble_apply],
    iteratedDeriv_sub_pow_mul (g := fun x : ℝ ↦ (((1 - x) ^ 5 : ℝ) : ℂ))
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_id).pow 5)).of_le le_top)
      (by omega)]; split_ifs with h <;> first | omega | rfl
theorem iteratedDeriv_quinticBubble_one {k : ℕ} (hk : k ≤ 4) :
    iteratedDeriv k quinticBubble 1 = 0 := by
  rw [show quinticBubble = fun x : ℝ ↦ (((x - 1) ^ 5 : ℝ) : ℂ) * ((-x ^ 5 : ℝ) : ℂ) from
    funext fun x ↦ by simp [quinticBubble_apply]; ring,
    iteratedDeriv_sub_pow_mul (g := fun x : ℝ ↦ ((-x ^ 5 : ℝ) : ℂ))
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.pow 5).neg).of_le le_top)
      (by omega)]; split_ifs with h <;> first | omega | rfl
theorem quinticBubble_zero : quinticBubble 0 = 0 := by simp
theorem quinticBubble_one : quinticBubble 1 = 0 := by simp
theorem deriv_quinticBubble_zero : deriv quinticBubble 0 = 0 := by
  simpa using iteratedDeriv_quinticBubble_zero (k := 1) (by decide)
theorem deriv_quinticBubble_one : deriv quinticBubble 1 = 0 := by
  simpa using iteratedDeriv_quinticBubble_one (k := 1) (by decide)
theorem isThreeBCCompatible_quinticBubble : IsThreeBCCompatible quinticBubble :=
  ⟨quinticBubble_zero, quinticBubble_one, deriv_quinticBubble_one⟩
end CoefficientsAndOperators
end Papers.arxiv_2406_18793
