module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Sun, Jun Zheng, Guchuan Zhu,
   "Finite-time input-to-state stability for infinite-dimensional systems", arXiv:2408.10378
   (v1), https://arxiv.org/abs/2408.10378. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Control Flows, Generalized Comparison Functions, and the FTISS Lyapunov Theorem

Formalizes Section 2.1 and Section 2.2 of Sun, Zheng, and Zhu (`arXiv:2408.10378v1`): control
flows, generalized finite-time comparison functions, extended-real Dini Lie derivatives, and the
finite-time input-to-state stability (FTISS) Lyapunov theorem under standard Lean axioms.

## Main declarations

* Comparison classes `IsClassP`, canonical `ODE.IsClassK` and `ODE.IsClassKInf`, `IsClassGKL`,
  inverse `kInftyInv` (`isClassKInf_kInftyInv`), real-power closure lemmas (`isClassK_rpow`,
  `isClassK_rpow_comp`, `isClassKInf_const_mul_rpow`, `IsClassGKL.comp_classK`), and finite-time
  decay envelope `ftissDecayAux` with `ftissSettlingTime` (`isClassGKL_ftissDecayAux`).
* Input operations `timeShift`, `concatInput`, `IsShiftInvariantInputSpace`, `shiftInput`
  (instantiated on `ℝ≥0 →ᵇ U`), and `IsConcatClosedInputSpace` (`exists_bcf_concatInput_of_eq`,
  `not_isConcatClosedInputSpace_bcf`, `memℓp_infty_concatInput`).
* Semiflows `PartialControlFlow`, `PartialControlFlow.IsForwardComplete`, `ControlFlow`,
  `ControlFlow.HasUniqueZeroEquilibrium`, and `ControlFlow.IsFTISS`.
* Lie derivative `lieDerivDini`, `IsFTISSLyapunovFunctionalWith`, `IsFTISSLyapunovFunctional`,
  Dini power-decay comparison `le_ftissDecayAux_of_upperRightDini_le`, sublevel invariance
  `invariant_sublevel_of_isFTISSLyapunovFunctionalWith`, quantitative bounds
  `norm_phi_le_of_isFTISSLyapunovFunctionalWith` and `phi_eq_zero_of_ge_settlingTime`, and
  `ControlFlow.isFTISS_of_isFTISSLyapunovFunctional`.
* Sublinear ODE benchmark `sublinearODEFlow` (`sublinearODEFlow_ftiss_and_sharp_settling`).

## Source correspondence

* `ftiss.tex`, lines 266–275: `IsClassP`, `ODE.IsClassK`
  (`ode_isClassK_iff_isClassP_and_strictMonoOn`), `ODE.IsClassKInf`
  (`ode_isClassKInf_iff_not_bddAbove`), `kInftyInv`.
* Section 2.1 (`\label{3.1}`, lines 285–343): Definition 1 (`\label{S}`: `timeShift`,
  `concatInput`, `IsShiftInvariantInputSpace`, `IsConcatClosedInputSpace`, `PartialControlFlow`,
  `ControlFlow`), Definition 2 (`PartialControlFlow.IsForwardComplete`,
  `PartialControlFlow.toControlFlow`), Definition 3 (`\label{q}`: `IsClassGKL`,
  `ftissSettlingTime`, `ftissDecayAux`, `isClassGKL_ftissDecayAux`), Definition 4
  (`ControlFlow.IsFTISS`).
* Section 2.2 (`\label{3.2}`, lines 346–510): Dini/Lie derivatives
  (`upperRightDini_eq_limsup_add_pos`, `lieDerivDini`, `lieDerivDini_eq_limsup`,
  `upperRightDini_traj_eq_lieDerivDini`), Definition 5 (`\label{n}`, `\label{i}`, `\label{ii}`:
  `IsFTISSLyapunovFunctionalWith`, `IsFTISSLyapunovFunctional`), **(H1)**–**(H3)**
  (`instIsShiftInvariantInputSpaceBCF`, `ControlFlow.HasUniqueZeroEquilibrium`,
  `hasUniqueZeroEquilibrium_of_isFTISSLyapunovFunctional`), Theorem 1 (`\label{th}`:
  `invariant_sublevel_of_isFTISSLyapunovFunctionalWith`,
  `norm_phi_le_of_isFTISSLyapunovFunctionalWith`, `phi_eq_zero_of_ge_settlingTime`,
  `ControlFlow.isFTISS_of_isFTISSLyapunovFunctional`).
-/

public section

open Filter Function Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2408_10378

/-! ### 1. Comparison Function Classes (`𝒫`, `𝒦`, `𝒦_∞`, `𝒢𝒦ℒ`) -/

/-- Class `𝒫`: continuous on `[0, ∞)`, `γ 0 = 0`, and strictly positive on `(0, ∞)`. -/
def IsClassP (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ ∀ ⦃s : ℝ⦄, 0 < s → 0 < γ s
/-- Definitional expansion of `IsClassP`. -/
theorem isClassP_def (γ : ℝ → ℝ) :
    IsClassP γ = (ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ ∀ ⦃s : ℝ⦄, 0 < s → 0 < γ s) := by rfl
/-- Unfolding equivalence for `IsClassP`. -/
@[simp, grind =] theorem isClassP_iff {γ : ℝ → ℝ} :
    IsClassP γ ↔ ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ ∀ ⦃s : ℝ⦄, 0 < s → 0 < γ s := by rfl
/-- Nonnegativity of a class-`𝒫` function on `[0, ∞)`. -/
theorem IsClassP.nonneg {γ : ℝ → ℝ} (hγ : IsClassP γ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ γ s := by
  rcases hs.eq_or_lt with rfl | hs'; · simp [hγ.2.1]
  exact (hγ.2.2 hs').le
/-- Every class-`𝒫` function maps `[0, ∞)` into `[0, ∞)`. -/
theorem IsClassP.mapsTo_Ici {γ : ℝ → ℝ} (hγ : IsClassP γ) : MapsTo γ (Ici 0) (Ici 0) :=
  fun _ hs ↦ hγ.nonneg hs
/-- On `[0, ∞)`, a class-`𝒫` function vanishes if and only if its argument vanishes. -/
theorem IsClassP.eq_zero_iff {γ : ℝ → ℝ} (hγ : IsClassP γ) {s : ℝ} (hs : 0 ≤ s) :
    γ s = 0 ↔ s = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hs0 ↦ hs0 ▸ hγ.2.1⟩
  rcases hs.eq_or_lt with rfl | hs'; · rfl
  exact absurd h0 (hγ.2.2 hs').ne'

/-- Every `ODE.IsClassK` function belongs to `IsClassP`. -/
theorem isClassP_of_isClassK {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) : IsClassP γ :=
  ⟨hγ.continuousOn, hγ.map_zero, fun _ hs ↦ hγ.pos hs⟩

/-- Equivalence between `ODE.IsClassK γ` and `IsClassP γ ∧ StrictMonoOn γ (Ici 0)`. -/
theorem ode_isClassK_iff_isClassP_and_strictMonoOn {γ : ℝ → ℝ} :
    ODE.IsClassK γ ↔ IsClassP γ ∧ StrictMonoOn γ (Ici 0) :=
  ⟨fun h ↦ ⟨isClassP_of_isClassK h, h.strictMonoOn⟩, fun ⟨hp, hsm⟩ ↦ ⟨hp.1, hp.2.1, hsm⟩⟩

/-- Every `ODE.IsClassK` function maps `[0, ∞)` into `[0, ∞)`. -/
theorem mapsTo_Ici_of_isClassK {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) : MapsTo γ (Ici 0) (Ici 0) :=
  (isClassP_of_isClassK hγ).mapsTo_Ici

/-- On `[0, ∞)`, an `ODE.IsClassK` function vanishes if and only if its argument vanishes. -/
theorem eq_zero_iff_of_isClassK {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {s : ℝ} (hs : 0 ≤ s) :
    γ s = 0 ↔ s = 0 :=
  (isClassP_of_isClassK hγ).eq_zero_iff hs

/-- For `p > 0`, `s ↦ s ^ p` belongs to `ODE.IsClassK`. -/
theorem isClassK_rpow {p : ℝ} (hp : 0 < p) : ODE.IsClassK (fun s : ℝ ↦ s ^ p) :=
  ⟨(Real.continuous_rpow_const hp.le).continuousOn, Real.zero_rpow hp.ne',
    fun _ ha _ _ hab ↦ Real.rpow_lt_rpow ha hab hp⟩

/-- Post-composing an `ODE.IsClassK` function with `r ↦ r ^ p` (`p > 0`) preserves
`ODE.IsClassK`. -/
theorem isClassK_rpow_comp {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {p : ℝ} (hp : 0 < p) :
    ODE.IsClassK (fun s ↦ γ s ^ p) :=
  (isClassK_rpow hp).comp hγ

/-- For `c > 0` and `p > 0`, `s ↦ c * s ^ p` belongs to `ODE.IsClassK`. -/
theorem isClassK_const_mul_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ODE.IsClassK (fun s : ℝ ↦ c * s ^ p) :=
  (isClassK_rpow hp).const_mul hc

/-- Equivalence between `ODE.IsClassKInf γ` and unboundedness of `γ` on `[0, ∞)`. -/
theorem ode_isClassKInf_iff_not_bddAbove {γ : ℝ → ℝ} :
    ODE.IsClassKInf γ ↔ ODE.IsClassK γ ∧ ¬ BddAbove (γ '' Ici 0) := by
  refine ⟨fun ⟨hK, htend⟩ ↦ ⟨hK, fun ⟨B, hB⟩ ↦ ?_⟩, fun ⟨hK, hnb⟩ ↦ ⟨hK, ?_⟩⟩
  · obtain ⟨s, hsB, hs0⟩ :=
      ((Filter.tendsto_atTop.mp htend (B + 1)).and (eventually_ge_atTop (0 : ℝ))).exists
    linarith [hB ⟨s, hs0, rfl⟩]
  · rw [Filter.tendsto_atTop]; intro B
    have hex : ∃ s ≥ (0 : ℝ), B ≤ γ s := by
      by_contra! hlt; exact hnb ⟨B, by rintro _ ⟨s, hs, rfl⟩; exact (hlt s hs).le⟩
    obtain ⟨s₀, hs₀, hBs₀⟩ := hex
    filter_upwards [eventually_ge_atTop s₀] with s hs
    exact hBs₀.trans (hK.monotoneOn hs₀ (hs₀.trans hs) hs)

/-- For `p > 0`, `s ↦ s ^ p` belongs to `ODE.IsClassKInf`. -/
theorem isClassKInf_rpow {p : ℝ} (hp : 0 < p) : ODE.IsClassKInf (fun s : ℝ ↦ s ^ p) :=
  ⟨isClassK_rpow hp, tendsto_rpow_atTop hp⟩

/-- For `c > 0` and `p > 0`, `s ↦ c * s ^ p` belongs to `ODE.IsClassKInf`. -/
theorem isClassKInf_const_mul_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ODE.IsClassKInf (fun s : ℝ ↦ c * s ^ p) :=
  ⟨isClassK_const_mul_rpow hc hp, (tendsto_rpow_atTop hp).const_mul_atTop hc⟩

/-- Every `ODE.IsClassKInf` function maps `[0, ∞)` surjectively onto `[0, ∞)`. -/
theorem surjOn_Ici_of_isClassKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    SurjOn α (Ici 0) (Ici 0) := fun y hy ↦ by
  obtain ⟨R, hyR, hR0⟩ :=
    ((Filter.tendsto_atTop.mp hα.tendsto_atTop y).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨x, hxIcc, hxy⟩ := intermediate_value_Icc hR0
    (hα.isClassK.continuousOn.mono Icc_subset_Ici_self)
    ⟨by simpa [hα.isClassK.map_zero] using hy, hyR⟩
  exact ⟨x, hxIcc.1, hxy⟩

/-- Every `ODE.IsClassKInf` function restricts to a bijection from `[0, ∞)` onto `[0, ∞)`. -/
theorem bijOn_Ici_of_isClassKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    BijOn α (Ici 0) (Ici 0) :=
  ⟨mapsTo_Ici_of_isClassK hα.isClassK, hα.isClassK.strictMonoOn.injOn, surjOn_Ici_of_isClassKInf hα⟩

/-- Canonical inverse `α⁻¹ : ℝ → ℝ` of a class-`𝒦_∞` function on `[0, ∞)` (`0` on `(-∞, 0)`). -/
noncomputable def kInftyInv (α : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then Function.invFunOn α (Ici 0) y else 0
/-- Definitional expansion of `kInftyInv`. -/
theorem kInftyInv_def (α : ℝ → ℝ) (y : ℝ) :
    kInftyInv α y = if 0 ≤ y then Function.invFunOn α (Ici 0) y else 0 := by rfl
/-- Left-inverse identity `kInftyInv α (α x) = x` on `[0, ∞)`. -/
theorem kInftyInv_comp_apply {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x : ℝ}
    (hx : 0 ≤ x) : kInftyInv α (α x) = x := by
  rw [kInftyInv_def, ite_eq_left_iff.mpr fun h ↦ (h (hα.isClassK.nonneg hx)).elim]
  exact (bijOn_Ici_of_isClassKInf hα).invOn_invFunOn.1 hx
/-- On `[0, ∞)`, `kInftyInv α` takes nonnegative values. -/
theorem kInftyInv_nonneg {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ kInftyInv α y := by
  obtain ⟨x, hx, rfl⟩ := surjOn_Ici_of_isClassKInf hα hy
  simpa [kInftyInv_comp_apply hα hx] using hx
/-- Right-inverse identity `α (kInftyInv α y) = y` on `[0, ∞)`. -/
theorem apply_kInftyInv {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ}
    (hy : 0 ≤ y) : α (kInftyInv α y) = y := by
  rw [kInftyInv_def, ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
  exact (bijOn_Ici_of_isClassKInf hα).invOn_invFunOn.2 hy
/-- Galois equivalence `kInftyInv α y ≤ x ↔ y ≤ α x` on `[0, ∞)`. -/
theorem kInftyInv_le_iff {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y x : ℝ}
    (hy : 0 ≤ y) (hx : 0 ≤ x) : kInftyInv α y ≤ x ↔ y ≤ α x := by
  rw [← hα.isClassK.strictMonoOn.le_iff_le (kInftyInv_nonneg hα hy) hx, apply_kInftyInv hα hy]
/-- Galois equivalence `x ≤ kInftyInv α y ↔ α x ≤ y` on `[0, ∞)`. -/
theorem le_kInftyInv_iff {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≤ kInftyInv α y ↔ α x ≤ y := by
  rw [← hα.isClassK.strictMonoOn.le_iff_le hx (kInftyInv_nonneg hα hy), apply_kInftyInv hα hy]
/-- If `α` belongs to `ODE.IsClassKInf`, then `kInftyInv α` also belongs to `ODE.IsClassKInf`. -/
theorem isClassKInf_kInftyInv {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ODE.IsClassKInf (kInftyInv α) := by
  have h0 : kInftyInv α 0 = 0 := by
    simpa [hα.isClassK.map_zero] using kInftyInv_comp_apply hα (le_refl 0)
  have hsm : StrictMonoOn (kInftyInv α) (Ici 0) := by
    intro y₁ hy₁ y₂ hy₂ hy; by_contra! hle
    have hαle := hα.isClassK.monotoneOn (kInftyInv_nonneg hα hy₂) (kInftyInv_nonneg hα hy₁) hle
    rw [apply_kInftyInv hα hy₂, apply_kInftyInv hα hy₁] at hαle
    exact not_lt_of_ge hαle hy
  have hcont : ContinuousOn (kInftyInv α) (Ici 0) := by
    rw [hsm.monotoneOn.continuousOn_iff_isDarbouxOn (convex_Ici 0)]
    intro a ha b hb hab x hx
    rw [uIcc_of_le (hsm.monotoneOn ha hb hab)] at hx
    have hx0 : 0 ≤ x := (kInftyInv_nonneg hα ha).trans hx.1
    refine ⟨α x, ⟨?_, ?_⟩, kInftyInv_comp_apply hα hx0⟩
    · simpa [apply_kInftyInv hα ha] using hα.isClassK.monotoneOn (kInftyInv_nonneg hα ha) hx0 hx.1
    · simpa [apply_kInftyInv hα hb] using hα.isClassK.monotoneOn hx0 (kInftyInv_nonneg hα hb) hx.2
  have htend : Tendsto (kInftyInv α) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro B
    have hB₀ : 0 ≤ max 0 B := le_max_left 0 B
    filter_upwards [eventually_ge_atTop (α (max 0 B))] with y hy
    exact (le_max_right 0 B).trans ((le_kInftyInv_iff hα hB₀
      ((hα.isClassK.nonneg hB₀).trans hy)).mpr hy)
  exact ⟨⟨hcont, h0, hsm⟩, htend⟩

/-- Generalized class `𝒢𝒦ℒ`: jointly continuous and nonnegative on `[0, ∞) × [0, ∞)`, class `𝒦`
at `t = 0`, antitone in `t ≥ 0`, and vanishing for `t ≥ T(s)` with continuous `T ≥ 0`. -/
def IsClassGKL (β : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry β) (Ici 0 ×ˢ Ici 0) ∧
    (∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ β s t) ∧ ODE.IsClassK (fun s ↦ β s 0) ∧
    (∀ ⦃s : ℝ⦄, 0 ≤ s → AntitoneOn (β s) (Ici 0)) ∧
    ∃ T : ℝ → ℝ, ContinuousOn T (Ici 0) ∧ (∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ T s) ∧
      ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, T s ≤ t → β s t = 0
/-- Definitional expansion of `IsClassGKL`. -/
theorem isClassGKL_def (β : ℝ → ℝ → ℝ) :
    IsClassGKL β = (ContinuousOn (Function.uncurry β) (Ici 0 ×ˢ Ici 0) ∧
      (∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ β s t) ∧ ODE.IsClassK (fun s ↦ β s 0) ∧
      (∀ ⦃s : ℝ⦄, 0 ≤ s → AntitoneOn (β s) (Ici 0)) ∧
      ∃ T : ℝ → ℝ, ContinuousOn T (Ici 0) ∧ (∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ T s) ∧
        ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, T s ≤ t → β s t = 0) := by rfl
/-- Unfolding equivalence for `IsClassGKL`. -/
@[simp, grind =] theorem isClassGKL_iff {β : ℝ → ℝ → ℝ} :
    IsClassGKL β ↔ ContinuousOn (Function.uncurry β) (Ici 0 ×ˢ Ici 0) ∧
      (∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ β s t) ∧ ODE.IsClassK (fun s ↦ β s 0) ∧
      (∀ ⦃s : ℝ⦄, 0 ≤ s → AntitoneOn (β s) (Ici 0)) ∧
      ∃ T : ℝ → ℝ, ContinuousOn T (Ici 0) ∧ (∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ T s) ∧
        ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, T s ≤ t → β s t = 0 := by rfl
/-- Nonnegativity of a class-`𝒢𝒦ℒ` function on `[0, ∞) × [0, ∞)`. -/
theorem IsClassGKL.nonneg {β : ℝ → ℝ → ℝ} (hβ : IsClassGKL β) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : 0 ≤ β s t := hβ.2.1 hs ht
/-- Continuity of `t ↦ β s t` on `[0, ∞)` for each fixed `s ≥ 0`. -/
theorem IsClassGKL.continuousOn_time {β : ℝ → ℝ → ℝ} (hβ : IsClassGKL β) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (β s) (Ici 0) :=
  hβ.1.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hs, ht⟩
/-- At `s = 0`, a class-`𝒢𝒦ℒ` function vanishes for all `t ≥ 0`. -/
theorem IsClassGKL.zero_left {β : ℝ → ℝ → ℝ} (hβ : IsClassGKL β) {t : ℝ} (ht : 0 ≤ t) :
    β 0 t = 0 :=
  le_antisymm ((hβ.2.2.2.1 (le_refl 0) (le_refl 0) ht ht).trans_eq hβ.2.2.1.map_zero)
    (hβ.nonneg (le_refl 0) ht)
/-- For each fixed `s ≥ 0`, `t ↦ β s t` converges to `0` as `t → +∞`. -/
theorem IsClassGKL.tendsto_atTop_zero {β : ℝ → ℝ → ℝ} (hβ : IsClassGKL β) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (β s) atTop (𝓝 0) := by
  obtain ⟨T, -, -, hT⟩ := hβ.2.2.2.2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (T s)] with t ht; exact (hT hs ht).symm
/-- Composition `(s, t) ↦ φ (β (ψ s) t)` with class-`𝒦` functions `φ, ψ` preserves class `𝒢𝒦ℒ`. -/
theorem IsClassGKL.comp_classK {β : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ} (hβ : IsClassGKL β)
    (hφ : ODE.IsClassK φ) (hψ : ODE.IsClassK ψ) : IsClassGKL (fun s t ↦ φ (β (ψ s) t)) := by
  obtain ⟨hcont, hnn, hK0, hanti, T, hTcont, hTnn, hTzero⟩ := hβ
  refine ⟨?_, fun _ hs _ ht ↦ hφ.nonneg (hnn (hψ.nonneg hs) ht), hφ.comp (hK0.comp hψ),
    fun _ hs _ ht₁ _ ht₂ ht ↦ hφ.monotoneOn (hnn (hψ.nonneg hs) ht₂) (hnn (hψ.nonneg hs) ht₁)
      (hanti (hψ.nonneg hs) ht₁ ht₂ ht),
    fun s ↦ T (ψ s), hTcont.comp hψ.continuousOn (mapsTo_Ici_of_isClassK hψ),
    fun _ hs ↦ hTnn (hψ.nonneg hs), ?_⟩
  · have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (ψ p.1, p.2)) (Ici 0 ×ˢ Ici 0) :=
      (hψ.continuousOn.comp continuousOn_fst fun _ (hp : _ ∈ Ici 0 ×ˢ Ici 0) ↦ hp.1).prodMk
        continuousOn_snd
    have hinner : ContinuousOn (fun p : ℝ × ℝ ↦ β (ψ p.1) p.2) (Ici 0 ×ˢ Ici 0) :=
      hcont.comp hmap fun _ (hp : _ ∈ Ici 0 ×ˢ Ici 0) ↦ ⟨hψ.nonneg hp.1, hp.2⟩
    exact hφ.continuousOn.comp hinner fun _ (hp : _ ∈ Ici 0 ×ˢ Ici 0) ↦ hnn (hψ.nonneg hp.1) hp.2
  · intro s hs t ht; dsimp only; rw [hTzero (hψ.nonneg hs) ht, hφ.map_zero]

/-- Settling-time profile `T(s) = s ^ (1 - σ₀) / (M * (1 - σ₀))`. -/
noncomputable def ftissSettlingTime (M σ₀ s : ℝ) : ℝ := s ^ (1 - σ₀) / (M * (1 - σ₀))
/-- Definitional expansion of `ftissSettlingTime`. -/
theorem ftissSettlingTime_def (M σ₀ s : ℝ) :
    ftissSettlingTime M σ₀ s = s ^ (1 - σ₀) / (M * (1 - σ₀)) := by rfl
/-- Finite-time power-decay envelope `β₁(s, t)` equal to
`(s ^ (1 - σ₀) - M * (1 - σ₀) * t) ^ (1 / (1 - σ₀))` for `t < T(s)` and `0` otherwise. -/
noncomputable def ftissDecayAux (M σ₀ s t : ℝ) : ℝ :=
  if t < ftissSettlingTime M σ₀ s then (s ^ (1 - σ₀) - M * (1 - σ₀) * t) ^ (1 / (1 - σ₀)) else 0
/-- Definitional expansion of `ftissDecayAux`. -/
theorem ftissDecayAux_def (M σ₀ s t : ℝ) :
    ftissDecayAux M σ₀ s t = if t < ftissSettlingTime M σ₀ s then
      (s ^ (1 - σ₀) - M * (1 - σ₀) * t) ^ (1 / (1 - σ₀)) else 0 := by rfl
/-- Truncated-power representation `(max 0 (s ^ (1 - σ₀) - M * (1 - σ₀) * t)) ^ (1 / (1 - σ₀))`. -/
theorem ftissDecayAux_eq_max_rpow {M σ₀ : ℝ} (hM : 0 < M) (hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1) (s t : ℝ) :
    ftissDecayAux M σ₀ s t = (max 0 (s ^ (1 - σ₀) - M * (1 - σ₀) * t)) ^ (1 / (1 - σ₀)) := by
  have hq : 0 < 1 - σ₀ := sub_pos.mpr hσ₀.2
  have hMq : 0 < M * (1 - σ₀) := mul_pos hM hq
  rw [ftissDecayAux_def, ftissSettlingTime_def]; split_ifs with hlt
  · have hmul : t * (M * (1 - σ₀)) < s ^ (1 - σ₀) := (lt_div_iff₀ hMq).mp hlt
    rw [max_eq_right (by linarith)]
  · have hmul : s ^ (1 - σ₀) ≤ t * (M * (1 - σ₀)) := (div_le_iff₀ hMq).mp (le_of_not_gt hlt)
    rw [max_eq_left (by linarith), Real.zero_rpow (one_div_ne_zero hq.ne')]
/-- At `t = 0` and `s ≥ 0`, `ftissDecayAux M σ₀ s 0 = s`. -/
@[simp] theorem ftissDecayAux_zero_right {M σ₀ s : ℝ} (hM : 0 < M) (hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1)
    (hs : 0 ≤ s) : ftissDecayAux M σ₀ s 0 = s := by
  have hq : 0 < 1 - σ₀ := sub_pos.mpr hσ₀.2
  rw [ftissDecayAux_eq_max_rpow hM hσ₀ s 0, mul_zero, sub_zero,
    max_eq_right (Real.rpow_nonneg hs _), ← Real.rpow_mul hs, mul_one_div_cancel hq.ne',
    Real.rpow_one]
/-- Vanishing of `ftissDecayAux M σ₀ s t` for `t ≥ ftissSettlingTime M σ₀ s`. -/
theorem ftissDecayAux_eq_zero_of_ge {M σ₀ s t : ℝ} (ht : ftissSettlingTime M σ₀ s ≤ t) :
    ftissDecayAux M σ₀ s t = 0 := by
  rw [ftissDecayAux_def, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge ht hlt).elim]
/-- Monotonicity of `s ↦ ftissDecayAux M σ₀ s t` on `[0, ∞)`. -/
theorem monotoneOn_ftissDecayAux_left {M σ₀ : ℝ} (hM : 0 < M) (hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) : MonotoneOn (fun s ↦ ftissDecayAux M σ₀ s t) (Ici 0) := by
  have hq : 0 < 1 - σ₀ := sub_pos.mpr hσ₀.2
  intro s₁ hs₁ s₂ _ hs; dsimp only
  rw [ftissDecayAux_eq_max_rpow hM hσ₀ s₁ t, ftissDecayAux_eq_max_rpow hM hσ₀ s₂ t]
  refine Real.rpow_le_rpow (le_max_left 0 _) (max_le_max_left 0 ?_) (one_div_pos.mpr hq).le
  linarith [Real.rpow_le_rpow hs₁ hs hq.le]
/-- For `M > 0` and `σ₀ ∈ (0, 1)`, `ftissDecayAux M σ₀` belongs to class `𝒢𝒦ℒ`. -/
theorem isClassGKL_ftissDecayAux {M σ₀ : ℝ} (hM : 0 < M) (hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1) :
    IsClassGKL (ftissDecayAux M σ₀) := by
  have hq : 0 < 1 - σ₀ := sub_pos.mpr hσ₀.2
  have hq_inv : 0 < 1 / (1 - σ₀) := one_div_pos.mpr hq
  refine ⟨?_, ?_, ?_, ?_, ftissSettlingTime M σ₀,
    ((Real.continuous_rpow_const hq.le).div_const _).continuousOn,
    fun _ hs ↦ div_nonneg (Real.rpow_nonneg hs _) (mul_pos hM hq).le,
    fun _ _ _ ht ↦ ftissDecayAux_eq_zero_of_ge ht⟩
  · have hmodel : Continuous fun p : ℝ × ℝ ↦
        (max (0 : ℝ) (p.1 ^ (1 - σ₀) - M * (1 - σ₀) * p.2)) ^ (1 / (1 - σ₀)) :=
      (Real.continuous_rpow_const hq_inv.le).comp <| continuous_const.max <|
        ((Real.continuous_rpow_const hq.le).comp continuous_fst).sub
          (continuous_const.mul continuous_snd)
    exact hmodel.continuousOn.congr fun p _ ↦ ftissDecayAux_eq_max_rpow hM hσ₀ p.1 p.2
  · intro s _ t _; rw [ftissDecayAux_eq_max_rpow hM hσ₀ s t]
    exact Real.rpow_nonneg (le_max_left 0 _) _
  · refine ⟨continuousOn_id.congr fun s hs ↦ ftissDecayAux_zero_right hM hσ₀ hs,
      ftissDecayAux_zero_right hM hσ₀ (le_refl 0), fun s₁ hs₁ s₂ hs₂ hs ↦ ?_⟩
    simpa [ftissDecayAux_zero_right hM hσ₀ hs₁, ftissDecayAux_zero_right hM hσ₀ hs₂] using hs
  · intro s _ t₁ _ t₂ _ ht
    rw [ftissDecayAux_eq_max_rpow hM hσ₀ s t₁, ftissDecayAux_eq_max_rpow hM hσ₀ s t₂]
    refine Real.rpow_le_rpow (le_max_left 0 _) (max_le_max_left 0 ?_) hq_inv.le
    nlinarith [(mul_pos hM hq).le]

/-! ### 2. Input Spaces, Time Shifts, Concatenation, and Control Flows -/

/-- Right time-shift `(timeShift τ u)(s) = u(s + τ)` of an input signal `u : ℝ≥0 → U`. -/
def timeShift {U : Type*} (τ : ℝ≥0) (u : ℝ≥0 → U) : ℝ≥0 → U := fun s ↦ u (s + τ)
/-- Definitional expansion of `timeShift`. -/
theorem timeShift_def {U : Type*} (τ : ℝ≥0) (u : ℝ≥0 → U) :
    timeShift τ u = fun s ↦ u (s + τ) := by rfl
/-- Pointwise evaluation of `timeShift`. -/
@[simp, grind =] theorem timeShift_apply {U : Type*} (τ : ℝ≥0) (u : ℝ≥0 → U) (s : ℝ≥0) :
    timeShift τ u s = u (s + τ) := by rfl
/-- Shifting by `0` leaves any input signal unchanged. -/
@[simp] theorem timeShift_zero {U : Type*} (u : ℝ≥0 → U) : timeShift 0 u = u := by ext s; simp
/-- Semigroup law for successive time shifts. -/
theorem timeShift_add {U : Type*} (t h : ℝ≥0) (u : ℝ≥0 → U) :
    timeShift h (timeShift t u) = timeShift (t + h) u := by ext s; simp [add_assoc, add_comm t h]

/-- Concatenation `(concatInput t u₁ u₂)(τ)` at switching time `t` (`u₁ τ` on `[0, t]`,
`u₂ (τ - t)` on `(t, ∞)`). -/
noncomputable def concatInput {U : Type*} (t : ℝ≥0) (u₁ u₂ : ℝ≥0 → U) : ℝ≥0 → U :=
  fun τ ↦ if τ ≤ t then u₁ τ else u₂ (τ - t)
/-- Definitional expansion of `concatInput`. -/
theorem concatInput_def {U : Type*} (t : ℝ≥0) (u₁ u₂ : ℝ≥0 → U) :
    concatInput t u₁ u₂ = fun τ ↦ if τ ≤ t then u₁ τ else u₂ (τ - t) := by rfl
/-- Evaluation of `concatInput t u₁ u₂` at `τ ≤ t`. -/
@[simp] theorem concatInput_of_le {U : Type*} {t τ : ℝ≥0} (hτ : τ ≤ t) (u₁ u₂ : ℝ≥0 → U) :
    concatInput t u₁ u₂ τ = u₁ τ := by
  rw [concatInput_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ (h hτ).elim
/-- Evaluation of `concatInput t u₁ u₂` at `τ > t`. -/
@[simp] theorem concatInput_of_gt {U : Type*} {t τ : ℝ≥0} (hτ : t < τ) (u₁ u₂ : ℝ≥0 → U) :
    concatInput t u₁ u₂ τ = u₂ (τ - t) := by
  rw [concatInput_def]; dsimp only; exact ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hτ).elim

/-- A normed space `Uc` of `U`-valued signals on `ℝ≥0` is *shift-invariant* if every shifted signal
`timeShift τ u` belongs to `Uc` with norm at most `‖u‖`. -/
class IsShiftInvariantInputSpace (U : outParam Type*) [NormedAddCommGroup U]
    (Uc : Type*) [NormedAddCommGroup Uc] [FunLike Uc ℝ≥0 U] : Prop where
  /-- Existence of the shifted signal in `Uc` with non-increased norm. -/
  exists_shift : ∀ (τ : ℝ≥0) (u : Uc), ∃ u' : Uc, ⇑u' = timeShift τ u ∧ ‖u'‖ ≤ ‖u‖

section ShiftAPI
variable {U Uc : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Uc]
  [FunLike Uc ℝ≥0 U] [IsShiftInvariantInputSpace U Uc]
/-- Canonical time-shift operator on a shift-invariant input space `Uc`. -/
noncomputable def shiftInput (τ : ℝ≥0) (u : Uc) : Uc :=
  (IsShiftInvariantInputSpace.exists_shift τ u).choose
/-- Definitional expansion of `shiftInput`. -/
theorem shiftInput_def (τ : ℝ≥0) (u : Uc) :
    shiftInput τ u = (IsShiftInvariantInputSpace.exists_shift τ u).choose := by rfl
/-- Underlying function of `shiftInput τ u`. -/
theorem coe_shiftInput (τ : ℝ≥0) (u : Uc) : ⇑(shiftInput τ u) = timeShift τ u :=
  (IsShiftInvariantInputSpace.exists_shift τ u).choose_spec.1
/-- Pointwise evaluation of `shiftInput`. -/
@[simp, grind =] theorem shiftInput_apply (τ : ℝ≥0) (u : Uc) (s : ℝ≥0) :
    shiftInput τ u s = u (s + τ) := congr_fun (coe_shiftInput τ u) s
/-- Shift non-expansiveness `‖shiftInput τ u‖ ≤ ‖u‖`. -/
theorem norm_shiftInput_le (τ : ℝ≥0) (u : Uc) : ‖shiftInput τ u‖ ≤ ‖u‖ :=
  (IsShiftInvariantInputSpace.exists_shift τ u).choose_spec.2
/-- Shifting by `0` in `Uc` is the identity. -/
@[simp] theorem shiftInput_zero (u : Uc) : shiftInput 0 u = u := DFunLike.ext _ _ fun s ↦ by simp
/-- Semigroup law `shiftInput h (shiftInput t u) = shiftInput (t + h) u`. -/
theorem shiftInput_add (t h : ℝ≥0) (u : Uc) :
    shiftInput h (shiftInput t u) = shiftInput (t + h) u :=
  DFunLike.ext _ _ fun s ↦ by simp [add_assoc, add_comm t h]
end ShiftAPI

/-- Bounded continuous inputs `ℝ≥0 →ᵇ U` satisfy `IsShiftInvariantInputSpace`. -/
instance instIsShiftInvariantInputSpaceBCF {U : Type*} [NormedAddCommGroup U] :
    IsShiftInvariantInputSpace U (ℝ≥0 →ᵇ U) where
  exists_shift τ u :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun s ↦ u (s + τ))
        (u.continuous.comp (continuous_id.add continuous_const)) ‖u‖
        (fun s ↦ u.norm_coe_le_norm (s + τ)),
      rfl, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg u) _⟩
/-- Shifting the zero signal in `ℝ≥0 →ᵇ U` yields `0`. -/
@[simp] theorem shiftInput_bcf_zero {U : Type*} [NormedAddCommGroup U] (τ : ℝ≥0) :
    shiftInput τ (0 : ℝ≥0 →ᵇ U) = 0 := DFunLike.ext _ _ fun _ ↦ by simp

/-- Closure of `Uc` under arbitrary positive-time concatenations `concatInput t u₁ u₂`. -/
def IsConcatClosedInputSpace (U : Type*) (Uc : Type*) [FunLike Uc ℝ≥0 U] : Prop :=
  ∀ ⦃t : ℝ≥0⦄, 0 < t → ∀ u₁ u₂ : Uc, ∃ u' : Uc, ⇑u' = concatInput t u₁ u₂
/-- Definitional expansion of `IsConcatClosedInputSpace`. -/
theorem isConcatClosedInputSpace_def (U : Type*) (Uc : Type*) [FunLike Uc ℝ≥0 U] :
    IsConcatClosedInputSpace U Uc =
      (∀ ⦃t : ℝ≥0⦄, 0 < t → ∀ u₁ u₂ : Uc, ∃ u' : Uc, ⇑u' = concatInput t u₁ u₂) := by rfl
/-- Unfolding equivalence for `IsConcatClosedInputSpace`. -/
@[simp, grind =] theorem isConcatClosedInputSpace_iff {U Uc : Type*} [FunLike Uc ℝ≥0 U] :
    IsConcatClosedInputSpace U Uc ↔
      ∀ ⦃t : ℝ≥0⦄, 0 < t → ∀ u₁ u₂ : Uc, ∃ u' : Uc, ⇑u' = concatInput t u₁ u₂ := by rfl
/-- Matched bounded continuous signals `u₁, u₂ : ℝ≥0 →ᵇ U` satisfying `u₁ t = u₂ 0` concatenate
to a bounded continuous signal in `ℝ≥0 →ᵇ U` of norm at most `max ‖u₁‖ ‖u₂‖`. -/
theorem exists_bcf_concatInput_of_eq {U : Type*} [NormedAddCommGroup U] (t : ℝ≥0)
    (u₁ u₂ : ℝ≥0 →ᵇ U) (hmatch : u₁ t = u₂ 0) :
    ∃ u' : ℝ≥0 →ᵇ U, ⇑u' = concatInput t u₁ u₂ ∧ ‖u'‖ ≤ max ‖u₁‖ ‖u₂‖ := by
  have hsub_cont : Continuous fun τ : ℝ≥0 ↦ u₂ (τ - t) :=
    u₂.continuous.comp ((continuous_real_toNNReal.comp
      (NNReal.continuous_coe.sub continuous_const)).congr fun _ ↦ NNReal.sub_def.symm)
  have hcont : Continuous (concatInput t u₁ u₂) := by
    rw [continuous_iff_continuousAt]; intro s
    rcases lt_trichotomy s t with hst | rfl | hts
    · refine u₁.continuous.continuousAt.congr ?_
      filter_upwards [Iio_mem_nhds hst] with τ (hτ : τ < t)
      exact (concatInput_of_le hτ.le u₁ u₂).symm
    · rw [ContinuousAt, concatInput_of_le (le_refl s) u₁ u₂, ← nhdsWithin_univ,
        ← Iic_union_Ici (a := s), nhdsWithin_union, tendsto_sup]
      refine ⟨(u₁.continuous.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≤ s)
        exact (concatInput_of_le hτ u₁ u₂).symm
      · rw [hmatch, show (0 : ℝ≥0) = s - s by simp]
        refine (hsub_cont.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : s ≤ τ)
        rcases hτ.eq_or_lt with rfl | hlt; · simp [hmatch]
        exact (concatInput_of_gt hlt u₁ u₂).symm
    · refine hsub_cont.continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hts] with τ (hτ : t < τ); exact (concatInput_of_gt hτ u₁ u₂).symm
  have hbdd : ∀ τ : ℝ≥0, ‖concatInput t u₁ u₂ τ‖ ≤ max ‖u₁‖ ‖u₂‖ := fun τ ↦ by
    rw [concatInput_def]; dsimp only; split_ifs
    · exact (u₁.norm_coe_le_norm τ).trans (le_max_left _ _)
    · exact (u₂.norm_coe_le_norm (τ - t)).trans (le_max_right _ _)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (concatInput t u₁ u₂) hcont
    (max ‖u₁‖ ‖u₂‖) hbdd, rfl, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hcont
      ((norm_nonneg u₁).trans (le_max_left _ _)) hbdd⟩

/-- Over any nontrivial normed group `U`, `ℝ≥0 →ᵇ U` fails `IsConcatClosedInputSpace` due to jump
discontinuities when `u₁ t ≠ u₂ 0`. -/
theorem not_isConcatClosedInputSpace_bcf {U : Type*} [NormedAddCommGroup U] [Nontrivial U] :
    ¬ IsConcatClosedInputSpace U (ℝ≥0 →ᵇ U) := by
  intro hconcat; obtain ⟨v, hv⟩ := exists_ne (0 : U)
  obtain ⟨u', hu'⟩ := hconcat zero_lt_one (BoundedContinuousFunction.const ℝ≥0 (0 : U))
    (BoundedContinuousFunction.const ℝ≥0 v)
  have hu'1 : u' 1 = 0 := by simpa [concatInput_of_le (le_refl (1 : ℝ≥0))] using congr_fun hu' 1
  let seq : ℕ → ℝ≥0 := fun n ↦ 1 + 1 / ((n : ℝ≥0) + 1)
  have hseq_gt : ∀ n : ℕ, (1 : ℝ≥0) < seq n := fun _ ↦ lt_add_of_pos_right 1 (by positivity)
  have hseq_val : ∀ n : ℕ, u' (seq n) = v := fun n ↦ by
    simpa [concatInput_of_gt (hseq_gt n)] using congr_fun hu' (seq n)
  have hseq_tend : Tendsto seq atTop (𝓝 (1 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h0; exact h0.congr fun n ↦ by simp [seq, one_div]
  have htend1 : Tendsto (u' ∘ seq) atTop (𝓝 (0 : U)) :=
    hu'1 ▸ u'.continuous.continuousAt.tendsto.comp hseq_tend
  have htend2 : Tendsto (u' ∘ seq) atTop (𝓝 v) := by simp [Function.comp_def, hseq_val]
  exact hv (tendsto_nhds_unique htend2 htend1)
/-- The bounded-signal space `ℓ^∞(ℝ≥0, U)` is closed under unrestricted `concatInput t u₁ u₂`. -/
theorem memℓp_infty_concatInput {U : Type*} [NormedAddCommGroup U] (t : ℝ≥0)
    (u₁ u₂ : lp (fun _ : ℝ≥0 ↦ U) ∞) : Memℓp (concatInput t u₁ u₂) ∞ := by
  obtain ⟨A, hA⟩ := memℓp_infty_iff.mp (lp.memℓp u₁)
  obtain ⟨B, hB⟩ := memℓp_infty_iff.mp (lp.memℓp u₂)
  refine memℓp_infty ⟨max A B, ?_⟩; rintro _ ⟨τ, rfl⟩; rw [concatInput_def]; dsimp only; split_ifs
  · exact (hA ⟨τ, rfl⟩).trans (le_max_left A B)
  · exact (hB ⟨τ - t, rfl⟩).trans (le_max_right A B)

section ControlFlowDefs
variable (X U Uc : Type*) [NormedAddCommGroup X] [NormedAddCommGroup U] [NormedAddCommGroup Uc]
  [FunLike Uc ℝ≥0 U] [IsShiftInvariantInputSpace U Uc]
/-- Partial transition semiflow `(X, Uc, φ)` on `dom ⊆ ℝ≥0 × X × Uc` satisfying identity,
causality, trajectory continuity, and the time-shift cocycle property. -/
structure PartialControlFlow where
  /-- Domain `D_φ ⊆ ℝ≥0 × X × Uc` on which the transition map is defined. -/
  dom : Set (ℝ≥0 × X × Uc)
  /-- Transition map `φ(t, x, u)`. -/
  phi : ℝ≥0 → X → Uc → X
  /-- Every `(x, u)` belongs to `dom` at `t = 0`. -/
  zero_mem_dom : ∀ (x : X) (u : Uc), ((0 : ℝ≥0), x, u) ∈ dom
  /-- Identity `φ(0, x, u) = x`. -/
  phi_zero : ∀ (x : X) (u : Uc), phi 0 x u = x
  /-- Causality on `dom`. -/
  causality : ∀ {t : ℝ≥0} {x : X} {u₁ u₂ : Uc},
    (t, x, u₁) ∈ dom → (∀ τ ≤ t, u₁ τ = u₂ τ) → (t, x, u₂) ∈ dom ∧ phi t x u₁ = phi t x u₂
  /-- Trajectory continuity on `{t | (t, x, u) ∈ dom}`. -/
  continuousOn_phi : ∀ (x : X) (u : Uc),
    ContinuousOn (fun t : ℝ≥0 ↦ phi t x u) {t : ℝ≥0 | (t, x, u) ∈ dom}
  /-- Cocycle property on `dom`. -/
  cocycle : ∀ {t h : ℝ≥0} {x : X} {u : Uc}, (t, x, u) ∈ dom → (t + h, x, u) ∈ dom →
    (h, phi t x u, shiftInput t u) ∈ dom ∧ phi h (phi t x u) (shiftInput t u) = phi (t + h) x u

/-- Forward-complete control flow `(X, Uc, φ)` with transition map `φ : ℝ≥0 → X → Uc → X`
satisfying identity, causality, trajectory continuity, and the time-shift cocycle property. -/
@[ext] structure ControlFlow where
  /-- State transition map `φ(t, x, u)`. -/
  phi : ℝ≥0 → X → Uc → X
  /-- Identity `φ(0, x, u) = x`. -/
  phi_zero : ∀ (x : X) (u : Uc), phi 0 x u = x
  /-- Causality on `[0, t]`. -/
  causality : ∀ {t : ℝ≥0} {x : X} {u₁ u₂ : Uc}, (∀ τ ≤ t, u₁ τ = u₂ τ) → phi t x u₁ = phi t x u₂
  /-- Continuity of `t ↦ φ(t, x, u)` on `ℝ≥0`. -/
  continuous_phi : ∀ (x : X) (u : Uc), Continuous (fun t : ℝ≥0 ↦ phi t x u)
  /-- Cocycle `φ(h, φ(t, x, u), u(t + ·)) = φ(t + h, x, u)`. -/
  cocycle : ∀ (t h : ℝ≥0) (x : X) (u : Uc), phi h (phi t x u) (shiftInput t u) = phi (t + h) x u
end ControlFlowDefs

attribute [simp] ControlFlow.phi_zero

private lemma map_add_left_nhdsGT_zero (t : ℝ) :
    Filter.map (fun s : ℝ ↦ t + s) (𝓝[>] 0) = 𝓝[>] t := by
  have h := (Homeomorph.addLeft t).isEmbedding.map_nhdsWithin_eq (Ioi (0 : ℝ)) 0
  have himg : (fun s : ℝ ↦ t + s) '' Ioi 0 = Ioi t := by
    ext y; refine ⟨fun ⟨s, hs, hsy⟩ ↦ ?_, fun hy ↦ ⟨y - t, sub_pos.mpr hy, by ring⟩⟩
    have hs' : 0 < s := hs; change t < y; dsimp at hsy; linarith
  simp only [Homeomorph.coe_addLeft, himg, add_zero] at h
  exact h

/-- Right-increment formula `D^+ Ψ(t) = limsup_{s → 0^+} (Ψ(t + s) - Ψ(t)) / s`. -/
theorem upperRightDini_eq_limsup_add_pos (Ψ : ℝ → ℝ) (t : ℝ) :
    Real.upperRightDini Ψ t =
      Filter.limsup (fun s : ℝ ↦ (((Ψ (t + s) - Ψ t) / s : ℝ) : EReal)) (𝓝[>] 0) := by
  rw [Real.upperRightDini_def, ← map_add_left_nhdsGT_zero t]
  change Filter.limsSup (Filter.map (fun y ↦ ((slope Ψ t y : ℝ) : EReal))
    (Filter.map (fun s : ℝ ↦ t + s) (𝓝[>] 0))) = _
  rw [Filter.map_map]
  exact Filter.limsup_congr (Eventually.of_forall fun s ↦ by simp [slope_def_field])

section ControlFlowAPI
variable {X U Uc : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U] [NormedAddCommGroup Uc]
  [FunLike Uc ℝ≥0 U] [IsShiftInvariantInputSpace U Uc]

/-- Forward-completeness: every `(t, x, u) ∈ ℝ≥0 × X × Uc` belongs to `sys.dom`. -/
def PartialControlFlow.IsForwardComplete (sys : PartialControlFlow X U Uc) : Prop :=
  ∀ (t : ℝ≥0) (x : X) (u : Uc), (t, x, u) ∈ sys.dom
/-- Definitional expansion of `PartialControlFlow.IsForwardComplete`. -/
theorem PartialControlFlow.isForwardComplete_def (sys : PartialControlFlow X U Uc) :
    sys.IsForwardComplete = ∀ (t : ℝ≥0) (x : X) (u : Uc), (t, x, u) ∈ sys.dom := by rfl
/-- `sys.IsForwardComplete` holds if and only if `sys.dom = Set.univ`. -/
@[simp, grind =]
theorem PartialControlFlow.isForwardComplete_iff_dom_eq_univ {sys : PartialControlFlow X U Uc} :
    sys.IsForwardComplete ↔ sys.dom = univ :=
  ⟨fun h ↦ eq_univ_of_forall fun ⟨t, x, u⟩ ↦ h t x u, fun h t x u ↦ by rw [h]; trivial⟩
/-- View a forward-complete `ControlFlow` as a `PartialControlFlow` with `dom = Set.univ`. -/
def ControlFlow.toPartialControlFlow (sys : ControlFlow X U Uc) : PartialControlFlow X U Uc where
  dom := univ
  phi := sys.phi
  zero_mem_dom _ _ := trivial
  phi_zero := sys.phi_zero
  causality _ h := ⟨trivial, sys.causality h⟩
  continuousOn_phi x u := (sys.continuous_phi x u).continuousOn
  cocycle _ _ := ⟨trivial, sys.cocycle _ _ _ _⟩
/-- Every `ControlFlow` viewed as a `PartialControlFlow` is forward-complete. -/
theorem ControlFlow.isForwardComplete_toPartialControlFlow (sys : ControlFlow X U Uc) :
    sys.toPartialControlFlow.IsForwardComplete := fun _ _ _ ↦ trivial
/-- Promote a forward-complete `PartialControlFlow` to a `ControlFlow`. -/
def PartialControlFlow.toControlFlow (sys : PartialControlFlow X U Uc)
    (hfc : sys.IsForwardComplete) : ControlFlow X U Uc where
  phi := sys.phi
  phi_zero := sys.phi_zero
  causality {t x _ _} h := (sys.causality (hfc t x _) h).2
  continuous_phi x u := by
    have hset : {t : ℝ≥0 | (t, x, u) ∈ sys.dom} = univ := eq_univ_of_forall fun t ↦ hfc t x u
    exact continuousOn_univ.mp (hset ▸ sys.continuousOn_phi x u)
  cocycle t h x u := (sys.cocycle (hfc t x u) (hfc (t + h) x u)).2
/-- Round-trip identity `sys.toPartialControlFlow.toControlFlow _ = sys`. -/
@[simp] theorem ControlFlow.toControlFlow_toPartialControlFlow (sys : ControlFlow X U Uc) :
    sys.toPartialControlFlow.toControlFlow sys.isForwardComplete_toPartialControlFlow = sys := by
  ext; rfl

/-- Zero is the unique equilibrium point of `sys` under zero input. -/
def ControlFlow.HasUniqueZeroEquilibrium (sys : ControlFlow X U Uc) : Prop :=
  (∀ t : ℝ≥0, sys.phi t 0 0 = 0) ∧ ∀ x : X, (∀ t : ℝ≥0, sys.phi t x 0 = x) → x = 0
/-- Definitional expansion of `ControlFlow.HasUniqueZeroEquilibrium`. -/
theorem ControlFlow.hasUniqueZeroEquilibrium_def (sys : ControlFlow X U Uc) :
    sys.HasUniqueZeroEquilibrium =
      ((∀ t : ℝ≥0, sys.phi t 0 0 = 0) ∧ ∀ x : X, (∀ t : ℝ≥0, sys.phi t x 0 = x) → x = 0) := by rfl
/-- Unfolding equivalence for `ControlFlow.HasUniqueZeroEquilibrium`. -/
@[simp, grind =] theorem ControlFlow.hasUniqueZeroEquilibrium_iff {sys : ControlFlow X U Uc} :
    sys.HasUniqueZeroEquilibrium ↔
      (∀ t : ℝ≥0, sys.phi t 0 0 = 0) ∧ ∀ x : X, (∀ t : ℝ≥0, sys.phi t x 0 = x) → x = 0 := by rfl

/-- Finite-time input-to-state stability (FTISS): `‖φ(t, x, u)‖ ≤ β(‖x‖, t) + γ(‖u‖)` for some
`β` in class `𝒢𝒦ℒ` and `γ` in class `𝒦`. -/
def ControlFlow.IsFTISS (sys : ControlFlow X U Uc) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, IsClassGKL β ∧ ∃ γ : ℝ → ℝ, ODE.IsClassK γ ∧
    ∀ (t : ℝ≥0) (x : X) (u : Uc), ‖sys.phi t x u‖ ≤ β ‖x‖ (t : ℝ) + γ ‖u‖
/-- Definitional expansion of `ControlFlow.IsFTISS`. -/
theorem ControlFlow.isFTISS_def (sys : ControlFlow X U Uc) :
    sys.IsFTISS = (∃ β : ℝ → ℝ → ℝ, IsClassGKL β ∧ ∃ γ : ℝ → ℝ, ODE.IsClassK γ ∧
      ∀ (t : ℝ≥0) (x : X) (u : Uc), ‖sys.phi t x u‖ ≤ β ‖x‖ (t : ℝ) + γ ‖u‖) := by rfl
/-- Unfolding equivalence for `ControlFlow.IsFTISS`. -/
@[simp, grind =] theorem ControlFlow.isFTISS_iff {sys : ControlFlow X U Uc} :
    sys.IsFTISS ↔ ∃ β : ℝ → ℝ → ℝ, IsClassGKL β ∧ ∃ γ : ℝ → ℝ, ODE.IsClassK γ ∧
      ∀ (t : ℝ≥0) (x : X) (u : Uc), ‖sys.phi t x u‖ ≤ β ‖x‖ (t : ℝ) + γ ‖u‖ := by rfl

/-! ### 3. Dini Lie Derivatives and FTISS Lyapunov Functionals -/

/-- Upper right Dini Lie derivative `V̇_u(x) = D^+ V(φ(·, x, u))|_{t = 0}` valued in `EReal`. -/
noncomputable def lieDerivDini (sys : ControlFlow X U Uc) (V : X → ℝ) (u : Uc) (x : X) : EReal :=
  Real.upperRightDini (fun t : ℝ ↦ V (sys.phi t.toNNReal x u)) 0
/-- Definitional expansion of `lieDerivDini`. -/
theorem lieDerivDini_def (sys : ControlFlow X U Uc) (V : X → ℝ) (u : Uc) (x : X) :
    lieDerivDini sys V u x = Real.upperRightDini (fun t : ℝ ↦ V (sys.phi t.toNNReal x u)) 0 := by
  rfl
/-- Difference-quotient formula `limsup_{s → 0^+} (V (φ(s, x, u)) - V x) / s`. -/
theorem lieDerivDini_eq_limsup (sys : ControlFlow X U Uc) (V : X → ℝ) (u : Uc) (x : X) :
    lieDerivDini sys V u x =
      Filter.limsup (fun s : ℝ ↦ (((V (sys.phi s.toNNReal x u) - V x) / s : ℝ) : EReal))
        (𝓝[>] 0) := by
  rw [lieDerivDini_def, upperRightDini_eq_limsup_add_pos]; simp
/-- Along a trajectory from `x₀`, `D^+ (s ↦ V(φ(s, x₀, u)))(t)` at `t ≥ 0` equals the Lie
derivative at `φ(t, x₀, u)` under `shiftInput t.toNNReal u`. -/
theorem upperRightDini_traj_eq_lieDerivDini (sys : ControlFlow X U Uc) (V : X → ℝ)
    (x₀ : X) (u : Uc) {t : ℝ} (ht : 0 ≤ t) :
    Real.upperRightDini (fun s : ℝ ↦ V (sys.phi s.toNNReal x₀ u)) t =
      lieDerivDini sys V (shiftInput t.toNNReal u) (sys.phi t.toNNReal x₀ u) := by
  rw [upperRightDini_eq_limsup_add_pos, lieDerivDini_eq_limsup]
  refine Filter.limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Real.toNNReal_add ht hs.le, ← sys.cocycle t.toNNReal s.toNNReal x₀ u]

/-- Quantitative FTISS Lyapunov functional predicate with explicit `(M, σ₀, α₁, α₂, χ)`. -/
def IsFTISSLyapunovFunctionalWith (sys : ControlFlow X U Uc) (V : X → ℝ)
    (M σ₀ : ℝ) (α₁ α₂ χ : ℝ → ℝ) : Prop :=
  Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧ 0 < M ∧ σ₀ ∈ Ioo (0 : ℝ) 1 ∧
    ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK χ ∧
    (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
    ∀ (x : X) (u : Uc), χ ‖u‖ ≤ ‖x‖ → lieDerivDini sys V u x ≤ ((-M * V x ^ σ₀ : ℝ) : EReal)
/-- Definitional expansion of `IsFTISSLyapunovFunctionalWith`. -/
theorem isFTISSLyapunovFunctionalWith_def (sys : ControlFlow X U Uc) (V : X → ℝ)
    (M σ₀ : ℝ) (α₁ α₂ χ : ℝ → ℝ) : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ =
      (Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧ 0 < M ∧ σ₀ ∈ Ioo (0 : ℝ) 1 ∧
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK χ ∧
        (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧ ∀ (x : X) (u : Uc), χ ‖u‖ ≤ ‖x‖ →
          lieDerivDini sys V u x ≤ ((-M * V x ^ σ₀ : ℝ) : EReal)) := by rfl
/-- Unfolding equivalence for `IsFTISSLyapunovFunctionalWith`. -/
@[simp, grind =] theorem isFTISSLyapunovFunctionalWith_iff {sys : ControlFlow X U Uc} {V : X → ℝ}
    {M σ₀ : ℝ} {α₁ α₂ χ : ℝ → ℝ} : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ ↔
      Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧ 0 < M ∧ σ₀ ∈ Ioo (0 : ℝ) 1 ∧
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK χ ∧
        (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧ ∀ (x : X) (u : Uc), χ ‖u‖ ≤ ‖x‖ →
          lieDerivDini sys V u x ≤ ((-M * V x ^ σ₀ : ℝ) : EReal) := by rfl

/-- FTISS Lyapunov functional (FTISS-LF) predicate on `V : X → ℝ`. -/
def IsFTISSLyapunovFunctional (sys : ControlFlow X U Uc) (V : X → ℝ) : Prop :=
  Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧ ∃ M > 0, ∃ σ₀ ∈ Ioo (0 : ℝ) 1, ∃ α₁ α₂ χ : ℝ → ℝ,
    ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK χ ∧
      (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
      ∀ (x : X) (u : Uc), χ ‖u‖ ≤ ‖x‖ → lieDerivDini sys V u x ≤ ((-M * V x ^ σ₀ : ℝ) : EReal)
/-- Definitional expansion of `IsFTISSLyapunovFunctional`. -/
theorem isFTISSLyapunovFunctional_def (sys : ControlFlow X U Uc) (V : X → ℝ) :
    IsFTISSLyapunovFunctional sys V = (Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧
      ∃ M > 0, ∃ σ₀ ∈ Ioo (0 : ℝ) 1, ∃ α₁ α₂ χ : ℝ → ℝ,
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK χ ∧
          (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧ ∀ (x : X) (u : Uc), χ ‖u‖ ≤ ‖x‖ →
            lieDerivDini sys V u x ≤ ((-M * V x ^ σ₀ : ℝ) : EReal)) := by rfl
/-- Unfolding equivalence for `IsFTISSLyapunovFunctional`. -/
@[simp, grind =] theorem isFTISSLyapunovFunctional_iff {sys : ControlFlow X U Uc} {V : X → ℝ} :
    IsFTISSLyapunovFunctional sys V ↔ Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧
      ∃ M > 0, ∃ σ₀ ∈ Ioo (0 : ℝ) 1, ∃ α₁ α₂ χ : ℝ → ℝ,
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK χ ∧
          (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧ ∀ (x : X) (u : Uc), χ ‖u‖ ≤ ‖x‖ →
            lieDerivDini sys V u x ≤ ((-M * V x ^ σ₀ : ℝ) : EReal) := by rfl
/-- Project `IsFTISSLyapunovFunctionalWith` to `IsFTISSLyapunovFunctional`. -/
theorem IsFTISSLyapunovFunctionalWith.isFTISSLyapunovFunctional
    {sys : ControlFlow X U Uc} {V : X → ℝ} {M σ₀ : ℝ} {α₁ α₂ χ : ℝ → ℝ}
    (h : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ) : IsFTISSLyapunovFunctional sys V := by
  obtain ⟨hcont, hnn, hM, hσ₀, hα₁, hα₂, hχ, hsandwich, hdiss⟩ := h
  exact ⟨hcont, hnn, M, hM, σ₀, hσ₀, α₁, α₂, χ, hα₁, hα₂, hχ, hsandwich, hdiss⟩

/-! ### 4. Scalar Dini Power-Decay Comparison and the FTISS Lyapunov Theorem -/
private lemma ereal_le_coe_of_forall_pos_add {u : EReal} {L : ℝ}
    (h : ∀ ε > (0 : ℝ), u ≤ ((L + ε : ℝ) : EReal)) : u ≤ (L : EReal) := by
  rcases u with _ | _ | r; · exact bot_le
  · exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top (L + 1)))
  · exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))

/-- Post-composing a right-continuous positive function `f` with `v ↦ v ^ q` (`q > 0`) scales any
finite upper bound on `Real.upperRightDini f t` by `q * f t ^ (q - 1)`. -/
theorem upperRightDini_rpow_comp_le {f : ℝ → ℝ} {t q c : ℝ}
    (hcont : Tendsto f (𝓝[>] t) (𝓝 (f t))) (hpos : 0 < f t) (hq : 0 < q)
    (hdini : Real.upperRightDini f t ≤ (c : EReal)) :
    Real.upperRightDini (fun s ↦ f s ^ q) t ≤ ((q * f t ^ (q - 1) * c : ℝ) : EReal) := by
  let y₀ : ℝ := f t; let A : ℝ := q * y₀ ^ (q - 1)
  have hA : 0 < A := mul_pos hq (Real.rpow_pos_of_pos hpos (q - 1))
  have hderiv : HasDerivAt (fun v : ℝ ↦ v ^ q) A y₀ :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  let S : ℝ → ℝ := fun v ↦ if v = y₀ then A else slope (fun w : ℝ ↦ w ^ q) y₀ v
  have hS_tend : Tendsto S (𝓝 y₀) (𝓝 A) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hev := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) δ hδ
    rw [eventually_nhdsWithin_iff] at hev; refine hev.mono fun v hv ↦ ?_
    by_cases hvy : v = y₀; · simpa [S, hvy] using hδ
    simpa [S, hvy] using hv hvy
  have hS_sec : ∀ v : ℝ, v ^ q - y₀ ^ q = S v * (v - y₀) := fun v ↦ by
    by_cases hv : v = y₀; · simp [hv]
    simp only [S, hv, ↓reduceIte, slope_def_field]; field_simp [sub_ne_zero.mpr hv]
  have hslope_eq : ∀ s : ℝ, s ≠ t →
      slope (fun r ↦ f r ^ q) t s = S (f s) * slope f t s := fun s _ ↦ by
    simp only [slope_def_field]; rw [hS_sec (f s)]; ring
  refine ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_
  let c' : ℝ := c + ε / (2 * A)
  have hcc' : c < c' := lt_add_of_pos_right c (div_pos hε (mul_pos zero_lt_two hA))
  have hAc' : A * c' = A * c + ε / 2 := by dsimp [c']; field_simp [hA.ne']
  let η : ℝ := min A (ε / (2 * (|c'| + 1)))
  have hη_pos : 0 < η := lt_min hA (div_pos hε (mul_pos zero_lt_two (by positivity)))
  have hη_mul : η * |c'| ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * (|c'| + 1)) := min_le_right _ _
    have hpos_den : 0 < |c'| + 1 := by positivity
    calc η * |c'| ≤ η * (|c'| + 1) := by gcongr; linarith
      _ ≤ (ε / (2 * (|c'| + 1))) * (|c'| + 1) := by gcongr
      _ = ε / 2 := by field_simp [hpos_den.ne']
  have hev_dini : ∀ᶠ s in 𝓝[>] t, ((slope f t s : ℝ) : EReal) < (c' : EReal) :=
    Filter.eventually_lt_of_limsup_lt
      (hdini.trans_lt (EReal.coe_lt_coe_iff.mpr hcc')) (by isBoundedDefault)
  have hev_S : ∀ᶠ s in 𝓝[>] t, |S (f s) - A| < η :=
    (Metric.tendsto_nhds.mp (hS_tend.comp hcont) η hη_pos).mono fun s hs ↦ by
      simpa [Real.dist_eq, Function.comp_def] using hs
  rw [Real.upperRightDini_def]; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin, hev_dini, hev_S] with s (hst : t < s) hsl heS
  rw [hslope_eq s hst.ne']; refine EReal.coe_le_coe_iff.mpr ?_
  have hsl' : slope f t s ≤ c' := (EReal.coe_lt_coe_iff.mp hsl).le
  have hS_nn : 0 ≤ S (f s) := by linarith [(abs_lt.mp heS).1, min_le_left A (ε / (2 * (|c'| + 1)))]
  have hprod_nn : 0 ≤ S (f s) * (c' - slope f t s) := mul_nonneg hS_nn (sub_nonneg.mpr hsl')
  have habs_le : (S (f s) - A) * c' ≤ η * |c'| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right heS.le (abs_nonneg _)))
  linarith

/-- Sublevel-set barrier principle for upper right Dini derivatives on `[a, b]`. -/
theorem le_of_continuousOn_of_upperRightDini_nonpos_above {g : ℝ → ℝ} {a b C : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ C)
    (hd : ∀ t ∈ Ioo a b, C < g t → Real.upperRightDini g t ≤ 0) : ∀ t ∈ Icc a b, g t ≤ C := by
  intro t₁ ht₁; by_contra! hgt₁
  let S : Set ℝ := Icc a t₁ ∩ g ⁻¹' Iic C
  have haS : a ∈ S := ⟨left_mem_Icc.mpr ht₁.1, hga⟩
  have hbdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hclosed : IsClosed S :=
    (hg.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tStar : ℝ := sSup S
  have htStarS : tStar ∈ S := hclosed.csSup_mem ⟨a, haS⟩ hbdd
  have htStar_lt : tStar < t₁ :=
    lt_of_le_of_ne htStarS.1.2 fun heq ↦ not_lt_of_ge htStarS.2 (heq ▸ hgt₁)
  have habove : ∀ s ∈ Ioo tStar t₁, C < g s := fun s hs ↦ by
    by_contra! hle
    exact not_le_of_gt hs.1 (le_csSup hbdd ⟨⟨htStarS.1.1.trans hs.1.le, hs.2.le⟩, hle⟩)
  let E : Set ℝ := {tStar, t₁}
  have hE : E.Countable := ((Set.finite_singleton t₁).insert tStar).countable
  have hanti : AntitoneOn g (Icc tStar t₁) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc tStar t₁)
      (hg.mono (Icc_subset_Icc htStarS.1.1 ht₁.2)) hE fun s ⟨hsIcc, hsE⟩ ↦ ?_
    have hsIoo : s ∈ Ioo tStar t₁ :=
      ⟨lt_of_le_of_ne hsIcc.1 (fun h ↦ hsE (by simp [E, h.symm])),
       lt_of_le_of_ne hsIcc.2 (fun h ↦ hsE (by simp [E, h]))⟩
    exact (Real.lowerRightDini_le_upperRightDini g s).trans
      (hd s ⟨htStarS.1.1.trans_lt hsIoo.1, hsIoo.2.trans_le ht₁.2⟩ (habove s hsIoo))
  exact not_lt_of_ge
    ((hanti (left_mem_Icc.mpr htStar_lt.le) (right_mem_Icc.mpr htStar_lt.le) htStar_lt.le).trans
      htStarS.2) hgt₁

/-- **Finite-Time Scalar Dini Power-Decay Comparison**: if `f : ℝ → ℝ` is continuous and
nonnegative on `[0, T]` and satisfies `D^+ f(t) ≤ -M f(t) ^ σ₀` (`M > 0`, `σ₀ ∈ (0, 1)`) wherever
`0 < f t` on `(0, T)`, then `f t ≤ ftissDecayAux M σ₀ (f 0) t` on `[0, T]`. -/
theorem le_ftissDecayAux_of_upperRightDini_le {f : ℝ → ℝ} {T M σ₀ : ℝ}
    (hM : 0 < M) (hσ₀ : σ₀ ∈ Ioo (0 : ℝ) 1)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hdini : ∀ t ∈ Ioo 0 T, 0 < f t →
      Real.upperRightDini f t ≤ ((-M * f t ^ σ₀ : ℝ) : EReal)) :
    ∀ t ∈ Icc 0 T, f t ≤ ftissDecayAux M σ₀ (f 0) t := by
  intro t₁ ht₁
  have hf0 : 0 ≤ f 0 := hf_nonneg 0 ⟨le_refl 0, ht₁.1.trans ht₁.2⟩
  rcases ht₁.1.eq_or_lt with rfl | ht₁_pos; · rw [ftissDecayAux_zero_right hM hσ₀ hf0]
  by_cases hzero : ∃ s ∈ Icc 0 t₁, f s ≤ 0
  · obtain ⟨s, hs, hfs⟩ := hzero
    have hft₁_nonpos : f t₁ ≤ 0 := by
      refine le_of_continuousOn_of_upperRightDini_nonpos_above
        (hf_cont.mono (Icc_subset_Icc hs.1 ht₁.2)) hfs (fun t ht hpos ↦ ?_) t₁ ⟨hs.2, le_refl t₁⟩
      have hneg : -M * f t ^ σ₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM.le) (Real.rpow_nonneg hpos.le _)
      exact (hdini t ⟨hs.1.trans_lt ht.1, ht.2.trans_le ht₁.2⟩ hpos).trans
        (EReal.coe_nonpos.mpr hneg)
    exact hft₁_nonpos.trans ((isClassGKL_ftissDecayAux hM hσ₀).nonneg hf0 ht₁.1)
  · push Not at hzero
    have hq : 0 < 1 - σ₀ := sub_pos.mpr hσ₀.2
    let H : ℝ → ℝ := fun s ↦ f s ^ (1 - σ₀) + (M * (1 - σ₀) * s + 0)
    have hH_cont : ContinuousOn H (Icc 0 t₁) :=
      ((Real.continuous_rpow_const hq.le).comp_continuousOn
        (hf_cont.mono (Icc_subset_Icc_right ht₁.2))).add
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    let E : Set ℝ := {0, t₁}
    have hE : E.Countable := ((Set.finite_singleton t₁).insert 0).countable
    have hanti : AntitoneOn H (Icc 0 t₁) := by
      refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 t₁) hH_cont hE
        fun s ⟨hsIcc, hsE⟩ ↦ ?_
      have hsIoo : s ∈ Ioo 0 t₁ :=
        ⟨lt_of_le_of_ne hsIcc.1 (fun h ↦ hsE (by simp [E, h.symm])),
         lt_of_le_of_ne hsIcc.2 (fun h ↦ hsE (by simp [E, h]))⟩
      have hs0T : s ∈ Ioo 0 T := ⟨hsIoo.1, hsIoo.2.trans_le ht₁.2⟩
      have hfs_pos : 0 < f s := hzero s hsIcc
      have hf_at : ContinuousAt f s := hf_cont.continuousAt (Icc_mem_nhds hs0T.1 hs0T.2)
      have hchain := upperRightDini_rpow_comp_le (hf_at.tendsto.mono_left nhdsWithin_le_nhds)
        hfs_pos hq (hdini s hs0T hfs_pos)
      have hprod : (1 - σ₀) * f s ^ (1 - σ₀ - 1) * (-M * f s ^ σ₀) = -(M * (1 - σ₀)) := by
        rw [show 1 - σ₀ - 1 = -σ₀ by ring]
        calc (1 - σ₀) * f s ^ (-σ₀) * (-M * f s ^ σ₀) =
            -(M * (1 - σ₀)) * (f s ^ (-σ₀) * f s ^ σ₀) := by ring
          _ = -(M * (1 - σ₀)) * f s ^ (-σ₀ + σ₀) := by rw [← Real.rpow_add hfs_pos]
          _ = -(M * (1 - σ₀)) := by simp
      rw [hprod] at hchain; refine (Real.lowerRightDini_le_upperRightDini H s).trans ?_
      dsimp [H]; rw [Real.upperRightDini_add_linear]
      calc Real.upperRightDini (fun r ↦ f r ^ (1 - σ₀)) s + ((M * (1 - σ₀) : ℝ) : EReal) ≤
          ((-(M * (1 - σ₀)) : ℝ) : EReal) + ((M * (1 - σ₀) : ℝ) : EReal) :=
            add_le_add_left hchain _
        _ = 0 := by rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
    have hleH : H t₁ ≤ H 0 :=
      hanti (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    dsimp [H] at hleH
    have hrpow_le : f t₁ ^ (1 - σ₀) ≤ max 0 (f 0 ^ (1 - σ₀) - M * (1 - σ₀) * t₁) :=
      (show f t₁ ^ (1 - σ₀) ≤ f 0 ^ (1 - σ₀) - M * (1 - σ₀) * t₁ by linarith).trans
        (le_max_right 0 _)
    have hft₁_nn : 0 ≤ f t₁ := hf_nonneg t₁ ht₁
    calc f t₁ = (f t₁ ^ (1 - σ₀)) ^ (1 / (1 - σ₀)) := by
          rw [← Real.rpow_mul hft₁_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
      _ ≤ (max 0 (f 0 ^ (1 - σ₀) - M * (1 - σ₀) * t₁)) ^ (1 / (1 - σ₀)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hft₁_nn _) hrpow_le (one_div_pos.mpr hq).le
      _ = ftissDecayAux M σ₀ (f 0) t₁ := (ftissDecayAux_eq_max_rpow hM hσ₀ (f 0) t₁).symm

private lemma upperRightDini_traj_le_of_gt_threshold
    {sys : ControlFlow X U Uc} {V : X → ℝ} {M σ₀ : ℝ} {α₁ α₂ χ : ℝ → ℝ}
    (hV : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ) (x₀ : X) (u : Uc) {s : ℝ} (hs : 0 ≤ s)
    (hgt : α₂ (χ ‖u‖) < V (sys.phi s.toNNReal x₀ u)) :
    Real.upperRightDini (fun r : ℝ ↦ V (sys.phi r.toNNReal x₀ u)) s ≤
      ((-M * V (sys.phi s.toNNReal x₀ u) ^ σ₀ : ℝ) : EReal) := by
  obtain ⟨-, -, -, -, -, hα₂, hχ, hsandwich, hdiss⟩ := hV
  let xs : X := sys.phi s.toNNReal x₀ u
  have hχ_lt : χ ‖u‖ < ‖xs‖ := hα₂.isClassK.lt_of_apply_lt (hχ.nonneg (norm_nonneg u))
    (norm_nonneg xs) (hgt.trans_le (hsandwich xs).2)
  have hshift_le : χ ‖shiftInput s.toNNReal u‖ ≤ ‖xs‖ :=
    (hχ.monotoneOn (norm_nonneg _) (norm_nonneg u) (norm_shiftInput_le s.toNNReal u)).trans
      hχ_lt.le
  rw [upperRightDini_traj_eq_lieDerivDini sys V x₀ u hs]
  exact hdiss xs (shiftInput s.toNNReal u) hshift_le
/-- Forward invariance of the Lyapunov sublevel set `Ω = {x | V x ≤ α₂ (χ ‖u‖)}`. -/
theorem invariant_sublevel_of_isFTISSLyapunovFunctionalWith
    {sys : ControlFlow X U Uc} {V : X → ℝ} {M σ₀ : ℝ} {α₁ α₂ χ : ℝ → ℝ}
    (hV : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ)
    {x₀ : X} {u : Uc} (hx₀ : V x₀ ≤ α₂ (χ ‖u‖)) (t : ℝ≥0) : V (sys.phi t x₀ u) ≤ α₂ (χ ‖u‖) := by
  let g : ℝ → ℝ := fun r ↦ V (sys.phi r.toNNReal x₀ u)
  have hg : Continuous g := hV.1.comp ((sys.continuous_phi x₀ u).comp continuous_real_toNNReal)
  have hle := le_of_continuousOn_of_upperRightDini_nonpos_above
    (hg.continuousOn (s := Icc 0 (t : ℝ))) (by simpa [g] using hx₀)
    (fun s hs hgt ↦ ?_) (t : ℝ) ⟨t.coe_nonneg, le_refl (t : ℝ)⟩
  · simpa [g] using hle
  · have hd := upperRightDini_traj_le_of_gt_threshold hV x₀ u hs.1.le hgt
    exact hd.trans (EReal.coe_nonpos.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hV.2.2.1.le)
        (Real.rpow_nonneg (hV.2.1 _) _)))
/-- Existence of an FTISS Lyapunov functional automatically implies `HasUniqueZeroEquilibrium`. -/
theorem hasUniqueZeroEquilibrium_of_isFTISSLyapunovFunctional
    {sys : ControlFlow X U Uc} {V : X → ℝ} (hV : IsFTISSLyapunovFunctional sys V) :
    sys.HasUniqueZeroEquilibrium := by
  obtain ⟨hcont, hnn, M, hM, σ₀, hσ₀, α₁, α₂, χ, hα₁, hα₂, hχ, hsandwich, hdiss⟩ := hV
  have hWith : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ :=
    ⟨hcont, hnn, hM, hσ₀, hα₁, hα₂, hχ, hsandwich, hdiss⟩
  refine ⟨fun t ↦ ?_, fun x hx ↦ ?_⟩
  · have h0 : V 0 ≤ α₂ (χ ‖(0 : Uc)‖) := by
      simpa [norm_zero, hχ.map_zero, hα₂.isClassK.map_zero] using (hsandwich 0).2
    have hVt := invariant_sublevel_of_isFTISSLyapunovFunctionalWith hWith h0 t
    rw [norm_zero, hχ.map_zero, hα₂.isClassK.map_zero] at hVt
    have hα₁_zero : α₁ ‖sys.phi t 0 0‖ = 0 :=
      le_antisymm ((hsandwich _).1.trans hVt) (hα₁.isClassK.nonneg (norm_nonneg _))
    exact norm_eq_zero.mp ((eq_zero_iff_of_isClassK hα₁.isClassK (norm_nonneg _)).mp hα₁_zero)
  · by_contra hx0
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hVx_pos : 0 < V x := (hα₁.isClassK.pos hnorm_pos).trans_le (hsandwich x).1
    have hχ0 : χ ‖(0 : Uc)‖ ≤ ‖x‖ := by rw [norm_zero, hχ.map_zero]; exact hnorm_pos.le
    have hlie0 : lieDerivDini sys V 0 x = 0 := by
      rw [lieDerivDini_def, show (fun t : ℝ ↦ V (sys.phi t.toNNReal x 0)) = fun _ ↦ V x from
        funext fun t ↦ by rw [hx], Real.upperRightDini_const]
    have hd := hdiss x 0 hχ0; rw [hlie0] at hd
    exact not_lt_of_ge hd (EReal.coe_neg'.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hM) (Real.rpow_pos_of_pos hVx_pos σ₀)))
/-- **Quantitative FTISS Bound**: if `V` satisfies
`IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ`, then
`‖φ(t, x₀, u)‖ ≤ α₁⁻¹ (ftissDecayAux M σ₀ (α₂ ‖x₀‖) t) + α₁⁻¹ (α₂ (χ ‖u‖))`. -/
theorem norm_phi_le_of_isFTISSLyapunovFunctionalWith
    {sys : ControlFlow X U Uc} {V : X → ℝ} {M σ₀ : ℝ} {α₁ α₂ χ : ℝ → ℝ}
    (hV : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ) (t : ℝ≥0) (x₀ : X) (u : Uc) :
    ‖sys.phi t x₀ u‖ ≤
      kInftyInv α₁ (ftissDecayAux M σ₀ (α₂ ‖x₀‖) (t : ℝ)) + kInftyInv α₁ (α₂ (χ ‖u‖)) := by
  have ⟨hcont, hnn, hM, hσ₀, hα₁, hα₂, hχ, hsandwich, _⟩ := hV
  let g : ℝ → ℝ := fun r ↦ V (sys.phi r.toNNReal x₀ u); let C : ℝ := α₂ (χ ‖u‖)
  have hC_nn : 0 ≤ C := hα₂.isClassK.nonneg (hχ.nonneg (norm_nonneg u))
  have hdec_nn : 0 ≤ ftissDecayAux M σ₀ (α₂ ‖x₀‖) (t : ℝ) :=
    (isClassGKL_ftissDecayAux hM hσ₀).nonneg (hα₂.isClassK.nonneg (norm_nonneg x₀)) t.coe_nonneg
  have hβ_nn : 0 ≤ kInftyInv α₁ (ftissDecayAux M σ₀ (α₂ ‖x₀‖) (t : ℝ)) :=
    kInftyInv_nonneg hα₁ hdec_nn
  have hρ_nn : 0 ≤ kInftyInv α₁ C := kInftyInv_nonneg hα₁ hC_nn
  have hg : Continuous g := hcont.comp ((sys.continuous_phi x₀ u).comp continuous_real_toNNReal)
  by_cases henter : ∃ s ∈ Icc (0 : ℝ) (t : ℝ), g s ≤ C
  · obtain ⟨s, hs, hgs⟩ := henter
    have hgt : g (t : ℝ) ≤ C := by
      refine le_of_continuousOn_of_upperRightDini_nonpos_above
        (hg.continuousOn (s := Icc s (t : ℝ))) hgs (fun r hr hgr ↦ ?_) (t : ℝ) ⟨hs.2, le_refl _⟩
      have hd := upperRightDini_traj_le_of_gt_threshold hV x₀ u (hs.1.trans hr.1.le) hgr
      exact hd.trans (EReal.coe_nonpos.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM.le) (Real.rpow_nonneg (hnn _) _)))
    have hVt : α₁ ‖sys.phi t x₀ u‖ ≤ C :=
      (hsandwich _).1.trans ((show g (t : ℝ) = V (sys.phi t x₀ u) by simp [g]) ▸ hgt)
    linarith [(le_kInftyInv_iff hα₁ (norm_nonneg _) hC_nn).mpr hVt]
  · push Not at henter
    have hdecay := le_ftissDecayAux_of_upperRightDini_le hM hσ₀
      (hg.continuousOn (s := Icc 0 (t : ℝ))) (fun r _ ↦ hnn _)
      (fun r hr _ ↦ upperRightDini_traj_le_of_gt_threshold hV x₀ u hr.1.le
        (henter r ⟨hr.1.le, hr.2.le⟩)) (t : ℝ) ⟨t.coe_nonneg, le_refl (t : ℝ)⟩
    have hmono := monotoneOn_ftissDecayAux_left hM hσ₀ (t : ℝ) (hnn x₀)
      (hα₂.isClassK.nonneg (norm_nonneg x₀)) (hsandwich x₀).2
    have hVt : α₁ ‖sys.phi t x₀ u‖ ≤ ftissDecayAux M σ₀ (α₂ ‖x₀‖) (t : ℝ) := by
      rw [show g 0 = V x₀ by simp [g], show g (t : ℝ) = V (sys.phi t x₀ u) by simp [g]] at hdecay
      exact (hsandwich _).1.trans (hdecay.trans hmono)
    linarith [(le_kInftyInv_iff hα₁ (norm_nonneg _) hdec_nn).mpr hVt]
/-- **Disturbance-Free Finite-Time Settling Bound**: under `‖u‖ = 0`, `φ(t, x₀, u) = 0` for all
`t : ℝ≥0` with `V x₀ ^ (1 - σ₀) / (M * (1 - σ₀)) ≤ (t : ℝ)`. -/
theorem phi_eq_zero_of_ge_settlingTime
    {sys : ControlFlow X U Uc} {V : X → ℝ} {M σ₀ : ℝ} {α₁ α₂ χ : ℝ → ℝ}
    (hV : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ) (x₀ : X) {u : Uc} (hu : ‖u‖ = 0)
    {t : ℝ≥0} (ht : ftissSettlingTime M σ₀ (V x₀) ≤ (t : ℝ)) : sys.phi t x₀ u = 0 := by
  obtain ⟨hcont, hnn, hM, hσ₀, hα₁, -, hχ, hsandwich, hdiss⟩ := hV
  let g : ℝ → ℝ := fun r ↦ V (sys.phi r.toNNReal x₀ u)
  have hg : Continuous g := hcont.comp ((sys.continuous_phi x₀ u).comp continuous_real_toNNReal)
  have hdecay := le_ftissDecayAux_of_upperRightDini_le hM hσ₀
    (hg.continuousOn (s := Icc 0 (t : ℝ))) (fun r _ ↦ hnn _)
    (fun r hr _ ↦ ?_) (t : ℝ) ⟨t.coe_nonneg, le_refl (t : ℝ)⟩
  · rw [show g 0 = V x₀ by simp [g], show g (t : ℝ) = V (sys.phi t x₀ u) by simp [g],
      ftissDecayAux_eq_zero_of_ge ht] at hdecay
    have hα₁_zero : α₁ ‖sys.phi t x₀ u‖ = 0 :=
      le_antisymm ((hsandwich _).1.trans hdecay) (hα₁.isClassK.nonneg (norm_nonneg _))
    exact norm_eq_zero.mp ((eq_zero_iff_of_isClassK hα₁.isClassK (norm_nonneg _)).mp hα₁_zero)
  · rw [upperRightDini_traj_eq_lieDerivDini sys V x₀ u hr.1.le]
    have hshift0 : ‖shiftInput r.toNNReal u‖ = 0 :=
      le_antisymm ((norm_shiftInput_le r.toNNReal u).trans hu.le) (norm_nonneg _)
    exact hdiss _ _ (by rw [hshift0, hχ.map_zero]; exact norm_nonneg _)
/-- **FTISS Lyapunov Theorem**: if a forward-complete control flow `sys` admits an FTISS Lyapunov
functional `V`, then `sys` is finite-time input-to-state stable (`sys.IsFTISS`). -/
theorem ControlFlow.isFTISS_of_isFTISSLyapunovFunctional
    {sys : ControlFlow X U Uc} {V : X → ℝ} (hV : IsFTISSLyapunovFunctional sys V) :
    sys.IsFTISS := by
  obtain ⟨hcont, hnn, M, hM, σ₀, hσ₀, α₁, α₂, χ, hα₁, hα₂, hχ, hsandwich, hdiss⟩ := hV
  have hWith : IsFTISSLyapunovFunctionalWith sys V M σ₀ α₁ α₂ χ :=
    ⟨hcont, hnn, hM, hσ₀, hα₁, hα₂, hχ, hsandwich, hdiss⟩
  exact ⟨fun s r ↦ kInftyInv α₁ (ftissDecayAux M σ₀ (α₂ s) r),
    (isClassGKL_ftissDecayAux hM hσ₀).comp_classK (isClassKInf_kInftyInv hα₁).isClassK
      hα₂.isClassK,
    kInftyInv α₁ ∘ α₂ ∘ χ, (isClassKInf_kInftyInv hα₁).isClassK.comp (hα₂.isClassK.comp hχ),
    fun t x u ↦ norm_phi_le_of_isFTISSLyapunovFunctionalWith hWith t x u⟩
end ControlFlowAPI

/-! ### 5. Non-Degenerate Sublinear ODE Benchmark on `ℝ` -/

private lemma max_zero_sub_sub_eq (a t h : ℝ) (hh : 0 ≤ h) :
    max 0 (max 0 (a - t) - h) = max 0 (a - (t + h)) := by
  rcases le_total 0 (a - (t + h)) with hge | hle
  · have hat : 0 ≤ a - t := by linarith
    rw [max_eq_right hat, max_eq_right (by linarith), max_eq_right hge]; ring
  · rw [max_eq_left hle]; rcases le_total 0 (a - t) with hat | hat
    · rw [max_eq_right hat, max_eq_left (by linarith)]
    · rw [max_eq_left hat, max_eq_left (by linarith)]

/-- Explicit forward-complete scalar control flow solving `ẋ = -2 sgn(x) √|x|` on `X = ℝ` with
bounded continuous input space `ℝ≥0 →ᵇ ℝ`. -/
noncomputable def sublinearODEFlow : ControlFlow ℝ ℝ (ℝ≥0 →ᵇ ℝ) where
  phi t x _ := if 0 ≤ x then (max 0 (Real.sqrt x - (t : ℝ))) ^ 2
    else -(max 0 (Real.sqrt (-x) - (t : ℝ))) ^ 2
  phi_zero x _ := by
    split_ifs with hx; · simp [Real.sq_sqrt hx]
    simp [Real.sq_sqrt (by linarith : 0 ≤ -x)]
  causality _ := rfl
  continuous_phi x _ := by
    by_cases hx : 0 ≤ x <;> simp only [hx, ↓reduceIte]
    · exact (continuous_const.max (continuous_const.sub NNReal.continuous_coe)).pow 2
    · exact ((continuous_const.max (continuous_const.sub NNReal.continuous_coe)).pow 2).neg
  cocycle t h x _ := by
    have hh : (0 : ℝ) ≤ (h : ℝ) := h.coe_nonneg
    by_cases hx : 0 ≤ x
    · simp only [hx, sq_nonneg _, ↓reduceIte, NNReal.coe_add]
      rw [Real.sqrt_sq (le_max_left 0 _), max_zero_sub_sub_eq _ _ _ hh]
    · simp only [hx, ↓reduceIte, NNReal.coe_add]
      rcases lt_or_ge 0 (Real.sqrt (-x) - (t : ℝ)) with hpos | hle
      · have hneg : ¬ (0 : ℝ) ≤ -(max 0 (Real.sqrt (-x) - (t : ℝ))) ^ 2 := by
          rw [max_eq_right hpos.le]; nlinarith [sq_pos_of_pos hpos]
        simp only [hneg, ↓reduceIte, neg_neg]
        rw [Real.sqrt_sq (le_max_left 0 _), max_zero_sub_sub_eq _ _ _ hh]
      · have h0 : -(max 0 (Real.sqrt (-x) - (t : ℝ))) ^ 2 = 0 := by rw [max_eq_left hle]; norm_num
        rw [h0, max_eq_left (by linarith : Real.sqrt (-x) - ((t : ℝ) + (h : ℝ)) ≤ 0)]
        simp only [le_refl (0 : ℝ), ↓reduceIte, Real.sqrt_zero, zero_sub]
        rw [max_eq_left (neg_nonpos.mpr hh)]; norm_num

/-- Absolute-value norm `|(sublinearODEFlow.phi t x u)| = (max 0 (√|x| - t)) ^ 2`. -/
theorem abs_sublinearODEFlow_phi (t : ℝ≥0) (x : ℝ) (u : ℝ≥0 →ᵇ ℝ) :
    |sublinearODEFlow.phi t x u| = (max 0 (Real.sqrt |x| - (t : ℝ))) ^ 2 := by
  dsimp [sublinearODEFlow]; split_ifs with hx
  · rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hx]
  · rw [abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_neg (by linarith : x < 0)]
/-- `V(x) = |x|` satisfies `IsFTISSLyapunovFunctionalWith` for `sublinearODEFlow` (`M = 2`,
`σ₀ = 1 / 2`). -/
theorem isFTISSLyapunovFunctionalWith_sublinearODEFlow :
    IsFTISSLyapunovFunctionalWith sublinearODEFlow (fun x : ℝ ↦ |x|) 2 (1 / 2) id id id := by
  refine ⟨continuous_abs, abs_nonneg, zero_lt_two, by norm_num, ODE.isClassKInf_id,
    ODE.isClassKInf_id, ODE.isClassK_id, fun x ↦ ⟨by simp, by simp⟩, fun x u _ ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [lieDerivDini_def]
    have h0 : (fun t : ℝ ↦ |sublinearODEFlow.phi t.toNNReal 0 u|) = fun _ ↦ 0 := by
      ext t; rw [abs_sublinearODEFlow_phi, abs_zero, Real.sqrt_zero, zero_sub,
        max_eq_left (neg_nonpos.mpr (NNReal.coe_nonneg t.toNNReal))]; norm_num
    rw [h0, Real.upperRightDini_const]; norm_num
  · have habs_pos : 0 < |x| := abs_pos.mpr hx
    have hsqrt_pos : 0 < Real.sqrt |x| := Real.sqrt_pos.mpr habs_pos
    let q : ℝ → ℝ := fun s ↦ (Real.sqrt |x| - s) ^ 2
    have hcongr : (fun s : ℝ ↦ |sublinearODEFlow.phi s.toNNReal x u|) =ᶠ[𝓝[>] 0] q := by
      filter_upwards [Ioo_mem_nhdsGT hsqrt_pos] with s hs
      rw [abs_sublinearODEFlow_phi, Real.coe_toNNReal s hs.1.le,
        max_eq_right (sub_nonneg.mpr hs.2.le)]
    rw [lieDerivDini_def, Real.upperRightDini_congr hcongr (by simp [q, Real.sq_sqrt habs_pos.le])]
    have hderiv : HasDerivAt q (-2 * Real.sqrt |x|) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt |x| - s) (0 - 1) 0 :=
        (hasDerivAt_const 0 (Real.sqrt |x|)).sub (hasDerivAt_id 0)
      convert h1.fun_pow 2 using 1; norm_num
    rw [(Real.hasDerivAt_iff_dini.mp hderiv).1, ← Real.sqrt_eq_rpow]
/-- Joint non-vacuity and settling-time sharpness witness on `sublinearODEFlow`. -/
theorem sublinearODEFlow_ftiss_and_sharp_settling :
    sublinearODEFlow.HasUniqueZeroEquilibrium ∧
      IsFTISSLyapunovFunctional sublinearODEFlow (fun x : ℝ ↦ |x|) ∧ sublinearODEFlow.IsFTISS ∧
      sublinearODEFlow.phi 1 4 0 = 1 ∧ ftissSettlingTime 2 (1 / 2) |(4 : ℝ)| = 2 ∧
      sublinearODEFlow.phi 2 4 0 = 0 := by
  have hLF := isFTISSLyapunovFunctionalWith_sublinearODEFlow.isFTISSLyapunovFunctional
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsettle : ftissSettlingTime 2 (1 / 2) |(4 : ℝ)| = 2 := by
    rw [ftissSettlingTime_def, abs_of_pos (by norm_num),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hsqrt4]; norm_num
  refine ⟨hasUniqueZeroEquilibrium_of_isFTISSLyapunovFunctional hLF, hLF,
    sublinearODEFlow.isFTISS_of_isFTISSLyapunovFunctional hLF, ?_, hsettle, ?_⟩
  · dsimp [sublinearODEFlow]; rw [ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim, hsqrt4]
    norm_num
  · exact phi_eq_zero_of_ge_settlingTime isFTISSLyapunovFunctionalWith_sublinearODEFlow 4 norm_zero
      (by rw [hsettle]; norm_num)
end Papers.arxiv_2408_10378
