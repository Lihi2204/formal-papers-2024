module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, "Stability and decay rate estimates for a nonlinear dispersed flow reactor
   model with boundary control", arXiv:2411.11550, https://arxiv.org/abs/2411.11550, DOI:
   https://doi.org/10.23919/ECC65951.2025.11187013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Semilinear.Basic
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Dispersed Flow Tubular Reactor (DFTR) Model and Abstract Operators

This file formalizes Section 3 of `preprint.tex`
(`arXiv:2411.11550`), setting up the spatial and Sobolev spaces, Danckwerts boundary traces,
linear advection-diffusion operator `𝒜` on `D_α(𝒜)`, steady-state problem `Eq. (3.2)`,
saturation and nonlinear reaction operator `r : X → X`, classical PDE predicates `Eq. (3.1)`
and `Eq. (3.3)`, and the change-of-variables and abstract-equation equivalences leading to
`Eq. (3.6)`:

* `dftrOpen`, `dftrL2`, `dftrH2`: open reactor domain `(0, l)`, state space `X = L²(0, l)`, and
  Sobolev space `H²(0, l) = W^{2,2}(0, l)`.
* `dftrVal0`, `dftrValL`, `dftrDeriv0`, `dftrDerivL`: continuous point-evaluation traces of
  `ξ ∈ H²(0, l)` and its weak derivative `ξ'` at the reactor endpoints `0` and `l`.
* `dftrH2Submodule`, `dftrZeroH2Submodule`, `dftrDomain`, `dftrZeroDomain`, `dftrOperator`:
  feedback domain `D_α(𝒜)` (`Eq. (3.5)`), zero-boundary subspace `D₀`, and unbounded linear
  operator `𝒜 ξ = D_ax ξ'' - v ξ'`.
* `IsSteadyState`: steady-state boundary value problem `Eq. (3.2)`.
* `sat`, `posRpow`, `dftrReactionFun`, `dftrReactionRawFun`, `dftrReaction`, `dftrReactionRaw`:
  saturation cutoff `Sat_M`, nonnegative power clamp, bounded dissipative reaction operator
  `r : L²(0, l) → L²(0, l)`, and literal unclamped operator `dftrReactionRaw` for `0 ≤ M ≤ Cbar`.
* `dftrFeedbackControl`, `IsOriginalDFTRSol`, `IsDFTRClassicalSol`: feedback law `Eq. (3.4)`,
  original concentration PDE `Eq. (3.1)`, shifted deviation PDE `Eq. (3.3)`, change of
  variables `originalDFTRSol_iff_dftrClassicalSol`, and abstract representation via `dftrOperator`
  and `dftrReaction`.

## Source correspondence

* `preprint.tex` (`arXiv:2411.11550`, Section 3: `Eq. (3.1)`,
  `Eq. (3.2)`, `Eq. (3.3)`, `Eq. (3.4)`, Remark 3.1, `Eq. (3.5)`,
  `Eq. (3.6)`).

## Formalization Notes

See `README.md#formalization-notes` for the nonnegative power domain of `r(ξ)` when
`M > inf \overline{C}_A` (`posRpow` vs raw real powers).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_11550

/-! ### Spatial spaces, traces, and linear DFTR operator -/

/-- The open spatial reactor domain `(0, l) ⊆ ℝ`. -/
@[nolint defsWithUnderscore, reducible, expose] def dftrOpen (l : ℝ) : Opens ℝ :=
  ⟨Set.Ioo 0 l, isOpen_Ioo⟩

/-- Coercion of `dftrOpen l` to a set is `Set.Ioo 0 l`. -/
theorem coe_dftrOpen (l : ℝ) : (dftrOpen l : Set ℝ) = Set.Ioo 0 l := by
  rw [dftrOpen]
  rfl

/-- State space `X = L²(0, l)` with its canonical Hilbert space structure. -/
@[nolint defsWithUnderscore]
abbrev dftrL2 (l : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (volume.restrict (dftrOpen l : Set ℝ))

/-- Second-order Sobolev space `H²(0, l) = W^{2,2}(0, l)`. -/
@[nolint defsWithUnderscore]
abbrev dftrH2 (l : ℝ) : Type :=
  TauCeti.Wkp volume (dftrOpen l) 2 2

/-- Continuous linear evaluation functional `ξ ↦ ξ(0)` on `H²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrVal0L {l : ℝ} (hl : 0 < l) : dftrH2 l →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr hl.le⟩ : Set.Icc 0 l)).comp
    ((TauCeti.W1p.intervalRepresentativeL (p := 2) hl).comp (TauCeti.Wkp.firstOrderL 1))

/-- Continuous linear evaluation functional `ξ ↦ ξ(l)` on `H²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrValLL {l : ℝ} (hl : 0 < l) : dftrH2 l →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨l, right_mem_Icc.mpr hl.le⟩ : Set.Icc 0 l)).comp
    ((TauCeti.W1p.intervalRepresentativeL (p := 2) hl).comp (TauCeti.Wkp.firstOrderL 1))

/-- Continuous linear evaluation functional `ξ ↦ ξ'(0)` on `H²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrDeriv0L {l : ℝ} (hl : 0 < l) : dftrH2 l →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr hl.le⟩ : Set.Icc 0 l)).comp
    (TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hl)

/-- Continuous linear evaluation functional `ξ ↦ ξ'(l)` on `H²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrDerivLL {l : ℝ} (hl : 0 < l) : dftrH2 l →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨l, right_mem_Icc.mpr hl.le⟩ : Set.Icc 0 l)).comp
    (TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hl)

/-- Pointwise trace `ξ(0)` of the continuous representative of `ξ ∈ H²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrVal0 {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) : ℝ :=
  dftrVal0L hl ξ

/-- Pointwise trace `ξ(l)` of the continuous representative of `ξ ∈ H²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrValL {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) : ℝ :=
  dftrValLL hl ξ

/-- Pointwise trace `ξ'(0)` of the `C¹` derivative representative of `ξ ∈ H²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrDeriv0 {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) : ℝ :=
  dftrDeriv0L hl ξ

/-- Pointwise trace `ξ'(l)` of the `C¹` derivative representative of `ξ ∈ H²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrDerivL {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) : ℝ :=
  dftrDerivLL hl ξ

/-- Application of `dftrVal0L` agrees with `dftrVal0`. -/
theorem dftrVal0L_apply {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    dftrVal0L hl ξ = dftrVal0 hl ξ := by
  rw [dftrVal0]

/-- Application of `dftrValLL` agrees with `dftrValL`. -/
theorem dftrValLL_apply {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    dftrValLL hl ξ = dftrValL hl ξ := by
  rw [dftrValL]

/-- Application of `dftrDeriv0L` agrees with `dftrDeriv0`. -/
theorem dftrDeriv0L_apply {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    dftrDeriv0L hl ξ = dftrDeriv0 hl ξ := by
  rw [dftrDeriv0]

/-- Application of `dftrDerivLL` agrees with `dftrDerivL`. -/
theorem dftrDerivLL_apply {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    dftrDerivLL hl ξ = dftrDerivL hl ξ := by
  rw [dftrDerivL]

/-- Evaluation of `dftrVal0` via `TauCeti.W1p.intervalRepresentativeL`. -/
theorem dftrVal0_eq {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    dftrVal0 hl ξ = TauCeti.W1p.intervalRepresentativeL hl (TauCeti.Wkp.firstOrder 1 ξ)
      ⟨0, left_mem_Icc.mpr hl.le⟩ := by
  rw [dftrVal0, dftrVal0L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply, TauCeti.Wkp.firstOrderL_apply]

/-- Evaluation of `dftrValL` via `TauCeti.W1p.intervalRepresentativeL`. -/
theorem dftrValL_eq {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    dftrValL hl ξ = TauCeti.W1p.intervalRepresentativeL hl (TauCeti.Wkp.firstOrder 1 ξ)
      ⟨l, right_mem_Icc.mpr hl.le⟩ := by
  rw [dftrValL, dftrValLL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply, TauCeti.Wkp.firstOrderL_apply]

/-- Evaluation of `dftrDeriv0` via `TauCeti.Wkp.derivIntervalRepresentativeL`. -/
theorem dftrDeriv0_eq {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    dftrDeriv0 hl ξ = TauCeti.Wkp.derivIntervalRepresentativeL hl ξ
      ⟨0, left_mem_Icc.mpr hl.le⟩ := (rfl)

/-- Evaluation of `dftrDerivL` via `TauCeti.Wkp.derivIntervalRepresentativeL`. -/
theorem dftrDerivL_eq {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    dftrDerivL hl ξ = TauCeti.Wkp.derivIntervalRepresentativeL hl ξ
      ⟨l, right_mem_Icc.mpr hl.le⟩ := (rfl)

/-- Subspace of `H²(0, l)` satisfying the Danckwerts feedback boundary conditions
`(1 - α) ξ(0) = (D_ax / v) ξ'(0)` and `ξ'(l) = 0`. -/
@[nolint defsWithUnderscore]
def dftrH2Submodule {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) : Submodule ℝ (dftrH2 l) :=
  LinearMap.ker (((1 - α) • dftrVal0L hl - (Dax / v) • dftrDeriv0L hl).toLinearMap) ⊓
    LinearMap.ker (dftrDerivLL hl).toLinearMap

/-- Membership characterization for `dftrH2Submodule`. -/
@[grind =]
theorem mem_dftrH2Submodule_iff {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) (ξ : dftrH2 l) :
    ξ ∈ dftrH2Submodule hl Dax v α ↔
      (1 - α) * dftrVal0 hl ξ = (Dax / v) * dftrDeriv0 hl ξ ∧ dftrDerivL hl ξ = 0 := by
  rw [dftrH2Submodule, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  change ((1 - α) • dftrVal0L hl - (Dax / v) • dftrDeriv0L hl) ξ = 0 ∧
    dftrDerivLL hl ξ = 0 ↔ _
  rw [sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    sub_eq_zero, dftrVal0L_apply, dftrDeriv0L_apply, dftrDerivLL_apply]

/-- Zero-boundary auxiliary subspace `D₀ = {ξ ∈ H²(0, l) : ξ(0) = ξ'(0) = ξ'(l) = 0}` used in
the density argument of Section 4.1. -/
@[nolint defsWithUnderscore]
def dftrZeroH2Submodule {l : ℝ} (hl : 0 < l) : Submodule ℝ (dftrH2 l) :=
  LinearMap.ker (dftrVal0L hl).toLinearMap ⊓
    LinearMap.ker (dftrDeriv0L hl).toLinearMap ⊓
    LinearMap.ker (dftrDerivLL hl).toLinearMap

/-- Membership characterization for `dftrZeroH2Submodule`. -/
@[grind =]
theorem mem_dftrZeroH2Submodule_iff {l : ℝ} (hl : 0 < l) (ξ : dftrH2 l) :
    ξ ∈ dftrZeroH2Submodule hl ↔
      dftrVal0 hl ξ = 0 ∧ dftrDeriv0 hl ξ = 0 ∧ dftrDerivL hl ξ = 0 := by
  rw [dftrZeroH2Submodule, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.mem_ker, LinearMap.mem_ker]
  change (dftrVal0L hl ξ = 0 ∧ dftrDeriv0L hl ξ = 0) ∧ dftrDerivLL hl ξ = 0 ↔ _
  rw [dftrVal0L_apply, dftrDeriv0L_apply, dftrDerivLL_apply, and_assoc]

/-- The zero-boundary subspace `D₀` is contained in `dftrH2Submodule hl Dax v α`. -/
theorem dftrZeroH2Submodule_le {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) :
    dftrZeroH2Submodule hl ≤ dftrH2Submodule hl Dax v α := by
  intro ξ hξ
  rw [mem_dftrZeroH2Submodule_iff] at hξ
  rw [mem_dftrH2Submodule_iff]
  simp [hξ.1, hξ.2.1, hξ.2.2]

/-- Domain `D_α(𝒜) ⊆ L²(0, l)` of the linear DFTR operator `Eq. (3.5)`. -/
@[nolint defsWithUnderscore]
def dftrDomain {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) : Submodule ℝ (dftrL2 l) :=
  (dftrH2Submodule hl Dax v α).map (TauCeti.Wkp.valueL 2).toLinearMap

/-- Image `D₀ ⊆ L²(0, l)` of `dftrZeroH2Submodule` inside `L²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrZeroDomain {l : ℝ} (hl : 0 < l) : Submodule ℝ (dftrL2 l) :=
  (dftrZeroH2Submodule hl).map (TauCeti.Wkp.valueL 2).toLinearMap

/-- `dftrZeroDomain` is contained in `dftrDomain`. -/
theorem dftrZeroDomain_le_dftrDomain {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) :
    dftrZeroDomain hl ≤ dftrDomain hl Dax v α :=
  Submodule.map_mono (dftrZeroH2Submodule_le hl Dax v α)

/-- Membership in `dftrDomain`: `x ∈ D_α(𝒜)` iff `x` is the `L²` value of an `H²(0, l)` function
satisfying `(1 - α) ξ(0) = (D_ax / v) ξ'(0)` and `ξ'(l) = 0`. -/
@[simp, grind =]
theorem mem_dftrDomain_iff {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) (x : dftrL2 l) :
    x ∈ dftrDomain hl Dax v α ↔
      ∃ ξ : dftrH2 l, ((1 - α) * dftrVal0 hl ξ = (Dax / v) * dftrDeriv0 hl ξ ∧
        dftrDerivL hl ξ = 0) ∧ TauCeti.Wkp.value 2 ξ = x := by
  rw [dftrDomain, Submodule.mem_map]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, (mem_dftrH2Submodule_iff hl Dax v α ξ).mp hξ, (TauCeti.Wkp.valueL_apply 2 ξ).symm⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, (mem_dftrH2Submodule_iff hl Dax v α ξ).mpr hξ, TauCeti.Wkp.valueL_apply 2 ξ⟩

/-- Membership in `dftrZeroDomain`. -/
@[simp, grind =]
theorem mem_dftrZeroDomain_iff {l : ℝ} (hl : 0 < l) (x : dftrL2 l) :
    x ∈ dftrZeroDomain hl ↔
      ∃ ξ : dftrH2 l, (dftrVal0 hl ξ = 0 ∧ dftrDeriv0 hl ξ = 0 ∧ dftrDerivL hl ξ = 0) ∧
        TauCeti.Wkp.value 2 ξ = x := by
  rw [dftrZeroDomain, Submodule.mem_map]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, (mem_dftrZeroH2Submodule_iff hl ξ).mp hξ, (TauCeti.Wkp.valueL_apply 2 ξ).symm⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, (mem_dftrZeroH2Submodule_iff hl ξ).mpr hξ, TauCeti.Wkp.valueL_apply 2 ξ⟩

/-- Continuous linear differential expression `ξ ↦ D_ax ξ'' - v ξ'` as a bounded linear map
`H²(0, l) →L[ℝ] L²(0, l)`. -/
@[nolint defsWithUnderscore]
def dftrDifferentialL (l Dax v : ℝ) : dftrH2 l →L[ℝ] dftrL2 l :=
  Dax • (TauCeti.W1p.gradientL.comp (TauCeti.Wkp.derivW1pL 0 l 2)) -
    v • (TauCeti.W1p.valueL.comp (TauCeti.Wkp.derivW1pL 0 l 2))

/-- Evaluation of `dftrDifferentialL l Dax v ξ`. -/
theorem dftrDifferentialL_apply (l Dax v : ℝ) (ξ : dftrH2 l) :
    dftrDifferentialL l Dax v ξ =
      Dax • TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 l 2 ξ) -
        v • TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 l 2 ξ) := by
  change (Dax • (TauCeti.W1p.gradientL.comp (TauCeti.Wkp.derivW1pL 0 l 2)) -
      v • (TauCeti.W1p.valueL.comp (TauCeti.Wkp.derivW1pL 0 l 2))) ξ = _
  rw [sub_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]

/-- Almost-everywhere pointwise formula for `dftrDifferentialL l Dax v ξ` in terms of weak
derivatives `W1p.gradient (Wkp.lowerOrder 1 ξ)` and `Wkp.iteratedGradient 1 ξ · 1`. -/
theorem dftrDifferentialL_ae_eq (l Dax v : ℝ) (ξ : dftrH2 l) :
    (dftrDifferentialL l Dax v ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      fun x ↦ Dax * TauCeti.Wkp.iteratedGradient 1 ξ x 1 -
        v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) x := by
  rw [dftrDifferentialL_apply]
  let g₂ := TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 l 2 ξ)
  let g₁ := TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 l 2 ξ)
  have hsub := Lp.coeFn_sub (Dax • g₂) (v • g₁)
  have hs₂ := Lp.coeFn_smul Dax g₂
  have hs₁ := Lp.coeFn_smul v g₁
  have hgrad₂ := TauCeti.Wkp.gradient_derivW1pL_ae ξ
  have hval₁ : g₁ = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) :=
    TauCeti.Wkp.value_derivW1pL ξ
  change (Dax • g₂ - v • g₁ : dftrL2 l) =ᵐ[volume.restrict (Set.Ioo 0 l)] _
  filter_upwards [hsub, hs₂, hs₁, hgrad₂] with x hxsub hxs2 hxs1 hg2
  rw [hxsub, Pi.sub_apply, hxs2, hxs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hg2, hval₁]

private noncomputable def dftrLift {l : ℝ} (hl : 0 < l) (Dax v α : ℝ)
    (x : dftrDomain hl Dax v α) : dftrH2 l :=
  (x.property).choose

private theorem dftrLift_spec {l : ℝ} (hl : 0 < l) (Dax v α : ℝ)
    (x : dftrDomain hl Dax v α) :
    dftrLift hl Dax v α x ∈ dftrH2Submodule hl Dax v α ∧
      TauCeti.Wkp.value 2 (dftrLift hl Dax v α x) = (x : dftrL2 l) :=
  ⟨x.property.choose_spec.1, (TauCeti.Wkp.valueL_apply 2 _).symm.trans x.property.choose_spec.2⟩

private theorem dftrLift_eq_of_value {l : ℝ} (hl : 0 < l) (Dax v α : ℝ)
    {x : dftrDomain hl Dax v α} {ξ : dftrH2 l} (hξ : TauCeti.Wkp.value 2 ξ = (x : dftrL2 l)) :
    dftrLift hl Dax v α x = ξ :=
  TauCeti.Wkp.ext 2 ((dftrLift_spec hl Dax v α x).2.trans hξ.symm)

/-- The unbounded linear DFTR operator `𝒜 : D_α(𝒜) → L²(0, l)` defined by
`𝒜 ξ = D_ax ξ'' - v ξ'` on `D_α(𝒜)` (`Eq. (3.5)`). -/
@[nolint defsWithUnderscore]
def dftrOperator {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) : dftrL2 l →ₗ.[ℝ] dftrL2 l where
  domain := dftrDomain hl Dax v α
  toFun :=
    { toFun := fun x ↦ dftrDifferentialL l Dax v (dftrLift hl Dax v α x)
      map_add' := fun x y ↦ by
        have hx := (dftrLift_spec hl Dax v α x).2
        have hy := (dftrLift_spec hl Dax v α y).2
        have hsum : TauCeti.Wkp.value 2 (dftrLift hl Dax v α x + dftrLift hl Dax v α y) =
            ((x + y : dftrDomain hl Dax v α) : dftrL2 l) := by
          rw [TauCeti.Wkp.value_add, hx, hy, Submodule.coe_add]
        rw [dftrLift_eq_of_value hl Dax v α hsum, map_add]
      map_smul' := fun c x ↦ by
        have hx := (dftrLift_spec hl Dax v α x).2
        have hsmul : TauCeti.Wkp.value 2 (c • dftrLift hl Dax v α x) =
            ((c • x : dftrDomain hl Dax v α) : dftrL2 l) := by
          rw [TauCeti.Wkp.value_smul, hx, Submodule.coe_smul]
        rw [dftrLift_eq_of_value hl Dax v α hsmul, map_smul, RingHom.id_apply] }

@[simp]
theorem dftrOperator_domain {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) :
    (dftrOperator hl Dax v α).domain = dftrDomain hl Dax v α := by
  rw [dftrOperator]

/-- Applying `dftrOperator` to `Wkp.value 2 ξ` for `ξ ∈ dftrH2Submodule` equals
`dftrDifferentialL l Dax v ξ`. -/
@[simp]
theorem dftrOperator_apply_value {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) {ξ : dftrH2 l}
    (hξ : ξ ∈ dftrH2Submodule hl Dax v α)
    (hx : TauCeti.Wkp.value 2 ξ ∈ (dftrOperator hl Dax v α).domain :=
      dftrOperator_domain hl Dax v α ▸
        (mem_dftrDomain_iff hl Dax v α _).mpr ⟨ξ, (mem_dftrH2Submodule_iff hl Dax v α ξ).mp hξ,
          rfl⟩) :
    dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hx⟩ = dftrDifferentialL l Dax v ξ := by
  change dftrDifferentialL l Dax v (dftrLift hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hx⟩) =
    dftrDifferentialL l Dax v ξ
  rw [dftrLift_eq_of_value hl Dax v α rfl]

/-- Almost-everywhere evaluation of `dftrOperator` on any `ξ ∈ dftrH2Submodule`. -/
theorem dftrOperator_apply_value_ae {l : ℝ} (hl : 0 < l) (Dax v α : ℝ) {ξ : dftrH2 l}
    (hξ : ξ ∈ dftrH2Submodule hl Dax v α)
    (hx : TauCeti.Wkp.value 2 ξ ∈ (dftrOperator hl Dax v α).domain :=
      dftrOperator_domain hl Dax v α ▸
        (mem_dftrDomain_iff hl Dax v α _).mpr ⟨ξ, (mem_dftrH2Submodule_iff hl Dax v α ξ).mp hξ,
          rfl⟩) :
    (dftrOperator hl Dax v α ⟨TauCeti.Wkp.value 2 ξ, hx⟩ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      fun x ↦ Dax * TauCeti.Wkp.iteratedGradient 1 ξ x 1 -
        v * TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) x := by
  rw [dftrOperator_apply_value hl Dax v α hξ hx]
  exact dftrDifferentialL_ae_eq l Dax v ξ

/-! ### Steady-state problem, saturation, and reaction operator -/

/-- The steady-state boundary value problem `Eq. (3.2)` for `\overline{C}_A ∈ C²[0, l]`:
`D_ax \overline{C}_A'' = v \overline{C}_A' + k \overline{C}_A^n` on `(0, l)`, nonnegativity
`\overline{C}_A ≥ 0` on `[0, l]`, and Danckwerts boundary conditions at `0` and `l`. -/
@[nolint defsWithUnderscore]
def IsSteadyState (l Dax v k n ubar : ℝ) (Cbar : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 Cbar (Set.Icc 0 l) ∧
    (∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x) ∧
    (∀ x ∈ Set.Ioo 0 l,
      Dax * iteratedDeriv 2 Cbar x = v * deriv Cbar x + k * (Cbar x) ^ n) ∧
    Cbar 0 = ubar + (Dax / v) * derivWithin Cbar (Set.Icc 0 l) 0 ∧
    derivWithin Cbar (Set.Icc 0 l) l = 0

/-- Logical unfolding of `IsSteadyState`. -/
@[simp, grind =]
theorem isSteadyState_iff (l Dax v k n ubar : ℝ) (Cbar : ℝ → ℝ) :
    IsSteadyState l Dax v k n ubar Cbar ↔
      ContDiffOn ℝ 2 Cbar (Set.Icc 0 l) ∧
        (∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x) ∧
        (∀ x ∈ Set.Ioo 0 l,
          Dax * iteratedDeriv 2 Cbar x = v * deriv Cbar x + k * (Cbar x) ^ n) ∧
        Cbar 0 = ubar + (Dax / v) * derivWithin Cbar (Set.Icc 0 l) 0 ∧
        derivWithin Cbar (Set.Icc 0 l) l = 0 :=
  Iff.rfl

/-- A steady-state solution is continuous on `[0, l]`. -/
theorem IsSteadyState.continuousOn {l Dax v k n ubar : ℝ} {Cbar : ℝ → ℝ}
    (hss : IsSteadyState l Dax v k n ubar Cbar) : ContinuousOn Cbar (Set.Icc 0 l) :=
  hss.1.continuousOn

/-- A steady-state solution is nonnegative on `[0, l]`. -/
theorem IsSteadyState.nonneg {l Dax v k n ubar : ℝ} {Cbar : ℝ → ℝ}
    (hss : IsSteadyState l Dax v k n ubar Cbar) : ∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x :=
  hss.2.1

/-- Saturation cutoff `\mathrm{Sat}_M(w) = max(-M, min(w, M))` from Section 3. -/
@[nolint defsWithUnderscore]
def sat (M w : ℝ) : ℝ :=
  max (-M) (min w M)

/-- Definitional formula for `sat`. -/
theorem sat_def (M w : ℝ) : sat M w = max (-M) (min w M) := (rfl)

/-- Piecewise formula for `sat M w` when `0 ≤ M`. -/
theorem sat_eq_ite {M : ℝ} (hM : 0 ≤ M) (w : ℝ) :
    sat M w = if |w| ≤ M then w else if M < w then M else -M := by
  dsimp only [sat]
  split_ifs with h1 h2
  · rw [abs_le] at h1
    rw [min_eq_left h1.2, max_eq_right h1.1]
  · rw [min_eq_right h2.le, max_eq_right (by linarith)]
  · have hlt : w < -M := by
      rcases abs_cases w with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    rw [min_eq_left (by linarith), max_eq_left hlt.le]

/-- `sat M 0 = 0` for `0 ≤ M`. -/
@[simp]
theorem sat_zero {M : ℝ} (hM : 0 ≤ M) : sat M 0 = 0 := by
  dsimp only [sat]
  rw [min_eq_left hM, max_eq_right (neg_nonpos.mpr hM)]

/-- Bound `|sat M w| ≤ M` for `0 ≤ M`. -/
theorem abs_sat_le {M : ℝ} (hM : 0 ≤ M) (w : ℝ) : |sat M w| ≤ M := by
  dsimp only [sat]
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

/-- Upper bound `sat M w ≤ |M|` valid for every `M, w : ℝ`. -/
theorem sat_le_abs (M w : ℝ) : sat M w ≤ |M| := by
  rw [sat_def]
  exact max_le (neg_le_abs M) ((min_le_right w M).trans (le_abs_self M))

/-- Monotonicity of `sat M`. -/
theorem sat_monotone (M : ℝ) : Monotone (sat M) := by
  intro a b hab
  exact max_le_max_left (-M) (min_le_min_right M hab)

/-- For `0 ≤ M` and `|w| ≤ M`, `sat M w = w`. -/
theorem sat_eq_self_of_abs_le {M w : ℝ} (hw : |w| ≤ M) : sat M w = w := by
  rw [sat_eq_ite ((abs_nonneg w).trans hw), ite_eq_left_iff.mpr fun h ↦ absurd hw h]

/-- Global `1`-Lipschitz property `|sat M a - sat M b| ≤ |a - b|`. -/
theorem abs_sat_sub_sat_le (M a b : ℝ) :
    |sat M a - sat M b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (sat M a) (sat M b), abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rw [abs_sub_comm (sat M a) (sat M b), abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr (sat_monotone M hab)),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have hmin : min b M - min a M ≤ b - a := by
    rcases min_cases b M with ⟨hb1, _⟩ | ⟨hb1, hb2⟩ <;>
      rcases min_cases a M with ⟨ha1, _⟩ | ⟨ha1, ha2⟩ <;> linarith
  dsimp only [sat]
  rcases max_cases (-M) (min b M) with ⟨hb1, _⟩ | ⟨hb1, hb2⟩ <;>
    rcases max_cases (-M) (min a M) with ⟨ha1, _⟩ | ⟨ha1, ha2⟩ <;> linarith

/-- Global continuity of `sat M`. -/
theorem continuous_sat (M : ℝ) : Continuous (sat M) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_sat_sub_sat_le M a b).continuous

/-- Nonnegative concentration power `(max y 0) ^ n`, extending `y ↦ y ^ n` by zero on `y < 0`
so fractional powers (`0 < n < 1`, e.g. `n = 1 / 2`) remain well-defined and monotone on `ℝ`. -/
@[nolint defsWithUnderscore]
def posRpow (y n : ℝ) : ℝ :=
  (max y 0) ^ n

/-- Definitional formula for `posRpow`. -/
theorem posRpow_def (y n : ℝ) : posRpow y n = (max y 0) ^ n := (rfl)

/-- For `y ≥ 0`, `posRpow y n` coincides with `y ^ n`. -/
@[simp]
theorem posRpow_of_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℝ) : posRpow y n = y ^ n := by
  rw [posRpow, max_eq_left hy]

/-- For `y ≤ 0` and `n > 0`, `posRpow y n = 0`. -/
theorem posRpow_of_nonpos {y : ℝ} (hy : y ≤ 0) {n : ℝ} (hn : 0 < n) : posRpow y n = 0 := by
  rw [posRpow, max_eq_right hy, Real.zero_rpow hn.ne']

/-- `posRpow y n` is nonnegative for all `y, n : ℝ`. -/
theorem posRpow_nonneg (y n : ℝ) : 0 ≤ posRpow y n :=
  Real.rpow_nonneg (le_max_right y 0) n

/-- Monotonicity of `y ↦ posRpow y n` for `n ≥ 0`. -/
theorem posRpow_monotone {n : ℝ} (hn : 0 ≤ n) : Monotone (fun y ↦ posRpow y n) := by
  intro a b hab
  exact Real.rpow_le_rpow (le_max_right a 0) (max_le_max_right 0 hab) hn

/-- Pointwise nonlinear reaction function
`x ↦ k * (posRpow (Cbar x) n - posRpow (sat M (ξ x) + Cbar x) n)`
used to construct `dftrReaction`. -/
@[nolint defsWithUnderscore]
def dftrReactionFun (k n M : ℝ) (Cbar ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * (posRpow (Cbar x) n - posRpow (sat M (ξ x) + Cbar x) n)

/-- Definitional formula for `dftrReactionFun`. -/
theorem dftrReactionFun_def (k n M : ℝ) (Cbar ξ : ℝ → ℝ) (x : ℝ) :
    dftrReactionFun k n M Cbar ξ x =
      k * (posRpow (Cbar x) n - posRpow (sat M (ξ x) + Cbar x) n) := (rfl)

/-- Raw pointwise nonlinear reaction formula `x ↦ k * ((Cbar x) ^ n - (sat M (ξ x) + Cbar x) ^ n)`
literally as written in `Eq. (3.6)` without clamping negative concentrations. -/
@[nolint defsWithUnderscore]
def dftrReactionRawFun (k n M : ℝ) (Cbar ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * ((Cbar x) ^ n - (sat M (ξ x) + Cbar x) ^ n)

/-- Definitional formula for `dftrReactionRawFun`. -/
theorem dftrReactionRawFun_def (k n M : ℝ) (Cbar ξ : ℝ → ℝ) (x : ℝ) :
    dftrReactionRawFun k n M Cbar ξ x = k * ((Cbar x) ^ n - (sat M (ξ x) + Cbar x) ^ n) := (rfl)

/-- On the physically nonnegative locus where `Cbar x ≥ 0` and `sat M (ξ x) + Cbar x ≥ 0`,
`dftrReactionFun` and `dftrReactionRawFun` agree identically. -/
theorem dftrReactionFun_eq_raw {k n M : ℝ} {Cbar ξ : ℝ → ℝ} {x : ℝ}
    (h1 : 0 ≤ Cbar x) (h2 : 0 ≤ sat M (ξ x) + Cbar x) :
    dftrReactionFun k n M Cbar ξ x = dftrReactionRawFun k n M Cbar ξ x := by
  simp only [dftrReactionFun, dftrReactionRawFun, posRpow_of_nonneg h1, posRpow_of_nonneg h2]

/-- Square-integrability of `dftrReactionFun` on `(0, l)` for `0 ≤ n` whenever `Cbar` is
strongly measurable and bounded on `(0, l)`. -/
theorem memLp_dftrReactionFun (l k n M : ℝ) (hn : 0 ≤ n) (Cbar : ℝ → ℝ)
    (hC_meas : AEStronglyMeasurable Cbar (volume.restrict (Set.Ioo 0 l)))
    (hC_bdd : ∃ B, ∀ x ∈ Set.Ioo 0 l, |Cbar x| ≤ B) (ξ : dftrL2 l) :
    MemLp (dftrReactionFun k n M Cbar ξ) 2 (volume.restrict (dftrOpen l : Set ℝ)) := by
  obtain ⟨B, hB⟩ := hC_bdd
  have hmeas : AEStronglyMeasurable (dftrReactionFun k n M Cbar ξ)
      (volume.restrict (Set.Ioo 0 l)) := by
    have hsat : Continuous (fun p : ℝ × ℝ ↦
        k * (posRpow p.1 n - posRpow (sat M p.2 + p.1) n)) := by
      have hpos : Continuous (fun y : ℝ ↦ posRpow y n) := by
        rcases hn.eq_or_lt with rfl | hn_pos
        · simpa only [posRpow, Real.rpow_zero] using continuous_const
        · exact (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hn_pos.le
      have hsat_c : Continuous (fun y : ℝ ↦ sat M y) :=
        continuous_const.max (continuous_id.min continuous_const)
      exact continuous_const.mul ((hpos.comp continuous_fst).sub
        (hpos.comp ((hsat_c.comp continuous_snd).add continuous_fst)))
    exact hsat.comp_aestronglyMeasurable (hC_meas.prodMk (Lp.aestronglyMeasurable ξ))
  have : IsFiniteMeasure (volume.restrict (dftrOpen l : Set ℝ)) := by
    rw [coe_dftrOpen]
    exact Real.isFiniteMeasure_restrict_Ioo 0 l
  let K : ℝ := |k| * ((max B 0) ^ n + (max (max M (-M)) 0 + max B 0) ^ n)
  refine MemLp.of_bound hmeas K ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
    with x hx
  have hCb : max (Cbar x) 0 ≤ max B 0 :=
    max_le ((le_abs_self _).trans ((hB x hx).trans (le_max_left B 0))) (le_max_right B 0)
  have hsat_ub : sat M (ξ x) ≤ max (max M (-M)) 0 := by
    dsimp only [sat]
    exact max_le (le_trans (le_max_right M (-M)) (le_max_left _ _))
      ((min_le_right _ _).trans ((le_max_left M (-M)).trans (le_max_left _ _)))
  have hSum_ub : max (sat M (ξ x) + Cbar x) 0 ≤ max (max M (-M)) 0 + max B 0 :=
    max_le (add_le_add hsat_ub ((le_abs_self _).trans ((hB x hx).trans (le_max_left B 0))))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [Real.norm_eq_abs, dftrReactionFun, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |posRpow (Cbar x) n - posRpow (sat M (ξ x) + Cbar x) n|
      ≤ |posRpow (Cbar x) n| + |posRpow (sat M (ξ x) + Cbar x) n| := abs_sub _ _
    _ = posRpow (Cbar x) n + posRpow (sat M (ξ x) + Cbar x) n := by
        rw [abs_of_nonneg (posRpow_nonneg _ _), abs_of_nonneg (posRpow_nonneg _ _)]
    _ ≤ (max B 0) ^ n + (max (max M (-M)) 0 + max B 0) ^ n :=
        add_le_add (Real.rpow_le_rpow (le_max_right _ _) hCb hn)
          (Real.rpow_le_rpow (le_max_right _ _) hSum_ub hn)

/-- Square-integrability of `dftrReactionFun` when `Cbar` is continuous on `[0, l]`. -/
theorem memLp_dftrReactionFun_of_continuousOn {l : ℝ} (k n M : ℝ) (hn : 0 ≤ n)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ : dftrL2 l) :
    MemLp (dftrReactionFun k n M Cbar ξ) 2 (volume.restrict (dftrOpen l : Set ℝ)) := by
  have hC_meas : AEStronglyMeasurable Cbar (volume.restrict (Set.Ioo 0 l)) :=
    ((hC.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
  have hC_bdd : ∃ B, ∀ x ∈ Set.Ioo 0 l, |Cbar x| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
    exact ⟨B, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hB x (Ioo_subset_Icc_self hx)⟩
  exact memLp_dftrReactionFun l k n M hn Cbar hC_meas hC_bdd ξ

/-- Nonlinear reaction operator `r : L²(0, l) → L²(0, l)` defined by
`r(ξ) = k (\overline{C}_A^n - (\mathrm{Sat}_M(ξ) + \overline{C}_A)^n)` using `posRpow`
(coinciding with `dftrReactionRawFun` whenever concentrations remain nonnegative). -/
@[nolint defsWithUnderscore]
def dftrReaction (l k n M : ℝ) (hn : 0 ≤ n) (Cbar : ℝ → ℝ)
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ : dftrL2 l) : dftrL2 l :=
  (memLp_dftrReactionFun_of_continuousOn k n M hn hC ξ).toLp (dftrReactionFun k n M Cbar ξ)

/-- Almost-everywhere pointwise representation of `dftrReaction`. -/
theorem dftrReaction_ae_eq {l k n M : ℝ} (hn : 0 ≤ n) {Cbar : ℝ → ℝ}
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ : dftrL2 l) :
    (dftrReaction l k n M hn Cbar hC ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      dftrReactionFun k n M Cbar ξ :=
  (memLp_dftrReactionFun_of_continuousOn k n M hn hC ξ).coeFn_toLp

/-- `dftrReaction` vanishes at `0` whenever `0 ≤ M`. -/
@[simp]
theorem dftrReaction_zero {l k n M : ℝ} (hn : 0 ≤ n) (hM : 0 ≤ M) {Cbar : ℝ → ℝ}
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) :
    dftrReaction l k n M hn Cbar hC 0 = 0 := by
  apply Lp.ext
  filter_upwards [dftrReaction_ae_eq hn hC 0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (dftrOpen l : Set ℝ))] with x hx h0
  rw [hx, dftrReactionFun, h0, Pi.zero_apply, sat_zero hM, zero_add, sub_self, mul_zero]

/-- On the nonnegative concentration regime `0 ≤ Cbar` and `0 ≤ sat M (ξ x) + Cbar x`,
`dftrReaction` equals the raw formula `dftrReactionRawFun` almost everywhere. -/
theorem dftrReaction_ae_eq_raw {l k n M : ℝ} (hn : 0 ≤ n) {Cbar : ℝ → ℝ}
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ : dftrL2 l)
    (hC_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 l), 0 ≤ Cbar x)
    (hsum_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 l), 0 ≤ sat M (ξ x) + Cbar x) :
    (dftrReaction l k n M hn Cbar hC ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      dftrReactionRawFun k n M Cbar ξ := by
  filter_upwards [dftrReaction_ae_eq hn hC ξ, hC_nonneg, hsum_nonneg] with x hx h1 h2
  rw [hx, dftrReactionFun_eq_raw h1 h2]

/-- Square-integrability of the literal unclamped reaction formula `dftrReactionRawFun` on `(0, l)`
when `0 ≤ M` and `M ≤ Cbar x` on `[0, l]` (so `0 ≤ Cbar x` and `0 ≤ sat M (ξ x) + Cbar x`
everywhere on `[0, l]`). -/
theorem memLp_dftrReactionRawFun {l : ℝ} (k n M : ℝ) (hn : 0 ≤ n) (hM : 0 ≤ M)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x) (ξ : dftrL2 l) :
    MemLp (dftrReactionRawFun k n M Cbar ξ) 2 (volume.restrict (dftrOpen l : Set ℝ)) := by
  refine (memLp_dftrReactionFun_of_continuousOn k n M hn hC ξ).ae_eq ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
    with x hx
  have hxI : x ∈ Set.Icc 0 l := Ioo_subset_Icc_self (by simpa only [coe_dftrOpen] using hx)
  have h1 : 0 ≤ Cbar x := hM.trans (hC_lb x hxI)
  have h2 : 0 ≤ sat M (ξ x) + Cbar x := by
    have hs : -M ≤ sat M (ξ x) := le_max_left (-M) (min (ξ x) M)
    linarith [hC_lb x hxI]
  exact dftrReactionFun_eq_raw h1 h2

/-- Literal unclamped nonlinear reaction operator `r_raw : L²(0, l) → L²(0, l)` defined directly by
`dftrReactionRawFun` on the physical sub-saturation regime `0 ≤ M` and `M ≤ Cbar` on `[0, l]`,
where no negative-concentration clamping is ever triggered. -/
@[nolint defsWithUnderscore]
def dftrReactionRaw (l k n M : ℝ) (hn : 0 ≤ n) (hM : 0 ≤ M) (Cbar : ℝ → ℝ)
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x)
    (ξ : dftrL2 l) : dftrL2 l :=
  (memLp_dftrReactionRawFun k n M hn hM hC hC_lb ξ).toLp (dftrReactionRawFun k n M Cbar ξ)

/-- Almost-everywhere pointwise representation of `dftrReactionRaw`. -/
theorem dftrReactionRaw_ae_eq {l k n M : ℝ} (hn : 0 ≤ n) (hM : 0 ≤ M) {Cbar : ℝ → ℝ}
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x)
    (ξ : dftrL2 l) :
    (dftrReactionRaw l k n M hn hM Cbar hC hC_lb ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      dftrReactionRawFun k n M Cbar ξ :=
  (memLp_dftrReactionRawFun k n M hn hM hC hC_lb ξ).coeFn_toLp

/-- On the physical sub-saturation regime `0 ≤ M` and `∀ x ∈ Set.Icc 0 l, M ≤ Cbar x`, the
unclamped operator `dftrReactionRaw` and `dftrReaction` coincide identically on `L²(0, l)`. -/
theorem dftrReactionRaw_eq_dftrReaction {l k n M : ℝ} (hn : 0 ≤ n) (hM : 0 ≤ M)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x) (ξ : dftrL2 l) :
    dftrReactionRaw l k n M hn hM Cbar hC hC_lb ξ = dftrReaction l k n M hn Cbar hC ξ := by
  apply Lp.ext
  filter_upwards [dftrReactionRaw_ae_eq hn hM hC hC_lb ξ, dftrReaction_ae_eq hn hC ξ,
    ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
    with x hraw hfun hx
  have hxI : x ∈ Set.Icc 0 l := Ioo_subset_Icc_self (by simpa only [coe_dftrOpen] using hx)
  have h1 : 0 ≤ Cbar x := hM.trans (hC_lb x hxI)
  have h2 : 0 ≤ sat M (ξ x) + Cbar x := by
    have hs : -M ≤ sat M (ξ x) := le_max_left (-M) (min (ξ x) M)
    linarith [hC_lb x hxI]
  rw [hraw, hfun, dftrReactionFun_eq_raw h1 h2]

/-- Whenever `0 ≤ M` and `∀ x ∈ Set.Icc 0 l, M ≤ Cbar x`, `dftrReaction` agrees almost everywhere
with the literal unclamped formula `dftrReactionRawFun` for every `ξ ∈ L²(0, l)`. -/
theorem dftrReaction_ae_eq_raw_of_le {l k n M : ℝ} (hn : 0 ≤ n) (hM : 0 ≤ M)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x) (ξ : dftrL2 l) :
    (dftrReaction l k n M hn Cbar hC ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      dftrReactionRawFun k n M Cbar ξ := by
  rw [← dftrReactionRaw_eq_dftrReaction hn hM hC hC_lb ξ]
  exact dftrReactionRaw_ae_eq hn hM hC hC_lb ξ

/-- Dissipativity of `dftrReaction` in `L²(0, l)` for `k ≥ 0`, `n ≥ 0`:
`⟪r(ξ₁) - r(ξ₂), ξ₁ - ξ₂⟫_{L²} ≤ 0`. -/
theorem dftrReaction_dissipative {l k n M : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ₁ ξ₂ : dftrL2 l) :
    ⟪dftrReaction l k n M hn Cbar hC ξ₁ - dftrReaction l k n M hn Cbar hC ξ₂,
      ξ₁ - ξ₂⟫_ℝ ≤ 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_nonpos_of_ae ?_
  have hsub1 := Lp.coeFn_sub
    (dftrReaction l k n M hn Cbar hC ξ₁) (dftrReaction l k n M hn Cbar hC ξ₂)
  have hsub2 := Lp.coeFn_sub ξ₁ ξ₂
  filter_upwards [hsub1, hsub2, dftrReaction_ae_eq hn hC ξ₁, dftrReaction_ae_eq hn hC ξ₂]
    with x hs1 hs2 hr1 hr2
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, hs1, hs2, Pi.sub_apply,
    Pi.sub_apply, hr1, hr2, dftrReactionFun, dftrReactionFun]
  have hpt : (ξ₁ x - ξ₂ x) *
      (k * (posRpow (Cbar x) n - posRpow (sat M (ξ₁ x) + Cbar x) n) -
        k * (posRpow (Cbar x) n - posRpow (sat M (ξ₂ x) + Cbar x) n)) =
      -k * ((ξ₁ x - ξ₂ x) *
        (posRpow (sat M (ξ₁ x) + Cbar x) n - posRpow (sat M (ξ₂ x) + Cbar x) n)) := by
    ring
  rw [hpt]
  have hmono : 0 ≤ (ξ₁ x - ξ₂ x) *
      (posRpow (sat M (ξ₁ x) + Cbar x) n - posRpow (sat M (ξ₂ x) + Cbar x) n) := by
    have hm : Monotone (fun y : ℝ ↦ posRpow (sat M y + Cbar x) n) :=
      fun a b hab ↦ posRpow_monotone hn (add_le_add (sat_monotone M hab) le_rfl)
    rcases le_total (ξ₁ x) (ξ₂ x) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hm h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm h))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hmono

/-- Specialization of `dftrReaction_dissipative` at `ξ₂ = 0`:
`⟪r(ξ), ξ⟫_{L²} ≤ 0` for `k ≥ 0`, `n ≥ 0`, `M ≥ 0`. -/
theorem dftrReaction_inner_nonpos {l k n M : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n) (hM : 0 ≤ M)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ : dftrL2 l) :
    ⟪dftrReaction l k n M hn Cbar hC ξ, ξ⟫_ℝ ≤ 0 := by
  have h := dftrReaction_dissipative (M := M) hk hn hC ξ 0
  rwa [dftrReaction_zero hn hM hC, sub_zero, sub_zero] at h

/-! ### Classical PDE formulations and change-of-variables equivalences -/

/-- Boundary feedback control law `u_w(t) = α w(0, t)` (`Eq. (3.4)`). -/
@[nolint defsWithUnderscore]
def dftrFeedbackControl (α : ℝ) (w : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ α * w 0 t

/-- Evaluation of `dftrFeedbackControl`. -/
@[simp, grind =]
theorem dftrFeedbackControl_apply (α : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    dftrFeedbackControl α w t = α * w 0 t := by
  rw [dftrFeedbackControl]

/-- Remark 3.1: `α = 0` yields the identically zero deviation control `u_w(t) ≡ 0`, corresponding
to the constant steady-state inlet concentration `C_{A_0}(t) ≡ \overline{u}`. -/
@[simp]
theorem dftrFeedbackControl_zero (w : ℝ → ℝ → ℝ) :
    dftrFeedbackControl 0 w = 0 := by
  ext t
  simp

/-- Classical solution of the original DFTR concentration system `Eq. (3.1)` on
`(0, l) × (0, T)`: nonnegative concentration `C_A ≥ 0`, spatial `C²[0, l]` regularity for
`t ∈ (0, T)`, parabolic PDE `∂_t C_A = D_ax C_A'' - v C_A' - k C_A^n`, and Danckwerts boundary
conditions with inlet control `C_{A_0}`. -/
@[nolint defsWithUnderscore]
def IsOriginalDFTRSol (l Dax v k n T : ℝ) (CA : ℝ → ℝ → ℝ) (CA0 : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 l, 0 ≤ CA x t) ∧
    (∀ t ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (fun x ↦ CA x t) (Set.Icc 0 l)) ∧
    (∀ x ∈ Set.Ioo 0 l, ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ CA x s)
        (Dax * iteratedDeriv 2 (fun y ↦ CA y t) x -
          v * deriv (fun y ↦ CA y t) x - k * (CA x t) ^ n) t) ∧
    (∀ t ∈ Set.Ioo 0 T,
      CA 0 t = CA0 t + (Dax / v) * derivWithin (fun y ↦ CA y t) (Set.Icc 0 l) 0 ∧
        derivWithin (fun y ↦ CA y t) (Set.Icc 0 l) l = 0)

/-- Logical unfolding of `IsOriginalDFTRSol`. -/
@[simp, grind =]
theorem isOriginalDFTRSol_iff (l Dax v k n T : ℝ) (CA : ℝ → ℝ → ℝ) (CA0 : ℝ → ℝ) :
    IsOriginalDFTRSol l Dax v k n T CA CA0 ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 l, 0 ≤ CA x t) ∧
        (∀ t ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (fun x ↦ CA x t) (Set.Icc 0 l)) ∧
        (∀ x ∈ Set.Ioo 0 l, ∀ t ∈ Set.Ioo 0 T,
          HasDerivAt (fun s ↦ CA x s)
            (Dax * iteratedDeriv 2 (fun y ↦ CA y t) x -
              v * deriv (fun y ↦ CA y t) x - k * (CA x t) ^ n) t) ∧
        (∀ t ∈ Set.Ioo 0 T,
          CA 0 t = CA0 t + (Dax / v) * derivWithin (fun y ↦ CA y t) (Set.Icc 0 l) 0 ∧
            derivWithin (fun y ↦ CA y t) (Set.Icc 0 l) l = 0) :=
  Iff.rfl

/-- Classical solution of the deviation DFTR system `Eq. (3.3)` around steady state
`\overline{C}_A` with deviation boundary input `u_w`: spatial `C²[0, l]` regularity for
`t ∈ (0, T)`, parabolic PDE
`∂_t w = D_ax w'' - v w' + k \overline{C}_A^n - k (w + \overline{C}_A)^n`, and Danckwerts
boundary conditions with input `u_w`. -/
@[nolint defsWithUnderscore]
def IsDFTRClassicalSol (l Dax v k n T : ℝ) (Cbar : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (uw : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (fun x ↦ w x t) (Set.Icc 0 l)) ∧
    (∀ x ∈ Set.Ioo 0 l, ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ w x s)
        (Dax * iteratedDeriv 2 (fun y ↦ w y t) x -
          v * deriv (fun y ↦ w y t) x + k * (Cbar x) ^ n -
          k * (w x t + Cbar x) ^ n) t) ∧
    (∀ t ∈ Set.Ioo 0 T,
      w 0 t = uw t + (Dax / v) * derivWithin (fun y ↦ w y t) (Set.Icc 0 l) 0 ∧
        derivWithin (fun y ↦ w y t) (Set.Icc 0 l) l = 0)

/-- Logical unfolding of `IsDFTRClassicalSol`. -/
@[simp, grind =]
theorem isDFTRClassicalSol_iff (l Dax v k n T : ℝ) (Cbar : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (uw : ℝ → ℝ) :
    IsDFTRClassicalSol l Dax v k n T Cbar w uw ↔
      (∀ t ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (fun x ↦ w x t) (Set.Icc 0 l)) ∧
        (∀ x ∈ Set.Ioo 0 l, ∀ t ∈ Set.Ioo 0 T,
          HasDerivAt (fun s ↦ w x s)
            (Dax * iteratedDeriv 2 (fun y ↦ w y t) x -
              v * deriv (fun y ↦ w y t) x + k * (Cbar x) ^ n -
              k * (w x t + Cbar x) ^ n) t) ∧
        (∀ t ∈ Set.Ioo 0 T,
          w 0 t = uw t + (Dax / v) * derivWithin (fun y ↦ w y t) (Set.Icc 0 l) 0 ∧
            derivWithin (fun y ↦ w y t) (Set.Icc 0 l) l = 0) :=
  Iff.rfl

/-- **Change-of-variables equivalence between `Eq. (3.1)` and `Eq. (3.3)`**:
for any steady-state solution `\overline{C}_A` of `Eq. (3.2)` on `[0, l]` (`l > 0`),
`C_A(x, t) = w(x, t) + \overline{C}_A(x)` with `C_{A_0}(t) = u_w(t) + \overline{u}` is a
classical nonnegative solution of `Eq. (3.1)` if and only if `w + \overline{C}_A ≥ 0` on
`[0, l] × [0, T]` and `w` is a classical solution of `Eq. (3.3)` with input `u_w`. -/
theorem originalDFTRSol_iff_dftrClassicalSol {l Dax v k n ubar T : ℝ} (hl : 0 < l)
    {Cbar : ℝ → ℝ} (hss : IsSteadyState l Dax v k n ubar Cbar)
    (w : ℝ → ℝ → ℝ) (uw : ℝ → ℝ) :
    IsOriginalDFTRSol l Dax v k n T (fun x t ↦ w x t + Cbar x) (fun t ↦ uw t + ubar) ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 l, 0 ≤ w x t + Cbar x) ∧
        IsDFTRClassicalSol l Dax v k n T Cbar w uw := by
  have hCd0 : DifferentiableWithinAt ℝ Cbar (Set.Icc 0 l) 0 :=
    (hss.1.differentiableOn (by norm_num)) 0 (left_mem_Icc.mpr hl.le)
  have hCdl : DifferentiableWithinAt ℝ Cbar (Set.Icc 0 l) l :=
    (hss.1.differentiableOn (by norm_num)) l (right_mem_Icc.mpr hl.le)
  constructor
  · rintro ⟨hnn, hcd, hpde, hbc⟩
    refine ⟨hnn, fun t ht ↦ ?_, fun x hx t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hsum := (hcd t ht).sub hss.1
      simpa only [Pi.sub_apply, add_sub_cancel_right] using hsum
    · have hdw_x : ContDiffOn ℝ 2 (fun y ↦ w y t) (Set.Ioo 0 l) := by
        have hsum := ((hcd t ht).sub hss.1).mono Ioo_subset_Icc_self
        simpa only [Pi.sub_apply, add_sub_cancel_right] using hsum
      have hd_CA := hpde x hx t ht
      have hhas : HasDerivAt (fun s ↦ w x s)
          (Dax * iteratedDeriv 2 (fun y ↦ w y t + Cbar y) x -
            v * deriv (fun y ↦ w y t + Cbar y) x - k * (w x t + Cbar x) ^ n) t := by
        simpa only [add_sub_cancel_right] using hd_CA.sub_const (Cbar x)
      have hCx : ContDiffAt ℝ 2 Cbar x :=
        (hss.1.mono Ioo_subset_Icc_self x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)
      have hwx : ContDiffAt ℝ 2 (fun y ↦ w y t) x :=
        (hdw_x x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)
      have hderiv_add : deriv (fun y ↦ w y t + Cbar y) x =
          deriv (fun y ↦ w y t) x + deriv Cbar x :=
        deriv_add (hwx.differentiableAt (by norm_num)) (hCx.differentiableAt (by norm_num))
      have hiter_add : iteratedDeriv 2 (fun y ↦ w y t + Cbar y) x =
          iteratedDeriv 2 (fun y ↦ w y t) x + iteratedDeriv 2 Cbar x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
          iteratedDeriv_succ, iteratedDeriv_one]
        have hsum_f : deriv (fun y ↦ w y t + Cbar y) =ᶠ[nhds x]
            fun y ↦ deriv (fun z ↦ w z t) y + deriv Cbar y := by
          filter_upwards [hwx.eventually (by simp), hCx.eventually (by simp)] with y hyw hyC
          exact deriv_add ((hyw.of_le (by simp)).differentiableAt one_ne_zero)
            ((hyC.of_le (by simp)).differentiableAt one_ne_zero)
        rw [hsum_f.deriv_eq]
        exact deriv_add
          (((hdw_x.deriv_of_isOpen isOpen_Ioo (by norm_num) x hx).contDiffAt
            (Ioo_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero)
          ((((hss.1.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num) x
            hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero)
      have hss_x := hss.2.2.1 x hx
      rw [hderiv_add, hiter_add] at hhas
      convert hhas using 1
      linarith
    · have hsum_cd := (hcd t ht).sub hss.1
      have hw_cd : ContDiffOn ℝ 2 (fun y ↦ w y t) (Set.Icc 0 l) := by
        simpa only [Pi.sub_apply, add_sub_cancel_right] using hsum_cd
      have hwd0 : DifferentiableWithinAt ℝ (fun y ↦ w y t) (Set.Icc 0 l) 0 :=
        (hw_cd.differentiableOn (by norm_num)) 0 (left_mem_Icc.mpr hl.le)
      have hwdl : DifferentiableWithinAt ℝ (fun y ↦ w y t) (Set.Icc 0 l) l :=
        (hw_cd.differentiableOn (by norm_num)) l (right_mem_Icc.mpr hl.le)
      obtain ⟨hbc0, hbcl⟩ := hbc t ht
      have hd0 : derivWithin (fun y ↦ w y t + Cbar y) (Set.Icc 0 l) 0 =
          derivWithin (fun y ↦ w y t) (Set.Icc 0 l) 0 + derivWithin Cbar (Set.Icc 0 l) 0 :=
        derivWithin_add hwd0 hCd0
      have hdl : derivWithin (fun y ↦ w y t + Cbar y) (Set.Icc 0 l) l =
          derivWithin (fun y ↦ w y t) (Set.Icc 0 l) l + derivWithin Cbar (Set.Icc 0 l) l :=
        derivWithin_add hwdl hCdl
      rw [hd0] at hbc0
      rw [hdl, hss.2.2.2.2, add_zero] at hbcl
      refine ⟨?_, hbcl⟩
      linarith [hss.2.2.2.1]
  · rintro ⟨hnn, hcd, hpde, hbc⟩
    refine ⟨hnn, fun t ht ↦ (hcd t ht).add hss.1, fun x hx t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hCx : ContDiffAt ℝ 2 Cbar x :=
        (hss.1.mono Ioo_subset_Icc_self x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)
      have hwx : ContDiffAt ℝ 2 (fun y ↦ w y t) x :=
        ((hcd t ht).mono Ioo_subset_Icc_self x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)
      have hderiv_add : deriv (fun y ↦ w y t + Cbar y) x =
          deriv (fun y ↦ w y t) x + deriv Cbar x :=
        deriv_add (hwx.differentiableAt (by norm_num)) (hCx.differentiableAt (by norm_num))
      have hiter_add : iteratedDeriv 2 (fun y ↦ w y t + Cbar y) x =
          iteratedDeriv 2 (fun y ↦ w y t) x + iteratedDeriv 2 Cbar x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
          iteratedDeriv_succ, iteratedDeriv_one]
        have hsum_f : deriv (fun y ↦ w y t + Cbar y) =ᶠ[nhds x]
            fun y ↦ deriv (fun z ↦ w z t) y + deriv Cbar y := by
          filter_upwards [hwx.eventually (by simp), hCx.eventually (by simp)] with y hyw hyC
          exact deriv_add ((hyw.of_le (by simp)).differentiableAt one_ne_zero)
            ((hyC.of_le (by simp)).differentiableAt one_ne_zero)
        rw [hsum_f.deriv_eq]
        exact deriv_add
          ((((hcd t ht).mono Ioo_subset_Icc_self |>.deriv_of_isOpen isOpen_Ioo
            (by norm_num) x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero)
          ((((hss.1.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num) x
            hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero)
      have hdw := (hpde x hx t ht).add_const (Cbar x)
      have hss_x := hss.2.2.1 x hx
      rw [hderiv_add, hiter_add]
      convert hdw using 1
      linarith
    · have hwd0 : DifferentiableWithinAt ℝ (fun y ↦ w y t) (Set.Icc 0 l) 0 :=
        ((hcd t ht).differentiableOn (by norm_num)) 0 (left_mem_Icc.mpr hl.le)
      have hwdl : DifferentiableWithinAt ℝ (fun y ↦ w y t) (Set.Icc 0 l) l :=
        ((hcd t ht).differentiableOn (by norm_num)) l (right_mem_Icc.mpr hl.le)
      obtain ⟨hbc0, hbcl⟩ := hbc t ht
      have hd0 : derivWithin (fun y ↦ w y t + Cbar y) (Set.Icc 0 l) 0 =
          derivWithin (fun y ↦ w y t) (Set.Icc 0 l) 0 + derivWithin Cbar (Set.Icc 0 l) 0 :=
        derivWithin_add hwd0 hCd0
      have hdl : derivWithin (fun y ↦ w y t + Cbar y) (Set.Icc 0 l) l =
          derivWithin (fun y ↦ w y t) (Set.Icc 0 l) l + derivWithin Cbar (Set.Icc 0 l) l :=
        derivWithin_add hwdl hCdl
      rw [hd0]
      rw [hdl, hbcl, hss.2.2.2.2, zero_add]
      refine ⟨?_, rfl⟩
      linarith [hss.2.2.2.1]

/-- For a classical solution `w` of `Eq. (3.3)` under the feedback control
`u_w(t) = α w(0, t)`, the boundary condition at `x = 0` takes the Robin form
`(1 - α) w(0, t) = (D_ax / v) w_x(0, t)`. -/
theorem IsDFTRClassicalSol.feedback_robin_bc {l Dax v k n T α : ℝ} {Cbar : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} (hw : IsDFTRClassicalSol l Dax v k n T Cbar w (dftrFeedbackControl α w))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    (1 - α) * w 0 t = (Dax / v) * derivWithin (fun y ↦ w y t) (Set.Icc 0 l) 0 := by
  have hbc := (hw.2.2 t ht).1
  rw [dftrFeedbackControl_apply] at hbc
  linarith

/-- Every `C²[0, l]` function `φ` satisfying `(1 - α) φ(0) = (D_ax / v) φ'(0)` and `φ'(l) = 0`
lifts to an element `ξ ∈ dftrH2Submodule hl Dax v α` whose value, derivative, second derivative,
and `dftrOperator` image match `φ`, `φ'`, `φ''`, and `D_ax φ'' - v φ'` on `(0, l)`. -/
theorem exists_mem_dftrH2Submodule_of_contDiffOn {l Dax v α : ℝ} (hl : 0 < l) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Icc 0 l))
    (hbc0 : (1 - α) * φ 0 = (Dax / v) * derivWithin φ (Set.Icc 0 l) 0)
    (hbcl : derivWithin φ (Set.Icc 0 l) l = 0) :
    ∃ ξ : dftrH2 l, ξ ∈ dftrH2Submodule hl Dax v α ∧
      (TauCeti.Wkp.value 2 ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] φ ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ξ) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
        deriv φ ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 ξ x 1) =ᵐ[volume.restrict (Set.Ioo 0 l)]
        iteratedDeriv 2 φ ∧
      dftrVal0 hl ξ = φ 0 ∧ dftrValL hl ξ = φ l ∧
      dftrDeriv0 hl ξ = derivWithin φ (Set.Icc 0 l) 0 ∧
      dftrDerivL hl ξ = derivWithin φ (Set.Icc 0 l) l := by
  have h0 : MemLp φ 2 (volume.restrict (Set.Ioo 0 l)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hφ.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hderiv_cont : ContinuousOn (derivWithin φ (Set.Icc 0 l)) (Set.Icc 0 l) := by
    have hcd1 : ContDiffOn ℝ 1 φ (Set.Icc 0 l) := hφ.of_le one_le_two
    exact hcd1.continuousOn_derivWithin (uniqueDiffOn_Icc hl) le_rfl
  have hderiv_eq : EqOn (deriv φ) (derivWithin φ (Set.Icc 0 l)) (Set.Ioo 0 l) := fun x hx ↦
    ((hφ.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by norm_num)).derivWithin
      (uniqueDiffOn_Icc hl x (Ioo_subset_Icc_self hx)) |>.symm
  have h1 : MemLp (deriv φ) 2 (volume.restrict (Set.Ioo 0 l)) :=
    MemLp.ae_eq
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx ↦
        (hderiv_eq hx).symm))
      (ContinuousOn.memLp_restrict_of_subset_isCompact hderiv_cont isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2)
  have hiter_cont : ContinuousOn (iteratedDerivWithin 2 φ (Set.Icc 0 l)) (Set.Icc 0 l) :=
    hφ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hl)
  have hiter_eq : EqOn (iteratedDeriv 2 φ) (iteratedDerivWithin 2 φ (Set.Icc 0 l))
      (Set.Ioo 0 l) := fun x hx ↦ by
    have hmem : Set.Icc 0 l ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hl) (hφ.contDiffAt hmem)
      (Ioo_subset_Icc_self hx)]
  have h2 : MemLp (iteratedDeriv 2 φ) 2 (volume.restrict (Set.Ioo 0 l)) :=
    MemLp.ae_eq
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx ↦
        (hiter_eq hx).symm))
      (ContinuousOn.memLp_restrict_of_subset_isCompact hiter_cont isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2)
  obtain ⟨ξ, hξ0, hξ1, hξ2⟩ :=
    TauCeti.Wkp.exists_two_of_contDiffOn (hφ.mono Ioo_subset_Icc_self) h0 h1 h2
  have hrep_val : TauCeti.W1p.intervalRepresentativeL hl (TauCeti.Wkp.firstOrder 1 ξ) =
      ⟨fun t : Set.Icc 0 l ↦ φ t.1, hφ.continuousOn.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hval : TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 ξ) = TauCeti.Wkp.value 2 ξ :=
      TauCeti.Wkp.value_firstOrder 1 ξ
    rw [hval]
    filter_upwards [hξ0, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]
    simp only [Set.projIcc_of_mem hl.le (Ioo_subset_Icc_self hxI)]
    rfl
  have hrep_deriv : TauCeti.Wkp.derivIntervalRepresentativeL hl ξ =
      ⟨fun t : Set.Icc 0 l ↦ derivWithin φ (Set.Icc 0 l) t.1, hderiv_cont.domRestrict⟩ := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
      TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hξ1, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hderiv_eq hxI]
    simp only [Set.projIcc_of_mem hl.le (Ioo_subset_Icc_self hxI)]
    rfl
  have hv0 : dftrVal0 hl ξ = φ 0 := by
    rw [dftrVal0_eq, hrep_val]
    rfl
  have hvl : dftrValL hl ξ = φ l := by
    rw [dftrValL_eq, hrep_val]
    rfl
  have hd0 : dftrDeriv0 hl ξ = derivWithin φ (Set.Icc 0 l) 0 := by
    rw [dftrDeriv0_eq, hrep_deriv]
    rfl
  have hdl : dftrDerivL hl ξ = derivWithin φ (Set.Icc 0 l) l := by
    rw [dftrDerivL_eq, hrep_deriv]
    rfl
  refine ⟨ξ, ?_, hξ0, hξ1, hξ2, hv0, hvl, hd0, hdl⟩
  rw [mem_dftrH2Submodule_iff, hv0, hd0, hdl]
  exact ⟨hbc0, hbcl⟩

/-- **Abstract spatial representation of classical closed-loop trajectories (`Eq. (3.6)`)**:
at any time `t ∈ (0, T)` along a classical solution `w` of `Eq. (3.3)` under feedback
`Eq. (3.4)` bounded by `|w(x, t)| ≤ M` with nonnegative `Cbar` and `w + Cbar`, the spatial
slice `w(·, t)` lifts to `ξ ∈ dftrH2Submodule hl Dax v α` whose `L²` value `u` lies in `D_α(𝒜)`
and satisfies `(𝒜 u + r(u))(x) = ∂_t w(x, t)` almost everywhere on `(0, l)`. -/
theorem dftrClassicalSol_eq_dftrOperator_add_dftrReaction
    {l Dax v k n T α M : ℝ} (hl : 0 < l) (hn : 0 ≤ n) {Cbar : ℝ → ℝ}
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (hC_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x)
    {w : ℝ → ℝ → ℝ} (hw : IsDFTRClassicalSol l Dax v k n T Cbar w (dftrFeedbackControl α w))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hw_bdd : ∀ x ∈ Set.Icc 0 l, |w x t| ≤ M)
    (hsum_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ w x t + Cbar x) :
    ∃ ξ ∈ dftrH2Submodule hl Dax v α,
      let u := TauCeti.Wkp.value 2 ξ
      ∃ hu : u ∈ (dftrOperator hl Dax v α).domain,
        (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)] (fun x ↦ w x t) ∧
        ((dftrOperator hl Dax v α ⟨u, hu⟩ +
            dftrReaction l k n M hn Cbar hC u : dftrL2 l) : ℝ → ℝ) =ᵐ[
              volume.restrict (Set.Ioo 0 l)]
          fun x ↦ Dax * iteratedDeriv 2 (fun y ↦ w y t) x -
            v * deriv (fun y ↦ w y t) x + k * (Cbar x) ^ n - k * (w x t + Cbar x) ^ n := by
  have hbc0 := hw.feedback_robin_bc ht
  have hbcl := (hw.2.2 t ht).2
  obtain ⟨ξ, hξ, hval, hgrad, hhess, -⟩ :=
    exists_mem_dftrH2Submodule_of_contDiffOn hl (hw.1 t ht) hbc0 hbcl
  let u := TauCeti.Wkp.value 2 ξ
  have hu : u ∈ (dftrOperator hl Dax v α).domain :=
    dftrOperator_domain hl Dax v α ▸
      (mem_dftrDomain_iff hl Dax v α u).mpr ⟨ξ, (mem_dftrH2Submodule_iff hl Dax v α ξ).mp hξ, rfl⟩
  refine ⟨ξ, hξ, hu, hval, ?_⟩
  have hadd := Lp.coeFn_add (dftrOperator hl Dax v α ⟨u, hu⟩) (dftrReaction l k n M hn Cbar hC u)
  have hop := dftrOperator_apply_value_ae hl Dax v α hξ hu
  have hreac := dftrReaction_ae_eq (k := k) (M := M) hn hC u
  filter_upwards [hadd, hop, hreac, hval, hgrad, hhess, ae_restrict_mem measurableSet_Ioo]
    with x hxadd hxop hxreac hxval hxgrad hxhess hxI
  have hxIcc : x ∈ Set.Icc 0 l := Ioo_subset_Icc_self hxI
  rw [hxadd, Pi.add_apply, hxop, hxreac, hxhess, hxgrad, dftrReactionFun, hxval,
    sat_eq_self_of_abs_le (hw_bdd x hxIcc), posRpow_of_nonneg (hC_nn x hxIcc),
    posRpow_of_nonneg (hsum_nn x hxIcc)]
  ring

end Papers.arxiv_2411_11550

end
