module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.Complex.HardySpace.Beurling

/-!
# Local Dirichlet Integrals on the Closed Unit Disk

Formalizes the local Dirichlet decomposition $f = c \cdot 1 + (S - \zeta I) g$ on $H^2(\mathbb{T})$
and the local Dirichlet integral $D_\zeta(f) \in [0, \infty]$ for $\zeta \in \overline{\mathbb{D}}$,
together with the equivalence on $\mathbb{T}$ to nontangential boundary limits and $L^2(\mathbb{T})$
integrability of the difference quotient $(f(e^{it}) - f(\zeta)) / (e^{it} - \zeta)$, following
Section 1 of Joshi and Sholapurkar (`arXiv:2405.14694`).

## Main declarations

* `Papers.«arxiv-2405.14694».HasLocalDirichlet`: existence of a local Dirichlet decomposition
  $f = c \cdot 1 + (S - \zeta I) g$ on `TauCeti.HardySpace`.
* `Papers.«arxiv-2405.14694».dirichletEval`,
  `Papers.«arxiv-2405.14694».dirichletQuotient`,
  `Papers.«arxiv-2405.14694».localDirichletIntegral`: boundary/interior evaluation $f(\zeta)$,
  difference quotient $(f - f(\zeta)) / (z - \zeta)$, and local Dirichlet integral $D_\zeta(f)$.
* `Papers.«arxiv-2405.14694».hasNontangentialLimit_of_hasLocalDirichlet`,
  `Papers.«arxiv-2405.14694».toReal_localDirichletIntegral_eq_integral`,
  `Papers.«arxiv-2405.14694».hasLocalDirichlet_iff_hasNontangentialLimit_memLp`: equivalence on
  $\mathbb{T}$ with nontangential limits (`Complex.HasNontangentialLimit`) and the boundary
  $L^2(\mathbb{T})$ integral formula.
* `Papers.«arxiv-2405.14694».inner_dirichletQuotient_hardyShift`,
  `Papers.«arxiv-2405.14694».norm_dirichletQuotient_hardyShift_sq`: shift identities
  $\|D_\zeta(S f)\|_{H^2}^2 = |f(\zeta)|^2 + \|D_\zeta(f)\|_{H^2}^2$.
* `Papers.«arxiv-2405.14694».hasLocalDirichlet_reproducingKernel`,
  `Papers.«arxiv-2405.14694».dirichletQuotient_reproducingKernel`: local Dirichlet quotient of
  the Szegő reproducing kernel $k_w$.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1, lines 217–221):
  - Local Dirichlet integral $D_\zeta(f)$ for $\zeta \in \mathbb{D}$ and $\zeta \in \mathbb{T}$:
    `HasLocalDirichlet`, `dirichletEval`, `dirichletQuotient`, `localDirichletIntegral`,
    `hasLocalDirichlet_iff_hasNontangentialLimit_memLp`,
    `toReal_localDirichletIntegral_eq_integral`.
* `CH_operators_and_deBR_spaces.tex` (Section 4, line 449):
  - Local Dirichlet integral of Cauchy kernels $k_w$: `hasLocalDirichlet_reproducingKernel`,
    `dirichletQuotient_reproducingKernel`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_14694

section LocalDirichlet

private abbrev shiftSub (ζ : ℂ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace

private lemma shiftSub_apply (ζ : ℂ) (g : TauCeti.HardySpace) :
    shiftSub ζ g = TauCeti.hardyShift g - ζ • g :=
  rfl

private lemma diskFunction_shiftSub (ζ : ℂ) (g : TauCeti.HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (shiftSub ζ g).diskFunction w = (w - ζ) * g.diskFunction w := by
  rw [shiftSub_apply, sub_eq_add_neg, ← neg_one_smul ℂ (ζ • g),
    TauCeti.HardySpace.diskFunction_add _ _ hw, TauCeti.diskFunction_hardyShift g hw,
    TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_smul]
  ring

private lemma inner_hardyBasis_zero_hardyShift (g : TauCeti.HardySpace) :
    ⟪TauCeti.hardyBasis 0, TauCeti.hardyShift g⟫_ℂ = 0 := by
  rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr, TauCeti.coe_hardyShift_apply,
    TauCeti.fourierCoeff_fourierLp_smul]
  exact TauCeti.HardySpace.fourierCoeff_eq_zero g (by omega)

private lemma inner_hardyShift_map (f g : TauCeti.HardySpace) :
    ⟪TauCeti.hardyShift f, TauCeti.hardyShift g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map TauCeti.hardyShift.toLinearMap).mp
    TauCeti.norm_hardyShift_apply f g

private lemma hardyBasis_repr_shiftSub_zero (ζ : ℂ) (g : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (shiftSub ζ g) 0 = -ζ * TauCeti.hardyBasis.repr g 0 := by
  rw [shiftSub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, HilbertBasis.repr_apply_apply,
    inner_hardyBasis_zero_hardyShift, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hardyBasis_repr_shiftSub_succ (ζ : ℂ) (g : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (shiftSub ζ g) (k + 1) =
      TauCeti.hardyBasis.repr g k - ζ * TauCeti.hardyBasis.repr g (k + 1) := by
  rw [shiftSub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, TauCeti.hardyBasis_repr,
    TauCeti.coe_hardyShift_apply, TauCeti.fourierCoeff_fourierLp_smul,
    show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ← TauCeti.hardyBasis_repr,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

private lemma eq_zero_of_shiftSub_eq_zero {ζ : ℂ} {g : TauCeti.HardySpace}
    (hg : shiftSub ζ g = 0) : g = 0 := by
  have heq : TauCeti.hardyShift g = ζ • g := sub_eq_zero.mp hg
  by_cases hlt : ‖ζ‖ < 1
  · have hnorm : ‖g‖ = ‖ζ‖ * ‖g‖ := by
      calc ‖g‖ = ‖TauCeti.hardyShift g‖ := (TauCeti.norm_hardyShift_apply g).symm
        _ = ‖ζ • g‖ := by rw [heq]
        _ = ‖ζ‖ * ‖g‖ := norm_smul ζ g
    have hmul : (1 - ‖ζ‖) * ‖g‖ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · exact norm_eq_zero.mp h2
  · push Not at hlt
    refine (TauCeti.HardySpace.eqOn_diskFunction_zero_iff g).mp fun w hw ↦ ?_
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hwζ : w - ζ ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hw1]
    have h0 : (shiftSub ζ g).diskFunction w = 0 := by rw [hg, TauCeti.HardySpace.diskFunction_zero]
    rw [diskFunction_shiftSub ζ g hw1, mul_eq_zero] at h0
    exact h0.resolve_left hwζ

private lemma eq_zero_of_smul_hardyBasis_add_shiftSub_eq_zero {ζ : ℂ}
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) {c : ℂ} {g : TauCeti.HardySpace}
    (h : c • TauCeti.hardyBasis 0 + shiftSub ζ g = 0) : c = 0 ∧ g = 0 := by
  have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
  have hc : c = 0 := by
    by_cases hlt : ‖ζ‖ < 1
    · have h0 := congrArg (fun f : TauCeti.HardySpace ↦ f.diskFunction ζ) h
      rw [TauCeti.HardySpace.diskFunction_add _ _ hlt,
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
        pow_zero, mul_one, diskFunction_shiftSub ζ g hlt, sub_self, zero_mul, add_zero,
        TauCeti.HardySpace.diskFunction_zero] at h0
      exact h0
    · push Not at hlt
      have hnormζ : ‖ζ‖ = 1 := le_antisymm hζ1 hlt
      have hbound : ∀ r : ℝ, 0 < r → r < 1 → ‖c‖ ≤ Real.sqrt (1 - r) * ‖g‖ := by
        intro r hr0 hr1
        have hrz : ‖(r : ℂ) * ζ‖ < 1 := by
          rw [norm_mul, Complex.norm_of_nonneg hr0.le, hnormζ, mul_one]; exact hr1
        have h0 := congrArg (fun f : TauCeti.HardySpace ↦ f.diskFunction ((r : ℂ) * ζ)) h
        rw [TauCeti.HardySpace.diskFunction_add _ _ hrz,
          TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
          pow_zero, mul_one, diskFunction_shiftSub ζ g hrz,
          TauCeti.HardySpace.diskFunction_zero] at h0
        have hceq : c = ((1 - r : ℝ) : ℂ) * ζ * g.diskFunction ((r : ℂ) * ζ) := by
          push_cast; linear_combination h0
        have hle1 : ‖c‖ ≤ (1 - r) * (‖g‖ / Real.sqrt (1 - r ^ 2)) := by
          calc ‖c‖ = ‖((1 - r : ℝ) : ℂ) * ζ * g.diskFunction ((r : ℂ) * ζ)‖ := by rw [hceq]
            _ = (1 - r) * ‖g.diskFunction ((r : ℂ) * ζ)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith), hnormζ, mul_one]
            _ ≤ (1 - r) * (‖g‖ / Real.sqrt (1 - ‖(r : ℂ) * ζ‖ ^ 2)) := by
              gcongr; exact g.norm_diskFunction_le hrz
            _ = (1 - r) * (‖g‖ / Real.sqrt (1 - r ^ 2)) := by
              rw [norm_mul, Complex.norm_of_nonneg hr0.le, hnormζ, mul_one]
        have h1mr : 0 < 1 - r := by linarith
        have h1pr : 1 ≤ 1 + r := by linarith
        have hsq : Real.sqrt (1 - r ^ 2) = Real.sqrt (1 - r) * Real.sqrt (1 + r) := by
          rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.sqrt_mul h1mr.le]
        have hs1 : 1 ≤ Real.sqrt (1 + r) := by
          simpa using Real.sqrt_le_sqrt (x := 1) (y := 1 + r) h1pr
        have hspos : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr h1mr
        calc ‖c‖ ≤ (1 - r) * (‖g‖ / Real.sqrt (1 - r ^ 2)) := hle1
          _ = Real.sqrt (1 - r) * (‖g‖ / Real.sqrt (1 + r)) := by
            rw [hsq]
            field_simp [hspos.ne', (zero_lt_one.trans_le hs1).ne']
            rw [Real.sq_sqrt h1mr.le]
            ring
          _ ≤ Real.sqrt (1 - r) * ‖g‖ := by
            gcongr
            exact div_le_self (norm_nonneg g) hs1
      have hlim : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - r) * ‖g‖) (𝓝[<] 1) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
          have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).mono_left nhdsWithin_le_nhds
          rwa [sub_self] at ht
        simpa using (h1.sqrt.mul_const ‖g‖)
      have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖c‖ ≤ Real.sqrt (1 - r) * ‖g‖ :=
        eventually_of_mem (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))) fun r hr ↦ hbound r hr.1 hr.2
      have hle0 : ‖c‖ ≤ 0 := ge_of_tendsto hlim hev
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg c))
  refine ⟨hc, eq_zero_of_shiftSub_eq_zero (ζ := ζ) ?_⟩
  rw [hc, zero_smul, zero_add] at h
  exact h

/-- A Hardy function `f` has a finite local Dirichlet integral at `ζ : ℂ` if `f` admits a
decomposition `f = c • 1 + (S - ζ I) g` for some `c : ℂ` and `g : TauCeti.HardySpace`. -/
@[expose] def HasLocalDirichlet (ζ : ℂ) (f : TauCeti.HardySpace) : Prop :=
  ∃ (c : ℂ) (g : TauCeti.HardySpace),
    f = c • TauCeti.hardyBasis 0 +
      (TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace) g

/-- Definitional unfolding of `HasLocalDirichlet`. -/
theorem hasLocalDirichlet_def (ζ : ℂ) (f : TauCeti.HardySpace) :
    HasLocalDirichlet ζ f =
      ∃ (c : ℂ) (g : TauCeti.HardySpace),
        f = c • TauCeti.hardyBasis 0 +
          (TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace) g :=
  rfl

/-- Uniqueness of the local Dirichlet decomposition `f = c • 1 + (S - ζ I) g` for every
`ζ ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem eq_of_hasLocalDirichlet {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {c₁ c₂ : ℂ} {g₁ g₂ : TauCeti.HardySpace}
    (h : c₁ • TauCeti.hardyBasis 0 +
          (TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace) g₁ =
        c₂ • TauCeti.hardyBasis 0 +
          (TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace) g₂) :
    c₁ = c₂ ∧ g₁ = g₂ := by
  have hdiff : (c₁ - c₂) • TauCeti.hardyBasis 0 + shiftSub ζ (g₁ - g₂) = 0 := by
    have h1 : (c₁ - c₂) • TauCeti.hardyBasis 0 + shiftSub ζ (g₁ - g₂) =
        (c₁ • TauCeti.hardyBasis 0 + shiftSub ζ g₁) -
          (c₂ • TauCeti.hardyBasis 0 + shiftSub ζ g₂) := by
      rw [map_sub]
      module
    rw [h1, sub_eq_zero.mpr h]
  obtain ⟨hc, hg⟩ := eq_zero_of_smul_hardyBasis_add_shiftSub_eq_zero hζ hdiff
  exact ⟨sub_eq_zero.mp hc, sub_eq_zero.mp hg⟩

/-- The boundary/interior value `c` in `f = c • 1 + (S - ζ I) g` when `HasLocalDirichlet ζ f`
holds, and `0` otherwise. -/
def dirichletEval (ζ : ℂ) (f : TauCeti.HardySpace) : ℂ := by
  classical
  exact if h : HasLocalDirichlet ζ f then Classical.choose h else 0

/-- The local Dirichlet difference quotient `g = (f - f(ζ)) / (z - ζ)` in `f = c • 1 + (S - ζ I) g`
when `HasLocalDirichlet ζ f` holds, and `0` otherwise. -/
def dirichletQuotient (ζ : ℂ) (f : TauCeti.HardySpace) : TauCeti.HardySpace := by
  classical
  exact if h : HasLocalDirichlet ζ f then Classical.choose (Classical.choose_spec h) else 0

/-- The local Dirichlet integral `D_ζ(f) ∈ ℝ≥0∞`, equal to `‖dirichletQuotient ζ f‖^2` when
`HasLocalDirichlet ζ f` holds and `⊤` otherwise. -/
def localDirichletIntegral (ζ : ℂ) (f : TauCeti.HardySpace) : ℝ≥0∞ := by
  classical
  exact if HasLocalDirichlet ζ f then ENNReal.ofReal (‖dirichletQuotient ζ f‖ ^ 2) else ⊤

/-- Specification of `dirichletEval` and `dirichletQuotient` when `HasLocalDirichlet ζ f` holds. -/
theorem dirichletEval_spec {ζ : ℂ} {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    f = dirichletEval ζ f • TauCeti.hardyBasis 0 +
      (TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace)
        (dirichletQuotient ζ f) := by
  unfold dirichletEval dirichletQuotient
  split_ifs
  exact Classical.choose_spec (Classical.choose_spec h)

/-- Characterization of `dirichletEval` from any decomposition `f = c • 1 + (S - ζ I) g` for
`ζ ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem dirichletEval_eq_of_eq {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f : TauCeti.HardySpace} {c : ℂ} {g : TauCeti.HardySpace}
    (h : f = c • TauCeti.hardyBasis 0 +
      (TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace) g) :
    dirichletEval ζ f = c :=
  (eq_of_hasLocalDirichlet hζ ((dirichletEval_spec ⟨c, g, h⟩).symm.trans h)).1

/-- Characterization of `dirichletQuotient` from any decomposition `f = c • 1 + (S - ζ I) g` for
`ζ ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem dirichletQuotient_eq_of_eq {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f : TauCeti.HardySpace} {c : ℂ} {g : TauCeti.HardySpace}
    (h : f = c • TauCeti.hardyBasis 0 +
      (TauCeti.hardyShift - ζ • ContinuousLinearMap.id ℂ TauCeti.HardySpace) g) :
    dirichletQuotient ζ f = g :=
  (eq_of_hasLocalDirichlet hζ ((dirichletEval_spec ⟨c, g, h⟩).symm.trans h)).2

/-- `localDirichletIntegral ζ f < ⊤` holds if and only if `HasLocalDirichlet ζ f`. -/
@[simp, grind =]
theorem localDirichletIntegral_lt_top_iff {ζ : ℂ} {f : TauCeti.HardySpace} :
    localDirichletIntegral ζ f < ⊤ ↔ HasLocalDirichlet ζ f := by
  unfold localDirichletIntegral
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Finite value of `localDirichletIntegral` when `HasLocalDirichlet ζ f` holds. -/
theorem localDirichletIntegral_eq_ofReal {ζ : ℂ} {f : TauCeti.HardySpace}
    (h : HasLocalDirichlet ζ f) :
    localDirichletIntegral ζ f = ENNReal.ofReal (‖dirichletQuotient ζ f‖ ^ 2) := by
  unfold localDirichletIntegral
  split_ifs
  rfl

/-- Infinite value of `localDirichletIntegral` when `¬HasLocalDirichlet ζ f`. -/
theorem localDirichletIntegral_eq_top {ζ : ℂ} {f : TauCeti.HardySpace}
    (h : ¬HasLocalDirichlet ζ f) :
    localDirichletIntegral ζ f = ⊤ := by
  unfold localDirichletIntegral
  split_ifs
  rfl

/-- Real value of `localDirichletIntegral` when `HasLocalDirichlet ζ f` holds. -/
theorem toReal_localDirichletIntegral {ζ : ℂ} {f : TauCeti.HardySpace}
    (h : HasLocalDirichlet ζ f) :
    (localDirichletIntegral ζ f).toReal = ‖dirichletQuotient ζ f‖ ^ 2 := by
  rw [localDirichletIntegral_eq_ofReal h, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The zero Hardy function has a local Dirichlet integral at every point `ζ : ℂ`. -/
theorem hasLocalDirichlet_zero (ζ : ℂ) : HasLocalDirichlet ζ 0 :=
  ⟨0, 0, by simp⟩

@[simp]
theorem dirichletEval_zero {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    dirichletEval ζ 0 = 0 :=
  dirichletEval_eq_of_eq hζ (g := 0) (by simp)

@[simp]
theorem dirichletQuotient_zero {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    dirichletQuotient ζ 0 = 0 :=
  dirichletQuotient_eq_of_eq hζ (c := 0) (by simp)

@[simp]
theorem localDirichletIntegral_zero {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    localDirichletIntegral ζ 0 = 0 := by
  rw [localDirichletIntegral_eq_ofReal (hasLocalDirichlet_zero ζ), dirichletQuotient_zero hζ]
  simp

private lemma add_decomp {ζ : ℂ} {f₁ f₂ : TauCeti.HardySpace}
    (h₁ : HasLocalDirichlet ζ f₁) (h₂ : HasLocalDirichlet ζ f₂) :
    f₁ + f₂ = (dirichletEval ζ f₁ + dirichletEval ζ f₂) • TauCeti.hardyBasis 0 +
      shiftSub ζ (dirichletQuotient ζ f₁ + dirichletQuotient ζ f₂) := by
  rw [add_smul, map_add]
  calc f₁ + f₂ = (dirichletEval ζ f₁ • TauCeti.hardyBasis 0 + shiftSub ζ (dirichletQuotient ζ f₁)) +
        (dirichletEval ζ f₂ • TauCeti.hardyBasis 0 + shiftSub ζ (dirichletQuotient ζ f₂)) := by
          rw [← dirichletEval_spec h₁, ← dirichletEval_spec h₂]
    _ = _ := by abel

/-- `HasLocalDirichlet ζ` is closed under addition. -/
theorem HasLocalDirichlet.add {ζ : ℂ} {f₁ f₂ : TauCeti.HardySpace}
    (h₁ : HasLocalDirichlet ζ f₁) (h₂ : HasLocalDirichlet ζ f₂) :
    HasLocalDirichlet ζ (f₁ + f₂) :=
  ⟨dirichletEval ζ f₁ + dirichletEval ζ f₂,
    dirichletQuotient ζ f₁ + dirichletQuotient ζ f₂, add_decomp h₁ h₂⟩

theorem dirichletEval_add {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f₁ f₂ : TauCeti.HardySpace} (h₁ : HasLocalDirichlet ζ f₁) (h₂ : HasLocalDirichlet ζ f₂) :
    dirichletEval ζ (f₁ + f₂) = dirichletEval ζ f₁ + dirichletEval ζ f₂ :=
  dirichletEval_eq_of_eq hζ (g := dirichletQuotient ζ f₁ + dirichletQuotient ζ f₂)
    (add_decomp h₁ h₂)

theorem dirichletQuotient_add {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f₁ f₂ : TauCeti.HardySpace} (h₁ : HasLocalDirichlet ζ f₁) (h₂ : HasLocalDirichlet ζ f₂) :
    dirichletQuotient ζ (f₁ + f₂) = dirichletQuotient ζ f₁ + dirichletQuotient ζ f₂ :=
  dirichletQuotient_eq_of_eq hζ (c := dirichletEval ζ f₁ + dirichletEval ζ f₂)
    (add_decomp h₁ h₂)

/-- `HasLocalDirichlet ζ` is closed under scalar multiplication. -/
theorem HasLocalDirichlet.smul {ζ : ℂ} (a : ℂ) {f : TauCeti.HardySpace}
    (h : HasLocalDirichlet ζ f) : HasLocalDirichlet ζ (a • f) := by
  refine ⟨a * dirichletEval ζ f, a • dirichletQuotient ζ f, ?_⟩
  rw [mul_smul, map_smul, ← smul_add, ← dirichletEval_spec h]

theorem dirichletEval_smul {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (a : ℂ)
    {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    dirichletEval ζ (a • f) = a * dirichletEval ζ f := by
  refine dirichletEval_eq_of_eq hζ (g := a • dirichletQuotient ζ f) ?_
  rw [mul_smul, map_smul, ← smul_add, ← dirichletEval_spec h]

theorem dirichletQuotient_smul {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (a : ℂ)
    {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    dirichletQuotient ζ (a • f) = a • dirichletQuotient ζ f := by
  refine dirichletQuotient_eq_of_eq hζ (c := a * dirichletEval ζ f) ?_
  rw [mul_smul, map_smul, ← smul_add, ← dirichletEval_spec h]

/-- `HasLocalDirichlet ζ` is closed under negation. -/
theorem HasLocalDirichlet.neg {ζ : ℂ} {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    HasLocalDirichlet ζ (-f) := by
  rw [← neg_one_smul ℂ f]
  exact h.smul (-1)

theorem dirichletEval_neg {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    dirichletEval ζ (-f) = -dirichletEval ζ f := by
  rw [← neg_one_smul ℂ f, dirichletEval_smul hζ (-1) h, neg_one_mul]

theorem dirichletQuotient_neg {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    dirichletQuotient ζ (-f) = -dirichletQuotient ζ f := by
  rw [← neg_one_smul ℂ f, dirichletQuotient_smul hζ (-1) h, neg_one_smul ℂ (dirichletQuotient ζ f)]

/-- `HasLocalDirichlet ζ` is closed under subtraction. -/
theorem HasLocalDirichlet.sub {ζ : ℂ} {f₁ f₂ : TauCeti.HardySpace}
    (h₁ : HasLocalDirichlet ζ f₁) (h₂ : HasLocalDirichlet ζ f₂) :
    HasLocalDirichlet ζ (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem dirichletEval_sub {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f₁ f₂ : TauCeti.HardySpace} (h₁ : HasLocalDirichlet ζ f₁) (h₂ : HasLocalDirichlet ζ f₂) :
    dirichletEval ζ (f₁ - f₂) = dirichletEval ζ f₁ - dirichletEval ζ f₂ := by
  rw [sub_eq_add_neg, dirichletEval_add hζ h₁ h₂.neg, dirichletEval_neg hζ h₂, sub_eq_add_neg]

theorem dirichletQuotient_sub {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f₁ f₂ : TauCeti.HardySpace} (h₁ : HasLocalDirichlet ζ f₁) (h₂ : HasLocalDirichlet ζ f₂) :
    dirichletQuotient ζ (f₁ - f₂) = dirichletQuotient ζ f₁ - dirichletQuotient ζ f₂ := by
  rw [sub_eq_add_neg, dirichletQuotient_add hζ h₁ h₂.neg, dirichletQuotient_neg hζ h₂,
    sub_eq_add_neg]

/-- Every `f : TauCeti.HardySpace` has a finite local Dirichlet integral at every interior point
`ζ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem hasLocalDirichlet_of_mem_ball {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1)
    (f : TauCeti.HardySpace) : HasLocalDirichlet ζ f := by
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  let f₀ : TauCeti.HardySpace := f - f.diskFunction ζ • TauCeti.hardyBasis 0
  have hf₀ : f₀.diskFunction ζ = 0 := by
    dsimp only [f₀]
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (f.diskFunction ζ • TauCeti.hardyBasis 0),
      TauCeti.HardySpace.diskFunction_add _ _ hζ1, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero]
    ring
  obtain ⟨g, hg, -⟩ :=
    TauCeti.exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero f₀ hζ hf₀
  refine ⟨f.diskFunction ζ, g, ?_⟩
  have hsub : shiftSub ζ g = f - f.diskFunction ζ • TauCeti.hardyBasis 0 := hg
  calc f = (f - f.diskFunction ζ • TauCeti.hardyBasis 0) +
          f.diskFunction ζ • TauCeti.hardyBasis 0 := by abel
    _ = f.diskFunction ζ • TauCeti.hardyBasis 0 + shiftSub ζ g := by rw [← hsub, add_comm]

/-- At an interior point `ζ ∈ Metric.ball (0 : ℂ) 1`, `dirichletEval ζ f` agrees with the
holomorphic disk function `f.diskFunction ζ`. -/
theorem dirichletEval_of_mem_ball {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1)
    (f : TauCeti.HardySpace) : dirichletEval ζ f = f.diskFunction ζ := by
  have h := hasLocalDirichlet_of_mem_ball hζ f
  have h0 := congrArg (fun x : TauCeti.HardySpace ↦ x.diskFunction ζ) (dirichletEval_spec h)
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  rw [TauCeti.HardySpace.diskFunction_add _ _ hζ1, TauCeti.HardySpace.diskFunction_smul,
    TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
    diskFunction_shiftSub ζ (dirichletQuotient ζ f) hζ1, sub_self, zero_mul, add_zero] at h0
  exact h0.symm

private lemma hardyShift_decomp {ζ : ℂ} {f : TauCeti.HardySpace}
    (h : HasLocalDirichlet ζ f) :
    TauCeti.hardyShift f =
      (ζ * dirichletEval ζ f) • TauCeti.hardyBasis 0 +
        shiftSub ζ (f + ζ • dirichletQuotient ζ f) := by
  have hid : TauCeti.hardyShift f = shiftSub ζ f + ζ • f := by
    rw [shiftSub_apply, sub_add_cancel]
  rw [hid, map_add, map_smul, mul_smul]
  nth_rw 2 [dirichletEval_spec h]
  rw [smul_add]
  abel

/-- Shifting by `TauCeti.hardyShift` preserves `HasLocalDirichlet ζ`. -/
theorem hasLocalDirichlet_hardyShift {ζ : ℂ} {f : TauCeti.HardySpace}
    (h : HasLocalDirichlet ζ f) : HasLocalDirichlet ζ (TauCeti.hardyShift f) :=
  ⟨ζ * dirichletEval ζ f, f + ζ • dirichletQuotient ζ f, hardyShift_decomp h⟩

/-- For `ζ ∈ Metric.closedBall (0 : ℂ) 1`, `TauCeti.hardyShift f` has finite local Dirichlet
integral at `ζ` if and only if `f` does. -/
theorem hasLocalDirichlet_hardyShift_iff {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    (f : TauCeti.HardySpace) :
    HasLocalDirichlet ζ (TauCeti.hardyShift f) ↔ HasLocalDirichlet ζ f := by
  refine ⟨fun hS ↦ ?_, hasLocalDirichlet_hardyShift⟩
  by_cases h0 : ζ = 0
  · subst h0
    exact hasLocalDirichlet_of_mem_ball (Metric.mem_ball_self zero_lt_one) f
  · have hζf : ζ • f = TauCeti.hardyShift f - shiftSub ζ f := by
      rw [shiftSub_apply, sub_sub_cancel]
    have hmul : HasLocalDirichlet ζ (ζ • f) := by
      rw [hζf]
      refine ⟨dirichletEval ζ (TauCeti.hardyShift f),
        dirichletQuotient ζ (TauCeti.hardyShift f) - f, ?_⟩
      rw [map_sub]
      calc TauCeti.hardyShift f - shiftSub ζ f
          = (dirichletEval ζ (TauCeti.hardyShift f) • TauCeti.hardyBasis 0 +
              shiftSub ζ (dirichletQuotient ζ (TauCeti.hardyShift f))) - shiftSub ζ f := by
            rw [← dirichletEval_spec hS]
        _ = dirichletEval ζ (TauCeti.hardyShift f) • TauCeti.hardyBasis 0 +
              (shiftSub ζ (dirichletQuotient ζ (TauCeti.hardyShift f)) - shiftSub ζ f) := by abel
    have hinv := hmul.smul ζ⁻¹
    rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at hinv

theorem dirichletEval_hardyShift {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    dirichletEval ζ (TauCeti.hardyShift f) = ζ * dirichletEval ζ f :=
  dirichletEval_eq_of_eq hζ (g := f + ζ • dirichletQuotient ζ f) (hardyShift_decomp h)

theorem dirichletQuotient_hardyShift {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    dirichletQuotient ζ (TauCeti.hardyShift f) = f + ζ • dirichletQuotient ζ f :=
  dirichletQuotient_eq_of_eq hζ (c := ζ * dirichletEval ζ f) (hardyShift_decomp h)

private lemma dirichletQuotient_hardyShift_eq_orthogonal_sum {ζ : ℂ}
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    dirichletQuotient ζ (TauCeti.hardyShift f) =
      dirichletEval ζ f • TauCeti.hardyBasis 0 + TauCeti.hardyShift (dirichletQuotient ζ f) := by
  rw [dirichletQuotient_hardyShift hζ h]
  nth_rw 1 [dirichletEval_spec h]
  rw [shiftSub_apply]
  abel

/-- Pointwise inner-product identity for local Dirichlet quotients under `TauCeti.hardyShift`:
`⟪D_ζ(S f), D_ζ(S g)⟫ = conj(f(ζ)) g(ζ) + ⟪D_ζ(f), D_ζ(g)⟫`. -/
theorem inner_dirichletQuotient_hardyShift {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f g : TauCeti.HardySpace} (hf : HasLocalDirichlet ζ f) (hg : HasLocalDirichlet ζ g) :
    ⟪dirichletQuotient ζ (TauCeti.hardyShift f),
      dirichletQuotient ζ (TauCeti.hardyShift g)⟫_ℂ =
      starRingEnd ℂ (dirichletEval ζ f) * dirichletEval ζ g +
        ⟪dirichletQuotient ζ f, dirichletQuotient ζ g⟫_ℂ := by
  rw [dirichletQuotient_hardyShift_eq_orthogonal_sum hζ hf,
    dirichletQuotient_hardyShift_eq_orthogonal_sum hζ hg,
    inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
    inner_smul_left (𝕜 := ℂ), inner_hardyBasis_zero_hardyShift,
    inner_smul_right (𝕜 := ℂ), inner_eq_zero_symm.mp (inner_hardyBasis_zero_hardyShift _),
    inner_self_eq_one_of_norm_eq_one (TauCeti.hardyBasis.orthonormal.1 0),
    inner_hardyShift_map]
  simp only [mul_one, mul_zero, add_zero, zero_add]

/-- Pointwise squared-norm identity for local Dirichlet quotients under `TauCeti.hardyShift`:
`‖D_ζ(S f)‖^2 = ‖f(ζ)‖^2 + ‖D_ζ(f)‖^2`. -/
theorem norm_dirichletQuotient_hardyShift_sq {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    ‖dirichletQuotient ζ (TauCeti.hardyShift f)‖ ^ 2 =
      ‖dirichletEval ζ f‖ ^ 2 + ‖dirichletQuotient ζ f‖ ^ 2 := by
  have hid := inner_dirichletQuotient_hardyShift hζ h h
  have hre := congrArg RCLike.re hid
  simp only [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex, Complex.ofReal_re, map_add,
    Complex.conj_mul', ← Complex.ofReal_pow] at hre
  norm_cast at hre

/-- Every Hardy basis vector `TauCeti.hardyBasis n` has a finite local Dirichlet integral at every
`ζ : ℂ`. -/
theorem hasLocalDirichlet_hardyBasis (ζ : ℂ) (n : ℕ) :
    HasLocalDirichlet ζ (TauCeti.hardyBasis n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    rw [← TauCeti.hardyShift_hardyBasis]
    exact hasLocalDirichlet_hardyShift ih

@[simp]
theorem dirichletEval_hardyBasis {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (n : ℕ) :
    dirichletEval ζ (TauCeti.hardyBasis n) = ζ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact dirichletEval_eq_of_eq hζ (c := 1) (g := 0) (by simp)
  | succ n ih =>
    rw [← TauCeti.hardyShift_hardyBasis,
      dirichletEval_hardyShift hζ (hasLocalDirichlet_hardyBasis ζ n), ih, pow_succ']

theorem dirichletQuotient_hardyBasis {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (n : ℕ) :
    dirichletQuotient ζ (TauCeti.hardyBasis n) =
      ∑ i ∈ Finset.range n, ζ ^ (n - 1 - i) • TauCeti.hardyBasis i := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact dirichletQuotient_eq_of_eq hζ (c := 1) (g := 0) (by simp)
  | succ n ih =>
    rw [← TauCeti.hardyShift_hardyBasis,
      dirichletQuotient_hardyShift hζ (hasLocalDirichlet_hardyBasis ζ n),
      ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul,
      Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    rw [smul_smul, ← pow_succ', show n - 1 - i + 1 = n - i by omega]

private lemma reproducingKernel_decomp (w : Metric.ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    TauCeti.HardySpace.reproducingKernel w =
      (1 - starRingEnd ℂ (w : ℂ) * ζ)⁻¹ • TauCeti.hardyBasis 0 +
        shiftSub ζ ((starRingEnd ℂ (w : ℂ) / (1 - starRingEnd ℂ (w : ℂ) * ζ)) •
          TauCeti.HardySpace.reproducingKernel w) := by
  have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
  have hwζ_norm : ‖starRingEnd ℂ (w : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg (w : ℂ), norm_nonneg ζ]
  have h1wζ : 1 - starRingEnd ℂ (w : ℂ) * ζ ≠ 0 := by
    intro h0
    have h1 := sub_eq_zero.mp h0
    rw [← h1, norm_one] at hwζ_norm
    exact lt_irrefl 1 hwζ_norm
  let rhs : TauCeti.HardySpace :=
    (1 - starRingEnd ℂ (w : ℂ) * ζ)⁻¹ • TauCeti.hardyBasis 0 +
      shiftSub ζ ((starRingEnd ℂ (w : ℂ) / (1 - starRingEnd ℂ (w : ℂ) * ζ)) •
        TauCeti.HardySpace.reproducingKernel w)
  refine sub_eq_zero.mp ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1wz : 1 - starRingEnd ℂ (w : ℂ) * z ≠ 0 := by
    intro h0
    have h1 := sub_eq_zero.mp h0
    have hnorm : ‖starRingEnd ℂ (w : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg (w : ℂ), norm_nonneg z]
    rw [← h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hrhs : rhs.diskFunction z =
      (1 - starRingEnd ℂ (w : ℂ) * ζ)⁻¹ * 1 +
        (z - ζ) * ((starRingEnd ℂ (w : ℂ) / (1 - starRingEnd ℂ (w : ℂ) * ζ)) *
          (1 - starRingEnd ℂ (w : ℂ) * z)⁻¹) := by
    dsimp only [rhs]
    rw [TauCeti.HardySpace.diskFunction_add _ _ hz1,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, diskFunction_shiftSub ζ _ hz1,
      TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_reproducingKernel w hz1]
  have heq : (TauCeti.HardySpace.reproducingKernel w).diskFunction z = rhs.diskFunction z := by
    rw [TauCeti.HardySpace.diskFunction_reproducingKernel w hz1, hrhs]
    field_simp [h1wζ, h1wz]
    ring
  rw [sub_eq_add_neg, ← neg_one_smul ℂ rhs, TauCeti.HardySpace.diskFunction_add _ _ hz1,
    TauCeti.HardySpace.diskFunction_smul rhs (-1 : ℂ), heq]
  simp

/-- The Szegő reproducing kernel `reproducingKernel w` has a finite local Dirichlet integral at
every `ζ ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem hasLocalDirichlet_reproducingKernel (w : Metric.ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    HasLocalDirichlet ζ (TauCeti.HardySpace.reproducingKernel w) :=
  ⟨_, _, reproducingKernel_decomp w hζ⟩

theorem dirichletEval_reproducingKernel (w : Metric.ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    dirichletEval ζ (TauCeti.HardySpace.reproducingKernel w) =
      (1 - starRingEnd ℂ (w : ℂ) * ζ)⁻¹ :=
  dirichletEval_eq_of_eq hζ (reproducingKernel_decomp w hζ)

theorem dirichletQuotient_reproducingKernel (w : Metric.ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    dirichletQuotient ζ (TauCeti.HardySpace.reproducingKernel w) =
      (starRingEnd ℂ (w : ℂ) / (1 - starRingEnd ℂ (w : ℂ) * ζ)) •
        TauCeti.HardySpace.reproducingKernel w :=
  dirichletQuotient_eq_of_eq hζ (reproducingKernel_decomp w hζ)

section BoundaryAndNontangential

private lemma ae_toCircle_sub_ne_zero (ζ : ℂ) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (AddCircle.toCircle t : ℂ) - ζ ≠ 0 := by
  rw [ae_iff]
  simp only [not_not, sub_eq_zero]
  by_cases h : ∃ t₀ : UnitAddCircle, (AddCircle.toCircle t₀ : ℂ) = ζ
  · obtain ⟨t₀, ht₀⟩ := h
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton t₀)
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (ht.trans ht₀.symm))
  · have hemp : {t : UnitAddCircle | (AddCircle.toCircle t : ℂ) = ζ} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ h ⟨t, ht⟩
    rw [hemp, measure_empty]

private lemma coe_hardyBasis_zero_ae :
    (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun _ ↦ (1 : ℂ) := by
  rw [TauCeti.coe_hardyBasis 0, Nat.cast_zero, coe_fourierBasis]
  filter_upwards [coeFn_fourierLp (T := 1) 2 (0 : ℤ)] with t ht
  rw [ht, fourier_zero]

/-- If `f` has a finite local Dirichlet integral at `ζ ∈ Metric.sphere (0 : ℂ) 1`
(`HasLocalDirichlet ζ f`), then its holomorphic disk function `f.diskFunction` admits the
nontangential limit `dirichletEval ζ f` at `ζ`. -/
theorem hasNontangentialLimit_of_hasLocalDirichlet {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    {f : TauCeti.HardySpace} (h : HasLocalDirichlet ζ f) :
    Complex.HasNontangentialLimit f.diskFunction ζ (dirichletEval ζ f) := by
  rw [Complex.hasNontangentialLimit_iff]
  intro M hM
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hM0 : 0 ≤ M := (zero_lt_one.trans hM).le
  let c : ℂ := dirichletEval ζ f
  let g : TauCeti.HardySpace := dirichletQuotient ζ f
  have hspec : f = c • TauCeti.hardyBasis 0 + shiftSub ζ g := dirichletEval_spec h
  have hbound : ∀ w ∈ Complex.stolzRegion ζ M,
      ‖f.diskFunction w - c‖ ≤ M * ‖g‖ * Real.sqrt ‖w - ζ‖ := by
    intro w hw
    rw [Complex.mem_stolzRegion_iff] at hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
    have hw_stolz : ‖ζ - w‖ < M * (1 - ‖w‖) := hw.2
    have hfw : f.diskFunction w - c = (w - ζ) * g.diskFunction w := by
      have h0 := congrArg (fun u : TauCeti.HardySpace ↦ u.diskFunction w) hspec
      rw [TauCeti.HardySpace.diskFunction_add _ _ hw1,
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
        pow_zero, mul_one, diskFunction_shiftSub ζ g hw1] at h0
      linear_combination h0
    have hg_le : ‖g.diskFunction w‖ ≤ ‖g‖ / Real.sqrt (1 - ‖w‖ ^ 2) :=
      g.norm_diskFunction_le hw1
    have h1mw : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
    have h1pw : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
    have hs_ge : Real.sqrt (1 - ‖w‖) ≤ Real.sqrt (1 - ‖w‖ ^ 2) := by
      rw [show 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) by ring]
      exact Real.sqrt_le_sqrt (le_mul_of_one_le_right h1mw.le h1pw)
    have hs_pos : 0 < Real.sqrt (1 - ‖w‖) := Real.sqrt_pos.mpr h1mw
    have hdiv_le : (1 - ‖w‖) / Real.sqrt (1 - ‖w‖ ^ 2) ≤ Real.sqrt (1 - ‖w‖) := by
      calc (1 - ‖w‖) / Real.sqrt (1 - ‖w‖ ^ 2)
          ≤ (1 - ‖w‖) / Real.sqrt (1 - ‖w‖) :=
            div_le_div_of_nonneg_left h1mw.le hs_pos hs_ge
        _ = Real.sqrt (1 - ‖w‖) := by
            rw [div_eq_iff hs_pos.ne', Real.mul_self_sqrt h1mw.le]
    have h1mw_le : 1 - ‖w‖ ≤ ‖w - ζ‖ := by
      have hsub := norm_sub_norm_le ζ w
      rw [hζ1, norm_sub_rev] at hsub
      exact hsub
    have hsqrt_le : Real.sqrt (1 - ‖w‖) ≤ Real.sqrt ‖w - ζ‖ := Real.sqrt_le_sqrt h1mw_le
    calc ‖f.diskFunction w - c‖
        = ‖w - ζ‖ * ‖g.diskFunction w‖ := by rw [hfw, norm_mul]
      _ ≤ (M * (1 - ‖w‖)) * (‖g‖ / Real.sqrt (1 - ‖w‖ ^ 2)) := by
          rw [norm_sub_rev w ζ]
          exact mul_le_mul hw_stolz.le hg_le (norm_nonneg _) (mul_nonneg hM0 h1mw.le)
      _ = M * ‖g‖ * ((1 - ‖w‖) / Real.sqrt (1 - ‖w‖ ^ 2)) := by ring
      _ ≤ M * ‖g‖ * Real.sqrt (1 - ‖w‖) :=
          mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg hM0 (norm_nonneg g))
      _ ≤ M * ‖g‖ * Real.sqrt ‖w - ζ‖ :=
          mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hM0 (norm_nonneg g))
  have hlim : Tendsto (fun w : ℂ ↦ M * ‖g‖ * Real.sqrt ‖w - ζ‖)
      (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 0) := by
    have hsub : Tendsto (fun w : ℂ ↦ w - ζ) (𝓝[Complex.stolzRegion ζ M] ζ) (𝓝 0) := by
      have ht : Tendsto (fun w : ℂ ↦ w - ζ) (𝓝 ζ) (𝓝 (ζ - ζ)) :=
        (tendsto_id (x := 𝓝 ζ)).sub tendsto_const_nhds
      rw [sub_self] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    simpa only [norm_zero, Real.sqrt_zero, mul_zero] using
      (hsub.norm.sqrt.const_mul (M * ‖g‖))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact hbound w hw

/-- For `HasLocalDirichlet ζ f`, the boundary `L²(𝕋)` function of `dirichletQuotient ζ f` equals
`(f(e^{it}) - dirichletEval ζ f) / (e^{it} - ζ)` almost everywhere on `𝕋`. -/
theorem ae_dirichletQuotient_eq_div {ζ : ℂ} {f : TauCeti.HardySpace}
    (h : HasLocalDirichlet ζ f) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (dirichletQuotient ζ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t - dirichletEval ζ f) /
          ((AddCircle.toCircle t : ℂ) - ζ) := by
  let c : ℂ := dirichletEval ζ f
  let g : TauCeti.HardySpace := dirichletQuotient ζ f
  have hspec : (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      c • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) +
        ((TauCeti.hardyShift g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
          ζ • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
    have hs := congrArg (fun u : TauCeti.HardySpace ↦
      (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) (dirichletEval_spec h)
    simpa only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_sub] using hs
  have hshift :
      (TauCeti.hardyShift g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ (AddCircle.toCircle t : ℂ) *
          (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t := by
    rw [TauCeti.coe_hardyShift_apply]
    filter_upwards [TauCeti.coeFn_fourierLp_smul (T := 1) 1
      (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))] with t ht
    rw [ht, TauCeti.fourier_apply_eq_coe_toCircle_zpow, zpow_one]
  filter_upwards [ae_toCircle_sub_ne_zero ζ, coe_hardyBasis_zero_ae, hshift,
    Lp.coeFn_add (c • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
      ((TauCeti.hardyShift g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
        ζ • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))),
    Lp.coeFn_smul c (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
    Lp.coeFn_sub (TauCeti.hardyShift g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
      (ζ • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))),
    Lp.coeFn_smul ζ (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))] with
    t hne h0 hs hadd hsm1 hsub hsm2
  have hft : (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
      c + ((AddCircle.toCircle t : ℂ) - ζ) *
        (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t := by
    have h1 := congrArg (fun u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) ↦ u t) hspec
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, h0, mul_one,
      hsub, Pi.sub_apply, hs, hsm2, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    ring
  change (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
    ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t - c) / ((AddCircle.toCircle t : ℂ) - ζ)
  rw [hft, add_sub_cancel_left, mul_div_cancel_left₀ _ hne]

/-- Boundary `L²(𝕋)` integral formula for the finite local Dirichlet integral: for
`HasLocalDirichlet ζ f`, `(localDirichletIntegral ζ f).toReal` equals
`∫ t, ‖(f(e^{it}) - dirichletEval ζ f) / (e^{it} - ζ)‖^2 ∂AddCircle.haarAddCircle`. -/
theorem toReal_localDirichletIntegral_eq_integral {ζ : ℂ} {f : TauCeti.HardySpace}
    (h : HasLocalDirichlet ζ f) :
    (localDirichletIntegral ζ f).toReal =
      ∫ t : UnitAddCircle,
        ‖((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t - dirichletEval ζ f) /
          ((AddCircle.toCircle t : ℂ) - ζ)‖ ^ 2 ∂AddCircle.haarAddCircle (T := 1) := by
  rw [toReal_localDirichletIntegral h, ← Submodule.norm_coe (dirichletQuotient ζ f),
    ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [ae_dirichletQuotient_eq_div h] with t ht
  rw [ht]

/-- If `ζ ∈ Metric.sphere (0 : ℂ) 1` and the boundary quotient
`(f(e^{it}) - c) / (e^{it} - ζ)` belongs to `L²(𝕋)`, then `HasLocalDirichlet ζ f` holds. -/
theorem hasLocalDirichlet_of_memLp_div {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    {f : TauCeti.HardySpace} {c : ℂ}
    (hmem : MemLp (fun t : UnitAddCircle ↦
      ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t - c) /
        ((AddCircle.toCircle t : ℂ) - ζ)) 2 (AddCircle.haarAddCircle (T := 1))) :
    HasLocalDirichlet ζ f := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let g₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := hmem.toLp _
  let hprod : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    fourierLp (T := 1) ∞ 1 • g₀ - ζ • g₀
  have hhprod : hprod = (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
      c • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
    apply Lp.ext
    filter_upwards [ae_toCircle_sub_ne_zero ζ, coe_hardyBasis_zero_ae,
      Lp.coeFn_sub (fourierLp (T := 1) ∞ 1 • g₀) (ζ • g₀),
      TauCeti.coeFn_fourierLp_smul (T := 1) 1 g₀, Lp.coeFn_smul ζ g₀,
      hmem.coeFn_toLp,
      Lp.coeFn_sub (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        (c • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))),
      Lp.coeFn_smul c (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))]
      with t hne h0 hsub1 hfs hsm1 hg0 hsub2 hsm2
    change hprod t = ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
      c • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) t
    rw [hsub1, Pi.sub_apply, hfs, TauCeti.fourier_apply_eq_coe_toCircle_zpow, zpow_one,
      hsm1, Pi.smul_apply, smul_eq_mul, hsub2, Pi.sub_apply, hsm2, Pi.smul_apply, smul_eq_mul,
      h0, mul_one]
    have hg0t : g₀ t = ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t - c) /
        ((AddCircle.toCircle t : ℂ) - ζ) := hg0
    calc (AddCircle.toCircle t : ℂ) * g₀ t - ζ * g₀ t
        = ((AddCircle.toCircle t : ℂ) - ζ) * g₀ t := by ring
      _ = (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t - c := by
          rw [hg0t, mul_div_cancel₀ _ hne]
  have hhprod_mem : hprod ∈ TauCeti.hardySubmodule := by
    rw [hhprod]
    exact TauCeti.hardySubmodule.sub_mem f.property
      (TauCeti.hardySubmodule.smul_mem c (TauCeti.hardyBasis 0).property)
  have hrel : ∀ n : ℤ, n < 0 → fourierCoeff g₀ (n - 1) = ζ * fourierCoeff g₀ n := by
    intro n hn
    have h0 := (TauCeti.mem_hardySubmodule_iff hprod).mp hhprod_mem n hn
    have hcoeff : fourierCoeff hprod n = fourierCoeff g₀ (n - 1) - ζ * fourierCoeff g₀ n := by
      dsimp only [hprod]
      rw [← fourierBasis_repr, map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, fourierBasis_repr, fourierBasis_repr,
        TauCeti.fourierCoeff_fourierLp_smul]
    rw [hcoeff] at h0
    exact sub_eq_zero.mp h0
  have hconst_norm : ∀ k : ℕ, ‖fourierCoeff g₀ (-(k + 1 : ℕ))‖ = ‖fourierCoeff g₀ (-1)‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (-(k + 1 : ℕ) : ℤ) < 0 := by omega
      have hstep := hrel (-(k + 1 : ℕ) : ℤ) hk
      rw [show (-(k + 1 : ℕ) : ℤ) - 1 = (-((k + 1 + 1 : ℕ) : ℤ)) by omega] at hstep
      rw [hstep, norm_mul, hζ1, one_mul, ih]
  have hsumb : Summable fun k : ℕ ↦ ‖fourierCoeff g₀ (-(k + 1 : ℕ))‖ ^ 2 := by
    have hs : Summable fun i : ℤ ↦ ‖fourierCoeff g₀ i‖ ^ 2 :=
      (hasSum_sq_fourierCoeff g₀).summable
    exact hs.comp_injective fun a b hab ↦ by omega
  have hlim0 : Tendsto (fun _ : ℕ ↦ ‖fourierCoeff g₀ (-1)‖ ^ 2) atTop (𝓝 0) := by
    have h1 := hsumb.tendsto_atTop_zero
    simp_rw [hconst_norm] at h1
    exact h1
  have hm1_norm : ‖fourierCoeff g₀ (-1)‖ = 0 := by
    have hsq := tendsto_const_nhds_iff.mp hlim0
    exact sq_eq_zero_iff.mp hsq
  have hg₀_mem : g₀ ∈ TauCeti.hardySubmodule := by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro n hn
    have hneg : n = -(((-n - 1).toNat + 1 : ℕ) : ℤ) := by omega
    rw [hneg, ← norm_eq_zero, hconst_norm, hm1_norm]
  refine ⟨c, ⟨g₀, hg₀_mem⟩, Subtype.ext ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_smul, shiftSub_apply, Submodule.coe_sub,
    TauCeti.coe_hardyShift_apply]
  change (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
    c • (TauCeti.hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) + hprod
  rw [hhprod]
  abel

/-- Boundary characterization of `HasLocalDirichlet` at `ζ ∈ Metric.sphere (0 : ℂ) 1`
(`CH_operators_and_deBR_spaces.tex`, lines 219–220): `f` has a finite local Dirichlet integral
at `ζ` if and only if `f.diskFunction` admits a nontangential limit `c` at `ζ` and the
boundary difference quotient `(f(e^{it}) - c) / (e^{it} - ζ)` belongs to `L²(𝕋)`. -/
theorem hasLocalDirichlet_iff_hasNontangentialLimit_memLp {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (f : TauCeti.HardySpace) :
    HasLocalDirichlet ζ f ↔
      ∃ c : ℂ, Complex.HasNontangentialLimit f.diskFunction ζ c ∧
        MemLp (fun t : UnitAddCircle ↦
          ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t - c) /
            ((AddCircle.toCircle t : ℂ) - ζ)) 2 (AddCircle.haarAddCircle (T := 1)) := by
  constructor
  · intro h
    refine ⟨dirichletEval ζ f, hasNontangentialLimit_of_hasLocalDirichlet hζ h, ?_⟩
    exact (Lp.memLp (dirichletQuotient ζ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))).ae_eq
      (ae_dirichletQuotient_eq_div h)
  · rintro ⟨_, _, hmem⟩
    exact hasLocalDirichlet_of_memLp_div hζ hmem

end BoundaryAndNontangential

end LocalDirichlet

end Papers.arxiv_2405_14694
