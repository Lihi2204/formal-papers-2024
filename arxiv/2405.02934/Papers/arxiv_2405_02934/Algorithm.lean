module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Junlei Yin, Xingyu Gao, Xin Liu,
   Haifeng Song, "Projected gradient descent algorithm for $\textit{ab initio}$ crystal
   structure relaxation under a fixed unit cell volume", arXiv:2405.02934 (v1),
   https://arxiv.org/abs/2405.02934v1, DOI: https://doi.org/10.1103/PhysRevB.109.224108. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralStepsize
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval

/-!
# PANBB Algorithmic Step Sizes, Adaptive Truncation, and Surrogate Descent

Formalization of the projected alternating Barzilai–Borwein (`PANBB`) step-size rules, adaptive
truncation bounds, backtracking line minimization, Zhang–Hager nonmonotone surrogate energy
sequence, and safeguarded trajectory descent for fixed-volume crystal structure relaxation.

## Main declarations

* **Alternating BB step sizes**: `abbStepsize`, `abbStepsize_even`, `abbStepsize_odd`,
  `isMinOn_bb2Stepsize`, `isMinOn_bb1Stepsize`.
* **Parameters & adaptive truncation**: `panbbAtomStepInit`..`panbbLattGammaInit`,
  `truncationUpper`, `AdaptiveGammaState`, `updateAdaptiveGamma`, `clampedAbbStepsize`,
  `panbbAtomInitStep`, `panbbLattInitStep`.
* **Trial updates & backtracking**: `trialAtomPos`, `interLatticeMat`, `backtrackStep`,
  `backtrackStep_ge_of_le`, `nonmonotoneAccepts`.
* **Zhang–Hager surrogate sequence**: `surrogateWeight`, `surrogateEnergy`,
  `surrogateEnergy_eq_convexComb`, `le_surrogateEnergy_and_antitone`,
  `surrogateEnergy_succ_le_of_descent`, `mu_mul_surrogateWeight_div_le`.
* **Safeguarded PANBB trajectories & iteration**: `panbbTrialAccepts`, `IsSafeguardedPanbbSeq`,
  `energy_le_surrogateEnergy_of_isSafeguardedPanbbSeq`,
  `surrogateEnergy_descent_of_isSafeguardedPanbbSeq`, `PanbbIterate`, `panbbStep`,
  `panbbIterateSeq`, `isSafeguardedPanbbSeq_panbbIterateSeq`.

## Source correspondence

Corresponds to `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`),
Sections II.B–II.D (ABB step sizes, trial updates, nonmonotone LM criterion, Zhang–Hager
surrogate recursion, backtracking, and adaptive truncation) and Appendix A.

## Formalization Notes

None in the algorithmic specifications and surrogate-energy lemmas formalized in this module.
-/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_02934

/-! ### 1. Barzilai–Borwein and alternating BB (`ABB`) step sizes -/

section AlternatingBarzilaiBorwein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Alternating Barzilai–Borwein (`ABB`) step size: selects `InnerProductSpace.bb1Stepsize` on
even iteration indices and `InnerProductSpace.bb2Stepsize` on odd iteration indices. -/
noncomputable def abbStepsize (k : ℕ) (s g : E) : ℝ :=
  if k % 2 = 0 then InnerProductSpace.bb1Stepsize s g else InnerProductSpace.bb2Stepsize s g
/-- Definitional expansion of `abbStepsize`. -/
theorem abbStepsize_def (k : ℕ) (s g : E) :
    abbStepsize k s g =
      if k % 2 = 0 then InnerProductSpace.bb1Stepsize s g else InnerProductSpace.bb2Stepsize s g :=
  rfl
/-- On even iteration indices, `abbStepsize` reduces to `InnerProductSpace.bb1Stepsize`. -/
@[simp, grind =]
theorem abbStepsize_even {k : ℕ} (hk : Even k) (s g : E) :
    abbStepsize k s g = InnerProductSpace.bb1Stepsize s g := by
  simp [abbStepsize_def, Nat.even_iff.mp hk]
/-- On odd iteration indices, `abbStepsize` reduces to `InnerProductSpace.bb2Stepsize`. -/
@[simp, grind =]
theorem abbStepsize_odd {k : ℕ} (hk : Odd k) (s g : E) :
    abbStepsize k s g = InnerProductSpace.bb2Stepsize s g := by
  obtain ⟨m, rfl⟩ := hk; simp [abbStepsize_def]
/-- `abbStepsize` vanishes when the step difference `s` is zero. -/
@[simp, grind =]
theorem abbStepsize_zero_left (k : ℕ) (g : E) : abbStepsize k (0 : E) g = 0 := by
  rw [abbStepsize_def]; split_ifs <;> simp
/-- `abbStepsize` of a nonzero vector with itself equals `1`. -/
@[simp, grind =]
theorem abbStepsize_self (k : ℕ) {s : E} (hs : s ≠ 0) : abbStepsize k s s = 1 := by
  rw [abbStepsize_def]; split_ifs <;> simp [hs]

/-- Least-squares optimality of the second Barzilai–Borwein step size: for `g ≠ 0`,
`InnerProductSpace.bb2Stepsize s g` minimizes `α ↦ ‖α • g - s‖` over `ℝ`. -/
theorem isMinOn_bb2Stepsize (s g : E) (hg : g ≠ 0) :
    IsMinOn (fun α : ℝ ↦ ‖α • g - s‖) Set.univ (InnerProductSpace.bb2Stepsize s g) := by
  rw [isMinOn_iff]; intro α _
  let α₀ := InnerProductSpace.bb2Stepsize s g
  have hgnorm : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hinner : α₀ * ‖g‖ ^ 2 = ⟪g, s⟫_ℝ := by
    rw [show α₀ = InnerProductSpace.bb2Stepsize s g from rfl,
      InnerProductSpace.bb2Stepsize_def, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hgnorm, real_inner_comm]
  have hdiff : ‖α • g - s‖ ^ 2 - ‖α₀ • g - s‖ ^ 2 = (α - α₀) ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_left, ← hinner]
    ring
  have hnonneg : 0 ≤ ‖α • g - s‖ ^ 2 - ‖α₀ • g - s‖ ^ 2 := by rw [hdiff]; positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Least-squares optimality of the first Barzilai–Borwein step size: whenever `⟪s, g⟫_ℝ ≠ 0`,
`InnerProductSpace.bb1Stepsize s g` minimizes `α ↦ ‖α⁻¹ • s - g‖` over `{α : ℝ | α ≠ 0}`. -/
theorem isMinOn_bb1Stepsize (s g : E) (hsg : ⟪s, g⟫_ℝ ≠ 0) :
    IsMinOn (fun α : ℝ ↦ ‖α⁻¹ • s - g‖) {α : ℝ | α ≠ 0} (InnerProductSpace.bb1Stepsize s g) := by
  have hs : s ≠ 0 := fun h0 ↦ hsg (by rw [h0, inner_zero_left])
  have hinv : (InnerProductSpace.bb1Stepsize s g)⁻¹ = InnerProductSpace.bb2Stepsize g s := by
    rw [InnerProductSpace.bb1Stepsize_def, InnerProductSpace.bb2Stepsize_def, inv_div,
      real_inner_comm]
  have hmin := isMinOn_bb2Stepsize g s hs
  rw [isMinOn_iff] at hmin ⊢; intro α _; rw [hinv]; exact hmin α⁻¹ (Set.mem_univ _)

end AlternatingBarzilaiBorwein

/-! ### 2. Default parameters, adaptive truncation, and safeguarded initial step sizes -/

section AdaptiveTruncationAndBounds

/-- Default initial atomic trial step size `4.8 × 10⁻²` at iteration `k = 0`. -/
noncomputable def panbbAtomStepInit : ℝ := 48 / 1000
/-- Definitional expansion of `panbbAtomStepInit`. -/
theorem panbbAtomStepInit_def : panbbAtomStepInit = 48 / 1000 := rfl
/-- Default initial lattice trial step size `10⁻⁶` at iteration `k = 0`. -/
noncomputable def panbbLattStepInit : ℝ := 1 / 1000000
/-- Definitional expansion of `panbbLattStepInit`. -/
theorem panbbLattStepInit_def : panbbLattStepInit = 1 / 1000000 := rfl
/-- Default lower box bound `10⁻⁵` for atomic initial trial step sizes. -/
noncomputable def panbbAtomStepMin : ℝ := 1 / 100000
/-- Definitional expansion of `panbbAtomStepMin`. -/
theorem panbbAtomStepMin_def : panbbAtomStepMin = 1 / 100000 := rfl
/-- Default upper box bound `10` for atomic initial trial step sizes. -/
def panbbAtomStepMax : ℝ := 10
/-- Definitional expansion of `panbbAtomStepMax`. -/
theorem panbbAtomStepMax_def : panbbAtomStepMax = 10 := rfl
/-- Default lower box bound `10⁻⁷` for lattice initial trial step sizes. -/
noncomputable def panbbLattStepMin : ℝ := 1 / 10000000
/-- Definitional expansion of `panbbLattStepMin`. -/
theorem panbbLattStepMin_def : panbbLattStepMin = 1 / 10000000 := rfl
/-- Default upper box bound `0.1` for lattice initial trial step sizes. -/
noncomputable def panbbLattStepMax : ℝ := 1 / 10
/-- Definitional expansion of `panbbLattStepMax`. -/
theorem panbbLattStepMax_def : panbbLattStepMax = 1 / 10 := rfl
/-- Default nonmonotone line-minimization acceptance parameter `η = 10⁻⁴`. -/
noncomputable def panbbDefaultEta : ℝ := 1 / 10000
/-- Definitional expansion of `panbbDefaultEta`. -/
theorem panbbDefaultEta_def : panbbDefaultEta = 1 / 10000 := rfl
/-- Default Zhang–Hager surrogate weight parameter `μ = 0.05`. -/
noncomputable def panbbDefaultMu : ℝ := 5 / 100
/-- Definitional expansion of `panbbDefaultMu`. -/
theorem panbbDefaultMu_def : panbbDefaultMu = 5 / 100 := rfl
/-- Default atomic backtracking contraction factor `δatom = 0.1`. -/
noncomputable def panbbDefaultDeltaAtom : ℝ := 1 / 10
/-- Definitional expansion of `panbbDefaultDeltaAtom`. -/
theorem panbbDefaultDeltaAtom_def : panbbDefaultDeltaAtom = 1 / 10 := rfl
/-- Default lattice backtracking contraction factor `δlatt = 0.5`. -/
noncomputable def panbbDefaultDeltaLatt : ℝ := 1 / 2
/-- Definitional expansion of `panbbDefaultDeltaLatt`. -/
theorem panbbDefaultDeltaLatt_def : panbbDefaultDeltaLatt = 1 / 2 := rfl
/-- Default initial atomic truncation scaling factor `γatom^(0) = 1`. -/
def panbbAtomGammaInit : ℝ := 1
/-- Definitional expansion of `panbbAtomGammaInit`. -/
theorem panbbAtomGammaInit_def : panbbAtomGammaInit = 1 := rfl
/-- Default initial lattice truncation scaling factor `γlatt^(0) = 10⁻³`. -/
noncomputable def panbbLattGammaInit : ℝ := 1 / 1000
/-- Definitional expansion of `panbbLattGammaInit`. -/
theorem panbbLattGammaInit_def : panbbLattGammaInit = 1 / 1000 := rfl

/-- Adaptive upper truncation bound `γ * max (-log₁₀ (normF / N)) 1` on ABB step sizes. -/
noncomputable def truncationUpper (γ normF : ℝ) (N : ℕ) : ℝ :=
  γ * max (-Real.log (normF / (N : ℝ)) / Real.log 10) 1
/-- Definitional expansion of `truncationUpper`. -/
theorem truncationUpper_def (γ normF : ℝ) (N : ℕ) :
    truncationUpper γ normF N = γ * max (-Real.log (normF / (N : ℝ)) / Real.log 10) 1 := rfl
/-- Whenever `0 ≤ γ`, `γ ≤ truncationUpper γ normF N`. -/
theorem le_truncationUpper {γ : ℝ} (hγ : 0 ≤ γ) (normF : ℝ) (N : ℕ) :
    γ ≤ truncationUpper γ normF N := by
  rw [truncationUpper_def]; exact le_mul_of_one_le_right hγ (le_max_right _ _)
/-- Whenever `0 ≤ γ`, `truncationUpper γ normF N` is nonnegative. -/
theorem truncationUpper_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (normF : ℝ) (N : ℕ) :
    0 ≤ truncationUpper γ normF N := hγ.trans (le_truncationUpper hγ normF N)
/-- Whenever `0 < γ`, `truncationUpper γ normF N` is strictly positive. -/
theorem truncationUpper_pos {γ : ℝ} (hγ : 0 < γ) (normF : ℝ) (N : ℕ) :
    0 < truncationUpper γ normF N := lt_of_lt_of_le hγ (le_truncationUpper hγ.le normF N)

/-- State `(γ, kHat)` for adaptive update of the truncation factor `γ` in PANBB. -/
@[ext]
structure AdaptiveGammaState where
  /-- Current adaptive truncation scaling factor `γ > 0`. -/
  γ : ℝ
  /-- Last outer iteration index `kHat` at which `γ` was updated. -/
  kHat : ℕ

section AdaptiveGamma

variable (st : AdaptiveGammaState) (k : ℕ)
  (truncActiveHistory directAcceptHistory : ℕ → Bool)

/-- Adaptive update rule for `γ` over the past `min (k - st.kHat) 20` iterations. -/
noncomputable def updateAdaptiveGamma : AdaptiveGammaState :=
  if 2 ≤ ((Finset.Ico (k - min (k - st.kHat) 20) k).filter
      fun j ↦ truncActiveHistory j && directAcceptHistory j).card then ⟨2 * st.γ, k⟩
  else if 2 ≤ ((Finset.Ico (k - min (k - st.kHat) 20) k).filter
      fun j ↦ !directAcceptHistory j).card then ⟨(1 / 2) * st.γ, k⟩
  else st
/-- Definitional expansion of `updateAdaptiveGamma`. -/
theorem updateAdaptiveGamma_def :
    updateAdaptiveGamma st k truncActiveHistory directAcceptHistory =
      if 2 ≤ ((Finset.Ico (k - min (k - st.kHat) 20) k).filter
          fun j ↦ truncActiveHistory j && directAcceptHistory j).card then ⟨2 * st.γ, k⟩
      else if 2 ≤ ((Finset.Ico (k - min (k - st.kHat) 20) k).filter
          fun j ↦ !directAcceptHistory j).card then ⟨(1 / 2) * st.γ, k⟩
      else st := rfl

private lemma not_two_le_card_filter_ico (k kHat : ℕ) (hk : k - kHat < 2) (p : ℕ → Bool) :
    ¬ 2 ≤ ((Finset.Ico (k - min (k - kHat) 20) k).filter fun j ↦ p j).card := by
  have hwin : (Finset.Ico (k - min (k - kHat) 20) k).card < 2 := by rw [Nat.card_Ico]; omega
  have hle := Finset.card_filter_le (Finset.Ico (k - min (k - kHat) 20) k) (fun j ↦ p j)
  omega

/-- `updateAdaptiveGamma` leaves `st` unchanged when `k - st.kHat < 2`. -/
theorem updateAdaptiveGamma_of_sub_lt_two {k : ℕ} (hk : k - st.kHat < 2) :
    updateAdaptiveGamma st k truncActiveHistory directAcceptHistory = st := by
  rw [updateAdaptiveGamma_def]
  have h1 := not_two_le_card_filter_ico k st.kHat hk
    (fun j ↦ truncActiveHistory j && directAcceptHistory j)
  have h2 := not_two_le_card_filter_ico k st.kHat hk (fun j ↦ !directAcceptHistory j)
  split_ifs; rfl
/-- At `k = 0`, `updateAdaptiveGamma` leaves `st` unchanged. -/
@[simp, grind =]
theorem updateAdaptiveGamma_zero :
    updateAdaptiveGamma st 0 truncActiveHistory directAcceptHistory = st :=
  updateAdaptiveGamma_of_sub_lt_two st truncActiveHistory directAcceptHistory (by omega)
/-- At `k = st.kHat`, `updateAdaptiveGamma` leaves `st` unchanged. -/
@[simp, grind =]
theorem updateAdaptiveGamma_self :
    updateAdaptiveGamma st st.kHat truncActiveHistory directAcceptHistory = st :=
  updateAdaptiveGamma_of_sub_lt_two st truncActiveHistory directAcceptHistory (by omega)
/-- `updateAdaptiveGamma` preserves strict positivity of `γ`. -/
theorem updateAdaptiveGamma_gamma_pos (hγ : 0 < st.γ) :
    0 < (updateAdaptiveGamma st k truncActiveHistory directAcceptHistory).γ := by
  rw [updateAdaptiveGamma_def]; split_ifs <;> positivity
/-- If `st.kHat ≤ k`, then `(updateAdaptiveGamma st k ...).kHat ≤ k`. -/
theorem updateAdaptiveGamma_kHat_le {k : ℕ} (hk : st.kHat ≤ k) :
    (updateAdaptiveGamma st k truncActiveHistory directAcceptHistory).kHat ≤ k := by
  rw [updateAdaptiveGamma_def]; split_ifs <;> simp [hk]

end AdaptiveGamma

/-- Safeguarded clamping `max (min (min |αabb| τ) αmax) αmin` of an ABB step size. -/
def clampedAbbStepsize (αmin αmax τ αabb : ℝ) : ℝ := max (min (min |αabb| τ) αmax) αmin
/-- Definitional expansion of `clampedAbbStepsize`. -/
theorem clampedAbbStepsize_def (αmin αmax τ αabb : ℝ) :
    clampedAbbStepsize αmin αmax τ αabb = max (min (min |αabb| τ) αmax) αmin := rfl
/-- Whenever `αmin ≤ αmax`, `clampedAbbStepsize αmin αmax τ αabb` lies in `[αmin, αmax]`. -/
theorem clampedAbbStepsize_mem_Icc {αmin αmax : ℝ} (h : αmin ≤ αmax) (τ αabb : ℝ) :
    clampedAbbStepsize αmin αmax τ αabb ∈ Set.Icc αmin αmax := by
  rw [clampedAbbStepsize_def]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) h⟩

private lemma initStep_mem_Icc {αmin αmax init : ℝ} (hbox : αmin ≤ αmax)
    (hinit : init ∈ Set.Icc αmin αmax) (k : ℕ) (τ αabb : ℝ) :
    (if k = 0 then init else clampedAbbStepsize αmin αmax τ αabb) ∈ Set.Icc αmin αmax := by
  split_ifs
  exacts [hinit, clampedAbbStepsize_mem_Icc hbox τ αabb]

section InitSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Initial trial atomic step size in PANBB: `panbbAtomStepInit` at `k = 0`, and
`clampedAbbStepsize` in `[panbbAtomStepMin, panbbAtomStepMax]` for `k ≥ 1`. -/
noncomputable def panbbAtomInitStep (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) : ℝ :=
  if k = 0 then panbbAtomStepInit
  else clampedAbbStepsize panbbAtomStepMin panbbAtomStepMax (truncationUpper γ normF N)
    (abbStepsize k s y)
/-- Definitional expansion of `panbbAtomInitStep`. -/
theorem panbbAtomInitStep_def (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) :
    panbbAtomInitStep k γ normF N s y =
      if k = 0 then panbbAtomStepInit
      else clampedAbbStepsize panbbAtomStepMin panbbAtomStepMax (truncationUpper γ normF N)
        (abbStepsize k s y) := rfl
/-- At `k = 0`, `panbbAtomInitStep` equals `panbbAtomStepInit`. -/
@[simp, grind =]
theorem panbbAtomInitStep_zero (γ normF : ℝ) (N : ℕ) (s y : E) :
    panbbAtomInitStep 0 γ normF N s y = panbbAtomStepInit := by simp [panbbAtomInitStep_def]
/-- At `k + 1`, `panbbAtomInitStep` equals `clampedAbbStepsize` on `[10⁻⁵, 10]`. -/
@[simp, grind =]
theorem panbbAtomInitStep_succ (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) :
    panbbAtomInitStep (k + 1) γ normF N s y =
      clampedAbbStepsize panbbAtomStepMin panbbAtomStepMax (truncationUpper γ normF N)
        (abbStepsize (k + 1) s y) := by simp [panbbAtomInitStep_def]
/-- For all `k : ℕ`, `panbbAtomInitStep` lies in `[panbbAtomStepMin, panbbAtomStepMax]`. -/
theorem panbbAtomInitStep_mem_Icc (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) :
    panbbAtomInitStep k γ normF N s y ∈ Set.Icc panbbAtomStepMin panbbAtomStepMax :=
  initStep_mem_Icc (by norm_num [panbbAtomStepMin_def, panbbAtomStepMax_def])
    ⟨by norm_num [panbbAtomStepMin_def, panbbAtomStepInit_def],
     by norm_num [panbbAtomStepInit_def, panbbAtomStepMax_def]⟩ k _ _
/-- For all `k : ℕ`, `panbbAtomInitStep` is strictly positive. -/
theorem panbbAtomInitStep_pos (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) :
    0 < panbbAtomInitStep k γ normF N s y :=
  lt_of_lt_of_le (by norm_num [panbbAtomStepMin_def]) (panbbAtomInitStep_mem_Icc k γ normF N s y).1

/-- Initial trial lattice step size in PANBB: `panbbLattStepInit` at `k = 0`, and
`clampedAbbStepsize` in `[panbbLattStepMin, panbbLattStepMax]` for `k ≥ 1`. -/
noncomputable def panbbLattInitStep (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) : ℝ :=
  if k = 0 then panbbLattStepInit
  else clampedAbbStepsize panbbLattStepMin panbbLattStepMax (truncationUpper γ normF N)
    (abbStepsize k s y)
/-- Definitional expansion of `panbbLattInitStep`. -/
theorem panbbLattInitStep_def (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) :
    panbbLattInitStep k γ normF N s y =
      if k = 0 then panbbLattStepInit
      else clampedAbbStepsize panbbLattStepMin panbbLattStepMax (truncationUpper γ normF N)
        (abbStepsize k s y) := rfl
/-- At `k = 0`, `panbbLattInitStep` equals `panbbLattStepInit`. -/
@[simp, grind =]
theorem panbbLattInitStep_zero (γ normF : ℝ) (N : ℕ) (s y : E) :
    panbbLattInitStep 0 γ normF N s y = panbbLattStepInit := by simp [panbbLattInitStep_def]
/-- At `k + 1`, `panbbLattInitStep` equals `clampedAbbStepsize` on `[10⁻⁷, 0.1]`. -/
@[simp, grind =]
theorem panbbLattInitStep_succ (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) :
    panbbLattInitStep (k + 1) γ normF N s y =
      clampedAbbStepsize panbbLattStepMin panbbLattStepMax (truncationUpper γ normF N)
        (abbStepsize (k + 1) s y) := by simp [panbbLattInitStep_def]
/-- For all `k : ℕ`, `panbbLattInitStep` lies in `[panbbLattStepMin, panbbLattStepMax]`. -/
theorem panbbLattInitStep_mem_Icc (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) :
    panbbLattInitStep k γ normF N s y ∈ Set.Icc panbbLattStepMin panbbLattStepMax :=
  initStep_mem_Icc (by norm_num [panbbLattStepMin_def, panbbLattStepMax_def])
    ⟨by norm_num [panbbLattStepMin_def, panbbLattStepInit_def],
     by norm_num [panbbLattStepInit_def, panbbLattStepMax_def]⟩ k _ _
/-- For all `k : ℕ`, `panbbLattInitStep` is strictly positive. -/
theorem panbbLattInitStep_pos (k : ℕ) (γ normF : ℝ) (N : ℕ) (s y : E) :
    0 < panbbLattInitStep k γ normF N s y :=
  lt_of_lt_of_le (by norm_num [panbbLattStepMin_def]) (panbbLattInitStep_mem_Icc k γ normF N s y).1

end InitSteps

end AdaptiveTruncationAndBounds

/-! ### 3. Trial updates, backtracking, and nonmonotone LM criterion -/

section TrialUpdatesAndBacktracking

section TrialAtom
variable {N : ℕ} (R Fatom : Matrix (Fin 3) (Fin N) ℝ) (αatom : ℝ)
/-- Trial atomic coordinate update `R + αatom • Fatom`. -/
def trialAtomPos : Matrix (Fin 3) (Fin N) ℝ := R + αatom • Fatom
/-- Definitional expansion of `trialAtomPos`. -/
theorem trialAtomPos_def : trialAtomPos R Fatom αatom = R + αatom • Fatom := rfl
/-- At step size `0`, `trialAtomPos` returns `R`. -/
@[simp, grind =]
theorem trialAtomPos_zero : trialAtomPos R Fatom 0 = R := by simp [trialAtomPos_def]
/-- Entrywise formula for `trialAtomPos`. -/
@[simp, grind =]
theorem trialAtomPos_apply (i : Fin 3) (j : Fin N) :
    trialAtomPos R Fatom αatom i j = R i j + αatom * Fatom i j := rfl
/-- Displacement `trialAtomPos R Fatom αatom - R = αatom • Fatom`. -/
theorem trialAtomPos_sub : trialAtomPos R Fatom αatom - R = αatom • Fatom :=
  add_sub_cancel_left R (αatom • Fatom)
end TrialAtom

section TrialLatt
variable (A tildeFlatt : Matrix (Fin 3) (Fin 3) ℝ) (αlatt : ℝ)
/-- Intermediate lattice matrix update `A + αlatt • tildeFlatt`. -/
def interLatticeMat : Matrix (Fin 3) (Fin 3) ℝ := A + αlatt • tildeFlatt
/-- Definitional expansion of `interLatticeMat`. -/
theorem interLatticeMat_def : interLatticeMat A tildeFlatt αlatt = A + αlatt • tildeFlatt := rfl
/-- At step size `0`, `interLatticeMat` returns `A`. -/
@[simp, grind =]
theorem interLatticeMat_zero : interLatticeMat A tildeFlatt 0 = A := by simp [interLatticeMat_def]
/-- Entrywise formula for `interLatticeMat`. -/
@[simp, grind =]
theorem interLatticeMat_apply (i j : Fin 3) :
    interLatticeMat A tildeFlatt αlatt i j = A i j + αlatt * tildeFlatt i j := rfl
/-- Displacement `interLatticeMat A tildeFlatt αlatt - A = αlatt • tildeFlatt`. -/
theorem interLatticeMat_sub : interLatticeMat A tildeFlatt αlatt - A = αlatt • tildeFlatt :=
  add_sub_cancel_left A (αlatt • tildeFlatt)
end TrialLatt

/-- Backtracking step size `α₀ * δ ^ ℓ` after `ℓ` rejections with contraction factor `δ`. -/
def backtrackStep (α₀ δ : ℝ) (ℓ : ℕ) : ℝ := α₀ * δ ^ ℓ
/-- Definitional expansion of `backtrackStep`. -/
theorem backtrackStep_def (α₀ δ : ℝ) (ℓ : ℕ) : backtrackStep α₀ δ ℓ = α₀ * δ ^ ℓ := rfl
/-- At `ℓ = 0`, `backtrackStep α₀ δ 0` equals `α₀`. -/
@[simp, grind =]
theorem backtrackStep_zero (α₀ δ : ℝ) : backtrackStep α₀ δ 0 = α₀ := by simp [backtrackStep_def]
/-- Recurrence relation `backtrackStep α₀ δ (ℓ + 1) = backtrackStep α₀ δ ℓ * δ`. -/
theorem backtrackStep_succ (α₀ δ : ℝ) (ℓ : ℕ) :
    backtrackStep α₀ δ (ℓ + 1) = backtrackStep α₀ δ ℓ * δ := by
  simp [backtrackStep_def, pow_succ, mul_assoc]
/-- Strict positivity of `backtrackStep` when `0 < α₀` and `0 < δ`. -/
theorem backtrackStep_pos {α₀ δ : ℝ} (hα : 0 < α₀) (hδ : 0 < δ) (ℓ : ℕ) :
    0 < backtrackStep α₀ δ ℓ := by rw [backtrackStep_def]; positivity
/-- Nonnegativity of `backtrackStep` when `0 ≤ α₀` and `0 ≤ δ`. -/
theorem backtrackStep_nonneg {α₀ δ : ℝ} (hα : 0 ≤ α₀) (hδ : 0 ≤ δ) (ℓ : ℕ) :
    0 ≤ backtrackStep α₀ δ ℓ := by rw [backtrackStep_def]; positivity
/-- Monotonicity of `backtrackStep`: for `0 ≤ α₀`, `0 < δ ≤ 1`, and `ℓ ≤ ℓbar`,
`α₀ * δ ^ ℓbar ≤ backtrackStep α₀ δ ℓ`. -/
theorem backtrackStep_ge_of_le {α₀ δ : ℝ} (hα : 0 ≤ α₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ℓ ℓbar : ℕ} (hℓ : ℓ ≤ ℓbar) : α₀ * δ ^ ℓbar ≤ backtrackStep α₀ δ ℓ := by
  rw [backtrackStep_def]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ₀.le hδ₁ hℓ) hα

/-- Nonmonotone line-minimization acceptance criterion:
`Etrial ≤ Ebar - η * (αatom * normFatomSq + αlatt * normTildeFlattSq)`. -/
def nonmonotoneAccepts (Ebar η αatom αlatt normFatomSq normTildeFlattSq Etrial : ℝ) : Prop :=
  Etrial ≤ Ebar - η * (αatom * normFatomSq + αlatt * normTildeFlattSq)
/-- Definitional expansion of `nonmonotoneAccepts`. -/
theorem nonmonotoneAccepts_def (Ebar η αatom αlatt normFatomSq normTildeFlattSq Etrial : ℝ) :
    nonmonotoneAccepts Ebar η αatom αlatt normFatomSq normTildeFlattSq Etrial =
      (Etrial ≤ Ebar - η * (αatom * normFatomSq + αlatt * normTildeFlattSq)) := rfl
/-- Logical equivalence for `nonmonotoneAccepts`. -/
@[simp, grind =]
theorem nonmonotoneAccepts_iff (Ebar η αatom αlatt normFatomSq normTildeFlattSq Etrial : ℝ) :
    nonmonotoneAccepts Ebar η αatom αlatt normFatomSq normTildeFlattSq Etrial ↔
      Etrial ≤ Ebar - η * (αatom * normFatomSq + αlatt * normTildeFlattSq) := Iff.rfl
/-- When `η`, step sizes, and squared norms are nonnegative, `nonmonotoneAccepts` implies
`Etrial ≤ Ebar`. -/
theorem nonmonotoneAccepts_le_surrogate {Ebar η αatom αlatt normFatomSq normTildeFlattSq Etrial : ℝ}
    (hacc : nonmonotoneAccepts Ebar η αatom αlatt normFatomSq normTildeFlattSq Etrial)
    (hη : 0 ≤ η) (hαatom : 0 ≤ αatom) (hαlatt : 0 ≤ αlatt)
    (hFatom : 0 ≤ normFatomSq) (hFlatt : 0 ≤ normTildeFlattSq) : Etrial ≤ Ebar := by
  rw [nonmonotoneAccepts_iff] at hacc
  have hnonneg : 0 ≤ η * (αatom * normFatomSq + αlatt * normTildeFlattSq) := by positivity
  linarith

end TrialUpdatesAndBacktracking

/-! ### 4. Zhang–Hager surrogate sequence `Ebar^(k)` and `q^(k)` -/

section SurrogateSequence

/-- Zhang–Hager surrogate normalization sequence `q^(0) = 1`, `q^(k + 1) = μ k * q^(k) + 1`. -/
def surrogateWeight (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => μ k * surrogateWeight μ k + 1
/-- Base case `surrogateWeight μ 0 = 1`. -/
@[simp, grind =]
theorem surrogateWeight_zero (μ : ℕ → ℝ) : surrogateWeight μ 0 = 1 := rfl
/-- Recursive step `surrogateWeight μ (k + 1) = μ k * surrogateWeight μ k + 1`. -/
@[simp, grind =]
theorem surrogateWeight_succ (μ : ℕ → ℝ) (k : ℕ) :
    surrogateWeight μ (k + 1) = μ k * surrogateWeight μ k + 1 := rfl
/-- Whenever `∀ k, 0 ≤ μ k`, we have `1 ≤ surrogateWeight μ k` for all `k`. -/
theorem one_le_surrogateWeight {μ : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k) (k : ℕ) :
    1 ≤ surrogateWeight μ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [surrogateWeight_succ]
    have hnonneg : 0 ≤ μ k * surrogateWeight μ k := mul_nonneg (hμ k) (by positivity)
    linarith
/-- Whenever `∀ k, 0 ≤ μ k`, `surrogateWeight μ k` is strictly positive for all `k`. -/
theorem surrogateWeight_pos {μ : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k) (k : ℕ) :
    0 < surrogateWeight μ k := lt_of_lt_of_le zero_lt_one (one_le_surrogateWeight hμ k)

/-- Zhang–Hager surrogate energy sequence `Ebar^(0) = Eseq 0` and
`Ebar^(k + 1) = (Ebar^(k) + μ k * q^(k) * Eseq (k + 1)) / (1 + μ k * q^(k))`. -/
noncomputable def surrogateEnergy (Eseq μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => Eseq 0
  | k + 1 =>
    (surrogateEnergy Eseq μ k + μ k * surrogateWeight μ k * Eseq (k + 1)) /
      (1 + μ k * surrogateWeight μ k)
/-- Base case `surrogateEnergy Eseq μ 0 = Eseq 0`. -/
@[simp, grind =]
theorem surrogateEnergy_zero (Eseq μ : ℕ → ℝ) : surrogateEnergy Eseq μ 0 = Eseq 0 := rfl
/-- Recursive step for `surrogateEnergy`. -/
theorem surrogateEnergy_succ (Eseq μ : ℕ → ℝ) (k : ℕ) :
    surrogateEnergy Eseq μ (k + 1) =
      (surrogateEnergy Eseq μ k + μ k * surrogateWeight μ k * Eseq (k + 1)) /
        (1 + μ k * surrogateWeight μ k) := rfl

private lemma sum_range_ite_ne (k : ℕ) (a f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), (if j = k + 1 then a j else f j) =
      ∑ j ∈ Finset.range (k + 1), f j :=
  Finset.sum_congr rfl fun _ hj ↦ ite_eq_right fun h ↦ absurd h (Finset.mem_range.mp hj).ne

/-- For every `k : ℕ`, `surrogateEnergy Eseq μ k` is a convex combination of `Eseq 0..k`. -/
theorem surrogateEnergy_eq_convexComb (Eseq : ℕ → ℝ) {μ : ℕ → ℝ} (hμ : ∀ j, 0 ≤ μ j) (k : ℕ) :
    ∃ w : ℕ → ℝ, (∀ j ∈ Finset.range (k + 1), 0 ≤ w j) ∧
      (∑ j ∈ Finset.range (k + 1), w j = 1) ∧
      surrogateEnergy Eseq μ k = ∑ j ∈ Finset.range (k + 1), w j * Eseq j := by
  induction k with
  | zero => refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw_nn, hw_sum, hE⟩
    set q := surrogateWeight μ k
    have hq_pos : 0 < q := surrogateWeight_pos hμ k
    have hmq_nn : 0 ≤ μ k * q := mul_nonneg (hμ k) hq_pos.le
    set d := 1 + μ k * q
    have hd_pos : 0 < d := by positivity
    refine ⟨fun j ↦ if j = k + 1 then (μ k * q) / d else w j / d, ?_, ?_, ?_⟩
    · intro j hj; dsimp only; split_ifs
      · positivity
      · exact div_nonneg (hw_nn j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)))
          hd_pos.le
    · rw [Finset.sum_range_succ, sum_range_ite_ne k (fun _ ↦ (μ k * q) / d), ← Finset.sum_div,
        hw_sum]
      split_ifs with heq
      · rw [← add_div, div_self hd_pos.ne']
      · exact absurd rfl heq
    · rw [surrogateEnergy_succ, Finset.sum_range_succ]
      have hcongr : ∑ j ∈ Finset.range (k + 1),
          (if j = k + 1 then (μ k * q) / d else w j / d) * Eseq j =
          ∑ j ∈ Finset.range (k + 1), (w j * Eseq j) / d := by
        simp_rw [ite_mul, div_mul_eq_mul_div, sum_range_ite_ne]
      rw [hcongr, ← Finset.sum_div, ← hE]; simp only [ite_true]
      rw [div_mul_eq_mul_div, ← add_div]

/-- Zhang–Hager comparison and antitonicity lemma: if `∀ k, 0 ≤ μ k` and
`∀ k, Eseq (k + 1) ≤ surrogateEnergy Eseq μ k`, then for all `k`:
`Eseq k ≤ surrogateEnergy Eseq μ k`, `surrogateEnergy Eseq μ (k + 1) ≤ surrogateEnergy Eseq μ k`,
and `Eseq k ≤ Eseq 0`. -/
theorem le_surrogateEnergy_and_antitone (Eseq : ℕ → ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ k, 0 ≤ μ k) (hstep : ∀ k, Eseq (k + 1) ≤ surrogateEnergy Eseq μ k) :
    ∀ k : ℕ, Eseq k ≤ surrogateEnergy Eseq μ k ∧
      surrogateEnergy Eseq μ (k + 1) ≤ surrogateEnergy Eseq μ k ∧ Eseq k ≤ Eseq 0 := by
  have hd_pos : ∀ m : ℕ, 0 < 1 + μ m * surrogateWeight μ m := fun m ↦ by
    have hq := surrogateWeight_pos hμ m; have hμm := hμ m; positivity
  have hantitone : ∀ m : ℕ, surrogateEnergy Eseq μ (m + 1) ≤ surrogateEnergy Eseq μ m := fun m ↦ by
    have hmq_nn := mul_nonneg (hμ m) (surrogateWeight_pos hμ m).le
    rw [surrogateEnergy_succ, div_le_iff₀ (hd_pos m)]
    have hm := mul_le_mul_of_nonneg_left (hstep m) hmq_nn; linarith
  have hle_bar : ∀ m : ℕ, Eseq m ≤ surrogateEnergy Eseq μ m := fun m ↦ by
    cases m with
    | zero => simp
    | succ m => rw [surrogateEnergy_succ, le_div_iff₀ (hd_pos m)]; have hm := hstep m; linarith
  have hbar_le_zero : ∀ m : ℕ, surrogateEnergy Eseq μ m ≤ Eseq 0 := fun m ↦ by
    induction m with | zero => simp | succ m ih => exact (hantitone m).trans ih
  exact fun k ↦ ⟨hle_bar k, hantitone k, (hle_bar k).trans (hbar_le_zero k)⟩

/-- One-step surrogate energy reduction from sufficient decrease of `Eseq (k + 1)` relative to
`surrogateEnergy Eseq μ k`. -/
theorem surrogateEnergy_succ_le_of_descent (Eseq : ℕ → ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (k : ℕ) {η Δ : ℝ}
    (hstep : Eseq (k + 1) ≤ surrogateEnergy Eseq μ k - η * Δ) :
    surrogateEnergy Eseq μ (k + 1) ≤ surrogateEnergy Eseq μ k -
      η * (μ k * surrogateWeight μ k / surrogateWeight μ (k + 1)) * Δ := by
  set q := surrogateWeight μ k
  have hmq_nn := mul_nonneg (hμ k) (surrogateWeight_pos hμ k).le
  have hq1_eq : 1 + μ k * q = surrogateWeight μ (k + 1) := by rw [surrogateWeight_succ, add_comm]
  have hq1_pos : 0 < surrogateWeight μ (k + 1) := surrogateWeight_pos hμ (k + 1)
  rw [surrogateEnergy_succ, hq1_eq, div_le_iff₀ hq1_pos]
  have hmul := mul_le_mul_of_nonneg_left hstep hmq_nn
  have hdiv : η * (μ k * q / surrogateWeight μ (k + 1)) * Δ * surrogateWeight μ (k + 1) =
      η * (μ k * q) * Δ := by
    rw [mul_comm _ Δ, mul_assoc Δ, mul_assoc η, div_mul_cancel₀ _ hq1_pos.ne']; ring
  have hrhs : (surrogateEnergy Eseq μ k - η * (μ k * q / surrogateWeight μ (k + 1)) * Δ) *
      surrogateWeight μ (k + 1) = surrogateEnergy Eseq μ k * (1 + μ k * q) - η * (μ k * q) * Δ := by
    rw [sub_mul, hdiv, ← hq1_eq]
  rw [hrhs]; linarith

/-- Uniform positive lower bound `μmin / (μmax + 1) ≤ μ k * q^(k) / q^(k + 1)` whenever
`0 < μmin ≤ μ k ≤ μmax`. -/
theorem mu_mul_surrogateWeight_div_le {μ : ℕ → ℝ} {μmin μmax : ℝ}
    (hmin_pos : 0 < μmin) (hmin : ∀ k, μmin ≤ μ k) (hmax : ∀ k, μ k ≤ μmax) (k : ℕ) :
    μmin / (μmax + 1) ≤ μ k * surrogateWeight μ k / surrogateWeight μ (k + 1) := by
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ hmin_pos.le.trans (hmin j)
  set q := surrogateWeight μ k
  have hq_ge := one_le_surrogateWeight hμ_nn k
  have hq1_pos : 0 < surrogateWeight μ (k + 1) := surrogateWeight_pos hμ_nn (k + 1)
  rw [div_le_div_iff₀ (by linarith [hmin k, hmax k]) hq1_pos, surrogateWeight_succ]
  have h1 : μmin * (μ k * q) ≤ μmax * (μ k * q) :=
    mul_le_mul_of_nonneg_right ((hmin k).trans (hmax k))
      (mul_nonneg (hμ_nn k) (zero_le_one.trans hq_ge))
  have h2 : μmin ≤ μ k * q := by simpa using mul_le_mul (hmin k) hq_ge zero_le_one (hμ_nn k)
  linarith

end SurrogateSequence

/-! ### 5. Safeguarded PANBB trajectories and deterministic PANBB sequence -/

section SafeguardedPanbbTrajectories

section TrajectoryPredicate

variable {N : ℕ}
  (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
  (Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ)
  (tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
  (scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)

section TrialAccepts
variable (Ebar η αatom₀ αlatt₀ δatom δlatt : ℝ)
  (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ℓ : ℕ)
/-- Nonmonotone line-minimization acceptance predicate at backtracking index `ℓ` from `(R, A)`
with surrogate energy `Ebar` and initial trial step sizes `(αatom₀, αlatt₀)`. -/
def panbbTrialAccepts : Prop :=
  let αatom := backtrackStep αatom₀ δatom ℓ
  let αlatt := backtrackStep αlatt₀ δlatt ℓ
  nonmonotoneAccepts Ebar η αatom αlatt (‖Fatom R A‖ ^ 2) (‖tildeFlatt R A‖ ^ 2)
    (E (trialAtomPos R (Fatom R A) αatom) (scaleLatt (interLatticeMat A (tildeFlatt R A) αlatt)))
/-- Definitional expansion of `panbbTrialAccepts`. -/
theorem panbbTrialAccepts_def : panbbTrialAccepts E Fatom tildeFlatt scaleLatt Ebar η αatom₀ αlatt₀
    δatom δlatt R A ℓ = nonmonotoneAccepts Ebar η (backtrackStep αatom₀ δatom ℓ)
      (backtrackStep αlatt₀ δlatt ℓ) (‖Fatom R A‖ ^ 2) (‖tildeFlatt R A‖ ^ 2)
      (E (trialAtomPos R (Fatom R A) (backtrackStep αatom₀ δatom ℓ))
        (scaleLatt (interLatticeMat A (tildeFlatt R A) (backtrackStep αlatt₀ δlatt ℓ)))) := rfl
/-- Logical equivalence for `panbbTrialAccepts`. -/
@[simp, grind =]
theorem panbbTrialAccepts_iff : panbbTrialAccepts E Fatom tildeFlatt scaleLatt Ebar η αatom₀ αlatt₀
    δatom δlatt R A ℓ ↔ E (trialAtomPos R (Fatom R A) (backtrackStep αatom₀ δatom ℓ))
      (scaleLatt (interLatticeMat A (tildeFlatt R A) (backtrackStep αlatt₀ δlatt ℓ))) ≤
      Ebar - η * (backtrackStep αatom₀ δatom ℓ * ‖Fatom R A‖ ^ 2 +
        backtrackStep αlatt₀ δlatt ℓ * ‖tildeFlatt R A‖ ^ 2) := Iff.rfl
end TrialAccepts

section SeqPred
variable (αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ)
  (μ : ℕ → ℝ) (R : ℕ → Matrix (Fin 3) (Fin N) ℝ) (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
local notation "accepts" => panbbTrialAccepts E Fatom tildeFlatt scaleLatt
local notation "EbarFn" => surrogateEnergy (fun j ↦ E (R j) (A j)) μ
/-- General safeguarded PANBB trajectory predicate: `δatom, δlatt ∈ (0, 1)`, and at every outer
iteration `k : ℕ` there exist initial trial step sizes `αatom₀ ∈ [αatomMin, αatomMax]`,
`αlatt₀ ∈ [αlattMin, αlattMax]`, and a minimal accepted backtracking count `ℓ : ℕ` updating
`(R (k + 1), A (k + 1))` according to the nonmonotone LM criterion and Zhang–Hager surrogate. -/
def IsSafeguardedPanbbSeq : Prop :=
  δatom ∈ Set.Ioo 0 1 ∧ δlatt ∈ Set.Ioo 0 1 ∧
  ∀ k : ℕ, ∃ αatom₀ ∈ Set.Icc αatomMin αatomMax, ∃ αlatt₀ ∈ Set.Icc αlattMin αlattMax, ∃ ℓ : ℕ,
    accepts (EbarFn k) η αatom₀ αlatt₀ δatom δlatt (R k) (A k) ℓ ∧
    (∀ m < ℓ, ¬ accepts (EbarFn k) η αatom₀ αlatt₀ δatom δlatt (R k) (A k) m) ∧
    R (k + 1) = trialAtomPos (R k) (Fatom (R k) (A k)) (backtrackStep αatom₀ δatom ℓ) ∧
    A (k + 1) =
      scaleLatt (interLatticeMat (A k) (tildeFlatt (R k) (A k)) (backtrackStep αlatt₀ δlatt ℓ))
/-- Definitional expansion of `IsSafeguardedPanbbSeq`. -/
theorem isSafeguardedPanbbSeq_def : IsSafeguardedPanbbSeq E Fatom tildeFlatt scaleLatt
    αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A =
      (δatom ∈ Set.Ioo 0 1 ∧ δlatt ∈ Set.Ioo 0 1 ∧
      ∀ k : ℕ, ∃ αatom₀ ∈ Set.Icc αatomMin αatomMax, ∃ αlatt₀ ∈ Set.Icc αlattMin αlattMax, ∃ ℓ : ℕ,
        accepts (EbarFn k) η αatom₀ αlatt₀ δatom δlatt (R k) (A k) ℓ ∧
        (∀ m < ℓ, ¬ accepts (EbarFn k) η αatom₀ αlatt₀ δatom δlatt (R k) (A k) m) ∧
        R (k + 1) = trialAtomPos (R k) (Fatom (R k) (A k)) (backtrackStep αatom₀ δatom ℓ) ∧
        A (k + 1) = scaleLatt
          (interLatticeMat (A k) (tildeFlatt (R k) (A k)) (backtrackStep αlatt₀ δlatt ℓ))) := rfl
end SeqPred

end TrajectoryPredicate

section TrajectoryTheorems
variable {N : ℕ}
  {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
  {Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ}
  {tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
  {scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
  {αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ}
  {μ : ℕ → ℝ} {R : ℕ → Matrix (Fin 3) (Fin N) ℝ} {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}

local notation "EbarFn" => surrogateEnergy (fun j ↦ E (R j) (A j)) μ

/-- Energy domination and surrogate antitonicity along any safeguarded PANBB trajectory:
`E (R k) (A k) ≤ Ebar^(k)`, `Ebar^(k + 1) ≤ Ebar^(k)`, and `E (R k) (A k) ≤ E (R 0) (A 0)`. -/
theorem energy_le_surrogateEnergy_of_isSafeguardedPanbbSeq
    (hseq : IsSafeguardedPanbbSeq E Fatom tildeFlatt scaleLatt
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A)
    (hαatom : 0 ≤ αatomMin) (hαlatt : 0 ≤ αlattMin) (hη : 0 ≤ η) (hμ : ∀ j, 0 ≤ μ j) :
    ∀ k : ℕ, E (R k) (A k) ≤ EbarFn k ∧ EbarFn (k + 1) ≤ EbarFn k ∧
      E (R k) (A k) ≤ E (R 0) (A 0) := by
  rw [isSafeguardedPanbbSeq_def] at hseq; rcases hseq with ⟨hδatom, hδlatt, hsteps⟩
  refine le_surrogateEnergy_and_antitone (fun j ↦ E (R j) (A j)) hμ fun k ↦ ?_
  rcases hsteps k with ⟨αatom₀, hαatom₀, αlatt₀, hαlatt₀, ℓ, hacc, _, hR, hA⟩
  rw [panbbTrialAccepts_def] at hacc; rw [hR, hA]
  exact nonmonotoneAccepts_le_surrogate hacc hη (backtrackStep_nonneg (hαatom.trans hαatom₀.1)
    hδatom.1.le ℓ) (backtrackStep_nonneg (hαlatt.trans hαlatt₀.1) hδlatt.1.le ℓ) (sq_nonneg _)
    (sq_nonneg _)

/-- Surrogate energy descent along a safeguarded PANBB trajectory whenever backtracking
terminates within `ℓbar` steps at outer iteration `k`. -/
theorem surrogateEnergy_descent_of_isSafeguardedPanbbSeq
    (hseq : IsSafeguardedPanbbSeq E Fatom tildeFlatt scaleLatt
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A)
    (hαatom : 0 ≤ αatomMin) (hαlatt : 0 ≤ αlattMin) (hη : 0 ≤ η) (hμ : ∀ j, 0 ≤ μ j)
    (k ℓbar : ℕ)
    (hbar : ∀ αatom₀ ∈ Set.Icc αatomMin αatomMax, ∀ αlatt₀ ∈ Set.Icc αlattMin αlattMax,
      panbbTrialAccepts E Fatom tildeFlatt scaleLatt (EbarFn k) η αatom₀ αlatt₀ δatom δlatt
        (R k) (A k) ℓbar) :
    EbarFn (k + 1) ≤ EbarFn k - η * (μ k * surrogateWeight μ k / surrogateWeight μ (k + 1)) *
      (αatomMin * δatom ^ ℓbar * ‖Fatom (R k) (A k)‖ ^ 2 +
       αlattMin * δlatt ^ ℓbar * ‖tildeFlatt (R k) (A k)‖ ^ 2) := by
  rw [isSafeguardedPanbbSeq_def] at hseq; rcases hseq with ⟨hδatom, hδlatt, hsteps⟩
  rcases hsteps k with ⟨αatom₀, hαatom₀, αlatt₀, hαlatt₀, ℓ, hacc, hmin, hR, hA⟩
  have hℓ : ℓ ≤ ℓbar := not_lt.mp fun hlt ↦ hmin ℓbar hlt (hbar αatom₀ hαatom₀ αlatt₀ hαlatt₀)
  have hstepAtom := (mul_le_mul_of_nonneg_right hαatom₀.1 (pow_nonneg hδatom.1.le _)).trans
    (backtrackStep_ge_of_le (hαatom.trans hαatom₀.1) hδatom.1 hδatom.2.le hℓ)
  have hstepLatt := (mul_le_mul_of_nonneg_right hαlatt₀.1 (pow_nonneg hδlatt.1.le _)).trans
    (backtrackStep_ge_of_le (hαlatt.trans hαlatt₀.1) hδlatt.1 hδlatt.2.le hℓ)
  have hdec := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hstepAtom
    (sq_nonneg ‖Fatom (R k) (A k)‖)) (mul_le_mul_of_nonneg_right hstepLatt
      (sq_nonneg ‖tildeFlatt (R k) (A k)‖))) hη
  rw [panbbTrialAccepts_iff] at hacc
  have hEk1 : E (R (k + 1)) (A (k + 1)) ≤ EbarFn k - η * (αatomMin * δatom ^ ℓbar *
      ‖Fatom (R k) (A k)‖ ^ 2 + αlattMin * δlatt ^ ℓbar * ‖tildeFlatt (R k) (A k)‖ ^ 2) := by
    rw [hR, hA]; linarith
  exact surrogateEnergy_succ_le_of_descent (fun j ↦ E (R j) (A j)) hμ k hEk1

end TrajectoryTheorems

/-- State of the deterministic PANBB iteration at outer step `k`: current and previous
configurations `(R, A)` and `(Rprev, Aprev)`, adaptive truncation states `(gammaAtom, gammaLatt)`,
historical flags `(truncAtomHist, truncLattHist, directAcceptHist)`, and Zhang–Hager surrogate
values `(surrogateE, surrogateQ)`. -/
@[ext]
structure PanbbIterate (N : ℕ) where
  /-- Current atomic position matrix `R ∈ ℝ^(3 × N)`. -/
  R : Matrix (Fin 3) (Fin N) ℝ
  /-- Current lattice matrix `A ∈ ℝ^(3 × 3)`. -/
  A : Matrix (Fin 3) (Fin 3) ℝ
  /-- Previous outer iteration atomic position matrix `Rprev ∈ ℝ^(3 × N)`. -/
  Rprev : Matrix (Fin 3) (Fin N) ℝ
  /-- Previous outer iteration lattice matrix `Aprev ∈ ℝ^(3 × 3)`. -/
  Aprev : Matrix (Fin 3) (Fin 3) ℝ
  /-- Adaptive truncation state for atomic trial step sizes. -/
  gammaAtom : AdaptiveGammaState
  /-- Adaptive truncation state for lattice trial step sizes. -/
  gammaLatt : AdaptiveGammaState
  /-- History of active atomic step-size truncation flags indexed by outer step. -/
  truncAtomHist : ℕ → Bool
  /-- History of active lattice step-size truncation flags indexed by outer step. -/
  truncLattHist : ℕ → Bool
  /-- History of direct (`ℓ = 0`) line-search acceptance flags indexed by outer step. -/
  directAcceptHist : ℕ → Bool
  /-- Current Zhang–Hager nonmonotone surrogate energy `Ebar`. -/
  surrogateE : ℝ
  /-- Current Zhang–Hager normalization weight `q`. -/
  surrogateQ : ℝ

section DeterministicPanbbSequence

variable {N : ℕ}
  (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
  (Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ)
  (tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
  (scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
  (δatom δlatt η : ℝ) (μ : ℕ → ℝ)

section StepOps
variable (k : ℕ) (st : PanbbIterate N)

/-- Initial trial atomic step size computed at outer step `k` from `PanbbIterate`. -/
noncomputable def panbbStepInitAtom : ℝ :=
  let gAtom := if k = 0 then st.gammaAtom
    else updateAdaptiveGamma st.gammaAtom k st.truncAtomHist st.directAcceptHist
  panbbAtomInitStep k gAtom.γ ‖Fatom st.R st.A‖ N (st.R - st.Rprev)
    (Fatom st.Rprev st.Aprev - Fatom st.R st.A)
/-- Definitional expansion of `panbbStepInitAtom`. -/
theorem panbbStepInitAtom_def : panbbStepInitAtom Fatom k st =
    let gAtom := if k = 0 then st.gammaAtom
      else updateAdaptiveGamma st.gammaAtom k st.truncAtomHist st.directAcceptHist
    panbbAtomInitStep k gAtom.γ ‖Fatom st.R st.A‖ N (st.R - st.Rprev)
      (Fatom st.Rprev st.Aprev - Fatom st.R st.A) := rfl
/-- `panbbStepInitAtom` always lies in `[panbbAtomStepMin, panbbAtomStepMax]`. -/
theorem panbbStepInitAtom_mem_Icc : panbbStepInitAtom Fatom k st ∈
    Set.Icc panbbAtomStepMin panbbAtomStepMax := by
  rw [panbbStepInitAtom_def]; exact panbbAtomInitStep_mem_Icc k _ _ N _ _
/-- Initial trial lattice step size computed at outer step `k` from `PanbbIterate`. -/
noncomputable def panbbStepInitLatt : ℝ :=
  let gLatt := if k = 0 then st.gammaLatt
    else updateAdaptiveGamma st.gammaLatt k st.truncLattHist st.directAcceptHist
  panbbLattInitStep k gLatt.γ ‖tildeFlatt st.R st.A‖ N (st.A - st.Aprev)
    (tildeFlatt st.Rprev st.Aprev - tildeFlatt st.R st.A)
/-- Definitional expansion of `panbbStepInitLatt`. -/
theorem panbbStepInitLatt_def : panbbStepInitLatt tildeFlatt k st =
    let gLatt := if k = 0 then st.gammaLatt
      else updateAdaptiveGamma st.gammaLatt k st.truncLattHist st.directAcceptHist
    panbbLattInitStep k gLatt.γ ‖tildeFlatt st.R st.A‖ N (st.A - st.Aprev)
      (tildeFlatt st.Rprev st.Aprev - tildeFlatt st.R st.A) := rfl
/-- `panbbStepInitLatt` always lies in `[panbbLattStepMin, panbbLattStepMax]`. -/
theorem panbbStepInitLatt_mem_Icc : panbbStepInitLatt tildeFlatt k st ∈
    Set.Icc panbbLattStepMin panbbLattStepMax := by
  rw [panbbStepInitLatt_def]; exact panbbLattInitStep_mem_Icc k _ _ N _ _

local notation "initAtom" => panbbStepInitAtom Fatom k st
local notation "initLatt" => panbbStepInitLatt tildeFlatt k st

/-- Minimal backtracking index `ℓ : ℕ` satisfying `panbbTrialAccepts` at outer step `k`. -/
noncomputable def panbbBacktrackIndex : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, panbbTrialAccepts E Fatom tildeFlatt scaleLatt st.surrogateE η
      initAtom initLatt δatom δlatt st.R st.A ℓ then Nat.find h else 0
/-- Definitional expansion of `panbbBacktrackIndex`. -/
theorem panbbBacktrackIndex_def :
    panbbBacktrackIndex E Fatom tildeFlatt scaleLatt δatom δlatt η k st =
      by
        classical
        exact if h : ∃ ℓ : ℕ, panbbTrialAccepts E Fatom tildeFlatt scaleLatt st.surrogateE η
            initAtom initLatt δatom δlatt st.R st.A ℓ then Nat.find h else 0 := rfl

/-- Single outer step of the deterministic PANBB algorithm from `PanbbIterate N`. -/
noncomputable def panbbStep : PanbbIterate N := by
  classical
  let gAtom := if k = 0 then st.gammaAtom
    else updateAdaptiveGamma st.gammaAtom k st.truncAtomHist st.directAcceptHist
  let gLatt := if k = 0 then st.gammaLatt
    else updateAdaptiveGamma st.gammaLatt k st.truncLattHist st.directAcceptHist
  let fAtom := Fatom st.R st.A
  let fLatt := tildeFlatt st.R st.A
  let ℓ := panbbBacktrackIndex E Fatom tildeFlatt scaleLatt δatom δlatt η k st
  let Rnext := trialAtomPos st.R fAtom (backtrackStep initAtom δatom ℓ)
  let Anext := scaleLatt (interLatticeMat st.A fLatt (backtrackStep initLatt δlatt ℓ))
  let truncAtom := decide (k ≠ 0 ∧ truncationUpper gAtom.γ ‖fAtom‖ N <
    |abbStepsize k (st.R - st.Rprev) (Fatom st.Rprev st.Aprev - fAtom)|)
  let truncLatt := decide (k ≠ 0 ∧ truncationUpper gLatt.γ ‖fLatt‖ N <
    |abbStepsize k (st.A - st.Aprev) (tildeFlatt st.Rprev st.Aprev - fLatt)|)
  exact
    { R := Rnext, A := Anext, Rprev := st.R, Aprev := st.A,
      gammaAtom := gAtom, gammaLatt := gLatt,
      truncAtomHist := fun j ↦ if j = k then truncAtom else st.truncAtomHist j,
      truncLattHist := fun j ↦ if j = k then truncLatt else st.truncLattHist j,
      directAcceptHist := fun j ↦ if j = k then decide (ℓ = 0) else st.directAcceptHist j,
      surrogateE := (st.surrogateE + μ k * st.surrogateQ * E Rnext Anext) /
        (1 + μ k * st.surrogateQ),
      surrogateQ := μ k * st.surrogateQ + 1 }

local notation "stepSt" => panbbStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k st

/-- `surrogateQ` update under `panbbStep`. -/
@[simp, grind =]
theorem panbbStep_surrogateQ : (stepSt).surrogateQ = μ k * st.surrogateQ + 1 := rfl
/-- `surrogateE` update under `panbbStep`. -/
@[simp, grind =]
theorem panbbStep_surrogateE :
    (stepSt).surrogateE = (st.surrogateE + μ k * st.surrogateQ * E (stepSt).R (stepSt).A) /
      (1 + μ k * st.surrogateQ) := rfl

end StepOps

section SeqWithInit
variable (R₀ : Matrix (Fin 3) (Fin N) ℝ) (A₀ : Matrix (Fin 3) (Fin 3) ℝ)

/-- Initial PANBB state at `k = 0` from starting configuration `(R₀, A₀)`. -/
noncomputable def panbbInitIterate : PanbbIterate N where
  R := R₀; A := A₀; Rprev := R₀; Aprev := A₀; gammaAtom := ⟨panbbAtomGammaInit, 0⟩
  gammaLatt := ⟨panbbLattGammaInit, 0⟩; truncAtomHist := fun _ ↦ false
  truncLattHist := fun _ ↦ false; directAcceptHist := fun _ ↦ false
  surrogateE := E R₀ A₀; surrogateQ := 1
/-- Definitional expansion of `panbbInitIterate`. -/
theorem panbbInitIterate_def : panbbInitIterate E R₀ A₀ =
    { R := R₀, A := A₀, Rprev := R₀, Aprev := A₀, gammaAtom := ⟨panbbAtomGammaInit, 0⟩,
      gammaLatt := ⟨panbbLattGammaInit, 0⟩, truncAtomHist := fun _ ↦ false,
      truncLattHist := fun _ ↦ false, directAcceptHist := fun _ ↦ false,
      surrogateE := E R₀ A₀, surrogateQ := 1 } := rfl
/-- Deterministic PANBB state sequence `k ↦ PanbbIterate N` starting from `(R₀, A₀)`. -/
noncomputable def panbbIterateSeq : ℕ → PanbbIterate N
  | 0 => panbbInitIterate E R₀ A₀
  | k + 1 => panbbStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k (panbbIterateSeq k)

local notation "seq" => panbbIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀

/-- Base case `panbbIterateSeq ... 0 = panbbInitIterate E R₀ A₀`. -/
@[simp, grind =]
theorem panbbIterateSeq_zero : seq 0 = panbbInitIterate E R₀ A₀ := rfl
/-- Recursive step for `panbbIterateSeq`. -/
theorem panbbIterateSeq_succ (k : ℕ) :
    seq (k + 1) = panbbStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k (seq k) := rfl
/-- Along `panbbIterateSeq`, `surrogateQ` equals `surrogateWeight μ k`. -/
theorem panbbIterateSeq_surrogateQ (k : ℕ) : (seq k).surrogateQ = surrogateWeight μ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [panbbIterateSeq_succ, panbbStep_surrogateQ, surrogateWeight_succ, ih]
/-- Along `panbbIterateSeq`, `surrogateE` equals the Zhang–Hager `surrogateEnergy` of the
energy sequence `j ↦ E (seq j).R (seq j).A`. -/
theorem panbbIterateSeq_surrogateE (k : ℕ) :
    (seq k).surrogateE = surrogateEnergy (fun j ↦ E (seq j).R (seq j).A) μ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [panbbIterateSeq_succ, panbbStep_surrogateE, surrogateEnergy_succ, ih,
      panbbIterateSeq_surrogateQ, ← panbbIterateSeq_succ]
/-- Whenever backtracking terminates at every outer iteration, the deterministic PANBB sequence
satisfies `IsSafeguardedPanbbSeq` with the default box bounds `[10⁻⁵, 10]` and `[10⁻⁷, 0.1]`. -/
theorem isSafeguardedPanbbSeq_panbbIterateSeq
    (hδatom : δatom ∈ Set.Ioo 0 1) (hδlatt : δlatt ∈ Set.Ioo 0 1)
    (hterm : ∀ k : ℕ, ∃ ℓ : ℕ, panbbTrialAccepts E Fatom tildeFlatt scaleLatt
      (seq k).surrogateE η (panbbStepInitAtom Fatom k (seq k))
      (panbbStepInitLatt tildeFlatt k (seq k)) δatom δlatt (seq k).R (seq k).A ℓ) :
    IsSafeguardedPanbbSeq E Fatom tildeFlatt scaleLatt
      panbbAtomStepMin panbbAtomStepMax panbbLattStepMin panbbLattStepMax δatom δlatt η μ
      (fun k ↦ (seq k).R) (fun k ↦ (seq k).A) := by
  classical
  rw [isSafeguardedPanbbSeq_def]; refine ⟨hδatom, hδlatt, fun k ↦ ?_⟩
  have hk := hterm k
  have hEbar := panbbIterateSeq_surrogateE E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ k
  refine ⟨panbbStepInitAtom Fatom k (seq k), panbbStepInitAtom_mem_Icc Fatom k (seq k),
    panbbStepInitLatt tildeFlatt k (seq k), panbbStepInitLatt_mem_Icc tildeFlatt k (seq k),
    panbbBacktrackIndex E Fatom tildeFlatt scaleLatt δatom δlatt η k (seq k), ?_, ?_, rfl, rfl⟩
  · rw [← hEbar, panbbBacktrackIndex_def, dite_eq_left hk]; exact Nat.find_spec hk
  · intro m hm; rw [panbbBacktrackIndex_def, dite_eq_left hk] at hm; rw [← hEbar]
    exact Nat.find_min hk hm

end SeqWithInit

end DeterministicPanbbSequence

end SafeguardedPanbbTrajectories

end Papers.arxiv_2405_02934
