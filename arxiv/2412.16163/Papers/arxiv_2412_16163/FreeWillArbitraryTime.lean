/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v1),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16163.CounterexampleThm2
public import Papers.arxiv_2412_16163.TimeInvariant

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Free-Will Arbitrary Time Distributed Optimization (Remark 5)

Formalizes Remark 5 (`\label{FreeWill-T_Algorithm}`, eqs. 17a–17c) of Zhang, Guo, and Zhou
(`arXiv:2412.16163v1`): `IsFreeWillSol`, `IsFreeWillUnclippedSol`,
`counterexample_FreeWill_Algorithm` (`η = 3/4`), `unclipped_freeWill_no_sol_at_switch`,
`theorem_FreeWill_Algorithm_repaired` (`0 < η < 1/2`), and `freeWill_repaired_witness`.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
namespace Papers.arxiv_2412_16163
local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 1. Operators, Piecewise-Switched Gains, and Solution Predicates -/
section Definitions
/-- Exponential-saturation operator `(I_n - \exp(-\mathrm{diag}(z))) \mathbf{1}_n`. -/
def oneSubExpNeg {n : ℕ} (z : Euc n) : Euc n :=
  WithLp.toLp 2 (fun l : Fin n ↦ 1 - Real.exp (-z l))
/-- Defining formula for `oneSubExpNeg`. -/
theorem oneSubExpNeg_def {n : ℕ} (z : Euc n) :
    oneSubExpNeg z = WithLp.toLp 2 (fun l : Fin n ↦ 1 - Real.exp (-z l)) := by rfl
/-- Coordinate evaluation of `oneSubExpNeg`. -/
@[simp] theorem oneSubExpNeg_apply {n : ℕ} (z : Euc n) (l : Fin n) :
    oneSubExpNeg z l = 1 - Real.exp (-z l) := by rfl
/-- `oneSubExpNeg` vanishes at zero. -/
@[simp] theorem oneSubExpNeg_zero {n : ℕ} : oneSubExpNeg (0 : Euc n) = 0 := by ext l; simp
/-- Continuity of `oneSubExpNeg`. -/
theorem continuous_oneSubExpNeg {n : ℕ} : Continuous (oneSubExpNeg (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun l ↦
    continuous_const.sub (Real.continuous_exp.comp (PiLp.continuous_apply 2 _ l).neg)
/-- Local consensus auxiliary variable `\chi_i(x)`. -/
def freeWillChi {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Euc n) (i : Fin N) :
    Euc n := oneSubExpNeg (∑ j : Fin N, A i j • (x i - x j))
/-- Defining formula for `freeWillChi`. -/
theorem freeWillChi_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Euc n) (i : Fin N) :
    freeWillChi A x i = oneSubExpNeg (∑ j : Fin N, A i j • (x i - x j)) := by rfl
/-- State continuity of `freeWillChi`. -/
theorem continuous_freeWillChi_state {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    Continuous (fun x : Fin N → Euc n ↦ freeWillChi A x i) :=
  continuous_oneSubExpNeg.comp <| continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_const (y := A i j)).smul ((continuous_apply i).sub (continuous_apply j))
/-- Consensus coupling sum `\sum_j a_{ij}(\chi_i - \chi_j)` for the free-will algorithm. -/
def freeWillCoupling {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Euc n) (i : Fin N) :
    Euc n := ∑ j : Fin N, A i j • (freeWillChi A x i - freeWillChi A x j)
/-- Defining formula for `freeWillCoupling`. -/
theorem freeWillCoupling_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Euc n)
    (i : Fin N) : freeWillCoupling A x i =
      ∑ j : Fin N, A i j • (freeWillChi A x i - freeWillChi A x j) := by rfl
/-- Time continuity of `freeWillCoupling` along continuous trajectories. -/
theorem continuousOn_freeWillCoupling {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {x : Fin N → ℝ → Euc n} (hx : ∀ j, ContinuousOn (x j) (Ici 0)) (i : Fin N) :
    ContinuousOn (fun τ ↦ freeWillCoupling A (fun j ↦ x j τ) i) (Ici 0) :=
  (continuous_finsetSum Finset.univ fun j _ ↦ (continuous_const (y := A i j)).smul
    ((continuous_freeWillChi_state A i).sub (continuous_freeWillChi_state A j))
    ).comp_continuousOn (continuousOn_pi.mpr hx)
/-- Piecewise-switched sliding gain `k / (\eta T_m - t)` for `t < \eta T_m` and `0` after. -/
def freeWillSlidingGain (k η Tm t : ℝ) : ℝ := if t < η * Tm then k / (η * Tm - t) else 0
/-- Defining formula for `freeWillSlidingGain`. -/
theorem freeWillSlidingGain_def (k η Tm t : ℝ) :
    freeWillSlidingGain k η Tm t = if t < η * Tm then k / (η * Tm - t) else 0 := by rfl
/-- Evaluation of `freeWillSlidingGain` before `η * Tm`. -/
theorem freeWillSlidingGain_of_lt {k η Tm t : ℝ} (ht : t < η * Tm) :
    freeWillSlidingGain k η Tm t = k / (η * Tm - t) := ite_eq_left_iff.mpr (absurd ht)
/-- Evaluation of `freeWillSlidingGain` at or after `η * Tm`. -/
theorem freeWillSlidingGain_of_le {k η Tm t : ℝ} (ht : η * Tm ≤ t) :
    freeWillSlidingGain k η Tm t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)
/-- Piecewise-switched consensus gain `c / ((1 - \eta) T_m - t)` for `t < (1 - \eta) T_m`. -/
def freeWillConsensusGain (c η Tm t : ℝ) : ℝ :=
  if t < (1 - η) * Tm then c / ((1 - η) * Tm - t) else 0
/-- Defining formula for `freeWillConsensusGain`. -/
theorem freeWillConsensusGain_def (c η Tm t : ℝ) : freeWillConsensusGain c η Tm t =
    if t < (1 - η) * Tm then c / ((1 - η) * Tm - t) else 0 := by rfl
/-- Evaluation of `freeWillConsensusGain` before `(1 - η) * Tm`. -/
theorem freeWillConsensusGain_of_lt {c η Tm t : ℝ} (ht : t < (1 - η) * Tm) :
    freeWillConsensusGain c η Tm t = c / ((1 - η) * Tm - t) := ite_eq_left_iff.mpr (absurd ht)
/-- Evaluation of `freeWillConsensusGain` at or after `(1 - η) * Tm`. -/
theorem freeWillConsensusGain_of_le {c η Tm t : ℝ} (ht : (1 - η) * Tm ≤ t) :
    freeWillConsensusGain c η Tm t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)
/-- Solution predicate for the piecewise-switched free-will arbitrary-time algorithm. -/
def IsFreeWillSol {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → Euc n → Euc n)
    (k η Tm c : ℝ) (x s : Fin N → ℝ → Euc n) : Prop :=
  (∀ i, ContinuousOn (x i) (Ici 0)) ∧ (∀ i, ContinuousOn (s i) (Ici 0)) ∧
  (∀ i, ∀ T > (0 : ℝ), IntervalIntegrable (fun τ ↦ freeWillConsensusGain c η Tm τ •
    freeWillCoupling A (fun j ↦ x j τ) i) volume 0 T) ∧
  (∀ i, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) + ∫ τ in (0 : ℝ)..t,
    freeWillConsensusGain c η Tm τ • freeWillCoupling A (fun j ↦ x j τ) i) ∧
  (∀ i, ∀ t > (0 : ℝ), t ≠ η * Tm → t ≠ (1 - η) * Tm → ∃ dx, HasDerivAt (x i) dx t ∧
    fderiv ℝ (g i) (x i t) dx = -(freeWillSlidingGain k η Tm t • oneSubExpNeg (s i t) +
      freeWillConsensusGain c η Tm t • freeWillCoupling A (fun j ↦ x j t) i))
/-- Defining condition of `IsFreeWillSol`. -/
theorem isFreeWillSol_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → Euc n → Euc n)
    (k η Tm c : ℝ) (x s : Fin N → ℝ → Euc n) : IsFreeWillSol A g k η Tm c x s =
    ((∀ i, ContinuousOn (x i) (Ici 0)) ∧ (∀ i, ContinuousOn (s i) (Ici 0)) ∧
      (∀ i, ∀ T > (0 : ℝ), IntervalIntegrable (fun τ ↦ freeWillConsensusGain c η Tm τ •
        freeWillCoupling A (fun j ↦ x j τ) i) volume 0 T) ∧
      (∀ i, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) + ∫ τ in (0 : ℝ)..t,
        freeWillConsensusGain c η Tm τ • freeWillCoupling A (fun j ↦ x j τ) i) ∧
      (∀ i, ∀ t > (0 : ℝ), t ≠ η * Tm → t ≠ (1 - η) * Tm → ∃ dx, HasDerivAt (x i) dx t ∧
        fderiv ℝ (g i) (x i t) dx = -(freeWillSlidingGain k η Tm t • oneSubExpNeg (s i t) +
          freeWillConsensusGain c η Tm t • freeWillCoupling A (fun j ↦ x j t) i))) := by rfl
/-- Equivalence between `IsFreeWillSol` and the explicit inverse-Hessian ODE form. -/
theorem isFreeWillSol_iff_hessianEquiv {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {k η Tm c : ℝ} {x s : Fin N → ℝ → Euc n} :
    IsFreeWillSol A g k η Tm c x s ↔ (∀ i, ContinuousOn (x i) (Ici 0)) ∧
      (∀ i, ContinuousOn (s i) (Ici 0)) ∧ (∀ i, ∀ T > (0 : ℝ), IntervalIntegrable (fun τ ↦
        freeWillConsensusGain c η Tm τ • freeWillCoupling A (fun j ↦ x j τ) i) volume 0 T) ∧
      (∀ i, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) + ∫ τ in (0 : ℝ)..t,
        freeWillConsensusGain c η Tm τ • freeWillCoupling A (fun j ↦ x j τ) i) ∧
      (∀ i, ∀ t > (0 : ℝ), t ≠ η * Tm → t ≠ (1 - η) * Tm → HasDerivAt (x i)
        (-((hessianEquiv (hf i) (x i t)).symm (freeWillSlidingGain k η Tm t •
          oneSubExpNeg (s i t) + freeWillConsensusGain c η Tm t •
            freeWillCoupling A (fun j ↦ x j t) i))) t) := by
  simp only [isFreeWillSol_def, and_congr_right_iff]; intro _ _ _ _
  refine forall₂_congr fun i t ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_; set e := hessianEquiv (hf i) (x i t)
  exact ⟨fun ⟨dx, hdx, he⟩ ↦ (show dx = _ by
    rw [← e.symm_apply_apply dx, hessianEquiv_apply (hf i) (x i t), he, map_neg]) ▸ hdx,
    fun hd ↦ ⟨_, hd, by rw [map_neg, ← hessianEquiv_apply (hf i), e.apply_symm_apply]⟩⟩
/-- Literal unswitched solution predicate for Eqs. (17a)–(17c) without clamping gains. -/
def IsFreeWillUnclippedSol {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → Euc n → Euc n)
    (k η Tm c : ℝ) (x s : Fin N → ℝ → Euc n) : Prop :=
  (∀ i, ContinuousOn (x i) (Ici 0)) ∧ (∀ i, ContinuousOn (s i) (Ici 0)) ∧
  (∀ i, ∀ T > (0 : ℝ), IntervalIntegrable (fun τ ↦
    (c / ((1 - η) * Tm - τ)) • freeWillCoupling A (fun j ↦ x j τ) i) volume 0 T) ∧
  (∀ i, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) + ∫ τ in (0 : ℝ)..t,
    (c / ((1 - η) * Tm - τ)) • freeWillCoupling A (fun j ↦ x j τ) i) ∧
  (∀ i, ∀ t > (0 : ℝ), t ≠ η * Tm → t ≠ (1 - η) * Tm → ∃ dx, HasDerivAt (x i) dx t ∧
    fderiv ℝ (g i) (x i t) dx = -((k / (η * Tm - t)) • oneSubExpNeg (s i t) +
      (c / ((1 - η) * Tm - t)) • freeWillCoupling A (fun j ↦ x j t) i))
/-- Defining condition of `IsFreeWillUnclippedSol`. -/
theorem isFreeWillUnclippedSol_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Euc n → Euc n) (k η Tm c : ℝ) (x s : Fin N → ℝ → Euc n) :
    IsFreeWillUnclippedSol A g k η Tm c x s =
    ((∀ i, ContinuousOn (x i) (Ici 0)) ∧ (∀ i, ContinuousOn (s i) (Ici 0)) ∧
      (∀ i, ∀ T > (0 : ℝ), IntervalIntegrable (fun τ ↦ (c / ((1 - η) * Tm - τ)) •
        freeWillCoupling A (fun j ↦ x j τ) i) volume 0 T) ∧
      (∀ i, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) + ∫ τ in (0 : ℝ)..t,
        (c / ((1 - η) * Tm - τ)) • freeWillCoupling A (fun j ↦ x j τ) i) ∧
      (∀ i, ∀ t > (0 : ℝ), t ≠ η * Tm → t ≠ (1 - η) * Tm → ∃ dx, HasDerivAt (x i) dx t ∧
        fderiv ℝ (g i) (x i t) dx = -((k / (η * Tm - t)) • oneSubExpNeg (s i t) +
          (c / ((1 - η) * Tm - t)) • freeWillCoupling A (fun j ↦ x j t) i))) := by rfl
end Definitions

/-! ### 2. Shared Calculus, Embedding, and Graph Helpers -/
section Helpers
private lemma hasDerivAt_Iio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {df : E} {a t : ℝ} (ht : t < a) (hg : HasDerivAt g df t) (h : ∀ τ < a, f τ = g τ) :
    HasDerivAt f df t := hg.congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds ht) h)
private lemma hasDerivAt_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {df : E} {a t : ℝ} (ht : a < t) (hg : HasDerivAt g df t) (h : ∀ τ > a, f τ = g τ) :
    HasDerivAt f df t := hg.congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds ht) h)
private lemma ite_pos' {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ite_neg' {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private def sc (r : ℝ) : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
@[simp] private lemma sc_apply (r : ℝ) (l : Fin 1) : sc r l = r := rfl
private lemma sc_zero : sc 0 = 0 := rfl
private lemma sc_smul (a b : ℝ) : a • sc b = sc (a * b) := rfl
private lemma sc_neg (a : ℝ) : -sc a = sc (-a) := rfl
private lemma norm_sc (r : ℝ) : ‖sc r‖ = |r| := by
  simpa [EuclideanSpace.norm_eq] using Real.sqrt_sq_eq_abs r
private lemma continuous_sc : Continuous sc :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
private lemma hasDerivAt_sc {u : ℝ → ℝ} {du t : ℝ} (hu : HasDerivAt u du t) :
    HasDerivAt (fun τ ↦ sc (u τ)) (sc du) t := by
  simpa only [show ∀ r, r • sc 1 = sc r from fun r ↦ by ext; simp] using hu.smul_const (sc 1)
private lemma hasDerivAt_coord {n : ℕ} {s : ℝ → Euc n} {ds : Euc n} {t : ℝ}
    (h : HasDerivAt s ds t) (l : Fin n) : HasDerivAt (fun τ ↦ s τ l) (ds l) t :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) l).hasFDerivAt.comp_hasDerivAt t h
private lemma coord_cont {n : ℕ} {u : ℝ → Euc n} {s : Set ℝ} (h : ContinuousOn u s) (l : Fin n) :
    ContinuousOn (fun τ ↦ u τ l) s := (PiLp.continuous_apply 2 _ l).comp_continuousOn h
private lemma isStronglyConvexSmoothCost_quad {n : ℕ} (b : Euc n) :
    IsStronglyConvexSmoothCost (fun z : Euc n ↦ ‖z - b‖ ^ 2 / 2) (fun z ↦ z - b) 1 1 :=
  isStronglyConvexSmoothCost_iff.mpr ⟨zero_lt_one, zero_lt_one, ((contDiff_id.sub
    contDiff_const).norm_sq ℝ).div_const 2, ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ by
      have hxy := norm_sub_sq_real (x - b) (y - b); rw [sub_sub_sub_cancel_right] at hxy
      simp only [show a • x + c • y - b = a • (x - b) + c • (y - b) by rw [smul_sub, smul_sub,
        sub_add_sub_comm, ← add_smul, hac, one_smul], norm_add_sq_real, norm_smul, hxy,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hc, real_inner_smul_left, mul_pow,
        real_inner_smul_right, smul_eq_mul, show a ^ 2 = a - a * c by nlinarith,
        show c ^ 2 = c - a * c by nlinarith]; linarith⟩, TauCeti.hasLipschitzGrad_iff.mpr
    ⟨zero_le_one, fun z ↦ by
      simpa [Function.comp_def] using ((TauCeti.hasLipschitzGrad_half_norm_sq
        (E := Euc n)).hasFDerivAt (z - b)).comp z ((hasFDerivAt_id z).sub_const b)
    , fun _ _ ↦ by simp⟩⟩
private lemma antitone_Icc' {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ d ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hc (fun t ht ↦ (hd t
    (by rwa [interior_Icc] at ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    fun t ht ↦ let ⟨_, h1, h2⟩ := hd t (by rwa [interior_Icc] at ht); h1.deriv ▸ h2
private lemma const_avoiding {f : ℝ → ℝ} {a b p : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ p → HasDerivAt f 0 t) : f b = f a :=
  let hz u v huv hcu (hdu : ∀ t ∈ Ioo u v, HasDerivAt f 0 t) := le_antisymm
    (antitone_Icc' hcu (fun t ht ↦ ⟨0, hdu t ht, le_rfl⟩) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)
    (neg_le_neg_iff.mp <| antitone_Icc' hcu.neg (fun t ht ↦ ⟨0, by simpa using (hdu t ht).neg,
      le_rfl⟩) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)
  if hp : p ∈ Ioo a b then (hz p b hp.2.le (hc.mono (Icc_subset_Icc_left hp.1.le)) fun t ht ↦
    hd t ⟨hp.1.trans ht.1, ht.2⟩ ht.1.ne').trans (hz a p hp.1.le (hc.mono
    (Icc_subset_Icc_right hp.2.le)) fun t ht ↦ hd t ⟨ht.1, ht.2.trans hp.2⟩ ht.2.ne)
  else hz a b hab hc fun t ht ↦ hd t ht fun h ↦ hp (h ▸ ht)
private lemma sliding_factor_const {σ k t₁ p a b : ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hpos : ∀ τ ∈ Icc a b, 0 < σ * (t₁ - τ))
    (hder : ∀ τ ∈ Ioo a b, τ ≠ p → HasDerivAt u (-(k / (t₁ - τ)) * (1 - Real.exp (-u τ))) τ) :
    (Real.exp (u b) - 1) * (σ * (t₁ - b)) ^ (-k) =
      (Real.exp (u a) - 1) * (σ * (t₁ - a)) ^ (-k) :=
  const_avoiding (p := p) hab (((Real.continuous_exp.comp_continuousOn hu).sub
    continuousOn_const).mul ((continuousOn_const.mul (continuousOn_const.sub
    continuousOn_id)).rpow_const fun τ hτ ↦ Or.inl (hpos τ hτ).ne')) fun τ hτ hτp ↦ by
    have hw := hpos τ (Ioo_subset_Icc_self hτ)
    refine ((((hder τ hτ hτp).exp.sub_const 1).congr_deriv (by rw [mul_left_comm, mul_sub,
      mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero])).mul ((((hasDerivAt_id
      τ).const_sub t₁).const_mul σ).rpow_const (p := -k) (Or.inl hw.ne'))).congr_deriv ?_
    rw [id_eq, show (-k - 1 : ℝ) = -k + (-1) by ring, Real.rpow_add hw, Real.rpow_neg_one]
    field_simp [hw.ne', right_ne_zero_of_mul hw.ne', left_ne_zero_of_mul hw.ne']; ring
private lemma nonneg_of_deriv_nonneg {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h0 : 0 ≤ f 0)
    (hd : ∀ s > (0 : ℝ), f s < 0 → ∃ d, HasDerivAt f d s ∧ 0 ≤ d) : ∀ t ≥ (0 : ℝ), 0 ≤ f t := by
  intro t ht; by_contra hlt
  obtain ⟨hm, hm0⟩ := ((hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici).csSup_mem ⟨0, ⟨le_rfl, ht⟩, h0⟩ ⟨t, fun _ h ↦ h.1.2⟩
  have hs := lt_of_le_of_ne hm.2 fun h ↦ not_le_of_gt (not_le.mp hlt) (h ▸ hm0)
  have hle := (antitone_Icc' (hc.mono fun s (hs : s ∈ Icc _ t) ↦ hm.1.trans hs.1).neg fun s hs ↦
    let ⟨d, hds, _⟩ := hd s (hm.1.trans_lt hs.1) <| not_le.mp fun hn ↦ not_le_of_gt hs.1
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hm.1.trans hs.1.le, hs.2.le⟩, hn⟩)
    ⟨-d, hds.neg, by linarith⟩) ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs.le
  change -f t ≤ -f (sSup (Icc 0 t ∩ f ⁻¹' Ici 0)) at hle; linarith [Set.mem_Ici.mp hm0]
private lemma int_hasDerivAt_avoiding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} {t t₂ : ℝ} (ht0 : 0 < t) (ht2 : t ≠ t₂)
    (hint : ∀ a > (0 : ℝ), IntervalIntegrable F volume 0 a)
    (hcont : ∀ a b : ℝ, 0 < a → a < t → t < b → t₂ ∉ Icc a b → ContinuousOn F (Icc a b)) :
    HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, F u) (F t) t := by
  obtain ⟨a, b, ha0, hat, htb, hn⟩ : ∃ a b, 0 < a ∧ a < t ∧ t < b ∧ t₂ ∉ Icc a b :=
    (lt_or_gt_of_ne ht2).elim
      (fun _ ↦ ⟨t / 2, (t + t₂) / 2, by linarith, by linarith, by linarith,
        fun m ↦ by linarith [m.2]⟩)
      (fun h ↦ ⟨(max 0 t₂ + t) / 2, t + 1, by linarith [le_max_left 0 t₂],
        by linarith [max_lt ht0 h], by linarith, fun m ↦ by linarith [m.1, le_max_right 0 t₂]⟩)
  have hF := hcont a b ha0 hat htb hn; have hnh := Icc_mem_nhds hat htb
  exact ((intervalIntegral.integral_hasDerivAt_right ((hF.mono (Icc_subset_Icc_right
    htb.le)).intervalIntegrable_of_Icc hat.le) ⟨Icc a b, hnh, hF.aestronglyMeasurable
    measurableSet_Icc⟩ (hF.continuousAt hnh)).const_add (∫ u in (0 : ℝ)..a, F
    u)).congr_of_eventuallyEq (Filter.mem_of_superset hnh fun τ hτ ↦
      (intervalIntegral.integral_add_adjacent_intervals (hint a ha0)
        ((hF.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)).symm)
private lemma continuousOn_freeWillTerm {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {x : Fin N → ℝ → Euc n} (hx : ∀ j, ContinuousOn (x j) (Ici 0)) (c η Tm : ℝ) (i : Fin N)
    {a b : ℝ} (ha0 : 0 < a) (hnot : (1 - η) * Tm ∉ Icc a b) : ContinuousOn (fun τ ↦
      freeWillConsensusGain c η Tm τ • freeWillCoupling A (fun j ↦ x j τ) i) (Icc a b) :=
  (if hlt : a < (1 - η) * Tm then let hle := lt_of_not_ge fun hge ↦ hnot ⟨hlt.le, hge⟩
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun _ (hτ : _ ∈ Icc a b) ↦
      (sub_pos.mpr (lt_of_le_of_lt hτ.2 hle)).ne').congr fun _ hτ ↦
      freeWillConsensusGain_of_lt (lt_of_le_of_lt hτ.2 hle)
  else continuousOn_const.congr fun _ hτ ↦ freeWillConsensusGain_of_le
    ((not_lt.mp hlt).trans hτ.1)).smul ((continuousOn_freeWillCoupling A hx i).mono
    fun _ h ↦ ha0.le.trans h.1)
private lemma sliding_deriv_of_int {N n : ℕ} {f : Fin N → Euc n → ℝ}
    {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {x s : Fin N → ℝ → Euc n} {F : ℝ → Euc n} {S : Euc n} {i : Fin N} {t t₂ : ℝ} (ht0 : 0 < t)
    (ht2 : t ≠ t₂) (hint : ∀ a > (0 : ℝ), IntervalIntegrable F volume 0 a)
    (hcont : ∀ a b : ℝ, 0 < a → a < t → t < b → t₂ ∉ Icc a b → ContinuousOn F (Icc a b))
    (hs_eq : ∀ τ ≥ (0 : ℝ), s i τ = g i (x i τ) + ∫ u in (0 : ℝ)..τ, F u) {dx : Euc n}
    (hdx : HasDerivAt (x i) dx t) (hHdx : fderiv ℝ (g i) (x i t) dx = -(S + F t)) :
    HasDerivAt (s i) (-S) t :=
  ((((differentiable_grad_of_isStronglyConvexSmoothCost (hf i) (x i t)).hasFDerivAt).comp_hasDerivAt
    t hdx).add (int_hasDerivAt_avoiding ht0 ht2 hint hcont) |>.congr_deriv
    (by rw [hHdx]; abel)).congr_of_eventuallyEq (Filter.mem_of_superset (Ici_mem_nhds ht0) hs_eq)
private lemma sum_freeWillCoupling_eq_zero {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsymm : A.IsSymm) (x : Fin N → Euc n) : ∑ i : Fin N, freeWillCoupling A x i = 0 := by
  simp_rw [freeWillCoupling_def]; exact sum_odd_coupling_eq_zero fun i j ↦ by
    rw [hsymm.apply i j, show freeWillChi A x j - freeWillChi A x i =
      -(freeWillChi A x i - freeWillChi A x j) by abel, smul_neg]
private lemma sum_inner_laplacian {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hsymm : A.IsSymm)
    (x : Fin N → Euc n) : ∑ i : Fin N, ⟪x i, ∑ j : Fin N, A i j • (x i - x j)⟫ =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i - x j‖ ^ 2 := by
  simp_rw [inner_sum, sum_inner_odd_coupling_eq_half x (F := fun i j ↦ A i j • (x i - x j))
    fun i j ↦ by rw [hsymm.apply i j, show x j - x i = -(x i - x j) by abel, smul_neg],
    real_inner_smul_right, real_inner_self_eq_norm_sq]
private lemma eq_of_laplacian_eq_zero {N n : ℕ} [Nontrivial (Fin N)]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A) {u : Fin N → Euc n}
    (hu : ∀ i : Fin N, ∑ j : Fin N, A i j • (u i - u j) = 0) : ∀ i j : Fin N, u i = u j := by
  obtain ⟨_, hnn, hsymm, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  have hsum0 : ∑ i : Fin N, ‖u i - (N : ℝ)⁻¹ • ∑ k : Fin N, u k‖ ^ 2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by
      have h0 : ∑ i : Fin N, ⟪u i, ∑ j : Fin N, A i j • (u i - u j)⟫ = 0 := by simp [hu]
      rw [sum_inner_laplacian hsymm u] at h0
      linarith [sum_weight_norm_sub_sq_ge_two_mul_algConn hnn u])
      (hsymm.algebraicConnectivity_pos_of_connected hnn hconn))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have heq (i) := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  intro i j; rw [heq i, heq j]
end Helpers

/-! ### 3. Counterexample for `η ≥ 1/2` and Unclipped Switch Singularities -/
section Counterexample
private def ceS1 (t : ℝ) : ℝ :=
  if t ≤ 3 / 4 then Real.log (max 1 (1 + (Real.exp 2 - 1) * (1 - 4 / 3 * t))) else 0
private lemma ceS1_gt1 {t : ℝ} (ht : t < 3 / 4) :
    1 < 1 + (Real.exp 2 - 1) * (1 - 4 / 3 * t) := by
  have := Real.one_lt_exp_iff.mpr zero_lt_two; nlinarith
private lemma ceS1_eq {t : ℝ} (ht : t < 3 / 4) :
    ceS1 t = Real.log (1 + (Real.exp 2 - 1) * (1 - 4 / 3 * t)) := by
  rw [ceS1, ite_pos' _ _ ht.le, max_eq_right (ceS1_gt1 ht).le]
private lemma ceS1_le {t : ℝ} (ht : 3 / 4 ≤ t) : ceS1 t = 0 :=
  ht.eq_or_lt.elim (fun h ↦ by simp [ceS1, ← h]) fun h ↦ ite_neg' _ _ (not_le.mpr h)
private lemma continuous_ceS1 : Continuous ceS1 :=
  Continuous.if_le (continuous_iff_continuousAt.mpr fun _ ↦ ContinuousAt.log (by fun_prop)
    (zero_lt_one.trans_le (le_max_left _ _)).ne') continuous_const continuous_id
    continuous_const fun _ ht ↦ by subst ht; norm_num
private lemma hasDerivAt_ceS1 {t : ℝ} (ht : t < 3 / 4) :
    HasDerivAt ceS1 (-(1 / (3 / 4 - t)) * (1 - Real.exp (-ceS1 t))) t := by
  have hu := zero_lt_one.trans (ceS1_gt1 ht); have hne := (sub_pos.mpr ht).ne'
  refine (hasDerivAt_Iio ht ((((((hasDerivAt_id t).const_mul (4 / 3)).const_sub 1).const_mul
    (Real.exp 2 - 1)).const_add 1).log hu.ne') fun _ ↦ ceS1_eq).congr_deriv ?_
  dsimp only [id_eq]; rw [ceS1_eq ht, Real.exp_neg, Real.exp_log hu, inv_eq_one_div,
    one_sub_div hu.ne', add_sub_cancel_left, show -(1 / (3 / 4 - t)) * ((Real.exp 2 - 1) *
    (1 - 4 / 3 * t) / (1 + (Real.exp 2 - 1) * (1 - 4 / 3 * t))) = -((3 / 4 - t) / (3 / 4 - t)) *
    ((Real.exp 2 - 1) * (4 / 3) / (1 + (Real.exp 2 - 1) * (1 - 4 / 3 * t))) by ring, div_self hne]
  ring
private def ceTau (τ : ℝ) : ℝ := (1 / 4 : ℝ) * (1 - Real.exp (-max τ 0))
private def ceForcing (τ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-max τ 0) / (3 / 4 - ceTau τ) * (1 - Real.exp (-ceS1 (ceTau τ)))
private lemma ceForcing_bounds (τ : ℝ) : 0 ≤ ceForcing τ ∧ ceForcing τ ≤ 1 / 2 ∧
    (0 ≤ τ → ceForcing τ ≤ (1 / 2 : ℝ) * Real.exp (-τ)) := by
  have htau : ceTau τ < 1 / 4 := by rw [ceTau]; linarith [Real.exp_pos (-max τ 0)]
  have hcs : 0 ≤ ceS1 (ceTau τ) := if h : ceTau τ < 3 / 4 then
    (ceS1_eq h ▸ Real.log_pos (ceS1_gt1 h)).le else (ceS1_le (not_lt.mp h)).ge
  have h1 : 0 ≤ 1 - Real.exp (-ceS1 (ceTau τ)) ∧ 1 - Real.exp (-ceS1 (ceTau τ)) ≤ 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcs)),
      by linarith [Real.exp_pos (-ceS1 (ceTau τ))]⟩
  have hle : ceForcing τ ≤ (1 / 2 : ℝ) * Real.exp (-max τ 0) :=
    ((mul_le_of_le_one_right (div_nonneg (by positivity) (by linarith)) h1.2).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith))).trans_eq (by ring)
  have hex := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right τ 0))
  exact ⟨mul_nonneg (div_nonneg (by positivity) (by linarith)) h1.1, hle.trans (by linarith),
    fun hτ ↦ by rwa [max_eq_left hτ] at hle⟩
private lemma self_le_sinh {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  simpa [Real.sinh_zero] using (antitone_Icc' (continuousOn_id.sub
    Real.continuous_sinh.continuousOn) fun t _ ↦ ⟨1 - Real.cosh t, (hasDerivAt_id t).sub
    (Real.hasDerivAt_sinh t), by linarith [Real.one_le_cosh t]⟩) ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
private lemma sinh_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : Real.sinh u ≤ 2 * u := by
  simpa [Real.sinh_zero] using (antitone_Icc' (Real.continuous_sinh.continuousOn.sub
    (continuousOn_id.const_mul 2)) fun t ht ↦ ⟨Real.cosh t - 2, (Real.hasDerivAt_sinh t).sub
    ((hasDerivAt_id t).const_mul 2 |>.congr_deriv (mul_one 2)), by
      rw [Real.cosh_eq]; linarith [Real.exp_one_lt_d9, Real.exp_le_exp.mpr (ht.2.le.trans hu1),
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)]⟩) ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
private lemma exists_ce_D : ∃ D : ℝ → ℝ, D 0 = 0 ∧ ContinuousOn D (Ici 0) ∧
    (∀ τ ≥ (0 : ℝ), 0 ≤ D τ ∧ D τ ≤ (1 / 2 : ℝ) * Real.exp (-τ)) ∧
    ∀ τ > (0 : ℝ), HasDerivAt D (ceForcing τ - 4 * Real.sinh (D τ)) τ := by
  let cl : ℝ → ℝ := fun y ↦ max 0 (min y 1)
  let F : ℝ → ℝ → ℝ := fun τ y ↦ ceForcing τ - 4 * Real.sinh (cl y)
  have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    let htau : Continuous ceTau := (continuous_const.sub (Real.continuous_exp.comp
      (continuous_id.max continuous_const).neg)).const_mul (1 / 4 : ℝ)
    (((continuous_const.mul (Real.continuous_exp.comp (continuous_id.max
      continuous_const).neg)).div (continuous_const.sub htau) fun τ ↦ sub_ne_zero.mpr (by
      rw [ceTau]; linarith [Real.exp_pos (-max τ 0)])).mul (continuous_const.sub
      (Real.continuous_exp.comp (continuous_ceS1.comp htau).neg))).comp continuous_fst |>.sub
      (continuous_const.mul (Real.continuous_sinh.comp ((continuous_const.max
      (continuous_id.min continuous_const)).comp continuous_snd)))
  obtain ⟨D, hD0, hD_cont, hD_sol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := fun τ y ↦ {F τ y}) (t₀ := 0) (fun _ _ _ ↦ singleton_nonempty _) (fun _ _ _ ↦
    convex_singleton _) (fun _ _ ↦ (isClosed_Icc.preimage (continuous_fst.comp
    continuous_fst)).inter (isClosed_eq continuous_snd (hF_cont.comp continuous_fst))) (fun _ _ ↦
    ⟨1 / 2 + 4 * Real.sinh 1, by positivity, 0, le_rfl, fun τ _ y _ hv ↦ by
      rw [mem_singleton_iff.mp hv, Real.norm_eq_abs, abs_le, zero_mul, add_zero]
      have := Real.sinh_nonneg_iff.mpr (le_max_left (0 : ℝ) (min y 1))
      have := Real.sinh_le_sinh.mpr (max_le zero_le_one (min_le_right y 1))
      constructor <;> linarith [(ceForcing_bounds τ).1, (ceForcing_bounds τ).2.1]⟩) (0 : ℝ)
  have hD_der (τ : ℝ) (hτ : 0 < τ) : HasDerivAt D (F τ (D τ)) τ := by
    obtain ⟨_, _, hrep, hae⟩ := hD_sol (τ + 1) (by linarith)
    have hnh := Icc_mem_nhds hτ (lt_add_one τ)
    have hfg : ContinuousOn (fun s ↦ F s (D s)) (Icc 0 (τ + 1)) :=
      hF_cont.comp_continuousOn (continuousOn_id.prodMk (hD_cont.mono Icc_subset_Ici_self))
    refine ((intervalIntegral.integral_hasDerivAt_right ((hfg.mono (Icc_subset_Icc_right
      (lt_add_one τ).le)).intervalIntegrable_of_Icc hτ.le) ⟨Icc 0 (τ + 1), hnh,
      hfg.aestronglyMeasurable measurableSet_Icc⟩ (hfg.continuousAt hnh)).const_add
      (D 0)).congr_of_eventuallyEq (Filter.mem_of_superset hnh fun t ht ↦ by
      change D t = D 0 + ∫ s in (0 : ℝ)..t, F s (D s); rw [hrep t ht, add_left_cancel_iff]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsm
      rw [uIoc_of_le ht.1] at hsm
      exact mem_singleton_iff.mp (hs ⟨hsm.1.le, hsm.2.trans ht.2⟩))
  have hD_nn := nonneg_of_deriv_nonneg hD_cont hD0.symm.le fun s hs _ ↦ ⟨F s (D s), hD_der s hs,
    by dsimp only [F, cl]; rw [min_eq_left (by linarith), max_eq_left (by linarith),
      Real.sinh_zero]; linarith [(ceForcing_bounds s).1]⟩
  have hD_ub (τ : ℝ) (hτ : 0 ≤ τ) : D τ ≤ (1 / 2 : ℝ) * Real.exp (-τ) := sub_nonneg.mp <|
    nonneg_of_deriv_nonneg (f := fun r ↦ (1 / 2 : ℝ) * Real.exp (-r) - D r)
      (((Real.continuous_exp.comp continuous_neg).continuousOn.const_mul _).sub hD_cont)
      (by norm_num [hD0]) (fun s hs _ ↦ ⟨_, ((hasDerivAt_neg s).exp.const_mul _).sub
      (hD_der s hs), by
        have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
        have hcl : (1 / 2 : ℝ) * Real.exp (-s) ≤ cl (D s) := by
          dsimp only [cl]; rw [max_eq_right (le_min (hD_nn s hs.le) zero_le_one)]
          exact le_min (by linarith) (by linarith)
        linarith [(ceForcing_bounds s).2.2 hs.le, self_le_sinh ((mul_nonneg (by positivity)
          (Real.exp_pos (-s)).le).trans hcl), Real.exp_pos (-s)]⟩) τ hτ
  exact ⟨D, hD0, hD_cont, fun τ hτ ↦ ⟨hD_nn τ hτ, hD_ub τ hτ⟩, fun τ hτ ↦ by
    have hle1 : D τ ≤ 1 := (hD_ub τ hτ.le).trans <| by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ.le)]
    simpa only [F, cl, min_eq_left hle1, max_eq_right (hD_nn τ hτ.le)] using hD_der τ hτ⟩

/-- Counterexample to Remark 5 when `η ≥ 1/2`: on `K_2` with
`η = 3/4`, `Tm = 1`, `k = 1`, `c = 1 ≥ \bar{\Psi} / \lambda_2^2`, a genuine `IsFreeWillSol`
trajectory freezes agent 0 at a nonzero point for all `t ≥ 1/4`, refuting
`AchievesPredefinedTimeOpt`. -/
theorem counterexample_FreeWill_Algorithm :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → Euc 1 → ℝ) (g : Fin 2 → Euc 1 → Euc 1)
      (ψ Ψ : Fin 2 → ℝ) (k η Tm c : ℝ) (x s : Fin 2 → ℝ → Euc 1),
      IsUndirectedConnectedWeight A ∧ A.algebraicConnectivity = 2 ∧
      (∀ i : Fin 2, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i)) ∧
      IsGlobalOptTimeInvariant f 0 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ k ∧ 0 < Tm ∧
      maxParam Ψ / (A.algebraicConnectivity ^ 2) ≤ c ∧ IsFreeWillSol A g k η Tm c x s ∧
      (∀ t ≥ (1 / 4 : ℝ), x 0 t = x 0 (1 / 4) ∧ 0 < ‖x 0 t - 0‖) ∧
      ¬ AchievesPredefinedTimeOpt x (fun _ ↦ 0) Tm := by
  obtain ⟨D, hD0, hD_cont, hD_bnd, hD_ode⟩ := exists_ce_D
  let d : ℝ → ℝ := fun t ↦ if t < 1 / 4 then D (-Real.log (1 - 4 * t)) else 0
  have hd_ge {t : ℝ} (ht : 1 / 4 ≤ t) : d t = 0 := ite_neg' _ _ (not_lt.mpr ht)
  have hd_bnd {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 4) : 0 ≤ d t ∧ d t ≤ 1 / 2 * (1 - 4 * t) := by
    have h14 : 0 < 1 - 4 * t := by linarith
    obtain ⟨h0, h1⟩ := hD_bnd _ (neg_nonneg.mpr (Real.log_nonpos h14.le (by linarith)))
    rw [neg_neg, Real.exp_log h14] at h1
    dsimp [d]; rw [ite_pos' _ _ ht1]; exact ⟨h0, h1⟩
  have hd_cont : ContinuousOn d (Ici 0) := fun t ht0 ↦ (lt_or_ge t (1 / 4)).elim (fun hlt ↦
    have hnh : Ico (0 : ℝ) (1 / 4) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (1 / 4), isOpen_Iio, hlt, fun _ h ↦ ⟨h.2, h.1⟩⟩
    (((hD_cont.comp ((Real.continuousOn_log.comp (by fun_prop) fun _ (hr : _ ∈ Ico 0 (1 / 4)) ↦
      (sub_pos.mpr (by linarith [hr.2])).ne').neg) fun _ hr ↦ neg_nonneg.mpr (Real.log_nonpos
      (by linarith [hr.2]) (by linarith [hr.1]))).continuousWithinAt ⟨ht0,
      hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnh fun _ h ↦ ite_pos' _ _ h.2) (ite_pos' _ _ hlt)) fun hge ↦ by
    have ht1 := ((by fun_prop : Continuous fun r : ℝ ↦ max 0 ((1 / 2 : ℝ) * (1 - 4 * r))
      ).continuousWithinAt (s := Ici 0) (x := t)).tendsto
    rw [max_eq_left (by linarith : (1 / 2 : ℝ) * (1 - 4 * t) ≤ 0)] at ht1
    rw [ContinuousWithinAt, hd_ge hge]
    exact squeeze_zero' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ if h : r < 1 / 4
      then (hd_bnd hr h).1 else (hd_ge (not_lt.mp h)).ge) (Filter.eventually_of_mem
      self_mem_nhdsWithin fun r hr ↦ if h : r < 1 / 4 then (hd_bnd hr h).2.trans (le_max_right _ _)
      else hd_ge (not_lt.mp h) ▸ le_max_left _ _) ht1
  have hd_der {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) : HasDerivAt d ((1 / (3 / 4 - t)) *
      (1 - Real.exp (-ceS1 t)) - (4 / (1 / 4 - t)) * Real.sinh (d t)) t := by
    have h14 : 0 < 1 - 4 * t := by linarith
    have hτp : 0 < -Real.log (1 - 4 * t) := neg_pos.mpr (Real.log_neg h14 (by linarith))
    refine (((hD_ode _ hτp).comp t ((((hasDerivAt_id t).const_mul 4).const_sub 1).log
      h14.ne').neg).congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds ht0 ht1) fun _ h ↦
      ite_pos' _ _ h.2)).congr_deriv ?_
    dsimp [d, id_eq]; rw [ite_pos' _ _ ht1, ceForcing, show ceTau (-Real.log (1 - 4 * t)) = t by
      rw [ceTau, max_eq_left hτp.le, neg_neg, Real.exp_log h14]; ring, max_eq_left hτp.le,
      neg_neg, Real.exp_log h14]
    have h34 : 3 / 4 - t ≠ 0 := by linarith
    field_simp [(sub_pos.mpr ht1).ne', h14.ne', h34]
  let x0Sc : ℝ → ℝ := fun t ↦ if t ≤ 1 / 4 then (ceS1 t + d t) / 2 else ceS1 (1 / 4) / 2
  let x : Fin 2 → ℝ → Euc 1 := ![fun t ↦ sc (x0Sc t), fun t ↦ sc (ceS1 t) - sc (x0Sc t)]
  let s : Fin 2 → ℝ → Euc 1 := ![fun _ ↦ 0, fun t ↦ sc (ceS1 t)]
  let b : Fin 2 → Euc 1 := ![sc 1, sc (-1)]
  let f : Fin 2 → Euc 1 → ℝ := fun i z ↦ ‖z - b i‖ ^ 2 / 2
  let g : Fin 2 → Euc 1 → Euc 1 := fun i z ↦ z - b i
  let coup : Fin 2 → ℝ → Euc 1 := fun i τ ↦
    freeWillConsensusGain 1 (3 / 4) 1 τ • freeWillCoupling complete2Matrix (fun j ↦ x j τ) i
  have hx0_cont : ContinuousOn (x 0) (Ici 0) := continuous_sc.comp_continuousOn <| ContinuousOn.if
    (fun t hfr ↦ by
      have h : t ∈ frontier (Iic (1 / 4 : ℝ)) := hfr.2
      rw [frontier_Iic, mem_singleton_iff] at h; subst h
      change (ceS1 (1 / 4) + d (1 / 4)) / 2 = ceS1 (1 / 4) / 2
      rw [hd_ge le_rfl, add_zero])
    (((continuous_ceS1.continuousOn.add hd_cont).div_const 2).mono inter_subset_left)
    continuousOn_const
  have hx_cont (i : Fin 2) : ContinuousOn (x i) (Ici 0) := (fin2_cases i).elim (fun h ↦ h ▸
    hx0_cont) fun h ↦ h ▸ ((continuous_sc.comp_continuousOn continuous_ceS1.continuousOn).sub
    hx0_cont)
  have hs_cont (i : Fin 2) : ContinuousOn (s i) (Ici 0) := (fin2_cases i).elim (fun h ↦ h ▸
    continuousOn_const) fun h ↦ h ▸ continuous_sc.comp_continuousOn continuous_ceS1.continuousOn
  have hcoup0_eq (t : ℝ) : freeWillCoupling complete2Matrix (fun j ↦ x j t) 0 =
      sc (2 * Real.sinh (2 * x0Sc t - ceS1 t)) := by
    have hxsub : x 0 t - x 1 t = sc (2 * x0Sc t - ceS1 t) := by ext; simp [x]; ring
    rw [freeWillCoupling_def]; ext l; obtain rfl : l = 0 := Subsingleton.elim l 0
    simp [Fin.sum_univ_two, complete2Matrix_apply, freeWillChi_def, hxsub, show x 1 t - x 0 t =
      sc (-(2 * x0Sc t - ceS1 t)) by rw [← neg_sub, hxsub, sc_neg], Real.sinh_eq]; ring
  have hcoup1 (τ : ℝ) : coup 1 τ = -coup 0 τ := by
    have h0 := sum_freeWillCoupling_eq_zero (isUndirectedConnectedWeight_iff.mp
      isUndirectedConnectedWeight_complete2Matrix).2.2.1 (fun j ↦ x j τ)
    rw [Fin.sum_univ_two] at h0; dsimp [coup]; rw [eq_neg_of_add_eq_zero_right h0, smul_neg]
  have hcoup0_int : ∀ T > (0 : ℝ), IntervalIntegrable (coup 0) volume 0 T := fun T hT ↦ by
    have hgm : Measurable (freeWillConsensusGain 1 (3 / 4) 1) := by
      simp_rw [funext (freeWillConsensusGain_def 1 (3 / 4) 1)]; exact Measurable.ite
        measurableSet_Iio (measurable_const.div (measurable_const.sub measurable_id))
        measurable_const
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr <| IntegrableOn.of_bound
      measure_Ioc_lt_top (hgm.aestronglyMeasurable.smul (((continuousOn_freeWillCoupling
      complete2Matrix hx_cont 0).mono fun _ (h : _ ∈ Ioc 0 T) ↦ h.1.le).aestronglyMeasurable
      measurableSet_Ioc)) 8 (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
      if h : τ < 1 / 4 then by
        obtain ⟨hd0, hd2⟩ := hd_bnd hτ.1.le h; have hp := sub_pos.mpr h
        have h2x : 2 * x0Sc τ - ceS1 τ = d τ := by dsimp [x0Sc]; rw [ite_pos' _ _ h.le]; ring
        have hsn := mul_nonneg two_pos.le (Real.sinh_nonneg_iff.mpr hd0)
        dsimp [coup]; rw [freeWillConsensusGain_of_lt (by linarith), show (1 - (3 / 4 : ℝ)) *
          1 = 1 / 4 by norm_num, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hp.le),
          hcoup0_eq τ, h2x, norm_sc, abs_of_nonneg hsn, div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
        linarith [sinh_le_two_mul hd0 (hd2.trans (by linarith [hτ.1]))]
      else by dsimp [coup]; rw [freeWillConsensusGain_of_le (by linarith), zero_smul, norm_zero]
              norm_num)
  have hx0_der {t : ℝ} (ht0 : 0 < t) (ht14 : t ≠ 1 / 4) : HasDerivAt (x 0) (-coup 0 t) t :=
    (lt_or_gt_of_ne ht14).elim (fun hlt ↦ ((hasDerivAt_sc (((hasDerivAt_ceS1
      (hlt.trans (by norm_num))).add (hd_der ht0 hlt)).div_const 2)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds ht0 hlt) fun τ hτ ↦ show x 0 τ = sc ((ceS1 + d) τ / 2)
      from by dsimp [x, x0Sc, Pi.add_apply]; rw [ite_pos' _ _ hτ.2.le])).congr_deriv <| by
      have h2x : 2 * x0Sc t - ceS1 t = d t := by dsimp [x0Sc]; rw [ite_pos' _ _ hlt.le]; ring
      dsimp [coup]; rw [freeWillConsensusGain_of_lt (by linarith), hcoup0_eq t, h2x, sc_smul,
        sc_neg]; congr 1; ring) fun hgt ↦ by
      rw [show coup 0 t = 0 from by dsimp [coup]; rw [freeWillConsensusGain_of_le (by linarith),
        zero_smul], neg_zero]; exact hasDerivAt_Ioi hgt (hasDerivAt_const t _) fun _ hτ ↦ by
        dsimp [x, x0Sc]; rw [ite_neg' _ _ (not_le.mpr hτ)]
  have hx_ode : ∀ i : Fin 2, ∀ t > (0 : ℝ), t ≠ (3 / 4 : ℝ) * 1 → t ≠ (1 - 3 / 4 : ℝ) * 1 →
      ∃ dx : Euc 1, HasDerivAt (x i) dx t ∧ fderiv ℝ (g i) (x i t) dx =
        -(freeWillSlidingGain 1 (3 / 4) 1 t • oneSubExpNeg (s i t) + coup i t) :=
    fun i t ht0 ht34 ht14 ↦ by
      have hfg : fderiv ℝ (g i) (x i t) = ContinuousLinearMap.id ℝ (Euc 1) :=
        ((hasFDerivAt_id (x i t)).sub_const (b i)).fderiv
      have ht14' : t ≠ 1 / 4 := fun h ↦ ht14 (by linarith)
      rcases fin2_cases i with rfl | rfl
      · exact ⟨-coup 0 t, hx0_der ht0 ht14', by simp [hfg, s]⟩
      · have hS1 : HasDerivAt (fun τ ↦ sc (ceS1 τ))
            (-(freeWillSlidingGain 1 (3 / 4) 1 t • oneSubExpNeg (s 1 t))) t :=
          (lt_or_gt_of_ne (show t ≠ 3 / 4 from fun h ↦ ht34 (by linarith))).elim (fun hlt ↦
            (hasDerivAt_sc (hasDerivAt_ceS1 hlt)).congr_deriv <| by
              rw [freeWillSlidingGain_of_lt (by linarith), show oneSubExpNeg (s 1 t) =
                sc (1 - Real.exp (-ceS1 t)) by ext; simp [s], sc_smul, sc_neg, mul_one]
              congr 1; ring) fun hgt ↦ (hasDerivAt_Ioi hgt (hasDerivAt_const t (sc 0)) fun _ hτ ↦
            congrArg sc (ceS1_le hτ.le)).congr_deriv <| by
            rw [freeWillSlidingGain_of_le (by linarith), zero_smul, neg_zero]
        exact ⟨_, (hS1.sub (hx0_der ht0 ht14')).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl), by
            rw [hfg, ContinuousLinearMap.id_apply, hcoup1 t]; abel⟩
  have hs0_int (t : ℝ) (ht : 0 ≤ t) : s 0 t = g 0 (x 0 t) + ∫ τ in (0 : ℝ)..t, coup 0 τ := by
    have hs0_init : g 0 (x 0 0) = 0 := by
      have h0 : ceS1 0 = 2 := by rw [ceS1_eq (by norm_num)]; norm_num
      ext; simp [g, b, x, x0Sc, h0, show d 0 = 0 by simp [d, hD0]]
    rcases ht.eq_or_lt with rfl | ht0; · simp [s, hs0_init]
    have hic : IntegrableOn (coup 0) (uIcc 0 t) volume := by
      rw [uIcc_of_le ht0.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp (hcoup0_int t ht0)
    have h0 : (g 0 (x 0 t) + ∫ u in (0 : ℝ)..t, coup 0 u) 0 = 0 := (const_avoiding (p := 1 / 4)
      ht0.le (coord_cont ((((hx_cont 0).mono Icc_subset_Ici_self).sub continuousOn_const).add
      ((intervalIntegral.continuousOn_primitive_interval hic).mono (by rw [uIcc_of_le
      ht0.le]))) 0) fun τ hτ h14 ↦ hasDerivAt_coord ((((hx0_der hτ.1 h14).sub_const (b 0)).add
      (int_hasDerivAt_avoiding hτ.1 (fun h ↦ h14 (by linarith)) hcoup0_int fun _ _ ha _ _ hn ↦
      continuousOn_freeWillTerm complete2Matrix hx_cont 1 (3 / 4) 1 0 ha hn)).congr_deriv (show
      (-coup 0 τ) + coup 0 τ = 0 by abel)) 0).trans (show (g 0 (x 0 0) + ∫ u in (0 : ℝ)..(0 : ℝ),
      coup 0 u) 0 = 0 by simp [hs0_init])
    ext l; obtain rfl : l = 0 := Subsingleton.elim l 0; simp [s, h0]
  have hs_int (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
      s i t = g i (x i t) + ∫ τ in (0 : ℝ)..t, coup i τ := (fin2_cases i).elim
    (fun h ↦ h ▸ hs0_int t ht) fun h ↦ by rw [h, show ∫ τ in (0 : ℝ)..t, coup 1 τ =
      -(∫ τ in (0 : ℝ)..t, coup 0 τ) from (intervalIntegral.integral_congr fun τ _ ↦
      hcoup1 τ).trans intervalIntegral.integral_neg, (eq_neg_of_add_eq_zero_left
      (hs0_int t ht).symm).symm, add_comm]; ext; simp [g, b, x, s]
  have hf_cost (i) := isStronglyConvexSmoothCost_quad (b i)
  have hx0_ge : ∀ t ≥ (1 / 4 : ℝ), x 0 t = x 0 (1 / 4) ∧ 0 < ‖x 0 t - 0‖ := fun t ht ↦ by
    have hv14 : x 0 (1 / 4) = sc (ceS1 (1 / 4) / 2) := by
      dsimp [x, x0Sc]; rw [ite_pos' _ _ le_rfl, hd_ge le_rfl, add_zero]
    have hv : x 0 t = sc (ceS1 (1 / 4) / 2) := ht.eq_or_lt.elim (fun h ↦ h ▸ hv14) fun hgt ↦ by
      dsimp [x, x0Sc]; rw [ite_neg' _ _ (not_le.mpr hgt)]
    have hpos : 0 < ceS1 (1 / 4) / 2 :=
      half_pos (by rw [ceS1_eq (by norm_num)]; exact Real.log_pos (ceS1_gt1 (by norm_num)))
    exact ⟨hv.trans hv14.symm, by rw [hv, sub_zero, norm_sc, abs_of_pos hpos]; exact hpos⟩
  refine ⟨complete2Matrix, f, g, fun _ ↦ 1, fun _ ↦ 1, 1, 3 / 4, 1, 1, x, s,
    isUndirectedConnectedWeight_complete2Matrix, algebraicConnectivity_complete2Matrix, hf_cost,
    (isGlobalOptTimeInvariant_iff_sum_grad_eq_zero (by decide) hf_cost 0).mpr (by ext; simp [b,
    Fin.sum_univ_two]), by norm_num, by norm_num, le_rfl, zero_lt_one, by
      rw [le_antisymm (maxParam_le fun _ ↦ le_rfl) (le_maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) 0),
        algebraicConnectivity_complete2Matrix]
      norm_num
    , (isFreeWillSol_def ..).mpr
    ⟨hx_cont, hs_cont, fun i T hT ↦ (fin2_cases i).elim (fun h ↦ h ▸ hcoup0_int T hT) fun h ↦
      h ▸ (by change IntervalIntegrable (coup 1) volume 0 T; rw [funext hcoup1]
              exact (hcoup0_int T hT).neg), hs_int, hx_ode⟩, hx0_ge, fun hpt ↦ by
    linarith [(achievesPredefinedTimeOpt_iff.mp hpt 0).2 2 (by norm_num),
      (hx0_ge 2 (by norm_num)).2]⟩

private lemma not_int_inv_sub {t₀ δ : ℝ} (hδ : 0 < δ) :
    ¬ IntervalIntegrable (fun τ : ℝ ↦ (t₀ - τ)⁻¹) volume (t₀ - δ) t₀ := by
  intro hint; set M := ∫ τ in (t₀ - δ)..t₀, (t₀ - τ)⁻¹; set ε := δ * Real.exp (-(|M| + 1))
  have hε0 : 0 < ε := by positivity
  have hε_lt : ε < δ := by
    nlinarith [Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg M] : -(|M| + 1) < 0)]
  have hle : ∫ τ in (t₀ - δ)..(t₀ - ε), (t₀ - τ)⁻¹ ≤ M := intervalIntegral.integral_mono_interval
    le_rfl (by linarith) (by linarith) (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h ↦
    inv_nonneg.mpr (sub_nonneg.mpr h.2)) hint
  have hde : δ / ε = Real.exp (|M| + 1) := by dsimp [ε]; rw [Real.exp_neg]; field_simp [hδ.ne']
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u⁻¹) t₀, sub_sub_cancel, sub_sub_cancel,
    integral_inv_of_pos hε0 hδ, hde, Real.log_exp] at hle; linarith [le_abs_self M]

/-- Switch-time singularities of the literal unclipped equations `IsFreeWillUnclippedSol`:
(1) the `c / ((1 - η) * Tm - τ)` singularity forces consensus at `(1 - η) * Tm`;
(2) for `t₁ > η * Tm`, negative sliding coordinates cannot exist (finite-time blow-up) and
positive sliding coordinates diverge to `+∞`. -/
theorem unclipped_freeWill_no_sol_at_switch {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {k η Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hk : 0 < k) (hTm : 0 < Tm) (hc : c ≠ 0)
    {x s : Fin N → ℝ → Euc n} (hsol : IsFreeWillUnclippedSol A g k η Tm c x s) :
    (∀ i j : Fin N, x i ((1 - η) * Tm) = x j ((1 - η) * Tm)) ∧
      (∀ i : Fin N, ∀ l : Fin n, ∀ t₁ > η * Tm, 0 ≤ s i t₁ l) ∧
      (∀ i : Fin N, ∀ l : Fin n, ∀ t₁ > η * Tm, 0 < s i t₁ l →
        Tendsto (fun t ↦ s i t l) atTop atTop) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨hx_cont, hs_cont, h_int, hs_eq, hx_ode⟩ :=
    isFreeWillUnclippedSol_def A g k η Tm c x s ▸ hsol
  have hcons : ∀ i j : Fin N, x i ((1 - η) * Tm) = x j ((1 - η) * Tm) := by
    let t₀ := (1 - η) * Tm; have ht₀ : 0 < t₀ := mul_pos (by linarith) hTm
    have hcoup0 (i : Fin N) : freeWillCoupling A (fun j ↦ x j t₀) i = 0 := by
      by_contra hne; let F : ℝ → Euc n := fun τ ↦ freeWillCoupling A (fun j ↦ x j τ) i
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.continuousWithinAt_iff.mp
        ((continuousOn_freeWillCoupling A hx_cont i) t₀ ht₀.le) (‖F t₀‖ / 2)
        (half_pos (norm_pos_iff.mpr hne))
      set δ := min (t₀ / 2) (δ₁ / 2); have hδ : 0 < δ := lt_min (half_pos ht₀) (half_pos hδ₁)
      have hδL := min_le_left (t₀ / 2) (δ₁ / 2); have hδR := min_le_right (t₀ / 2) (δ₁ / 2)
      have hioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (a := t₀ - δ) (b := t₀)
        (by linarith)).mp ((h_int i t₀ ht₀).mono_set (by
          rw [uIcc_of_le (by linarith), uIcc_of_le ht₀.le]
          exact Icc_subset_Icc_left (by linarith)))
      refine not_int_inv_sub hδ ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        <| Integrable.mono' (hioc.norm.const_mul ((|c| * (‖F t₀‖ / 2))⁻¹))
        (continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_))
      rcases hτ.2.eq_or_lt with rfl | hτ_lt
      · simp only [sub_self, inv_zero, norm_zero]; positivity
      · have hd := hδ₁_sub (by linarith [hτ.1] : 0 ≤ τ)
          (by rw [Real.dist_eq, abs_of_neg (by linarith [hτ.2])]; linarith [hτ.1])
        have hpos := sub_pos.mpr hτ_lt
        have hnorm : ‖F t₀‖ / 2 ≤ ‖F τ‖ := by
          rw [dist_eq_norm] at hd
          linarith [norm_sub_norm_le (F t₀) (F τ), norm_sub_rev (F t₀) (F τ)]
        rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos hpos, inv_mul_eq_div, le_div_iff₀ (mul_pos (abs_pos.mpr hc) (half_pos
          (norm_pos_iff.mpr hne)))]
        exact (mul_le_mul_of_nonneg_left hnorm (div_nonneg (abs_nonneg c) hpos.le)).trans_eq'
          (by ring)
    have hchi_eq := eq_of_laplacian_eq_zero hA (u := fun i ↦ freeWillChi A (fun j ↦ x j t₀) i)
      fun i ↦ by simpa [freeWillCoupling_def] using hcoup0 i
    let z : Fin N → Euc n := fun i ↦ ∑ j : Fin N, A i j • (x i t₀ - x j t₀)
    have hz_eq (i j : Fin N) : z i = z j := by
      ext l
      have h1 : 1 - Real.exp (-z i l) = 1 - Real.exp (-z j l) :=
        congrArg (fun v : Euc n ↦ v l) (hchi_eq i j)
      linarith [Real.exp_injective (by linarith : Real.exp (-z i l) = Real.exp (-z j l))]
    have hz_sum : ∑ i : Fin N, z i = 0 := sum_odd_coupling_eq_zero fun i j ↦ by
      rw [(isUndirectedConnectedWeight_iff.mp hA).2.2.1.apply i j,
        show x j t₀ - x i t₀ = -(x i t₀ - x j t₀) by abel, smul_neg]
    exact eq_of_laplacian_eq_zero hA fun i ↦ (smul_eq_zero.mp (show (N : ℝ) • z i = 0 from by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        using (Finset.sum_congr rfl fun j _ ↦ hz_eq i j).trans hz_sum)).resolve_left
      (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hN)).ne'
  have hrel (i : Fin N) (l : Fin n) (t₁ t : ℝ) (ht1 : η * Tm < t₁) (htt1 : t₁ ≤ t) :
      Real.exp (s i t l) - 1 = (Real.exp (s i t₁ l) - 1) *
        ((t - η * Tm) / (t₁ - η * Tm)) ^ k := by
    let u : ℝ → ℝ := fun τ ↦ s i τ l; have h1 := sub_pos.mpr ht1
    have h2 : 0 < t - η * Tm := sub_pos.mpr (ht1.trans_le htt1)
    have hfc := sliding_factor_const (u := u) (σ := -1) (k := k) (t₁ := η * Tm) (p := (1 - η) *
      Tm) htt1 ((coord_cont (hs_cont i) l).mono fun τ hτ ↦ (mul_pos hη0 hTm).le.trans
      (ht1.le.trans hτ.1)) (fun τ hτ ↦ by linarith [hτ.1]) fun τ hτ hτp ↦ by
      obtain ⟨dx, hdx, hH⟩ := hx_ode i τ ((mul_pos hη0 hTm).trans (lt_trans ht1 hτ.1))
        (lt_trans ht1 hτ.1).ne' hτp
      exact (hasDerivAt_coord (sliding_deriv_of_int hf ((mul_pos hη0 hTm).trans (lt_trans ht1
        hτ.1)) hτp (h_int i) (fun a b ha0 _ _ hn ↦ ((continuousOn_const (c := c)).div
        ((continuousOn_const (c := (1 - η) * Tm)).sub continuousOn_id) fun r hr h0 ↦ hn
        ((show (1 - η) * Tm = r from sub_eq_zero.mp h0) ▸ hr)).smul
        ((continuousOn_freeWillCoupling A hx_cont i).mono fun r hr ↦ ha0.le.trans hr.1))
        (hs_eq i) hdx hH) l).congr_deriv (by
          change -(k / (η * Tm - τ) * (1 - Real.exp (-u τ))) = _; ring)
    simp only [show ∀ τ, (-1 : ℝ) * (η * Tm - τ) = τ - η * Tm from fun τ ↦ by ring] at hfc
    have hmul := congrArg (· * (t - η * Tm) ^ k) hfc; dsimp only [u] at hmul
    rwa [mul_assoc, ← Real.rpow_add h2, neg_add_cancel, Real.rpow_zero, mul_one, mul_assoc,
      mul_comm ((t₁ - η * Tm) ^ (-k)), Real.rpow_neg h1.le, ← div_eq_mul_inv,
      ← Real.div_rpow h2.le h1.le] at hmul
  refine ⟨hcons, fun i l t₁ ht1 ↦ ?_, fun i l t₁ ht1 hpos ↦ ?_⟩
  · by_contra hneg; set C := 1 - Real.exp (s i t₁ l)
    have hC0 : 0 < C := by linarith [Real.exp_lt_one_iff.mpr (not_le.mp hneg)]
    have h1 : 1 ≤ (C⁻¹) ^ (1 / k) := Real.one_le_rpow
      ((one_le_inv₀ hC0).mpr (by linarith [Real.exp_pos (s i t₁ l)])) (by positivity)
    set t := η * Tm + (t₁ - η * Tm) * (C⁻¹) ^ (1 / k)
    have hbot := hrel i l t₁ t ht1 (by dsimp only [t]; nlinarith [sub_pos.mpr ht1])
    rw [show ((t - η * Tm) / (t₁ - η * Tm)) ^ k = C⁻¹ by dsimp only [t]; rw [add_sub_cancel_left,
        mul_div_cancel_left₀ _ (sub_pos.mpr ht1).ne', ← Real.rpow_mul (inv_nonneg.mpr hC0.le),
        one_div_mul_cancel hk.ne', Real.rpow_one], show Real.exp (s i t₁ l) - 1 = -C by
        dsimp only [C]; ring, neg_mul, mul_inv_cancel₀ hC0.ne'] at hbot
    linarith [Real.exp_pos (s i t l)]
  · have hC : 0 < Real.exp (s i t₁ l) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
    have hlim : Tendsto (fun t ↦ 1 + (Real.exp (s i t₁ l) - 1) *
        ((t - η * Tm) / (t₁ - η * Tm)) ^ k) atTop atTop := tendsto_const_nhds.add_atTop
      (Tendsto.const_mul_atTop hC ((tendsto_rpow_atTop hk).comp ((tendsto_atTop_add_const_right _
      (-(η * Tm)) tendsto_id).atTop_div_const (sub_pos.mpr ht1))))
    exact (Real.tendsto_log_atTop.comp (hlim.congr' (Filter.eventually_atTop.mpr ⟨t₁, fun t ht ↦
      by linarith [hrel i l t₁ t ht1 ht]⟩))).congr fun t ↦ Real.log_exp (s i t l)
end Counterexample

/-! ### 4. Repaired Predefined-Time Convergence Theorem (`0 < η < 1/2`) -/
section RepairedTheorem
/-- Along any `IsFreeWillSol`, `\dot{s}_i(t) = -freeWillSlidingGain • oneSubExpNeg (s i t)`. -/
theorem freeWill_hasDerivAt_sliding {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {k η Tm c : ℝ} {x s : Fin N → ℝ → Euc n} (hsol : IsFreeWillSol A g k η Tm c x s)
    (i : Fin N) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ η * Tm) (ht2 : t ≠ (1 - η) * Tm) :
    HasDerivAt (s i) (-(freeWillSlidingGain k η Tm t • oneSubExpNeg (s i t))) t := by
  obtain ⟨hxc, _, hi, hsq, ho⟩ := isFreeWillSol_def A g k η Tm c x s ▸ hsol
  obtain ⟨_, hdx, hH⟩ := ho i t ht0 ht1 ht2
  exact sliding_deriv_of_int hf ht0 ht2 (hi i)
    (fun _ _ ha _ _ hn ↦ continuousOn_freeWillTerm A hxc c η Tm i ha hn) (hsq i) hdx hH
/-- Sliding variables reach `0` at `η * Tm` and remain `0` for all `t ≥ η * Tm`. -/
theorem freeWill_sliding_eq_zero {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {k η Tm c : ℝ} (hη0 : 0 < η) (hk : 0 < k) (hTm : 0 < Tm) {x s : Fin N → ℝ → Euc n}
    (hsol : IsFreeWillSol A g k η Tm c x s) :
    (∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0) ∧ (∀ i : Fin N, Tendsto (s i) (𝓝 (η * Tm)) (𝓝 0)) := by
  have hs_cont := (isFreeWillSol_def A g k η Tm c x s ▸ hsol).2.1
  set t₁ := η * Tm; have ht₁ : 0 < t₁ := mul_pos hη0 hTm
  have hzero (i : Fin N) (t : ℝ) (ht : η * Tm ≤ t) : s i t = 0 := by
    ext l; let u : ℝ → ℝ := fun τ ↦ s i τ l; have huc := coord_cont (hs_cont i) l
    have h_at : u t₁ = 0 := by
      have hev : (fun τ ↦ Real.exp (u τ) - 1) =ᶠ[𝓝[<] t₁]
          fun τ ↦ ((Real.exp (u 0) - 1) * t₁ ^ (-k)) * (t₁ - τ) ^ k :=
        Filter.mem_of_superset (Ico_mem_nhdsLT ht₁) fun τ hτ ↦ by
          have hfc := sliding_factor_const (u := u) (σ := 1) (k := k) (t₁ := t₁)
            (p := (1 - η) * Tm) hτ.1 (huc.mono Icc_subset_Ici_self) (fun r hr ↦ by
              linarith [hr.2, hτ.2]) fun r ⟨h0, hr⟩ h2 ↦ (hasDerivAt_coord
              (freeWill_hasDerivAt_sliding hf hsol i h0 (lt_trans hr hτ.2).ne h2) l).congr_deriv
              (by rw [freeWillSlidingGain_of_lt (lt_trans hr hτ.2)]; simp [t₁, u])
          simp only [one_mul, sub_zero] at hfc; have hm := congrArg (· * (t₁ - τ) ^ k) hfc
          rwa [mul_assoc, ← Real.rpow_add (sub_pos.mpr hτ.2), neg_add_cancel, Real.rpow_zero,
            mul_one] at hm
      have hl := ((Real.continuous_exp.continuousAt.tendsto.comp ((huc.continuousAt
        (Ici_mem_nhds ht₁)).tendsto)).sub_const 1).mono_left (nhdsWithin_le_nhds (s := Iio t₁))
      have hc : ContinuousAt (fun τ ↦ ((Real.exp (u 0) - 1) * t₁ ^ (-k)) * (t₁ - τ) ^ k) t₁ :=
        continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hk.le))
      have hr : Tendsto (fun τ ↦ ((Real.exp (u 0) - 1) * t₁ ^ (-k)) * (t₁ - τ) ^ k) (𝓝[<] t₁)
          (𝓝 0) := by
        simpa [Real.zero_rpow hk.ne'] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₁))
      exact Real.exp_injective (by linarith [tendsto_nhds_unique (hl.congr' hev) hr, Real.exp_zero])
    exact (const_avoiding (p := (1 - η) * Tm) ht (huc.mono fun τ hτ ↦ ht₁.le.trans hτ.1)
      fun τ ⟨hτ1, _⟩ hτ2 ↦ (by
        simpa [freeWillSlidingGain_of_le hτ1.le] using hasDerivAt_coord
          (freeWill_hasDerivAt_sliding hf hsol i (ht₁.trans hτ1) hτ1.ne' hτ2) l)).trans h_at
  exact ⟨hzero, fun i ↦ by
    simpa [hzero i t₁ le_rfl] using ((hs_cont i).continuousAt (Ici_mem_nhds ht₁)).tendsto⟩
/-- Conservation `\sum_i g_i(x_i(t)) = \sum_i s_i(t)` along any `IsFreeWillSol`. -/
theorem freeWill_sum_grad_eq_sum_sliding {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) {g : Fin N → Euc n → Euc n} {k η Tm c : ℝ}
    {x s : Fin N → ℝ → Euc n} (hsol : IsFreeWillSol A g k η Tm c x s) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin N, g i (x i t) = ∑ i : Fin N, s i t := by
  obtain ⟨_, _, hint, hs_eq, _⟩ := isFreeWillSol_def A g k η Tm c x s ▸ hsol
  let F : Fin N → ℝ → Euc n := fun i τ ↦
    freeWillConsensusGain c η Tm τ • freeWillCoupling A (fun j ↦ x j τ) i
  have hsum : ∀ u : Finset (Fin N), IntervalIntegrable (fun τ ↦ ∑ i ∈ u, F i τ) volume 0 t ∧
      ∑ i ∈ u, ∫ τ in (0 : ℝ)..t, F i τ = ∫ τ in (0 : ℝ)..t, ∑ i ∈ u, F i τ := by
    classical intro u; induction u using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hji := ht.eq_or_lt.elim (fun h ↦ by simp [← h, IntervalIntegrable.refl]) (hint j t)
      simp_rw [Finset.sum_insert hj]
      exact ⟨hji.add ih.1, by rw [ih.2, intervalIntegral.integral_add hji ih.1]⟩
  rw [show ∑ i : Fin N, s i t = (∑ i : Fin N, g i (x i t)) + ∑ i : Fin N, ∫ τ in (0 : ℝ)..t, F i τ
    from (Finset.sum_congr rfl fun i _ ↦ hs_eq i t ht).trans Finset.sum_add_distrib,
    (hsum Finset.univ).2]
  simp [F, ← Finset.smul_sum,
    sum_freeWillCoupling_eq_zero (isUndirectedConnectedWeight_iff.mp hA).2.2.1]
/-- Zero-gradient-sum manifold invariance: `\sum_i g_i(x_i(t)) = 0` for all `t ≥ η * Tm`. -/
theorem freeWill_zero_gradient_sum {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n}
    {ψ Ψ : Fin N → ℝ} (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {k η Tm c : ℝ} (hη0 : 0 < η) (hk : 0 < k) (hTm : 0 < Tm) {x s : Fin N → ℝ → Euc n}
    (hsol : IsFreeWillSol A g k η Tm c x s) {t : ℝ} (ht : η * Tm ≤ t) :
    ∑ i : Fin N, g i (x i t) = 0 := by
  rw [freeWill_sum_grad_eq_sum_sliding hA hsol ((mul_pos hη0 hTm).le.trans ht)]
  exact Finset.sum_eq_zero fun i _ ↦ (freeWill_sliding_eq_zero hf hη0 hk hTm hsol).1 i t ht
private lemma mul_one_sub_exp_neg_ge (u : ℝ) :
    (1 / 2 : ℝ) * (1 - Real.exp (-(u ^ 2))) ≤ u * (1 - Real.exp (-u)) := by
  have hsq : 1 - Real.exp (-(u ^ 2)) ≤ u ^ 2 := by linarith [Real.add_one_le_exp (-(u ^ 2))]
  have he1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
    rw [Real.exp_neg]; linarith [inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1] :
      (2 : ℝ) ≤ Real.exp 1)]
  rcases le_total u 0 with hu0 | hu0
  · nlinarith [mul_le_mul_of_nonpos_left (by linarith [Real.add_one_le_exp (-u)] :
      1 - Real.exp (-u) ≤ u) hu0, sq_nonneg u]
  · rcases le_total u 1 with hu1 | hu1
    · have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ)) (sub_nonneg.mpr hu1) hu0
        (by ring)
      simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hc
      nlinarith [mul_le_mul_of_nonneg_left he1 hu0]
    · have := mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr
        (by linarith : -u ≤ -1)) 1) hu0
      nlinarith [mul_le_mul_of_nonneg_right he1 hu0, Real.exp_pos (-(u ^ 2))]
private lemma one_sub_exp_neg_sum_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 - Real.exp (-(∑ i ∈ s, a i)) ≤ ∑ i ∈ s, (1 - Real.exp (-a i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i (by simp))))
    have h2 := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, neg_add, Real.exp_add]
    nlinarith [ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)]
private lemma algConn_sq_sum_centered_le {N n : ℕ} [Nontrivial (Fin N)]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A) (x : Fin N → Euc n) :
    A.algebraicConnectivity ^ 2 * ∑ i : Fin N, ‖x i - ((N : ℝ)⁻¹ • ∑ k : Fin N, x k)‖ ^ 2 ≤
      ∑ i : Fin N, ‖∑ j : Fin N, A i j • (x i - x j)‖ ^ 2 := by
  obtain ⟨_, hnn, hsymm, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  let xT : Fin N → Euc n := fun i ↦ x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k
  let z : Fin N → Euc n := fun i ↦ ∑ j : Fin N, A i j • (x i - x j)
  have hz_sum : ∑ i : Fin N, z i = 0 := sum_odd_coupling_eq_zero fun i j ↦
    by rw [hsymm.apply i j, show x j - x i = -(x i - x j) by abel, smul_neg]
  have hlam : A.algebraicConnectivity * ∑ i : Fin N, ‖xT i‖ ^ 2 ≤ ∑ i : Fin N, ⟪xT i, z i⟫ := by
    simp_rw [xT, inner_sub_left, Finset.sum_sub_distrib, ← inner_sum, hz_sum, inner_zero_right,
      sub_zero, z, sum_inner_laplacian hsymm x]
    linarith [sum_weight_norm_sub_sq_ge_two_mul_algConn hnn x]
  have hsq := (pow_le_pow_left₀ (mul_nonneg (hsymm.algebraicConnectivity_pos_of_connected hnn
    hconn).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hlam.trans (Finset.sum_le_sum fun _ _ ↦
      real_inner_le_norm _ _)) 2).trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ ‖xT i‖) (fun i ↦ ‖z i‖))
  rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖xT i‖).eq_or_lt with h0 | _
  · rw [← h0, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact not_lt.mp fun hlt ↦ by nlinarith
/-- Repaired Remark 5 for `0 < η < 1/2`: every `IsFreeWillSol`
with `1 ≤ k`, `Tm > 0`, and `c ≥ \bar{\Psi} / \lambda_2^2` reaches the global minimizer `x^*`
by `(1 - η) * Tm` and satisfies `AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm`. -/
theorem theorem_FreeWill_Algorithm_repaired {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : Euc n} (hopt : IsGlobalOptTimeInvariant f xStar) {η k Tm c : ℝ} (hη0 : 0 < η)
    (hη_half : η < 1 / 2) (hk : 1 ≤ k) (hTm : 0 < Tm)
    (hc : maxParam Ψ / (A.algebraicConnectivity ^ 2) ≤ c) {x s : Fin N → ℝ → Euc n}
    (hsol : IsFreeWillSol A g k η Tm c x s) : (∀ i : Fin N, ∀ t ≥ (1 - η) * Tm, x i t = xStar) ∧
      (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar) ∧
      AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨_, hnn, hsymm, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  obtain ⟨hx_cont, _, _, _, hx_ode⟩ := isFreeWillSol_def A g k η Tm c x s ▸ hsol
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hlam2 := hsymm.algebraicConnectivity_pos_of_connected hnn hconn
  have hΨmax : 0 < maxParam Ψ := (isStronglyConvexSmoothCost_iff.mp
    (hf ⟨0, by omega⟩)).2.1.trans_le (le_maxParam Ψ ⟨0, by omega⟩)
  set t₀ := η * Tm; set t_c := (1 - η) * Tm; have ht₀ : 0 < t₀ := mul_pos hη0 hTm
  have ht₀_lt : t₀ < t_c := mul_lt_mul_of_pos_right (by linarith) hTm
  let V : ℝ → ℝ := fun τ ↦ alg1Lyapunov f g xStar (fun i ↦ x i τ)
  let W : ℝ → ℝ := fun τ ↦ (2 * A.algebraicConnectivity ^ 2 / maxParam Ψ) * V τ
  let z : ℝ → Fin N → Euc n := fun τ i ↦ ∑ j : Fin N, A i j • (x i τ - x j τ)
  let S : ℝ → ℝ := fun τ ↦ ∑ i : Fin N, ⟪z τ i, freeWillChi A (fun j ↦ x j τ) i⟫
  have hV_cont : ContinuousOn V (Ici 0) := Continuous.comp_continuousOn (by
    rw [funext (alg1Lyapunov_def f g xStar)]; exact continuous_finsetSum _ fun i _ ↦
      let ⟨_, _, _, _, hsm⟩ := isStronglyConvexSmoothCost_iff.mp (hf i)
      (continuous_const.sub (hsm.continuous.comp (continuous_apply i))).sub
        ((hsm.continuous_grad.comp (continuous_apply i)).inner
          (continuous_const.sub (continuous_apply i)))) (continuousOn_pi.mpr hx_cont)
  have hW_cont : ContinuousOn W (Ici 0) := continuousOn_const.mul hV_cont
  have hV_nn (τ : ℝ) : 0 ≤ V τ := (Finset.sum_nonneg fun i _ ↦ mul_nonneg (half_pos
    (isStronglyConvexSmoothCost_iff.mp (hf i)).1).le (sq_nonneg _)).trans
    (alg1Lyapunov_ge_sum_norm_sq hf xStar (fun i ↦ x i τ))
  have hW_nn (τ : ℝ) : 0 ≤ W τ := mul_nonneg (by positivity) (hV_nn τ)
  have hV_der (t : ℝ) (ht0 : t₀ < t) (ht_c : t ≠ t_c) :
      HasDerivAt V (-(freeWillConsensusGain c η Tm t) * S t) t := by
    have hterm (i : Fin N) : HasDerivAt (fun τ ↦ f i xStar - f i (x i τ) -
        ⟪g i (x i τ), xStar - x i τ⟫) (-(freeWillConsensusGain c η Tm t) *
          ⟪x i t - xStar, freeWillCoupling A (fun j ↦ x j t) i⟫) t := by
      obtain ⟨dx, hdx, hH⟩ := hx_ode i t (ht₀.trans ht0) ht0.ne' ht_c
      rw [(freeWill_sliding_eq_zero hf hη0 hk0 hTm hsol).1 i t ht0.le,
        oneSubExpNeg_zero, smul_zero, zero_add] at hH
      have hdf : HasDerivAt (fun τ ↦ f i (x i τ)) ⟪g i (x i t), dx⟫ t :=
        ((isStronglyConvexSmoothCost_iff.mp (hf i)).2.2.2.2.hasFDerivAt (x i t)).comp_hasDerivAt t
          hdx
      have hdg : HasDerivAt (fun τ ↦ g i (x i τ)) (fderiv ℝ (g i) (x i t) dx) t :=
        ((differentiable_grad_of_isStronglyConvexSmoothCost (hf i)
          (x i t)).hasFDerivAt).comp_hasDerivAt t hdx
      refine (((hasDerivAt_const t _).sub hdf).sub (hdg.inner ℝ (hdx.const_sub xStar))).congr_deriv
        (by rw [hH, inner_neg_right, inner_neg_left, real_inner_smul_left,
          show xStar - x i t = -(x i t - xStar) by abel, inner_neg_right,
          real_inner_comm (x i t - xStar)]; ring)
    refine (by simpa only [V, alg1Lyapunov_def, ← Finset.mul_sum] using
      HasDerivAt.fun_sum fun i _ ↦ hterm i : HasDerivAt V (-(freeWillConsensusGain c η Tm t) *
        ∑ i : Fin N, ⟪x i t - xStar, freeWillCoupling A (fun j ↦ x j t) i⟫) t).congr_deriv ?_
    congr 1; simp_rw [inner_sub_left, Finset.sum_sub_distrib, ← inner_sum,
      sum_freeWillCoupling_eq_zero hsymm, inner_zero_right, sub_zero, freeWillCoupling_def,
      inner_sum, real_inner_smul_right, inner_sub_right]
    have hswap : ∑ i : Fin N, ∑ j : Fin N, A i j * ⟪x i t, freeWillChi A (fun j ↦ x j t) j⟫ =
        ∑ i : Fin N, ∑ j : Fin N, A i j * ⟪x j t, freeWillChi A (fun j ↦ x j t) i⟫ :=
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        by rw [hsymm.apply i j]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, ← Finset.sum_sub_distrib, ← mul_sub,
      ← inner_sub_left, ← real_inner_smul_left, ← sum_inner]; rfl
  have hW_anti (b : ℝ) (hb : b ∈ Ico t₀ t_c) :
      AntitoneOn (fun τ ↦ (Real.exp (W τ) - 1) / (t_c - τ)) (Icc t₀ b) := by
    refine antitone_Icc' (((Real.continuous_exp.comp_continuousOn (hW_cont.mono fun τ
        (hτ : τ ∈ Icc t₀ b) ↦ ht₀.le.trans hτ.1)).sub continuousOn_const).div
        (continuousOn_const.sub continuousOn_id) fun τ (hτ : τ ∈ Icc t₀ b) ↦
        (sub_pos.mpr (lt_of_le_of_lt hτ.2 hb.2)).ne') fun τ hτ ↦ ?_
    have hτ_lt : τ < t_c := lt_trans hτ.2 hb.2
    have hW_d : HasDerivAt W ((2 * A.algebraicConnectivity ^ 2 / maxParam Ψ) *
        (-(c / (t_c - τ)) * S τ)) τ := by
      simpa [freeWillConsensusGain_of_lt hτ_lt] using (hV_der τ hτ.1 hτ_lt.ne).const_mul _
    refine ⟨_, (hW_d.exp.sub_const 1).div (by simpa using (hasDerivAt_id τ).const_sub t_c)
      (sub_pos.mpr hτ_lt).ne', div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
    have hz_eq : S τ = ∑ p : Fin N × Fin n, z τ p.1 p.2 * (1 - Real.exp (-(z τ p.1 p.2))) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪z τ i, oneSubExpNeg (z τ i)⟫ = _; rw [PiLp.inner_apply]; simp [mul_comm]
    have hW_le : W τ ≤ ∑ p : Fin N × Fin n, z τ p.1 p.2 ^ 2 := by
      rw [show ∑ p : Fin N × Fin n, z τ p.1 p.2 ^ 2 = ∑ i : Fin N, ‖z τ i‖ ^ 2 by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]]
      exact (mul_le_mul_of_nonneg_left (alg1Lyapunov_le_centered_norm_sq hf hopt
        (freeWill_zero_gradient_sum hA hf hη0 hk0 hTm hsol hτ.1.le)) (by positivity)).trans
        ((le_of_eq (by field_simp [hΨmax.ne'])).trans (algConn_sq_sum_centered_le hA _))
    have hz_ge : (1 / 2 : ℝ) * (1 - Real.exp (-W τ)) ≤ S τ := by
      have h1 : (1 / 2 : ℝ) * ∑ p : Fin N × Fin n, (1 - Real.exp (-(z τ p.1 p.2 ^ 2))) ≤ S τ :=
        by rw [hz_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ mul_one_sub_exp_neg_ge _
      have h2 := one_sub_exp_neg_sum_le (Finset.univ : Finset (Fin N × Fin n))
        (a := fun p ↦ z τ p.1 p.2 ^ 2) (fun _ _ ↦ sq_nonneg _)
      linarith [sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hW_le)) 1]
    have hc_ge : 1 ≤ c * A.algebraicConnectivity ^ 2 / maxParam Ψ :=
      (one_le_div hΨmax).mpr ((div_le_iff₀ (sq_pos_of_pos hlam2)).mp hc)
    have h00 := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hW_nn τ)))
    have h3 := mul_le_mul_of_nonneg_left (by nlinarith : 1 - Real.exp (-W τ) ≤
      2 * (c * A.algebraicConnectivity ^ 2 / maxParam Ψ) * S τ) (Real.exp_pos (W τ)).le
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
    have heq : 2 * A.algebraicConnectivity ^ 2 / maxParam Ψ * (-(c / (t_c - τ)) * S τ) *
        Real.exp (W τ) * (t_c - τ) =
        -(Real.exp (W τ) * (2 * (c * A.algebraicConnectivity ^ 2 / maxParam Ψ) * S τ)) := by
      field_simp [(sub_pos.mpr hτ_lt).ne']
    linarith
  have hV_tc : V t_c = 0 := by
    have hl := ((Real.continuous_exp.continuousAt.tendsto.comp ((hW_cont.continuousAt
      (Ici_mem_nhds (ht₀.trans ht₀_lt))).tendsto)).sub_const 1).mono_left
      (nhdsWithin_le_nhds (s := Iio t_c))
    have hc : ContinuousAt (fun t ↦ ((Real.exp (W t₀) - 1) / (t_c - t₀)) * (t_c - t)) t_c := by
      fun_prop
    have hr : Tendsto (fun t ↦ ((Real.exp (W t₀) - 1) / (t_c - t₀)) * (t_c - t)) (𝓝[<] t_c)
        (𝓝 0) := by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_c))
    have hW_le0 : W t_c ≤ 0 := Real.exp_le_one_iff.mp (by
      linarith [le_of_tendsto_of_tendsto hl hr (Filter.mem_of_superset (Ico_mem_nhdsLT ht₀_lt)
        fun t ht ↦ (div_le_iff₀ (sub_pos.mpr ht.2)).mp (hW_anti t ht ⟨le_rfl, ht.1⟩
          ⟨ht.1, le_rfl⟩ ht.1))])
    exact (mul_eq_zero.mp (le_antisymm hW_le0 (hW_nn t_c))).resolve_left (by positivity)
  have hV_ge (t : ℝ) (ht : t_c ≤ t) : V t = 0 := (const_avoiding (p := 0) ht
    (hV_cont.mono fun τ hτ ↦ (ht₀.trans ht₀_lt).le.trans hτ.1) fun τ ⟨hτ1, _⟩ _ ↦ by
      simpa [freeWillConsensusGain_of_le hτ1.le] using hV_der τ (ht₀_lt.trans hτ1) hτ1.ne').trans
    hV_tc
  have hx_eq (i : Fin N) (t : ℝ) (ht : t_c ≤ t) : x i t = xStar := by
    have hlow := (Finset.single_le_sum (f := fun j ↦ ψ j / 2 * ‖x j t - xStar‖ ^ 2)
      (fun j _ ↦ mul_nonneg (half_pos (isStronglyConvexSmoothCost_iff.mp (hf j)).1).le
        (sq_nonneg _)) (Finset.mem_univ i)).trans
      ((alg1Lyapunov_ge_sum_norm_sq hf xStar (fun j ↦ x j t)).trans_eq (hV_ge t ht))
    have hψi := half_pos (isStronglyConvexSmoothCost_iff.mp (hf i)).1
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
  have htc_le_Tm : t_c ≤ Tm := by nlinarith
  refine ⟨hx_eq, fun i t ht ↦ hx_eq i t (htc_le_Tm.trans ht), achievesPredefinedTimeOpt_iff.mpr
    fun i ↦ ⟨?_, fun t ht ↦ by rw [hx_eq i t (htc_le_Tm.trans ht.le), sub_self, norm_zero]⟩⟩
  simpa only [hx_eq i Tm htc_le_Tm, sub_self, norm_zero] using
    (((hx_cont i).continuousAt (Ici_mem_nhds hTm)).tendsto.sub_const xStar).norm
end RepairedTheorem

/-! ### 5. Explicit Closed-Form `C^1` Non-Vacuity Witness (`0 < η < 1/2`) -/
section Witness
/-- Concrete two-agent closed-form `C^1` witness on `K_2` (`η = 1/4 < 1/2`, `k = 2`, `Tm = 1`,
`c = 1/4 = \bar{\Psi} / \lambda_2^2`) with `x_i(0) ≠ x^*`, `s_i(0) ≠ 0`, and
`\sum_i g_i(x_i(0)) ≠ 0`, satisfying `IsFreeWillSol` and converging within `T_m = 1`. -/
theorem freeWill_repaired_witness :
    ∃ (f : Fin 2 → Euc 1 → ℝ) (g : Fin 2 → Euc 1 → Euc 1) (xStar : Euc 1)
      (x s : Fin 2 → ℝ → Euc 1), IsUndirectedConnectedWeight complete2Matrix ∧
      (∀ i : Fin 2, IsStronglyConvexSmoothCost (f i) (g i) 1 1) ∧
      IsGlobalOptTimeInvariant f xStar ∧ maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) /
        (complete2Matrix.algebraicConnectivity ^ 2) = (1 / 4 : ℝ) ∧
      IsFreeWillSol complete2Matrix g 2 (1 / 4) 1 (1 / 4) x s ∧
      (∀ i : Fin 2, x i 0 ≠ xStar) ∧ (∀ i : Fin 2, s i 0 ≠ 0) ∧
      (∑ i : Fin 2, g i (x i 0)) ≠ 0 ∧
      (∀ i : Fin 2, ∀ t ≥ (1 - (1 / 4 : ℝ)) * 1, x i t = xStar) ∧
      (∀ i : Fin 2, ∀ t ≥ (1 : ℝ), x i t = xStar) ∧
      AchievesPredefinedTimeOpt x (fun _ ↦ xStar) 1 := by
  let u : ℝ → ℝ := fun t ↦ if t ≤ 1 / 4 then Real.log (1 + (1 - 4 * t) ^ 2) else 0
  let x : Fin 2 → ℝ → Euc 1 := fun _ t ↦ sc (u t)
  let f : Fin 2 → Euc 1 → ℝ := fun _ z ↦ ‖z‖ ^ 2 / 2; let g : Fin 2 → Euc 1 → Euc 1 := fun _ z ↦ z
  have hf (i) : IsStronglyConvexSmoothCost (f i) (g i) 1 1 :=
    by simpa [f, g] using isStronglyConvexSmoothCost_quad (0 : Euc 1)
  have hopt := (isGlobalOptTimeInvariant_iff_sum_grad_eq_zero (by decide) hf 0).mpr (by simp [g])
  have hu_cont : Continuous u := Continuous.if_le (continuous_iff_continuousAt.mpr fun _ ↦
    ContinuousAt.log (by fun_prop) (by positivity)) continuous_const continuous_id
    continuous_const fun t ht ↦ by subst ht; norm_num
  have hcoup0 (t i) : freeWillCoupling complete2Matrix (fun j ↦ x j t) i = 0 := by
    simp [freeWillCoupling_def, freeWillChi_def, x]
  have hx_ode i t (_ : 0 < t) (ht14 : t ≠ (1 / 4 : ℝ) * 1) (_ : t ≠ (1 - 1 / 4 : ℝ) * 1) :
      HasDerivAt (x i) (-(freeWillSlidingGain 2 (1 / 4) 1 t • oneSubExpNeg (x i t) +
        freeWillConsensusGain (1 / 4) (1 / 4) 1 t •
          freeWillCoupling complete2Matrix (fun j ↦ x j t) i)) t := by
    rw [hcoup0 t i, smul_zero, add_zero]
    rcases lt_or_gt_of_ne (show t ≠ 1 / 4 from fun h ↦ ht14 (by rw [h, mul_one])) with hlt | hgt
    · have h1 : 0 < 1 + (1 - 4 * t) ^ 2 := by positivity
      refine (hasDerivAt_sc (hasDerivAt_Iio hlt (((((hasDerivAt_id t).const_mul (4 : ℝ)
        ).const_sub 1).pow 2).const_add 1 |>.log h1.ne') fun _ h ↦ ite_pos' _ _ h.le)
        ).congr_deriv ?_
      rw [freeWillSlidingGain_of_lt (by linarith), show oneSubExpNeg (x i t) =
        sc (1 - Real.exp (-u t)) by ext; simp [x], sc_smul, sc_neg,
        show u t = Real.log (1 + (1 - 4 * t) ^ 2) from ite_pos' _ _ hlt.le, Real.exp_neg,
        Real.exp_log h1]; dsimp only [id_eq, Pi.pow_apply]; congr 1
      field_simp [(sub_pos.mpr hlt).ne', (by linarith : (1 - 4 * t : ℝ) ≠ 0), h1.ne']; ring
    · exact (hasDerivAt_Ioi hgt (hasDerivAt_const t (0 : Euc 1)) fun _ h ↦ (congrArg sc
        (ite_neg' _ _ (not_le.mpr h))).trans sc_zero).congr_deriv <| by
        rw [freeWillSlidingGain_of_le (by linarith), zero_smul, neg_zero]
  have hsol : IsFreeWillSol complete2Matrix g 2 (1 / 4) 1 (1 / 4) x x :=
    (isFreeWillSol_def ..).mpr ⟨fun _ ↦ (continuous_sc.comp hu_cont).continuousOn,
      fun _ ↦ (continuous_sc.comp hu_cont).continuousOn,
      fun _ _ _ ↦ by simp [hcoup0, intervalIntegrable_const], fun _ _ _ ↦ by simp [g, hcoup0],
      fun i t ht0 ht14 ht34 ↦ ⟨_, hx_ode i t ht0 ht14 ht34, by
        have hg : (id : Euc 1 → Euc 1) = g i := rfl
        rw [← hg, (hasFDerivAt_id (x i t)).fderiv, ContinuousLinearMap.id_apply]⟩⟩
  have hc_eq : maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) /
      (complete2Matrix.algebraicConnectivity ^ 2) = 1 / 4 := by
    rw [le_antisymm (maxParam_le fun _ ↦ le_rfl) (le_maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) 0),
      algebraicConnectivity_complete2Matrix]; norm_num
  obtain ⟨hx_tc, hx_tm, hpt⟩ := theorem_FreeWill_Algorithm_repaired (by decide : 2 ≤ 2)
    isUndirectedConnectedWeight_complete2Matrix hf hopt (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one hc_eq.le hsol
  have hx0 (i : Fin 2) : x i 0 ≠ 0 :=
    fun h ↦ by have hv := congrArg (fun v ↦ v 0) h; simp [x, u] at hv; norm_num at hv
  exact ⟨f, g, 0, x, x, isUndirectedConnectedWeight_complete2Matrix, hf, hopt, hc_eq, hsol, hx0,
    hx0, fun h ↦ by have hv := congrArg (fun v ↦ v 0) h; simp [g, x, u] at hv; norm_num at hv,
    hx_tc, hx_tm, hpt⟩
end Witness

end Papers.arxiv_2412_16163
