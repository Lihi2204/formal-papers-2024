/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Homology.LinearContraction
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_17922.Circle.Forms

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Simplicial Partitions and Special Cochain Contraction on the Circle

Formalizes simplicial partitions of `S¹ = ℝ / 2πℤ`, explicit `C^∞` and trigonometric witnesses,
cyclic cochains, and the special linear contraction `(inclZ, projZ, homotopy)` of Section 4
(`Circle`, Eqs. (57)–(67) and Eq. (71)) of Losev–Sheptunov–Geng (`arXiv:2406.17922`).

## Main declarations

* `Papers.arxiv_2406_17922.Circle.CirclePartition`, `CirclePartition.alphaFun`,
  `CirclePartition.alpha`, `CirclePartition.betaVal`, `CirclePartition.beta`,
  `CirclePartition.extDeriv_alpha`.
* `Papers.arxiv_2406_17922.Circle.CirclePartition.smoothBump`: explicit `C^∞` periodic partition
  on the uniform grid `t_i = 2π i / n` for every `n ≥ 1`.
* `Papers.arxiv_2406_17922.Circle.CirclePartition.trigTwo`: concrete trigonometric
  `CirclePartition 2`.
* `Papers.arxiv_2406_17922.Circle.Cochains`, `cochainD`, `pairAlpha`, `pairBeta`, `projZ`,
  `inclZ`, `homotopy`, `circleContraction`.

## Source correspondence

Corresponds to Section 4 (`Circle`) of `arXiv:2406.17922`:
* Eqs. (57)–(58): `CirclePartition.alphaFun`, `CirclePartition.alpha`,
  `CirclePartition.alphaFun_apply_t`.
* Eqs. (59)–(62): `Cochains`, `pairAlpha`, `pairBeta`, `inclZ`.
* Eqs. (63)–(64): `projZ`.
* Eq. (65): `homotopy1Fun`, `homotopy`.
* Eqs. (66)–(67): `extDeriv_homotopy_oneForm`, `homotopy_extDeriv_zeroForm`,
  `circleD_comp_homotopy_add_homotopy_comp_circleD`, `circleContraction`.
* Eq. (71): `extDeriv_alpha`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_17922.Circle

/-! ### 1. Interval-integral helpers -/

private lemma contDiff_intervalIntegral_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, f τ := by
  rw [contDiff_infty_iff_deriv]
  have hhas : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, f τ) (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
      (hf.continuous.stronglyMeasurableAtFilter volume (nhds t)) hf.continuous.continuousAt
  refine ⟨fun t ↦ (hhas t).differentiableAt, ?_⟩
  rwa [show deriv (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, f τ) = f from funext fun t ↦ (hhas t).deriv]

private lemma intervalIntegral_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun τ ↦ ∑ j ∈ s, f j τ) volume a b := by
      rw [show (fun τ ↦ ∑ j ∈ s, f j τ) = ∑ j ∈ s, f j from
        (funext fun τ ↦ Finset.sum_apply τ s f).symm]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hs_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### 2. Simplicial partitions of `S¹` and periodic primitives -/

/-- A simplicial partition of `S¹` into `n ≥ 1` intervals `[t_i, t_{i+1}]` (`t₀ = 0`, `t_n = 2π`)
with smooth `2π`-periodic dual `1`-form densities `ϑ_j` (`∫_{t_i}^{t_{i+1}} ϑ_j = δ_j^i`). -/
@[ext]
structure CirclePartition (n : ℕ) [NeZero n] where
  /-- Partition vertices `0 = t₀ < t₁ < ⋯ < t_{n-1} < 2π`. -/
  t : Fin n → ℝ
  /-- Strict monotonicity of vertices. -/
  t_strictMono : StrictMono t
  /-- Basepoint condition `t₀ = 0`. -/
  t_zero : t 0 = 0
  /-- All vertices lie strictly below `2π`. -/
  t_lt_two_pi : ∀ i, t i < 2 * Real.pi
  /-- Smooth `2π`-periodic dual `1`-form coefficients `ϑ_j` (`β_j = ϑ_j(t) dt`). -/
  ϑ : Fin n → ℝ → ℝ
  /-- `C^∞` smoothness of each `ϑ_j`. -/
  ϑ_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ϑ j)
  /-- `2π`-periodicity of each `ϑ_j`. -/
  ϑ_periodic : ∀ j, Function.Periodic (ϑ j) (2 * Real.pi)
  /-- Duality relation `∫_{t_i}^{t_{i+1}} ϑ_j(τ) dτ = δ_j^i` (with `t_n := 2π`). -/
  integral_ϑ : ∀ i j,
    (∫ τ in t i..(if h : i.val + 1 < n then t ⟨i.val + 1, h⟩ else 2 * Real.pi), ϑ j τ) =
      if i = j then 1 else 0

namespace CirclePartition

variable {n : ℕ} [NeZero n] (P : CirclePartition n)

/-- Right endpoint `t_{i+1}` of the `i`-th cell `[t_i, t_{i+1}]` (`t_n := 2π`). -/
def tNext (i : Fin n) : ℝ := if h : i.val + 1 < n then P.t ⟨i.val + 1, h⟩ else 2 * Real.pi

/-- Definitional equation for `tNext`. -/
theorem tNext_eq (i : Fin n) :
    P.tNext i = if h : i.val + 1 < n then P.t ⟨i.val + 1, h⟩ else 2 * Real.pi := rfl

/-- Extended sequence of partition points `0 = t₀ < t₁ < ⋯ < t_n = 2π`. -/
def partPt (r : ℕ) : ℝ := if h : r < n then P.t ⟨r, h⟩ else 2 * Real.pi

@[simp] theorem partPt_zero : P.partPt 0 = 0 := by simp [partPt, NeZero.pos n, P.t_zero]
@[simp] theorem partPt_val (i : Fin n) : P.partPt i.val = P.t i := by simp [partPt, i.isLt]
@[simp] theorem partPt_succ (i : Fin n) : P.partPt (i.val + 1) = P.tNext i := by
  simp [partPt, tNext]
@[simp] theorem partPt_n : P.partPt n = 2 * Real.pi := by simp [partPt]
@[simp] theorem integral_ϑ_tNext (i j : Fin n) :
    ∫ τ in P.t i..P.tNext i, P.ϑ j τ = if i = j then 1 else 0 := P.integral_ϑ i j

/-- Node matrix `β_j^i := ϑ_j(t_i)`. -/
def betaVal (j i : Fin n) : ℝ := P.ϑ j (P.t i)

/-- Evaluation formula for `betaVal`. -/
theorem betaVal_eq (j i : Fin n) : P.betaVal j i = P.ϑ j (P.t i) := rfl

/-- Dual `1`-form `β_j = ϑ_j(t) dt` as a `CircleForm1`. -/
def beta (j : Fin n) : CircleForm1 :=
  form1OfFun (fun t ↦ (P.ϑ j t : ℂ)) (Complex.ofRealCLM.contDiff.comp (P.ϑ_smooth j))
    (fun t ↦ by simp [P.ϑ_periodic j t])

@[simp] theorem coeff1_beta (j : Fin n) (t : ℝ) : coeff1 (P.beta j) t = (P.ϑ j t : ℂ) :=
  coeff1_form1OfFun _ _ _ t

/-- Integral from `0` to `P.partPt r` expressed as a sum over cells. -/
theorem integral_partPt_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) {r : ℕ} :
    ∫ τ in (0 : ℝ)..P.partPt r, f τ =
      ∑ m ∈ Finset.range r, ∫ τ in P.partPt m..P.partPt (m + 1), f τ := by
  rw [← P.partPt_zero]
  exact
    (intervalIntegral.sum_integral_adjacent_intervals (fun _ _ ↦ hf.intervalIntegrable _ _)).symm

/-- Integral of `ϑ_j` from `0` to `P.partPt r` equals `1` iff `j < r`. -/
theorem integral_partPt_ϑ (j : Fin n) {r : ℕ} (hr : r ≤ n) :
    ∫ τ in (0 : ℝ)..P.partPt r, P.ϑ j τ = if j.val < r then 1 else 0 := by
  rw [P.integral_partPt_eq_sum (P.ϑ_smooth j).continuous]
  have hterm : ∀ m ∈ Finset.range r,
      ∫ τ in P.partPt m..P.partPt (m + 1), P.ϑ j τ = if m = j.val then 1 else 0 := fun m hm ↦ by
    let mi : Fin n := ⟨m, (Finset.mem_range.mp hm).trans_le hr⟩
    rw [P.partPt_val mi, P.partPt_succ mi, P.integral_ϑ_tNext mi j]
    simp [mi, Fin.ext_iff]
  rw [Finset.sum_congr rfl hterm]; simp

/-- Full-period integral of every `ϑ_j` equals `1`: `∫₀^{2π} ϑ_j(τ) dτ = 1`. -/
theorem integral_ϑ_two_pi (j : Fin n) : ∫ τ in (0 : ℝ)..2 * Real.pi, P.ϑ j τ = 1 := by
  simpa [P.partPt_n, j.isLt] using P.integral_partPt_ϑ j le_rfl

/-- Real-valued dual `0`-form `α_j` (Eqs. (57)–(58)):
`α₀(t) = 1 + ∫₀^t (ϑ_{n-1} - ϑ₀)` and `α_j(t) = ∫₀^t (ϑ_{j-1} - ϑ_j)` (`j ≠ 0`). -/
def alphaFun (j : Fin n) (t : ℝ) : ℝ :=
  (if j = 0 then 1 else 0) + ∫ τ in (0 : ℝ)..t, (P.ϑ (j - 1) τ - P.ϑ j τ)

/-- Evaluation formula for `alphaFun`. -/
theorem alphaFun_eq (j : Fin n) (t : ℝ) :
    P.alphaFun j t = (if j = 0 then 1 else 0) + ∫ τ in (0 : ℝ)..t, (P.ϑ (j - 1) τ - P.ϑ j τ) :=
  rfl

/-- Smoothness of `P.alphaFun j`. -/
theorem alphaFun_smooth (j : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (P.alphaFun j) :=
  contDiff_const.add (contDiff_intervalIntegral_right ((P.ϑ_smooth (j - 1)).sub (P.ϑ_smooth j)))

/-- `2π`-periodicity of `P.alphaFun j` (using `∫₀^{2π} ϑ_k = 1`). -/
theorem alphaFun_periodic (j : Fin n) : Function.Periodic (P.alphaFun j) (2 * Real.pi) := fun t ↦ by
  have hcont : Continuous (fun τ ↦ P.ϑ (j - 1) τ - P.ϑ j τ) :=
    (P.ϑ_smooth (j - 1)).continuous.sub (P.ϑ_smooth j).continuous
  have hper : Function.Periodic (fun τ ↦ P.ϑ (j - 1) τ - P.ϑ j τ) (2 * Real.pi) :=
    fun τ ↦ by simp [P.ϑ_periodic (j - 1) τ, P.ϑ_periodic j τ]
  have hint0 : ∫ τ in (0 : ℝ)..2 * Real.pi, (P.ϑ (j - 1) τ - P.ϑ j τ) = 0 := by
    rw [intervalIntegral.integral_sub ((P.ϑ_smooth (j - 1)).continuous.intervalIntegrable _ _)
      ((P.ϑ_smooth j).continuous.intervalIntegrable _ _), P.integral_ϑ_two_pi,
      P.integral_ϑ_two_pi, sub_self]
  have hadj : ∫ τ in (0 : ℝ)..t + 2 * Real.pi, (P.ϑ (j - 1) τ - P.ϑ j τ) =
      (∫ τ in (0 : ℝ)..t, (P.ϑ (j - 1) τ - P.ϑ j τ)) +
        ∫ τ in t..t + 2 * Real.pi, (P.ϑ (j - 1) τ - P.ϑ j τ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t (t + 2 * Real.pi))).symm
  rw [alphaFun, hadj, hper.intervalIntegral_add_eq t 0, zero_add, hint0, add_zero]; rfl

/-- Derivative of `P.alphaFun j` is `ϑ_{j-1} - ϑ_j`. -/
theorem deriv_alphaFun (j : Fin n) (t : ℝ) : deriv (P.alphaFun j) t = P.ϑ (j - 1) t - P.ϑ j t := by
  have hcont : Continuous (fun τ ↦ P.ϑ (j - 1) τ - P.ϑ j τ) :=
    (P.ϑ_smooth (j - 1)).continuous.sub (P.ϑ_smooth j).continuous
  have hder := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt
  exact ((hasDerivAt_const t (if j = 0 then (1 : ℝ) else 0)).add hder).congr_deriv
    (by simp) |>.deriv

private lemma fin_sub_one_val_lt_iff {i j : Fin n} :
    (j - 1).val < i.val ↔ (j ≠ 0 ∧ j.val ≤ i.val) := by
  by_cases hj : j = 0
  · subst hj
    have hval : ((0 : Fin n) - 1).val = n - 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨k, hk⟩
      cases k with
      | zero => have := Fin.isLt ((0 : Fin n) - 1); omega
      | succ m => rw [zero_sub, Fin.val_neg]; simp [hk]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
    rw [hval]; exact Nat.le_pred_of_lt i.isLt
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
    have hval : (j - 1).val = j.val - 1 := by
      have hn1 : 1 < n := by omega
      have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt hn1]
      rw [Fin.sub_def, Fin.val_mk, h1]
      have hle : n ≤ n - 1 + j.val := by omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hval]; simp only [hj, ne_eq, not_false_eq_true, true_and]; omega

/-- Vertex Kronecker-delta property `α_j(t_i) = δ_j^i`. -/
@[simp] theorem alphaFun_apply_t (j i : Fin n) :
    P.alphaFun j (P.t i) = if i = j then 1 else 0 := by
  have hsub : ∫ τ in (0 : ℝ)..P.t i, (P.ϑ (j - 1) τ - P.ϑ j τ) =
      (∫ τ in (0 : ℝ)..P.t i, P.ϑ (j - 1) τ) - ∫ τ in (0 : ℝ)..P.t i, P.ϑ j τ :=
    intervalIntegral.integral_sub ((P.ϑ_smooth (j - 1)).continuous.intervalIntegrable _ _)
      ((P.ϑ_smooth j).continuous.intervalIntegrable _ _)
  rw [alphaFun, hsub, ← P.partPt_val i, P.integral_partPt_ϑ (j - 1) i.isLt.le,
    P.integral_partPt_ϑ j i.isLt.le]
  simp only [fin_sub_one_val_lt_iff]
  by_cases hj : j = 0
  · subst hj; by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))]
  · by_cases hij : i = j
    · subst hij; simp [hj]
    · have hle : j.val ≤ i.val ↔ j.val < i.val :=
        ⟨fun h ↦ lt_of_le_of_ne h (fun heq ↦ hij (Fin.ext heq.symm)), le_of_lt⟩
      simp [hj, hij, hle]

/-- Dual `0`-form `α_j` as a `CircleForm0` (Eqs. (57)–(58)). -/
def alpha (j : Fin n) : CircleForm0 :=
  form0OfFun (fun t ↦ (P.alphaFun j t : ℂ)) (Complex.ofRealCLM.contDiff.comp (P.alphaFun_smooth j))
    (fun t ↦ by simp [P.alphaFun_periodic j t])

@[simp] theorem coeff0_alpha (j : Fin n) (t : ℝ) : coeff0 (P.alpha j) t = (P.alphaFun j t : ℂ) :=
  rfl

/-- Cyclic coboundary relation `d α_j = β_{j-1} - β_j` (Eq. (71)). -/
theorem extDeriv_alpha (j : Fin n) : circleExtDeriv0 (P.alpha j) = P.beta (j - 1) - P.beta j := by
  apply circleForm1_ext_coeff1; funext t
  simp only [coeff1_circleExtDeriv0, coeff1_sub, coeff1_beta]
  change deriv (fun s ↦ (P.alphaFun j s : ℂ)) t = _
  have hder : HasDerivAt (fun s ↦ (P.alphaFun j s : ℂ)) ↑(deriv (P.alphaFun j) t) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((P.alphaFun_smooth j).differentiable (by simp) t).hasDerivAt
  rw [hder.deriv, P.deriv_alphaFun j t]
  push_cast; rfl

end CirclePartition

/-! ### 3. Explicit smooth periodic partition witness `CirclePartition.smoothBump` -/

/-- Unnormalized smooth bump supported on `[w / 4, 3 * w / 4]`. -/
def rawBump (w x : ℝ) : ℝ :=
  Real.smoothTransition (4 * x / w - 1) * Real.smoothTransition (3 - 4 * x / w)

private lemma contDiff_rawBump (w : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rawBump w) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- Vanishing of `rawBump w x` for `x ≤ w / 4`. -/
theorem rawBump_zero_of_le {w x : ℝ} (hw : 0 < w) (hx : x ≤ w / 4) : rawBump w x = 0 := by
  rw [rawBump, Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hw]; linarith),
    zero_mul]

/-- Vanishing of `rawBump w x` for `3 * w / 4 ≤ x`. -/
theorem rawBump_zero_of_ge {w x : ℝ} (hw : 0 < w) (hx : 3 * w / 4 ≤ x) : rawBump w x = 0 := by
  rw [rawBump]
  nth_rw 2 [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hw]; linarith)]
  rw [mul_zero]

private lemma integral_rawBump_pos {w : ℝ} (hw : 0 < w) : 0 < ∫ x in (0 : ℝ)..w, rawBump w x := by
  have hhalf : rawBump w (w / 2) = 1 := by
    have h1 : 4 * (w / 2) / w - 1 = 1 := by field_simp; ring
    have h2 : 3 - 4 * (w / 2) / w = 1 := by field_simp; ring
    simp [rawBump, h1, h2]
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hw
    continuousOn_const (contDiff_rawBump w).continuous.continuousOn
    (fun x _ ↦ mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    ⟨w / 2, ⟨by linarith, by linarith⟩, by rw [hhalf]; norm_num⟩

/-- Unit-mass normalized smooth bump on `[0, w]`. -/
def normBump (w x : ℝ) : ℝ := rawBump w x / ∫ τ in (0 : ℝ)..w, rawBump w τ

/-- Definitional equation for `normBump`. -/
theorem normBump_eq (w x : ℝ) : normBump w x = rawBump w x / ∫ τ in (0 : ℝ)..w, rawBump w τ := rfl

private lemma perBump_periodic (w : ℝ) :
    Function.Periodic (fun x ↦ normBump w (Int.fract (x / (2 * Real.pi)) * (2 * Real.pi)))
      (2 * Real.pi) := fun x ↦ by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hadd : (x + 2 * Real.pi) / (2 * Real.pi) = x / (2 * Real.pi) + ((1 : ℤ) : ℝ) := by
    field_simp; ring
  simp only [hadd, Int.fract_add_intCast]

/-- Reduction of `Int.fract (y / (2π)) * (2π)` on `[2π k, 2π (k + 1))`. -/
theorem perBump_eq_of_Ioo {y : ℝ} {k : ℤ} (h1 : (k : ℝ) * (2 * Real.pi) ≤ y)
    (h2 : y < ((k : ℝ) + 1) * (2 * Real.pi)) :
    Int.fract (y / (2 * Real.pi)) * (2 * Real.pi) = y - (k : ℝ) * (2 * Real.pi) := by
  have hy_fl : ⌊y / (2 * Real.pi)⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ Real.two_pi_pos).mpr h1, (div_lt_iff₀ Real.two_pi_pos).mpr h2⟩
  simp [Int.fract, hy_fl, sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne']

private lemma perBump_contDiff {w : ℝ} (hw : 0 < w) (hw_le : w ≤ 2 * Real.pi) :
    ContDiff ℝ (⊤ : ℕ∞)
      fun x ↦ normBump w (Int.fract (x / (2 * Real.pi)) * (2 * Real.pi)) := by
  rw [contDiff_iff_contDiffAt]; intro x
  set k : ℤ := ⌊x / (2 * Real.pi)⌋
  rcases lt_or_eq_of_le (Int.floor_le (x / (2 * Real.pi))) with hlt | heq
  · have hx_mem : x ∈ Ioo ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) :=
      ⟨(lt_div_iff₀ Real.two_pi_pos).mp hlt,
        (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)⟩
    have hev : (fun y ↦ normBump w (Int.fract (y / (2 * Real.pi)) * (2 * Real.pi))) =ᶠ[𝓝 x]
        fun y ↦ normBump w (y - (k : ℝ) * (2 * Real.pi)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
      rw [perBump_eq_of_Ioo hy.1.le hy.2]
    exact (((contDiff_rawBump w).div_const _).comp
      (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
  · have hx_eq : x = (k : ℝ) * (2 * Real.pi) := (div_eq_iff Real.two_pi_pos.ne').mp heq.symm
    have hev : (fun y ↦ normBump w (Int.fract (y / (2 * Real.pi)) * (2 * Real.pi))) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (⟨by linarith [Real.pi_pos], by linarith⟩ :
          x ∈ Ioo (x - Real.pi / 2) (x + w / 4))] with y hy
      rcases le_or_gt x y with hxy | hyx
      · rw [perBump_eq_of_Ioo (k := k) (by linarith) (by linarith [hy.2, hw_le, Real.pi_pos]),
          ← hx_eq, normBump, rawBump_zero_of_le hw (by linarith [hy.2]), zero_div]
      · have harg : Int.fract (y / (2 * Real.pi)) * (2 * Real.pi) = y - x + 2 * Real.pi := by
          rw [perBump_eq_of_Ioo (k := k - 1)
            (by push_cast; linarith [hy.1, hx_eq, Real.pi_pos])
            (by push_cast; linarith [hyx, hx_eq]), hx_eq]
          push_cast; ring
        rw [harg, normBump, rawBump_zero_of_ge hw (by linarith [hy.1, hw_le, Real.pi_pos]),
          zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Explicit smooth (`C^∞`) periodic partition of `S¹` on the uniform grid `t_i = 2π i / n`,
constructed from `Real.smoothTransition` for every `n ≥ 1`. -/
def CirclePartition.smoothBump (n : ℕ) [NeZero n] : CirclePartition n where
  t i := 2 * Real.pi * (i.val : ℝ) / n
  t_strictMono i j hij := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hval : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    dsimp only; gcongr
  t_zero := by simp
  t_lt_two_pi i := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hval : (i.val : ℝ) < n := Nat.cast_lt.mpr i.isLt
    rw [div_lt_iff₀ hn]; nlinarith [Real.two_pi_pos]
  ϑ j x := normBump (2 * Real.pi / n)
    (Int.fract ((x - 2 * Real.pi * (j.val : ℝ) / n) / (2 * Real.pi)) * (2 * Real.pi))
  ϑ_smooth j := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    exact (perBump_contDiff (div_pos Real.two_pi_pos hn)
      (div_le_self Real.two_pi_pos.le (Nat.one_le_cast.mpr (NeZero.pos n)))).comp
      (contDiff_id.sub contDiff_const)
  ϑ_periodic j x := by
    dsimp only
    rw [show x + 2 * Real.pi - 2 * Real.pi * (j.val : ℝ) / n =
      (x - 2 * Real.pi * (j.val : ℝ) / n) + 2 * Real.pi by ring]
    exact perBump_periodic _ _
  integral_ϑ i j := by
    set w : ℝ := 2 * Real.pi / n
    set f : ℝ → ℝ := fun u ↦ normBump w (Int.fract (u / (2 * Real.pi)) * (2 * Real.pi))
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hw : 0 < w := div_pos Real.two_pi_pos hn
    have hw_le : w ≤ 2 * Real.pi :=
      div_le_self Real.two_pi_pos.le (Nat.one_le_cast.mpr (NeZero.pos n))
    have hnw : (n : ℝ) * w = 2 * Real.pi := mul_div_cancel₀ _ hn.ne'
    have hnext : (if h : i.val + 1 < n then 2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / n
        else 2 * Real.pi) = ((i.val : ℝ) + 1) * w := by
      split_ifs with h
      · push_cast; ring
      · have hi_cast : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by omega)
        rw [hi_cast, hnw]
    rw [show 2 * Real.pi * (i.val : ℝ) / n = (i.val : ℝ) * w by ring, hnext]
    simp_rw [show ∀ x : ℝ, x - 2 * Real.pi * (j.val : ℝ) / n = x - (j.val : ℝ) * w by
      intro x; ring]
    change ∫ τ in (i.val : ℝ) * w..((i.val : ℝ) + 1) * w, f (τ - (j.val : ℝ) * w) = _
    set d : ℤ := (i.val : ℤ) - (j.val : ℤ)
    rw [intervalIntegral.integral_comp_sub_right f ((j.val : ℝ) * w),
      show (i.val : ℝ) * w - (j.val : ℝ) * w = (d : ℝ) * w by dsimp only [d]; push_cast; ring,
      show ((i.val : ℝ) + 1) * w - (j.val : ℝ) * w = ((d : ℝ) + 1) * w by
        dsimp only [d]; push_cast; ring]
    have hcell_zero : ∀ {m : ℤ}, 1 ≤ m → m * w + w ≤ 2 * Real.pi →
        ∫ u in (m : ℝ) * w..((m : ℝ) + 1) * w, f u = 0 := fun {m} hm1 hm2 ↦ by
      rw [intervalIntegral.integral_of_le (by nlinarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hm0 : (0 : ℝ) ≤ (m : ℝ) * w :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ m)) hw.le
      have harg := perBump_eq_of_Ioo (k := 0) (by simpa using hm0.trans hu.1.le)
        (by simpa using lt_of_lt_of_le hu.2 (by linarith))
      simp only [f, harg, normBump, Int.cast_zero, zero_mul, sub_zero]
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      rw [rawBump_zero_of_ge hw (by nlinarith [hu.1, hm1R, hw]), zero_div]
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]
      rw [show (d : ℝ) * w = 0 by simp [d], show ((d : ℝ) + 1) * w = w by simp [d]]
      rw [intervalIntegral.integral_of_le hw.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hcongr : ∫ u in Ioo 0 w, f u = ∫ u in Ioo 0 w, normBump w u :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          dsimp only [f]
          rw [perBump_eq_of_Ioo (k := 0) (by simpa using hu.1.le)
            (by simpa using hu.2.trans_le hw_le)]
          simp
      rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hw.le,
        show (fun τ ↦ normBump w τ) = fun τ ↦ rawBump w τ / ∫ s in (0 : ℝ)..w, rawBump w s from
          funext (normBump_eq w),
        intervalIntegral.integral_div, div_self (integral_rawBump_pos hw).ne']
    · simp only [hij, ↓reduceIte]
      have hd_ne : d ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
      · have hper_eq : ∫ u in (d : ℝ) * w..((d : ℝ) + 1) * w, f u =
            ∫ u in (d : ℝ) * w..((d : ℝ) + 1) * w, f (u + 2 * Real.pi) :=
          intervalIntegral.integral_congr fun u _ ↦ (perBump_periodic w u).symm
        rw [hper_eq, intervalIntegral.integral_comp_add_right f (2 * Real.pi),
          show (d : ℝ) * w + 2 * Real.pi = ((d + n : ℤ) : ℝ) * w by push_cast; linarith [hnw],
          show ((d : ℝ) + 1) * w + 2 * Real.pi = (((d + n : ℤ) : ℝ) + 1) * w by
            push_cast; linarith [hnw]]
        have hle' : ((d + n : ℤ) : ℝ) + 1 ≤ n := by
          exact_mod_cast (by omega : d + (n : ℤ) + 1 ≤ n)
        exact hcell_zero (by omega) (by nlinarith [hw, hnw])
      · have hle' : (d : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : d + 1 ≤ n)
        exact hcell_zero (by omega) (by nlinarith [hw, hnw])

/-- Evaluation formula for `(CirclePartition.smoothBump n).ϑ`. -/
theorem CirclePartition.smoothBump_vartheta (n : ℕ) [NeZero n] (j : Fin n) (x : ℝ) :
    (CirclePartition.smoothBump n).ϑ j x = normBump (2 * Real.pi / n)
      (Int.fract ((x - 2 * Real.pi * (j.val : ℝ) / n) / (2 * Real.pi)) * (2 * Real.pi)) :=
  rfl

/-! ### 4. Concrete trigonometric `CirclePartition 2` witness -/

private lemma integral_trigTwo_cell (a b s : ℝ) (hsin : ∫ x in a..b, Real.sin x = 2 * s)
    (hb : b - a = Real.pi) (hcos : ∫ x in a..b, Real.cos (3 * x) = 0) (c : ℝ) :
    ∫ x in a..b, (1 / (2 * Real.pi) + c * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x))) =
      1 / 2 + c * s / 2 := by
  have heq : (fun x : ℝ ↦ 1 / (2 * Real.pi) +
      c * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x))) =
      fun x ↦ 1 / (2 * Real.pi) +
        (c * ((1 / 4 : ℝ) * Real.sin x) + c * ((1 / 4) * Real.cos (3 * x))) := by funext x; ring
  have hc : IntervalIntegrable (fun _ : ℝ ↦ 1 / (2 * Real.pi)) volume a b :=
    continuous_const.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun x : ℝ ↦ c * ((1 / 4 : ℝ) * Real.sin x)) volume a b :=
    (continuous_const.mul (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
  have hcs : IntervalIntegrable (fun x : ℝ ↦ c * ((1 / 4 : ℝ) * Real.cos (3 * x))) volume a b :=
    (continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_add hc (hs.add hcs), intervalIntegral.integral_add hs hcs,
    intervalIntegral.integral_const, smul_eq_mul, hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hsin, hcos]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Concrete trigonometric `CirclePartition 2` with nodes `t₀ = 0, t₁ = π` and non-vanishing
node values/derivatives (`β₀⁰ = 1/(2π) + 1/4`, `ϑ'₀(0) = 1/4`). -/
def CirclePartition.trigTwo : CirclePartition 2 where
  t i := if i = 0 then 0 else Real.pi
  t_strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all [Real.pi_pos]
  t_zero := rfl
  t_lt_two_pi i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]
  ϑ j x := 1 / (2 * Real.pi) +
    (if j = 0 then (1 : ℝ) else -1) * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x))
  ϑ_smooth j := contDiff_const.add (contDiff_const.mul ((contDiff_const.mul Real.contDiff_sin).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))))
  ϑ_periodic j x := by
    have hcos : Real.cos (3 * (x + 2 * Real.pi)) = Real.cos (3 * x) := by
      rw [show 3 * (x + 2 * Real.pi) = 3 * x + (3 : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi]
    simp [Real.sin_add_two_pi, hcos]
  integral_ϑ i j := by
    have hsin0 : ∫ x in (0 : ℝ)..Real.pi, Real.sin x = 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _))
        (Real.continuous_sin.intervalIntegrable 0 Real.pi)
      simp at h; linarith
    have hsin1 : ∫ x in Real.pi..2 * Real.pi, Real.sin x = -2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _))
        (Real.continuous_sin.intervalIntegrable Real.pi (2 * Real.pi))
      simp at h; linarith
    have hder3 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.sin (3 * y) / 3) (Real.cos (3 * x)) x :=
      fun x ↦ by simpa [mul_one] using ((hasDerivAt_id x).const_mul 3).sin.div_const 3
    have hcos0 : ∫ x in (0 : ℝ)..Real.pi, Real.cos (3 * x) = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder3 x)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
          0 Real.pi)
      simpa [show (3 : ℝ) * Real.pi = ↑(3 : ℕ) * Real.pi by norm_num, Real.sin_nat_mul_pi] using h
    have hcos1 : ∫ x in Real.pi..2 * Real.pi, Real.cos (3 * x) = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder3 x)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
          Real.pi (2 * Real.pi))
      rw [show 3 * (2 * Real.pi) = ↑(6 : ℕ) * Real.pi by push_cast; ring,
        show (3 : ℝ) * Real.pi = ↑(3 : ℕ) * Real.pi by norm_num,
        Real.sin_nat_mul_pi, Real.sin_nat_mul_pi] at h
      linarith
    fin_cases i <;> fin_cases j
    · change ∫ x in (0 : ℝ)..Real.pi,
        1 / (2 * Real.pi) + 1 * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x)) = 1
      rw [integral_trigTwo_cell 0 Real.pi 1 (by linarith [hsin0]) (sub_zero _) hcos0 1]; norm_num
    · change ∫ x in (0 : ℝ)..Real.pi,
        1 / (2 * Real.pi) + (-1) * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x)) = 0
      rw [integral_trigTwo_cell 0 Real.pi 1 (by linarith [hsin0]) (sub_zero _) hcos0 (-1)]; norm_num
    · change ∫ x in Real.pi..2 * Real.pi,
        1 / (2 * Real.pi) + 1 * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x)) = 0
      rw [integral_trigTwo_cell Real.pi (2 * Real.pi) (-1) (by linarith [hsin1])
        (by ring) hcos1 1]; norm_num
    · change ∫ x in Real.pi..2 * Real.pi,
        1 / (2 * Real.pi) + (-1) * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x)) = 1
      rw [integral_trigTwo_cell Real.pi (2 * Real.pi) (-1) (by linarith [hsin1])
        (by ring) hcos1 (-1)]; norm_num

@[simp] theorem CirclePartition.trigTwo_t (i : Fin 2) :
    CirclePartition.trigTwo.t i = if i = 0 then 0 else Real.pi := rfl

@[simp] theorem CirclePartition.trigTwo_vartheta (j : Fin 2) (x : ℝ) :
    CirclePartition.trigTwo.ϑ j x = 1 / (2 * Real.pi) +
      (if j = 0 then (1 : ℝ) else -1) * ((1 / 4 : ℝ) * Real.sin x + (1 / 4) * Real.cos (3 * x)) :=
  rfl

/-! ### 5. Cochains, projector `P_Z`, homotopy `h`, and `LinearSpecialContraction` -/

/-- Simplicial cochains `C⁰ × C¹` on the `n`-vertex triangulation of `S¹`. -/
abbrev Cochains (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)

/-- Cochain differential `d_Z : Cochains n →ₗ[ℂ] Cochains n`, sending `(φ, ψ)` to
`(0, fun i ↦ φ (i + 1) - φ i)` (cyclic mod `n`). -/
def cochainD (n : ℕ) [NeZero n] : Cochains n →ₗ[ℂ] Cochains n where
  toFun c := (0, fun i ↦ c.1 (i + 1) - c.1 i)
  map_add' _ _ := by
    apply Prod.ext
    · simp
    · funext i; simp; ring
  map_smul' _ _ := by
    apply Prod.ext
    · simp
    · funext i; simp; ring

@[simp] theorem cochainD_apply (n : ℕ) [NeZero n] (c : Cochains n) :
    cochainD n c = (0, fun i ↦ c.1 (i + 1) - c.1 i) := rfl

@[simp] theorem cochainD_comp_cochainD (n : ℕ) [NeZero n] : cochainD n ∘ₗ cochainD n = 0 := by
  apply LinearMap.ext; intro c; apply Prod.ext <;> funext i <;> simp

section Contraction

variable {n : ℕ} [NeZero n] (P : CirclePartition n)

/-- Chain–form pairing `⟨α^i, a⟩ = a₀(t_i)` with the `0`-chain `α^i = [t_i]`. -/
def pairAlpha (i : Fin n) : CircleForms →ₗ[ℂ] ℂ where
  toFun a := coeff0 a.1 (P.t i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pairAlpha_apply (i : Fin n) (a : CircleForms) :
    pairAlpha P i a = coeff0 a.1 (P.t i) := rfl

/-- Chain–form pairing `⟨β^i, a⟩ = ∫_{t_i}^{t_{i+1}} a₁` with the `1`-chain
`β^i = [t_i, t_{i+1}]`. -/
def pairBeta (i : Fin n) : CircleForms →ₗ[ℂ] ℂ where
  toFun a := ∫ τ in P.t i..P.tNext i, coeff1 a.2 τ
  map_add' a b := by
    simp only [Prod.snd_add, coeff1_add]
    exact intervalIntegral.integral_add
      ((contDiff_coeff1 a.2).continuous.intervalIntegrable _ _)
      ((contDiff_coeff1 b.2).continuous.intervalIntegrable _ _)
  map_smul' c a := by
    simp only [Prod.smul_snd, coeff1_smul, smul_eq_mul]
    exact intervalIntegral.integral_const_mul c (coeff1 a.2)

@[simp] theorem pairBeta_apply (i : Fin n) (a : CircleForms) :
    pairBeta P i a = ∫ τ in P.t i..P.tNext i, coeff1 a.2 τ := rfl

/-- Cochain projection `P_Z : CircleForms →ₗ[ℂ] Cochains n` (Eqs. (63)–(64)). -/
def projZ : CircleForms →ₗ[ℂ] Cochains n where
  toFun a := (fun i ↦ pairAlpha P i a, fun i ↦ pairBeta P i a)
  map_add' a b := by apply Prod.ext <;> funext i <;> exact map_add _ a b
  map_smul' c a := by apply Prod.ext <;> funext i <;> exact map_smul _ c a

@[simp] theorem projZ_apply (a : CircleForms) :
    projZ P a = (fun i ↦ pairAlpha P i a, fun i ↦ pairBeta P i a) := rfl

/-- Whitney-type cochain inclusion `I_Z : Cochains n →ₗ[ℂ] CircleForms` (Eqs. (60), (62)). -/
def inclZ : Cochains n →ₗ[ℂ] CircleForms where
  toFun c := (∑ i : Fin n, c.1 i • P.alpha i, ∑ j : Fin n, c.2 j • P.beta j)
  map_add' _ _ := by apply Prod.ext <;> simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by apply Prod.ext <;> simp [Finset.smul_sum, smul_smul]

@[simp] theorem inclZ_apply (c : Cochains n) :
    inclZ P c = (∑ i : Fin n, c.1 i • P.alpha i, ∑ j : Fin n, c.2 j • P.beta j) := rfl

/-- Inclusion of a `0`-cochain `(φ, 0)` expands in the dual `0`-form basis `α_j`. -/
theorem inclZ_fst_zero (φ : Fin n → ℂ) :
    inclZ P (φ, 0) = ∑ j : Fin n, φ j • (P.alpha j, (0 : CircleForm1)) := by
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- Inclusion of a `1`-cochain `(0, ψ)` expands in the dual `1`-form basis `β_j`. -/
theorem inclZ_zero_snd (ψ : Fin n → ℂ) :
    inclZ P (0, ψ) = ∑ j : Fin n, ψ j • ((0 : CircleForm0), P.beta j) := by
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem inclZ_single_zero (i : Fin n) :
    inclZ P (Pi.single i 1, 0) = (P.alpha i, 0) := by
  apply Prod.ext
  · apply circleForm0_ext_coeff0; funext t; simp
  · apply circleForm1_ext_coeff1; funext t; simp

theorem inclZ_zero_single (j : Fin n) :
    inclZ P (0, Pi.single j 1) = (0, P.beta j) := by
  apply Prod.ext
  · apply circleForm0_ext_coeff0; funext t; simp
  · apply circleForm1_ext_coeff1; funext t; simp

@[simp] theorem coeff0_sum_fin {ι : Type*} (s : Finset ι) (f : ι → CircleForm0) (t : ℝ) :
    coeff0 (∑ i ∈ s, f i) t = ∑ i ∈ s, coeff0 (f i) t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [ih]

@[simp] theorem coeff1_sum_fin {ι : Type*} (s : Finset ι) (f : ι → CircleForm1) (t : ℝ) :
    coeff1 (∑ i ∈ s, f i) t = ∑ i ∈ s, coeff1 (f i) t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [ih]

/-- `P_Z ∘ I_Z = id` on `Cochains n`. -/
@[simp] theorem projZ_comp_inclZ : projZ P ∘ₗ inclZ P = LinearMap.id := by
  apply LinearMap.ext; intro c; apply Prod.ext <;> funext i
  · simp [apply_ite ((↑) : ℝ → ℂ)]
  · simp only [LinearMap.comp_apply, projZ_apply, inclZ_apply, pairBeta_apply,
      coeff1_sum_fin, coeff1_smul, CirclePartition.coeff1_beta, LinearMap.id_apply]
    rw [intervalIntegral_finset_sum (s := Finset.univ)
      (f := fun j τ ↦ c.2 j * (P.ϑ j τ : ℂ)) fun j _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (P.ϑ_smooth j).continuous)).intervalIntegrable _ _]
    have hterm : ∀ j : Fin n,
        (∫ τ in P.t i..P.tNext i, c.2 j * (P.ϑ j τ : ℂ)) = if i = j then c.2 j else 0 :=
      fun j ↦ by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
          P.integral_ϑ_tNext i j]
        split_ifs <;> simp
    simp [hterm]

/-- Evaluation of a `2π`-periodic function at `P.tNext i` equals evaluation at `P.t (i + 1)`. -/
theorem coeff0_at_tNext (g : ℝ → ℂ) (hg : Function.Periodic g (2 * Real.pi)) (i : Fin n) :
    g (P.tNext i) = g (P.t (i + 1)) := by
  rw [CirclePartition.tNext_eq]
  split_ifs with h
  · have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
    have hsucc : (i + 1 : Fin n) = ⟨i.val + 1, h⟩ := by
      ext; rw [Fin.val_add, h1, Nat.mod_eq_of_lt h]
    rw [hsucc]
  · have hi_zero : i + 1 = 0 := by
      by_cases hn : n = 1
      · ext; rw [Fin.val_zero]; exact Nat.lt_one_iff.mp (hn ▸ (i + 1).isLt)
      · have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
        ext; rw [Fin.val_add, h1, Fin.val_zero]
        have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self]
    rw [hi_zero, P.t_zero, ← zero_add (2 * Real.pi), hg 0]

/-- `d ∘ I_Z = I_Z ∘ d_Z`. -/
theorem circleD_comp_inclZ : circleD ∘ₗ inclZ P = inclZ P ∘ₗ cochainD n := by
  apply LinearMap.ext; intro c; apply Prod.ext
  · simp
  · apply circleForm1_ext_coeff1; funext t
    simp only [LinearMap.comp_apply, inclZ_apply, circleD_apply, _root_.map_sum, _root_.map_smul,
      cochainD_apply, coeff1_sum_fin, coeff1_smul, CirclePartition.extDeriv_alpha,
      coeff1_sub, CirclePartition.coeff1_beta, mul_sub, Finset.sum_sub_distrib]
    have hshift : (∑ i : Fin n, c.1 i * (P.ϑ (i - 1) t : ℂ)) =
        ∑ i : Fin n, c.1 (i + 1) * (P.ϑ i t : ℂ) :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun x ↦ by simp
    rw [hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `P_Z ∘ d = d_Z ∘ P_Z`. -/
theorem projZ_comp_circleD : projZ P ∘ₗ circleD = cochainD n ∘ₗ projZ P := by
  apply LinearMap.ext; intro a; apply Prod.ext <;> funext i
  · simp
  · simp only [LinearMap.comp_apply, projZ_apply, circleD_apply, pairBeta_apply,
      coeff1_circleExtDeriv0, cochainD_apply, pairAlpha_apply]
    have hftc : ∫ τ in P.t i..P.tNext i, deriv (coeff0 a.1) τ =
        coeff0 a.1 (P.tNext i) - coeff0 a.1 (P.t i) :=
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ (contDiff_coeff0 a.1).differentiable (by simp) x)
        ((contDiff_infty_iff_deriv.mp (contDiff_coeff0 a.1)).2.continuous.intervalIntegrable _ _)
    rw [hftc, coeff0_at_tNext P (coeff0 a.1) (periodic_coeff0 a.1) i]

/-- Scalar formula for the contracting homotopy `h` on `1`-forms (Eq. (65)):
`h(f dt)(t) = ∫₀^t f(τ) dτ - ∑_j (∫_{t_j}^{t_{j+1}} f(τ) dτ) ∫₀^t ϑ_j(τ) dτ`. -/
def homotopy1Fun (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (∫ τ in (0 : ℝ)..t, f τ) -
    ∑ j : Fin n, (∫ τ in P.t j..P.tNext j, f τ) * ∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ)

/-- Definitional equation for `homotopy1Fun`. -/
theorem homotopy1Fun_eq (f : ℝ → ℂ) (t : ℝ) :
    homotopy1Fun P f t = (∫ τ in (0 : ℝ)..t, f τ) -
      ∑ j : Fin n, (∫ τ in P.t j..P.tNext j, f τ) * ∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ) :=
  rfl

/-- Smoothness of `homotopy1Fun P f`. -/
theorem homotopy1Fun_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (homotopy1Fun P f) :=
  (contDiff_intervalIntegral_right hf).sub (ContDiff.sum fun j _ ↦ contDiff_const.mul
    (contDiff_intervalIntegral_right (Complex.ofRealCLM.contDiff.comp (P.ϑ_smooth j))))

private lemma integral_two_pi_eq_sum_cells (f : ℝ → ℂ) (hf : Continuous f) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, f τ = ∑ j : Fin n, ∫ τ in P.t j..P.tNext j, f τ := by
  have h := P.integral_partPt_eq_sum (r := n) hf
  rw [P.partPt_n] at h
  rw [h, ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ ∫ τ in P.partPt m..P.partPt (m + 1), f τ)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [P.partPt_val j, P.partPt_succ j]

/-- `2π`-periodicity of `homotopy1Fun P f` (from cancellation of the full-period integral). -/
theorem homotopy1Fun_periodic {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (homotopy1Fun P f) (2 * Real.pi) := fun t ↦ by
  have hadj_f : ∫ τ in (0 : ℝ)..t + 2 * Real.pi, f τ =
      (∫ τ in (0 : ℝ)..t, f τ) + ∫ τ in (0 : ℝ)..2 * Real.pi, f τ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 t)
      (hf_cont.intervalIntegrable t (t + 2 * Real.pi)),
      hf_per.intervalIntegral_add_eq t 0, zero_add]
  have hadj_ϑ : ∀ j : Fin n, ∫ τ in (0 : ℝ)..t + 2 * Real.pi, (P.ϑ j τ : ℂ) =
      (∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ)) + 1 := fun j ↦ by
    have hcont : Continuous (fun τ ↦ (P.ϑ j τ : ℂ)) :=
      Complex.ofRealCLM.continuous.comp (P.ϑ_smooth j).continuous
    have hper : Function.Periodic (fun τ ↦ (P.ϑ j τ : ℂ)) (2 * Real.pi) :=
      fun τ ↦ by simp [P.ϑ_periodic j τ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 t)
      (hcont.intervalIntegrable t (t + 2 * Real.pi)), hper.intervalIntegral_add_eq t 0, zero_add]
    simp_rw [intervalIntegral.integral_ofReal]
    rw [P.integral_ϑ_two_pi j, Complex.ofReal_one]
  simp only [homotopy1Fun, hadj_f, hadj_ϑ, mul_add, mul_one, Finset.sum_add_distrib,
    integral_two_pi_eq_sum_cells P f hf_cont]
  ring

/-- Vanishing of `homotopy1Fun P f` at every partition vertex `P.t i`. -/
@[simp] theorem homotopy1Fun_apply_t {f : ℝ → ℂ} (hf_cont : Continuous f) (i : Fin n) :
    homotopy1Fun P f (P.t i) = 0 := by
  have hint_ϑ : ∀ j : Fin n,
      ∫ τ in (0 : ℝ)..P.t i, (P.ϑ j τ : ℂ) = if j.val < i.val then 1 else 0 := fun j ↦ by
    rw [intervalIntegral.integral_ofReal, ← P.partPt_val i, P.integral_partPt_ϑ j i.isLt.le]
    split_ifs <;> simp
  have hsum : ∑ j : Fin n, (∫ τ in P.t j..P.tNext j, f τ) *
      (if j.val < i.val then (1 : ℂ) else 0) =
      ∑ m ∈ Finset.range i.val, ∫ τ in P.partPt m..P.partPt (m + 1), f τ := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      (fun j _ ↦ by rw [P.partPt_val j, P.partPt_succ j])
  rw [homotopy1Fun]; simp_rw [hint_ϑ]
  rw [hsum, ← P.integral_partPt_eq_sum hf_cont, P.partPt_val i, sub_self]

/-- Derivative of `homotopy1Fun P f` equals `f(t) - ∑_j (∫_{t_j}^{t_{j+1}} f) ϑ_j(t)`. -/
theorem deriv_homotopy1Fun {f : ℝ → ℂ} (hf_cont : Continuous f) (t : ℝ) :
    deriv (homotopy1Fun P f) t =
      f t - ∑ j : Fin n, (∫ τ in P.t j..P.tNext j, f τ) * (P.ϑ j t : ℂ) := by
  have hf_der := intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
    (hf_cont.stronglyMeasurableAtFilter volume (nhds t)) hf_cont.continuousAt
  have hϑ_der : ∀ j : Fin n,
      HasDerivAt (fun s ↦ (∫ τ in P.t j..P.tNext j, f τ) * ∫ τ in (0 : ℝ)..s, (P.ϑ j τ : ℂ))
        ((∫ τ in P.t j..P.tNext j, f τ) * (P.ϑ j t : ℂ)) t := fun j ↦ by
    have hcont : Continuous (fun τ ↦ (P.ϑ j τ : ℂ)) :=
      Complex.ofRealCLM.continuous.comp (P.ϑ_smooth j).continuous
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt).const_mul _
  exact (hf_der.sub (HasDerivAt.fun_sum fun j _ ↦ hϑ_der j)).deriv

/-- Contracting homotopy `h : CircleForms →ₗ[ℂ] CircleForms` (Eq. (65)). -/
def homotopy : CircleForms →ₗ[ℂ] CircleForms where
  toFun a :=
    (form0OfFun (homotopy1Fun P (coeff1 a.2)) (homotopy1Fun_smooth P (contDiff_coeff1 a.2))
      (homotopy1Fun_periodic P (contDiff_coeff1 a.2).continuous (periodic_coeff1 a.2)), 0)
  map_add' a b := by
    apply Prod.ext
    · apply circleForm0_ext_coeff0; funext t
      simp only [Prod.fst_add, coeff0_add, coeff0_form0OfFun, homotopy1Fun, Prod.snd_add,
        coeff1_add]
      rw [intervalIntegral.integral_add ((contDiff_coeff1 a.2).continuous.intervalIntegrable _ _)
        ((contDiff_coeff1 b.2).continuous.intervalIntegrable _ _)]
      have hterm : ∀ j : Fin n,
          (∫ τ in P.t j..P.tNext j, coeff1 a.2 τ + coeff1 b.2 τ) *
              (∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ)) =
            (∫ τ in P.t j..P.tNext j, coeff1 a.2 τ) * (∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ)) +
            (∫ τ in P.t j..P.tNext j, coeff1 b.2 τ) * (∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ)) :=
        fun j ↦ by
          rw [intervalIntegral.integral_add
            ((contDiff_coeff1 a.2).continuous.intervalIntegrable _ _)
            ((contDiff_coeff1 b.2).continuous.intervalIntegrable _ _), add_mul]
      simp_rw [hterm, Finset.sum_add_distrib]; ring
    · simp
  map_smul' c a := by
    apply Prod.ext
    · apply circleForm0_ext_coeff0; funext t
      simp only [RingHom.id_apply, Prod.smul_fst, coeff0_smul, coeff0_form0OfFun, homotopy1Fun,
        Prod.smul_snd, coeff1_smul]
      rw [intervalIntegral.integral_const_mul, mul_sub, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul, mul_assoc]
    · simp

@[simp] theorem coeff0_homotopy_fst (a : CircleForms) (t : ℝ) :
    coeff0 (homotopy P a).1 t = homotopy1Fun P (coeff1 a.2) t := rfl

@[simp] theorem homotopy_snd (a : CircleForms) : (homotopy P a).2 = 0 := rfl

@[simp] theorem homotopy_fst_zero (g : CircleForm0) : homotopy P (g, 0) = 0 := by
  apply Prod.ext
  · apply circleForm0_ext_coeff0; funext t; simp [homotopy1Fun]
  · simp

/-- Homotopy identity on `1`-forms (Eq. (66)): `d(h a₁) = a₁ - P_Z a₁`. -/
theorem extDeriv_homotopy_oneForm (a₁ : CircleForm1) :
    circleExtDeriv0 (homotopy P (0, a₁)).1 = a₁ - (inclZ P (projZ P (0, a₁))).2 := by
  apply circleForm1_ext_coeff1; funext t
  simp only [coeff1_circleExtDeriv0, coeff1_sub, inclZ_apply, projZ_apply, pairBeta_apply,
    coeff1_sum_fin, coeff1_smul, CirclePartition.coeff1_beta]
  exact deriv_homotopy1Fun P (contDiff_coeff1 a₁).continuous t

/-- Homotopy identity on `0`-forms (Eq. (67)): `h(d a₀) = a₀ - P_Z a₀`. -/
theorem homotopy_extDeriv_zeroForm (a₀ : CircleForm0) :
    (homotopy P (circleD (a₀, 0))).1 = a₀ - (inclZ P (projZ P (a₀, 0))).1 := by
  apply circleForm0_ext_coeff0; funext t
  set g := coeff0 a₀
  have hdg_cont : Continuous (deriv g) :=
    (contDiff_infty_iff_deriv.mp (contDiff_coeff0 a₀)).2.continuous
  have hϑ_cont : ∀ j : Fin n, Continuous (fun τ ↦ (P.ϑ j τ : ℂ)) := fun j ↦
    Complex.continuous_ofReal.comp (P.ϑ_smooth j).continuous
  have hftc_t : ∫ τ in (0 : ℝ)..t, deriv g τ = g t - g 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (contDiff_coeff0 a₀).differentiable (by simp) x) (hdg_cont.intervalIntegrable _ _)
  have hftc_cell : ∀ j : Fin n,
      ∫ τ in P.t j..P.tNext j, deriv g τ = g (P.t (j + 1)) - g (P.t j) := fun j ↦ by
    have h1 : ∫ τ in P.t j..P.tNext j, deriv g τ = g (P.tNext j) - g (P.t j) :=
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ (contDiff_coeff0 a₀).differentiable (by simp) x)
        (hdg_cont.intervalIntegrable _ _)
    rw [h1, coeff0_at_tNext P g (periodic_coeff0 a₀) j]
  simp only [coeff0_homotopy_fst, circleD_apply, homotopy1Fun, coeff1_circleExtDeriv0,
    coeff0_sub, inclZ_apply, projZ_apply, pairAlpha_apply, coeff0_sum_fin, coeff0_smul,
    CirclePartition.coeff0_alpha]
  change (∫ τ in (0 : ℝ)..t, deriv g τ) -
      ∑ j : Fin n, (∫ τ in P.t j..P.tNext j, deriv g τ) * ∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ) =
    g t - ∑ i : Fin n, g (P.t i) * (P.alphaFun i t : ℂ)
  rw [hftc_t]
  simp_rw [hftc_cell, sub_mul, Finset.sum_sub_distrib]
  have hshift :
      (∑ j : Fin n, g (P.t (j + 1)) * ∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ)) =
        ∑ j : Fin n, g (P.t j) * ∫ τ in (0 : ℝ)..t, (P.ϑ (j - 1) τ : ℂ) :=
    (Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun x ↦ by simp).symm
  rw [hshift, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ j : Fin n, (g (P.t j) * (∫ τ in (0 : ℝ)..t, (P.ϑ (j - 1) τ : ℂ)) -
        g (P.t j) * (∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ)))) =
      ∑ j : Fin n, g (P.t j) * ((P.alphaFun j t : ℂ) - if j = 0 then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint : (∫ τ in (0 : ℝ)..t, (P.ϑ (j - 1) τ : ℂ)) - (∫ τ in (0 : ℝ)..t, (P.ϑ j τ : ℂ)) =
        ((∫ τ in (0 : ℝ)..t, (P.ϑ (j - 1) τ - P.ϑ j τ) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_sub ((hϑ_cont (j - 1)).intervalIntegrable _ _)
          ((hϑ_cont j).intervalIntegrable _ _),
        intervalIntegral.integral_congr (fun τ _ ↦ (Complex.ofReal_sub _ _).symm),
        intervalIntegral.integral_ofReal]
    rw [← mul_sub, hint, CirclePartition.alphaFun]
    split_ifs <;> simp
  rw [hdiff]; simp_rw [mul_sub, Finset.sum_sub_distrib]; simp [P.t_zero]

/-- Contracting identity `d ∘ h + h ∘ d = id - I_Z ∘ P_Z` on `CircleForms`. -/
theorem circleD_comp_homotopy_add_homotopy_comp_circleD :
    circleD ∘ₗ homotopy P + homotopy P ∘ₗ circleD = LinearMap.id - inclZ P ∘ₗ projZ P := by
  apply LinearMap.ext; intro a; apply Prod.ext
  · simpa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply] using homotopy_extDeriv_zeroForm P a.1
  · have h1 := extDeriv_homotopy_oneForm P a.2
    have hhom : (homotopy P a).1 = (homotopy P (0, a.2)).1 := rfl
    have hproj : (inclZ P (projZ P a)).2 = (inclZ P (projZ P (0, a.2))).2 := rfl
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, Prod.snd_add, Prod.snd_sub,
      circleD_apply, homotopy_snd, add_zero, hhom, hproj]
    exact h1

/-- Side condition `h ∘ I_Z = 0`. -/
@[simp] theorem homotopy_comp_inclZ : homotopy P ∘ₗ inclZ P = 0 := by
  apply LinearMap.ext; intro c; apply Prod.ext
  · apply circleForm0_ext_coeff0; funext t
    simp only [LinearMap.comp_apply, inclZ_apply, coeff0_homotopy_fst, homotopy1Fun,
      coeff1_sum_fin, coeff1_smul, CirclePartition.coeff1_beta, LinearMap.zero_apply,
      Prod.fst_zero, coeff0_zero]
    rw [intervalIntegral_finset_sum (s := Finset.univ)
      (f := fun k τ ↦ c.2 k * (P.ϑ k τ : ℂ)) fun k _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (P.ϑ_smooth k).continuous)).intervalIntegrable _ _]
    have hcell : ∀ j : Fin n,
        (∫ τ in P.t j..P.tNext j, ∑ k : Fin n, c.2 k * (P.ϑ k τ : ℂ)) = c.2 j := fun j ↦ by
      rw [intervalIntegral_finset_sum (s := Finset.univ)
        (f := fun k τ ↦ c.2 k * (P.ϑ k τ : ℂ)) fun k _ ↦
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (P.ϑ_smooth k).continuous)).intervalIntegrable _ _]
      have hterm : ∀ k : Fin n,
          (∫ τ in P.t j..P.tNext j, c.2 k * (P.ϑ k τ : ℂ)) = if j = k then c.2 k else 0 :=
        fun k ↦ by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
            P.integral_ϑ_tNext j k]
          split_ifs <;> simp
      simp [hterm]
    simp_rw [hcell, intervalIntegral.integral_const_mul, sub_self]
  · simp

/-- Side condition `P_Z ∘ h = 0`. -/
@[simp] theorem projZ_comp_homotopy : projZ P ∘ₗ homotopy P = 0 := by
  apply LinearMap.ext; intro a; apply Prod.ext <;> funext i
  · simp [homotopy1Fun_apply_t P (contDiff_coeff1 a.2).continuous i]
  · simp

/-- Side condition `h ∘ h = 0`. -/
@[simp] theorem homotopy_comp_homotopy : homotopy P ∘ₗ homotopy P = 0 := by
  apply LinearMap.ext; intro a; apply Prod.ext
  · apply circleForm0_ext_coeff0; funext t; simp [homotopy1Fun]
  · simp

/-- **Special linear contraction** `(inclZ, projZ, homotopy)` of `(CircleForms, circleD)` onto
`(Cochains n, cochainD n)` associated to a simplicial partition `P : CirclePartition n`. -/
def circleContraction : TauCeti.LinearSpecialContraction circleD (cochainD n) where
  incl := inclZ P
  proj := projZ P
  homotopy := homotopy P
  dM_comp_incl := circleD_comp_inclZ P
  proj_comp_dM := projZ_comp_circleD P
  proj_comp_incl := projZ_comp_inclZ P
  dM_comp_homotopy_add_homotopy_comp_dM := circleD_comp_homotopy_add_homotopy_comp_circleD P
  homotopy_comp_incl := homotopy_comp_inclZ P
  proj_comp_homotopy := projZ_comp_homotopy P
  homotopy_comp_homotopy := homotopy_comp_homotopy P

@[simp] theorem circleContraction_incl : (circleContraction P).incl = inclZ P := rfl
@[simp] theorem circleContraction_proj : (circleContraction P).proj = projZ P := rfl
@[simp] theorem circleContraction_homotopy : (circleContraction P).homotopy = homotopy P := rfl

end Contraction

end Papers.arxiv_2406_17922.Circle

end
