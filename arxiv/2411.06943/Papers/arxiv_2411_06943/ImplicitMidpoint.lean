module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Asymptotic
   Stability of Many Numerical Schemes for Phase-Field Modeling", arXiv:2411.06943,
   https://arxiv.org/abs/2411.06943, DOI: https://doi.org/10.1007/s10915-025-03147-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.MonotoneCubic
public import Papers.arxiv_2411_06943.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Implicit Midpoint Scheme: Variational Equivalence, Thresholds, and Energy Stability

This module formalizes under standard Lean axioms the second-order implicit midpoint (IM) scheme and
its variational step-energy minimization formulation (IM-min) for the scalar Allen--Cahn ODE from
Section 3.3 of Pansheng Li and Dongling Wang, *Asymptotic Stability of Many Numerical Schemes for
Phase-Field Modeling*, `arXiv:2411.06943v1` (`V4.tex`).

## Main declarations

* `imResidual`, `IsIMSol`, `imStepEnergy`, `IsIMMinSol`, `hasDerivAt_imStepEnergy`,
  `imResidual_eq_zero_of_isMinOn`, `IsIMMinSol.isIMSol`, `im_not_isMinOn_zero_of_gt`,
  `exists_isIMSol_not_isIMMinSol_of_gt`.
* `imStep`, `imSeq`, `existsUnique_imResidual_eq_zero`, `existsUnique_isIMSol`,
  `isIMSol_iff_eq_imSeq`, `isMinOn_imStepEnergy_iff`, `isIMMinSol_iff_isIMSol`.
* `exists_wrongSteadyState_isIMSol`, `exists_wrongSteadyState_imSeq`, `imThreshold`,
  `imThreshold_pos`, `imThreshold_lt_two_mul_sq`, `sInf_range_imThreshold`,
  `imSeq_eq_sign_of_mem`, `im_convergesMonotonically_of_notMem`,
  `im_not_convergesMonotonically_of_gt_threshold`, `im_isEnergyStable`, `isEnergyStable_of_isIMSol`.

## Source correspondence

* `V4.tex`, Section 3.3 (`V4.tex:539-626`) and Table 1
  (`V4.tex:816-836`): `\label{eq:IM}`, Lemma 3.6
  `\label{lem:IM1}`, Theorem 3.7 `\label{thm1:IM}`, and Theorem 3.8 `\label{thm:IM2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_06943

variable {ε h : ℝ}

/-! ### 1. Implicit midpoint residual, variational step energy, and derivative bridge -/

/-- One-step residual of the implicit midpoint scheme. -/
noncomputable def imResidual (ε h uPrev uNext : ℝ) : ℝ :=
  (uNext - uPrev) / h + reaction ((uNext + uPrev) / 2) / ε ^ 2

theorem imResidual_def : imResidual = fun ε h uPrev uNext ↦
    (uNext - uPrev) / h + reaction ((uNext + uPrev) / 2) / ε ^ 2 := by rfl
@[simp low, grind =] theorem imResidual_apply (ε h uPrev uNext : ℝ) :
    imResidual ε h uPrev uNext = (uNext - uPrev) / h + reaction ((uNext + uPrev) / 2) / ε ^ 2 := by
  rfl
@[simp] theorem imResidual_neg (ε h uPrev uNext : ℝ) :
    imResidual ε h (-uPrev) (-uNext) = -imResidual ε h uPrev uNext := by
  simp only [imResidual_apply]
  rw [show (-uNext + -uPrev) / 2 = -((uNext + uPrev) / 2) by ring, reaction_neg]; ring
@[simp] theorem imResidual_self (ε h u : ℝ) : imResidual ε h u u = reaction u / ε ^ 2 := by
  simp only [imResidual_apply, sub_self, zero_div, zero_add]; rw [show (u + u) / 2 = u by ring]

/-- Continuity of the two-variable implicit midpoint residual. -/
theorem continuous_imResidual (ε h : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ imResidual ε h p.1 p.2) :=
  ((continuous_snd.sub continuous_fst).div_const h).add
    ((continuous_reaction.comp ((continuous_snd.add continuous_fst).div_const 2)).div_const (ε ^ 2))

/-- Predicate stating that $(u_n)_{n \in \mathbb{N}}$ solves the implicit midpoint scheme. -/
def IsIMSol (ε h u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → imResidual ε h (u (n - 1)) (u n) = 0

theorem isIMSol_def (ε h u₀ : ℝ) (u : ℕ → ℝ) :
    IsIMSol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → imResidual ε h (u (n - 1)) (u n) = 0 := by rfl
@[simp, grind =] theorem isIMSol_iff {u₀ : ℝ} {u : ℕ → ℝ} :
    IsIMSol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → imResidual ε h (u (n - 1)) (u n) = 0 := by rfl
theorem isIMSol_iff_succ {u₀ : ℝ} {u : ℕ → ℝ} :
    IsIMSol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, imResidual ε h (u n) (u (n + 1)) = 0 :=
  and_congr_right' ⟨fun h n ↦ h (n + 1) (Nat.succ_pos n),
    fun h n hn ↦ by cases n with | zero => omega | succ m => exact h m⟩

/-- Variational one-step functional $E_{\mathrm{IM}}^n(v)$ of the implicit midpoint scheme. -/
noncomputable def imStepEnergy (ε h uPrev v : ℝ) : ℝ :=
  (v - uPrev) ^ 2 / (4 * h) + potential ((v + uPrev) / 2) / ε ^ 2

theorem imStepEnergy_def : imStepEnergy = fun ε h uPrev v ↦
    (v - uPrev) ^ 2 / (4 * h) + potential ((v + uPrev) / 2) / ε ^ 2 := by rfl
@[simp low, grind =] theorem imStepEnergy_apply (ε h uPrev v : ℝ) :
    imStepEnergy ε h uPrev v = (v - uPrev) ^ 2 / (4 * h) + potential ((v + uPrev) / 2) / ε ^ 2 := by
  rfl
@[simp] theorem imStepEnergy_self (ε h u : ℝ) : imStepEnergy ε h u u = energy ε u := by
  simp only [imStepEnergy_apply, energy_apply]; rw [show (u + u) / 2 = u by ring]; ring

/-- Predicate stating that $(u_n)_{n \in \mathbb{N}}$ solves global step-energy minimization. -/
def IsIMMinSol (ε h u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → IsMinOn (imStepEnergy ε h (u (n - 1))) Set.univ (u n)

theorem isIMMinSol_def (ε h u₀ : ℝ) (u : ℕ → ℝ) : IsIMMinSol ε h u₀ u ↔
    u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → IsMinOn (imStepEnergy ε h (u (n - 1))) Set.univ (u n) := by rfl
@[simp, grind =] theorem isIMMinSol_iff {u₀ : ℝ} {u : ℕ → ℝ} : IsIMMinSol ε h u₀ u ↔
    u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → IsMinOn (imStepEnergy ε h (u (n - 1))) Set.univ (u n) := by rfl
theorem isIMMinSol_iff_succ {u₀ : ℝ} {u : ℕ → ℝ} : IsIMMinSol ε h u₀ u ↔
    u 0 = u₀ ∧ ∀ n : ℕ, IsMinOn (imStepEnergy ε h (u n)) Set.univ (u (n + 1)) :=
  and_congr_right' ⟨fun h n ↦ h (n + 1) (Nat.succ_pos n),
    fun h n hn ↦ by cases n with | zero => omega | succ m => exact h m⟩

/-- For $\varepsilon, h > 0$, the derivative of `imStepEnergy ε h uPrev` is `imResidual / 2`. -/
theorem hasDerivAt_imStepEnergy (hε : 0 < ε) (hh : 0 < h) (uPrev v : ℝ) :
    HasDerivAt (imStepEnergy ε h uPrev) (imResidual ε h uPrev v / 2) v := by
  have hsub : HasDerivAt (fun w : ℝ ↦ w - uPrev) 1 v := (hasDerivAt_id' v).sub_const uPrev
  have h1 : HasDerivAt (fun w : ℝ ↦ (w - uPrev) ^ 2 / (4 * h))
      ((1 * (v - uPrev) + (v - uPrev) * 1) / (4 * h)) v := by
    simpa only [sq, Pi.mul_apply] using (hsub.mul hsub).div_const (4 * h)
  have hmid : HasDerivAt (fun w : ℝ ↦ (w + uPrev) / 2) (1 / 2) v := by
    simpa only [one_div] using ((hasDerivAt_id' v).add_const uPrev).div_const 2
  have h2 := ((hasDerivAt_potential ((v + uPrev) / 2)).comp v hmid).div_const (ε ^ 2)
  change HasDerivAt (fun w ↦ (w - uPrev) ^ 2 / (4 * h) + potential ((w + uPrev) / 2) / ε ^ 2) _ v
  refine (h1.add h2).congr_deriv ?_
  rw [imResidual_apply]; have hε0 : ε ≠ 0 := hε.ne'; have hh0 : h ≠ 0 := hh.ne'; field_simp; ring

/-- Every global minimizer of `imStepEnergy ε h uPrev` on $\mathbb{R}$ solves `imResidual = 0`. -/
theorem imResidual_eq_zero_of_isMinOn {uPrev v : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (hmin : IsMinOn (imStepEnergy ε h uPrev) Set.univ v) : imResidual ε h uPrev v = 0 := by
  linarith [(hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero
    (hasDerivAt_imStepEnergy hε hh uPrev v)]

/-- Every trajectory of the variational scheme `IsIMMinSol` also solves `IsIMSol`. -/
theorem IsIMMinSol.isIMSol {u₀ : ℝ} (hε : 0 < ε) (hh : 0 < h) {u : ℕ → ℝ}
    (hu : IsIMMinSol ε h u₀ u) : IsIMSol ε h u₀ u :=
  ⟨hu.1, fun n hn ↦ imResidual_eq_zero_of_isMinOn hε hh (hu.2 n hn)⟩

/-- Converse refutation for $h > 2\varepsilon^2$: $v = 0$ solves `imResidual ε h 0 0 = 0` yet is
not a global minimizer of `imStepEnergy ε h 0`. -/
theorem im_not_isMinOn_zero_of_gt (hε : 0 < ε) (hh : 2 * ε ^ 2 < h) :
    imResidual ε h 0 0 = 0 ∧ ¬ IsMinOn (imStepEnergy ε h 0) Set.univ 0 := by
  have hh_pos : 0 < h := lt_trans (by positivity) hh
  refine ⟨by simp, fun hmin ↦ ?_⟩
  set δ := h - 2 * ε ^ 2; set v := δ / h
  have hv_pos : 0 < v := div_pos (sub_pos.mpr hh) hh_pos
  have hv_lt_one : v < 1 := (div_lt_one hh_pos).mpr (by dsimp only [δ]; linarith [sq_pos_of_pos hε])
  have hv_sq_lt : h * v ^ 2 < δ := by
    linarith [mul_lt_mul_of_pos_left (show v ^ 2 < v by nlinarith) hh_pos,
      mul_div_cancel₀ δ hh_pos.ne']
  have hid : 64 * h * ε ^ 2 * (imStepEnergy ε h 0 v - imStepEnergy ε h 0 0) =
      v ^ 2 * (h * v ^ 2 - 8 * δ) := by
    simp only [imStepEnergy_apply, potential_apply, δ]
    have hh0 : h ≠ 0 := hh_pos.ne'; have hε0 : ε ≠ 0 := hε.ne'; field_simp; ring
  have hneg : 64 * h * ε ^ 2 * (imStepEnergy ε h 0 v - imStepEnergy ε h 0 0) < 0 := by
    rw [hid]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hv_pos) (by linarith [sub_pos.mpr hh])
  have hle : imStepEnergy ε h 0 0 ≤ imStepEnergy ε h 0 v := hmin (Set.mem_univ v)
  linarith [mul_nonneg (by positivity : 0 ≤ 64 * h * ε ^ 2) (sub_nonneg.mpr hle)]

/-- For $h > 2\varepsilon^2$, the zero trajectory solves `IsIMSol` but not `IsIMMinSol`. -/
theorem exists_isIMSol_not_isIMMinSol_of_gt (hε : 0 < ε) (hh : 2 * ε ^ 2 < h) :
    IsIMSol ε h 0 (fun _ ↦ 0) ∧ ¬ IsIMMinSol ε h 0 (fun _ ↦ 0) :=
  ⟨⟨rfl, fun _ _ ↦ (im_not_isMinOn_zero_of_gt hε hh).1⟩,
    fun hmin ↦ (im_not_isMinOn_zero_of_gt hε hh).2 (hmin.2 1 le_rfl)⟩

/-! ### 2. Unique solvability and IM $\leftrightarrow$ IM-min equivalence -/

private lemma im_evalCubic_eq (y v : ℝ) (hε : ε ≠ 0) (hh : h ≠ 0) :
    Polynomial.evalCubic (h / (8 * ε ^ 2)) (3 * h * y / (8 * ε ^ 2))
      (1 - h / (2 * ε ^ 2) + 3 * h * y ^ 2 / (8 * ε ^ 2))
      (h * y ^ 3 / (8 * ε ^ 2) - (1 + h / (2 * ε ^ 2)) * y) v = h * imResidual ε h y v := by
  rw [Polynomial.evalCubic_apply, imResidual_apply, reaction_apply]; field_simp; ring

private lemma im_cubic_pos (hε : 0 < ε) (hh : 0 < h) : 0 < h / (8 * ε ^ 2) :=
  div_pos hh (by positivity)

private lemma im_cubic_disc (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (y : ℝ) :
    (3 * h * y / (8 * ε ^ 2)) ^ 2 ≤
      3 * (h / (8 * ε ^ 2)) * (1 - h / (2 * ε ^ 2) + 3 * h * y ^ 2 / (8 * ε ^ 2)) := by
  have hid :
      3 * (h / (8 * ε ^ 2)) * (1 - h / (2 * ε ^ 2) + 3 * h * y ^ 2 / (8 * ε ^ 2)) -
        (3 * h * y / (8 * ε ^ 2)) ^ 2 = 3 * h * (2 * ε ^ 2 - h) / (16 * ε ^ 4) := by
    have hε0 : ε ≠ 0 := hε.ne'; field_simp; ring
  linarith [div_nonneg (mul_nonneg (by positivity : 0 ≤ 3 * h) (sub_nonneg.mpr hh_le))
    (by positivity : 0 ≤ 16 * ε ^ 4)]

/-- Unique one-step solver for the implicit midpoint scheme when $0 < h \le 2\varepsilon^2$. -/
noncomputable def imStep (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (uPrev : ℝ) : ℝ :=
  Polynomial.monotoneCubicRoot (im_cubic_pos hε hh_pos) (im_cubic_disc hε hh_pos hh_le uPrev)
    (h * uPrev ^ 3 / (8 * ε ^ 2) - (1 + h / (2 * ε ^ 2)) * uPrev)

@[simp, grind =] theorem imResidual_imStep (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2)
    (uPrev : ℝ) : imResidual ε h uPrev (imStep hε hh_pos hh_le uPrev) = 0 := by
  have hroot := Polynomial.evalCubic_monotoneCubicRoot (im_cubic_pos hε hh_pos)
    (im_cubic_disc hε hh_pos hh_le uPrev)
    (h * uPrev ^ 3 / (8 * ε ^ 2) - (1 + h / (2 * ε ^ 2)) * uPrev)
  rw [im_evalCubic_eq uPrev _ hε.ne' hh_pos.ne'] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left hh_pos.ne'

theorem imStep_eq_iff (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) {uPrev v : ℝ} :
    imStep hε hh_pos hh_le uPrev = v ↔ imResidual ε h uPrev v = 0 := by
  unfold imStep
  rw [Polynomial.monotoneCubicRoot_eq_iff, im_evalCubic_eq uPrev v hε.ne' hh_pos.ne',
    mul_eq_zero_iff_left hh_pos.ne']

theorem eq_imStep_iff (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) {uPrev v : ℝ} :
    v = imStep hε hh_pos hh_le uPrev ↔ imResidual ε h uPrev v = 0 := by rw [eq_comm, imStep_eq_iff]

/-- Unique solvability of each implicit midpoint step for $0 < h \le 2\varepsilon^2$. -/
theorem existsUnique_imResidual_eq_zero (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2)
    (uPrev : ℝ) : ∃! v : ℝ, imResidual ε h uPrev v = 0 :=
  ⟨imStep hε hh_pos hh_le uPrev, imResidual_imStep hε hh_pos hh_le uPrev,
    fun _ hv ↦ (eq_imStep_iff hε hh_pos hh_le).mpr hv⟩

theorem le_imStep_iff (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) {uPrev v : ℝ} :
    v ≤ imStep hε hh_pos hh_le uPrev ↔ imResidual ε h uPrev v ≤ 0 := by
  unfold imStep
  rw [Polynomial.le_monotoneCubicRoot_iff, im_evalCubic_eq uPrev v hε.ne' hh_pos.ne']
  exact ⟨fun h1 ↦ nonpos_of_mul_nonpos_right h1 hh_pos, mul_nonpos_of_nonneg_of_nonpos hh_pos.le⟩

theorem imStep_le_iff (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) {uPrev v : ℝ} :
    imStep hε hh_pos hh_le uPrev ≤ v ↔ 0 ≤ imResidual ε h uPrev v := by
  unfold imStep
  rw [Polynomial.monotoneCubicRoot_le_iff, im_evalCubic_eq uPrev v hε.ne' hh_pos.ne',
    mul_nonneg_iff_of_pos_left hh_pos]

theorem imStep_lt_iff (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) {uPrev v : ℝ} :
    imStep hε hh_pos hh_le uPrev < v ↔ 0 < imResidual ε h uPrev v := by
  unfold imStep
  rw [Polynomial.monotoneCubicRoot_lt_iff, im_evalCubic_eq uPrev v hε.ne' hh_pos.ne',
    mul_pos_iff_of_pos_left hh_pos]

@[simp] theorem imStep_neg (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (uPrev : ℝ) :
    imStep hε hh_pos hh_le (-uPrev) = -imStep hε hh_pos hh_le uPrev := by
  rw [imStep_eq_iff, imResidual_neg, imResidual_imStep, neg_zero]

/-- Discrete implicit midpoint trajectory generated iteratively by `imStep`. -/
noncomputable def imSeq (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (u₀ : ℝ) (n : ℕ) :
    ℝ := Nat.rec u₀ (fun _ prev ↦ imStep hε hh_pos hh_le prev) n

theorem imSeq_def (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (u₀ : ℝ) :
    imSeq hε hh_pos hh_le u₀ = fun n ↦ Nat.rec u₀ (fun _ prev ↦ imStep hε hh_pos hh_le prev) n :=
  by rfl
@[simp] theorem imSeq_zero (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (u₀ : ℝ) :
    imSeq hε hh_pos hh_le u₀ 0 = u₀ := by rfl
@[simp] theorem imSeq_succ (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (u₀ : ℝ) (n : ℕ) :
    imSeq hε hh_pos hh_le u₀ (n + 1) = imStep hε hh_pos hh_le (imSeq hε hh_pos hh_le u₀ n) := by
  rfl
@[simp] theorem imSeq_neg (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (u₀ : ℝ) (n : ℕ) :
    imSeq hε hh_pos hh_le (-u₀) n = -imSeq hε hh_pos hh_le u₀ n := by
  induction n with | zero => rfl | succ _ ih => simp only [imSeq_succ, ih, imStep_neg]

theorem isIMSol_imSeq (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (u₀ : ℝ) :
    IsIMSol ε h u₀ (imSeq hε hh_pos hh_le u₀) :=
  isIMSol_iff_succ.mpr ⟨rfl, fun _ ↦ imResidual_imStep hε hh_pos hh_le _⟩

/-- For $0 < h \le 2\varepsilon^2$, a sequence solves `IsIMSol` if and only if it equals `imSeq`. -/
theorem isIMSol_iff_eq_imSeq (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2)
    {u₀ : ℝ} {u : ℕ → ℝ} : IsIMSol ε h u₀ u ↔ u = imSeq hε hh_pos hh_le u₀ := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ isIMSol_imSeq hε hh_pos hh_le u₀⟩
  rw [isIMSol_iff_succ] at hu; ext n
  induction n with
  | zero => exact hu.1
  | succ n ih => rw [imSeq_succ, ← ih, eq_imStep_iff]; exact hu.2 n

/-- Unique solvability of the full implicit midpoint trajectory for $0 < h \le 2\varepsilon^2$. -/
theorem existsUnique_isIMSol (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) (u₀ : ℝ) :
    ∃! u : ℕ → ℝ, IsIMSol ε h u₀ u :=
  ⟨imSeq hε hh_pos hh_le u₀, isIMSol_imSeq hε hh_pos hh_le u₀,
    fun _ hu ↦ (isIMSol_iff_eq_imSeq hε hh_pos hh_le).mp hu⟩

/-- Variational equivalence for $0 < h \le 2\varepsilon^2$: $v$ globally minimizes
`imStepEnergy ε h y` on $\mathbb{R}$ if and only if `imResidual ε h y v = 0`. -/
theorem isMinOn_imStepEnergy_iff (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2)
    (y v : ℝ) : IsMinOn (imStepEnergy ε h y) Set.univ v ↔ imResidual ε h y v = 0 := by
  refine ⟨imResidual_eq_zero_of_isMinOn hε hh_pos, fun hres w _ ↦ ?_⟩
  set m := (w + y) / 2; set m₀ := (v + y) / 2
  have hid :
      4 * h * ε ^ 2 * (imStepEnergy ε h y w - imStepEnergy ε h y v) -
        4 * h * ε ^ 2 * (m - m₀) * imResidual ε h y v =
      (m - m₀) ^ 2 * (2 * (2 * ε ^ 2 - h) + h * ((m + m₀) ^ 2 + 2 * m₀ ^ 2)) := by
    simp only [imStepEnergy_apply, potential_apply, imResidual_apply, reaction_apply, m, m₀]
    have hh0 : h ≠ 0 := hh_pos.ne'; have hε0 : ε ≠ 0 := hε.ne'; field_simp; ring
  rw [hres, mul_zero, sub_zero] at hid
  have hnonneg : 0 ≤ 4 * h * ε ^ 2 * (imStepEnergy ε h y w - imStepEnergy ε h y v) := by
    rw [hid]
    exact mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hh_le)) (by positivity))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (by positivity))

/-- Equivalence of `IsIMSol` and `IsIMMinSol` whenever $\varepsilon > 0$ and
$0 < h \le 2\varepsilon^2$. -/
theorem isIMMinSol_iff_isIMSol (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2)
    (u₀ : ℝ) (u : ℕ → ℝ) : IsIMMinSol ε h u₀ u ↔ IsIMSol ε h u₀ u := by
  simp only [isIMMinSol_iff_succ, isIMSol_iff_succ, isMinOn_imStepEnergy_iff hε hh_pos hh_le]

/-! ### 3. Wrong steady-state convergence, threshold $h^*$, monotonicity, and energy stability -/

/-- For every $\varepsilon, h > 0$, there exists $u_0$ with $|u_0| > 1$ from which an implicit
midpoint trajectory converges to the wrong steady state $-1 \ne \mathrm{sign}(u_0)$. -/
theorem exists_wrongSteadyState_isIMSol (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, ∃ u : ℕ → ℝ, 1 < |u₀| ∧ IsIMSol ε h u₀ u ∧ ConvergesToWrongSteadyState u₀ u := by
  set r := 1 + 8 * ε ^ 2 / h
  have hr_pos : 0 < r := lt_trans zero_lt_one (lt_add_of_pos_right 1 (div_pos (by positivity) hh))
  set u₀ := 2 + Real.sqrt r
  have hu₀_gt : 1 < u₀ := by dsimp only [u₀]; linarith [Real.sqrt_pos.mpr hr_pos]
  have hfac : ((1 + Real.sqrt r) / 2) ^ 3 - (1 + Real.sqrt r) / 2 =
      ((3 + Real.sqrt r) / 8) * (Real.sqrt r ^ 2 - 1) := by ring
  have hstep0 : imResidual ε h u₀ (-1) = 0 := by
    rw [imResidual_apply, reaction_apply]; dsimp only [u₀]
    rw [show (-1 + (2 + Real.sqrt r)) / 2 = (1 + Real.sqrt r) / 2 by ring, hfac,
      Real.sq_sqrt hr_pos.le]
    dsimp only [r]; have hh0 : h ≠ 0 := hh.ne'; have hε0 : ε ≠ 0 := hε.ne'; field_simp; ring
  set u : ℕ → ℝ := fun n ↦ if n = 0 then u₀ else -1
  refine ⟨u₀, u, hu₀_gt.trans_le (le_abs_self u₀), isIMSol_iff_succ.mpr ⟨rfl, fun n ↦ ?_⟩, ?_⟩
  · rcases n with _ | m
    · simpa only [u, ↓reduceIte, Nat.succ_ne_zero] using hstep0
    · simp only [u, Nat.succ_ne_zero, ↓reduceIte, imResidual_self, reaction_neg_one, zero_div]
  · refine convergesToWrongSteadyState_of_forall_pos_eq_neg_one (zero_lt_one.trans hu₀_gt)
      fun n hn ↦ ?_
    have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn; simp only [u, hne, ↓reduceIte]

/-- For $\varepsilon > 0$ and $0 < h \le 2\varepsilon^2$, there exists $u_0$ with $|u_0| > 1$ such
that `imSeq` converges to the wrong steady state. -/
theorem exists_wrongSteadyState_imSeq (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2) :
    ∃ u₀ : ℝ, 1 < |u₀| ∧ ConvergesToWrongSteadyState u₀ (imSeq hε hh_pos hh_le u₀) := by
  obtain ⟨u₀, u, habs, hsol, hwrong⟩ := exists_wrongSteadyState_isIMSol hε hh_pos
  exact ⟨u₀, habs, (isIMSol_iff_eq_imSeq hε hh_pos hh_le).mp hsol ▸ hwrong⟩

/-- Critical time-step threshold $h^*(u_0, \varepsilon)$ for the implicit midpoint scheme. -/
noncomputable def imThreshold (ε u₀ : ℝ) : ℝ :=
  if 1 < |u₀| then 8 * ε ^ 2 / (u₀ ^ 2 + 4 * |u₀| + 3) else ε ^ 2

theorem imThreshold_def (ε u₀ : ℝ) :
    imThreshold ε u₀ = if 1 < |u₀| then 8 * ε ^ 2 / (u₀ ^ 2 + 4 * |u₀| + 3) else ε ^ 2 := by rfl
theorem imThreshold_of_one_lt_abs (ε : ℝ) {u₀ : ℝ} (hu₀ : 1 < |u₀|) :
    imThreshold ε u₀ = 8 * ε ^ 2 / (u₀ ^ 2 + 4 * |u₀| + 3) := by rw [imThreshold_def]; simp [hu₀]
theorem imThreshold_of_abs_le_one (ε : ℝ) {u₀ : ℝ} (hu₀ : |u₀| ≤ 1) :
    imThreshold ε u₀ = ε ^ 2 := by rw [imThreshold_def]; simp [not_lt.mpr hu₀]
@[simp] theorem imThreshold_neg (ε u₀ : ℝ) : imThreshold ε (-u₀) = imThreshold ε u₀ := by
  simp only [imThreshold_def, abs_neg, neg_sq]

/-- Strict positivity $h^*(u_0, \varepsilon) > 0$ for $\varepsilon > 0$. -/
theorem imThreshold_pos (hε : 0 < ε) (u₀ : ℝ) : 0 < imThreshold ε u₀ := by
  rw [imThreshold_def]; split_ifs; · exact div_pos (by positivity) (by positivity)
  exact sq_pos_of_pos hε

/-- Uniform bound $h^*(u_0, \varepsilon) < 2\varepsilon^2$ for $\varepsilon > 0$. -/
theorem imThreshold_lt_two_mul_sq (hε : 0 < ε) (u₀ : ℝ) : imThreshold ε u₀ < 2 * ε ^ 2 := by
  have hle : imThreshold ε u₀ ≤ ε ^ 2 := by
    rw [imThreshold_def]; split_ifs with h
    · have hsq : 1 < u₀ ^ 2 := by rw [← sq_abs]; nlinarith
      exact (div_le_iff₀ (by linarith [abs_nonneg u₀])).mpr (by nlinarith [sq_nonneg ε])
    · exact le_rfl
  linarith [sq_pos_of_pos hε]

/-- Across $u_0 \in \mathbb{R}$, the threshold `imThreshold ε` has infimum $0$. -/
theorem sInf_range_imThreshold (hε : 0 < ε) :
    BddBelow (Set.range (imThreshold ε)) ∧ sInf (Set.range (imThreshold ε)) = 0 := by
  refine sInf_range_eq_zero_of_pos_of_tendsto (imThreshold_pos hε) ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun u₀ ↦ (imThreshold_pos hε u₀).le) ?_
    (tendsto_const_nhds.div_atTop (a := 2 * ε ^ 2) Filter.tendsto_id)
  refine Filter.eventually_atTop.mpr ⟨2, fun u₀ hu₀ ↦ ?_⟩
  have habs : 1 < |u₀| := lt_of_lt_of_le (by norm_num) (hu₀.trans (le_abs_self u₀))
  rw [imThreshold_of_one_lt_abs ε habs, abs_of_pos (by linarith)]; dsimp only [id_eq]
  exact (div_le_div_iff₀ (by positivity) (by linarith)).mpr (by nlinarith [sq_nonneg ε])

/-- Equilibrium preservation: for $u_0 \in \{0, 1, -1\}$ and $0 < h \le 2\varepsilon^2$, `imSeq`
equals $\mathrm{sign}(u_0)$ at every step. -/
theorem imSeq_eq_sign_of_mem (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2)
    {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (n : ℕ) :
    imSeq hε hh_pos hh_le u₀ n = Real.sign u₀ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₀
  have hstep : imStep hε hh_pos hh_le u₀ = u₀ := by
    rw [imStep_eq_iff, imResidual_self]; rcases hu₀ with rfl | rfl | rfl <;> simp
  have hall : imSeq hε hh_pos hh_le u₀ n = u₀ := by
    induction n with | zero => rfl | succ _ ih => rw [imSeq_succ, ih, hstep]
  rw [hall]; rcases hu₀ with rfl | rfl | rfl
  · simp
  · simp
  · rw [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]

private lemma imResidual_at_one (hε : 0 < ε) (hh : 0 < h) (u : ℝ) :
    imResidual ε h u 1 = (u - 1) * (h * (u ^ 2 + 4 * u + 3) - 8 * ε ^ 2) / (8 * h * ε ^ 2) := by
  rw [imResidual_apply, reaction_apply]
  have hh0 : h ≠ 0 := hh.ne'; have hε0 : ε ≠ 0 := hε.ne'; field_simp; ring

private lemma potential_mid_sub_nonneg {x y : ℝ}
    (h : (1 ≤ x ∧ x ≤ y) ∨ (0 ≤ y ∧ y ≤ x ∧ x ≤ 1)) :
    0 ≤ potential ((x + y) / 2) - potential x := by
  by_cases hxy_eq : x = y
  · rw [hxy_eq, show (y + y) / 2 = y by ring, sub_self]
  · set m := (x + y) / 2
    have hlt : min m x < max m x :=
      min_lt_max.mpr (by dsimp only [m]; intro hm; exact hxy_eq (by linarith))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope potential reaction hlt
      (fun z _ ↦ (hasDerivAt_potential z).continuousAt.continuousWithinAt)
      (fun z _ ↦ hasDerivAt_potential z)
    rcases h with ⟨hx1, hxy⟩ | ⟨hy0, hyx, hx1⟩
    · have hxm : x < m := by dsimp only [m]; linarith [lt_of_le_of_ne hxy hxy_eq]
      rw [min_eq_right hxm.le, max_eq_left hxm.le] at hξ hslope
      rw [((eq_div_iff (sub_pos.mpr hxm).ne').mp hslope).symm]
      exact mul_nonneg (reaction_pos_of_one_lt (hx1.trans_lt hξ.1)).le (sub_pos.mpr hxm).le
    · have hmx : m < x := by dsimp only [m]; linarith [lt_of_le_of_ne hyx (Ne.symm hxy_eq)]
      rw [min_eq_left hmx.le, max_eq_right hmx.le] at hξ hslope
      have hdiff : potential m - potential x = (-reaction ξ) * (x - m) := by
        linarith [(eq_div_iff (sub_pos.mpr hmx).ne').mp hslope]
      have hξ_mem : ξ ∈ Set.Ioo 0 1 := ⟨by dsimp only [m] at hξ; linarith [hξ.1], hξ.2.trans_le hx1⟩
      rw [hdiff]; exact mul_nonneg (neg_pos.mpr (reaction_neg_of_mem_Ioo hξ_mem)).le (by linarith)

private lemma energy_imStep_le_of_mid {y : ℝ} (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2)
    (hpot : 0 ≤ potential ((imStep hε hh_pos hh_le y + y) / 2) -
      potential (imStep hε hh_pos hh_le y)) : energy ε (imStep hε hh_pos hh_le y) ≤ energy ε y := by
  set x := imStep hε hh_pos hh_le y
  have hmin : IsMinOn (imStepEnergy ε h y) Set.univ x :=
    (isMinOn_imStepEnergy_iff hε hh_pos hh_le y x).mpr (imResidual_imStep hε hh_pos hh_le y)
  have hraw : imStepEnergy ε h y x ≤ imStepEnergy ε h y y := hmin (Set.mem_univ y)
  rw [imStepEnergy_self] at hraw
  have hdecomp : energy ε y - energy ε x = (energy ε y - imStepEnergy ε h y x) +
      ((x - y) ^ 2 / (4 * h) + (potential ((x + y) / 2) - potential x) / ε ^ 2) := by
    simp only [imStepEnergy_apply, energy_apply]; ring
  linarith [sub_nonneg.mpr hraw, div_nonneg (sq_nonneg (x - y)) (by positivity : 0 ≤ 4 * h),
    div_nonneg hpot (sq_nonneg ε)]

private lemma im_pos_trajectory {w : ℝ} (hε : 0 < ε) (hw : 1 < w ∨ w ∈ Set.Ioo 0 1)
    (hh_pos : 0 < h) (hh_thr : h ≤ imThreshold ε w) (hh_le : h ≤ 2 * ε ^ 2) :
    ConvergesMonotonicallyToSteadyState w (imSeq hε hh_pos hh_le w) ∧
      IsEnergyStable ε (imSeq hε hh_pos hh_le w) := by
  have hfix : ∀ L : ℝ, 0 < L → imResidual ε h L L = 0 → L = 1 := fun L hL h0 ↦
    eq_one_of_reaction_eq_zero_of_pos hL
      ((div_eq_zero_iff.mp (imResidual_self ε h L ▸ h0)).resolve_right (sq_pos_of_pos hε).ne')
  rcases hw with hgt | hIoo
  · rw [imThreshold_of_one_lt_abs ε (hgt.trans_le (le_abs_self w)),
      abs_of_pos (zero_lt_one.trans hgt)] at hh_thr
    have hmul_le : h * (w ^ 2 + 4 * w + 3) ≤ 8 * ε ^ 2 := (le_div_iff₀ (by positivity)).mp hh_thr
    have hstep : ∀ u ∈ Set.Icc 1 w,
        1 ≤ imStep hε hh_pos hh_le u ∧ imStep hε hh_pos hh_le u ≤ u := fun u ⟨hu1, hu0⟩ ↦ by
      refine ⟨(le_imStep_iff hε hh_pos hh_le).mpr ?_, (imStep_le_iff hε hh_pos hh_le).mpr ?_⟩
      · rw [imResidual_at_one hε hh_pos u]
        have hquad : u ^ 2 + 4 * u + 3 ≤ w ^ 2 + 4 * w + 3 := by nlinarith
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu1)
          (by nlinarith [mul_le_mul_of_nonneg_left hquad hh_pos.le])) (by positivity)
      · rw [imResidual_self]; exact div_nonneg (reaction_nonneg_of_one_le hu1) (sq_nonneg ε)
    have hmem : ∀ n : ℕ, imSeq hε hh_pos hh_le w n ∈ Set.Icc 1 w := fun n ↦ by
      induction n with
      | zero => exact ⟨hgt.le, le_rfl⟩
      | succ _ ih => exact ⟨(hstep _ ih).1, (hstep _ ih).2.trans ih.2⟩
    refine ⟨convergesMonotonicallyToSteadyState_of_antitone_ge_one hgt rfl (fun n ↦ (hmem n).1)
      (fun n ↦ (hstep _ (hmem n)).2) (continuous_imResidual ε h)
      (fun _ ↦ imResidual_imStep hε hh_pos hh_le _) (fun L hL ↦ hfix L (zero_lt_one.trans_le hL.1)),
      isEnergyStable_iff_forall_le.mpr fun n ↦ energy_imStep_le_of_mid hε hh_pos hh_le
        (potential_mid_sub_nonneg (Or.inl ⟨(hmem (n + 1)).1, (hstep _ (hmem n)).2⟩))⟩
  · rw [imThreshold_of_abs_le_one ε (by rw [abs_of_pos hIoo.1]; exact hIoo.2.le)] at hh_thr
    have hstep : ∀ u ∈ Set.Icc w 1,
        u ≤ imStep hε hh_pos hh_le u ∧ imStep hε hh_pos hh_le u ≤ 1 := fun u ⟨hu0, hu1⟩ ↦ by
      refine ⟨(le_imStep_iff hε hh_pos hh_le).mpr ?_, (imStep_le_iff hε hh_pos hh_le).mpr ?_⟩
      · rw [imResidual_self]
        exact div_nonpos_of_nonpos_of_nonneg
          (reaction_nonpos_of_mem_Icc ⟨(hIoo.1.trans_le hu0).le, hu1⟩) (sq_nonneg ε)
      · rw [imResidual_at_one hε hh_pos u]
        have hquad : u ^ 2 + 4 * u + 3 ≤ 8 := by nlinarith [hIoo.1]
        exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by nlinarith [mul_le_mul_of_nonneg_left hquad hh_pos.le])) (by positivity)
    have hmem : ∀ n : ℕ, imSeq hε hh_pos hh_le w n ∈ Set.Icc w 1 := fun n ↦ by
      induction n with
      | zero => exact ⟨le_rfl, hIoo.2.le⟩
      | succ _ ih => exact ⟨ih.1.trans (hstep _ ih).1, (hstep _ ih).2⟩
    refine ⟨convergesMonotonicallyToSteadyState_of_monotone_le_one hIoo rfl (fun n ↦ (hmem n).2)
      (fun n ↦ (hstep _ (hmem n)).1) (continuous_imResidual ε h)
      (fun _ ↦ imResidual_imStep hε hh_pos hh_le _) (fun L hL ↦ hfix L (hIoo.1.trans_le hL.1)),
      isEnergyStable_iff_forall_le.mpr fun n ↦ energy_imStep_le_of_mid hε hh_pos hh_le
        (potential_mid_sub_nonneg
          (Or.inr ⟨hIoo.1.le.trans (hmem n).1, (hstep _ (hmem n)).1, (hmem (n + 1)).2⟩))⟩

private lemma im_props_of_notMem {u₀ : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ))
    (hh : h ∈ Set.Ioc 0 (imThreshold ε u₀)) :
    let hh_le := hh.2.trans (imThreshold_lt_two_mul_sq hε u₀).le
    ConvergesMonotonicallyToSteadyState u₀ (imSeq hε hh.1 hh_le u₀) ∧
      IsEnergyStable ε (imSeq hε hh.1 hh_le u₀) := by
  intro hh_le
  rcases trichotomy_of_notMem_equilibria hu₀ with hp | hn
  · exact im_pos_trajectory hε hp hh.1 hh.2 hh_le
  · obtain ⟨hconv, hst⟩ := im_pos_trajectory hε hn hh.1 (by rw [imThreshold_neg]; exact hh.2) hh_le
    have hseq : (fun n ↦ -imSeq hε hh.1 hh_le (-u₀) n) = imSeq hε hh.1 hh_le u₀ := by
      ext n; rw [imSeq_neg, neg_neg]
    exact ⟨by simpa only [neg_neg, hseq] using hconv.neg, by simpa only [hseq] using hst.neg⟩

/-- Relational equilibrium preservation: for $u_0 \in \{0, 1, -1\}$ and $0 < h \le 2\varepsilon^2$,
every solution `IsIMSol ε h u₀ u` satisfies $u_n = \mathrm{sign}(u_0)$ for all
$n \in \mathbb{N}$. -/
theorem isIMSol_eq_sign_of_mem (hε : 0 < ε) (hh_pos : 0 < h) (hh_le : h ≤ 2 * ε ^ 2)
    {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) {u : ℕ → ℝ} (hu : IsIMSol ε h u₀ u)
    (n : ℕ) : u n = Real.sign u₀ := by
  rw [(isIMSol_iff_eq_imSeq hε hh_pos hh_le).mp hu, imSeq_eq_sign_of_mem hε hh_pos hh_le hu₀ n]

/-- Monotone steady-state convergence of the implicit midpoint scheme: for every
$u_0 \notin \{0, 1, -1\}$ and $h \in (0, h^*(u_0, \varepsilon)]$, `imSeq` converges monotonically
to $\mathrm{sign}(u_0)$. -/
theorem im_convergesMonotonically_of_notMem {u₀ : ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (imThreshold ε u₀)) :
    ConvergesMonotonicallyToSteadyState u₀
      (imSeq hε hh.1 (hh.2.trans (imThreshold_lt_two_mul_sq hε u₀).le) u₀) :=
  (im_props_of_notMem hε hu₀ hh).1

/-- Relational monotone steady-state convergence of the implicit midpoint scheme: for every
$u_0 \notin \{0, 1, -1\}$ and $h \in (0, h^*(u_0, \varepsilon)]$, every solution `IsIMSol ε h u₀ u`
converges monotonically to $\mathrm{sign}(u_0)$. -/
theorem isIMSol_convergesMonotonically_of_notMem {u₀ : ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (imThreshold ε u₀))
    {u : ℕ → ℝ} (hu : IsIMSol ε h u₀ u) :
    ConvergesMonotonicallyToSteadyState u₀ u := by
  have hh_le := hh.2.trans (imThreshold_lt_two_mul_sq hε u₀).le
  exact (isIMSol_iff_eq_imSeq hε hh.1 hh_le).mp hu ▸ im_convergesMonotonically_of_notMem hε hu₀ hh

/-- Sharpness of `imThreshold` for $|u_0| > 1$: for $h \in (h^*(u_0, \varepsilon), 2\varepsilon^2]$,
the first step overshoots $\mathrm{sign}(u_0)$ and monotone steady-state convergence fails. -/
theorem im_not_convergesMonotonically_of_gt_threshold {u₀ : ℝ} (hε : 0 < ε) (hu₀ : 1 < |u₀|)
    (hh_gt : imThreshold ε u₀ < h) (hh_le : h ≤ 2 * ε ^ 2) :
    Real.sign u₀ * imSeq hε ((imThreshold_pos hε u₀).trans hh_gt) hh_le u₀ 1 < 1 ∧
      ¬ ConvergesMonotonicallyToSteadyState u₀
        (imSeq hε ((imThreshold_pos hε u₀).trans hh_gt) hh_le u₀) := by
  set hh_pos := (imThreshold_pos hε u₀).trans hh_gt
  have hover_pos : ∀ {w : ℝ} (hw : 1 < w), imThreshold ε w < h →
      imStep hε hh_pos hh_le w < 1 := fun {w} hw hgt ↦ by
    rw [imThreshold_of_one_lt_abs ε (hw.trans_le (le_abs_self w)),
      abs_of_pos (zero_lt_one.trans hw)] at hgt
    rw [imStep_lt_iff, imResidual_at_one hε hh_pos w]
    exact div_pos (mul_pos (sub_pos.mpr hw)
      (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mp hgt))) (by positivity)
  have hu1 : Real.sign u₀ * imSeq hε hh_pos hh_le u₀ 1 < 1 := by
    rcases lt_or_gt_of_ne (show u₀ ≠ 0 by rintro rfl; norm_num at hu₀) with hneg | hpos
    · rw [abs_of_neg hneg] at hu₀
      have hlt := hover_pos hu₀ (by rw [imThreshold_neg]; exact hh_gt)
      rw [Real.sign_of_neg hneg, imSeq_succ, imSeq_zero]; rw [imStep_neg] at hlt; linarith
    · rw [abs_of_pos hpos] at hu₀
      rw [Real.sign_of_pos hpos, one_mul, imSeq_succ, imSeq_zero]; exact hover_pos hu₀ hh_gt
  exact ⟨hu1, not_convergesMonotonicallyToSteadyState_of_overshoot hu₀ rfl hu1⟩

/-- Original-energy stability of the implicit midpoint scheme: for every $\varepsilon > 0$,
$u_0 \in \mathbb{R}$, and $h \in (0, h^*(u_0, \varepsilon)]$, the trajectory `imSeq` satisfies
$E_\varepsilon(u_{n+1}) \le E_\varepsilon(u_n)$ for all $n \in \mathbb{N}$. -/
theorem im_isEnergyStable {u₀ : ℝ} (hε : 0 < ε) (hh : h ∈ Set.Ioc 0 (imThreshold ε u₀)) :
    IsEnergyStable ε
      (imSeq hε hh.1 (hh.2.trans (imThreshold_lt_two_mul_sq hε u₀).le) u₀) := by
  by_cases hmem_eq : u₀ ∈ ({0, 1, -1} : Set ℝ)
  · rw [isEnergyStable_iff_forall_le]; intro n
    have hh_le := hh.2.trans (imThreshold_lt_two_mul_sq hε u₀).le
    rw [imSeq_eq_sign_of_mem hε hh.1 hh_le hmem_eq (n + 1),
      imSeq_eq_sign_of_mem hε hh.1 hh_le hmem_eq n]
  · exact (im_props_of_notMem hε hmem_eq hh).2

/-- Relational form of original-energy stability: for $\varepsilon > 0$, $u_0 \in \mathbb{R}$, and
$h \in (0, h^*(u_0, \varepsilon)]$, every solution `IsIMSol ε h u₀ u` satisfies
`IsEnergyStable ε u`. -/
theorem isEnergyStable_of_isIMSol {u₀ : ℝ} (hε : 0 < ε)
    (hh : h ∈ Set.Ioc 0 (imThreshold ε u₀)) {u : ℕ → ℝ} (hu : IsIMSol ε h u₀ u) :
    IsEnergyStable ε u := by
  have hh_le := hh.2.trans (imThreshold_lt_two_mul_sq hε u₀).le
  exact (isIMSol_iff_eq_imSeq hε hh.1 hh_le).mp hu ▸ im_isEnergyStable hε hh

end Papers.arxiv_2411_06943
