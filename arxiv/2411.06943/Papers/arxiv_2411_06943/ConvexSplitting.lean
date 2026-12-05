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

import Mathlib.Topology.Order.IntermediateValue

/-!
# Convex Splitting Modified Crank--Nicolson Scheme: Solvability, Energy Law, and Thresholds

This module formalizes under standard Lean axioms the second-order convex splitting modified
Crank--Nicolson (CS-modCN) scheme for the scalar Allen--Cahn ODE from Section 3.4, together with
concrete benchmark evaluations from Sections 4 and 5 (Table 1), of Pansheng Li and Dongling Wang,
*Asymptotic Stability of Many Numerical Schemes for Phase-Field Modeling*, `arXiv:2411.06943v1`
(`V4.tex`).

## Main declarations

* `csModCNResidual`, `IsCSModCNSol`, `csModCNStep`, `csModCNSeq`,
  `existsUnique_csModCNResidual_eq_zero`, `existsUnique_isCSModCNSol`,
  `isCSModCNSol_iff_eq_csModCNSeq`.
* `energy_sub_energy_of_csModCNResidual_eq_zero`, `csModCN_isEnergyStable`,
  `isEnergyStable_of_isCSModCNSol`, `exists_wrongSteadyState_csModCNSeq`,
  `exists_wrongSteadyState_isCSModCNSol`.
* `csModCNThreshold`, `csModCNThreshold_pos`, `sInf_range_csModCNThreshold`,
  `csModCNSeq_eq_sign_of_mem`, `csModCN_convergesMonotonically_of_notMem`,
  `csModCN_not_convergesMonotonically_of_gt_threshold`.
* `csModCNThreshold_one_tenth_three`, `csModCNThreshold_one_tenth_seven_tenths`,
  `csModCN_benchmark_nonvacuity`.

## Source correspondence

* `V4.tex`, Section 3.4 (`V4.tex:629-673`), Section 4
  (`V4.tex:723-727`), and Section 5 Table 1 (`V4.tex:816-836`):
  `\label{eq:cs1}`, Lemma 3.9 `\label{lem1:cs}`, and Theorem 3.10 (`V4.tex:651-658`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_06943

variable {ε h : ℝ}

/-! ### 1. CS-modCN residual and solution predicate -/

/-- One-step residual of the convex splitting modified Crank--Nicolson (CS-modCN) scheme. -/
noncomputable def csModCNResidual (ε h uPrev uNext : ℝ) : ℝ :=
  (uNext - uPrev) / h + ((uNext + uPrev) / 2) * ((uNext ^ 2 + uPrev ^ 2) / 2) / ε ^ 2 -
    uPrev / ε ^ 2

theorem csModCNResidual_def : csModCNResidual = fun ε h uPrev uNext ↦
    (uNext - uPrev) / h + ((uNext + uPrev) / 2) * ((uNext ^ 2 + uPrev ^ 2) / 2) / ε ^ 2 -
      uPrev / ε ^ 2 := by rfl
@[simp low, grind =] theorem csModCNResidual_apply (ε h uPrev uNext : ℝ) :
    csModCNResidual ε h uPrev uNext =
      (uNext - uPrev) / h + ((uNext + uPrev) / 2) * ((uNext ^ 2 + uPrev ^ 2) / 2) / ε ^ 2 -
        uPrev / ε ^ 2 := by rfl

@[simp] theorem csModCNResidual_neg (ε h uPrev uNext : ℝ) :
    csModCNResidual ε h (-uPrev) (-uNext) = -csModCNResidual ε h uPrev uNext := by
  simp only [csModCNResidual_apply]; ring

@[simp] theorem csModCNResidual_self (ε h u : ℝ) :
    csModCNResidual ε h u u = reaction u / ε ^ 2 := by
  simp only [csModCNResidual_apply, reaction_apply]; ring

/-- Continuity of the two-variable CS-modCN residual. -/
theorem continuous_csModCNResidual (ε h : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ csModCNResidual ε h p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (p.2 - p.1) / h) :=
    (continuous_snd.sub continuous_fst).div_const h
  have h2 : Continuous (fun p : ℝ × ℝ ↦
      ((p.2 + p.1) / 2) * ((p.2 ^ 2 + p.1 ^ 2) / 2) / ε ^ 2) :=
    (((continuous_snd.add continuous_fst).div_const 2).mul
      (((continuous_snd.pow 2).add (continuous_fst.pow 2)).div_const 2)).div_const (ε ^ 2)
  exact (h1.add h2).sub (continuous_fst.div_const (ε ^ 2))

/-- Predicate stating that $(u_n)_{n \in \mathbb{N}}$ solves the CS-modCN scheme from $u_0$. -/
def IsCSModCNSol (ε h u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → csModCNResidual ε h (u (n - 1)) (u n) = 0

theorem isCSModCNSol_def (ε h u₀ : ℝ) (u : ℕ → ℝ) : IsCSModCNSol ε h u₀ u ↔
    u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → csModCNResidual ε h (u (n - 1)) (u n) = 0 := by rfl
@[simp, grind =] theorem isCSModCNSol_iff {u₀ : ℝ} {u : ℕ → ℝ} : IsCSModCNSol ε h u₀ u ↔
    u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → csModCNResidual ε h (u (n - 1)) (u n) = 0 := by rfl
theorem isCSModCNSol_iff_succ {u₀ : ℝ} {u : ℕ → ℝ} :
    IsCSModCNSol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, csModCNResidual ε h (u n) (u (n + 1)) = 0 :=
  and_congr_right' ⟨fun h n ↦ h (n + 1) (Nat.succ_pos n),
    fun h n hn ↦ by cases n with | zero => omega | succ m => exact h m⟩

/-! ### 2. Unconditional unique solvability, energy dissipation law, and wrong steady state -/

private lemma csModCN_evalCubic_eq (y v : ℝ) (hε : ε ≠ 0) (hh : h ≠ 0) :
    Polynomial.evalCubic (h / (4 * ε ^ 2)) (h * y / (4 * ε ^ 2))
      (1 + h * y ^ 2 / (4 * ε ^ 2)) (h * y ^ 3 / (4 * ε ^ 2) - (1 + h / ε ^ 2) * y) v =
      h * csModCNResidual ε h y v := by
  rw [Polynomial.evalCubic_apply, csModCNResidual_apply]; field_simp; ring

private lemma csModCN_cubic_pos (hε : 0 < ε) (hh : 0 < h) : 0 < h / (4 * ε ^ 2) :=
  div_pos hh (by positivity)

private lemma csModCN_cubic_disc (hε : 0 < ε) (hh : 0 < h) (y : ℝ) :
    (h * y / (4 * ε ^ 2)) ^ 2 ≤ 3 * (h / (4 * ε ^ 2)) * (1 + h * y ^ 2 / (4 * ε ^ 2)) := by
  have hid : 3 * (h / (4 * ε ^ 2)) * (1 + h * y ^ 2 / (4 * ε ^ 2)) -
      (h * y / (4 * ε ^ 2)) ^ 2 = 3 * h / (4 * ε ^ 2) + h ^ 2 * y ^ 2 / (8 * ε ^ 4) := by
    have hε0 : ε ≠ 0 := hε.ne'; field_simp; ring
  have hpos : 0 ≤ 3 * h / (4 * ε ^ 2) + h ^ 2 * y ^ 2 / (8 * ε ^ 4) := by positivity
  linarith

/-- Unconditionally unique one-step solver for the CS-modCN scheme for any $\varepsilon, h > 0$. -/
noncomputable def csModCNStep (hε : 0 < ε) (hh : 0 < h) (uPrev : ℝ) : ℝ :=
  Polynomial.monotoneCubicRoot (csModCN_cubic_pos hε hh) (csModCN_cubic_disc hε hh uPrev)
    (h * uPrev ^ 3 / (4 * ε ^ 2) - (1 + h / ε ^ 2) * uPrev)

@[simp, grind =] theorem csModCNResidual_csModCNStep (hε : 0 < ε) (hh : 0 < h) (uPrev : ℝ) :
    csModCNResidual ε h uPrev (csModCNStep hε hh uPrev) = 0 := by
  have hroot := Polynomial.evalCubic_monotoneCubicRoot (csModCN_cubic_pos hε hh)
    (csModCN_cubic_disc hε hh uPrev) (h * uPrev ^ 3 / (4 * ε ^ 2) - (1 + h / ε ^ 2) * uPrev)
  rw [csModCN_evalCubic_eq uPrev _ hε.ne' hh.ne'] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left hh.ne'

theorem csModCNStep_eq_iff (hε : 0 < ε) (hh : 0 < h) {uPrev v : ℝ} :
    csModCNStep hε hh uPrev = v ↔ csModCNResidual ε h uPrev v = 0 := by
  unfold csModCNStep
  rw [Polynomial.monotoneCubicRoot_eq_iff, csModCN_evalCubic_eq uPrev v hε.ne' hh.ne',
    mul_eq_zero_iff_left hh.ne']

theorem eq_csModCNStep_iff (hε : 0 < ε) (hh : 0 < h) {uPrev v : ℝ} :
    v = csModCNStep hε hh uPrev ↔ csModCNResidual ε h uPrev v = 0 := by
  rw [eq_comm, csModCNStep_eq_iff]

/-- Unconditional unique solvability of each CS-modCN step for all $\varepsilon, h > 0$. -/
theorem existsUnique_csModCNResidual_eq_zero (hε : 0 < ε) (hh : 0 < h) (uPrev : ℝ) :
    ∃! v : ℝ, csModCNResidual ε h uPrev v = 0 :=
  ⟨csModCNStep hε hh uPrev, csModCNResidual_csModCNStep hε hh uPrev,
    fun _ hv ↦ (eq_csModCNStep_iff hε hh).mpr hv⟩

theorem le_csModCNStep_iff (hε : 0 < ε) (hh : 0 < h) {uPrev v : ℝ} :
    v ≤ csModCNStep hε hh uPrev ↔ csModCNResidual ε h uPrev v ≤ 0 := by
  unfold csModCNStep
  rw [Polynomial.le_monotoneCubicRoot_iff, csModCN_evalCubic_eq uPrev v hε.ne' hh.ne']
  exact ⟨fun h1 ↦ nonpos_of_mul_nonpos_right h1 hh, mul_nonpos_of_nonneg_of_nonpos hh.le⟩

theorem csModCNStep_le_iff (hε : 0 < ε) (hh : 0 < h) {uPrev v : ℝ} :
    csModCNStep hε hh uPrev ≤ v ↔ 0 ≤ csModCNResidual ε h uPrev v := by
  unfold csModCNStep
  rw [Polynomial.monotoneCubicRoot_le_iff, csModCN_evalCubic_eq uPrev v hε.ne' hh.ne',
    mul_nonneg_iff_of_pos_left hh]

theorem lt_csModCNStep_iff (hε : 0 < ε) (hh : 0 < h) {uPrev v : ℝ} :
    v < csModCNStep hε hh uPrev ↔ csModCNResidual ε h uPrev v < 0 := by
  unfold csModCNStep
  rw [Polynomial.lt_monotoneCubicRoot_iff, csModCN_evalCubic_eq uPrev v hε.ne' hh.ne']
  exact ⟨fun h1 ↦ neg_of_mul_neg_right h1 hh.le, mul_neg_of_pos_of_neg hh⟩

theorem csModCNStep_lt_iff (hε : 0 < ε) (hh : 0 < h) {uPrev v : ℝ} :
    csModCNStep hε hh uPrev < v ↔ 0 < csModCNResidual ε h uPrev v := by
  unfold csModCNStep
  rw [Polynomial.monotoneCubicRoot_lt_iff, csModCN_evalCubic_eq uPrev v hε.ne' hh.ne',
    mul_pos_iff_of_pos_left hh]

@[simp] theorem csModCNStep_neg (hε : 0 < ε) (hh : 0 < h) (uPrev : ℝ) :
    csModCNStep hε hh (-uPrev) = -csModCNStep hε hh uPrev := by
  rw [csModCNStep_eq_iff, csModCNResidual_neg, csModCNResidual_csModCNStep, neg_zero]

/-- Discrete CS-modCN trajectory generated iteratively by `csModCNStep` for any $\varepsilon, h >
0$. -/
noncomputable def csModCNSeq (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) (n : ℕ) : ℝ :=
  Nat.rec u₀ (fun _ prev ↦ csModCNStep hε hh prev) n

theorem csModCNSeq_def (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) :
    csModCNSeq hε hh u₀ = fun n ↦ Nat.rec u₀ (fun _ prev ↦ csModCNStep hε hh prev) n := by rfl
@[simp] theorem csModCNSeq_zero (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) :
    csModCNSeq hε hh u₀ 0 = u₀ := by rfl
@[simp] theorem csModCNSeq_succ (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) (n : ℕ) :
    csModCNSeq hε hh u₀ (n + 1) = csModCNStep hε hh (csModCNSeq hε hh u₀ n) := by rfl
@[simp] theorem csModCNSeq_neg (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) (n : ℕ) :
    csModCNSeq hε hh (-u₀) n = -csModCNSeq hε hh u₀ n := by
  induction n with | zero => rfl | succ _ ih => simp only [csModCNSeq_succ, ih, csModCNStep_neg]

theorem isCSModCNSol_csModCNSeq (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) :
    IsCSModCNSol ε h u₀ (csModCNSeq hε hh u₀) :=
  isCSModCNSol_iff_succ.mpr ⟨rfl, fun _ ↦ csModCNResidual_csModCNStep hε hh _⟩

/-- For any $\varepsilon, h > 0$, a sequence solves `IsCSModCNSol` iff it equals `csModCNSeq`. -/
theorem isCSModCNSol_iff_eq_csModCNSeq (hε : 0 < ε) (hh : 0 < h) {u₀ : ℝ} {u : ℕ → ℝ} :
    IsCSModCNSol ε h u₀ u ↔ u = csModCNSeq hε hh u₀ := by
  refine ⟨fun hu ↦ ?_, fun h1 ↦ h1 ▸ isCSModCNSol_csModCNSeq hε hh u₀⟩
  rw [isCSModCNSol_iff_succ] at hu; ext n
  induction n with
  | zero => exact hu.1
  | succ n ih => rw [csModCNSeq_succ, ← ih, eq_csModCNStep_iff]; exact hu.2 n

/-- Unconditional unique solvability of the full CS-modCN trajectory for all $\varepsilon, h >
0$. -/
theorem existsUnique_isCSModCNSol (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) :
    ∃! u : ℕ → ℝ, IsCSModCNSol ε h u₀ u :=
  ⟨csModCNSeq hε hh u₀, isCSModCNSol_csModCNSeq hε hh u₀,
    fun _ hu ↦ (isCSModCNSol_iff_eq_csModCNSeq hε hh).mp hu⟩

/-- Exact one-step discrete energy dissipation identity for the CS-modCN scheme:
$E_\varepsilon(u_{\mathrm{next}}) - E_\varepsilon(u_{\mathrm{prev}}) =
-(h^{-1} + (2\varepsilon^2)^{-1})(u_{\mathrm{next}} - u_{\mathrm{prev}})^2$. -/
theorem energy_sub_energy_of_csModCNResidual_eq_zero (hε : 0 < ε) (hh : 0 < h) {uPrev uNext : ℝ}
    (hres : csModCNResidual ε h uPrev uNext = 0) :
    energy ε uNext - energy ε uPrev = -((1 / h + 1 / (2 * ε ^ 2)) * (uNext - uPrev) ^ 2) := by
  have hid : energy ε uNext - energy ε uPrev - (uNext - uPrev) * csModCNResidual ε h uPrev uNext =
      -((1 / h + 1 / (2 * ε ^ 2)) * (uNext - uPrev) ^ 2) := by
    simp only [energy_apply_explicit, csModCNResidual_apply]
    have hε0 : ε ≠ 0 := hε.ne'; have hh0 : h ≠ 0 := hh.ne'; field_simp; ring
  rw [hres, mul_zero, sub_zero] at hid; exact hid

/-- Unconditional original-energy stability of `csModCNSeq` for all $\varepsilon, h > 0$ and
$u_0 \in \mathbb{R}$. -/
theorem csModCN_isEnergyStable (hε : 0 < ε) (hh : 0 < h) (u₀ : ℝ) :
    IsEnergyStable ε (csModCNSeq hε hh u₀) := by
  rw [isEnergyStable_iff_forall_le]; intro n
  have hdiss := energy_sub_energy_of_csModCNResidual_eq_zero hε hh
    (csModCNResidual_csModCNStep hε hh (csModCNSeq hε hh u₀ n))
  have hnonneg : 0 ≤ (1 / h + 1 / (2 * ε ^ 2)) *
      (csModCNStep hε hh (csModCNSeq hε hh u₀ n) - csModCNSeq hε hh u₀ n) ^ 2 := by positivity
  rw [csModCNSeq_succ]; linarith

/-- Relational form of unconditional energy stability for every `IsCSModCNSol` trajectory. -/
theorem isEnergyStable_of_isCSModCNSol (hε : 0 < ε) (hh : 0 < h) {u₀ : ℝ} {u : ℕ → ℝ}
    (hu : IsCSModCNSol ε h u₀ u) : IsEnergyStable ε u :=
  (isCSModCNSol_iff_eq_csModCNSeq hε hh).mp hu ▸ csModCN_isEnergyStable hε hh u₀

/-- Despite unconditional unique solvability and energy stability, for every $\varepsilon, h > 0$
there exists $u_0$ with $|u_0| > 1$ such that `csModCNSeq` converges to the wrong steady state. -/
theorem exists_wrongSteadyState_csModCNSeq (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, 1 < |u₀| ∧ ConvergesToWrongSteadyState u₀ (csModCNSeq hε hh u₀) := by
  set g : ℝ → ℝ := fun u ↦ csModCNResidual ε h u (-1)
  have hg_cont : Continuous g :=
    (continuous_csModCNResidual ε h).comp (continuous_id.prodMk continuous_const)
  have hg1 : g 1 < 0 := by
    dsimp only [g]; rw [csModCNResidual_apply]
    have h1 : (-1 - (1 : ℝ)) / h + ((-1 + 1) / 2) * (((-1) ^ 2 + 1 ^ 2) / 2) / ε ^ 2 -
        1 / ε ^ 2 = -(2 / h + 1 / ε ^ 2) := by ring
    rw [h1]; exact neg_neg_of_pos (by positivity)
  set s := 8 * ε ^ 2 / h
  have hs_pos : 0 < s := div_pos (by positivity) hh
  set M := 5 + s
  have hgM : 0 ≤ g M := by
    have h4 : 4 * ε ^ 2 = h * s / 2 := by
      dsimp only [s]; have hh0 : h ≠ 0 := hh.ne'; field_simp; ring
    have hid : 4 * h * ε ^ 2 * g M = h * (s ^ 3 + 27 / 2 * s ^ 2 + 59 * s + 84) := by
      dsimp only [g, M]; rw [csModCNResidual_apply]
      have hh0 : h ≠ 0 := hh.ne'; have hε0 : ε ≠ 0 := hε.ne'
      calc 4 * h * ε ^ 2 * ((-1 - (5 + s)) / h +
            ((-1 + (5 + s)) / 2) * (((-1) ^ 2 + (5 + s) ^ 2) / 2) / ε ^ 2 - (5 + s) / ε ^ 2)
          = -(4 * ε ^ 2) * (6 + s) + h * (4 + s) * (26 + 10 * s + s ^ 2) - 4 * h * (5 + s) := by
            field_simp; ring
        _ = h * (s ^ 3 + 27 / 2 * s ^ 2 + 59 * s + 84) := by rw [h4]; ring
    have hpos : 0 < 4 * h * ε ^ 2 * g M := by rw [hid]; positivity
    exact (pos_of_mul_pos_right hpos (by positivity : 0 ≤ 4 * h * ε ^ 2)).le
  obtain ⟨u₀, ⟨hu1, _⟩, hu0_eq⟩ := intermediate_value_Icc
    (by dsimp only [M]; linarith : (1 : ℝ) ≤ M) hg_cont.continuousOn ⟨hg1.le, hgM⟩
  have hu0_gt : 1 < u₀ := lt_of_le_of_ne hu1 (by rintro rfl; exact hg1.ne hu0_eq)
  have hstep1 : csModCNStep hε hh u₀ = -1 := (csModCNStep_eq_iff hε hh).mpr hu0_eq
  have hstep_m1 : csModCNStep hε hh (-1) = -1 := by
    rw [csModCNStep_eq_iff, csModCNResidual_self, reaction_neg_one, zero_div]
  refine ⟨u₀, hu0_gt.trans_le (le_abs_self u₀),
    convergesToWrongSteadyState_of_forall_pos_eq_neg_one (zero_lt_one.trans hu0_gt) fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  induction k with
  | zero => simp only [csModCNSeq_succ, csModCNSeq_zero, hstep1]
  | succ k ih => rw [csModCNSeq_succ, ih (Nat.succ_pos k), hstep_m1]

/-- Relational form of wrong steady-state existence for `IsCSModCNSol`. -/
theorem exists_wrongSteadyState_isCSModCNSol (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, ∃ u : ℕ → ℝ, 1 < |u₀| ∧ IsCSModCNSol ε h u₀ u ∧ ConvergesToWrongSteadyState u₀ u := by
  obtain ⟨u₀, habs, hwrong⟩ := exists_wrongSteadyState_csModCNSeq hε hh
  exact ⟨u₀, csModCNSeq hε hh u₀, habs, isCSModCNSol_csModCNSeq hε hh u₀, hwrong⟩

/-! ### 3. Critical threshold $h^*$, equilibrium invariance, and monotone convergence -/

/-- Critical time-step threshold $h^*(u_0, \varepsilon)$ for monotone steady-state convergence of
the CS-modCN scheme: $\frac{4\varepsilon^2}{u_0^2 + 2|u_0| - 1}$ for $|u_0| > 1$ and
$2\varepsilon^2$ for $|u_0| \le 1$. -/
noncomputable def csModCNThreshold (ε u₀ : ℝ) : ℝ :=
  if 1 < |u₀| then 4 * ε ^ 2 / (u₀ ^ 2 + 2 * |u₀| - 1) else 2 * ε ^ 2

theorem csModCNThreshold_def (ε u₀ : ℝ) : csModCNThreshold ε u₀ =
    if 1 < |u₀| then 4 * ε ^ 2 / (u₀ ^ 2 + 2 * |u₀| - 1) else 2 * ε ^ 2 := by rfl
theorem csModCNThreshold_of_one_lt_abs (ε : ℝ) {u₀ : ℝ} (hu₀ : 1 < |u₀|) :
    csModCNThreshold ε u₀ = 4 * ε ^ 2 / (u₀ ^ 2 + 2 * |u₀| - 1) := by
  rw [csModCNThreshold_def]; simp [hu₀]
theorem csModCNThreshold_of_abs_le_one (ε : ℝ) {u₀ : ℝ} (hu₀ : |u₀| ≤ 1) :
    csModCNThreshold ε u₀ = 2 * ε ^ 2 := by rw [csModCNThreshold_def]; simp [not_lt.mpr hu₀]
@[simp] theorem csModCNThreshold_neg (ε u₀ : ℝ) :
    csModCNThreshold ε (-u₀) = csModCNThreshold ε u₀ := by
  simp only [csModCNThreshold_def, abs_neg, neg_sq]

/-- Strict positivity $h^*(u_0, \varepsilon) > 0$ for all $\varepsilon > 0$ and $u_0 \in
\mathbb{R}$. -/
theorem csModCNThreshold_pos (hε : 0 < ε) (u₀ : ℝ) : 0 < csModCNThreshold ε u₀ := by
  rw [csModCNThreshold_def]; split_ifs with h
  · have hsq : 1 < u₀ ^ 2 := by rw [← sq_abs]; nlinarith
    exact div_pos (by positivity) (by linarith)
  · positivity

/-- Across $u_0 \in \mathbb{R}$, the threshold `csModCNThreshold ε` has infimum $0$. -/
theorem sInf_range_csModCNThreshold (hε : 0 < ε) :
    BddBelow (Set.range (csModCNThreshold ε)) ∧ sInf (Set.range (csModCNThreshold ε)) = 0 := by
  refine sInf_range_eq_zero_of_pos_of_tendsto (csModCNThreshold_pos hε) ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun u₀ ↦ (csModCNThreshold_pos hε u₀).le) ?_
    (tendsto_const_nhds.div_atTop (a := 4 * ε ^ 2) Filter.tendsto_id)
  refine Filter.eventually_atTop.mpr ⟨2, fun u₀ hu₀ ↦ ?_⟩
  have habs : 1 < |u₀| := lt_of_lt_of_le (by norm_num) (hu₀.trans (le_abs_self u₀))
  rw [csModCNThreshold_of_one_lt_abs ε habs, abs_of_pos (by linarith)]; dsimp only [id_eq]
  exact (div_le_div_iff₀ (by nlinarith) (by linarith)).mpr (by nlinarith [sq_nonneg ε])

/-- Equilibrium preservation: for $u_0 \in \{0, 1, -1\}$ and any $\varepsilon, h > 0$, `csModCNSeq`
equals $\mathrm{sign}(u_0)$ at every step. -/
theorem csModCNSeq_eq_sign_of_mem (hε : 0 < ε) (hh : 0 < h) {u₀ : ℝ}
    (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (n : ℕ) : csModCNSeq hε hh u₀ n = Real.sign u₀ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₀
  have hstep : csModCNStep hε hh u₀ = u₀ := by
    rw [csModCNStep_eq_iff, csModCNResidual_self]; rcases hu₀ with rfl | rfl | rfl <;> simp
  have hall : csModCNSeq hε hh u₀ n = u₀ := by
    induction n with | zero => rfl | succ _ ih => rw [csModCNSeq_succ, ih, hstep]
  rw [hall]; rcases hu₀ with rfl | rfl | rfl
  · simp
  · simp
  · rw [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]

private lemma csModCNResidual_at_one (hε : 0 < ε) (hh : 0 < h) (u : ℝ) :
    csModCNResidual ε h u 1 = (u - 1) * (h * (u ^ 2 + 2 * u - 1) - 4 * ε ^ 2) / (4 * h * ε ^ 2) :=
  by
  rw [csModCNResidual_apply]
  have hh0 : h ≠ 0 := hh.ne'; have hε0 : ε ≠ 0 := hε.ne'; field_simp; ring

private lemma csModCN_converges_pos {w : ℝ} (hε : 0 < ε) (hw : 1 < w ∨ w ∈ Set.Ioo 0 1)
    (hh_pos : 0 < h) (hh_thr : h ≤ csModCNThreshold ε w) :
    ConvergesMonotonicallyToSteadyState w (csModCNSeq hε hh_pos w) := by
  have hfix : ∀ L : ℝ, 0 < L → csModCNResidual ε h L L = 0 → L = 1 := fun L hL h0 ↦
    eq_one_of_reaction_eq_zero_of_pos hL
      ((div_eq_zero_iff.mp (csModCNResidual_self ε h L ▸ h0)).resolve_right (sq_pos_of_pos hε).ne')
  rcases hw with hgt | hIoo
  · rw [csModCNThreshold_of_one_lt_abs ε (hgt.trans_le (le_abs_self w)),
      abs_of_pos (zero_lt_one.trans hgt)] at hh_thr
    have hmul_le : h * (w ^ 2 + 2 * w - 1) ≤ 4 * ε ^ 2 :=
      (le_div_iff₀ (by nlinarith)).mp hh_thr
    have hstep : ∀ u ∈ Set.Icc 1 w,
        1 ≤ csModCNStep hε hh_pos u ∧ csModCNStep hε hh_pos u ≤ u := fun u ⟨hu1, hu0⟩ ↦ by
      refine ⟨(le_csModCNStep_iff hε hh_pos).mpr ?_, (csModCNStep_le_iff hε hh_pos).mpr ?_⟩
      · rw [csModCNResidual_at_one hε hh_pos u]
        have hquad : u ^ 2 + 2 * u - 1 ≤ w ^ 2 + 2 * w - 1 := by nlinarith
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu1)
          (by nlinarith [mul_le_mul_of_nonneg_left hquad hh_pos.le])) (by positivity)
      · rw [csModCNResidual_self]; exact div_nonneg (reaction_nonneg_of_one_le hu1) (sq_nonneg ε)
    have hmem : ∀ n : ℕ, csModCNSeq hε hh_pos w n ∈ Set.Icc 1 w := fun n ↦ by
      induction n with
      | zero => exact ⟨hgt.le, le_rfl⟩
      | succ _ ih => exact ⟨(hstep _ ih).1, (hstep _ ih).2.trans ih.2⟩
    exact convergesMonotonicallyToSteadyState_of_antitone_ge_one hgt rfl (fun n ↦ (hmem n).1)
      (fun n ↦ (hstep _ (hmem n)).2) (continuous_csModCNResidual ε h)
      (fun _ ↦ csModCNResidual_csModCNStep hε hh_pos _)
      (fun L hL ↦ hfix L (zero_lt_one.trans_le hL.1))
  · rw [csModCNThreshold_of_abs_le_one ε (by rw [abs_of_pos hIoo.1]; exact hIoo.2.le)] at hh_thr
    have hstep : ∀ u ∈ Set.Icc w 1,
        u ≤ csModCNStep hε hh_pos u ∧ csModCNStep hε hh_pos u ≤ 1 := fun u ⟨hu0, hu1⟩ ↦ by
      refine ⟨(le_csModCNStep_iff hε hh_pos).mpr ?_, (csModCNStep_le_iff hε hh_pos).mpr ?_⟩
      · rw [csModCNResidual_self]
        exact div_nonpos_of_nonpos_of_nonneg
          (reaction_nonpos_of_mem_Icc ⟨(hIoo.1.trans_le hu0).le, hu1⟩) (sq_nonneg ε)
      · rw [csModCNResidual_at_one hε hh_pos u]
        have hquad : u ^ 2 + 2 * u - 1 ≤ 2 := by nlinarith [hIoo.1]
        exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by nlinarith [mul_le_mul_of_nonneg_left hquad hh_pos.le])) (by positivity)
    have hmem : ∀ n : ℕ, csModCNSeq hε hh_pos w n ∈ Set.Icc w 1 := fun n ↦ by
      induction n with
      | zero => exact ⟨le_rfl, hIoo.2.le⟩
      | succ _ ih => exact ⟨ih.1.trans (hstep _ ih).1, (hstep _ ih).2⟩
    exact convergesMonotonicallyToSteadyState_of_monotone_le_one hIoo rfl (fun n ↦ (hmem n).2)
      (fun n ↦ (hstep _ (hmem n)).1) (continuous_csModCNResidual ε h)
      (fun _ ↦ csModCNResidual_csModCNStep hε hh_pos _) (fun L hL ↦ hfix L (hIoo.1.trans_le hL.1))

/-- Relational equilibrium preservation: for $u_0 \in \{0, 1, -1\}$ and any $\varepsilon, h > 0$,
every solution `IsCSModCNSol ε h u₀ u` satisfies $u_n = \mathrm{sign}(u_0)$ for all $n \ge 1$. -/
theorem isCSModCNSol_eq_sign_of_mem (hε : 0 < ε) (hh : 0 < h) {u₀ : ℝ}
    (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) {u : ℕ → ℝ} (hu : IsCSModCNSol ε h u₀ u)
    (n : ℕ) : u n = Real.sign u₀ := by
  rw [(isCSModCNSol_iff_eq_csModCNSeq hε hh).mp hu, csModCNSeq_eq_sign_of_mem hε hh hu₀ n]

/-- Monotone steady-state convergence of the CS-modCN scheme: for every $u_0 \notin \{0, 1, -1\}$
and $h \in (0, h^*(u_0, \varepsilon)]$, `csModCNSeq` converges monotonically to
$\mathrm{sign}(u_0)$. -/
theorem csModCN_convergesMonotonically_of_notMem {u₀ : ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (csModCNThreshold ε u₀)) :
    ConvergesMonotonicallyToSteadyState u₀ (csModCNSeq hε hh.1 u₀) := by
  rcases trichotomy_of_notMem_equilibria hu₀ with hp | hn
  · exact csModCN_converges_pos hε hp hh.1 hh.2
  · have hconv := (csModCN_converges_pos hε hn hh.1
      (by rw [csModCNThreshold_neg]; exact hh.2)).neg
    have hseq : (fun n ↦ -csModCNSeq hε hh.1 (-u₀) n) = csModCNSeq hε hh.1 u₀ := by
      ext n; rw [csModCNSeq_neg, neg_neg]
    simpa only [neg_neg, hseq] using hconv

/-- Relational monotone steady-state convergence of the CS-modCN scheme: for every
$u_0 \notin \{0, 1, -1\}$ and $h \in (0, h^*(u_0, \varepsilon)]$, every solution
`IsCSModCNSol ε h u₀ u` converges monotonically to $\mathrm{sign}(u_0)$. -/
theorem isCSModCNSol_convergesMonotonically_of_notMem {u₀ : ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (csModCNThreshold ε u₀))
    {u : ℕ → ℝ} (hu : IsCSModCNSol ε h u₀ u) :
    ConvergesMonotonicallyToSteadyState u₀ u :=
  (isCSModCNSol_iff_eq_csModCNSeq hε hh.1).mp hu ▸
    csModCN_convergesMonotonically_of_notMem hε hu₀ hh

/-- Sharpness of `csModCNThreshold` for $|u_0| > 1$: for every $h > h^*(u_0, \varepsilon)$, the
first CS-modCN step overshoots $\mathrm{sign}(u_0)$ and monotone steady-state convergence fails. -/
theorem csModCN_not_convergesMonotonically_of_gt_threshold {u₀ : ℝ} (hε : 0 < ε) (hu₀ : 1 < |u₀|)
    (hh_gt : csModCNThreshold ε u₀ < h) :
    Real.sign u₀ * csModCNSeq hε ((csModCNThreshold_pos hε u₀).trans hh_gt) u₀ 1 < 1 ∧
      ¬ ConvergesMonotonicallyToSteadyState u₀
        (csModCNSeq hε ((csModCNThreshold_pos hε u₀).trans hh_gt) u₀) := by
  set hh_pos := (csModCNThreshold_pos hε u₀).trans hh_gt
  have hover_pos : ∀ {w : ℝ} (hw : 1 < w), csModCNThreshold ε w < h →
      csModCNStep hε hh_pos w < 1 := fun {w} hw hgt ↦ by
    rw [csModCNThreshold_of_one_lt_abs ε (hw.trans_le (le_abs_self w)),
      abs_of_pos (zero_lt_one.trans hw)] at hgt
    rw [csModCNStep_lt_iff, csModCNResidual_at_one hε hh_pos w]
    exact div_pos (mul_pos (sub_pos.mpr hw)
      (sub_pos.mpr ((div_lt_iff₀ (by nlinarith)).mp hgt))) (by positivity)
  have hu1 : Real.sign u₀ * csModCNSeq hε hh_pos u₀ 1 < 1 := by
    rcases lt_or_gt_of_ne (show u₀ ≠ 0 by rintro rfl; norm_num at hu₀) with hneg | hpos
    · rw [abs_of_neg hneg] at hu₀
      have hlt := hover_pos hu₀ (by rw [csModCNThreshold_neg]; exact hh_gt)
      rw [Real.sign_of_neg hneg, csModCNSeq_succ, csModCNSeq_zero]
      rw [csModCNStep_neg] at hlt; linarith
    · rw [abs_of_pos hpos] at hu₀
      rw [Real.sign_of_pos hpos, one_mul, csModCNSeq_succ, csModCNSeq_zero]
      exact hover_pos hu₀ hh_gt
  exact ⟨hu1, not_convergesMonotonicallyToSteadyState_of_overshoot hu₀ rfl hu1⟩

/-! ### 4. Concrete intended-domain threshold evaluations and joint non-vacuity benchmark -/

/-- Concrete evaluation $h^*(3, 1/10) = 1/350$ in the outer regime $|u_0| > 1$. -/
theorem csModCNThreshold_one_tenth_three : csModCNThreshold (1 / 10) 3 = 1 / 350 := by
  rw [csModCNThreshold_of_one_lt_abs _ (by norm_num)]; norm_num

/-- Concrete evaluation $h^*(7/10, 1/10) = 1/50$ in the inner regime $|u_0| < 1$. -/
theorem csModCNThreshold_one_tenth_seven_tenths :
    csModCNThreshold (1 / 10) (7 / 10) = 1 / 50 := by
  rw [csModCNThreshold_of_abs_le_one _ (by norm_num)]; norm_num

/-- Joint intended-domain non-vacuity benchmark at $\varepsilon = 1/10$, $u_0 = 3$, and
$h = h^*(3, 1/10) = 1/350$: unique solvability, `IsCSModCNSol`, unconditional energy stability, and
monotone convergence to $1$. -/
theorem csModCN_benchmark_nonvacuity :
    (∃! u : ℕ → ℝ, IsCSModCNSol (1 / 10) (1 / 350) 3 u) ∧
      ∃ u : ℕ → ℝ, IsCSModCNSol (1 / 10) (1 / 350) 3 u ∧ IsEnergyStable (1 / 10) u ∧
        ConvergesMonotonicallyToSteadyState 3 u := by
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hh : (0 : ℝ) < 1 / 350 := by norm_num
  have hh_Ioc : (1 / 350 : ℝ) ∈ Set.Ioc 0 (csModCNThreshold (1 / 10) 3) :=
    ⟨hh, csModCNThreshold_one_tenth_three.symm.le⟩
  exact ⟨existsUnique_isCSModCNSol hε hh 3, csModCNSeq hε hh 3, isCSModCNSol_csModCNSeq hε hh 3,
    csModCN_isEnergyStable hε hh 3,
    csModCN_convergesMonotonically_of_notMem hε (by norm_num) hh_Ioc⟩

end Papers.arxiv_2411_06943
