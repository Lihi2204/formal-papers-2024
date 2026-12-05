module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "An augmented
   Lagrangian trust-region method with inexact gradient evaluations to accelerate constrained
   optimization problems using model hyperreduction", arXiv:2405.14827 (arXiv:2405.14827v1),
   https://arxiv.org/abs/2405.14827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14827.InexactTrustRegion
public import PaperLib.Optimization.TrustRegion.QuadraticModel

import Mathlib.Data.Finset.Sort

/-!
# Generalized Cauchy Point on the `ℓ^∞` Trust-Region Box and Cauchy Decrease

Formalization of the Conn–Gould–Toint (1988) generalized Cauchy point computation along the
projected-gradient path on the `ℓ^∞`-inscribed trust-region box (Section 4.3 of Wen & Zahr,
`arXiv:2405.14827v1`) and its `(AT6)` fraction of Cauchy decrease theorem with
`κ = 1 / (4 * (max d 1 : ℝ) ^ 2) ∈ (0, 1)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Inscribed `ℓ^∞` trust-region box**: `Papers.arxiv_2405_14827.lInfTrustBox`,
  `lInfTrustBox_le`, `euclideanBox_lInfTrustBox_subset_trustRegionSet`.
- **Projected-gradient path & breakpoints**: `projGradCoordBreak`, `projGradCoordBreak_nonneg`,
  `projGradPath`, `projGradPath_zero`, `projGradPath_mem`, `projGradPath_apply_eq`,
  `projGradBreakpoints`, `projGradSegDir`, `projGradPath_eq_add_smul_projGradSegDir`.
- **Generalized Cauchy search**: `gcpSearchList`, `generalizedCauchyParam`,
  `generalizedCauchyPoint`, `generalizedCauchyParam_nonneg`,
  `generalizedCauchyPoint_mem_trustRegionSet`, `antitoneOn_quadraticModel_projGradPath`,
  `generalizedCauchyParam_stopping`.
- **Curvature & `(AT6)` decrease**: `betaCurvature_quadraticModel_eq`,
  `cauchyDecrease_const_mem_Ioo`, `cauchyDecrease_of_le_generalizedCauchyPoint`.

## Source correspondence

From `trammo.tex` (Section 4.3, Step 2 of `\label{alg:tr_hyp}`
and `\label{thm:globconv}`) following Conn, Gould, & Toint (1988):
- `\label{eqn:tr_con}` (`ℓ^∞`-inscribed box): `lInfTrustBox`,
  `euclideanBox_lInfTrustBox_subset_trustRegionSet`.
- `\label{eqn:beta_k}` (quadratic-model curvature): `betaCurvature_quadraticModel_eq`.
- `\label{eqn:cauchy_decrease}` (`(AT6)`): `cauchyDecrease_of_le_generalizedCauchyPoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Inscribed `ℓ^∞` trust-region box -/

/-- Bounds `(lk, uk)` of the `ℓ^∞` trust-region box `[μl, μu] ∩ {x : ‖x - μk‖_∞ ≤ r}`
around `μk`. -/
def lInfTrustBox {d : ℕ} (μl μu : Fin d → ℝ) (μk : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i ↦ max (μl i) (μk i - r), fun i ↦ min (μu i) (μk i + r))

/-- Definitional unfolding of `lInfTrustBox`. -/
lemma lInfTrustBox_def {d : ℕ} (μl μu : Fin d → ℝ) (μk : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    lInfTrustBox μl μu μk r =
      (fun i ↦ max (μl i) (μk i - r), fun i ↦ min (μu i) (μk i + r)) := rfl

/-- When `μk ∈ [μl, μu]` and `0 ≤ r`, `μk` lies inside `lInfTrustBox μl μu μk r`. -/
theorem lInfTrustBox_le {d : ℕ} {μl μu : Fin d → ℝ} {μk : EuclideanSpace ℝ (Fin d)}
    (hμk : μk ∈ Optimization.euclideanBox μl μu) {r : ℝ} (hr : 0 ≤ r) (i : Fin d) :
    (lInfTrustBox μl μu μk r).1 i ≤ μk i ∧ μk i ≤ (lInfTrustBox μl μu μk r).2 i := by
  have hmem := (Optimization.mem_euclideanBox_iff.mp hμk) i
  rw [lInfTrustBox_def]
  exact ⟨max_le hmem.1 (by linarith), le_min hmem.2 (by linarith)⟩

/-- With inscribed `ℓ^∞` half-width `r = Δ / √(max d 1)`, every point of `lInfTrustBox` lies
inside the `ℓ^2` trust-region constraint set `C_Δ`. -/
theorem euclideanBox_lInfTrustBox_subset_trustRegionSet {d : ℕ} (μl μu : Fin d → ℝ)
    (μk : EuclideanSpace ℝ (Fin d)) {Δ r : ℝ} (hΔ : 0 ≤ Δ)
    (hr : r = Δ / Real.sqrt (max d 1 : ℝ)) :
    Optimization.euclideanBox (lInfTrustBox μl μu μk r).1 (lInfTrustBox μl μu μk r).2 ⊆
      trustRegionSet (Optimization.euclideanBox μl μu) μk Δ := by
  intro x hx
  rw [Optimization.mem_euclideanBox_iff] at hx
  rw [mem_trustRegionSet_iff, Optimization.mem_euclideanBox_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hxi := hx i
    rw [lInfTrustBox_def] at hxi
    exact ⟨(le_max_left _ _).trans hxi.1, hxi.2.trans (min_le_left _ _)⟩
  · have hD_pos : (0 : ℝ) < (max d 1 : ℝ) :=
      lt_of_lt_of_le zero_lt_one (le_max_right (d : ℝ) 1)
    have hr_nn : 0 ≤ r := hr ▸ div_nonneg hΔ (Real.sqrt_nonneg _)
    have hsq_coord : ∀ i : Fin d, (x i - μk i) ^ 2 ≤ r ^ 2 := fun i ↦ by
      have hxi := hx i
      rw [lInfTrustBox_def] at hxi
      have hlo : -r ≤ x i - μk i := by linarith [(le_max_right (μl i) (μk i - r)).trans hxi.1]
      have hhi : x i - μk i ≤ r := by linarith [hxi.2.trans (min_le_right (μu i) (μk i + r))]
      rw [← sq_abs (x i - μk i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hlo, hhi⟩) 2
    have hnorm_sq : ‖x - μk‖ ^ 2 ≤ Δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, (x i - μk i) ^ 2
          ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq_coord i
        _ = (d : ℝ) * r ^ 2 := by simp [Finset.sum_const]
        _ ≤ (max d 1 : ℝ) * r ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left (d : ℝ) 1) (sq_nonneg _)
        _ = Δ ^ 2 := by
            rw [hr, div_pow, Real.sq_sqrt hD_pos.le]
            field_simp [hD_pos.ne']
    rw [dist_eq_norm]
    exact le_of_sq_le_sq hnorm_sq hΔ

/-! ### Projected-gradient path and breakpoint structure -/

/-- Coordinate breakpoint along the projected-gradient ray `t ↦ boxProj lk uk (μk - t • g)`
at which coordinate `i` reaches its lower or upper bound (`0` when `g i = 0`). -/
def projGradCoordBreak {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  if 0 < g i then (μk i - lk i) / g i
  else if g i < 0 then (μk i - uk i) / g i
  else 0

/-- Definitional unfolding of `projGradCoordBreak`. -/
lemma projGradCoordBreak_def {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    projGradCoordBreak lk uk μk g i =
      if 0 < g i then (μk i - lk i) / g i
      else if g i < 0 then (μk i - uk i) / g i
      else 0 := rfl

/-- When `μk ∈ [lk, uk]`, every coordinate breakpoint `projGradCoordBreak` is nonnegative. -/
theorem projGradCoordBreak_nonneg {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ projGradCoordBreak lk uk μk g i := by
  rw [projGradCoordBreak_def]
  split_ifs with hpos hneg
  · exact div_nonneg (sub_nonneg.mpr (hlu i).1) hpos.le
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hlu i).2) hneg.le
  · exact le_rfl

/-- Projected-gradient path `t ↦ boxProj lk uk (μk - t • g)` on the box `[lk, uk]`. -/
def projGradPath {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  boxProj lk uk (μk - t • g)

/-- Definitional unfolding of `projGradPath`. -/
lemma projGradPath_def {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    projGradPath lk uk μk g t = boxProj lk uk (μk - t • g) := rfl

/-- At `t = 0`, `projGradPath` starts at `μk` whenever `μk ∈ [lk, uk]`. -/
theorem projGradPath_zero {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox lk uk)
    (g : EuclideanSpace ℝ (Fin d)) :
    projGradPath lk uk μk g 0 = μk := by
  rw [projGradPath_def, zero_smul, sub_zero]
  exact boxProj_eq_self hμk

/-- `projGradPath` stays inside `Optimization.euclideanBox lk uk` whenever `lk ≤ uk`. -/
theorem projGradPath_mem {d : ℕ} {lk uk : Fin d → ℝ} (hlu : ∀ i, lk i ≤ uk i)
    (μk g : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    projGradPath lk uk μk g t ∈ Optimization.euclideanBox lk uk := by
  rw [projGradPath_def]
  exact boxProj_mem hlu _

/-- Coordinatewise clamped-ray formula: for `μk ∈ [lk, uk]` and `t ≥ 0`,
`projGradPath lk uk μk g t i = μk i - min t (projGradCoordBreak lk uk μk g i) * g i`. -/
theorem projGradPath_apply_eq {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (g : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    projGradPath lk uk μk g t i = μk i - min t (projGradCoordBreak lk uk μk g i) * g i := by
  have hbox : ∀ j, lk j ≤ uk j := fun j ↦ (hlu j).1.trans (hlu j).2
  rw [projGradPath_def, boxProj_apply_eq_max_min hbox]
  change max (min (μk i - t * g i) (uk i)) (lk i) =
    μk i - min t (projGradCoordBreak lk uk μk g i) * g i
  rw [projGradCoordBreak_def]
  rcases lt_trichotomy (g i) 0 with hneg | hzero | hpos
  · have hno : ¬ 0 < g i := not_lt.mpr hneg.le
    simp only [hno, ↓reduceIte, hneg]
    have hlow : lk i ≤ μk i - t * g i := by nlinarith [(hlu i).1]
    rw [max_eq_left (le_min hlow (hbox i))]
    set τ := (μk i - uk i) / g i
    have hτg : τ * g i = μk i - uk i := div_mul_cancel₀ _ hneg.ne
    rcases le_total t τ with hle | hle
    · rw [min_eq_left hle]
      exact min_eq_left (by have := mul_le_mul_of_nonpos_right hle hneg.le; linarith)
    · have hmul : t * g i ≤ τ * g i := mul_le_mul_of_nonpos_right hle hneg.le
      rw [min_eq_right hle, min_eq_right (by linarith)]
      linarith
  · simp [hzero, (hlu i).1, (hlu i).2]
  · simp only [hpos, ↓reduceIte]
    rw [min_eq_left (by nlinarith [(hlu i).2] : μk i - t * g i ≤ uk i)]
    set τ := (μk i - lk i) / g i
    have hτg : τ * g i = μk i - lk i := div_mul_cancel₀ _ hpos.ne'
    rcases le_total t τ with hle | hle
    · rw [min_eq_left hle]
      exact max_eq_left (by have := mul_le_mul_of_nonneg_right hle hpos.le; linarith)
    · have hmul : τ * g i ≤ t * g i := mul_le_mul_of_nonneg_right hle hpos.le
      rw [min_eq_right hle, max_eq_right (by linarith)]
      linarith

/-- Strictly increasing list of breakpoints containing `0` and all coordinate breakpoints
`projGradCoordBreak lk uk μk g i`. -/
def projGradBreakpoints {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) : List ℝ :=
  let _ := Classical.decEq ℝ
  let _ := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
  (insert (0 : ℝ) (Finset.univ.image (projGradCoordBreak lk uk μk g))).sort (· ≤ ·)

/-- Definitional unfolding of `projGradBreakpoints`. -/
lemma projGradBreakpoints_def {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) :
    projGradBreakpoints lk uk μk g =
      let _ := Classical.decEq ℝ
      let _ := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
      (insert (0 : ℝ) (Finset.univ.image (projGradCoordBreak lk uk μk g))).sort (· ≤ ·) := rfl

private lemma mem_projGradBreakpoints_iff {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    x ∈ projGradBreakpoints lk uk μk g ↔
      x = 0 ∨ ∃ i : Fin d, projGradCoordBreak lk uk μk g i = x := by
  classical
  rw [projGradBreakpoints_def]
  convert (Finset.mem_sort (α := ℝ) (r := (· ≤ ·))).trans
    (Finset.mem_insert.trans (or_congr_right Finset.mem_image)) using 2
  simp only [Finset.mem_univ, true_and]

/-- `projGradBreakpoints` always contains `0`. -/
theorem zero_mem_projGradBreakpoints {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) :
    (0 : ℝ) ∈ projGradBreakpoints lk uk μk g :=
  (mem_projGradBreakpoints_iff lk uk μk g 0).mpr (Or.inl rfl)

/-- `projGradBreakpoints` is always nonempty. -/
theorem projGradBreakpoints_ne_nil {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) :
    projGradBreakpoints lk uk μk g ≠ [] :=
  List.ne_nil_of_mem (zero_mem_projGradBreakpoints lk uk μk g)

/-- Every coordinate breakpoint lies in `projGradBreakpoints`. -/
theorem projGradCoordBreak_mem_projGradBreakpoints {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    projGradCoordBreak lk uk μk g i ∈ projGradBreakpoints lk uk μk g :=
  (mem_projGradBreakpoints_iff lk uk μk g _).mpr (Or.inr ⟨i, rfl⟩)

/-- `projGradBreakpoints` is strictly increasing (`List.SortedLT`). -/
theorem projGradBreakpoints_sortedLT {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) :
    (projGradBreakpoints lk uk μk g).SortedLT := by
  classical
  rw [projGradBreakpoints_def]
  convert Finset.sortedLT_sort _

/-- When `μk ∈ [lk, uk]`, the head of `projGradBreakpoints` equals `0`. -/
theorem projGradBreakpoints_head_eq_zero {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (g : EuclideanSpace ℝ (Fin d)) :
    (projGradBreakpoints lk uk μk g).head (projGradBreakpoints_ne_nil lk uk μk g) = 0 := by
  have hsort := projGradBreakpoints_sortedLT lk uk μk g
  obtain ⟨a, rest, hts⟩ := List.exists_cons_of_ne_nil (projGradBreakpoints_ne_nil lk uk μk g)
  simp only [hts, List.head_cons]
  have ha_mem : a ∈ projGradBreakpoints lk uk μk g := hts ▸ List.mem_cons_self
  have ha_nn : 0 ≤ a := by
    rcases (mem_projGradBreakpoints_iff lk uk μk g a).mp ha_mem with rfl | ⟨i, rfl⟩
    · exact le_rfl
    · exact projGradCoordBreak_nonneg hlu g i
  have h0_mem : (0 : ℝ) ∈ a :: rest := hts ▸ zero_mem_projGradBreakpoints lk uk μk g
  rcases List.mem_cons.mp h0_mem with h0 | h0
  · exact h0.symm
  · rw [hts, List.sortedLT_cons] at hsort
    linarith [hsort.1 0 h0]

/-- Direction vector of `projGradPath` on any breakpoint interval ending at `b`: `-g i` on active
non-saturated coordinates `g i ≠ 0 ∧ b ≤ τ_i`, and `0` elsewhere. -/
def projGradSegDir {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (b : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if g i ≠ 0 ∧ b ≤ projGradCoordBreak lk uk μk g i then -g i else 0

/-- Definitional unfolding of `projGradSegDir`. -/
lemma projGradSegDir_def {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    projGradSegDir lk uk μk g b =
      WithLp.toLp 2 fun i ↦ if g i ≠ 0 ∧ b ≤ projGradCoordBreak lk uk μk g i then -g i else 0 :=
  rfl

/-- Coordinatewise evaluation of `projGradSegDir`. -/
@[simp]
lemma projGradSegDir_apply {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d)) (b : ℝ) (i : Fin d) :
    projGradSegDir lk uk μk g b i =
      if g i ≠ 0 ∧ b ≤ projGradCoordBreak lk uk μk g i then -g i else 0 := rfl

/-- On any interval `[a, b]` with `0 ≤ a < b` free of coordinate breakpoints in `(a, b)`,
`projGradPath` is affine with velocity `projGradSegDir lk uk μk g b`. -/
theorem projGradPath_eq_add_smul_projGradSegDir {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (g : EuclideanSpace ℝ (Fin d)) {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hno : ∀ i : Fin d, ¬ (a < projGradCoordBreak lk uk μk g i ∧
      projGradCoordBreak lk uk μk g i < b))
    (ht : t ∈ Set.Icc a b) :
    projGradPath lk uk μk g t =
      projGradPath lk uk μk g a + (t - a) • projGradSegDir lk uk μk g b := by
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    projGradPath_apply_eq hlu g (ha.trans ht.1) i,
    projGradPath_apply_eq hlu g ha i, projGradSegDir_apply]
  set τ := projGradCoordBreak lk uk μk g i
  have hsplit : τ ≤ a ∨ b ≤ τ := by
    by_contra hnot
    push Not at hnot
    exact hno i hnot
  rcases hsplit with hle | hge
  · have hnot_b : ¬ b ≤ τ := not_le.mpr (hle.trans_lt hab)
    simp only [hnot_b, and_false, ↓reduceIte, mul_zero, add_zero]
    rw [min_eq_right (hle.trans ht.1), min_eq_right hle]
  · rw [min_eq_left (ht.2.trans hge), min_eq_left (hab.le.trans hge)]
    by_cases hg : g i = 0
    · simp [hg]
    · simp only [hg, ne_eq, not_false_eq_true, hge, and_self, ↓reduceIte]
      ring

/-! ### Generalized Cauchy search and optimality properties -/

/-- Recursive piecewise-quadratic line search along the sorted breakpoint list `ts` of
`projGradPath`, returning the generalized Cauchy step parameter `t_c`. -/
def gcpSearchList {d : ℕ} (lk uk : Fin d → ℝ)
    (μk g : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: rest =>
    let v := projGradSegDir lk uk μk g b
    let x := projGradPath lk uk μk g a
    let f' := ⟪g + H (x - μk), v⟫_ℝ
    let f'' := ⟪v, H v⟫_ℝ
    let dt := b - a
    if 0 < f' ∨ (f' = 0 ∧ 0 ≤ f'') then a
    else if 0 < f'' ∧ -f' / f'' < dt then a + (-f' / f'')
    else gcpSearchList lk uk μk g H (b :: rest)

/-- Generalized Cauchy step parameter `t_c ≥ 0` on the `ℓ^∞`-inscribed trust-region box. -/
def generalizedCauchyParam {d : ℕ} (μl μu : Fin d → ℝ)
    (μk : EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (g : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  let box := lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))
  gcpSearchList box.1 box.2 μk g H (projGradBreakpoints box.1 box.2 μk g)

/-- Definitional unfolding of `generalizedCauchyParam`. -/
lemma generalizedCauchyParam_def {d : ℕ} (μl μu : Fin d → ℝ)
    (μk : EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (g : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    generalizedCauchyParam μl μu μk Δ g H =
      let box := lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))
      gcpSearchList box.1 box.2 μk g H (projGradBreakpoints box.1 box.2 μk g) := rfl

/-- Generalized Cauchy point `μ^c = projGradPath lk uk μk g t_c` on the `ℓ^∞`-inscribed
trust-region box. -/
def generalizedCauchyPoint {d : ℕ} (μl μu : Fin d → ℝ)
    (μk : EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (g : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let box := lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))
  projGradPath box.1 box.2 μk g (generalizedCauchyParam μl μu μk Δ g H)

/-- Definitional unfolding of `generalizedCauchyPoint`. -/
lemma generalizedCauchyPoint_def {d : ℕ} (μl μu : Fin d → ℝ)
    (μk : EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (g : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    generalizedCauchyPoint μl μu μk Δ g H =
      let box := lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))
      projGradPath box.1 box.2 μk g (generalizedCauchyParam μl μu μk Δ g H) := rfl

private lemma sortedLT_head_le_getLast {l : List ℝ} (hne : l ≠ []) (hsort : l.SortedLT) :
    l.head hne ≤ l.getLast hne := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    rw [List.head_cons]
    rcases List.eq_or_mem_of_mem_cons (List.getLast_mem hne) with heq | hmem
    · rw [heq]
    · exact ((List.sortedLT_cons.mp hsort).1 _ hmem).le

private lemma antitoneOn_Icc_trans {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : AntitoneOn f (Set.Icc a b)) (h2 : AntitoneOn f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.trans hyb⟩ ⟨hx.1.trans hxy, hyb⟩ hxy
  · rcases le_total b x with hbx | hxb
    · exact h2 ⟨hbx, hxy.trans hy.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy
    · exact (h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb)

private lemma quadraticModel_projGradPath_diff {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hno : ∀ i : Fin d, ¬ (a < projGradCoordBreak lk uk μk g i ∧
      projGradCoordBreak lk uk μk g i < b))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    let q := fun t ↦ Optimization.quadraticModel f0 g H μk (projGradPath lk uk μk g t)
    let v := projGradSegDir lk uk μk g b
    let f' := ⟪g + H (projGradPath lk uk μk g a - μk), v⟫_ℝ
    let f'' := ⟪v, H v⟫_ℝ
    q t₂ - q t₁ = (t₂ - t₁) * (f' + (1 / 2 : ℝ) * f'' * ((t₁ - a) + (t₂ - a))) := by
  intro q v f' f''
  have hval : ∀ t ∈ Set.Icc a b,
      q t - q a = (t - a) * f' + (1 / 2 : ℝ) * (t - a) ^ 2 * f'' := fun t ht ↦ by
    dsimp only [q]
    rw [Optimization.quadraticModel_diff_eq f0 g hH μk
      (projGradPath lk uk μk g t) (projGradPath lk uk μk g a),
      projGradPath_eq_add_smul_projGradSegDir hlu g ha hab hno ht, add_sub_cancel_left]
    change ⟪g + H (projGradPath lk uk μk g a - μk), (t - a) • v⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(t - a) • v, H ((t - a) • v)⟫_ℝ =
      (t - a) * f' + (1 / 2 : ℝ) * (t - a) ^ 2 * f''
    rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, f', f'']
    ring
  have hdiff : q t₂ - q t₁ = (q t₂ - q a) - (q t₁ - q a) := by ring
  rw [hdiff, hval t₂ ht₂, hval t₁ ht₁]
  ring

private lemma antitoneOn_quadraticModel_seg {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hcb : c ≤ b)
    (hno : ∀ i : Fin d, ¬ (a < projGradCoordBreak lk uk μk g i ∧
      projGradCoordBreak lk uk μk g i < b))
    (hf'_le : ⟪g + H (projGradPath lk uk μk g a - μk), projGradSegDir lk uk μk g b⟫_ℝ ≤ 0)
    (hend : 0 < ⟪projGradSegDir lk uk μk g b, H (projGradSegDir lk uk μk g b)⟫_ℝ →
      ⟪g + H (projGradPath lk uk μk g a - μk), projGradSegDir lk uk μk g b⟫_ℝ +
        ⟪projGradSegDir lk uk μk g b, H (projGradSegDir lk uk μk g b)⟫_ℝ * (c - a) ≤ 0) :
    AntitoneOn (fun t ↦ Optimization.quadraticModel f0 g H μk (projGradPath lk uk μk g t))
      (Set.Icc a c) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hdiff := quadraticModel_projGradPath_diff hlu f0 g hH ha hab hno
    ⟨ht₁.1, ht₁.2.trans hcb⟩ ⟨ht₂.1, ht₂.2.trans hcb⟩
  set v := projGradSegDir lk uk μk g b
  set f' := ⟪g + H (projGradPath lk uk μk g a - μk), v⟫_ℝ
  set f'' := ⟪v, H v⟫_ℝ
  have hlin : f' + (1 / 2 : ℝ) * f'' * ((t₁ - a) + (t₂ - a)) ≤ 0 := by
    rcases le_or_gt f'' 0 with hf''_le | hf''_pos
    · have hsum_nn : 0 ≤ (t₁ - a) + (t₂ - a) := by linarith [ht₁.1, ht₂.1]
      nlinarith
    · have hsum_le : (t₁ - a) + (t₂ - a) ≤ 2 * (c - a) := by linarith [ht₁.2, ht₂.2]
      have hm := mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hf''_pos.le)
      have hend' := hend hf''_pos
      linarith
  have hnonpos :
      Optimization.quadraticModel f0 g H μk (projGradPath lk uk μk g t₂) -
        Optimization.quadraticModel f0 g H μk (projGradPath lk uk μk g t₁) ≤ 0 := by
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht₁₂) hlin
  linarith

private lemma gcpSearchList_spec {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) :
    ∀ (ts : List ℝ) (hne : ts ≠ []),
      ts.SortedLT → 0 ≤ ts.head hne →
      (∀ i : Fin d, projGradCoordBreak lk uk μk g i < ts.head hne ∨
        projGradCoordBreak lk uk μk g i ∈ ts) →
      let tc := gcpSearchList lk uk μk g H ts
      ts.head hne ≤ tc ∧ tc ≤ ts.getLast hne ∧
        AntitoneOn (fun t ↦ Optimization.quadraticModel f0 g H μk (projGradPath lk uk μk g t))
          (Set.Icc (ts.head hne) tc) ∧
        ((tc = ts.getLast hne ∧ ∀ i : Fin d, projGradCoordBreak lk uk μk g i ≤ tc) ∨
          ∃ a b : ℝ, 0 ≤ a ∧ a ≤ tc ∧ tc < b ∧
            (∀ i : Fin d, ¬ (a < projGradCoordBreak lk uk μk g i ∧
              projGradCoordBreak lk uk μk g i < b)) ∧
            projGradPath lk uk μk g tc =
              projGradPath lk uk μk g a + (tc - a) • projGradSegDir lk uk μk g b ∧
            (∀ i : Fin d, g i ≠ 0 → tc < projGradCoordBreak lk uk μk g i →
              projGradSegDir lk uk μk g b i = -g i) ∧
            0 ≤ ⟪g + H (projGradPath lk uk μk g tc - μk),
              projGradSegDir lk uk μk g b⟫_ℝ)
  | [], hne, _, _, _ => (hne rfl).elim
  | [a], _, _, _, hcov => by
    refine ⟨le_rfl, le_rfl, fun x hx y hy hxy ↦ ?_, Or.inl ⟨rfl, fun i ↦ ?_⟩⟩
    · have hxa : x = a := le_antisymm hx.2 hx.1
      have hya : y = a := le_antisymm hy.2 hy.1
      rw [hxa, hya]
    · rcases hcov i with hlt | hmem
      · exact hlt.le
      · rw [List.mem_singleton] at hmem; exact hmem.le
  | a :: b :: rest, hne, hsort, h0, hcov => by
    rw [List.head_cons] at h0 hcov
    rw [List.head_cons]
    have hsort_cons := List.sortedLT_cons.mp hsort
    have hab : a < b := hsort_cons.1 b List.mem_cons_self
    have hb_sort : (b :: rest).SortedLT := hsort_cons.2
    have hb_ne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have ha_le_last : a ≤ (a :: b :: rest).getLast hne :=
      (hsort_cons.1 _ (by simp [List.getLast_mem hb_ne])).le
    have hno : ∀ i : Fin d, ¬ (a < projGradCoordBreak lk uk μk g i ∧
        projGradCoordBreak lk uk μk g i < b) := by
      intro i ⟨hai, hib⟩
      rcases hcov i with hlt | hmem
      · linarith
      · rcases List.mem_cons.mp hmem with rfl | hmem_b
        · linarith
        · rcases List.mem_cons.mp hmem_b with rfl | hmem_r
          · linarith
          · linarith [(List.sortedLT_cons.mp hb_sort).1 _ hmem_r]
    have hdir_neg : ∀ {t : ℝ}, a ≤ t → ∀ i : Fin d,
        g i ≠ 0 → t < projGradCoordBreak lk uk μk g i →
        projGradSegDir lk uk μk g b i = -g i := fun hat i hgi hti ↦ by
      have hbi : b ≤ projGradCoordBreak lk uk μk g i := by
        by_contra hlt
        exact hno i ⟨lt_of_le_of_lt hat hti, not_le.mp hlt⟩
      rw [projGradSegDir_apply]
      simp only [hgi, hbi, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    set v := projGradSegDir lk uk μk g b
    set f' := ⟪g + H (projGradPath lk uk μk g a - μk), v⟫_ℝ
    set f'' := ⟪v, H v⟫_ℝ
    set dt := b - a
    dsimp only [gcpSearchList]
    split_ifs with h1 h2
    · have hf'_nn : 0 ≤ f' := by
        rcases h1 with hpos | ⟨heq, _⟩
        · exact hpos.le
        · exact heq.ge
      refine ⟨le_rfl, ha_le_last, fun x hx y hy _ ↦ ?_, Or.inr ⟨a, b, h0, le_rfl, hab, hno,
          by simp, hdir_neg le_rfl, hf'_nn⟩⟩
      have hxa : x = a := le_antisymm hx.2 hx.1
      have hya : y = a := le_antisymm hy.2 hy.1
      rw [hxa, hya]
    · have hf'_neg : f' < 0 := by
        by_contra hnn
        rw [not_lt] at hnn
        rcases lt_or_eq_of_le hnn with hpos | heq
        · exact h1 (Or.inl hpos)
        · exact h1 (Or.inr ⟨heq.symm, h2.1.le⟩)
      have hs_pos : 0 < -f' / f'' := div_pos (neg_pos.mpr hf'_neg) h2.1
      set tc := a + -f' / f''
      have hatc : a ≤ tc := by linarith
      have htcb : tc < b := by dsimp only [tc]; linarith [h2.2]
      have htc_last : tc ≤ (a :: b :: rest).getLast hne := by
        change tc ≤ (b :: rest).getLast hb_ne
        exact htcb.le.trans (sortedLT_head_le_getLast hb_ne hb_sort)
      have hanti := antitoneOn_quadraticModel_seg hlu f0 g hH h0 hab htcb.le hno hf'_neg.le
        fun _ ↦ by
          have hta : tc - a = -f' / f'' := by dsimp only [tc]; ring
          change f' + f'' * (tc - a) ≤ 0
          rw [hta, mul_div_cancel₀ _ h2.1.ne']
          linarith
      have hpath_tc : projGradPath lk uk μk g tc = projGradPath lk uk μk g a + (tc - a) • v :=
        projGradPath_eq_add_smul_projGradSegDir hlu g h0 hab hno ⟨hatc, htcb.le⟩
      have hgrad_tc : 0 ≤ ⟪g + H (projGradPath lk uk μk g tc - μk), v⟫_ℝ := by
        have hsub : projGradPath lk uk μk g tc - μk =
            (projGradPath lk uk μk g a - μk) + (tc - a) • v := by
          rw [hpath_tc]; abel
        rw [hsub, map_add, map_smul, ← add_assoc, inner_add_left, inner_smul_left]
        have hsym : ⟪H v, v⟫_ℝ = f'' := hH v v
        have hta : tc - a = -f' / f'' := by dsimp only [tc]; ring
        rw [conj_trivial, hsym, hta]
        change 0 ≤ f' + -f' / f'' * f''
        rw [div_mul_cancel₀ _ h2.1.ne', add_neg_cancel]
      exact ⟨hatc, htc_last, hanti, Or.inr ⟨a, b, h0, hatc, htcb, hno, hpath_tc,
        hdir_neg hatc, hgrad_tc⟩⟩
    · have hb_cov : ∀ i : Fin d,
          projGradCoordBreak lk uk μk g i < b ∨ projGradCoordBreak lk uk μk g i ∈ b :: rest := by
        intro i
        rcases hcov i with hlt | hmem
        · exact Or.inl (hlt.trans hab)
        · rcases List.mem_cons.mp hmem with rfl | hmem_b
          · exact Or.inl hab
          · exact Or.inr hmem_b
      have ih := gcpSearchList_spec hlu f0 g hH (b :: rest) hb_ne hb_sort (h0.trans hab.le) hb_cov
      obtain ⟨hb_tc, htc_last, hanti_tail, hstop⟩ := ih
      have hf'_le : f' ≤ 0 := by
        by_contra hgt
        exact h1 (Or.inl (not_le.mp hgt))
      have hanti_ab := antitoneOn_quadraticModel_seg hlu f0 g hH h0 hab le_rfl hno hf'_le
        fun hf''_pos ↦ by
          have hdt_le : dt ≤ -f' / f'' := by
            by_contra hlt
            exact h2 ⟨hf''_pos, not_le.mp hlt⟩
          have hmul_le : dt * f'' ≤ -f' := (le_div_iff₀ hf''_pos).mp hdt_le
          change f' + f'' * dt ≤ 0
          linarith
      refine ⟨hab.le.trans hb_tc, htc_last, antitoneOn_Icc_trans hab.le hb_tc hanti_ab hanti_tail,
        hstop⟩

private lemma projGradBreakpoints_spec_hyps {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (g : EuclideanSpace ℝ (Fin d)) :
    (projGradBreakpoints lk uk μk g).SortedLT ∧
      0 ≤ (projGradBreakpoints lk uk μk g).head (projGradBreakpoints_ne_nil lk uk μk g) ∧
      ∀ i : Fin d, projGradCoordBreak lk uk μk g i <
        (projGradBreakpoints lk uk μk g).head (projGradBreakpoints_ne_nil lk uk μk g) ∨
        projGradCoordBreak lk uk μk g i ∈ projGradBreakpoints lk uk μk g :=
  ⟨projGradBreakpoints_sortedLT lk uk μk g,
    by rw [projGradBreakpoints_head_eq_zero hlu g],
    fun i ↦ Or.inr (projGradCoordBreak_mem_projGradBreakpoints lk uk μk g i)⟩

/-- `generalizedCauchyParam` is nonnegative whenever `μk ∈ [μl, μu]` and `0 ≤ Δ`. -/
theorem generalizedCauchyParam_nonneg {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) :
    0 ≤ generalizedCauchyParam μl μu μk Δ g H := by
  have hr : 0 ≤ Δ / Real.sqrt (max d 1 : ℝ) := div_nonneg hΔ (Real.sqrt_nonneg _)
  have hlu := lInfTrustBox_le hμk hr
  obtain ⟨hsort, h0, hcov⟩ := projGradBreakpoints_spec_hyps hlu g
  have hspec := (gcpSearchList_spec hlu 0 g hH _ (projGradBreakpoints_ne_nil _ _ μk g) hsort h0
    hcov).1
  rwa [projGradBreakpoints_head_eq_zero hlu g] at hspec

/-- The generalized Cauchy point belongs to the trust-region constraint set `C_Δ`. -/
theorem generalizedCauchyPoint_mem_trustRegionSet {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (g : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    generalizedCauchyPoint μl μu μk Δ g H ∈
      trustRegionSet (Optimization.euclideanBox μl μu) μk Δ := by
  set r := Δ / Real.sqrt (max d 1 : ℝ)
  have hr : 0 ≤ r := div_nonneg hΔ (Real.sqrt_nonneg _)
  have hlu := lInfTrustBox_le hμk hr
  have hbox : ∀ i, (lInfTrustBox μl μu μk r).1 i ≤ (lInfTrustBox μl μu μk r).2 i :=
    fun i ↦ (hlu i).1.trans (hlu i).2
  rw [generalizedCauchyPoint_def]
  exact euclideanBox_lInfTrustBox_subset_trustRegionSet μl μu μk hΔ rfl
    (projGradPath_mem hbox μk g _)

/-- Along the `ℓ^∞`-projected gradient path up to the generalized Cauchy parameter `t_c`, the
symmetric quadratic model is antitone (nonincreasing). -/
theorem antitoneOn_quadraticModel_projGradPath {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) :
    AntitoneOn
      (fun t ↦ Optimization.quadraticModel f0 g H μk
        (projGradPath
          (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).1
          (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).2 μk g t))
      (Set.Icc 0 (generalizedCauchyParam μl μu μk Δ g H)) := by
  have hr : 0 ≤ Δ / Real.sqrt (max d 1 : ℝ) := div_nonneg hΔ (Real.sqrt_nonneg _)
  have hlu := lInfTrustBox_le hμk hr
  obtain ⟨hsort, h0, hcov⟩ := projGradBreakpoints_spec_hyps hlu g
  have hspec := (gcpSearchList_spec hlu f0 g hH _ (projGradBreakpoints_ne_nil _ _ μk g)
    hsort h0 hcov).2.2.1
  rwa [projGradBreakpoints_head_eq_zero hlu g] at hspec

/-- First-order stopping characterization at `t_c = generalizedCauchyParam`: either `t_c` reaches
the final breakpoint (so all coordinate breakpoints are `≤ t_c`), or `t_c` lies in a
breakpoint-free segment `[a, b)` where the directional derivative along `projGradSegDir` is
nonnegative. -/
theorem generalizedCauchyParam_stopping {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) :
    let box := lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))
    let tc := generalizedCauchyParam μl μu μk Δ g H
    let ts := projGradBreakpoints box.1 box.2 μk g
    (tc = ts.getLast (projGradBreakpoints_ne_nil box.1 box.2 μk g) ∧
      ∀ i : Fin d, projGradCoordBreak box.1 box.2 μk g i ≤ tc) ∨
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ tc ∧ tc < b ∧
      (∀ i : Fin d, ¬ (a < projGradCoordBreak box.1 box.2 μk g i ∧
        projGradCoordBreak box.1 box.2 μk g i < b)) ∧
      projGradPath box.1 box.2 μk g tc =
        projGradPath box.1 box.2 μk g a + (tc - a) • projGradSegDir box.1 box.2 μk g b ∧
      (∀ i : Fin d, g i ≠ 0 → tc < projGradCoordBreak box.1 box.2 μk g i →
        projGradSegDir box.1 box.2 μk g b i = -g i) ∧
      0 ≤ ⟪g + H (projGradPath box.1 box.2 μk g tc - μk),
        projGradSegDir box.1 box.2 μk g b⟫_ℝ := by
  have hr : 0 ≤ Δ / Real.sqrt (max d 1 : ℝ) := div_nonneg hΔ (Real.sqrt_nonneg _)
  have hlu := lInfTrustBox_le hμk hr
  obtain ⟨hsort, h0, hcov⟩ := projGradBreakpoints_spec_hyps hlu g
  exact (gcpSearchList_spec hlu 0 g hH _ (projGradBreakpoints_ne_nil _ _ μk g) hsort h0
    hcov).2.2.2

/-! ### Curvature constant and `(AT6)` fraction of Cauchy decrease -/

/-- For a symmetric quadratic model `m_k = quadraticModel f0 g H μk` on a box containing `μk`
with `0 ≤ Δ`, the trust-region curvature bound `betaCurvature` equals `1 + ‖H‖`. -/
theorem betaCurvature_quadraticModel_eq {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric) :
    betaCurvature (Optimization.euclideanBox μl μu)
      (Optimization.quadraticModel f0 g H μk) μk Δ = 1 + ‖H‖ := by
  rw [betaCurvature_def]
  have hμk_tr : μk ∈ trustRegionSet (Optimization.euclideanBox μl μu) μk Δ :=
    ⟨hμk, by simpa [dist_self] using hΔ⟩
  have him : (fun x ↦ ‖Optimization.gradHessian (Optimization.quadraticModel f0 g H μk) x‖) ''
      trustRegionSet (Optimization.euclideanBox μl μu) μk Δ = {‖H‖} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [Optimization.gradHessian_quadraticModel f0 g hH μk x]
    · rintro rfl
      exact ⟨μk, hμk_tr, by rw [Optimization.gradHessian_quadraticModel f0 g hH μk μk]⟩
  rw [him, csSup_singleton]

/-- The generalized Cauchy fraction constant `1 / (4 * (max d 1 : ℝ) ^ 2)` belongs to `(0, 1)`. -/
theorem cauchyDecrease_const_mem_Ioo (d : ℕ) :
    (1 / (4 * (max d 1 : ℝ) ^ 2) : ℝ) ∈ Set.Ioo 0 1 := by
  have hD : (1 : ℝ) ≤ (max d 1 : ℝ) := le_max_right (d : ℝ) 1
  have hden : (4 : ℝ) ≤ 4 * (max d 1 : ℝ) ^ 2 := by nlinarith
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma projGradCoordBreak_le_outer {d : ℕ} {μl μu lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ i, μl i ≤ lk i ∧ lk i ≤ μk i ∧ μk i ≤ uk i ∧ uk i ≤ μu i)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    projGradCoordBreak lk uk μk g i ≤ projGradCoordBreak μl μu μk g i := by
  rw [projGradCoordBreak_def, projGradCoordBreak_def]
  rcases lt_trichotomy (g i) 0 with hneg | hzero | hpos
  · have hno : ¬ 0 < g i := not_lt.mpr hneg.le
    simp only [hno, ↓reduceIte, hneg]
    rw [← neg_div_neg_eq (μk i - uk i) (g i), ← neg_div_neg_eq (μk i - μu i) (g i)]
    exact div_le_div_of_nonneg_right (by linarith [(hsub i).2.2.2]) (neg_pos.mpr hneg).le
  · simp [hzero]
  · simp only [hpos, ↓reduceIte]
    exact div_le_div_of_nonneg_right (by linarith [(hsub i).1]) hpos.le

private lemma projGradCoordBreak_lt_outer_eq {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin d)) {i : Fin d}
    (hlt : projGradCoordBreak (lInfTrustBox μl μu μk r).1 (lInfTrustBox μl μu μk r).2 μk g i <
      projGradCoordBreak μl μu μk g i) :
    g i ≠ 0 ∧ 0 < projGradCoordBreak (lInfTrustBox μl μu μk r).1
        (lInfTrustBox μl μu μk r).2 μk g i ∧
      projGradCoordBreak (lInfTrustBox μl μu μk r).1 (lInfTrustBox μl μu μk r).2 μk g i *
        |g i| = r := by
  simp only [projGradCoordBreak_def, lInfTrustBox_def] at hlt ⊢
  rcases lt_trichotomy (g i) 0 with hneg | hzero | hpos
  · have hno : ¬ 0 < g i := not_lt.mpr hneg.le
    simp only [hno, ↓reduceIte, hneg] at hlt ⊢
    have huk : min (μu i) (μk i + r) < μu i := by
      by_contra hge
      rw [not_lt] at hge
      rw [le_antisymm (min_le_left _ _) hge] at hlt
      exact lt_irrefl _ hlt
    have heq : min (μu i) (μk i + r) = μk i + r := by
      rcases min_cases (μu i) (μk i + r) with h1 | h2
      · linarith
      · exact h2.1
    rw [heq, show μk i - (μk i + r) = -r by ring]
    refine ⟨hneg.ne, div_pos_of_neg_of_neg (neg_lt_zero.mpr hr) hneg, ?_⟩
    rw [abs_of_neg hneg, div_mul_eq_mul_div, neg_mul_neg, mul_div_cancel_right₀ _ hneg.ne]
  · simp [hzero] at hlt
  · simp only [hpos, ↓reduceIte] at hlt ⊢
    have hlk : μl i < max (μl i) (μk i - r) := by
      by_contra hle
      rw [not_lt] at hle
      rw [le_antisymm hle (le_max_left _ _)] at hlt
      exact lt_irrefl _ hlt
    have heq : max (μl i) (μk i - r) = μk i - r := by
      rcases max_cases (μl i) (μk i - r) with h1 | h2
      · linarith
      · exact h2.1
    rw [heq, show μk i - (μk i - r) = r by ring, abs_of_pos hpos]
    exact ⟨hpos.ne', div_pos hr hpos, div_mul_cancel₀ _ hpos.ne'⟩

private lemma quadraticModel_path_decrease_of_le {d : ℕ} {lk uk : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i)
    (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 ≤ t) (htb : t ≤ 1 / (1 + ‖H‖)) :
    let path := projGradPath lk uk μk g;
    let mk := Optimization.quadraticModel f0 g H μk;
    let step := path t - μk;
    -⟪g, step⟫_ℝ = ∑ i : Fin d, min t (projGradCoordBreak lk uk μk g i) * g i ^ 2 ∧
      ‖step‖ ^ 2 ≤ t * (-⟪g, step⟫_ℝ) ∧
      (1 / 2 : ℝ) * (-⟪g, step⟫_ℝ) ≤ mk μk - mk (path t) ∧
      (1 / 2 : ℝ) * (1 + ‖H‖) * ‖step‖ ^ 2 ≤ mk μk - mk (path t) := by
  intro path mk step
  have hstep_coord : ∀ i : Fin d, step i = -(min t (projGradCoordBreak lk uk μk g i)) * g i :=
    fun i ↦ by
      dsimp only [step, path]
      rw [PiLp.sub_apply, projGradPath_apply_eq hlu g ht i]
      ring
  have hneg_inner : -⟪g, step⟫_ℝ =
      ∑ i : Fin d, min t (projGradCoordBreak lk uk μk g i) * g i ^ 2 := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hstep_coord i, RCLike.inner_apply, conj_trivial]
    ring
  have hnorm_le : ‖step‖ ^ 2 ≤ t * (-⟪g, step⟫_ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, hneg_inner, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hstep_coord i]
    have hmin_nn : 0 ≤ min t (projGradCoordBreak lk uk μk g i) :=
      le_min ht (projGradCoordBreak_nonneg hlu g i)
    have hmin_le : min t (projGradCoordBreak lk uk μk g i) ≤ t := min_le_left _ _
    have hsq : min t (projGradCoordBreak lk uk μk g i) ^ 2 ≤
        t * min t (projGradCoordBreak lk uk μk g i) := by nlinarith
    calc (-min t (projGradCoordBreak lk uk μk g i) * g i) ^ 2
        = min t (projGradCoordBreak lk uk μk g i) ^ 2 * g i ^ 2 := by ring
      _ ≤ t * min t (projGradCoordBreak lk uk μk g i) * g i ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = t * (min t (projGradCoordBreak lk uk μk g i) * g i ^ 2) := by ring
  have hβ_pos : (0 : ℝ) < 1 + ‖H‖ := by linarith [norm_nonneg H]
  have hcurv : ⟪step, H step⟫_ℝ ≤ (1 + ‖H‖) * ‖step‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm step (H step))
    have h2 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm H step) (norm_nonneg step)
    calc ⟪step, H step⟫_ℝ ≤ ‖step‖ * (‖H‖ * ‖step‖) := h1.trans h2
      _ = ‖H‖ * ‖step‖ ^ 2 := by ring
      _ ≤ (1 + ‖H‖) * ‖step‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hmk_diff : mk μk - mk (path t) = -⟪g, step⟫_ℝ - (1 / 2 : ℝ) * ⟪step, H step⟫_ℝ := by
    dsimp only [mk, step]
    rw [Optimization.quadraticModel_self, Optimization.quadraticModel_def]
    ring
  have hβ_step : (1 + ‖H‖) * ‖step‖ ^ 2 ≤ -⟪g, step⟫_ℝ := by
    have htβ : (1 + ‖H‖) * t ≤ 1 := by
      calc (1 + ‖H‖) * t ≤ (1 + ‖H‖) * (1 / (1 + ‖H‖)) :=
            mul_le_mul_of_nonneg_left htb hβ_pos.le
        _ = 1 := mul_one_div_cancel hβ_pos.ne'
    have hnn_inn : 0 ≤ -⟪g, step⟫_ℝ := by
      rw [hneg_inner]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (le_min ht (projGradCoordBreak_nonneg hlu g i)) (sq_nonneg _)
    calc (1 + ‖H‖) * ‖step‖ ^ 2
        ≤ (1 + ‖H‖) * (t * (-⟪g, step⟫_ℝ)) := mul_le_mul_of_nonneg_left hnorm_le hβ_pos.le
      _ = ((1 + ‖H‖) * t) * (-⟪g, step⟫_ℝ) := by ring
      _ ≤ 1 * (-⟪g, step⟫_ℝ) := mul_le_mul_of_nonneg_right htβ hnn_inn
      _ = -⟪g, step⟫_ℝ := one_mul _
  have hhalf_inn : (1 / 2 : ℝ) * (-⟪g, step⟫_ℝ) ≤ mk μk - mk (path t) := by linarith
  have hhalf_step : (1 / 2 : ℝ) * (1 + ‖H‖) * ‖step‖ ^ 2 ≤ mk μk - mk (path t) := by
    rw [mul_assoc]
    linarith
  exact ⟨hneg_inner, hnorm_le, hhalf_inn, hhalf_step⟩

private lemma critMeasure_quadraticModel_apply {d : ℕ} {μl μu : Fin d → ℝ}
    {μk g : EuclideanSpace ℝ (Fin d)} (hμk_lu : ∀ i, μl i ≤ μk i ∧ μk i ≤ μu i)
    {f0 : ℝ} {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hgrad : gradient (Optimization.quadraticModel f0 g H μk) μk = g) (i : Fin d) :
    critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk i =
      -(min 1 (projGradCoordBreak μl μu μk g i)) * g i := by
  rw [critMeasure_def, PiLp.sub_apply, hgrad]
  conv_lhs => rw [← one_smul ℝ g]
  change projGradPath μl μu μk g 1 i - μk i = _
  rw [projGradPath_apply_eq hμk_lu g zero_le_one i]
  ring

private lemma neg_inner_ge_mul_norm_crit_sq {d : ℕ} {μl μu lk uk : Fin d → ℝ}
    {μk g : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i) {f0 : ℝ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hgrad : gradient (Optimization.quadraticModel f0 g H μk) μk = g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq_of_lt : ∀ i : Fin d, projGradCoordBreak lk uk μk g i < t →
      projGradCoordBreak lk uk μk g i = projGradCoordBreak μl μu μk g i) :
    t * ‖critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk‖ ^ 2 ≤
      ∑ i : Fin d, min t (projGradCoordBreak lk uk μk g i) * g i ^ 2 := by
  have hμk_lu : ∀ i, μl i ≤ μk i ∧ μk i ≤ μu i :=
    fun i ↦ (Optimization.mem_euclideanBox_iff.mp hμk) i
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [critMeasure_quadraticModel_apply hμk_lu hgrad i]
  set τ := projGradCoordBreak lk uk μk g i
  set τ' := projGradCoordBreak μl μu μk g i
  have hτ_nn : 0 ≤ τ := projGradCoordBreak_nonneg hlu g i
  have hm1_nn : 0 ≤ min 1 τ' := le_min zero_le_one (projGradCoordBreak_nonneg hμk_lu g i)
  have hm1_le : min 1 τ' ≤ 1 := min_le_left _ _
  have hm1_sq : min 1 τ' ^ 2 ≤ min 1 τ' := by nlinarith
  have hmin_cmp : t * min 1 τ' ≤ min t τ := by
    rcases le_total t τ with hle | hlt
    · rw [min_eq_left hle]
      exact mul_le_of_le_one_right ht0 hm1_le
    · rw [min_eq_right hlt]
      rcases eq_or_lt_of_le hlt with h_eq | h_lt
      · subst h_eq
        exact mul_le_of_le_one_right ht0 hm1_le
      · have heq := heq_of_lt i h_lt
        have hτ1 : τ' ≤ 1 := by
          dsimp only [τ']
          rw [← heq]
          exact (le_of_lt h_lt).trans ht1
        rw [min_eq_right hτ1]
        dsimp only [τ, τ']
        rw [← heq]
        exact mul_le_of_le_one_left hτ_nn ht1
  calc t * (-min 1 τ' * g i) ^ 2
      = t * min 1 τ' ^ 2 * g i ^ 2 := by ring
    _ ≤ t * min 1 τ' * g i ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1_sq ht0) (sq_nonneg _)
    _ ≤ min t τ * g i ^ 2 := mul_le_mul_of_nonneg_right hmin_cmp (sq_nonneg _)

private lemma cauchyDecrease_interior_norm_le {d : ℕ} {μl μu lk uk : Fin d → ℝ}
    {μk g : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    (hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i) {f0 : ℝ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hgrad : gradient (Optimization.quadraticModel f0 g H μk) μk = g)
    {tc b : ℝ} (htc_nn : 0 ≤ tc) (htc_lt_one : tc < 1)
    (heq_of_le : ∀ i : Fin d, projGradCoordBreak lk uk μk g i ≤ tc →
      projGradCoordBreak lk uk μk g i = projGradCoordBreak μl μu μk g i)
    (hdir : ∀ i : Fin d, g i ≠ 0 → tc < projGradCoordBreak lk uk μk g i →
      projGradSegDir lk uk μk g b i = -g i)
    (hgrad_v : 0 ≤ ⟪g + H (projGradPath lk uk μk g tc - μk), projGradSegDir lk uk μk g b⟫_ℝ) :
    ‖critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk‖ ≤
      (1 + ‖H‖) * ‖projGradPath lk uk μk g tc - μk‖ := by
  have hμk_lu : ∀ i, μl i ≤ μk i ∧ μk i ≤ μu i :=
    fun i ↦ (Optimization.mem_euclideanBox_iff.mp hμk) i
  set v := projGradSegDir lk uk μk g b
  set d_tc := projGradPath lk uk μk g tc - μk
  set χm := critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk
  have hv_norm_le : ‖v‖ ≤ ‖H‖ * ‖d_tc‖ := by
    have hv_sq : ‖v‖ ^ 2 = -⟪g, v⟫_ℝ := by
      rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      dsimp only [v]
      rw [projGradSegDir_apply]
      split_ifs <;> ring
    have hv_inner : ‖v‖ ^ 2 ≤ ⟪H d_tc, v⟫_ℝ := by
      rw [hv_sq]
      rw [inner_add_left] at hgrad_v
      linarith
    have hcs : ⟪H d_tc, v⟫_ℝ ≤ ‖H‖ * ‖d_tc‖ * ‖v‖ := by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (H d_tc) v)
      have h2 := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm H d_tc) (norm_nonneg v)
      exact h1.trans h2
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; exact mul_nonneg (norm_nonneg H) (norm_nonneg d_tc)
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      exact le_of_mul_le_mul_right (by linarith : ‖v‖ * ‖v‖ ≤ (‖H‖ * ‖d_tc‖) * ‖v‖) hv_pos
  have hχ_sq : ‖χm‖ ^ 2 ≤ ‖d_tc‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hχi : χm i = -(min 1 (projGradCoordBreak μl μu μk g i)) * g i :=
      critMeasure_quadraticModel_apply hμk_lu hgrad i
    have hdi : d_tc i = -(min tc (projGradCoordBreak lk uk μk g i)) * g i := by
      dsimp only [d_tc]
      rw [PiLp.sub_apply, projGradPath_apply_eq hlu g htc_nn i]
      ring
    rw [hχi]
    rcases le_or_gt (projGradCoordBreak lk uk μk g i) tc with hle_tc | hlt_tc
    · have heq := heq_of_le i hle_tc
      have hle1 : projGradCoordBreak μl μu μk g i ≤ 1 := by
        rw [← heq]; exact hle_tc.trans htc_lt_one.le
      rw [hdi, min_eq_right hle1, min_eq_right hle_tc, heq]
      linarith [sq_nonneg (v i)]
    · by_cases hg : g i = 0
      · simp only [hg, mul_zero]
        nlinarith [sq_nonneg (v i), sq_nonneg (d_tc i)]
      · have hv_eq : v i = -g i := hdir i hg hlt_tc
        have hmin_nn : 0 ≤ min 1 (projGradCoordBreak μl μu μk g i) :=
          le_min zero_le_one (projGradCoordBreak_nonneg hμk_lu g i)
        have hmin_sq : min 1 (projGradCoordBreak μl μu μk g i) ^ 2 ≤ 1 := by
          have hm := min_le_left (1 : ℝ) (projGradCoordBreak μl μu μk g i)
          nlinarith
        calc (-min 1 (projGradCoordBreak μl μu μk g i) * g i) ^ 2
            = min 1 (projGradCoordBreak μl μu μk g i) ^ 2 * g i ^ 2 := by ring
          _ ≤ 1 * g i ^ 2 := mul_le_mul_of_nonneg_right hmin_sq (sq_nonneg _)
          _ = v i ^ 2 := by rw [hv_eq]; ring
          _ ≤ d_tc i ^ 2 + v i ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have hsq : ‖χm‖ ^ 2 ≤ ((1 + ‖H‖) * ‖d_tc‖) ^ 2 := by
    have hvs : ‖v‖ ^ 2 ≤ (‖H‖ * ‖d_tc‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_norm_le 2
    have h1 : 1 + ‖H‖ ^ 2 ≤ (1 + ‖H‖) ^ 2 := by nlinarith [norm_nonneg H]
    calc ‖χm‖ ^ 2 ≤ ‖d_tc‖ ^ 2 + (‖H‖ * ‖d_tc‖) ^ 2 := by linarith
      _ = (1 + ‖H‖ ^ 2) * ‖d_tc‖ ^ 2 := by ring
      _ ≤ (1 + ‖H‖) ^ 2 * ‖d_tc‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ((1 + ‖H‖) * ‖d_tc‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (by linarith [norm_nonneg H]) (norm_nonneg _))

private lemma cauchyDecrease_nonempty_S {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    {Δ : ℝ} (hΔ : 0 < Δ) (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    {checkμ : EuclideanSpace ℝ (Fin d)}
    (hle : Optimization.quadraticModel f0 g H μk checkμ ≤
      Optimization.quadraticModel f0 g H μk (generalizedCauchyPoint μl μu μk Δ g H))
    (hS : (Finset.univ.filter fun i : Fin d ↦
      projGradCoordBreak (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).1
          (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).2 μk g i <
        projGradCoordBreak μl μu μk g i ∧
      projGradCoordBreak (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).1
          (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).2 μk g i ≤
        min (generalizedCauchyParam μl μu μk Δ g H) 1).Nonempty) :
    (1 / (4 * (max d 1 : ℝ) ^ 2) : ℝ) *
        ‖critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk‖ *
        min (‖critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk‖ /
          betaCurvature (Optimization.euclideanBox μl μu)
            (Optimization.quadraticModel f0 g H μk) μk Δ) Δ ≤
      Optimization.quadraticModel f0 g H μk μk -
        Optimization.quadraticModel f0 g H μk checkμ := by
  classical
  set mk := Optimization.quadraticModel f0 g H μk
  set D : ℝ := (max d 1 : ℝ)
  set r : ℝ := Δ / Real.sqrt D
  set lk := (lInfTrustBox μl μu μk r).1
  set uk := (lInfTrustBox μl μu μk r).2
  set tc := generalizedCauchyParam μl μu μk Δ g H
  set βk := betaCurvature (Optimization.euclideanBox μl μu) mk μk Δ
  set χm := critMeasure mk μl μu μk
  set κ : ℝ := 1 / (4 * D ^ 2)
  have hD_ge : 1 ≤ D := le_max_right (d : ℝ) 1
  have hD_pos : 0 < D := by linarith
  have hr_pos : 0 < r := div_pos hΔ (Real.sqrt_pos.mpr hD_pos)
  have hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i := lInfTrustBox_le hμk hr_pos.le
  have hsub : ∀ i, μl i ≤ lk i ∧ lk i ≤ μk i ∧ μk i ≤ uk i ∧ uk i ≤ μu i := fun i ↦
    ⟨by dsimp only [lk]; rw [lInfTrustBox_def]; exact le_max_left _ _, (hlu i).1, (hlu i).2,
      by dsimp only [uk]; rw [lInfTrustBox_def]; exact min_le_left _ _⟩
  have hτ_le : ∀ i, projGradCoordBreak lk uk μk g i ≤ projGradCoordBreak μl μu μk g i :=
    projGradCoordBreak_le_outer hsub g
  have hβ_eq : βk = 1 + ‖H‖ := betaCurvature_quadraticModel_eq hμk hΔ.le f0 g hH
  have hβ_pos : 0 < βk := by rw [hβ_eq]; linarith [norm_nonneg H]
  have hgrad : gradient mk μk = g := by
    dsimp only [mk]
    rw [Optimization.gradient_quadraticModel f0 g hH μk μk, sub_self, map_zero, add_zero]
  have htc_nn : 0 ≤ tc := generalizedCauchyParam_nonneg hμk hΔ.le g hH
  have hanti := antitoneOn_quadraticModel_projGradPath hμk hΔ.le f0 g hH
  have hpath_le : ∀ {t : ℝ}, 0 ≤ t → t ≤ tc →
      mk (generalizedCauchyPoint μl μu μk Δ g H) ≤ mk (projGradPath lk uk μk g t) :=
    fun ht0 httc ↦ hanti ⟨ht0, httc⟩ ⟨htc_nn, le_rfl⟩ httc
  let S := Finset.univ.filter fun i : Fin d ↦
    projGradCoordBreak lk uk μk g i < projGradCoordBreak μl μu μk g i ∧
      projGradCoordBreak lk uk μk g i ≤ min tc 1
  set tr := S.inf' hS (projGradCoordBreak lk uk μk g)
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hS (projGradCoordBreak lk uk μk g)
  have hi₀_flt := (Finset.mem_filter.mp hi₀_mem).2
  obtain ⟨_, htr_pos, htr_r⟩ := projGradCoordBreak_lt_outer_eq hr_pos g hi₀_flt.1
  have htr_eq : tr = projGradCoordBreak lk uk μk g i₀ := hi₀_eq
  change 0 < projGradCoordBreak lk uk μk g i₀ at htr_pos
  change projGradCoordBreak lk uk μk g i₀ * |g i₀| = r at htr_r
  rw [← htr_eq] at htr_pos htr_r
  have htr_tc : tr ≤ tc := htr_eq ▸ hi₀_flt.2.trans (min_le_left _ _)
  have htr_one : tr ≤ 1 := htr_eq ▸ hi₀_flt.2.trans (min_le_right _ _)
  have heq_of_lt_tr : ∀ {t : ℝ}, t ≤ tr → ∀ i : Fin d,
      projGradCoordBreak lk uk μk g i < t →
      projGradCoordBreak lk uk μk g i = projGradCoordBreak μl μu μk g i := by
    intro t htt i hlt
    by_contra hne
    have hlt' : projGradCoordBreak lk uk μk g i < projGradCoordBreak μl μu μk g i :=
      lt_of_le_of_ne (hτ_le i) hne
    have hmem : i ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hlt', ((le_of_lt hlt).trans htt).trans (le_min htr_tc htr_one)⟩
    linarith [Finset.inf'_le (projGradCoordBreak lk uk μk g) hmem]
  rcases le_or_gt (1 / βk) tr with hβ_tr | htr_β
  · set t := 1 / βk
    have ht0 : 0 ≤ t := (one_div_pos.mpr hβ_pos).le
    have hdec := quadraticModel_path_decrease_of_le hlu f0 g H ht0 (hβ_eq ▸ le_rfl)
    have hchi := neg_inner_ge_mul_norm_crit_sq hμk hlu hgrad ht0 (hβ_tr.trans htr_one)
      (heq_of_lt_tr hβ_tr)
    rw [← hdec.1] at hchi
    have hstep : (1 / 2 : ℝ) * (t * ‖χm‖ ^ 2) ≤ mk μk - mk checkμ :=
      (mul_le_mul_of_nonneg_left hchi (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (hdec.2.2.1.trans (sub_le_sub_left (hle.trans (hpath_le ht0 (hβ_tr.trans htr_tc))) _))
    have hκ_half : κ ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith : (2 : ℝ) ≤ 4 * D ^ 2)
    have hmin_nn : 0 ≤ min (‖χm‖ / βk) Δ := le_min (div_nonneg (norm_nonneg _) hβ_pos.le) hΔ.le
    calc κ * ‖χm‖ * min (‖χm‖ / βk) Δ
        ≤ (1 / 2 : ℝ) * ‖χm‖ * min (‖χm‖ / βk) Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_half (norm_nonneg _)) hmin_nn
      _ ≤ (1 / 2 : ℝ) * ‖χm‖ * (‖χm‖ / βk) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _))
      _ = (1 / 2 : ℝ) * (t * ‖χm‖ ^ 2) := by dsimp only [t]; ring
      _ ≤ mk μk - mk checkμ := hstep
  · have hdec_all := quadraticModel_path_decrease_of_le hlu f0 g H htr_pos.le (hβ_eq ▸ htr_β.le)
    have hchi := neg_inner_ge_mul_norm_crit_sq hμk hlu hgrad htr_pos.le htr_one
      (heq_of_lt_tr le_rfl)
    rw [← hdec_all.1] at hchi
    set A := -⟪g, projGradPath lk uk μk g tr - μk⟫_ℝ
    have hA_nn : 0 ≤ A := (mul_nonneg htr_pos.le (sq_nonneg _)).trans hchi
    have hterm_le : tr * g i₀ ^ 2 ≤ A := by
      dsimp only [A]
      rw [hdec_all.1]
      have hle_sum : min tr (projGradCoordBreak lk uk μk g i₀) * g i₀ ^ 2 ≤
          ∑ i : Fin d, min tr (projGradCoordBreak lk uk μk g i) * g i ^ 2 :=
        Finset.single_le_sum (fun i _ ↦
          mul_nonneg (le_min htr_pos.le (projGradCoordBreak_nonneg hlu g i)) (sq_nonneg _))
          (Finset.mem_univ i₀)
      rwa [← htr_eq, min_self] at hle_sum
    have hA_r : r ^ 2 / tr ≤ A := by
      rw [div_le_iff₀ htr_pos]
      have hmul : r ^ 2 = tr * (tr * g i₀ ^ 2) := by
        calc r ^ 2 = (tr * |g i₀|) ^ 2 := by rw [htr_r]
          _ = tr * (tr * g i₀ ^ 2) := by rw [mul_pow, sq_abs]; ring
      rw [hmul]
      exact (mul_le_mul_of_nonneg_left hterm_le htr_pos.le).trans_eq (mul_comm _ _)
    have hA_sq : (r * ‖χm‖) ^ 2 ≤ A ^ 2 := by
      calc (r * ‖χm‖) ^ 2 = (tr * ‖χm‖ ^ 2) * (r ^ 2 / tr) := by field_simp [htr_pos.ne']
        _ ≤ A * A := mul_le_mul hchi hA_r (div_nonneg (sq_nonneg _) htr_pos.le) hA_nn
        _ = A ^ 2 := (sq A).symm
    have hA_ge : r * ‖χm‖ ≤ A := le_of_sq_le_sq hA_sq hA_nn
    have hdiff_ge : (1 / 2 : ℝ) * (r * ‖χm‖) ≤ mk μk - mk checkμ :=
      (mul_le_mul_of_nonneg_left hA_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (hdec_all.2.2.1.trans (sub_le_sub_left (hle.trans (hpath_le htr_pos.le htr_tc)) _))
    have hκ_le_r : κ ≤ 1 / (2 * Real.sqrt D) := by
      have hsqrt_le : Real.sqrt D ≤ D :=
        le_of_sq_le_sq (by rw [Real.sq_sqrt hD_pos.le]; nlinarith) hD_pos.le
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hD_pos))
        (by nlinarith [Real.sqrt_nonneg D])
    calc κ * ‖χm‖ * min (‖χm‖ / βk) Δ
        ≤ κ * ‖χm‖ * Δ := mul_le_mul_of_nonneg_left (min_le_right _ _)
            (mul_nonneg (div_nonneg one_pos.le (by positivity)) (norm_nonneg _))
      _ ≤ (1 / (2 * Real.sqrt D)) * ‖χm‖ * Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_le_r (norm_nonneg _)) hΔ.le
      _ = (1 / 2 : ℝ) * (r * ‖χm‖) := by dsimp only [r]; ring
      _ ≤ mk μk - mk checkμ := hdiff_ge

private lemma cauchyDecrease_empty_S {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    {Δ : ℝ} (hΔ : 0 < Δ) (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    {checkμ : EuclideanSpace ℝ (Fin d)}
    (hle : Optimization.quadraticModel f0 g H μk checkμ ≤
      Optimization.quadraticModel f0 g H μk (generalizedCauchyPoint μl μu μk Δ g H))
    (hS : (Finset.univ.filter fun i : Fin d ↦
      projGradCoordBreak (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).1
          (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).2 μk g i <
        projGradCoordBreak μl μu μk g i ∧
      projGradCoordBreak (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).1
          (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).2 μk g i ≤
        min (generalizedCauchyParam μl μu μk Δ g H) 1) = ∅) :
    (1 / (4 * (max d 1 : ℝ) ^ 2) : ℝ) *
        ‖critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk‖ *
        min (‖critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk‖ /
          betaCurvature (Optimization.euclideanBox μl μu)
            (Optimization.quadraticModel f0 g H μk) μk Δ) Δ ≤
      Optimization.quadraticModel f0 g H μk μk -
        Optimization.quadraticModel f0 g H μk checkμ := by
  classical
  set mk := Optimization.quadraticModel f0 g H μk
  set D : ℝ := (max d 1 : ℝ)
  set r : ℝ := Δ / Real.sqrt D
  set lk := (lInfTrustBox μl μu μk r).1
  set uk := (lInfTrustBox μl μu μk r).2
  set tc := generalizedCauchyParam μl μu μk Δ g H
  set βk := betaCurvature (Optimization.euclideanBox μl μu) mk μk Δ
  set χm := critMeasure mk μl μu μk
  set κ : ℝ := 1 / (4 * D ^ 2)
  have hD_ge : 1 ≤ D := le_max_right (d : ℝ) 1
  have hr_pos : 0 < r := div_pos hΔ (Real.sqrt_pos.mpr (by linarith))
  have hlu : ∀ i, lk i ≤ μk i ∧ μk i ≤ uk i := lInfTrustBox_le hμk hr_pos.le
  have hμk_lu : ∀ i, μl i ≤ μk i ∧ μk i ≤ μu i :=
    fun i ↦ (Optimization.mem_euclideanBox_iff.mp hμk) i
  have hsub : ∀ i, μl i ≤ lk i ∧ lk i ≤ μk i ∧ μk i ≤ uk i ∧ uk i ≤ μu i := fun i ↦
    ⟨by dsimp only [lk]; rw [lInfTrustBox_def]; exact le_max_left _ _, (hlu i).1, (hlu i).2,
      by dsimp only [uk]; rw [lInfTrustBox_def]; exact min_le_left _ _⟩
  have hτ_le : ∀ i, projGradCoordBreak lk uk μk g i ≤ projGradCoordBreak μl μu μk g i :=
    projGradCoordBreak_le_outer hsub g
  have hβ_eq : βk = 1 + ‖H‖ := betaCurvature_quadraticModel_eq hμk hΔ.le f0 g hH
  have hβ_ge : 1 ≤ βk := by rw [hβ_eq]; linarith [norm_nonneg H]
  have hβ_pos : 0 < βk := by linarith
  have hgrad : gradient mk μk = g := by
    dsimp only [mk]
    rw [Optimization.gradient_quadraticModel f0 g hH μk μk, sub_self, map_zero, add_zero]
  have htc_nn : 0 ≤ tc := generalizedCauchyParam_nonneg hμk hΔ.le g hH
  have hanti := antitoneOn_quadraticModel_projGradPath hμk hΔ.le f0 g hH
  have hκ_le_half : κ ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith : (2 : ℝ) ≤ 4 * D ^ 2)
  have hfrom_half_β : (1 / 2 : ℝ) * ‖χm‖ * (‖χm‖ / βk) ≤ mk μk - mk checkμ →
      κ * ‖χm‖ * min (‖χm‖ / βk) Δ ≤ mk μk - mk checkμ := fun h ↦ by
    have hmin_nn : 0 ≤ min (‖χm‖ / βk) Δ := le_min (div_nonneg (norm_nonneg _) hβ_pos.le) hΔ.le
    calc κ * ‖χm‖ * min (‖χm‖ / βk) Δ
        ≤ (1 / 2 : ℝ) * ‖χm‖ * min (‖χm‖ / βk) Δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_le_half (norm_nonneg _))
            hmin_nn
      _ ≤ (1 / 2 : ℝ) * ‖χm‖ * (‖χm‖ / βk) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _))
      _ ≤ mk μk - mk checkμ := h
  have heq_of_le : ∀ i : Fin d, projGradCoordBreak lk uk μk g i ≤ min tc 1 →
      projGradCoordBreak lk uk μk g i = projGradCoordBreak μl μu μk g i := by
    intro i hle_min
    by_contra hne
    have hmem : i ∈ Finset.univ.filter fun j : Fin d ↦
        projGradCoordBreak lk uk μk g j < projGradCoordBreak μl μu μk g j ∧
          projGradCoordBreak lk uk μk g j ≤ min tc 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hτ_le i) hne, hle_min⟩
    rw [hS] at hmem
    exact Finset.notMem_empty i hmem
  refine hfrom_half_β ?_
  rcases le_or_gt (1 / βk) (min tc 1) with hβ_min | hmin_β
  · set t := 1 / βk
    have ht0 : 0 ≤ t := (one_div_pos.mpr hβ_pos).le
    have httc : t ≤ tc := hβ_min.trans (min_le_left _ _)
    have hdec := quadraticModel_path_decrease_of_le hlu f0 g H ht0 (hβ_eq ▸ le_rfl)
    have hchi := neg_inner_ge_mul_norm_crit_sq hμk hlu hgrad ht0 (hβ_min.trans (min_le_right _ _))
      (fun i hlt ↦ heq_of_le i ((le_of_lt hlt).trans hβ_min))
    rw [← hdec.1] at hchi
    have hpath_le : mk (generalizedCauchyPoint μl μu μk Δ g H) ≤ mk (projGradPath lk uk μk g t) :=
      hanti ⟨ht0, httc⟩ ⟨htc_nn, le_rfl⟩ httc
    have hstep : (1 / 2 : ℝ) * (t * ‖χm‖ ^ 2) ≤ mk μk - mk checkμ :=
      (mul_le_mul_of_nonneg_left hchi (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (hdec.2.2.1.trans (sub_le_sub_left (hle.trans hpath_le) _))
    have hid : (1 / 2 : ℝ) * ‖χm‖ * (‖χm‖ / βk) = (1 / 2 : ℝ) * (t * ‖χm‖ ^ 2) := by
      dsimp only [t]; ring
    rwa [hid]
  · have hβ_le_one : 1 / βk ≤ 1 := div_le_one_of_le₀ hβ_ge hβ_pos.le
    have htc_lt_one : tc < 1 := by
      by_contra hge
      rw [not_lt] at hge
      rw [min_eq_right hge] at hmin_β
      linarith
    have htc_lt_β : tc < 1 / βk := by rwa [min_eq_left htc_lt_one.le] at hmin_β
    have hdec_all := quadraticModel_path_decrease_of_le hlu f0 g H htc_nn (hβ_eq ▸ htc_lt_β.le)
    have hdiff_ge_step : (1 / 2 : ℝ) * βk * ‖projGradPath lk uk μk g tc - μk‖ ^ 2 ≤
        mk μk - mk checkμ := by
      have h2 : (1 / 2 : ℝ) * βk * ‖projGradPath lk uk μk g tc - μk‖ ^ 2 ≤
          mk μk - mk (generalizedCauchyPoint μl μu μk Δ g H) := by
        rw [hβ_eq]; exact hdec_all.2.2.2
      exact h2.trans (sub_le_sub_left hle _)
    have hstop := generalizedCauchyParam_stopping hμk hΔ.le g hH
    dsimp only at hstop
    rcases hstop with ⟨_, hall⟩ | ⟨a, b, _, _, _, _, _, hdir, hgrad_v⟩
    · have hχ_eq : χm = projGradPath lk uk μk g tc - μk := by
        ext i
        rw [critMeasure_quadraticModel_apply hμk_lu hgrad i, PiLp.sub_apply,
          projGradPath_apply_eq hlu g htc_nn i]
        have hle_tc : projGradCoordBreak lk uk μk g i ≤ tc := hall i
        have heq := heq_of_le i (hle_tc.trans (le_min le_rfl htc_lt_one.le))
        have hle1 : projGradCoordBreak μl μu μk g i ≤ 1 := by
          rw [← heq]; exact hle_tc.trans htc_lt_one.le
        rw [min_eq_right hle1, min_eq_right hle_tc, heq]
        ring
      rw [← hχ_eq] at hdiff_ge_step
      have hdiv_le : ‖χm‖ ^ 2 / βk ≤ βk * ‖χm‖ ^ 2 := by
        rw [div_le_iff₀ hβ_pos]
        have h1_sq : (1 : ℝ) ≤ βk * βk := by nlinarith
        nlinarith [sq_nonneg ‖χm‖]
      have hχ_le : (1 / 2 : ℝ) * ‖χm‖ * (‖χm‖ / βk) ≤ (1 / 2 : ℝ) * βk * ‖χm‖ ^ 2 := by
        calc (1 / 2 : ℝ) * ‖χm‖ * (‖χm‖ / βk) = (1 / 2 : ℝ) * (‖χm‖ ^ 2 / βk) := by ring
          _ ≤ (1 / 2 : ℝ) * (βk * ‖χm‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          _ = (1 / 2 : ℝ) * βk * ‖χm‖ ^ 2 := by ring
      exact hχ_le.trans hdiff_ge_step
    · have hχ_le_βd := cauchyDecrease_interior_norm_le hμk hlu hgrad htc_nn htc_lt_one
        (fun i hle_tc ↦ heq_of_le i (hle_tc.trans (le_min le_rfl htc_lt_one.le))) hdir hgrad_v
      rw [← hβ_eq] at hχ_le_βd
      have hdiv_le : ‖χm‖ / βk ≤ ‖projGradPath lk uk μk g tc - μk‖ :=
        (div_le_iff₀ hβ_pos).mpr (hχ_le_βd.trans_eq (mul_comm _ _))
      have hsq_le : (‖χm‖ / βk) ^ 2 ≤ ‖projGradPath lk uk μk g tc - μk‖ ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hβ_pos.le) hdiv_le 2
      have hid : (1 / 2 : ℝ) * ‖χm‖ * (‖χm‖ / βk) = (1 / 2 : ℝ) * βk * (‖χm‖ / βk) ^ 2 := by
        field_simp [hβ_pos.ne']
      rw [hid]
      exact (mul_le_mul_of_nonneg_left hsq_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hβ_pos.le)).trans hdiff_ge_step

/-- **Fraction of Cauchy decrease `(AT6)`** for the Conn–Gould–Toint (1988) generalized Cauchy
point on the `ℓ^∞`-inscribed trust-region box: any candidate step `checkμ` with
`mk checkμ ≤ mk μc` satisfies `(AT6)` with `κ = 1 / (4 * (max d 1 : ℝ) ^ 2) ∈ (0, 1)`. -/
theorem cauchyDecrease_of_le_generalizedCauchyPoint {d : ℕ} {μl μu : Fin d → ℝ}
    {μk : EuclideanSpace ℝ (Fin d)} (hμk : μk ∈ Optimization.euclideanBox μl μu)
    {Δ : ℝ} (hΔ : 0 < Δ) (f0 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric)
    {checkμ : EuclideanSpace ℝ (Fin d)}
    (hle : Optimization.quadraticModel f0 g H μk checkμ ≤
      Optimization.quadraticModel f0 g H μk (generalizedCauchyPoint μl μu μk Δ g H)) :
    (1 / (4 * (max d 1 : ℝ) ^ 2) : ℝ) *
        ‖critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk‖ *
        min (‖critMeasure (Optimization.quadraticModel f0 g H μk) μl μu μk‖ /
          betaCurvature (Optimization.euclideanBox μl μu)
            (Optimization.quadraticModel f0 g H μk) μk Δ) Δ ≤
      Optimization.quadraticModel f0 g H μk μk -
        Optimization.quadraticModel f0 g H μk checkμ := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦
    projGradCoordBreak (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).1
        (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).2 μk g i <
      projGradCoordBreak μl μu μk g i ∧
    projGradCoordBreak (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).1
        (lInfTrustBox μl μu μk (Δ / Real.sqrt (max d 1 : ℝ))).2 μk g i ≤
      min (generalizedCauchyParam μl μu μk Δ g H) 1
  by_cases hS : S.Nonempty
  · exact cauchyDecrease_nonempty_S hμk hΔ f0 g hH hle hS
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    exact cauchyDecrease_empty_S hμk hΔ f0 g hH hle hS

end

end Papers.arxiv_2405_14827
