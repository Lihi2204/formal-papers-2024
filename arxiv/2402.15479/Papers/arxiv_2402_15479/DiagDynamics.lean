module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479,
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2402_15479.Defs
public import Papers.arxiv_2402_15479.Regions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Dynamics.Interval.Sharkovskii.Coppel

/-!
# Invariant Sets and Diagonal Dynamics on $M_0$

Formalization of Sections 3.2 and 3.3 (`arXiv:2402.15479v1`, lines 388–741) of U. R. Olimov and
U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator*.

## Main declarations

- `setMMinus`, `setMZero`, `setMPlus`, `isInvariantSet_setMMinus`, `isInvariantSet_setMZero`,
  `isInvariantSet_setMPlus`: invariant subsets $M_-$, $M_0$, $M_+$ of $\mathbb{R}^2_+$ for
  `opWSym θ L` (Lemma 4, lines 390–394).
- `diagMapF`, `opWSym_diag`, `LHat1`, `LHat2`, `fixedPoints_diagMapF_Ioi_case1`,
  `fixedPoints_diagMapF_Ioi_case2a`, `fixedPoints_diagMapF_Ioi_case2b`,
  `fixedPoints_diagMapF_Ioi_case3`: diagonal map $f(x) = L ((1 + x)/(1 + \theta + 2x))^2$
  (Eq. (3.4)) and fixed-point classification on $(0, \infty)$ (lines 410–423).
- `fixedPt_type_diagMapF_case1`, `fixedPt_type_diagMapF_case2a`, `fixedPt_type_diagMapF_case2b`,
  `fixedPt_type_diagMapF_case3`: hyperbolicity/stability of fixed points (Lemma 5).
- `no_periodicPt_ge_two_diagMapF`, `no_periodicPt_ge_two_opWSym_setMZero`: nonexistence of
  $p$-periodic points with $p \ge 2$ on $(0, \infty)$ and $M_0$ (Lemma 6, lines 595–610).
- `tendsto_iterate_diagMapF_case1`, `tendsto_iterate_diagMapF_case2a`,
  `tendsto_iterate_diagMapF_case2b`, `tendsto_iterate_diagMapF_case3`,
  `tendsto_iterate_opWSym_setMZero_case1`, `tendsto_iterate_opWSym_setMZero_case2a`,
  `tendsto_iterate_opWSym_setMZero_case2b`, `tendsto_iterate_opWSym_setMZero_case3`: convergence
  of trajectories on $(0, \infty)$ and $M_0$ (Theorem 3, lines 612–662).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function PaperLib

/-! ### Invariant Sets $M_-$, $M_0$, $M_+$ (Section 3.2, Lemma 4) -/

section InvariantSets

/-- The sub-diagonal invariant set $M_- = \{(x, y) \in \mathbb{R}^2_+ \mid x < y\}$
(Section 3.2, line 390). -/
def setMMinus : Set (ℝ × ℝ) := {z ∈ R2Pos | z.1 < z.2}

/-- The diagonal invariant set $M_0 = \{(x, y) \in \mathbb{R}^2_+ \mid x = y\}$
(Section 3.2, line 391). -/
def setMZero : Set (ℝ × ℝ) := {z ∈ R2Pos | z.1 = z.2}

/-- The super-diagonal invariant set $M_+ = \{(x, y) \in \mathbb{R}^2_+ \mid x > y\}$
(Section 3.2, line 392). -/
def setMPlus : Set (ℝ × ℝ) := {z ∈ R2Pos | z.2 < z.1}

@[simp] lemma mem_setMMinus_iff (z : ℝ × ℝ) : z ∈ setMMinus ↔ z ∈ R2Pos ∧ z.1 < z.2 := Iff.rfl
@[simp] lemma mem_setMZero_iff (z : ℝ × ℝ) : z ∈ setMZero ↔ z ∈ R2Pos ∧ z.1 = z.2 := Iff.rfl
@[simp] lemma mem_setMPlus_iff (z : ℝ × ℝ) : z ∈ setMPlus ↔ z ∈ R2Pos ∧ z.2 < z.1 := Iff.rfl

private lemma opWSym_fst_sub_snd {θ x y : ℝ} (hden : 1 + θ + x + y ≠ 0) (L : ℝ) :
    (opWSym θ L (x, y)).1 - (opWSym θ L (x, y)).2 =
      L * (x - y) * (2 + x + y) / (1 + θ + x + y) ^ 2 := by
  simp only [opWSym_fst, opWSym_snd]; field_simp [hden]; ring

/-- Lemma 4 (line 393): for $L > 0$ and $\theta > 0$, $M_-$ is invariant under $W$. -/
theorem isInvariantSet_setMMinus {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    IsInvariantSet (opWSym θ L) setMMinus := by
  rw [isInvariantSet_iff]; rintro ⟨x, y⟩ ⟨hpos, hlt⟩
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hpos
  have hden : 0 < 1 + θ + x + y := by linarith
  have hdiff := opWSym_fst_sub_snd hden.ne' L
  have hnum : L * (x - y) * (2 + x + y) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hL (sub_neg.mpr hlt)) (by linarith)
  refine ⟨mapsTo_opWSym_R2Pos hθ hL hpos, ?_⟩
  have : (opWSym θ L (x, y)).1 - (opWSym θ L (x, y)).2 < 0 := by
    rw [hdiff]; exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden)
  linarith

/-- Lemma 4 (line 393): for $L > 0$ and $\theta > 0$, $M_0$ is invariant under $W$. -/
theorem isInvariantSet_setMZero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    IsInvariantSet (opWSym θ L) setMZero := by
  rw [isInvariantSet_iff]; rintro ⟨x, y⟩ ⟨hpos, heq⟩
  obtain ⟨_, hy⟩ := (mem_r2Pos_iff _).mp hpos; dsimp at heq
  obtain rfl : x = y := heq
  have hden : 0 < 1 + θ + x + x := by linarith
  have hdiff := opWSym_fst_sub_snd hden.ne' L
  rw [sub_self, mul_zero, zero_mul, zero_div] at hdiff
  exact ⟨mapsTo_opWSym_R2Pos hθ hL hpos, sub_eq_zero.mp hdiff⟩

/-- Lemma 4 (line 393): for $L > 0$ and $\theta > 0$, $M_+$ is invariant under $W$. -/
theorem isInvariantSet_setMPlus {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    IsInvariantSet (opWSym θ L) setMPlus := by
  rw [isInvariantSet_iff]; rintro ⟨x, y⟩ ⟨hpos, hgt⟩
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hpos
  have hden : 0 < 1 + θ + x + y := by linarith
  have hdiff := opWSym_fst_sub_snd hden.ne' L
  have hnum : 0 < L * (x - y) * (2 + x + y) :=
    mul_pos (mul_pos hL (sub_pos.mpr hgt)) (by linarith)
  refine ⟨mapsTo_opWSym_R2Pos hθ hL hpos, ?_⟩
  have : 0 < (opWSym θ L (x, y)).1 - (opWSym θ L (x, y)).2 := by
    rw [hdiff]; exact div_pos hnum (sq_pos_of_pos hden)
  linarith

end InvariantSets

/-! ### Diagonal Reduction Map $f$ and Bifurcation Thresholds $\hat{L}_1, \hat{L}_2$ -/

section DiagMap

/-- One-dimensional restriction $f(x) = L ((1 + x)/(1 + \theta + 2x))^2$ of $W$ on $M_0$
(Eq. (3.4), line 410). -/
@[expose] noncomputable def diagMapF (θ L x : ℝ) : ℝ :=
  L * ((1 + x) / (1 + θ + 2 * x)) ^ 2

lemma diagMapF_def (θ L : ℝ) :
    diagMapF θ L = fun x ↦ L * ((1 + x) / (1 + θ + 2 * x)) ^ 2 := rfl

@[simp] lemma diagMapF_apply (θ L x : ℝ) :
    diagMapF θ L x = L * ((1 + x) / (1 + θ + 2 * x)) ^ 2 := rfl

theorem opWSym_diag (θ L x : ℝ) :
    opWSym θ L (x, x) = (diagMapF θ L x, diagMapF θ L x) := by
  ext <;> simp [opWSym_fst, opWSym_snd, diagMapF_apply, two_mul, add_assoc]

theorem iterate_opWSym_diag (θ L x : ℝ) (n : ℕ) :
    (opWSym θ L)^[n] (x, x) = ((diagMapF θ L)^[n] x, (diagMapF θ L)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, opWSym_diag]

theorem isFixedPt_opWSym_diag_iff (θ L x : ℝ) :
    IsFixedPt (opWSym θ L) (x, x) ↔ IsFixedPt (diagMapF θ L) x := by
  simp [IsFixedPt, opWSym_diag]

lemma diagMapF_one_apply (L x : ℝ) (hx : 1 + x ≠ 0) : diagMapF 1 L x = L / 4 := by
  have hden : (1 : ℝ) + 1 + 2 * x = 2 * (1 + x) := by ring
  rw [diagMapF_apply, hden]; field_simp [hx]; ring

lemma diagMapF_pos {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hx : 0 ≤ x) :
    0 < diagMapF θ L x :=
  mul_pos hL (sq_pos_of_pos (div_pos (by linarith) (by linarith)))

lemma diagMapF_lt_L {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hx : 0 ≤ x) :
    diagMapF θ L x < L := by
  have hq0 : 0 < (1 + x) / (1 + θ + 2 * x) := div_pos (by linarith) (by linarith)
  have hq1 : (1 + x) / (1 + θ + 2 * x) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hsq : ((1 + x) / (1 + θ + 2 * x)) ^ 2 < 1 := by nlinarith
  rw [diagMapF_apply]; nlinarith

lemma mapsTo_diagMapF_Ioi {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    MapsTo (diagMapF θ L) (Ioi 0) (Ioi 0) :=
  fun _ hx ↦ diagMapF_pos hθ hL (le_of_lt hx)

lemma mapsTo_diagMapF_Icc {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    MapsTo (diagMapF θ L) (Icc 0 L) (Icc 0 L) :=
  fun _ hx ↦ ⟨(diagMapF_pos hθ hL hx.1).le, (diagMapF_lt_L hθ hL hx.1).le⟩

lemma contDiffOn_diagMapF {θ : ℝ} (hθ : 0 < θ) (L : ℝ) :
    ContDiffOn ℝ 1 (diagMapF θ L) (Ioi 0) := by
  have hne : ∀ x ∈ Ioi (0 : ℝ), 1 + θ + 2 * x ≠ 0 := fun x hx ↦ by
    have : 0 < x := hx; linarith
  exact contDiffOn_const.mul (((contDiffOn_const.add contDiffOn_id).div
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) hne).pow 2)

lemma continuousOn_diagMapF_Ici {θ : ℝ} (hθ : 0 < θ) (L : ℝ) :
    ContinuousOn (diagMapF θ L) (Ici 0) := by
  have hne : ∀ x ∈ Ici (0 : ℝ), 1 + θ + 2 * x ≠ 0 := fun x hx ↦ by
    have : 0 ≤ x := hx; linarith
  exact continuousOn_const.mul ((ContinuousOn.div (continuousOn_const.add continuousOn_id)
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hne).pow 2)

lemma hasDerivAt_diagMapF {θ L x : ℝ} (hden : 1 + θ + 2 * x ≠ 0) :
    HasDerivAt (diagMapF θ L) (2 * L * (1 + x) * (θ - 1) / (1 + θ + 2 * x) ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + θ + 2 * t) 2 x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).const_add (1 + θ)
  refine (((h1.div h2 hden).pow 2).const_mul L).congr_deriv ?_
  norm_num; field_simp [hden]; ring

lemma deriv_diagMapF_apply {θ L x : ℝ} (hden : 1 + θ + 2 * x ≠ 0) :
    deriv (diagMapF θ L) x = 2 * L * (1 + x) * (θ - 1) / (1 + θ + 2 * x) ^ 3 :=
  (hasDerivAt_diagMapF hden).deriv

lemma deriv_diagMapF_eq_of_isFixedPt {θ L x : ℝ} (hfix : IsFixedPt (diagMapF θ L) x)
    (hx1 : 1 + x ≠ 0) (hden : 1 + θ + 2 * x ≠ 0) :
    deriv (diagMapF θ L) x = 2 * (θ - 1) * x / ((1 + x) * (1 + θ + 2 * x)) := by
  rw [deriv_diagMapF_apply hden]
  have hf : L * ((1 + x) / (1 + θ + 2 * x)) ^ 2 = x := hfix
  calc 2 * L * (1 + x) * (θ - 1) / (1 + θ + 2 * x) ^ 3
      = 2 * (θ - 1) * (L * ((1 + x) / (1 + θ + 2 * x)) ^ 2) /
          ((1 + x) * (1 + θ + 2 * x)) := by field_simp [hx1, hden]
    _ = 2 * (θ - 1) * x / ((1 + x) * (1 + θ + 2 * x)) := by rw [hf]

lemma strictMonoOn_diagMapF_Ioi {θ L : ℝ} (hθ : 1 < θ) (hL : 0 < L) :
    StrictMonoOn (diagMapF θ L) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    ((continuousOn_diagMapF_Ici (by linarith) L).mono Ioi_subset_Ici_self) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_diagMapF_apply (by linarith [show 0 < x from hx])]
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith [show 0 < x from hx])) (by linarith))
    (pow_pos (by linarith [show 0 < x from hx]) 3)

lemma strictAntiOn_diagMapF_Ioi {θ L : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L) :
    StrictAntiOn (diagMapF θ L) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    ((continuousOn_diagMapF_Ici hθ0 L).mono Ioi_subset_Ici_self) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_diagMapF_apply (by linarith [show 0 < x from hx])]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith [show 0 < x from hx])) (by linarith))
    (pow_pos (by linarith [show 0 < x from hx]) 3)

end DiagMap

/-! ### Fixed-Point Characterization Across Parameter Regimes (Lines 417–423) -/

section FixedPointsDiag

private noncomputable def phiAux (θ x : ℝ) : ℝ := x * ((1 + θ + 2 * x) / (1 + x)) ^ 2
private def quadAux (θ x : ℝ) : ℝ := 2 * x ^ 2 + (5 - θ) * x + (1 + θ)
private noncomputable def xCrit1 (θ : ℝ) : ℝ := (θ - 5 - Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 4
private noncomputable def xCrit2 (θ : ℝ) : ℝ := (θ - 5 + Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 4

private lemma isFixedPt_diagMapF_iff_phiAux_eq {θ L x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    IsFixedPt (diagMapF θ L) x ↔ phiAux θ x = L := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have hden : 1 + θ + 2 * x ≠ 0 := by linarith
  simp only [IsFixedPt, diagMapF_apply, phiAux]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc x * ((1 + θ + 2 * x) / (1 + x)) ^ 2
        = (L * ((1 + x) / (1 + θ + 2 * x)) ^ 2) * ((1 + θ + 2 * x) / (1 + x)) ^ 2 := by rw [h]
      _ = L := by field_simp [hx1, hden]
  · calc L * ((1 + x) / (1 + θ + 2 * x)) ^ 2
        = (x * ((1 + θ + 2 * x) / (1 + x)) ^ 2) * ((1 + x) / (1 + θ + 2 * x)) ^ 2 := by rw [h]
      _ = x := by field_simp [hx1, hden]

private lemma one_sub_deriv_diagMapF_of_isFixedPt {θ L x : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (hfix : IsFixedPt (diagMapF θ L) x) :
    1 - deriv (diagMapF θ L) x = quadAux θ x / ((1 + x) * (1 + θ + 2 * x)) := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have hden : 1 + θ + 2 * x ≠ 0 := by linarith
  rw [deriv_diagMapF_eq_of_isFixedPt hfix hx1 hden]; dsimp [quadAux]; field_simp [hx1, hden]; ring

private lemma neg_one_lt_deriv_diagMapF_of_isFixedPt {θ L x : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (hfix : IsFixedPt (diagMapF θ L) x) : -1 < deriv (diagMapF θ L) x := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have hden : 1 + θ + 2 * x ≠ 0 := by linarith
  rw [deriv_diagMapF_eq_of_isFixedPt hfix hx1 hden]
  have heq : 1 + 2 * (θ - 1) * x / ((1 + x) * (1 + θ + 2 * x)) =
      (2 * x ^ 2 + (3 * θ + 1) * x + (1 + θ)) / ((1 + x) * (1 + θ + 2 * x)) := by
    field_simp [hx1, hden]; ring
  have hpos : 0 < 1 + 2 * (θ - 1) * x / ((1 + x) * (1 + θ + 2 * x)) := by
    rw [heq]; exact div_pos (by nlinarith) (mul_pos (by linarith) (by linarith))
  linarith

private lemma hasDerivAt_phiAux {θ x : ℝ} (hx1 : 1 + x ≠ 0) :
    HasDerivAt (phiAux θ) ((1 + θ + 2 * x) * quadAux θ x / (1 + x) ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + θ + 2 * t) 2 x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).const_add (1 + θ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
  refine ((hasDerivAt_id' x).mul ((h1.div h2 hx1).pow 2)).congr_deriv ?_
  norm_num; dsimp [quadAux]; field_simp [hx1]; ring

private lemma continuousOn_phiAux_Ici (θ : ℝ) : ContinuousOn (phiAux θ) (Ici 0) := by
  have hne : ∀ x ∈ Ici (0 : ℝ), 1 + x ≠ 0 := fun x hx ↦ by
    have : 0 ≤ x := hx; linarith
  exact continuousOn_id.mul ((ContinuousOn.div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (continuousOn_const.add continuousOn_id) hne).pow 2)

private lemma phiAux_zero (θ : ℝ) : phiAux θ 0 = 0 := by simp [phiAux]

private lemma lt_phiAux_of_one_le {θ x : ℝ} (hθ : 0 < θ) (hx : 1 ≤ x) : x < phiAux θ x := by
  have hq : 1 < (1 + θ + 2 * x) / (1 + x) := by rw [one_lt_div (by linarith)]; linarith
  have hsq : 1 < ((1 + θ + 2 * x) / (1 + x)) ^ 2 := by nlinarith
  dsimp [phiAux]; nlinarith

private lemma quadAux_pos_of_lt_seventeen {θ x : ℝ} (hθ0 : 0 < θ) (hθ17 : θ < 17) (hx : 0 < x) :
    0 < quadAux θ x := by
  dsimp [quadAux]
  by_cases hθ1 : θ ≤ 1
  · nlinarith
  · push Not at hθ1
    have hdisc : (θ - 1) * (θ - 17) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hsq : 0 ≤ (4 * x + 5 - θ) ^ 2 := sq_nonneg _; nlinarith

private lemma quadAux_seventeen (x : ℝ) : quadAux 17 x = 2 * (x - 3) ^ 2 := by
  dsimp [quadAux]; ring

private lemma xCrit_bounds {θ : ℝ} (hθ : 17 < θ) : 0 < xCrit1 θ ∧ xCrit1 θ < xCrit2 θ := by
  have hdisc : 0 < θ ^ 2 - 18 * θ + 17 := by nlinarith
  have hsqrt : 0 < Real.sqrt (θ ^ 2 - 18 * θ + 17) := Real.sqrt_pos.mpr hdisc
  have hsq : Real.sqrt (θ ^ 2 - 18 * θ + 17) ^ 2 = θ ^ 2 - 18 * θ + 17 := Real.sq_sqrt hdisc.le
  have hlt : Real.sqrt (θ ^ 2 - 18 * θ + 17) < θ - 5 := by nlinarith
  dsimp [xCrit1, xCrit2]; constructor <;> linarith

private lemma quadAux_factor {θ : ℝ} (hθ : 17 ≤ θ) (x : ℝ) :
    quadAux θ x = 2 * (x - xCrit1 θ) * (x - xCrit2 θ) := by
  dsimp [quadAux, xCrit1, xCrit2]
  have hsq : Real.sqrt (θ ^ 2 - 18 * θ + 17) ^ 2 = θ ^ 2 - 18 * θ + 17 :=
    Real.sq_sqrt (by nlinarith)
  linear_combination (1 / 8 : ℝ) * hsq

private lemma phiAux_xCrit1 {θ : ℝ} (hθ : 17 ≤ θ) : phiAux θ (xCrit1 θ) = LHat2 θ := by
  have hsq : Real.sqrt (θ ^ 2 - 18 * θ + 17) ^ 2 = θ ^ 2 - 18 * θ + 17 :=
    Real.sq_sqrt (by nlinarith)
  have hx1 : 1 + xCrit1 θ ≠ 0 := by
    dsimp [xCrit1]; intro h
    have : Real.sqrt (θ ^ 2 - 18 * θ + 17) = θ - 1 := by linarith
    nlinarith
  have hrem : xCrit1 θ * (1 + θ + 2 * xCrit1 θ) ^ 2 - LHat2 θ * (1 + xCrit1 θ) ^ 2 = 0 := by
    rw [LHat2_apply]; dsimp [xCrit1]
    linear_combination
      ((-(θ - 9) * Real.sqrt (θ ^ 2 - 18 * θ + 17) + (θ ^ 2 - 18 * θ + 17)) / 128) * hsq
  dsimp [phiAux]
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hx1), ← LHat2_apply]
  exact sub_eq_zero.mp hrem

private lemma phiAux_xCrit2 {θ : ℝ} (hθ : 17 ≤ θ) : phiAux θ (xCrit2 θ) = LHat1 θ := by
  have hsq : Real.sqrt (θ ^ 2 - 18 * θ + 17) ^ 2 = θ ^ 2 - 18 * θ + 17 :=
    Real.sq_sqrt (by nlinarith)
  have hx2 : 1 + xCrit2 θ ≠ 0 := by
    dsimp [xCrit2]; intro h
    have : Real.sqrt (θ ^ 2 - 18 * θ + 17) = 1 - θ := by linarith
    nlinarith
  have hrem : xCrit2 θ * (1 + θ + 2 * xCrit2 θ) ^ 2 - LHat1 θ * (1 + xCrit2 θ) ^ 2 = 0 := by
    rw [LHat1_apply]; dsimp [xCrit2]
    linear_combination
      (((θ - 9) * Real.sqrt (θ ^ 2 - 18 * θ + 17) + (θ ^ 2 - 18 * θ + 17)) / 128) * hsq
  dsimp [phiAux]
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hx2), ← LHat1_apply]
  exact sub_eq_zero.mp hrem

private lemma strictMonoOn_phiAux_of_quadAux_pos {θ : ℝ} (hθ : 0 < θ) {s : Set ℝ}
    (hs_conv : Convex ℝ s) (hs0 : s ⊆ Ici 0) (hq : ∀ x ∈ interior s, 0 < quadAux θ x) :
    StrictMonoOn (phiAux θ) s := by
  refine strictMonoOn_of_deriv_pos hs_conv ((continuousOn_phiAux_Ici θ).mono hs0) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hs0 (interior_subset hx)
  rw [(hasDerivAt_phiAux (by linarith)).deriv]
  exact div_pos (mul_pos (by linarith) (hq x hx)) (pow_pos (by linarith) 3)

private lemma strictMonoOn_phiAux_of_le_seventeen {θ : ℝ} (hθ0 : 0 < θ) (hθ17 : θ ≤ 17) :
    StrictMonoOn (phiAux θ) (Ici 0) := by
  rcases lt_or_eq_of_le hθ17 with hlt | rfl
  · refine strictMonoOn_phiAux_of_quadAux_pos hθ0 (convex_Ici 0) Subset.rfl fun x hx ↦ ?_
    rw [interior_Ici] at hx; exact quadAux_pos_of_lt_seventeen hθ0 hlt hx
  · have hm1 : StrictMonoOn (phiAux 17) (Icc 0 3) := by
      refine strictMonoOn_phiAux_of_quadAux_pos (by norm_num) (convex_Icc 0 3)
        Icc_subset_Ici_self fun x hx ↦ ?_
      rw [interior_Icc] at hx; rw [quadAux_seventeen]
      exact mul_pos two_pos (sq_pos_of_ne_zero (by linarith [hx.2]))
    have hm2 : StrictMonoOn (phiAux 17) (Ici 3) := by
      refine strictMonoOn_phiAux_of_quadAux_pos (by norm_num) (convex_Ici 3)
        (Ici_subset_Ici.mpr (by norm_num)) fun x hx ↦ ?_
      rw [interior_Ici] at hx; rw [quadAux_seventeen]
      exact mul_pos two_pos (sq_pos_of_ne_zero (by linarith [show 3 < x from hx]))
    intro x hx y hy hxy
    rcases le_total x 3 with hx3 | hx3 <;> rcases le_total y 3 with hy3 | hy3
    · exact hm1 ⟨hx, hx3⟩ ⟨hy, hy3⟩ hxy
    · rcases eq_or_lt_of_le hx3 with rfl | hxlt
      · exact hm2 self_mem_Ici hy3 hxy
      · exact (hm1 ⟨hx, hx3⟩ ⟨by norm_num, le_rfl⟩ hxlt).trans_le
          (hm2.monotoneOn self_mem_Ici hy3 hy3)
    · linarith
    · exact hm2 hx3 hy3 hxy

private lemma strictMonoOn_phiAux_Icc_zero_xCrit1 {θ : ℝ} (hθ : 17 < θ) :
    StrictMonoOn (phiAux θ) (Icc 0 (xCrit1 θ)) := by
  refine strictMonoOn_phiAux_of_quadAux_pos (by linarith) (convex_Icc 0 (xCrit1 θ))
    Icc_subset_Ici_self fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [quadAux_factor hθ.le]
  exact mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2, xCrit_bounds hθ])

private lemma strictAntiOn_phiAux_Icc_xCrit {θ : ℝ} (hθ : 17 < θ) :
    StrictAntiOn (phiAux θ) (Icc (xCrit1 θ) (xCrit2 θ)) := by
  have ⟨hx1_pos, _⟩ := xCrit_bounds hθ
  refine strictAntiOn_of_deriv_neg (convex_Icc (xCrit1 θ) (xCrit2 θ))
    ((continuousOn_phiAux_Ici θ).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx1_pos.le))) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_phiAux (by linarith [hx.1])).deriv, quadAux_factor hθ.le x]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hx.1])
    (mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])))
    (pow_pos (by linarith [hx.1]) 3)

private lemma strictMonoOn_phiAux_Ici_xCrit2 {θ : ℝ} (hθ : 17 < θ) :
    StrictMonoOn (phiAux θ) (Ici (xCrit2 θ)) := by
  have ⟨hx1_pos, hx1_lt⟩ := xCrit_bounds hθ
  refine strictMonoOn_phiAux_of_quadAux_pos (by linarith) (convex_Ici (xCrit2 θ))
    (Ici_subset_Ici.mpr (by linarith)) fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [quadAux_factor hθ.le]
  exact mul_pos (by linarith [show xCrit2 θ < x from hx])
    (by linarith [show xCrit2 θ < x from hx])

private lemma exists_unique_phiAux_Ioo {θ : ℝ} (a b L : ℝ) (hab : a < b) (ha : 0 ≤ a)
    (hmono : StrictMonoOn (phiAux θ) (Icc a b))
    (hL_gt : phiAux θ a < L) (hL_lt : L < phiAux θ b) :
    ∃! x ∈ Ioo a b, phiAux θ x = L := by
  obtain ⟨x, hx, hx_eq⟩ := intermediate_value_Icc hab.le
    ((continuousOn_phiAux_Ici θ).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)))
    ⟨hL_gt.le, hL_lt.le⟩
  exact ⟨x, ⟨⟨lt_of_le_of_ne hx.1 (fun h ↦ by rw [← h] at hx_eq; linarith),
    lt_of_le_of_ne hx.2 (fun h ↦ by rw [h] at hx_eq; linarith)⟩, hx_eq⟩,
    fun y ⟨hy, hy_eq⟩ ↦ hmono.injOn (Ioo_subset_Icc_self hy) hx (hy_eq.trans hx_eq.symm)⟩

private lemma exists_unique_phiAux_Ioo_anti {θ : ℝ} (a b L : ℝ) (hab : a < b) (ha : 0 ≤ a)
    (hanti : StrictAntiOn (phiAux θ) (Icc a b))
    (hL_gt : phiAux θ b < L) (hL_lt : L < phiAux θ a) :
    ∃! x ∈ Ioo a b, phiAux θ x = L := by
  obtain ⟨x, hx, hx_eq⟩ := intermediate_value_Icc' hab.le
    ((continuousOn_phiAux_Ici θ).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)))
    ⟨hL_gt.le, hL_lt.le⟩
  exact ⟨x, ⟨⟨lt_of_le_of_ne hx.1 (fun h ↦ by rw [← h] at hx_eq; linarith),
    lt_of_le_of_ne hx.2 (fun h ↦ by rw [h] at hx_eq; linarith)⟩, hx_eq⟩,
    fun y ⟨hy, hy_eq⟩ ↦ hanti.injOn (Ioo_subset_Icc_self hy) hx (hy_eq.trans hx_eq.symm)⟩

private lemma exists_phiAux_Ioi_xCrit2 {θ L : ℝ} (hθ : 17 < θ) (hL : LHat1 θ < L) :
    ∃ x ∈ Ioi (xCrit2 θ), phiAux θ x = L := by
  have ⟨_, hx1_lt⟩ := xCrit_bounds hθ
  have hL0 : 0 < L := (LHat1_pos hθ).trans hL
  let M : ℝ := max (xCrit2 θ) L + 1
  have hM_gt : xCrit2 θ < M := by dsimp [M]; linarith [le_max_left (xCrit2 θ) L]
  have hM_phi : L < phiAux θ M := by
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right (xCrit2 θ) L]
    have hML : L < M := by dsimp [M]; linarith [le_max_right (xCrit2 θ) L]
    linarith [lt_phiAux_of_one_le (by linarith : (0 : ℝ) < θ) hM1]
  obtain ⟨x, ⟨hx_ioo, hx_eq⟩, _⟩ := exists_unique_phiAux_Ioo (xCrit2 θ) M L hM_gt
    (by linarith) ((strictMonoOn_phiAux_Ici_xCrit2 hθ).mono Icc_subset_Ici_self)
    (by rw [phiAux_xCrit2 hθ.le]; exact hL) hM_phi
  exact ⟨x, hx_ioo.1, hx_eq⟩

private lemma fixedPt_lt_xCrit1_of_lt_xCrit2_and_anti {θ L x₁ x₂ : ℝ} (hθ : 17 < θ)
    (hx₁ : 0 < x₁) (hx₂ : x₂ ≤ xCrit2 θ) (hlt : x₁ < x₂)
    (hfix₁ : IsFixedPt (diagMapF θ L) x₁) (hfix₂ : IsFixedPt (diagMapF θ L) x₂) :
    x₁ < xCrit1 θ := by
  have hphi₁ := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₁).mp hfix₁
  have hphi₂ := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) (hx₁.trans hlt)).mp hfix₂
  by_contra! hge
  have := (strictAntiOn_phiAux_Icc_xCrit hθ) ⟨hge, hlt.le.trans hx₂⟩ ⟨hge.trans hlt.le, hx₂⟩ hlt
  linarith

private lemma xCrit2_lt_fixedPt_of_xCrit1_lt_and_anti {θ L x₂ x₃ : ℝ} (hθ : 17 < θ)
    (hx₂ : xCrit1 θ ≤ x₂) (hlt : x₂ < x₃)
    (hfix₂ : IsFixedPt (diagMapF θ L) x₂) (hfix₃ : IsFixedPt (diagMapF θ L) x₃) :
    xCrit2 θ < x₃ := by
  have ⟨hx1_pos, _⟩ := xCrit_bounds hθ
  have hphi₂ := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) (hx1_pos.trans_le hx₂)).mp hfix₂
  have hphi₃ := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith)
    ((hx1_pos.trans_le hx₂).trans hlt)).mp hfix₃
  by_contra! hle
  have := (strictAntiOn_phiAux_Icc_xCrit hθ) ⟨hx₂, hlt.le.trans hle⟩ ⟨hx₂.trans hlt.le, hle⟩ hlt
  linarith

private lemma xCrit_ioo_of_three_fixedPts {θ L x₁ x₂ x₃ : ℝ} (hθ : 17 < θ)
    (hx₁ : 0 < x₁) (hlt12 : x₁ < x₂) (hlt23 : x₂ < x₃)
    (hfix₁ : IsFixedPt (diagMapF θ L) x₁) (hfix₂ : IsFixedPt (diagMapF θ L) x₂)
    (hfix₃ : IsFixedPt (diagMapF θ L) x₃) :
    xCrit1 θ < x₂ ∧ x₂ < xCrit2 θ := by
  have hphi₁ := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₁).mp hfix₁
  have hphi₂ := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) (hx₁.trans hlt12)).mp hfix₂
  have hphi₃ := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith)
    ((hx₁.trans hlt12).trans hlt23)).mp hfix₃
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have := (strictMonoOn_phiAux_Icc_zero_xCrit1 hθ) ⟨hx₁.le, hlt12.le.trans hle⟩
      ⟨(hx₁.trans hlt12).le, hle⟩ hlt12; linarith
  · by_contra! hge
    have := (strictMonoOn_phiAux_Ici_xCrit2 hθ) hge (hge.trans hlt23.le) hlt23; linarith

/-- Regime 1 fixed-point characterization (`main.tex` line 418). -/
theorem fixedPoints_diagMapF_Ioi_case1 {θ L : ℝ}
    (hcase : (0 < θ ∧ θ ≤ 17 ∧ 0 < L) ∨
      (17 < θ ∧ 0 < L ∧ (L < LHat1 θ ∨ LHat2 θ < L))) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁} := by
  rcases hcase with ⟨hθ0, hθ17, hL⟩ | ⟨hθ, hL, hL_out⟩
  · have hmono := strictMonoOn_phiAux_of_le_seventeen hθ0 hθ17
    obtain ⟨x₁, ⟨hx₁_ioo, hx₁_eq⟩, _⟩ := exists_unique_phiAux_Ioo 0 (L + 1) L (by linarith)
      le_rfl (hmono.mono Icc_subset_Ici_self) (by rwa [phiAux_zero])
      (by linarith [lt_phiAux_of_one_le hθ0 (by linarith : 1 ≤ L + 1)])
    refine ⟨x₁, hx₁_ioo.1, ?_⟩
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hx0, hfix⟩ ↦ hmono.injOn hx0.le hx₁_ioo.1.le
      (((isFixedPt_diagMapF_iff_phiAux_eq hθ0 hx0).mp hfix).trans hx₁_eq.symm), fun h ↦ ?_⟩
    rw [h]; exact ⟨hx₁_ioo.1, (isFixedPt_diagMapF_iff_phiAux_eq hθ0 hx₁_ioo.1).mpr hx₁_eq⟩
  · have ⟨hx1_pos, hx1_lt⟩ := xCrit_bounds hθ
    rcases hL_out with hlt1 | hgt2
    · have hmono := strictMonoOn_phiAux_Icc_zero_xCrit1 hθ
      obtain ⟨x₁, ⟨hx₁_ioo, hx₁_eq⟩, _⟩ := exists_unique_phiAux_Ioo 0 (xCrit1 θ) L hx1_pos
        le_rfl hmono (by rwa [phiAux_zero])
        (by rw [phiAux_xCrit1 hθ.le]; exact hlt1.trans (LHat1_lt_LHat2 hθ))
      refine ⟨x₁, hx₁_ioo.1, ?_⟩
      ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨hx0, hfix⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hphi := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx0).mp hfix
        by_cases hx_le1 : x ≤ xCrit1 θ
        · exact hmono.injOn ⟨hx0.le, hx_le1⟩ (Ioo_subset_Icc_self hx₁_ioo) (hphi.trans hx₁_eq.symm)
        · push Not at hx_le1
          by_cases hx_le2 : x ≤ xCrit2 θ
          · have h1 := (strictAntiOn_phiAux_Icc_xCrit hθ).antitoneOn
              ⟨hx_le1.le, hx_le2⟩ ⟨hx1_lt.le, le_rfl⟩ hx_le2
            rw [phiAux_xCrit2 hθ.le] at h1; linarith
          · push Not at hx_le2
            have h2 := (strictMonoOn_phiAux_Ici_xCrit2 hθ).monotoneOn
              self_mem_Ici hx_le2.le hx_le2.le
            rw [phiAux_xCrit2 hθ.le] at h2; linarith
      · rw [h]
        exact ⟨hx₁_ioo.1, (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₁_ioo.1).mpr hx₁_eq⟩
    · have hmono := strictMonoOn_phiAux_Ici_xCrit2 hθ
      obtain ⟨x₁, hx₁_gt, hx₁_eq⟩ := exists_phiAux_Ioi_xCrit2 hθ ((LHat1_lt_LHat2 hθ).trans hgt2)
      have hx₁_pos : 0 < x₁ := by linarith [show xCrit2 θ < x₁ from hx₁_gt]
      refine ⟨x₁, hx₁_pos, ?_⟩
      ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨hx0, hfix⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hphi := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx0).mp hfix
        by_cases hx_ge2 : xCrit2 θ ≤ x
        · exact hmono.injOn hx_ge2 (le_of_lt hx₁_gt) (hphi.trans hx₁_eq.symm)
        · push Not at hx_ge2
          by_cases hx_ge1 : xCrit1 θ ≤ x
          · have h1 := (strictAntiOn_phiAux_Icc_xCrit hθ).antitoneOn
              ⟨le_rfl, hx1_lt.le⟩ ⟨hx_ge1, hx_ge2.le⟩ hx_ge1
            rw [phiAux_xCrit1 hθ.le] at h1; linarith
          · push Not at hx_ge1
            have h2 := (strictMonoOn_phiAux_Icc_zero_xCrit1 hθ).monotoneOn
              ⟨hx0.le, hx_ge1.le⟩ ⟨hx1_pos.le, le_rfl⟩ hx_ge1.le
            rw [phiAux_xCrit1 hθ.le] at h2; linarith
      · rw [h]; exact ⟨hx₁_pos, (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₁_pos).mpr hx₁_eq⟩

/-- Regime 2a fixed-point characterization (`main.tex` line 420, $L = \hat{L}_1(\theta)$). -/
theorem fixedPoints_diagMapF_Ioi_case2a {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat1 θ) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂} := by
  subst hL
  have ⟨hx1_pos, hx1_lt⟩ := xCrit_bounds hθ
  have hmono1 := strictMonoOn_phiAux_Icc_zero_xCrit1 hθ
  obtain ⟨x₁, ⟨hx₁_ioo, hx₁_eq⟩, _⟩ := exists_unique_phiAux_Ioo 0 (xCrit1 θ) (LHat1 θ) hx1_pos
    le_rfl hmono1 (by rw [phiAux_zero]; exact LHat1_pos hθ)
    (by rw [phiAux_xCrit1 hθ.le]; exact LHat1_lt_LHat2 hθ)
  have hfix₂ : IsFixedPt (diagMapF θ (LHat1 θ)) (xCrit2 θ) :=
    (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) (hx1_pos.trans hx1_lt)).mpr
      (phiAux_xCrit2 hθ.le)
  refine ⟨x₁, xCrit2 θ, hx₁_ioo.1, hx₁_ioo.2.trans hx1_lt, ?_⟩
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx0, hfix⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hphi := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx0).mp hfix
    rcases lt_trichotomy x (xCrit2 θ) with hlt2 | heq2 | hgt2
    · exact Or.inl (hmono1.injOn ⟨hx0.le, (fixedPt_lt_xCrit1_of_lt_xCrit2_and_anti hθ hx0 le_rfl
        hlt2 hfix hfix₂).le⟩ (Ioo_subset_Icc_self hx₁_ioo) (hphi.trans hx₁_eq.symm))
    · exact Or.inr heq2
    · have hgt := (strictMonoOn_phiAux_Ici_xCrit2 hθ) self_mem_Ici hgt2.le hgt2
      rw [phiAux_xCrit2 hθ.le] at hgt; linarith
  · rcases h with rfl | rfl
    · exact ⟨hx₁_ioo.1, (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₁_ioo.1).mpr hx₁_eq⟩
    · exact ⟨hx1_pos.trans hx1_lt, hfix₂⟩

/-- Regime 2b fixed-point characterization (`main.tex` line 420, $L = \hat{L}_2(\theta)$). -/
theorem fixedPoints_diagMapF_Ioi_case2b {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat2 θ) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂} := by
  subst hL
  have ⟨hx1_pos, hx1_lt⟩ := xCrit_bounds hθ
  have hmono2 := strictMonoOn_phiAux_Ici_xCrit2 hθ
  obtain ⟨x₂, hx₂_gt, hx₂_eq⟩ := exists_phiAux_Ioi_xCrit2 hθ (LHat1_lt_LHat2 hθ)
  have hx₂_pos : 0 < x₂ := by linarith [show xCrit2 θ < x₂ from hx₂_gt]
  have hfix₁ : IsFixedPt (diagMapF θ (LHat2 θ)) (xCrit1 θ) :=
    (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx1_pos).mpr (phiAux_xCrit1 hθ.le)
  refine ⟨xCrit1 θ, x₂, hx1_pos, hx1_lt.trans hx₂_gt, ?_⟩
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx0, hfix⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hphi := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx0).mp hfix
    rcases lt_trichotomy x (xCrit1 θ) with hlt1 | heq1 | hgt1
    · have hlt := (strictMonoOn_phiAux_Icc_zero_xCrit1 hθ) ⟨hx0.le, hlt1.le⟩
        ⟨hx1_pos.le, le_rfl⟩ hlt1
      rw [phiAux_xCrit1 hθ.le] at hlt; linarith
    · exact Or.inl heq1
    · exact Or.inr (hmono2.injOn (xCrit2_lt_fixedPt_of_xCrit1_lt_and_anti hθ le_rfl hgt1
        hfix₁ hfix).le (le_of_lt hx₂_gt) (hphi.trans hx₂_eq.symm))
  · rcases h with rfl | rfl
    · exact ⟨hx1_pos, hfix₁⟩
    · exact ⟨hx₂_pos, (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₂_pos).mpr hx₂_eq⟩

/-- Regime 3 fixed-point characterization (`main.tex` line 422). -/
theorem fixedPoints_diagMapF_Ioi_case3 {θ L : ℝ} (hθ : 17 < θ)
    (hL : L ∈ Ioo (LHat1 θ) (LHat2 θ)) :
    ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂, x₃} := by
  have hL_pos : 0 < L := (LHat1_pos hθ).trans hL.1
  have ⟨hx1_pos, hx1_lt⟩ := xCrit_bounds hθ
  have hmono1 := strictMonoOn_phiAux_Icc_zero_xCrit1 hθ
  have hanti := strictAntiOn_phiAux_Icc_xCrit hθ
  have hmono2 := strictMonoOn_phiAux_Ici_xCrit2 hθ
  obtain ⟨x₁, ⟨hx₁_ioo, hx₁_eq⟩, _⟩ := exists_unique_phiAux_Ioo 0 (xCrit1 θ) L hx1_pos le_rfl
    hmono1 (by rwa [phiAux_zero]) (by rw [phiAux_xCrit1 hθ.le]; exact hL.2)
  obtain ⟨x₂, ⟨hx₂_ioo, hx₂_eq⟩, _⟩ := exists_unique_phiAux_Ioo_anti (xCrit1 θ) (xCrit2 θ) L
    hx1_lt hx1_pos.le hanti (by rw [phiAux_xCrit2 hθ.le]; exact hL.1)
    (by rw [phiAux_xCrit1 hθ.le]; exact hL.2)
  obtain ⟨x₃, hx₃_gt, hx₃_eq⟩ := exists_phiAux_Ioi_xCrit2 hθ hL.1
  have hx₃_pos : 0 < x₃ := by linarith [show xCrit2 θ < x₃ from hx₃_gt]
  refine ⟨x₁, x₂, x₃, hx₁_ioo.1, hx₁_ioo.2.trans hx₂_ioo.1, hx₂_ioo.2.trans hx₃_gt, ?_⟩
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx0, hfix⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hphi := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx0).mp hfix
    by_cases h1 : x ≤ xCrit1 θ
    · exact Or.inl <|
        hmono1.injOn ⟨hx0.le, h1⟩ (Ioo_subset_Icc_self hx₁_ioo) (hphi.trans hx₁_eq.symm)
    · push Not at h1
      by_cases h2 : x ≤ xCrit2 θ
      · exact Or.inr (Or.inl (hanti.injOn ⟨h1.le, h2⟩ (Ioo_subset_Icc_self hx₂_ioo)
          (hphi.trans hx₂_eq.symm)))
      · push Not at h2
        exact Or.inr (Or.inr (hmono2.injOn h2.le (le_of_lt hx₃_gt) (hphi.trans hx₃_eq.symm)))
  · rcases h with rfl | rfl | rfl
    · exact ⟨hx₁_ioo.1, (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₁_ioo.1).mpr hx₁_eq⟩
    · exact ⟨hx1_pos.trans hx₂_ioo.1,
        (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) (hx1_pos.trans hx₂_ioo.1)).mpr hx₂_eq⟩
    · exact ⟨hx₃_pos, (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₃_pos).mpr hx₃_eq⟩

end FixedPointsDiag

/-! ### Stability and Hyperbolicity of Fixed Points (Section 3.3, Lemma 5) -/

section FixedPtStability

private lemma deriv_diagMapF_lt_one_of_quadAux_pos {θ L x : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (hfix : IsFixedPt (diagMapF θ L) x) (hquad : 0 < quadAux θ x) :
    deriv (diagMapF θ L) x < 1 := by
  have h1 := one_sub_deriv_diagMapF_of_isFixedPt hθ hx hfix
  have hpos : 0 < quadAux θ x / ((1 + x) * (1 + θ + 2 * x)) :=
    div_pos hquad (mul_pos (by linarith) (by linarith))
  linarith

private lemma isAttractingFixedPt_diagMapF_of_quadAux_pos {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx : x ∈ Ioi (0 : ℝ)) (hfix : IsFixedPt (diagMapF θ L) x) (hquad : 0 < quadAux θ x) :
    IsAttractingFixedPt ((mapsTo_diagMapF_Ioi hθ hL).restrict (diagMapF θ L) (Ioi 0) (Ioi 0))
      ⟨x, hx⟩ :=
  isAttractingFixedPt_of_norm_deriv_lt_one isOpen_Ioi (mapsTo_diagMapF_Ioi hθ hL)
    (contDiffOn_diagMapF hθ L) hx hfix
    (abs_lt.mpr ⟨neg_one_lt_deriv_diagMapF_of_isFixedPt hθ hx hfix,
      deriv_diagMapF_lt_one_of_quadAux_pos hθ hx hfix hquad⟩)

private lemma isRepellingFixedPt_diagMapF_of_quadAux_neg {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx : x ∈ Ioi (0 : ℝ)) (hfix : IsFixedPt (diagMapF θ L) x) (hquad : quadAux θ x < 0) :
    IsRepellingFixedPt ((mapsTo_diagMapF_Ioi hθ hL).restrict (diagMapF θ L) (Ioi 0) (Ioi 0))
      ⟨x, hx⟩ := by
  have h1 := one_sub_deriv_diagMapF_of_isFixedPt hθ hx hfix
  have hneg : quadAux θ x / ((1 + x) * (1 + θ + 2 * x)) < 0 :=
    div_neg_of_neg_of_pos hquad
      (mul_pos (by linarith [show 0 < x from hx]) (by linarith [show 0 < x from hx]))
  exact isRepellingFixedPt_of_one_lt_norm_deriv isOpen_Ioi (mapsTo_diagMapF_Ioi hθ hL)
    (contDiffOn_diagMapF hθ L) hx hfix (lt_abs.mpr (Or.inl (by linarith)))

private lemma deriv_diagMapF_eq_one_of_quadAux_zero {θ L x : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (hfix : IsFixedPt (diagMapF θ L) x) (hquad : quadAux θ x = 0) :
    deriv (diagMapF θ L) x = 1 := by
  have h1 := one_sub_deriv_diagMapF_of_isFixedPt hθ hx hfix
  rw [hquad, zero_div] at h1; linarith

private lemma quadAux_pos_of_lt_xCrit1 {θ x : ℝ} (hθ : 17 < θ) (hx : x < xCrit1 θ) :
    0 < quadAux θ x := by
  rw [quadAux_factor hθ.le]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith [xCrit_bounds hθ])

private lemma quadAux_pos_of_xCrit2_lt {θ x : ℝ} (hθ : 17 < θ) (hx : xCrit2 θ < x) :
    0 < quadAux θ x := by
  rw [quadAux_factor hθ.le]
  exact mul_pos (by linarith [xCrit_bounds hθ]) (by linarith)

private lemma case2a_quad_signs {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat1 θ) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂} ∧
      0 < quadAux θ x₁ ∧ quadAux θ x₂ = 0 := by
  obtain ⟨x₁, x₂, hx₁, hlt12, hset⟩ := fixedPoints_diagMapF_Ioi_case2a hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have ⟨hx1_pos', hx1_lt'⟩ := xCrit_bounds hθ
  have hx2_eq : x₂ = xCrit2 θ := by
    have hm : xCrit2 θ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} := ⟨hx1_pos'.trans hx1_lt',
      (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) (hx1_pos'.trans hx1_lt')).mpr
        (by rw [phiAux_xCrit2 hθ.le, hL])⟩
    rw [hset, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with h | h
    · exfalso
      have hphi2 := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) (hx₁.trans hlt12)).mp hfix₂
      have hgt := (strictMonoOn_phiAux_Ici_xCrit2 hθ) self_mem_Ici
        (by linarith : xCrit2 θ ≤ x₂) (by linarith : xCrit2 θ < x₂)
      rw [phiAux_xCrit2 hθ.le] at hgt; linarith
    · exact h.symm
  exact ⟨x₁, x₂, hx₁, hlt12, hset,
    quadAux_pos_of_lt_xCrit1 hθ
      (fixedPt_lt_xCrit1_of_lt_xCrit2_and_anti hθ hx₁ hx2_eq.le hlt12 hfix₁ hfix₂),
    by rw [hx2_eq, quadAux_factor hθ.le]; ring⟩

private lemma case2b_quad_signs {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat2 θ) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂} ∧
      quadAux θ x₁ = 0 ∧ 0 < quadAux θ x₂ := by
  obtain ⟨x₁, x₂, hx₁, hlt12, hset⟩ := fixedPoints_diagMapF_Ioi_case2b hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have ⟨hx1_pos', _⟩ := xCrit_bounds hθ
  have hx1_eq : x₁ = xCrit1 θ := by
    have hm : xCrit1 θ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} := ⟨hx1_pos',
      (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx1_pos').mpr
        (by rw [phiAux_xCrit1 hθ.le, hL])⟩
    rw [hset, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with h | h
    · exact h.symm
    · exfalso
      have hphi1 := (isFixedPt_diagMapF_iff_phiAux_eq (by linarith) hx₁).mp hfix₁
      have hlt := (strictMonoOn_phiAux_Icc_zero_xCrit1 hθ) ⟨hx₁.le, by linarith⟩
        ⟨hx1_pos'.le, le_rfl⟩ (by linarith : x₁ < xCrit1 θ)
      rw [phiAux_xCrit1 hθ.le] at hlt; linarith
  exact ⟨x₁, x₂, hx₁, hlt12, hset,
    by rw [hx1_eq, quadAux_factor hθ.le]; ring,
    quadAux_pos_of_xCrit2_lt hθ
      (xCrit2_lt_fixedPt_of_xCrit1_lt_and_anti hθ hx1_eq.symm.le hlt12 hfix₁ hfix₂)⟩

private lemma case3_quad_signs {θ L : ℝ} (hθ : 17 < θ) (hL : L ∈ Ioo (LHat1 θ) (LHat2 θ)) :
    ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂, x₃} ∧
      0 < quadAux θ x₁ ∧ quadAux θ x₂ < 0 ∧ 0 < quadAux θ x₃ := by
  obtain ⟨x₁, x₂, x₃, hx₁, hlt12, hlt23, hset⟩ := fixedPoints_diagMapF_Ioi_case3 hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hfix₃ : IsFixedPt (diagMapF θ L) x₃ :=
    (show x₃ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hx2_ioo := xCrit_ioo_of_three_fixedPts hθ hx₁ hlt12 hlt23 hfix₁ hfix₂ hfix₃
  refine ⟨x₁, x₂, x₃, hx₁, hlt12, hlt23, hset,
    quadAux_pos_of_lt_xCrit1 hθ
      (fixedPt_lt_xCrit1_of_lt_xCrit2_and_anti hθ hx₁ hx2_ioo.2.le hlt12 hfix₁ hfix₂),
    ?_, quadAux_pos_of_xCrit2_lt hθ
      (xCrit2_lt_fixedPt_of_xCrit1_lt_and_anti hθ hx2_ioo.1.le hlt23 hfix₂ hfix₃)⟩
  rw [quadAux_factor hθ.le]
  exact mul_neg_of_pos_of_neg (by linarith [hx2_ioo.1]) (by linarith [hx2_ioo.2])

/-- Lemma 5(1) (lines 504–509): in the unique-fixed-point regime, $x_1 = 3$ is
non-hyperbolic ($f'(3) = 1$) when $(\theta, L) = (17, 108)$, and attracting on $(0, \infty)$ in all
other cases. -/
theorem fixedPt_type_diagMapF_case1 {θ L : ℝ}
    (hcase : (0 < θ ∧ θ ≤ 17 ∧ 0 < L) ∨
      (17 < θ ∧ 0 < L ∧ (L < LHat1 θ ∨ LHat2 θ < L))) :
    ∃ (x₁ : ℝ) (hx₁ : x₁ ∈ Ioi (0 : ℝ)),
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁} ∧
      (θ = 17 ∧ L = 108 → x₁ = 3 ∧ deriv (diagMapF θ L) x₁ = 1) ∧
      (¬ (θ = 17 ∧ L = 108) →
        IsAttractingFixedPt
          ((mapsTo_diagMapF_Ioi (by rcases hcase with h | h <;> linarith)
            (by rcases hcase with h | h <;> linarith)).restrict (diagMapF θ L) (Ioi 0) (Ioi 0))
          ⟨x₁, hx₁⟩) := by
  have hθ0 : 0 < θ := by rcases hcase with h | h <;> linarith
  have hL0 : 0 < L := by rcases hcase with h | h <;> linarith
  obtain ⟨x₁, hx₁_pos, hset⟩ := fixedPoints_diagMapF_Ioi_case1 hcase
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; rfl).2
  refine ⟨x₁, hx₁_pos, hset, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    have hx3 : x₁ = 3 := by
      have h3 : (3 : ℝ) ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF 17 108) x} :=
        ⟨by norm_num, by rw [IsFixedPt, diagMapF_apply]; norm_num⟩
      rw [hset, mem_singleton_iff] at h3; exact h3.symm
    subst hx3
    exact ⟨rfl, deriv_diagMapF_eq_one_of_quadAux_zero (by norm_num) (by norm_num) hfix₁
      (by rw [quadAux_seventeen]; ring)⟩
  · intro hne
    refine isAttractingFixedPt_diagMapF_of_quadAux_pos hθ0 hL0 hx₁_pos hfix₁ ?_
    rcases hcase with ⟨_, hθ17, _⟩ | ⟨hθ, _, hL_out⟩
    · rcases lt_or_eq_of_le hθ17 with hlt17 | rfl
      · exact quadAux_pos_of_lt_seventeen hθ0 hlt17 hx₁_pos
      · have hx_ne3 : x₁ ≠ 3 := fun h ↦ hne ⟨rfl, by
          have h3 := hfix₁; rw [h, IsFixedPt, diagMapF_apply] at h3; linarith⟩
        rw [quadAux_seventeen]; exact mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne3))
    · have hphi := (isFixedPt_diagMapF_iff_phiAux_eq hθ0 hx₁_pos).mp hfix₁
      have ⟨hx1_pos', hx1_lt'⟩ := xCrit_bounds hθ
      rcases hL_out with hlt1 | hgt2
      · refine quadAux_pos_of_lt_xCrit1 hθ ?_; by_contra! hge
        by_cases hle2 : x₁ ≤ xCrit2 θ
        · have h1 := (strictAntiOn_phiAux_Icc_xCrit hθ).antitoneOn
            ⟨hge, hle2⟩ ⟨hx1_lt'.le, le_rfl⟩ hle2
          rw [phiAux_xCrit2 hθ.le] at h1; linarith
        · push Not at hle2
          have h2 := (strictMonoOn_phiAux_Ici_xCrit2 hθ).monotoneOn
            self_mem_Ici hle2.le hle2.le
          rw [phiAux_xCrit2 hθ.le] at h2; linarith
      · refine quadAux_pos_of_xCrit2_lt hθ ?_; by_contra! hle
        by_cases hge1 : xCrit1 θ ≤ x₁
        · have h1 := (strictAntiOn_phiAux_Icc_xCrit hθ).antitoneOn
            ⟨le_rfl, hx1_lt'.le⟩ ⟨hge1, hle⟩ hge1
          rw [phiAux_xCrit1 hθ.le] at h1; linarith
        · push Not at hge1
          have h2 := (strictMonoOn_phiAux_Icc_zero_xCrit1 hθ).monotoneOn
            ⟨hx₁_pos.le, hge1.le⟩ ⟨hx1_pos'.le, le_rfl⟩ hge1.le
          rw [phiAux_xCrit1 hθ.le] at h2; linarith

/-- Lemma 5(2) (line 511, case $L = \hat{L}_1(\theta)$): $x_1$ is attracting on
$(0, \infty)$ and $f'(x_2) = 1$. -/
theorem fixedPt_type_diagMapF_case2a {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat1 θ) :
    ∃ (x₁ x₂ : ℝ) (hx₁ : x₁ ∈ Ioi (0 : ℝ)),
      x₁ < x₂ ∧ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂} ∧
      IsAttractingFixedPt
        ((mapsTo_diagMapF_Ioi (by linarith) (hL ▸ LHat1_pos hθ)).restrict
          (diagMapF θ L) (Ioi 0) (Ioi 0)) ⟨x₁, hx₁⟩ ∧
      deriv (diagMapF θ L) x₂ = 1 := by
  have hL0 : 0 < L := hL ▸ LHat1_pos hθ
  obtain ⟨x₁, x₂, hx₁, hlt12, hset, hq1, hq2⟩ := case2a_quad_signs hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  exact ⟨x₁, x₂, hx₁, hlt12, hset,
    isAttractingFixedPt_diagMapF_of_quadAux_pos (by linarith) hL0 hx₁ hfix₁ hq1,
    deriv_diagMapF_eq_one_of_quadAux_zero (by linarith) (hx₁.trans hlt12) hfix₂ hq2⟩

/-- Lemma 5(2) (line 511, case $L = \hat{L}_2(\theta)$): $f'(x_1) = 1$ and $x_2$ is
attracting on $(0, \infty)$. -/
theorem fixedPt_type_diagMapF_case2b {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat2 θ) :
    ∃ (x₁ x₂ : ℝ) (hx₂ : x₂ ∈ Ioi (0 : ℝ)),
      x₁ < x₂ ∧ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂} ∧
      deriv (diagMapF θ L) x₁ = 1 ∧
      IsAttractingFixedPt
        ((mapsTo_diagMapF_Ioi (by linarith)
          (hL ▸ (LHat1_pos hθ).trans (LHat1_lt_LHat2 hθ))).restrict
          (diagMapF θ L) (Ioi 0) (Ioi 0)) ⟨x₂, hx₂⟩ := by
  have hL0 : 0 < L := hL ▸ (LHat1_pos hθ).trans (LHat1_lt_LHat2 hθ)
  obtain ⟨x₁, x₂, hx₁, hlt12, hset, hq1, hq2⟩ := case2b_quad_signs hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  exact ⟨x₁, x₂, hx₁.trans hlt12, hlt12, hset,
    deriv_diagMapF_eq_one_of_quadAux_zero (by linarith) hx₁ hfix₁ hq1,
    isAttractingFixedPt_diagMapF_of_quadAux_pos (by linarith) hL0 (hx₁.trans hlt12) hfix₂ hq2⟩

/-- Lemma 5(3) (line 513): $x_1, x_3$ are attracting and $x_2$ is repelling on
$(0, \infty)$. -/
theorem fixedPt_type_diagMapF_case3 {θ L : ℝ} (hθ : 17 < θ)
    (hL : L ∈ Ioo (LHat1 θ) (LHat2 θ)) :
    ∃ (x₁ x₂ x₃ : ℝ) (hx₁ : x₁ ∈ Ioi (0 : ℝ)) (hx₂ : x₂ ∈ Ioi (0 : ℝ)) (hx₃ : x₃ ∈ Ioi (0 : ℝ)),
      x₁ < x₂ ∧ x₂ < x₃ ∧ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂, x₃} ∧
      IsAttractingFixedPt
        ((mapsTo_diagMapF_Ioi (by linarith) ((LHat1_pos hθ).trans hL.1)).restrict
          (diagMapF θ L) (Ioi 0) (Ioi 0)) ⟨x₁, hx₁⟩ ∧
      IsRepellingFixedPt
        ((mapsTo_diagMapF_Ioi (by linarith) ((LHat1_pos hθ).trans hL.1)).restrict
          (diagMapF θ L) (Ioi 0) (Ioi 0)) ⟨x₂, hx₂⟩ ∧
      IsAttractingFixedPt
        ((mapsTo_diagMapF_Ioi (by linarith) ((LHat1_pos hθ).trans hL.1)).restrict
          (diagMapF θ L) (Ioi 0) (Ioi 0)) ⟨x₃, hx₃⟩ := by
  have hL0 : 0 < L := (LHat1_pos hθ).trans hL.1
  obtain ⟨x₁, x₂, x₃, hx₁, hlt12, hlt23, hset, hq1, hq2, hq3⟩ := case3_quad_signs hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  have hfix₃ : IsFixedPt (diagMapF θ L) x₃ :=
    (show x₃ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hset]; simp).2
  exact ⟨x₁, x₂, x₃, hx₁, hx₁.trans hlt12, (hx₁.trans hlt12).trans hlt23, hlt12, hlt23, hset,
    isAttractingFixedPt_diagMapF_of_quadAux_pos (by linarith) hL0 hx₁ hfix₁ hq1,
    isRepellingFixedPt_diagMapF_of_quadAux_neg (by linarith) hL0 (hx₁.trans hlt12) hfix₂ hq2,
    isAttractingFixedPt_diagMapF_of_quadAux_pos (by linarith) hL0
      ((hx₁.trans hlt12).trans hlt23) hfix₃ hq3⟩

end FixedPtStability

/-! ### Nonexistence of $p$-Periodic Points for $p \ge 2$ (Section 3.3, Lemma 6) -/

section NoPeriodicPts

private lemma diagMapF_iterate_two_sub_identity (a b x : ℝ)
    (ha : a + x ≠ 0) (hden2 : a * (a + x) ^ 2 + b * (1 + x) ^ 2 ≠ 0) :
    b * ((1 + b * ((1 + x) / (a + x)) ^ 2) / (a + b * ((1 + x) / (a + x)) ^ 2)) ^ 2 - x =
      (b * (1 + x) ^ 2 - x * (a + x) ^ 2) *
        ((a + b) ^ 2 * x ^ 2 + (2 * a ^ 3 + a ^ 2 * b + 4 * a * b + 2 * b ^ 2 - b) * x +
          (a ^ 2 + b) ^ 2) /
      (a * (a + x) ^ 2 + b * (1 + x) ^ 2) ^ 2 := by
  have hay : a + b * ((1 + x) / (a + x)) ^ 2 ≠ 0 := fun h ↦ hden2 <| by
    calc a * (a + x) ^ 2 + b * (1 + x) ^ 2
        = (a + b * ((1 + x) / (a + x)) ^ 2) * (a + x) ^ 2 := by field_simp [ha]
      _ = 0 := by rw [h, zero_mul]
  field_simp [ha, hay, hden2]; ring

private lemma diagMapF_quad_pos {a b : ℝ} (ha_gt : 1 / 2 < a) (ha_ne : a ≠ 1) (hb : 0 < b)
    (x : ℝ) :
    0 < (a + b) ^ 2 * x ^ 2 + (2 * a ^ 3 + a ^ 2 * b + 4 * a * b + 2 * b ^ 2 - b) * x +
      (a ^ 2 + b) ^ 2 := by
  have hlead : 0 < (a + b) ^ 2 := sq_pos_of_pos (by linarith)
  have hdisc : (2 * a ^ 3 + a ^ 2 * b + 4 * a * b + 2 * b ^ 2 - b) ^ 2 -
      4 * (a + b) ^ 2 * (a ^ 2 + b) ^ 2 =
      -b * (a - 1) ^ 2 * (4 * a ^ 3 + 3 * a ^ 2 * b + 6 * a * b + 4 * b ^ 2 - b) := by ring
  have hfac : 0 < 4 * a ^ 3 + 3 * a ^ 2 * b + 6 * a * b + 4 * b ^ 2 - b := by
    have h1 : 0 < 4 * a ^ 3 := by positivity
    have h2 : 0 < 3 * a ^ 2 * b := by positivity
    have h3 : 0 < 4 * b ^ 2 := by positivity
    have h4 : 0 < 6 * a * b - b := by nlinarith
    linarith
  have hD_neg : (2 * a ^ 3 + a ^ 2 * b + 4 * a * b + 2 * b ^ 2 - b) ^ 2 <
      4 * (a + b) ^ 2 * (a ^ 2 + b) ^ 2 := by
    have hprod : 0 < b * (a - 1) ^ 2 * (4 * a ^ 3 + 3 * a ^ 2 * b + 6 * a * b + 4 * b ^ 2 - b) :=
      mul_pos (mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr ha_ne))) hfac
    linarith
  have hsq : 0 ≤ (2 * (a + b) ^ 2 * x + (2 * a ^ 3 + a ^ 2 * b + 4 * a * b + 2 * b ^ 2 - b)) ^ 2 :=
    sq_nonneg _
  nlinarith

/-- Algebraic $p = 2$ step of Lemma 6 (Eq. (3.6), lines 598–608): for $\theta > 0$, $L > 0$,
and $x > 0$, every $2$-periodic point of `diagMapF θ L` is already a fixed point. -/
theorem isFixedPt_diagMapF_of_iterate_two_eq {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hx : 0 < x)
    (h2 : (diagMapF θ L)^[2] x = x) :
    IsFixedPt (diagMapF θ L) x := by
  by_cases hθ1 : θ = 1
  · subst hθ1
    rw [Function.iterate_succ_apply', Function.iterate_one,
      diagMapF_one_apply L (diagMapF 1 L x) (by linarith [diagMapF_pos zero_lt_one hL hx.le])]
      at h2
    rw [IsFixedPt, diagMapF_one_apply L x (by linarith)]; exact h2
  · let a : ℝ := (1 + θ) / 2
    let b : ℝ := L / 4
    have ha_gt : 1 / 2 < a := by dsimp [a]; linarith
    have ha_ne : a ≠ 1 := by dsimp [a]; intro h; apply hθ1; linarith
    have hb_pos : 0 < b := by dsimp [b]; linarith
    have hf_ab : ∀ t : ℝ, diagMapF θ L t = b * ((1 + t) / (a + t)) ^ 2 := fun t ↦ by
      dsimp [a, b]; field_simp; ring
    have ha_x : a + x ≠ 0 := by linarith
    have hden2_pos : 0 < a * (a + x) ^ 2 + b * (1 + x) ^ 2 := by
      have h1 : 0 < a * (a + x) ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero ha_x)
      have h2' : 0 ≤ b * (1 + x) ^ 2 := mul_nonneg hb_pos.le (sq_nonneg _)
      linarith
    have hff_sub : (diagMapF θ L)^[2] x - x = 0 := sub_eq_zero.mpr h2
    rw [Function.iterate_succ_apply', Function.iterate_one, hf_ab, hf_ab,
      diagMapF_iterate_two_sub_identity a b x ha_x hden2_pos.ne'] at hff_sub
    have hnum_zero := (div_eq_zero_iff.mp hff_sub).resolve_right (pow_ne_zero 2 hden2_pos.ne')
    have hfac_zero : b * (1 + x) ^ 2 - x * (a + x) ^ 2 = 0 :=
      (mul_eq_zero.mp hnum_zero).resolve_right (diagMapF_quad_pos ha_gt ha_ne hb_pos x).ne'
    rw [IsFixedPt, hf_ab]; field_simp [ha_x]; linarith

/-- Every periodic point of `diagMapF θ L` in $(0, \infty)$ is a fixed point (via Coppel's theorem
on $[0, L]$). -/
theorem isFixedPt_diagMapF_of_isPeriodicPt {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hx : 0 < x)
    {p : ℕ} (hp : 1 ≤ p) (hper : IsPeriodicPt (diagMapF θ L) p x) :
    IsFixedPt (diagMapF θ L) x := by
  have hmaps_Ici : MapsTo (diagMapF θ L) (Ici 0) (Ici 0) :=
    fun _ ht ↦ (diagMapF_pos hθ hL ht).le
  have hx_Icc : x ∈ Icc 0 L := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hx' : (diagMapF θ L)^[k + 1] x = x := hper
    rw [← hx', Function.iterate_succ_apply']
    have hk_nonneg : 0 ≤ (diagMapF θ L)^[k] x := hmaps_Ici.iterate k hx.le
    exact ⟨(diagMapF_pos hθ hL hk_nonneg).le, (diagMapF_lt_L hθ hL hk_nonneg).le⟩
  have hfix2_eq : fixedPoints ((diagMapF θ L)^[2]) ∩ Icc 0 L =
      fixedPoints (diagMapF θ L) ∩ Icc 0 L := by
    ext y; simp only [mem_inter_iff, mem_fixedPoints]
    refine ⟨fun ⟨hy2, hy_Icc⟩ ↦ ⟨?_, hy_Icc⟩, fun ⟨hy, hy_Icc⟩ ↦ ⟨hy.iterate 2, hy_Icc⟩⟩
    have hy_pos : 0 < y := by
      have hy2' : (diagMapF θ L)^[2] y = y := hy2
      rw [← hy2', Function.iterate_succ_apply', Function.iterate_one]
      exact diagMapF_pos hθ hL (diagMapF_pos hθ hL hy_Icc.1).le
    exact isFixedPt_diagMapF_of_iterate_two_eq hθ hL hy_pos hy2
  have hcoppel := (Dynamics.periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq hL.le
    ((continuousOn_diagMapF_Ici hθ L).mono Icc_subset_Ici_self)
    (mapsTo_diagMapF_Icc hθ hL)).mpr hfix2_eq
  have hmem : x ∈ periodicPts (diagMapF θ L) ∩ Icc 0 L := ⟨⟨p, by omega, hper⟩, hx_Icc⟩
  rw [hcoppel] at hmem; exact hmem.1

/-- Lemma 6 (line 595): for $\theta > 0$ and $L > 0$, `diagMapF θ L` has no $p$-periodic point in
$(0, \infty)$ for any $p \ge 2$. -/
theorem no_periodicPt_ge_two_diagMapF {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) {p : ℕ} (hp : 2 ≤ p)
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    minimalPeriod (diagMapF θ L) x ≠ p := by
  intro hmp
  have hfix := isFixedPt_diagMapF_of_isPeriodicPt hθ hL hx (by omega)
    (hmp ▸ isPeriodicPt_minimalPeriod (diagMapF θ L) x)
  have h1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  omega

/-- Lemma 6 on $M_0$ (line 595): for $\theta > 0$ and $L > 0$, `opWSym θ L` has no $p$-periodic
point in $M_0$ for any $p \ge 2$. -/
theorem no_periodicPt_ge_two_opWSym_setMZero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) {p : ℕ}
    (hp : 2 ≤ p) {z : ℝ × ℝ} (hz : z ∈ setMZero) :
    minimalPeriod (opWSym θ L) z ≠ p := by
  rcases z with ⟨x, y⟩; obtain ⟨hpos, heq⟩ := hz
  obtain ⟨_, hy_pos⟩ := (mem_r2Pos_iff _).mp hpos; dsimp at heq; subst heq
  intro hmp
  have hper : (opWSym θ L)^[p] (x, x) = (x, x) :=
    hmp ▸ isPeriodicPt_minimalPeriod (opWSym θ L) (x, x)
  rw [iterate_opWSym_diag] at hper
  have hfix_diag := isFixedPt_diagMapF_of_isPeriodicPt hθ hL hy_pos (by omega)
    (Prod.ext_iff.mp hper).1
  have hfix : IsFixedPt (opWSym θ L) (x, x) :=
    (isFixedPt_opWSym_diag_iff θ L x).mpr hfix_diag
  have h1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  omega

end NoPeriodicPts

/-! ### Convergence of Trajectories on $M_0$ (Section 3.3, Theorem 3) -/

section ConvergenceM0

private lemma tendsto_iterate_of_strictMonoOn_lt {g : ℝ → ℝ} {a b x₀ : ℝ} (ha : 0 ≤ a)
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_mono : StrictMonoOn g (Ioi 0))
    (hgb : IsFixedPt g b) (hgt : ∀ x ∈ Ioo a b, x < g x) (hx₀ : x₀ ∈ Ioo a b) :
    Tendsto (fun n ↦ g^[n] x₀) atTop (nhds b) := by
  have hx₀_pos : 0 < x₀ := ha.trans_lt hx₀.1
  have hiter : ∀ n : ℕ, g^[n] x₀ ∈ Ioo a b := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.trans (hgt _ ih), ?_⟩
      have := hg_mono (ha.trans_lt ih.1) (hx₀_pos.trans hx₀.2) ih.2; rwa [hgb] at this
  have hbdd : BddAbove (range (fun n ↦ g^[n] x₀)) := ⟨b, by rintro _ ⟨n, rfl⟩; exact (hiter n).2.le⟩
  set c : ℝ := ⨆ n, g^[n] x₀
  have ht : Tendsto (fun n ↦ g^[n] x₀) atTop (nhds c) := tendsto_atTop_ciSup
    (monotone_nat_of_le_succ fun n ↦ by
      rw [Function.iterate_succ_apply']; exact (hgt _ (hiter n)).le) hbdd
  have hc_ge : x₀ ≤ c := le_ciSup hbdd 0
  have hc_le : c ≤ b := ciSup_le fun n ↦ (hiter n).2.le
  have ht2 : Tendsto (fun n ↦ g (g^[n] x₀)) atTop (nhds c) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr ht
    simp only [Function.iterate_succ_apply'] at h; exact h
  have hgc : g c = c := tendsto_nhds_unique
    ((hg_cont.continuousAt (isOpen_Ioi.mem_nhds (hx₀_pos.trans_le hc_ge))).tendsto.comp ht) ht2
  rcases eq_or_lt_of_le hc_le with rfl | hc_lt
  · exact ht
  · exact absurd hgc (hgt c ⟨hx₀.1.trans_le hc_ge, hc_lt⟩).ne'

private lemma tendsto_iterate_of_strictMonoOn_gt_Ioo {g : ℝ → ℝ} {a b x₀ : ℝ} (ha : 0 < a)
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_mono : StrictMonoOn g (Ioi 0))
    (hga : IsFixedPt g a) (hlt : ∀ x ∈ Ioo a b, g x < x) (hx₀ : x₀ ∈ Ioo a b) :
    Tendsto (fun n ↦ g^[n] x₀) atTop (nhds a) := by
  have hiter : ∀ n : ℕ, g^[n] x₀ ∈ Ioo a b := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, (hlt _ ih).trans ih.2⟩
      have := hg_mono ha (ha.trans ih.1) ih.1; rwa [hga] at this
  have hbdd : BddBelow (range (fun n ↦ g^[n] x₀)) := ⟨a, by rintro _ ⟨n, rfl⟩; exact (hiter n).1.le⟩
  set c : ℝ := ⨅ n, g^[n] x₀
  have ht : Tendsto (fun n ↦ g^[n] x₀) atTop (nhds c) := tendsto_atTop_ciInf
    (antitone_nat_of_succ_le fun n ↦ by
      rw [Function.iterate_succ_apply']; exact (hlt _ (hiter n)).le) hbdd
  have hc_ge : a ≤ c := le_ciInf fun n ↦ (hiter n).1.le
  have hc_le : c ≤ x₀ := ciInf_le hbdd 0
  have ht2 : Tendsto (fun n ↦ g (g^[n] x₀)) atTop (nhds c) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr ht
    simp only [Function.iterate_succ_apply'] at h; exact h
  have hgc : g c = c := tendsto_nhds_unique
    ((hg_cont.continuousAt (isOpen_Ioi.mem_nhds (ha.trans_le hc_ge))).tendsto.comp ht) ht2
  rcases eq_or_lt_of_le hc_ge with rfl | hc_gt
  · exact ht
  · exact absurd hgc (hlt c ⟨hc_gt, hc_le.trans_lt hx₀.2⟩).ne

private lemma sign_sub_self_on_Ioo_of_left_lt {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hga : a < g a)
    (hnofix : ∀ x ∈ Ioo a b, g x ≠ x) : ∀ x ∈ Ioo a b, x < g x := by
  intro x hx; by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hnofix x hx heq
  · obtain ⟨c, hc, hc_eq⟩ := intermediate_value_Icc' hx.1.le
      ((hg_cont.mono (Icc_subset_Icc_right hx.2.le)).sub continuousOn_id)
      ⟨sub_nonpos.mpr hlt.le, sub_nonneg.mpr hga.le⟩
    have hgc : g c = c := sub_eq_zero.mp hc_eq
    have hca : c ≠ a := fun h ↦ by rw [h] at hgc; linarith
    exact hnofix c ⟨lt_of_le_of_ne hc.1 hca.symm, hc.2.trans_lt hx.2⟩ hgc

private lemma sign_self_sub_on_Ioi_of_upper {g : ℝ → ℝ} {a B : ℝ} (ha : 0 ≤ a)
    (hg_cont : ContinuousOn g (Ici 0)) (hnofix : ∀ x ∈ Ioi a, g x ≠ x)
    (hupper : ∀ x : ℝ, 0 ≤ x → g x ≤ B) : ∀ x ∈ Ioi a, g x < x := by
  intro x hx; by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · exact hnofix x hx heq.symm
  · let M : ℝ := max x B + 1
    have hMx : x < M := by dsimp [M]; linarith [le_max_left x B]
    have hMB : B < M := by dsimp [M]; linarith [le_max_right x B]
    have hM_le : g M ≤ B := hupper M ((ha.trans_lt hx).le.trans hMx.le)
    obtain ⟨c, hc, hc_eq⟩ := intermediate_value_Icc' hMx.le
      ((hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (ha.trans_lt hx).le))).sub
        continuousOn_id) ⟨sub_nonpos.mpr (by dsimp; linarith), sub_nonneg.mpr hgt.le⟩
    exact hnofix c (hx.trans_le hc.1) (sub_eq_zero.mp hc_eq)

private lemma sign_const_on_Ioo {g : ℝ → ℝ} {a b y₀ : ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hnofix : ∀ x ∈ Ioo a b, g x ≠ x)
    (hy₀ : y₀ ∈ Ioo a b) (hy₀_lt : y₀ < g y₀) : ∀ x ∈ Ioo a b, x < g x := by
  intro x hx; by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hnofix x hx heq
  · have hd : ContinuousOn (fun t ↦ g t - t) (Icc a b) := hg_cont.sub continuousOn_id
    rcases le_total y₀ x with h | h
    · obtain ⟨d, hm, he⟩ := intermediate_value_Icc' h (hd.mono (Icc_subset_Icc hy₀.1.le hx.2.le))
        ⟨sub_nonpos.mpr hlt.le, sub_nonneg.mpr hy₀_lt.le⟩
      exact hnofix d ⟨hy₀.1.trans_le hm.1, hm.2.trans_lt hx.2⟩ (sub_eq_zero.mp he)
    · obtain ⟨d, hm, he⟩ := intermediate_value_Icc h (hd.mono (Icc_subset_Icc hx.1.le hy₀.2.le))
        ⟨sub_nonpos.mpr hlt.le, sub_nonneg.mpr hy₀_lt.le⟩
      exact hnofix d ⟨hx.1.trans_le hm.1, hm.2.trans_lt hy₀.2⟩ (sub_eq_zero.mp he)

private lemma sign_const_on_Ioo' {g : ℝ → ℝ} {a b y₀ : ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hnofix : ∀ x ∈ Ioo a b, g x ≠ x)
    (hy₀ : y₀ ∈ Ioo a b) (hy₀_gt : g y₀ < y₀) : ∀ x ∈ Ioo a b, g x < x := by
  intro x hx; by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · exact hnofix x hx heq.symm
  · have hd : ContinuousOn (fun t ↦ g t - t) (Icc a b) := hg_cont.sub continuousOn_id
    rcases le_total y₀ x with h | h
    · obtain ⟨d, hm, he⟩ := intermediate_value_Icc h (hd.mono (Icc_subset_Icc hy₀.1.le hx.2.le))
        ⟨sub_nonpos.mpr hy₀_gt.le, sub_nonneg.mpr hgt.le⟩
      exact hnofix d ⟨hy₀.1.trans_le hm.1, hm.2.trans_lt hx.2⟩ (sub_eq_zero.mp he)
    · obtain ⟨d, hm, he⟩ := intermediate_value_Icc' h (hd.mono (Icc_subset_Icc hx.1.le hy₀.2.le))
        ⟨sub_nonpos.mpr hy₀_gt.le, sub_nonneg.mpr hgt.le⟩
      exact hnofix d ⟨hx.1.trans_le hm.1, hm.2.trans_lt hy₀.2⟩ (sub_eq_zero.mp he)

private lemma exists_lt_apply_of_deriv_lt_one_right {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hg_c1 : ContDiffOn ℝ 1 g (Ioi 0)) (hfix : IsFixedPt g b)
    (hderiv : deriv g b < 1) : ∃ y₀ ∈ Ioo a b, y₀ < g y₀ := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((hg_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
      (isOpen_Ioi.mem_nhds hb)).eventually (gt_mem_nhds hderiv) |>.and (isOpen_Ioi.mem_nhds hb))
  let y₀ : ℝ := b - min ((b - a) / 2) (δ / 2)
  have hy₀_a : a < y₀ := by dsimp [y₀]; linarith [min_le_left ((b - a) / 2) (δ / 2)]
  have hy₀_b : y₀ < b := by
    dsimp [y₀]; linarith [lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδ_pos)]
  have hseg : Icc y₀ b ⊆ Metric.ball b δ := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : b - y₀ < δ := by dsimp [y₀]; linarith [min_le_right ((b - a) / 2) (δ / 2)]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hdiff : DifferentiableOn ℝ g (Icc y₀ b) := fun z hz ↦
    ((hg_c1.differentiableOn one_ne_zero z (hδ (hseg hz)).2).differentiableAt
      (isOpen_Ioi.mem_nhds (hδ (hseg hz)).2)).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hy₀_b hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  have hc_d : deriv g c < 1 := (hδ (hseg (Ioo_subset_Icc_self hc))).1
  have heq : g b - g y₀ = deriv g c * (b - y₀) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hy₀_b.ne')]
  rw [hfix] at heq; exact ⟨y₀, ⟨hy₀_a, hy₀_b⟩, by nlinarith⟩

private lemma exists_apply_lt_of_deriv_lt_one_left {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hg_c1 : ContDiffOn ℝ 1 g (Ioi 0)) (hfix : IsFixedPt g a)
    (hderiv : deriv g a < 1) : ∃ y₀ ∈ Ioo a b, g y₀ < y₀ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((hg_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
      (isOpen_Ioi.mem_nhds ha)).eventually (gt_mem_nhds hderiv) |>.and (isOpen_Ioi.mem_nhds ha))
  let y₀ : ℝ := a + min ((b - a) / 2) (δ / 2)
  have hy₀_a : a < y₀ := by
    dsimp [y₀]; linarith [lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδ_pos)]
  have hy₀_b : y₀ < b := by dsimp [y₀]; linarith [min_le_left ((b - a) / 2) (δ / 2)]
  have hseg : Icc a y₀ ⊆ Metric.ball a δ := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : y₀ - a < δ := by dsimp [y₀]; linarith [min_le_right ((b - a) / 2) (δ / 2)]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hdiff : DifferentiableOn ℝ g (Icc a y₀) := fun z hz ↦
    ((hg_c1.differentiableOn one_ne_zero z (hδ (hseg hz)).2).differentiableAt
      (isOpen_Ioi.mem_nhds (hδ (hseg hz)).2)).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hy₀_a hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  have hc_d : deriv g c < 1 := (hδ (hseg (Ioo_subset_Icc_self hc))).1
  have heq : g y₀ - g a = deriv g c * (y₀ - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hy₀_a.ne')]
  rw [hfix] at heq; exact ⟨y₀, ⟨hy₀_a, hy₀_b⟩, by nlinarith⟩

private lemma tendsto_nat_of_even_odd {u : ℕ → ℝ} {c : ℝ}
    (heven : Tendsto (fun k ↦ u (2 * k)) atTop (nhds c))
    (hodd : Tendsto (fun k ↦ u (2 * k + 1)) atTop (nhds c)) :
    Tendsto u atTop (nhds c) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢; intro ε hε
  obtain ⟨N1, hN1⟩ := heven ε hε; obtain ⟨N2, hN2⟩ := hodd ε hε
  refine ⟨2 * max N1 N2, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

private lemma not_isFixedPt_Ioo_of_subset {θ L a b : ℝ} {S : Set ℝ}
    (hset : {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = S)
    (ha : 0 ≤ a) (hS : ∀ z ∈ S, z ≤ a ∨ b ≤ z) :
    ∀ y ∈ Ioo a b, diagMapF θ L y ≠ y := fun y hy hfix ↦ by
  have hm : y ∈ S := by rw [← hset]; exact ⟨ha.trans_lt hy.1, hfix⟩
  rcases hS y hm with h | h <;> linarith [hy.1, hy.2]

private lemma not_isFixedPt_Ioi_of_subset {θ L a : ℝ} {S : Set ℝ}
    (hset : {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = S)
    (ha : 0 ≤ a) (hS : ∀ z ∈ S, z ≤ a) :
    ∀ y ∈ Ioi a, diagMapF θ L y ≠ y := fun y hy hfix ↦ by
  have hm : y ∈ S := by rw [← hset]; exact ⟨ha.trans_lt hy, hfix⟩
  linarith [hS y hm, show a < y from hy]

private lemma tendsto_diagMapF_left {θ L b : ℝ} (hθ : 1 < θ) (hL : 0 < L)
    (hfix : IsFixedPt (diagMapF θ L) b) (hnofix : ∀ y ∈ Ioo 0 b, diagMapF θ L y ≠ y) :
    ∀ x ∈ Ioo 0 b, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds b) := fun _ hx ↦
  tendsto_iterate_of_strictMonoOn_lt le_rfl
    ((continuousOn_diagMapF_Ici (by linarith) L).mono Ioi_subset_Ici_self)
    (strictMonoOn_diagMapF_Ioi hθ hL) hfix
    (sign_sub_self_on_Ioo_of_left_lt
      ((continuousOn_diagMapF_Ici (by linarith) L).mono Icc_subset_Ici_self)
      (diagMapF_pos (by linarith) hL le_rfl) hnofix) hx

private lemma tendsto_diagMapF_right {θ L a : ℝ} (hθ : 1 < θ) (hL : 0 < L) (ha : 0 < a)
    (hfix : IsFixedPt (diagMapF θ L) a) (hnofix : ∀ y ∈ Ioi a, diagMapF θ L y ≠ y) :
    ∀ x ∈ Ioi a, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds a) := fun _ hx ↦
  tendsto_iterate_of_strictMonoOn_gt_Ioo ha
    ((continuousOn_diagMapF_Ici (by linarith) L).mono Ioi_subset_Ici_self)
    (strictMonoOn_diagMapF_Ioi hθ hL) hfix
    (fun x hx ↦ sign_self_sub_on_Ioi_of_upper ha.le (continuousOn_diagMapF_Ici (by linarith) L)
      hnofix (fun _ ht ↦ (diagMapF_lt_L (by linarith) hL ht).le) x hx.1)
    ⟨hx, lt_add_one _⟩

private lemma tendsto_diagMapF_Ioo_left {θ L a b : ℝ} (hθ : 1 < θ) (hL : 0 < L) (ha : 0 < a)
    (hab : a < b) (hfix : IsFixedPt (diagMapF θ L) a) (hderiv : deriv (diagMapF θ L) a < 1)
    (hnofix : ∀ y ∈ Ioo a b, diagMapF θ L y ≠ y) :
    ∀ x ∈ Ioo a b, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds a) := fun _ hx ↦ by
  obtain ⟨y₀, hy₀, hy₀_gt⟩ :=
    exists_apply_lt_of_deriv_lt_one_left ha hab (contDiffOn_diagMapF (by linarith) L) hfix hderiv
  exact tendsto_iterate_of_strictMonoOn_gt_Ioo ha
    ((continuousOn_diagMapF_Ici (by linarith) L).mono Ioi_subset_Ici_self)
    (strictMonoOn_diagMapF_Ioi hθ hL) hfix
    (sign_const_on_Ioo' ((continuousOn_diagMapF_Ici (by linarith) L).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha.le))) hnofix hy₀ hy₀_gt) hx

private lemma tendsto_diagMapF_Ioo_right {θ L a b : ℝ} (hθ : 1 < θ) (hL : 0 < L) (ha : 0 < a)
    (hab : a < b) (hfix : IsFixedPt (diagMapF θ L) b) (hderiv : deriv (diagMapF θ L) b < 1)
    (hnofix : ∀ y ∈ Ioo a b, diagMapF θ L y ≠ y) :
    ∀ x ∈ Ioo a b, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds b) := fun _ hx ↦ by
  obtain ⟨y₀, hy₀, hy₀_lt⟩ :=
    exists_lt_apply_of_deriv_lt_one_right ha hab (contDiffOn_diagMapF (by linarith) L) hfix hderiv
  exact tendsto_iterate_of_strictMonoOn_lt ha.le
    ((continuousOn_diagMapF_Ici (by linarith) L).mono Ioi_subset_Ici_self)
    (strictMonoOn_diagMapF_Ioi hθ hL) hfix
    (sign_const_on_Ioo ((continuousOn_diagMapF_Ici (by linarith) L).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha.le))) hnofix hy₀ hy₀_lt) hx

private lemma tendsto_diagMapF_basin_Ioo {θ L x₁ b : ℝ} {S : Set ℝ} (hθ : 1 < θ) (hL : 0 < L)
    (hx₁ : 0 < x₁) (hlt : x₁ < b) (hfix₁ : IsFixedPt (diagMapF θ L) x₁)
    (hderiv1 : deriv (diagMapF θ L) x₁ < 1)
    (hset : {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = S)
    (hS : ∀ z ∈ S, z = x₁ ∨ b ≤ z) :
    ∀ x ∈ Ioo 0 b, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₁) := by
  intro x hx
  rcases lt_trichotomy x x₁ with hlt' | rfl | hgt'
  · exact tendsto_diagMapF_left hθ hL hfix₁
      (not_isFixedPt_Ioo_of_subset hset le_rfl fun z hz ↦
        Or.inr ((hS z hz).elim ge_of_eq (hlt.le.trans ·))) x ⟨hx.1, hlt'⟩
  · exact tendsto_const_nhds.congr fun n ↦ (hfix₁.iterate n).symm
  · exact tendsto_diagMapF_Ioo_left hθ hL hx₁ hlt hfix₁ hderiv1
      (not_isFixedPt_Ioo_of_subset hset hx₁.le fun z hz ↦ (hS z hz).imp_left le_of_eq)
      x ⟨hgt', hx.2⟩

private lemma tendsto_diagMapF_basin_Ioi {θ L a x₃ : ℝ} {S : Set ℝ} (hθ : 1 < θ) (hL : 0 < L)
    (ha : 0 < a) (hlt : a < x₃) (hfix₃ : IsFixedPt (diagMapF θ L) x₃)
    (hderiv3 : deriv (diagMapF θ L) x₃ < 1)
    (hset : {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = S)
    (hS : ∀ z ∈ S, z ≤ a ∨ z = x₃) :
    ∀ x ∈ Ioi a, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₃) := by
  intro x hx
  rcases lt_trichotomy x x₃ with hlt' | rfl | hgt'
  · exact tendsto_diagMapF_Ioo_right hθ hL ha hlt hfix₃ hderiv3
      (not_isFixedPt_Ioo_of_subset hset ha.le fun z hz ↦ (hS z hz).imp_right ge_of_eq)
      x ⟨hx, hlt'⟩
  · exact tendsto_const_nhds.congr fun n ↦ (hfix₃.iterate n).symm
  · exact tendsto_diagMapF_right hθ hL (ha.trans hlt) hfix₃
      (not_isFixedPt_Ioi_of_subset hset (ha.trans hlt).le fun z hz ↦
        (hS z hz).elim (fun h ↦ h.trans hlt.le) le_of_eq) x hgt'

/-- Theorem 3(1) (line 615): in the unique-fixed-point regime, $\lim_{n \to \infty} f^n(x) = x_1$
for every $x \in (0, \infty)$. -/
theorem tendsto_iterate_diagMapF_case1 {θ L : ℝ}
    (hcase : (0 < θ ∧ θ ≤ 17 ∧ 0 < L) ∨
      (17 < θ ∧ 0 < L ∧ (L < LHat1 θ ∨ LHat2 θ < L))) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁} ∧
      ∀ x ∈ Ioi (0 : ℝ), Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₁) := by
  have hθ0 : 0 < θ := by rcases hcase with h | h <;> linarith
  have hL0 : 0 < L := by rcases hcase with h | h <;> linarith
  obtain ⟨x₁, hx₁_pos, hset⟩ := fixedPoints_diagMapF_Ioi_case1 hcase
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {y ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) y} by rw [hset]; rfl).2
  refine ⟨x₁, hx₁_pos, hset, fun x hx ↦ ?_⟩
  rcases lt_trichotomy θ 1 with hθ_lt1 | rfl | hθ_gt1
  · let g : ℝ → ℝ := (diagMapF θ L)^[2]
    have hg_cont_Ici : ContinuousOn g (Ici 0) :=
      (continuousOn_diagMapF_Ici hθ0 L).comp (continuousOn_diagMapF_Ici hθ0 L)
        (fun _ ht ↦ (diagMapF_pos hθ0 hL0 ht).le)
    have hanti := strictAntiOn_diagMapF_Ioi hθ0 hθ_lt1 hL0
    have hg_mono : StrictMonoOn g (Ioi 0) := fun u hu v hv huv ↦
      hanti (diagMapF_pos hθ0 hL0 hv.le) (diagMapF_pos hθ0 hL0 hu.le) (hanti hu hv huv)
    have hg_nofix : ∀ y ∈ Ioi (0 : ℝ), y ≠ x₁ → g y ≠ y := fun y hy hy_ne hgy ↦ hy_ne <| by
      have hm : y ∈ {z ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) z} :=
        ⟨hy, isFixedPt_diagMapF_of_iterate_two_eq hθ0 hL0 hy hgy⟩
      rwa [hset, mem_singleton_iff] at hm
    have hg_tendsto : ∀ y ∈ Ioi (0 : ℝ), Tendsto (fun k ↦ g^[k] y) atTop (nhds x₁) := fun y hy ↦ by
      rcases lt_trichotomy y x₁ with hlt | heq | hgt
      · exact tendsto_iterate_of_strictMonoOn_lt le_rfl (hg_cont_Ici.mono Ioi_subset_Ici_self)
          hg_mono (hfix₁.iterate 2) (sign_sub_self_on_Ioo_of_left_lt
            (hg_cont_Ici.mono Icc_subset_Ici_self)
            (diagMapF_pos hθ0 hL0 (diagMapF_pos hθ0 hL0 le_rfl).le)
            (fun z hz ↦ hg_nofix z hz.1 hz.2.ne)) ⟨hy, hlt⟩
      · rw [heq]; exact tendsto_const_nhds.congr fun k ↦ ((hfix₁.iterate 2).iterate k).symm
      · exact tendsto_iterate_of_strictMonoOn_gt_Ioo hx₁_pos (hg_cont_Ici.mono Ioi_subset_Ici_self)
          hg_mono (hfix₁.iterate 2) (fun z hz ↦ sign_self_sub_on_Ioi_of_upper hx₁_pos.le hg_cont_Ici
            (fun w hw ↦ hg_nofix w (hx₁_pos.trans hw) (ne_of_gt hw))
            (fun w hw ↦ (diagMapF_lt_L hθ0 hL0 (diagMapF_pos hθ0 hL0 hw).le).le) z hz.1)
          ⟨hgt, lt_add_one _⟩
    refine tendsto_nat_of_even_odd ?_ ?_
    · simpa only [g, ← Function.iterate_mul] using hg_tendsto x hx
    · simpa only [g, ← Function.iterate_mul, Function.iterate_succ_apply] using
        hg_tendsto (diagMapF θ L x) (diagMapF_pos hθ0 hL0 hx.le)
  · have hx₁_eq : x₁ = L / 4 := by
      have h1 := hfix₁; rw [IsFixedPt, diagMapF_one_apply L x₁ (by linarith)] at h1; exact h1.symm
    subst hx₁_eq
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Function.iterate_succ_apply']
    have hk_nonneg : 0 ≤ (diagMapF 1 L)^[k] x :=
      (MapsTo.iterate (s := Ici (0 : ℝ)) (fun _ ht ↦ (diagMapF_pos zero_lt_one hL0 ht).le) k) hx.le
    exact diagMapF_one_apply L _ (by linarith)
  · rcases lt_trichotomy x x₁ with hlt | heq | hgt
    · exact tendsto_diagMapF_left hθ_gt1 hL0 hfix₁
        (not_isFixedPt_Ioo_of_subset hset le_rfl (by simp)) x ⟨hx, hlt⟩
    · rw [heq]; exact tendsto_const_nhds.congr fun n ↦ (hfix₁.iterate n).symm
    · exact tendsto_diagMapF_right hθ_gt1 hL0 hx₁_pos hfix₁
        (not_isFixedPt_Ioi_of_subset hset hx₁_pos.le (by simp)) x hgt

/-- Theorem 3(2) (lines 617–624, case $L = \hat{L}_1(\theta)$). -/
theorem tendsto_iterate_diagMapF_case2a {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat1 θ) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂} ∧
      (∀ x ∈ Ioo 0 x₂, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₁)) ∧
      (∀ x ∈ Ici x₂, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₂)) := by
  have hL0 : 0 < L := hL ▸ LHat1_pos hθ
  obtain ⟨x₁, x₂, hx₁, hlt12, hset, hq1, _⟩ := case2a_quad_signs hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {y ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) y} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {y ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) y} by rw [hset]; simp).2
  refine ⟨x₁, x₂, hx₁, hlt12, hset,
    tendsto_diagMapF_basin_Ioo (by linarith) hL0 hx₁ hlt12 hfix₁
      (deriv_diagMapF_lt_one_of_quadAux_pos (by linarith) hx₁ hfix₁ hq1) hset
      (by rintro z (rfl | rfl) <;> simp),
    fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hgt
  · exact tendsto_const_nhds.congr fun n ↦ (hfix₂.iterate n).symm
  · exact tendsto_diagMapF_right (by linarith) hL0 (hx₁.trans hlt12) hfix₂
      (not_isFixedPt_Ioi_of_subset hset (hx₁.trans hlt12).le
        (by rintro z (rfl | rfl) <;> linarith)) x hgt

/-- Theorem 3(2) (lines 617–624, case $L = \hat{L}_2(\theta)$). -/
theorem tendsto_iterate_diagMapF_case2b {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat2 θ) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂} ∧
      (∀ x ∈ Ioc 0 x₁, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₁)) ∧
      (∀ x ∈ Ioi x₁, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₂)) := by
  have hL0 : 0 < L := hL ▸ (LHat1_pos hθ).trans (LHat1_lt_LHat2 hθ)
  obtain ⟨x₁, x₂, hx₁, hlt12, hset, _, hq2⟩ := case2b_quad_signs hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {y ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) y} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {y ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) y} by rw [hset]; simp).2
  refine ⟨x₁, x₂, hx₁, hlt12, hset, fun x hx ↦ ?_,
    tendsto_diagMapF_basin_Ioi (by linarith) hL0 hx₁ hlt12 hfix₂
      (deriv_diagMapF_lt_one_of_quadAux_pos (by linarith) (hx₁.trans hlt12) hfix₂ hq2) hset
      (by rintro z (rfl | rfl) <;> simp)⟩
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact tendsto_diagMapF_left (by linarith) hL0 hfix₁
      (not_isFixedPt_Ioo_of_subset hset le_rfl
        (by rintro z (rfl | rfl) <;> [right; right] <;> linarith)) x ⟨hx.1, hlt⟩
  · exact tendsto_const_nhds.congr fun n ↦ (hfix₁.iterate n).symm

/-- Theorem 3(3) (lines 626–630). -/
theorem tendsto_iterate_diagMapF_case3 {θ L : ℝ} (hθ : 17 < θ)
    (hL : L ∈ Ioo (LHat1 θ) (LHat2 θ)) :
    ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} = {x₁, x₂, x₃} ∧
      (∀ x ∈ Ioo 0 x₂, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₁)) ∧
      Tendsto (fun n ↦ (diagMapF θ L)^[n] x₂) atTop (nhds x₂) ∧
      (∀ x ∈ Ioi x₂, Tendsto (fun n ↦ (diagMapF θ L)^[n] x) atTop (nhds x₃)) := by
  have hL0 : 0 < L := (LHat1_pos hθ).trans hL.1
  obtain ⟨x₁, x₂, x₃, hx₁, hlt12, hlt23, hset, hq1, _, hq3⟩ := case3_quad_signs hθ hL
  have hfix₁ : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {y ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) y} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF θ L) x₂ :=
    (show x₂ ∈ {y ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) y} by rw [hset]; simp).2
  have hfix₃ : IsFixedPt (diagMapF θ L) x₃ :=
    (show x₃ ∈ {y ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) y} by rw [hset]; simp).2
  exact ⟨x₁, x₂, x₃, hx₁, hlt12, hlt23, hset,
    tendsto_diagMapF_basin_Ioo (by linarith) hL0 hx₁ hlt12 hfix₁
      (deriv_diagMapF_lt_one_of_quadAux_pos (by linarith) hx₁ hfix₁ hq1) hset
      (by rintro z (rfl | rfl | rfl) <;> [left; right; right] <;> linarith),
    tendsto_const_nhds.congr fun n ↦ (hfix₂.iterate n).symm,
    tendsto_diagMapF_basin_Ioi (by linarith) hL0 (hx₁.trans hlt12) hlt23 hfix₃
      (deriv_diagMapF_lt_one_of_quadAux_pos (by linarith) ((hx₁.trans hlt12).trans hlt23) hfix₃ hq3)
      hset (by rintro z (rfl | rfl | rfl) <;> [left; left; right] <;> linarith)⟩

private lemma tendsto_opWSym_diag_of_tendsto {θ L c : ℝ} {z : ℝ × ℝ} (hz : z ∈ setMZero)
    (ht : Tendsto (fun n ↦ (diagMapF θ L)^[n] z.1) atTop (nhds c)) :
    Tendsto (fun n ↦ (opWSym θ L)^[n] z) atTop (nhds (c, c)) := by
  rcases z with ⟨x, y⟩; obtain ⟨_, heq⟩ := hz; dsimp at heq ht; subst heq
  simp only [iterate_opWSym_diag]; exact ht.prodMk_nhds ht

/-- Theorem 3(1) on $M_0$. -/
theorem tendsto_iterate_opWSym_setMZero_case1 {θ L : ℝ}
    (hcase : (0 < θ ∧ θ ≤ 17 ∧ 0 < L) ∨
      (17 < θ ∧ 0 < L ∧ (L < LHat1 θ ∨ LHat2 θ < L))) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ z ∈ setMZero,
      Tendsto (fun n ↦ (opWSym θ L)^[n] z) atTop (nhds (x₁, x₁)) := by
  obtain ⟨x₁, hx₁, _, ht⟩ := tendsto_iterate_diagMapF_case1 hcase
  exact ⟨x₁, hx₁, fun z hz ↦ tendsto_opWSym_diag_of_tendsto hz
    (ht z.1 ((mem_r2Pos_iff _).mp hz.1).1)⟩

/-- Theorem 3(2) on $M_0$ for $L = \hat{L}_1(\theta)$. -/
theorem tendsto_iterate_opWSym_setMZero_case2a {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat1 θ) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      (∀ z ∈ setMZero, z.1 < x₂ → Tendsto (fun n ↦ (opWSym θ L)^[n] z) atTop (nhds (x₁, x₁))) ∧
      (∀ z ∈ setMZero, x₂ ≤ z.1 → Tendsto (fun n ↦ (opWSym θ L)^[n] z) atTop (nhds (x₂, x₂))) := by
  obtain ⟨x₁, x₂, hx₁, hlt12, _, ht1, ht2⟩ := tendsto_iterate_diagMapF_case2a hθ hL
  exact ⟨x₁, x₂, hx₁, hlt12,
    fun z hz hlt ↦ tendsto_opWSym_diag_of_tendsto hz (ht1 z.1 ⟨((mem_r2Pos_iff _).mp hz.1).1, hlt⟩),
    fun z hz hle ↦ tendsto_opWSym_diag_of_tendsto hz (ht2 z.1 hle)⟩

/-- Theorem 3(2) on $M_0$ for $L = \hat{L}_2(\theta)$. -/
theorem tendsto_iterate_opWSym_setMZero_case2b {θ L : ℝ} (hθ : 17 < θ) (hL : L = LHat2 θ) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      (∀ z ∈ setMZero, z.1 ≤ x₁ → Tendsto (fun n ↦ (opWSym θ L)^[n] z) atTop (nhds (x₁, x₁))) ∧
      (∀ z ∈ setMZero, x₁ < z.1 → Tendsto (fun n ↦ (opWSym θ L)^[n] z) atTop (nhds (x₂, x₂))) := by
  obtain ⟨x₁, x₂, hx₁, hlt12, _, ht1, ht2⟩ := tendsto_iterate_diagMapF_case2b hθ hL
  exact ⟨x₁, x₂, hx₁, hlt12,
    fun z hz hle ↦ tendsto_opWSym_diag_of_tendsto hz (ht1 z.1 ⟨((mem_r2Pos_iff _).mp hz.1).1, hle⟩),
    fun z hz hlt ↦ tendsto_opWSym_diag_of_tendsto hz (ht2 z.1 hlt)⟩

/-- Theorem 3(3) on $M_0$ for $L \in (\hat{L}_1(\theta), \hat{L}_2(\theta))$. -/
theorem tendsto_iterate_opWSym_setMZero_case3 {θ L : ℝ} (hθ : 17 < θ)
    (hL : L ∈ Ioo (LHat1 θ) (LHat2 θ)) :
    ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      (∀ z ∈ setMZero, z.1 < x₂ → Tendsto (fun n ↦ (opWSym θ L)^[n] z) atTop (nhds (x₁, x₁))) ∧
      Tendsto (fun n ↦ (opWSym θ L)^[n] (x₂, x₂)) atTop (nhds (x₂, x₂)) ∧
      (∀ z ∈ setMZero, x₂ < z.1 → Tendsto (fun n ↦ (opWSym θ L)^[n] z) atTop (nhds (x₃, x₃))) := by
  obtain ⟨x₁, x₂, x₃, hx₁, hlt12, hlt23, _, ht1, ht2, ht3⟩ :=
    tendsto_iterate_diagMapF_case3 hθ hL
  refine ⟨x₁, x₂, x₃, hx₁, hlt12, hlt23,
    fun z hz hlt ↦ tendsto_opWSym_diag_of_tendsto hz (ht1 z.1 ⟨((mem_r2Pos_iff _).mp hz.1).1, hlt⟩),
    ?_, fun z hz hgt ↦ tendsto_opWSym_diag_of_tendsto hz (ht3 z.1 hgt)⟩
  simp only [iterate_opWSym_diag]; exact ht2.prodMk_nhds ht2

end ConvergenceM0

end Papers.arxiv_2402_15479
