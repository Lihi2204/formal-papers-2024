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

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury
public import Papers.arxiv_2402_15479.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Off-Diagonal Dynamics on the Invariant Set $M_-$

Formalization of Sections 3.4.1, 3.4.2, and 3.4.3 (`arXiv:2402.15479v1`, lines 744–898) of
U. R. Olimov and U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator*,
proved under standard Lean axioms.

## Main declarations

- `MNeg`, `MZero`, `MPos`: invariant subsets $M_-$, $M_0$, $M_+$ of $\mathbb{R}^2_+$.
- `ellSeq`, `ellHat`, `tendsto_ellSeq`: boundary trajectory $\ell_n = W^n(0, L)$, sandwich bounds
  (`\eqref{xn}`), and convergence to $\hat\ell \in \mathrm{Fix}(W)$ (Lemma 7).
- `ellHat_fst_le_of_isFixedPt`, `le_ellHat_snd_of_isFixedPt`, `proposition1_a`,
  `proposition1_b`, `proposition1_c`: extremal coordinate characterization of $\hat\ell$ and
  $\omega$-limit set bounds (Proposition 1).
- `jacobianOpWSym`, `planarJacobianMatrix_opWSym_eq`: exact $2 \times 2$ Jacobian formula at
  fixed points (with corrected $(1, 0)$ entry $-2v / (1 + \theta + u + v)$).
- `fixedPtT1`, `fixedPtT2`, `offDiagFixedPtP2`, `eigParamT`, `eigMu1`, `eigMu2`,
  `isPlanarAttractingFixedPt_offDiagFixedPtP2`, `proposition2_part1`, `proposition2_part2`:
  stability and local attraction of $p_2 = (t_2, t_1) \in M_-$ and global convergence to $M_0$
  for $L < 4(\theta - 1)$ (Proposition 2).
- `opWHat`, `psiFunc`, `lambdaMax`, `psiFunc_le_lambdaMax`, `proposition3`: sum-difference
  coordinates `\eqref{opp}` and global convergence to $M_0$ when $L \Lambda(\theta) < 1$
  (Proposition 3).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function PaperLib

/-! ### Invariant Subsets $M_-$, $M_0$, $M_+$ (Section 3.2, lines 389–398) -/

section InvariantSets

/-- Lower-diagonal invariant cone $M_- = \{(x, y) \in \mathbb{R}^2_+ \mid x < y\}$. -/
@[expose] def MNeg : Set (ℝ × ℝ) := {z : ℝ × ℝ | z ∈ R2Pos ∧ z.1 < z.2}
/-- Diagonal invariant set $M_0 = \{(x, y) \in \mathbb{R}^2_+ \mid x = y\}$. -/
@[expose] def MZero : Set (ℝ × ℝ) := {z : ℝ × ℝ | z ∈ R2Pos ∧ z.1 = z.2}
/-- Upper-diagonal invariant cone $M_+ = \{(x, y) \in \mathbb{R}^2_+ \mid y < x\}$. -/
@[expose] def MPos : Set (ℝ × ℝ) := {z : ℝ × ℝ | z ∈ R2Pos ∧ z.2 < z.1}

@[simp] lemma mem_mNeg_iff (z : ℝ × ℝ) : z ∈ MNeg ↔ z ∈ R2Pos ∧ z.1 < z.2 := Iff.rfl
@[simp] lemma mem_mZero_iff (z : ℝ × ℝ) : z ∈ MZero ↔ z ∈ R2Pos ∧ z.1 = z.2 := Iff.rfl
@[simp] lemma mem_mPos_iff (z : ℝ × ℝ) : z ∈ MPos ↔ z ∈ R2Pos ∧ z.2 < z.1 := Iff.rfl

lemma isOpen_mNeg : IsOpen MNeg := by
  rw [show MNeg = ({z : ℝ × ℝ | 0 < z.1} ∩ {z : ℝ × ℝ | 0 < z.2}) ∩ {z : ℝ × ℝ | z.1 < z.2}
    by ext z; simp [MNeg, and_assoc]]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)).inter (isOpen_lt continuous_fst continuous_snd)

lemma opWSym_swap (θ L x y : ℝ) :
    opWSym θ L (y, x) = ((opWSym θ L (x, y)).2, (opWSym θ L (x, y)).1) := by
  ext <;> simp [add_comm, add_left_comm]

lemma mapsTo_opWSym_mNeg {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) : MapsTo (opWSym θ L) MNeg MNeg := by
  rintro ⟨x, y⟩ ⟨hpos, hxy⟩; rw [mem_r2Pos_iff] at hpos
  refine ⟨mapsTo_opWSym_R2Pos hθ hL ((mem_r2Pos_iff _).mpr hpos), ?_⟩
  simp only [opWSym_fst, opWSym_snd]; have hD : 0 < 1 + θ + x + y := by linarith [hpos.1, hpos.2]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (div_lt_div_of_pos_right (by linarith) hD)
    (div_nonneg (by linarith [hpos.1]) hD.le) (by decide)) hL

lemma mapsTo_opWSym_mZero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    MapsTo (opWSym θ L) MZero MZero := fun ⟨x, y⟩ ⟨hpos, hxy⟩ ↦
  ⟨mapsTo_opWSym_R2Pos hθ hL hpos, by dsimp only at hxy; simp [hxy]⟩

lemma mapsTo_opWSym_mPos {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) : MapsTo (opWSym θ L) MPos MPos := by
  rintro ⟨x, y⟩ ⟨hpos, hyx⟩; rw [mem_r2Pos_iff] at hpos
  have h := (mapsTo_opWSym_mNeg hθ hL
    ((mem_mNeg_iff (y, x)).mpr ⟨(mem_r2Pos_iff (y, x)).mpr ⟨hpos.2, hpos.1⟩, hyx⟩)).2
  exact ⟨mapsTo_opWSym_R2Pos hθ hL ((mem_r2Pos_iff _).mpr hpos), by rwa [opWSym_swap] at h⟩

end InvariantSets

/-! ### Section 3.4.1: Boundary Sequence $\ell_n$ and Limit Points (Lemma 7, Proposition 1) -/

section LimitPointsSection

/-- Boundary trajectory $\ell_n = W^n(0, L) = (l_1^{(n)}, l_2^{(n)})$ (line 755). -/
@[expose] noncomputable def ellSeq (θ L : ℝ) (n : ℕ) : ℝ × ℝ := (opWSym θ L)^[n] (0, L)
@[simp] lemma ellSeq_zero (θ L : ℝ) : ellSeq θ L 0 = (0, L) := rfl
lemma ellSeq_succ (θ L : ℝ) (n : ℕ) : ellSeq θ L (n + 1) = opWSym θ L (ellSeq θ L n) :=
  Function.iterate_succ_apply' (opWSym θ L) n (0, L)

/-- Limit point $\hat\ell = (\sup_n l_1^{(n)}, \inf_n l_2^{(n)})$ of $\ell_n$ (Lemma 7). -/
@[expose] noncomputable def ellHat (θ L : ℝ) : ℝ × ℝ :=
  (⨆ n : ℕ, (ellSeq θ L n).1, ⨅ n : ℕ, (ellSeq θ L n).2)

private lemma opWSym_fst_lt_of_lt {θ L x₁ y₁ x₂ y₂ : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx₁ : 0 ≤ x₁) (hy₂ : 0 ≤ y₂) (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) (hs : x₁ < x₂ ∨ y₂ < y₁) :
    (opWSym θ L (x₁, y₁)).1 < (opWSym θ L (x₂, y₂)).1 := by
  simp only [opWSym_fst]
  have ⟨hD1, hD2⟩ : 0 < 1 + θ + x₁ + y₁ ∧ 0 < 1 + θ + x₂ + y₂ := ⟨by linarith, by linarith⟩
  have hnum : (1 + x₁) * (1 + θ + x₂ + y₂) < (1 + x₂) * (1 + θ + x₁ + y₁) := by
    have : (1 + x₂) * (1 + θ + x₁ + y₁) - (1 + x₁) * (1 + θ + x₂ + y₂) =
        θ * (x₂ - x₁) + (y₁ - y₂) + (x₂ - x₁) * y₁ + x₁ * (y₁ - y₂) := by ring
    rcases hs with hlt | hlt <;> nlinarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ((div_lt_div_iff₀ hD1 hD2).mpr hnum)
    (div_nonneg (by linarith) hD1.le) (by decide)) hL

private lemma opWSym_snd_lt_of_lt {θ L x₁ y₁ x₂ y₂ : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy : y₁ ≤ y₂) (hx : x₂ ≤ x₁) (hs : y₁ < y₂ ∨ x₂ < x₁) :
    (opWSym θ L (x₁, y₁)).2 < (opWSym θ L (x₂, y₂)).2 := by
  rw [show (opWSym θ L (x₁, y₁)).2 = (opWSym θ L (y₁, x₁)).1 by rw [opWSym_swap],
      show (opWSym θ L (x₂, y₂)).2 = (opWSym θ L (y₂, x₂)).1 by rw [opWSym_swap]]
  exact opWSym_fst_lt_of_lt hθ hL hy₁ hx₂ hy hx hs

private lemma ellSeq_step_props {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (n : ℕ) :
    0 ≤ (ellSeq θ L n).1 ∧ (ellSeq θ L n).1 < (ellSeq θ L (n + 1)).1 ∧
      (ellSeq θ L (n + 1)).2 < (ellSeq θ L n).2 ∧ (ellSeq θ L n).2 ≤ L ∧
      (ellSeq θ L n).1 < (ellSeq θ L n).2 := by
  induction n with
  | zero =>
    simp only [ellSeq_zero, ellSeq_succ, opWSym_fst, opWSym_snd, add_zero]
    have hD : 0 < 1 + θ + L := by linarith
    have hsq : ((1 + L) / (1 + θ + L)) ^ 2 < 1 := by
      simpa using pow_lt_pow_left₀ ((div_lt_one hD).mpr (by linarith)) (by positivity)
        (by decide : 2 ≠ 0)
    exact ⟨le_rfl, mul_pos hL (sq_pos_of_pos (div_pos zero_lt_one hD)), by nlinarith, le_rfl, hL⟩
  | succ n ih =>
    rcases ih with ⟨hx0, hxlt, hylt, hyL, _⟩
    have hy1_0 : 0 ≤ (ellSeq θ L (n + 1)).2 := by rw [ellSeq_succ, opWSym_snd]; positivity
    refine ⟨hx0.trans hxlt.le, ?_, ?_, hylt.le.trans hyL, ?_⟩
    · rw [ellSeq_succ θ L (n + 1)]; conv_lhs => rw [ellSeq_succ]
      exact opWSym_fst_lt_of_lt hθ hL hx0 hy1_0 hxlt.le hylt.le (Or.inl hxlt)
    · rw [ellSeq_succ θ L (n + 1)]; conv_rhs => rw [ellSeq_succ]
      exact opWSym_snd_lt_of_lt hθ hL hy1_0 hx0 hylt.le hxlt.le (Or.inl hylt)
    · rw [ellSeq_succ, opWSym_fst, opWSym_snd]
      have hD : 0 < 1 + θ + (ellSeq θ L n).1 + (ellSeq θ L n).2 := by linarith
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (div_lt_div_of_pos_right (by linarith) hD)
        (div_nonneg (by linarith) hD.le) (by decide)) hL

/-- First coordinate of $\ell_n$ is strictly increasing for $\theta > 0, L > 0$ (Lemma 7). -/
lemma ellSeq_fst_strictMono {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    StrictMono (fun n : ℕ ↦ (ellSeq θ L n).1) :=
  strictMono_nat_of_lt_succ fun n ↦ (ellSeq_step_props hθ hL n).2.1

/-- Second coordinate of $\ell_n$ is strictly decreasing for $\theta > 0, L > 0$ (Lemma 7). -/
lemma ellSeq_snd_strictAnti {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    StrictAnti (fun n : ℕ ↦ (ellSeq θ L n).2) :=
  strictAnti_nat_of_succ_lt fun n ↦ (ellSeq_step_props hθ hL n).2.2.1

/-- Uniform order bounds $0 \le l_1^{(n)} < l_2^{(n)} \le L$ for all $n \ge 0$ (Lemma 7). -/
lemma ellSeq_bounds {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (n : ℕ) :
    0 ≤ (ellSeq θ L n).1 ∧ (ellSeq θ L n).1 < (ellSeq θ L n).2 ∧ (ellSeq θ L n).2 ≤ L :=
  have h := ellSeq_step_props hθ hL n; ⟨h.1, h.2.2.2.2, h.2.2.2.1⟩

/-- Sandwich bounds `\eqref{xn}`: for every $v_0 \in \mathbb{R}^2_+$ and $n \ge 0$,
$l_1^{(n)} < (W^{n+1}(v_0))_1 < l_2^{(n)}$ and $l_1^{(n)} < (W^{n+1}(v_0))_2 < l_2^{(n)}$. -/
lemma ellSeq_sandwich {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) {v₀ : ℝ × ℝ} (hv₀ : v₀ ∈ R2Pos)
    (n : ℕ) :
    (ellSeq θ L n).1 < ((opWSym θ L)^[n + 1] v₀).1 ∧
      ((opWSym θ L)^[n + 1] v₀).1 < (ellSeq θ L n).2 ∧
      (ellSeq θ L n).1 < ((opWSym θ L)^[n + 1] v₀).2 ∧
      ((opWSym θ L)^[n + 1] v₀).2 < (ellSeq θ L n).2 := by
  rw [mem_r2Pos_iff] at hv₀; induction n with
  | zero =>
    rw [zero_add, Function.iterate_one, ellSeq_zero, opWSym_fst, opWSym_snd]
    have hD : 0 < 1 + θ + v₀.1 + v₀.2 := by linarith [hv₀.1, hv₀.2]
    have hsq1 : ((1 + v₀.1) / (1 + θ + v₀.1 + v₀.2)) ^ 2 < 1 := by
      simpa using pow_lt_pow_left₀ ((div_lt_one hD).mpr (by linarith [hv₀.2]))
        (div_nonneg (by linarith [hv₀.1]) hD.le) (by decide : 2 ≠ 0)
    have hsq2 : ((1 + v₀.2) / (1 + θ + v₀.1 + v₀.2)) ^ 2 < 1 := by
      simpa using pow_lt_pow_left₀ ((div_lt_one hD).mpr (by linarith [hv₀.1]))
        (div_nonneg (by linarith [hv₀.2]) hD.le) (by decide : 2 ≠ 0)
    exact ⟨mul_pos hL (sq_pos_of_pos (div_pos (by linarith [hv₀.1]) hD)), by nlinarith,
      mul_pos hL (sq_pos_of_pos (div_pos (by linarith [hv₀.2]) hD)), by nlinarith⟩
  | succ n ih =>
    rcases ih with ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩; have hb := ellSeq_bounds hθ hL n
    have ⟨hy_nn, hx_nn⟩ : 0 ≤ ((opWSym θ L)^[n + 1] v₀).2 ∧ 0 ≤ ((opWSym θ L)^[n + 1] v₀).1 :=
      ⟨hb.1.trans hy_lo.le, hb.1.trans hx_lo.le⟩
    rw [ellSeq_succ, Function.iterate_succ_apply' (opWSym θ L) (n + 1) v₀]
    refine ⟨opWSym_fst_lt_of_lt hθ hL hb.1 hy_nn hx_lo.le hy_hi.le (Or.inl hx_lo), ?_, ?_,
      opWSym_snd_lt_of_lt hθ hL hy_nn hb.1 hy_hi.le hx_lo.le (Or.inl hy_hi)⟩
    · rw [show (opWSym θ L (ellSeq θ L n)).2 =
          (opWSym θ L ((ellSeq θ L n).2, (ellSeq θ L n).1)).1 by rw [opWSym_swap]]
      exact opWSym_fst_lt_of_lt hθ hL hx_nn hb.1 hx_hi.le hy_lo.le (Or.inl hx_hi)
    · rw [show (opWSym θ L (ellSeq θ L n)).1 =
          (opWSym θ L ((ellSeq θ L n).2, (ellSeq θ L n).1)).2 by rw [opWSym_swap]]
      exact opWSym_snd_lt_of_lt hθ hL hb.1 hx_nn hy_lo.le hx_hi.le (Or.inl hy_lo)

private lemma isFixedPt_opWSym_mem_r2Pos {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {p : ℝ × ℝ} (hp_nonneg : p ∈ R2Nonneg) (hp_fix : IsFixedPt (opWSym θ L) p) :
    p ∈ R2Pos := by
  rw [mem_r2Nonneg_iff] at hp_nonneg
  have hD : 0 < 1 + θ + p.1 + p.2 := by linarith [hp_nonneg.1, hp_nonneg.2]
  rw [mem_r2Pos_iff, ← congr_arg Prod.fst hp_fix, ← congr_arg Prod.snd hp_fix]
  exact ⟨mul_pos hL (sq_pos_of_pos (div_pos (by linarith [hp_nonneg.1]) hD)),
    mul_pos hL (sq_pos_of_pos (div_pos (by linarith [hp_nonneg.2]) hD))⟩

/-- Lemma 7 (`\label{ell}`, lines 757–785): for $\theta > 0$ and $L > 0$, the boundary sequence
$\ell_n = W^n(0, L)$ converges to a fixed point $\hat\ell \in \mathrm{Fix}(W) \cap \mathbb{R}^2_+$
with $\hat\ell_1 \le \hat\ell_2$. -/
theorem tendsto_ellSeq {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    Tendsto (ellSeq θ L) atTop (nhds (ellHat θ L)) ∧
      ellHat θ L ∈ R2Pos ∧ ellHat θ L ∈ R2Nonneg ∧
      IsFixedPt (opWSym θ L) (ellHat θ L) ∧ (ellHat θ L).1 ≤ (ellHat θ L).2 := by
  have hba : BddAbove (range fun n : ℕ ↦ (ellSeq θ L n).1) :=
    ⟨L, by rintro _ ⟨n, rfl⟩; have hb := ellSeq_bounds hθ hL n; exact hb.2.1.le.trans hb.2.2⟩
  have hbb : BddBelow (range fun n : ℕ ↦ (ellSeq θ L n).2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; have hb := ellSeq_bounds hθ hL n; exact hb.1.trans hb.2.1.le⟩
  have ht1 := tendsto_atTop_ciSup (ellSeq_fst_strictMono hθ hL).monotone hba
  have ht2 := tendsto_atTop_ciInf (ellSeq_snd_strictAnti hθ hL).antitone hbb
  have ht : Tendsto (ellSeq θ L) atTop (nhds (ellHat θ L)) := ht1.prodMk_nhds ht2
  have hnn : ellHat θ L ∈ R2Nonneg := (mem_r2Nonneg_iff _).mpr
    ⟨(ellSeq_bounds hθ hL 0).1.trans (le_ciSup hba 0),
     le_ciInf fun n ↦ (ellSeq_bounds hθ hL n).1.trans (ellSeq_bounds hθ hL n).2.1.le⟩
  have hD : 1 + θ + (ellHat θ L).1 + (ellHat θ L).2 ≠ 0 := by
    have hnn' := (mem_r2Nonneg_iff _).mp hnn; linarith [hnn'.1, hnn'.2]
  have hcont : ContinuousAt (opWSym θ L) (ellHat θ L) := by
    have hden : ContinuousAt (fun w : ℝ × ℝ ↦ 1 + θ + w.1 + w.2) (ellHat θ L) := by fun_prop
    exact (continuousAt_const.mul
      (((continuousAt_const.add continuous_fst.continuousAt).div hden hD).pow 2)).prodMk
      (continuousAt_const.mul
      (((continuousAt_const.add continuous_snd.continuousAt).div hden hD).pow 2))
  have hsucc : Tendsto (fun n : ℕ ↦ opWSym θ L (ellSeq θ L n)) atTop (nhds (ellHat θ L)) := by
    simp_rw [← ellSeq_succ]; exact (tendsto_add_atTop_iff_nat 1).mpr ht
  have hfix : IsFixedPt (opWSym θ L) (ellHat θ L) :=
    tendsto_nhds_unique (hcont.tendsto.comp ht) hsucc
  exact ⟨ht, isFixedPt_opWSym_mem_r2Pos hθ hL hnn hfix, hnn, hfix,
    le_of_tendsto_of_tendsto' ht1 ht2 fun n ↦ (ellSeq_bounds hθ hL n).2.1.le⟩

private lemma isFixedPt_in_ellHatBox {θ L a b : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Nonneg) (hfix : IsFixedPt (opWSym θ L) (a, b)) :
    (ellHat θ L).1 ≤ a ∧ a ≤ (ellHat θ L).2 ∧ (ellHat θ L).1 ≤ b ∧ b ≤ (ellHat θ L).2 := by
  have hpos := isFixedPt_opWSym_mem_r2Pos hθ hL hab hfix
  have ht := (tendsto_ellSeq hθ hL).1
  have hsw (n : ℕ) : (ellSeq θ L n).1 < a ∧ a < (ellSeq θ L n).2 ∧
      (ellSeq θ L n).1 < b ∧ b < (ellSeq θ L n).2 := by
    have hs := ellSeq_sandwich hθ hL hpos n; rwa [hfix.iterate (n + 1)] at hs
  exact ⟨le_of_tendsto' ((continuous_fst.tendsto _).comp ht) fun n ↦ (hsw n).1.le,
    ge_of_tendsto' ((continuous_snd.tendsto _).comp ht) fun n ↦ (hsw n).2.1.le,
    le_of_tendsto' ((continuous_fst.tendsto _).comp ht) fun n ↦ (hsw n).2.2.1.le,
    ge_of_tendsto' ((continuous_snd.tendsto _).comp ht) fun n ↦ (hsw n).2.2.2.le⟩

/-- Proposition 1(a), lower bound (`\label{limp}`, lines 788–790): for every fixed point
$(a, b) \in \mathbb{R}^2_{\ge 0}$ of $W$, $\hat\ell_1 \le a$ and $\hat\ell_1 \le b$. -/
theorem ellHat_fst_le_of_isFixedPt {θ L a b : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Nonneg) (hfix : IsFixedPt (opWSym θ L) (a, b)) :
    (ellHat θ L).1 ≤ a ∧ (ellHat θ L).1 ≤ b :=
  have h := isFixedPt_in_ellHatBox hθ hL hab hfix; ⟨h.1, h.2.2.1⟩

/-- Proposition 1(a), upper bound (`\label{limp}`, lines 788–790): for every fixed point
$(a, b) \in \mathbb{R}^2_{\ge 0}$ of $W$, $a \le \hat\ell_2$ and $b \le \hat\ell_2$. -/
theorem le_ellHat_snd_of_isFixedPt {θ L a b : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Nonneg) (hfix : IsFixedPt (opWSym θ L) (a, b)) :
    a ≤ (ellHat θ L).2 ∧ b ≤ (ellHat θ L).2 :=
  have h := isFixedPt_in_ellHatBox hθ hL hab hfix; ⟨h.2.1, h.2.2.2⟩

/-- Proposition 1(a): $\hat\ell \in \mathrm{Fix}(W)$ satisfies
$\hat\ell_1 \le a \le \hat\ell_2$ and $\hat\ell_1 \le b \le \hat\ell_2$ for every fixed point
$(a, b) \in \mathbb{R}^2_{\ge 0}$. -/
theorem proposition1_a {θ L a b : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Nonneg) (hfix : IsFixedPt (opWSym θ L) (a, b)) :
    (ellHat θ L).1 ≤ a ∧ a ≤ (ellHat θ L).2 ∧ (ellHat θ L).1 ≤ b ∧ b ≤ (ellHat θ L).2 :=
  isFixedPt_in_ellHatBox hθ hL hab hfix

/-- When $\hat\ell_1 = \hat\ell_2$, every trajectory in $\mathbb{R}^2_+$ converges to $\hat\ell$
and its $\omega$-limit set equals $\{\hat\ell\}$. -/
theorem tendsto_iterate_opWSym_of_ellHat_eq {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (heq : (ellHat θ L).1 = (ellHat θ L).2) {v₀ : ℝ × ℝ} (hv₀ : v₀ ∈ R2Pos) :
    Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (ellHat θ L)) ∧
      omegaLimitSet (opWSym θ L) v₀ = {ellHat θ L} := by
  have ht := (tendsto_ellSeq hθ hL).1; have ht1 := (continuous_fst.tendsto _).comp ht
  have ht2 : Tendsto (fun n : ℕ ↦ (ellSeq θ L n).2) atTop (nhds (ellHat θ L).1) :=
    heq ▸ (continuous_snd.tendsto _).comp ht
  have hc1 := tendsto_of_tendsto_of_tendsto_of_le_of_le ht1 ht2
    (fun n ↦ (ellSeq_sandwich hθ hL hv₀ n).1.le) (fun n ↦ (ellSeq_sandwich hθ hL hv₀ n).2.1.le)
  have hc2 : Tendsto (fun n : ℕ ↦ ((opWSym θ L)^[n + 1] v₀).2) atTop (nhds (ellHat θ L).2) :=
    heq ▸ tendsto_of_tendsto_of_tendsto_of_le_of_le ht1 ht2
      (fun n ↦ (ellSeq_sandwich hθ hL hv₀ n).2.2.1.le)
      (fun n ↦ (ellSeq_sandwich hθ hL hv₀ n).2.2.2.le)
  have hconv := (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (opWSym θ L)^[n] v₀) 1).mp
    (hc1.prodMk_nhds hc2)
  exact ⟨hconv, omegaLimitSet_eq_singleton_of_tendsto hconv⟩

/-- Proposition 1(b) (`\label{limp}`, line 791): if $W$ has a unique fixed point in
$\mathbb{R}^2_+$, then $\hat\ell_1 = \hat\ell_2$ and every trajectory in $\mathbb{R}^2_+$
converges to $\hat\ell$ with $\omega(v_0) = \{\hat\ell\}$. -/
theorem proposition1_b_r2Pos {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (huniq : ∀ p ∈ R2Pos, ∀ q ∈ R2Pos,
      IsFixedPt (opWSym θ L) p → IsFixedPt (opWSym θ L) q → p = q) :
    (ellHat θ L).1 = (ellHat θ L).2 ∧
      ∀ v₀ ∈ R2Pos, Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (ellHat θ L)) ∧
        omegaLimitSet (opWSym θ L) v₀ = {ellHat θ L} := by
  have htell := tendsto_ellSeq hθ hL; have hpos := (mem_r2Pos_iff _).mp htell.2.1
  have hfix := htell.2.2.2.1
  have hswap : IsFixedPt (opWSym θ L) ((ellHat θ L).2, (ellHat θ L).1) := by
    change opWSym θ L ((ellHat θ L).2, (ellHat θ L).1) = ((ellHat θ L).2, (ellHat θ L).1)
    rw [opWSym_swap]; exact Prod.ext (congr_arg Prod.snd hfix) (congr_arg Prod.fst hfix)
  have heq : (ellHat θ L).1 = (ellHat θ L).2 := (congr_arg Prod.fst
    (huniq _ ((mem_r2Pos_iff _).mpr ⟨hpos.2, hpos.1⟩) _ htell.2.1 hswap hfix)).symm
  exact ⟨heq, fun _ hv₀ ↦ tendsto_iterate_opWSym_of_ellHat_eq hθ hL heq hv₀⟩

/-- Proposition 1(b) (`\label{limp}`, line 791), formulated for uniqueness on
$\mathbb{R}^2_{\ge 0}$. -/
theorem proposition1_b {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (huniq : ∀ p ∈ R2Nonneg, ∀ q ∈ R2Nonneg,
      IsFixedPt (opWSym θ L) p → IsFixedPt (opWSym θ L) q → p = q) :
    (ellHat θ L).1 = (ellHat θ L).2 ∧
      ∀ v₀ ∈ R2Pos, Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (ellHat θ L)) ∧
        omegaLimitSet (opWSym θ L) v₀ = {ellHat θ L} :=
  proposition1_b_r2Pos hθ hL fun p hp q hq hfp hfq ↦
    have hp' := (mem_r2Pos_iff _).mp hp; have hq' := (mem_r2Pos_iff _).mp hq
    huniq p ((mem_r2Nonneg_iff _).mpr ⟨hp'.1.le, hp'.2.le⟩)
      q ((mem_r2Nonneg_iff _).mpr ⟨hq'.1.le, hq'.2.le⟩) hfp hfq

/-- Proposition 1(c) (`\label{limp}`, lines 792–793): if $W$ has at least two distinct fixed
points in $\mathbb{R}^2_{\ge 0}$, then $\hat\ell_1 < \hat\ell_2$ and
$\omega(v_0) \subseteq [\hat\ell_1, \hat\ell_2]^2$ for every $v_0 \in \mathbb{R}^2_+$. -/
theorem proposition1_c {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hmult : ∃ p ∈ R2Nonneg, ∃ q ∈ R2Nonneg,
      IsFixedPt (opWSym θ L) p ∧ IsFixedPt (opWSym θ L) q ∧ p ≠ q) :
    (ellHat θ L).1 < (ellHat θ L).2 ∧
      ∀ v₀ ∈ R2Pos, omegaLimitSet (opWSym θ L) v₀ ⊆
        Icc (ellHat θ L).1 (ellHat θ L).2 ×ˢ Icc (ellHat θ L).1 (ellHat θ L).2 := by
  refine ⟨lt_of_le_of_ne (tendsto_ellSeq hθ hL).2.2.2.2 fun heq ↦ ?_, fun v₀ hv₀ y hy ↦ ?_⟩
  · obtain ⟨p, hp, q, hq, hfp, hfq, hpq⟩ := hmult
    have hp_b := proposition1_a hθ hL hp hfp; have hq_b := proposition1_a hθ hL hq hfq
    exact hpq (by ext <;> linarith)
  · obtain ⟨φ, hφ_mono, hφ_lim⟩ := tendsto_subseq_of_mem_omegaLimitSet hy
    have hφ_sub : Tendsto (fun k : ℕ ↦ φ (k + 1) - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun k hk ↦ by have : k + 1 ≤ φ (k + 1) := hφ_mono.id_le (k + 1); omega⟩
    have ht := (tendsto_ellSeq hθ hL).1
    have ht1 := ((continuous_fst.tendsto _).comp ht).comp hφ_sub
    have ht2 := ((continuous_snd.tendsto _).comp ht).comp hφ_sub
    have hy1 := ((continuous_fst.tendsto y).comp hφ_lim).comp (tendsto_add_atTop_nat 1)
    have hy2 := ((continuous_snd.tendsto y).comp hφ_lim).comp (tendsto_add_atTop_nat 1)
    have hsw (k : ℕ) :=
      Nat.sub_add_cancel ((Nat.succ_pos k).trans_le (hφ_mono.id_le (k + 1))) ▸
        ellSeq_sandwich hθ hL hv₀ (φ (k + 1) - 1)
    exact ⟨⟨le_of_tendsto_of_tendsto' ht1 hy1 fun k ↦ (hsw k).1.le,
            le_of_tendsto_of_tendsto' hy1 ht2 fun k ↦ (hsw k).2.1.le⟩,
           ⟨le_of_tendsto_of_tendsto' ht1 hy2 fun k ↦ (hsw k).2.2.1.le,
            le_of_tendsto_of_tendsto' hy2 ht2 fun k ↦ (hsw k).2.2.2.le⟩⟩

end LimitPointsSection

/-! ### Section 3.4.3: Sum-Difference Coordinates and Global Convergence to $M_0$ (Proposition 3) -/

section GlobalConvergenceToDiagonal

/-- Transformed operator $\hat W(s, t)$ in coordinates $s = x + y$, $t = y - x$ (`\eqref{opp}`). -/
@[expose] noncomputable def opWHat (θ L : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  (L * ((2 + st.1) ^ 2 + st.2 ^ 2) / (2 * (1 + θ + st.1) ^ 2),
   L * ((2 + st.1) / (1 + θ + st.1) ^ 2) * st.2)
@[simp] lemma opWHat_fst (θ L : ℝ) (st : ℝ × ℝ) :
    (opWHat θ L st).1 = L * ((2 + st.1) ^ 2 + st.2 ^ 2) / (2 * (1 + θ + st.1) ^ 2) := rfl
@[simp] lemma opWHat_snd (θ L : ℝ) (st : ℝ × ℝ) :
    (opWHat θ L st).2 = L * ((2 + st.1) / (1 + θ + st.1) ^ 2) * st.2 := rfl

/-- Auxiliary rational function $\psi(s) = (2 + s) / (1 + \theta + s)^2$ (line 886). -/
@[expose] noncomputable def psiFunc (θ s : ℝ) : ℝ := (2 + s) / (1 + θ + s) ^ 2
@[simp] lemma psiFunc_apply (θ s : ℝ) : psiFunc θ s = (2 + s) / (1 + θ + s) ^ 2 := rfl

/-- Sharp upper bound $\Lambda(\theta) = \max_{s > 0} \psi(s)$ (lines 888–891). -/
@[expose] noncomputable def lambdaMax (θ : ℝ) : ℝ :=
  if 3 < θ then 1 / (4 * (θ - 1)) else 2 / (θ + 1) ^ 2

lemma lambdaMax_pos {θ : ℝ} (hθ : 0 < θ) : 0 < lambdaMax θ := by
  dsimp [lambdaMax]; split_ifs with h3; exacts [div_pos one_pos (by linarith), by positivity]

/-- Sharp upper bound $\psi(s) \le \Lambda(\theta)$ for all $s > 0$ and $\theta > 0$ (line 888). -/
theorem psiFunc_le_lambdaMax {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) : psiFunc θ s ≤ lambdaMax θ := by
  have hD : 0 < (1 + θ + s) ^ 2 := by positivity
  simp only [psiFunc_apply, lambdaMax]; split_ifs with h3
  · rw [div_le_div_iff₀ hD (by linarith)]; nlinarith [sq_nonneg (s - (θ - 3))]
  · rw [div_le_div_iff₀ hD (by positivity)]
    have hrem : 0 ≤ (θ + 1) * (3 - θ) * s :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs.le
    nlinarith [sq_nonneg s]

theorem semiConj_opWSym_opWHat (θ L : ℝ) (z : ℝ × ℝ) :
    ((opWSym θ L z).1 + (opWSym θ L z).2, (opWSym θ L z).2 - (opWSym θ L z).1) =
      opWHat θ L (z.1 + z.2, z.2 - z.1) := by
  ext <;> simp only [opWSym_fst, opWSym_snd, opWHat_fst, opWHat_snd, div_pow, ← add_assoc]
  · rw [← mul_add, ← add_div, ← mul_div_assoc, ← mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    congr 1; ring
  · simp only [div_eq_mul_inv]; ring

theorem semiConj_iterate_opWSym_opWHat (θ L : ℝ) (z : ℝ × ℝ) (n : ℕ) :
    (((opWSym θ L)^[n] z).1 + ((opWSym θ L)^[n] z).2,
     ((opWSym θ L)^[n] z).2 - ((opWSym θ L)^[n] z).1) =
      (opWHat θ L)^[n] (z.1 + z.2, z.2 - z.1) := by
  induction n with | zero => rfl | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', semiConj_opWSym_opWHat, ih]

/-- Proposition 3 (lines 892–894): if $\theta > 0$, $L > 0$, and $L \Lambda(\theta) < 1$, then
for every $z_0 \in \mathbb{R}^2_+$, the off-diagonal difference $(W^n(z_0))_2 - (W^n(z_0))_1 \to 0$,
$W^n(z_0) \to \hat\ell \in M_0$, and $\omega(z_0) = \{\hat\ell\} \subseteq M_0$. -/
theorem proposition3 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hlt : L * lambdaMax θ < 1) :
    (∀ z₀ ∈ R2Pos,
      Tendsto (fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).2 - ((opWSym θ L)^[n] z₀).1) atTop (nhds 0)) ∧
    ellHat θ L ∈ MZero ∧
    ∀ z₀ ∈ R2Pos,
      Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds (ellHat θ L)) ∧
        omegaLimitSet (opWSym θ L) z₀ ⊆ MZero := by
  let q := L * lambdaMax θ; have hq0 : 0 ≤ q := mul_nonneg hL.le (lambdaMax_pos hθ).le
  have hdiff : ∀ z₀ ∈ R2Pos,
      Tendsto (fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).2 - ((opWSym θ L)^[n] z₀).1) atTop (nhds 0) := by
    intro z₀ hz₀
    have hbound : ∀ n : ℕ,
        |((opWSym θ L)^[n] z₀).2 - ((opWSym θ L)^[n] z₀).1| ≤ q ^ n * |z₀.2 - z₀.1| := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have hzn' := (mem_r2Pos_iff _).mp ((mapsTo_opWSym_R2Pos hθ hL).iterate n hz₀)
        have hsn_pos : 0 < ((opWSym θ L)^[n] z₀).1 + ((opWSym θ L)^[n] z₀).2 := by
          linarith [hzn'.1, hzn'.2]
        have hstep : ((opWSym θ L)^[n + 1] z₀).2 - ((opWSym θ L)^[n + 1] z₀).1 =
            L * psiFunc θ (((opWSym θ L)^[n] z₀).1 + ((opWSym θ L)^[n] z₀).2) *
              (((opWSym θ L)^[n] z₀).2 - ((opWSym θ L)^[n] z₀).1) := by
          rw [Function.iterate_succ_apply']
          simpa [opWHat_snd, psiFunc_apply] using
            congr_arg Prod.snd (semiConj_opWSym_opWHat θ L ((opWSym θ L)^[n] z₀))
        have hpsi : 0 ≤ psiFunc θ (((opWSym θ L)^[n] z₀).1 + ((opWSym θ L)^[n] z₀).2) := by
          simp only [psiFunc_apply]; positivity
        rw [hstep, abs_mul, abs_of_nonneg (mul_nonneg hL.le hpsi), pow_succ']
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (psiFunc_le_lambdaMax hθ hsn_pos) hL.le) (abs_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left ih hq0).trans_eq (by ring))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (Real.norm_eq_abs _).le.trans (hbound n))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hlt).mul_const |z₀.2 - z₀.1|)
  have htell := tendsto_ellSeq hθ hL
  have hell_eq : (ellHat θ L).1 = (ellHat θ L).2 := by
    have hconst := hdiff (ellHat θ L) htell.2.1
    simp only [show ∀ n : ℕ, (opWSym θ L)^[n] (ellHat θ L) = ellHat θ L from
      fun n ↦ htell.2.2.2.1.iterate n] at hconst
    linarith [tendsto_const_nhds_iff.mp hconst]
  exact ⟨hdiff, ⟨htell.2.1, hell_eq⟩, fun z₀ hz₀ ↦
    ⟨(tendsto_iterate_opWSym_of_ellHat_eq hθ hL hell_eq hz₀).1,
     (tendsto_iterate_opWSym_of_ellHat_eq hθ hL hell_eq hz₀).2 ▸
       singleton_subset_iff.mpr ⟨htell.2.1, hell_eq⟩⟩⟩

end GlobalConvergenceToDiagonal

/-! ### Section 3.4.2: Jacobian Matrix, Eigenvalues at $p_2$, and Proposition 2 -/

section JacobianAndProposition2

/-- Simplified $2 \times 2$ Jacobian matrix $J(u, v)$ of $W$ at a fixed point $(u, v)$
(line 825, with corrected $(1, 0)$ entry $-2v / (1 + \theta + u + v)$). -/
@[expose] noncomputable def jacobianOpWSym (θ _L u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * u * (θ + v) / ((1 + θ + u + v) * (1 + u)), -2 * u / (1 + θ + u + v);
     -2 * v / (1 + θ + u + v), 2 * v * (θ + u) / ((1 + θ + u + v) * (1 + v))]
@[simp] lemma jacobianOpWSym_zero_zero (θ L u v : ℝ) :
    jacobianOpWSym θ L u v 0 0 = 2 * u * (θ + v) / ((1 + θ + u + v) * (1 + u)) := rfl
@[simp] lemma jacobianOpWSym_zero_one (θ L u v : ℝ) :
    jacobianOpWSym θ L u v 0 1 = -2 * u / (1 + θ + u + v) := rfl
@[simp] lemma jacobianOpWSym_one_zero (θ L u v : ℝ) :
    jacobianOpWSym θ L u v 1 0 = -2 * v / (1 + θ + u + v) := rfl
@[simp] lemma jacobianOpWSym_one_one (θ L u v : ℝ) :
    jacobianOpWSym θ L u v 1 1 = 2 * v * (θ + u) / ((1 + θ + u + v) * (1 + v)) := rfl

private noncomputable def rawJacobianCLM (θ L x y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let D := 1 + θ + x + y
  ((2 * L * (1 + x) * (θ + y) / D ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-2 * L * (1 + x) ^ 2 / D ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  ((-2 * L * (1 + y) ^ 2 / D ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * L * (1 + y) * (θ + x) / D ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_opWSym {θ L : ℝ} {z : ℝ × ℝ} (hD : 1 + θ + z.1 + z.2 ≠ 0) :
    HasFDerivAt (opWSym θ L) (rawJacobianCLM θ L z.1 z.2) z := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have hinv := (hasDerivAt_inv (𝕜 := ℝ) hD).comp_hasFDerivAt z ((h1.const_add (1 + θ)).add h2)
  let D := 1 + θ + z.1 + z.2
  have hq1 := (h1.const_add (1 : ℝ)).mul hinv; have hq2 := (h2.const_add (1 : ℝ)).mul hinv
  refine HasFDerivAt.prodMk ?_ ?_
  · convert ((hq1.mul hq1).const_mul L).congr_fderiv ?_ using 2 <;>
      [simp [div_eq_mul_inv, sq]; ext <;> (dsimp [D]; simp; field_simp [hD]; ring)]
  · convert ((hq2.mul hq2).const_mul L).congr_fderiv ?_ using 2 <;>
      [simp [div_eq_mul_inv, sq]; ext <;> (dsimp [D]; simp; field_simp [hD]; ring)]

/-- $W$ is Fréchet differentiable at every $(u, v)$ with $1 + \theta + u + v \ne 0$. -/
theorem differentiableAt_opWSym {θ L u v : ℝ} (hD : 1 + θ + u + v ≠ 0) :
    DifferentiableAt ℝ (opWSym θ L) (u, v) := (hasFDerivAt_opWSym hD).differentiableAt

/-- Exact Jacobian identity (line 825): at every fixed point $(u, v) \in \mathbb{R}^2_+$ of $W$
(with $\theta > 0$), `Dynamics.planarJacobianMatrix (opWSym θ L) (u, v) = jacobianOpWSym θ L u v`.
-/
theorem planarJacobianMatrix_opWSym_eq {θ L u v : ℝ} (_hθ : 0 < θ)
    (huv : (u, v) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (u, v)) :
    Dynamics.planarJacobianMatrix (opWSym θ L) (u, v) = jacobianOpWSym θ L u v := by
  have huv' := (mem_r2Pos_iff _).mp huv
  have hD : 1 + θ + u + v ≠ 0 := by linarith [huv'.1, huv'.2]
  have ⟨hu1, hv1⟩ : 1 + u ≠ 0 ∧ 1 + v ≠ 0 := ⟨by linarith [huv'.1], by linarith [huv'.2]⟩
  have hfix_eq : ∀ x : ℝ, L * ((1 + x) / (1 + θ + u + v)) ^ 2 = x →
      L * (1 + x) ^ 2 = x * (1 + θ + u + v) ^ 2 := fun x hx ↦
    (div_eq_iff (pow_ne_zero 2 hD)).mp (by simpa [div_pow, mul_div_assoc'] using hx)
  have hfu := hfix_eq u (congr_arg Prod.fst hfix)
  have hfv := hfix_eq v (congr_arg Prod.snd hfix)
  rw [Dynamics.planarJacobianMatrix_of_hasFDerivAt (hasFDerivAt_opWSym hD)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rawJacobianCLM, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      one_ne_zero, jacobianOpWSym_zero_zero, jacobianOpWSym_zero_one, jacobianOpWSym_one_zero,
      jacobianOpWSym_one_one, neg_mul]
  · rw [div_eq_div_iff (pow_ne_zero 3 hD) (mul_ne_zero hD hu1)]
    linear_combination 2 * (θ + v) * (1 + θ + u + v) * hfu
  · rw [div_eq_div_iff (pow_ne_zero 3 hD) hD]; linear_combination -2 * (1 + θ + u + v) * hfu
  · rw [div_eq_div_iff (pow_ne_zero 3 hD) hD]; linear_combination -2 * (1 + θ + u + v) * hfv
  · rw [div_eq_div_iff (pow_ne_zero 3 hD) (mul_ne_zero hD hv1)]
    linear_combination 2 * (θ + u) * (1 + θ + u + v) * hfv

/-- Coordinate $t_1$ of the off-diagonal fixed points $p_1, p_2$ (line 360). -/
@[expose] noncomputable def fixedPtT1 (θ L : ℝ) : ℝ :=
  (1 / 16 : ℝ) * (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) +
    Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2

/-- Coordinate $t_2$ of the off-diagonal fixed points $p_1, p_2$ (line 361). -/
@[expose] noncomputable def fixedPtT2 (θ L : ℝ) : ℝ :=
  (1 / 16 : ℝ) * (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) -
    Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2

/-- Off-diagonal equilibrium $p_2 = (t_2, t_1) \in M_-$ (line 330). -/
@[expose] noncomputable def offDiagFixedPtP2 (θ L : ℝ) : ℝ × ℝ := (fixedPtT2 θ L, fixedPtT1 θ L)

/-- Auxiliary sum parameter $t = t_1 + t_2$ (line 834). -/
@[expose] noncomputable def eigParamT (θ L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (L - 2 - 2 * θ + Real.sqrt (L * (L + 4 - 4 * θ)))

/-- First eigenvalue $\mu_1$ of $J(p_2)$ (line 836). -/
@[expose] noncomputable def eigMu1 (θ L : ℝ) : ℝ :=
  let t := eigParamT θ L
  (θ + 1) / (θ + 1 + t) +
    Real.sqrt ((θ - 1) ^ 2 + 4 - 4 * (θ - 1) ^ 2 / (2 + t)) / (θ + 1 + t)

/-- Second eigenvalue $\mu_2$ of $J(p_2)$ (line 837). -/
@[expose] noncomputable def eigMu2 (θ L : ℝ) : ℝ :=
  let t := eigParamT θ L
  (θ + 1) / (θ + 1 + t) -
    Real.sqrt ((θ - 1) ^ 2 + 4 - 4 * (θ - 1) ^ 2 / (2 + t)) / (θ + 1 + t)

private lemma offDiagCoord_alg {θ L sL sD ξ r : ℝ} (hsL : 0 < sL) (hsL2 : sL ^ 2 = L)
    (hsD : 0 ≤ sD) (hsD2 : sD ^ 2 = L - 4 * (θ - 1)) (hξ : ξ = (sL + sD) / 2)
    (hxi : 2 < ξ) (hr : 0 < r) (hr2 : r ^ 2 = ξ ^ 2 - 4) :
    ((ξ + r) / 2) ^ 2 + ((ξ - r) / 2) ^ 2 = (1 / 2 : ℝ) * (L - 2 - 2 * θ + sL * sD) ∧
      ((ξ + r) / 2) ^ 2 * ((ξ - r) / 2) ^ 2 = 1 ∧ 2 < ((ξ - r) / 2) ^ 2 + ((ξ + r) / 2) ^ 2 ∧
      0 < ((ξ - r) / 2) ^ 2 ∧ ((ξ - r) / 2) ^ 2 < ((ξ + r) / 2) ^ 2 ∧
      L * ((1 + ((ξ - r) / 2) ^ 2) / (1 + θ + ((ξ - r) / 2) ^ 2 + ((ξ + r) / 2) ^ 2)) ^ 2 =
        ((ξ - r) / 2) ^ 2 ∧
      L * ((1 + ((ξ + r) / 2) ^ 2) / (1 + θ + ((ξ - r) / 2) ^ 2 + ((ξ + r) / 2) ^ 2)) ^ 2 =
        ((ξ + r) / 2) ^ 2 := by
  have hξ2 : ξ ^ 2 = (2 * L - 4 * (θ - 1) + 2 * (sL * sD)) / 4 := by rw [hξ]; linarith [hsL2, hsD2]
  have hsum : ((ξ + r) / 2) ^ 2 + ((ξ - r) / 2) ^ 2 = (ξ ^ 2 + r ^ 2) / 2 := by ring
  have hprod : ((ξ + r) / 2) ^ 2 * ((ξ - r) / 2) ^ 2 = 1 :=
    (show ((ξ + r) / 2) ^ 2 * ((ξ - r) / 2) ^ 2 = ((ξ ^ 2 - r ^ 2) / 4) ^ 2 by ring).trans
      (by rw [hr2]; norm_num)
  have hlt : ((ξ - r) / 2) ^ 2 < ((ξ + r) / 2) ^ 2 := by
    nlinarith [mul_pos hr (zero_lt_two.trans hxi)]
  have hpos : 0 < ((ξ - r) / 2) ^ 2 := by nlinarith [sq_nonneg ((ξ + r) / 2)]
  have hden : 1 + θ + ((ξ - r) / 2) ^ 2 + ((ξ + r) / 2) ^ 2 = sL * ξ := by
    have hL_eq : L + sL * sD = 2 * sL * ξ := by rw [hξ]; linarith [hsL2]
    linarith [hsum, hr2, hξ2, hL_eq]
  have hn : ∀ x, x = (ξ - r) / 2 ∨ x = (ξ + r) / 2 → 1 + x ^ 2 = ξ * x := by
    rintro x (rfl | rfl) <;>
      [(have : ((ξ - r) / 2) ^ 2 - ξ * ((ξ - r) / 2) + 1 = (r ^ 2 - (ξ ^ 2 - 4)) / 4 := by ring);
       (have : ((ξ + r) / 2) ^ 2 - ξ * ((ξ + r) / 2) + 1 =
         (r ^ 2 - (ξ ^ 2 - 4)) / 4 := by ring)] <;>
      linarith [hr2]
  refine ⟨by linarith [hsum, hr2, hξ2], hprod,
    by linarith [hsum, hr2, show 4 < ξ ^ 2 by nlinarith], hpos, hlt, ?_, ?_⟩
  · rw [hn _ (Or.inl rfl), hden, ← hsL2]; field_simp [hsL.ne', (zero_lt_two.trans hxi).ne']
  · rw [hn _ (Or.inr rfl), hden, ← hsL2]; field_simp [hsL.ne', (zero_lt_two.trans hxi).ne']

/-- Existence and algebraic properties of $p_2 = (t_2, t_1) \in M_-$ (Lemma 3 & line 838). -/
theorem offDiagFixedPtP2_props {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hreg : (θ ≤ 5 ∧ (θ + 3) ^ 2 / 4 < L) ∨ (5 < θ ∧ 4 * (θ - 1) ≤ L)) :
    offDiagFixedPtP2 θ L ∈ MNeg ∧ IsFixedPt (opWSym θ L) (offDiagFixedPtP2 θ L) ∧
      fixedPtT1 θ L * fixedPtT2 θ L = 1 ∧
      fixedPtT2 θ L + fixedPtT1 θ L = eigParamT θ L ∧ 2 < eigParamT θ L := by
  have h4 : 4 * (θ - 1) ≤ L := by
    rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ <;> [nlinarith [sq_nonneg (θ - 5)]; exact h]
  have hsL_pos := Real.sqrt_pos.mpr hL; have hsL2 := Real.sq_sqrt hL.le
  have hsD_nn := Real.sqrt_nonneg (L - 4 * (θ - 1))
  have hsD2 : Real.sqrt (L - 4 * (θ - 1)) ^ 2 = L - 4 * (θ - 1) := Real.sq_sqrt (by linarith)
  generalize hsL_def : Real.sqrt L = sL at hsL_pos hsL2
  generalize hsD_def : Real.sqrt (L - 4 * (θ - 1)) = sD at hsD_nn hsD2
  have hxi : 2 < (sL + sD) / 2 := by
    rcases le_or_gt 4 sL with hge | hlt
    · rcases eq_or_lt_of_le hsD_nn with h0 | hpos
      · have hθ5 : 5 < θ := by
          rcases hreg with ⟨_, _⟩ | ⟨h5, _⟩ <;> [exfalso; exact h5]; nlinarith [sq_nonneg (θ - 5)]
        nlinarith
      · linarith
    · have hL16 : L < 16 := by nlinarith
      have hsub : θ + 3 < 2 * sL := by
        rcases hreg with ⟨_, _⟩ | ⟨_, _⟩ <;> [nlinarith; (exfalso; linarith)]
      have : (4 - sL) ^ 2 < sD ^ 2 := by nlinarith
      nlinarith
  have hprod_sq : Real.sqrt (L ^ 2 - 4 * (θ - 1) * L) = sL * sD := by
    rw [show L ^ 2 - 4 * (θ - 1) * L = (sL * sD) ^ 2 by
      nlinarith [show L ^ 2 - 4 * (θ - 1) * L = L * (L - 4 * (θ - 1)) by ring]]
    exact Real.sqrt_sq (mul_nonneg hsL_pos.le hsD_nn)
  generalize hξ_def : (sL + sD) / 2 = ξ at hxi
  have hinner : Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L)) =
      2 * Real.sqrt (ξ ^ 2 - 4) := by
    rw [hprod_sq, show 2 * L - 4 * θ - 12 + 2 * (sL * sD) = (2 * Real.sqrt (ξ ^ 2 - 4)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by nlinarith), ← hξ_def]; norm_num; linarith [hsL2, hsD2]]
    exact Real.sqrt_sq (by positivity)
  have hr_pos := Real.sqrt_pos.mpr (show 0 < ξ ^ 2 - 4 by nlinarith)
  have hr2 := Real.sq_sqrt (show 0 ≤ ξ ^ 2 - 4 by nlinarith)
  generalize hr_def : Real.sqrt (ξ ^ 2 - 4) = r at hr_pos hr2
  have ht1_eq : fixedPtT1 θ L = ((ξ + r) / 2) ^ 2 := by
    dsimp [fixedPtT1]; rw [hsL_def, hsD_def, hinner, hr_def, ← hξ_def]; ring
  have ht2_eq : fixedPtT2 θ L = ((ξ - r) / 2) ^ 2 := by
    dsimp [fixedPtT2]; rw [hsL_def, hsD_def, hinner, hr_def, ← hξ_def]; ring
  obtain ⟨hsum, hprod, hgt2, hpos, hlt, hfix1, hfix2⟩ :=
    offDiagCoord_alg hsL_pos hsL2 hsD_nn hsD2 hξ_def.symm hxi hr_pos hr2
  have ht_sum : fixedPtT2 θ L + fixedPtT1 θ L = eigParamT θ L := by
    dsimp [eigParamT]; rw [ht1_eq, ht2_eq,
      show L * (L + 4 - 4 * θ) = L ^ 2 - 4 * (θ - 1) * L by ring, hprod_sq]; linarith
  dsimp [offDiagFixedPtP2]; rw [ht1_eq, ht2_eq]
  exact ⟨⟨(mem_r2Pos_iff _).mpr ⟨hpos, hpos.trans hlt⟩, hlt⟩, by ext <;> [exact hfix1; exact hfix2],
    hprod, by rwa [← ht1_eq, ← ht2_eq], by rwa [← ht1_eq, ← ht2_eq, ht_sum] at hgt2⟩

private lemma offDiagFixedPtP2_charPoly {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hreg : (θ ≤ 5 ∧ (θ + 3) ^ 2 / 4 < L) ∨ (5 < θ ∧ 4 * (θ - 1) ≤ L)) :
    let t := eigParamT θ L
    Dynamics.planarCharPolyB (opWSym θ L) (offDiagFixedPtP2 θ L) = -(2 * (θ + 1) / (θ + 1 + t)) ∧
      Dynamics.planarCharPolyC (opWSym θ L) (offDiagFixedPtP2 θ L) =
        4 * (θ - 1) / ((θ + 1 + t) * (2 + t)) := by
  obtain ⟨hmneg, hfix, hprod, hsum, ht2⟩ := offDiagFixedPtP2_props hθ hL hreg
  set t := eigParamT θ L; set u := fixedPtT2 θ L; set v := fixedPtT1 θ L
  have hpos' : 0 < u ∧ 0 < v := (mem_r2Pos_iff _).mp hmneg.1
  have hJ : Dynamics.planarJacobianMatrix (opWSym θ L) (offDiagFixedPtP2 θ L) =
      jacobianOpWSym θ L u v := planarJacobianMatrix_opWSym_eq hθ hmneg.1 hfix
  have ⟨hD, h2t, hu1, hv1⟩ : 1 + θ + t ≠ 0 ∧ 2 + t ≠ 0 ∧ 1 + u ≠ 0 ∧ 1 + v ≠ 0 :=
    ⟨by linarith, by linarith, by linarith [hpos'.1], by linarith [hpos'.2]⟩
  have h1uv : (1 + u) * (1 + v) = 2 + t := by linarith [hprod, hsum]
  refine ⟨?_, ?_⟩
  · rw [Dynamics.planarCharPolyB_apply, Matrix.trace_fin_two, hJ, jacobianOpWSym_zero_zero,
      jacobianOpWSym_one_one, show 1 + θ + u + v = θ + 1 + t by linarith]
    field_simp [hD, hu1, hv1]; nlinarith [hprod, hsum, h1uv]
  · rw [Dynamics.planarCharPolyC_apply, Matrix.det_fin_two, hJ, jacobianOpWSym_zero_zero,
      jacobianOpWSym_zero_one, jacobianOpWSym_one_zero, jacobianOpWSym_one_one,
      show 1 + θ + u + v = θ + 1 + t by linarith]
    field_simp [hD, h2t, hu1, hv1]
    have h1 : (θ + v) * (θ + u) - (1 + u) * (1 + v) = (θ - 1) * (θ + 1 + t) := by
      linear_combination θ * hsum + hprod - h1uv
    linear_combination (4 * (θ - 1) * (θ + 1 + t) * (2 + t)) * hprod +
      (4 * u * v * (2 + t)) * h1 - (4 * (θ - 1) * (θ + 1 + t)) * h1uv

private lemma offDiagFixedPtP2_roots {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hreg : (θ ≤ 5 ∧ (θ + 3) ^ 2 / 4 < L) ∨ (5 < θ ∧ 4 * (θ - 1) ≤ L)) :
    Dynamics.IsQuadraticRootPair
      (Dynamics.planarCharPolyB (opWSym θ L) (offDiagFixedPtP2 θ L))
      (Dynamics.planarCharPolyC (opWSym θ L) (offDiagFixedPtP2 θ L))
      (eigMu1 θ L : ℂ) (eigMu2 θ L : ℂ) := by
  obtain ⟨_, _, _, _, ht2⟩ := offDiagFixedPtP2_props hθ hL hreg
  obtain ⟨hB, hC⟩ := offDiagFixedPtP2_charPoly hθ hL hreg
  set t := eigParamT θ L; set Δ := (θ - 1) ^ 2 + 4 - 4 * (θ - 1) ^ 2 / (2 + t)
  have ⟨hD, h2t⟩ : 1 + θ + t ≠ 0 ∧ 2 + t ≠ 0 := ⟨by linarith, by linarith⟩
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (by
    dsimp [Δ]; rw [le_sub_iff_add_le, zero_add, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (θ - 1)])
  have hmul : eigMu1 θ L * eigMu2 θ L = ((θ + 1) ^ 2 - Real.sqrt Δ ^ 2) / (θ + 1 + t) ^ 2 := by
    change ((θ + 1) / (θ + 1 + t) + _) * ((θ + 1) / (θ + 1 + t) - _) = _
    rw [← add_div, ← sub_div, div_mul_div_comm, ← sq]; ring
  have hnum : (θ + 1) ^ 2 - Δ = 4 * (θ - 1) * (θ + 1 + t) / (2 + t) := by
    dsimp [Δ]; field_simp [h2t]; ring
  rw [Dynamics.isQuadraticRootPair_iff, hB, hC]
  refine ⟨by exact_mod_cast (by dsimp [eigMu1, eigMu2]; ring : eigMu1 θ L + eigMu2 θ L = _), ?_⟩
  exact_mod_cast (by rw [hmul, hsq, hnum]; field_simp [hD, h2t] : eigMu1 θ L * eigMu2 θ L = _)

/-- Eigenvalue characterization at $p_2$ (lines 835–837): the complex eigenvalues of $J(p_2)$ are
precisely $\mu_1$ and $\mu_2$. -/
theorem isPlanarJacobianEigenvalue_offDiagFixedPtP2_iff {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hreg : (θ ≤ 5 ∧ (θ + 3) ^ 2 / 4 < L) ∨ (5 < θ ∧ 4 * (θ - 1) ≤ L)) (μ : ℂ) :
    Dynamics.IsPlanarJacobianEigenvalue (opWSym θ L) (offDiagFixedPtP2 θ L) μ ↔
      μ = (eigMu1 θ L : ℂ) ∨ μ = (eigMu2 θ L : ℂ) :=
  Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair (offDiagFixedPtP2_roots hθ hL hreg)

/-- Jury stability of $p_2 \in M_-$ (lines 847–863): when $p_2 \in M_-$ is hyperbolic
($L > 4(\theta - 1)$), $p_2$ is an attracting planar equilibrium (`IsPlanarAttractingFixedPt`),
with $0 < \mu_1 < 1$ and $|\mu_2| < 1$. -/
theorem isPlanarAttractingFixedPt_offDiagFixedPtP2 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hhyp : (θ ≤ 5 ∧ (θ + 3) ^ 2 / 4 < L) ∨ (5 < θ ∧ 4 * (θ - 1) < L)) :
    Dynamics.IsPlanarAttractingFixedPt (opWSym θ L) (offDiagFixedPtP2 θ L) ∧
      0 < eigMu1 θ L ∧ eigMu1 θ L < 1 ∧ |eigMu2 θ L| < 1 := by
  have hreg : (θ ≤ 5 ∧ (θ + 3) ^ 2 / 4 < L) ∨ (5 < θ ∧ 4 * (θ - 1) ≤ L) :=
    hhyp.imp_right fun ⟨h5, h4⟩ ↦ ⟨h5, h4.le⟩
  obtain ⟨hmneg, hfix, _, _, ht2⟩ := offDiagFixedPtP2_props hθ hL hreg
  obtain ⟨hB, hC⟩ := offDiagFixedPtP2_charPoly hθ hL hreg
  set t := eigParamT θ L; have hpos' := (mem_r2Pos_iff _).mp hmneg.1
  have ⟨hD, h2t⟩ : 1 + θ + t ≠ 0 ∧ 2 + t ≠ 0 := ⟨by linarith, by linarith⟩
  have ht_gt_θ : θ - 3 < t := by
    rcases hhyp with ⟨_, _⟩ | ⟨_, h4⟩; · linarith
    · have := Real.sqrt_pos.mpr (mul_pos hL (by linarith : 0 < L + 4 - 4 * θ))
      dsimp [t, eigParamT]; linarith
  have hattr : Dynamics.IsPlanarAttractingFixedPt (opWSym θ L) (offDiagFixedPtP2 θ L) := by
    rw [Dynamics.isPlanarAttractingFixedPt_iff_jury hfix
      (differentiableAt_opWSym (by linarith [hpos'.1, hpos'.2])),
      Dynamics.monicQuadraticEval_one, Dynamics.monicQuadraticEval_neg_one, hB, hC]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 1 + -(2 * (θ + 1) / (θ + 1 + t)) + 4 * (θ - 1) / ((θ + 1 + t) * (2 + t)) =
          (t - 2) * (t - (θ - 3)) / ((θ + 1 + t) * (2 + t)) by field_simp [hD, h2t]; ring]
      exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    · rw [show 1 - -(2 * (θ + 1) / (θ + 1 + t)) + 4 * (θ - 1) / ((θ + 1 + t) * (2 + t)) =
          (t ^ 2 + (3 * θ + 5) * t + 10 * θ + 2) / ((θ + 1 + t) * (2 + t)) by
            field_simp [hD, h2t]; ring]; positivity
    · rw [div_lt_one (by positivity)]; nlinarith
  have heig_lt : ∀ μ : ℝ, μ = eigMu1 θ L ∨ μ = eigMu2 θ L → |μ| < 1 := fun μ hμ ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hattr.2.2 (μ : ℂ)
      ((isPlanarJacobianEigenvalue_offDiagFixedPtP2_iff hθ hL hreg _).mpr
        (by rcases hμ with rfl | rfl <;> simp))
  exact ⟨hattr, by dsimp [eigMu1]; exact add_pos_of_pos_of_nonneg (by positivity) (by positivity),
    (abs_lt.mp (heig_lt _ (Or.inl rfl))).2, heig_lt _ (Or.inr rfl)⟩

private lemma exists_contraction_norm_of_planarEig {a b c d r₁ r₂ : ℝ}
    (htr : a + d = r₁ + r₂) (hdet : a * d - b * c = r₁ * r₂) (hb_ne : b ≠ 0)
    (hr1_pos : 0 < r₁) (hr1_lt : r₁ < 1) (hr2_lt : |r₂| < 1) :
    ∃ (L₁ L₂ : (ℝ × ℝ) →L[ℝ] ℝ) (q C₁ C₂ : ℝ),
      0 ≤ q ∧ q < 1 ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧ (∀ h, ‖h‖ ≤ C₁ * max |L₁ h| |L₂ h|) ∧
      (∀ h, max |L₁ h| |L₂ h| ≤ C₂ * ‖h‖) ∧
      (∀ h, max |L₁ (a * h.1 + b * h.2, c * h.1 + d * h.2)|
                |L₂ (a * h.1 + b * h.2, c * h.1 + d * h.2)| ≤ q * max |L₁ h| |L₂ h|) := by
  have heig_x : a * (-b) + b * (a - r₁) = r₁ * (-b) := by ring
  have heig_y : c * (-b) + d * (a - r₁) = r₁ * (a - r₁) := by nlinarith [htr, hdet]
  have hx_ne : -b ≠ 0 := neg_ne_zero.mpr hb_ne
  generalize hx_def : -b = x₁ at heig_x heig_y hx_ne
  generalize hy_def : a - r₁ = y₁ at heig_x heig_y
  let den := x₁ ^ 2 + y₁ ^ 2; have hden_pos : 0 < den := by dsimp [den]; positivity
  let γ := (x₁ * (a * (-y₁) + b * x₁) + y₁ * (c * (-y₁) + d * x₁)) / den
  let ρ := max r₁ |r₂|
  have ⟨hρ_lt, hρ_nn⟩ : ρ < 1 ∧ 0 ≤ ρ := ⟨max_lt hr1_lt hr2_lt, le_max_of_le_left hr1_pos.le⟩
  let q := (ρ + 1) / 2; have hqp : 0 < q - ρ := by dsimp [q]; linarith
  let M := (|γ| + 1) / (q - ρ); have hM_pos : 0 < M := div_pos (by positivity) hqp
  let L₁ : (ℝ × ℝ) →L[ℝ] ℝ :=
    (x₁ / den) • ContinuousLinearMap.fst ℝ ℝ ℝ + (y₁ / den) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L₂ : (ℝ × ℝ) →L[ℝ] ℝ :=
    (M * (-y₁ / den)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (M * (x₁ / den)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL1 : ∀ h : ℝ × ℝ, L₁ h = (x₁ * h.1 + y₁ * h.2) / den := fun h ↦ by simp [L₁]; ring
  have hL2 : ∀ h : ℝ × ℝ, L₂ h = M * ((-y₁ * h.1 + x₁ * h.2) / den) := fun h ↦ by simp [L₂]; ring
  have hwN_nn : ∀ h, 0 ≤ max |L₁ h| |L₂ h| := fun _ ↦ le_max_of_le_left (abs_nonneg _)
  let C₁ := (|x₁| + |y₁|) * (1 + 1 / M); let C₂ := max 1 M * ((|x₁| + |y₁|) / den)
  have hC₁ : 0 < C₁ := mul_pos (by positivity) (by linarith [show 0 < 1 / M by positivity])
  refine ⟨L₁, L₂, q, C₁, C₂, by dsimp [q]; linarith, by dsimp [q]; linarith, hC₁, by positivity,
    ?_, ?_, ?_⟩
  · intro h; set w₂ := (-y₁ * h.1 + x₁ * h.2) / den
    have hw1 : |L₁ h| ≤ max |L₁ h| |L₂ h| := le_max_left _ _
    have hw2 : |w₂| ≤ (1 / M) * max |L₁ h| |L₂ h| := by
      have h2 := le_max_right |L₁ h| |L₂ h|; conv_lhs at h2 => rw [hL2, abs_mul, abs_of_pos hM_pos]
      rwa [one_div, inv_mul_eq_div, le_div_iff₀' hM_pos]
    have hcoord : ∀ α β, |α| + |β| ≤ |x₁| + |y₁| →
        |α * L₁ h + β * w₂| ≤ C₁ * max |L₁ h| |L₂ h| := fun α β hαβ ↦ by
      have := (abs_add_le (α * L₁ h) (β * w₂)).trans (by rw [abs_mul, abs_mul])
      have : |α| + |β| * (1 / M) ≤ C₁ := by
        dsimp [C₁]; nlinarith [abs_nonneg α, abs_nonneg β, show 0 ≤ 1 / M by positivity]
      nlinarith [abs_nonneg α, abs_nonneg β, hwN_nn h]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]; refine ⟨?_, ?_⟩
    · rw [show h.1 = x₁ * L₁ h + (-y₁) * w₂ by
        rw [hL1]; dsimp [w₂, den]; field_simp [hden_pos.ne']; ring]
      exact hcoord x₁ (-y₁) (by rw [abs_neg])
    · rw [show h.2 = y₁ * L₁ h + x₁ * w₂ by
        rw [hL1]; dsimp [w₂, den]; field_simp [hden_pos.ne']; ring]
      exact hcoord y₁ x₁ (by linarith)
  · intro h
    have ⟨hn1, hn2⟩ : |h.1| ≤ ‖h‖ ∧ |h.2| ≤ ‖h‖ :=
      ⟨(Real.norm_eq_abs _).symm.trans_le (norm_fst_le h),
       (Real.norm_eq_abs _).symm.trans_le (norm_snd_le h)⟩
    have hld : ∀ α β, |α| + |β| ≤ |x₁| + |y₁| →
        |(α * h.1 + β * h.2) / den| ≤ ((|x₁| + |y₁|) / den) * ‖h‖ := fun α β hαβ ↦ by
      rw [abs_div, abs_of_pos hden_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden_pos]
      have := (abs_add_le (α * h.1) (β * h.2)).trans (by rw [abs_mul, abs_mul])
      nlinarith [abs_nonneg α, abs_nonneg β, norm_nonneg h]
    dsimp [C₂]; rw [max_le_iff]; refine ⟨?_, ?_⟩
    · rw [hL1]
      exact (hld x₁ y₁ le_rfl).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (div_nonneg (add_nonneg (abs_nonneg x₁) (abs_nonneg y₁)) hden_pos.le)
          (le_max_left 1 M))
        (norm_nonneg h))
    · rw [hL2, abs_mul, abs_of_pos hM_pos]
      exact (mul_le_mul (le_max_right 1 M) (hld (-y₁) x₁ (by rw [abs_neg]; linarith))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · intro h
    have hc1 : L₁ (a * h.1 + b * h.2, c * h.1 + d * h.2) =
        r₁ * L₁ h + γ * ((-y₁ * h.1 + x₁ * h.2) / den) := by
      rw [hL1, hL1]; dsimp [γ]; field_simp [hden_pos.ne']
      linear_combination (x₁ * h.1 + y₁ * h.2) * (x₁ * heig_x + y₁ * heig_y)
    have hc2 : L₂ (a * h.1 + b * h.2, c * h.1 + d * h.2) = r₂ * L₂ h := by
      rw [hL2, hL2, mul_left_comm r₂ M _]; congr 1; field_simp [hden_pos.ne']
      linear_combination h.1 * heig_y - h.2 * heig_x - (h.1 * y₁ - h.2 * x₁) * htr
    rw [hc1, hc2, max_le_iff]; refine ⟨?_, ?_⟩
    · have hγM : |γ| / M ≤ q - ρ := by
        dsimp [M]; rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
        exact mul_le_of_le_one_right hqp.le ((div_le_one (by positivity)).mpr (by linarith))
      have htri := (abs_add_le (r₁ * L₁ h) (γ * ((-y₁ * h.1 + x₁ * h.2) / den))).trans
        (by rw [abs_mul, abs_mul, abs_of_pos hr1_pos])
      have hsub : |γ| * |(-y₁ * h.1 + x₁ * h.2) / den| = (|γ| / M) * |L₂ h| := by
        rw [hL2, abs_mul, abs_of_pos hM_pos]; field_simp [hM_pos.ne']
      have h1 := mul_le_mul (le_max_left r₁ |r₂|) (le_max_left |L₁ h| |L₂ h|) (abs_nonneg _) hρ_nn
      have h2 := mul_le_mul hγM (le_max_right |L₁ h| |L₂ h|) (abs_nonneg _) (by positivity)
      dsimp [q] at h1 h2 ⊢; linarith
    · rw [abs_mul]; exact (mul_le_mul (le_max_right r₁ |r₂|) (le_max_right |L₁ h| |L₂ h|)
        (abs_nonneg _) hρ_nn).trans (by dsimp [q]; nlinarith [hwN_nn h])

private lemma localAttracting_opWSym {θ L : ℝ} (hθ : 0 < θ) (_hL : 0 < L)
    {p : ℝ × ℝ} (hmneg : p ∈ MNeg) (hfix : IsFixedPt (opWSym θ L) p) {a b c d r₁ r₂ : ℝ}
    (h00 : jacobianOpWSym θ L p.1 p.2 0 0 = a) (h01 : jacobianOpWSym θ L p.1 p.2 0 1 = b)
    (h10 : jacobianOpWSym θ L p.1 p.2 1 0 = c) (h11 : jacobianOpWSym θ L p.1 p.2 1 1 = d)
    (htr : a + d = r₁ + r₂) (hdet : a * d - b * c = r₁ * r₂) (hb_ne : b ≠ 0)
    (hr1_pos : 0 < r₁) (hr1_lt : r₁ < 1) (hr2_lt : |r₂| < 1) :
    ∃ U₂ : Set (ℝ × ℝ), IsOpen U₂ ∧ p ∈ U₂ ∧ U₂ ⊆ MNeg ∧
      ∀ z₀ ∈ U₂, Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds p) := by
  obtain ⟨L₁, L₂, q, C₁, C₂, hq_nn, hq_lt, hC₁, hC2_nn, hnorm_le, hwN_le, hwN_J⟩ :=
    exists_contraction_norm_of_planarEig htr hdet hb_ne hr1_pos hr1_lt hr2_lt
  let wN : ℝ × ℝ → ℝ := fun h ↦ max |L₁ h| |L₂ h|
  have hwN_nn : ∀ h, 0 ≤ wN h := fun _ ↦ le_max_of_le_left (abs_nonneg _)
  let q' := (q + 1) / 2; have hp' := (mem_r2Pos_iff _).mp hmneg.1
  have hD_p : 1 + θ + p.1 + p.2 ≠ 0 := by linarith [hp'.1, hp'.2]
  have hdiv : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      ContinuousAt (fun w : ℝ × ℝ ↦ f w / (1 + θ + w.1 + w.2) ^ 3) p := fun _ hf ↦
    hf.continuousAt.div
      (by fun_prop : Continuous fun w : ℝ × ℝ ↦ (1 + θ + w.1 + w.2) ^ 3).continuousAt
      (pow_ne_zero 3 hD_p)
  let jacEnt : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun w ↦
    ((2 * L * (1 + w.1) * (θ + w.2) / (1 + θ + w.1 + w.2) ^ 3,
      -2 * L * (1 + w.1) ^ 2 / (1 + θ + w.1 + w.2) ^ 3),
     (-2 * L * (1 + w.2) ^ 2 / (1 + θ + w.1 + w.2) ^ 3,
      2 * L * (1 + w.2) * (θ + w.1) / (1 + θ + w.1 + w.2) ^ 3))
  have hcont_entries : ContinuousAt jacEnt p :=
    ((hdiv _ (by fun_prop)).prodMk (hdiv _ (by fun_prop))).prodMk
      ((hdiv _ (by fun_prop)).prodMk (hdiv _ (by fun_prop)))
  let ε := (q' - q) / (2 * C₁ * (C₂ + 1))
  have hε_pos : 0 < ε := div_pos (by dsimp [q']; linarith) (by positivity)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_entries.eventually (Metric.ball_mem_nhds _ hε_pos)).and (isOpen_mNeg.mem_nhds hmneg))
  let δ := r₀ / (2 * C₁); have hδ_pos : 0 < δ := by positivity
  let U₂ : Set (ℝ × ℝ) := {z : ℝ × ℝ | wN (z - p) < δ} ∩ MNeg
  have hJp : ∀ v : ℝ × ℝ,
      rawJacobianCLM θ L p.1 p.2 v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
    intro v; have hJ := planarJacobianMatrix_opWSym_eq hθ hmneg.1 hfix
    have hfp := (@hasFDerivAt_opWSym θ L p hD_p).fderiv
    have e00 := congr_fun (congr_fun hJ 0) 0; have e01 := congr_fun (congr_fun hJ 0) 1
    have e10 := congr_fun (congr_fun hJ 1) 0; have e11 := congr_fun (congr_fun hJ 1) 1
    rw [Dynamics.planarJacobianMatrix_zero_zero, hfp, h00] at e00
    rw [Dynamics.planarJacobianMatrix_zero_one, hfp, h01] at e01
    rw [Dynamics.planarJacobianMatrix_one_zero, hfp, h10] at e10
    rw [Dynamics.planarJacobianMatrix_one_one, hfp, h11] at e11
    simp only [rawJacobianCLM, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at e00 e01 e10 e11 ⊢
    ext <;> [linear_combination v.1 * e00 + v.2 * e01; linear_combination v.1 * e10 + v.2 * e11]
  have hstep_contract : ∀ z : ℝ × ℝ, wN (z - p) < δ → wN (opWSym θ L z - p) ≤ q' * wN (z - p) := by
    intro z hz
    have hseg_ball : ∀ s ∈ Icc (0 : ℝ) 1, p + s • (z - p) ∈ Metric.ball p r₀ := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have h1 : ‖s • (z - p)‖ ≤ C₁ * (1 * δ) := (hnorm_le _).trans (by
        rw [show max |L₁ (s • (z - p))| |L₂ (s • (z - p))| = |s| * wN (z - p) by
          simp [wN, map_smul, abs_mul, mul_max_of_nonneg]]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) hz.le (hwN_nn _) zero_le_one) hC₁.le)
      have h2 : C₁ * (1 * δ) = r₀ / 2 := by dsimp [δ]; field_simp [hC₁.ne']
      linarith
    have hD_seg : ∀ s ∈ Icc (0 : ℝ) 1,
        1 + θ + (p + s • (z - p)).1 + (p + s • (z - p)).2 ≠ 0 := fun s hs ↦ by
      have hm := (mem_r2Pos_iff _).mp ((hr₀_ball (hseg_ball s hs)).2.1); linarith [hm.1, hm.2]
    have hjac_diff : ∀ s ∈ Icc (0 : ℝ) 1,
        wN (rawJacobianCLM θ L (p + s • (z - p)).1 (p + s • (z - p)).2 (z - p)) ≤
          q' * wN (z - p) := fun s hs ↦ by
      have hb := (hr₀_ball (hseg_ball s hs)).1; generalize hw_eq : p + s • (z - p) = w at hb
      rw [Prod.dist_eq, max_lt_iff] at hb; obtain ⟨hb1, hb2⟩ := hb
      rw [Prod.dist_eq, max_lt_iff] at hb1; rw [Prod.dist_eq, max_lt_iff] at hb2
      rw [Real.dist_eq] at hb1 hb2
      let dV := rawJacobianCLM θ L w.1 w.2 (z - p) - rawJacobianCLM θ L p.1 p.2 (z - p)
      have hdn : ‖dV‖ ≤ 2 * ε * ‖z - p‖ := by
        have ⟨hn1, hn2⟩ : |(z - p).1| ≤ ‖z - p‖ ∧ |(z - p).2| ≤ ‖z - p‖ :=
          ⟨(Real.norm_eq_abs _).symm.trans_le (norm_fst_le _),
           (Real.norm_eq_abs _).symm.trans_le (norm_snd_le _)⟩
        have hlin : ∀ α β, |α| < ε → |β| < ε →
            |α * (z - p).1 + β * (z - p).2| ≤ 2 * ε * ‖z - p‖ := fun α β hα hβ ↦ by
          have := (abs_add_le (α * (z - p).1) (β * (z - p).2)).trans (by rw [abs_mul, abs_mul])
          nlinarith [abs_nonneg (z - p).1, abs_nonneg (z - p).2]
        have hraw : ∀ u : ℝ × ℝ, rawJacobianCLM θ L u.1 u.2 (z - p) =
            ((jacEnt u).1.1 * (z - p).1 + (jacEnt u).1.2 * (z - p).2,
             (jacEnt u).2.1 * (z - p).1 + (jacEnt u).2.2 * (z - p).2) := fun u ↦ by
          ext <;> simp [rawJacobianCLM, jacEnt]
        have hdV_eq : dV =
            (((jacEnt w).1.1 - (jacEnt p).1.1) * (z - p).1 +
              ((jacEnt w).1.2 - (jacEnt p).1.2) * (z - p).2,
             ((jacEnt w).2.1 - (jacEnt p).2.1) * (z - p).1 +
              ((jacEnt w).2.2 - (jacEnt p).2.2) * (z - p).2) := by
          dsimp [dV]; rw [hraw w, hraw p]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
        rw [hdV_eq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
        exact ⟨hlin _ _ hb1.1 hb1.2, hlin _ _ hb2.1 hb2.2⟩
      have hdw : wN dV ≤ (q' - q) * wN (z - p) := by
        have hC2 : C₂ * (2 * ε * C₁) ≤ q' - q := by
          dsimp [ε]; rw [show C₂ * (2 * ((q' - q) / (2 * C₁ * (C₂ + 1))) * C₁) =
              (q' - q) * (C₂ / (C₂ + 1)) by field_simp [show 2 * C₁ * (C₂ + 1) ≠ 0 by positivity]]
          exact mul_le_of_le_one_right (by dsimp [q']; linarith)
            ((div_le_one (by positivity)).mpr (by linarith))
        have h1 := mul_le_mul_of_nonneg_left
          (hdn.trans (mul_le_mul_of_nonneg_left (hnorm_le (z - p)) (by positivity))) hC2_nn
        have h2 := mul_le_mul_of_nonneg_right hC2 (hwN_nn (z - p)); nlinarith [hwN_le dV]
      have hwN_add : ∀ u v : ℝ × ℝ, wN (u + v) ≤ wN u + wN v := fun u v ↦ by
        dsimp [wN]; simp only [map_add]
        exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
          ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      have hsum_eq : wN (rawJacobianCLM θ L w.1 w.2 (z - p)) ≤
          wN (rawJacobianCLM θ L p.1 p.2 (z - p)) + wN dV := by
        simpa [dV] using hwN_add (rawJacobianCLM θ L p.1 p.2 (z - p)) dV
      have hp_le : wN (rawJacobianCLM θ L p.1 p.2 (z - p)) ≤ q * wN (z - p) := by
        dsimp [wN]; rw [hJp]; exact hwN_J (z - p)
      linarith
    let seg : ℝ → ℝ × ℝ := fun s ↦ p + s • (z - p)
    have hmvt : ∀ L₀ : (ℝ × ℝ) →L[ℝ] ℝ, (∀ v, |L₀ v| ≤ wN v) →
        |L₀ (opWSym θ L z - p)| ≤ q' * wN (z - p) := fun L₀ hL₀ ↦ by
      have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ L₀ (opWSym θ L (seg t)))
          (L₀ (rawJacobianCLM θ L (seg s).1 (seg s).2 (z - p))) s := fun s hs ↦
        L₀.hasFDerivAt.comp_hasDerivAt s ((hasFDerivAt_opWSym (hD_seg s hs)).comp_hasDerivAt s
          (by simpa [seg] using ((hasDerivAt_id s).smul_const (z - p)).const_add p))
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ L₀ (opWSym θ L (seg t))) zero_lt_one
        (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      have hev : L₀ (opWSym θ L (seg 1)) - L₀ (opWSym θ L (seg 0)) = L₀ (opWSym θ L z - p) := by
        rw [show seg 0 = p by dsimp [seg]; simp, show seg 1 = z by dsimp [seg]; simp, hfix, map_sub]
      rw [sub_zero, div_one, hev, (hd c (Ioo_subset_Icc_self hc)).deriv] at hslope
      rw [← hslope]; exact (hL₀ _).trans (hjac_diff c (Ioo_subset_Icc_self hc))
    exact max_le (hmvt L₁ fun _ ↦ le_max_left _ _) (hmvt L₂ fun _ ↦ le_max_right _ _)
  refine ⟨U₂, (isOpen_lt ((by dsimp [wN]; fun_prop : Continuous wN).comp
      (continuous_id.sub continuous_const)) continuous_const).inter isOpen_mNeg,
    ⟨by simp [wN, hδ_pos], hmneg⟩, inter_subset_right, fun z₀ hz₀ ↦ ?_⟩
  have ⟨hq'_nn, hq'_lt⟩ : 0 ≤ q' ∧ q' < 1 := ⟨by dsimp [q']; linarith, by dsimp [q']; linarith⟩
  have hiter : ∀ n : ℕ, wN ((opWSym θ L)^[n] z₀ - p) ≤ q' ^ n * wN (z₀ - p) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hn_lt : wN ((opWSym θ L)^[n] z₀ - p) < δ := ih.trans_lt
        ((mul_le_of_le_one_left (hwN_nn (z₀ - p)) (pow_le_one₀ hq'_nn hq'_lt.le)).trans_lt hz₀.1)
      exact (hstep_contract _ hn_lt).trans
        ((mul_le_mul_of_nonneg_left ih hq'_nn).trans_eq (by ring))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (hnorm_le _).trans (mul_le_mul_of_nonneg_left (hiter n) hC₁.le)) ?_
  simpa using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq'_nn hq'_lt).mul_const (wN (z₀ - p))).const_mul C₁

/-- Proposition 2(1) (lines 866–867): when $p_2 \in M_-$ is hyperbolic, there exists an open
neighborhood $U_2 \subseteq M_-$ of $p_2$ such that $W^n(z_0) \to p_2$ for all $z_0 \in U_2$. -/
theorem proposition2_part1 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hhyp : (θ ≤ 5 ∧ (θ + 3) ^ 2 / 4 < L) ∨ (5 < θ ∧ 4 * (θ - 1) < L)) :
    ∃ U₂ : Set (ℝ × ℝ), IsOpen U₂ ∧ offDiagFixedPtP2 θ L ∈ U₂ ∧ U₂ ⊆ MNeg ∧
      ∀ z₀ ∈ U₂, Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds (offDiagFixedPtP2 θ L)) := by
  have hreg : (θ ≤ 5 ∧ (θ + 3) ^ 2 / 4 < L) ∨ (5 < θ ∧ 4 * (θ - 1) ≤ L) :=
    hhyp.imp_right fun ⟨h5, h4⟩ ↦ ⟨h5, h4.le⟩
  obtain ⟨hmneg, hfix, _, _, _⟩ := offDiagFixedPtP2_props hθ hL hreg
  obtain ⟨_, hmu1_pos, hmu1_lt, hmu2_lt⟩ := isPlanarAttractingFixedPt_offDiagFixedPtP2 hθ hL hhyp
  set p := offDiagFixedPtP2 θ L
  have hJ : Dynamics.planarJacobianMatrix (opWSym θ L) p = jacobianOpWSym θ L p.1 p.2 :=
    planarJacobianMatrix_opWSym_eq hθ hmneg.1 hfix
  have hroots := offDiagFixedPtP2_roots hθ hL hreg
  have htr : jacobianOpWSym θ L p.1 p.2 0 0 + jacobianOpWSym θ L p.1 p.2 1 1 =
      eigMu1 θ L + eigMu2 θ L := by
    have h1 := hroots.1; rw [Dynamics.planarCharPolyB_apply, Matrix.trace_fin_two, hJ] at h1
    have h1' : eigMu1 θ L + eigMu2 θ L =
        -(-(jacobianOpWSym θ L p.1 p.2 0 0 + jacobianOpWSym θ L p.1 p.2 1 1)) := by
      exact_mod_cast h1
    linarith
  have hdet : jacobianOpWSym θ L p.1 p.2 0 0 * jacobianOpWSym θ L p.1 p.2 1 1 -
      jacobianOpWSym θ L p.1 p.2 0 1 * jacobianOpWSym θ L p.1 p.2 1 0 =
      eigMu1 θ L * eigMu2 θ L := by
    have h2 := hroots.2; rw [Dynamics.planarCharPolyC_apply, Matrix.det_fin_two, hJ] at h2
    exact_mod_cast h2.symm
  have hb_ne : jacobianOpWSym θ L p.1 p.2 0 1 ≠ 0 := by
    have hp' := (mem_r2Pos_iff _).mp hmneg.1; rw [jacobianOpWSym_zero_one]
    exact div_ne_zero (by linarith [hp'.1]) (by linarith [hp'.1, hp'.2])
  exact localAttracting_opWSym hθ hL hmneg hfix rfl rfl rfl rfl htr hdet hb_ne
    hmu1_pos hmu1_lt hmu2_lt

/-- Proposition 2(2) (lines 869–870): when $\theta > 0$, $L > 0$, and $L < 4(\theta - 1)$,
every fixed point in $\mathbb{R}^2_{\ge 0}$ lies in $M_0$, $W$ has a unique fixed point in
$\mathbb{R}^2_{\ge 0}$, $\hat\ell \in M_0$, and $W^n(z_0) \to \hat\ell$ for all
$z_0 \in \mathbb{R}^2_+$. -/
theorem proposition2_part2 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hlt : L < 4 * (θ - 1)) :
    (∀ p ∈ R2Nonneg, IsFixedPt (opWSym θ L) p → p ∈ MZero) ∧
      (∀ p ∈ R2Nonneg, ∀ q ∈ R2Nonneg,
        IsFixedPt (opWSym θ L) p → IsFixedPt (opWSym θ L) q → p = q) ∧
      ellHat θ L ∈ MZero ∧
      ∀ z₀ ∈ R2Pos, Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds (ellHat θ L)) := by
  have hdiag : ∀ p ∈ R2Nonneg, IsFixedPt (opWSym θ L) p → p ∈ MZero := by
    rintro ⟨a, b⟩ hab hfix
    have hpos := isFixedPt_opWSym_mem_r2Pos hθ hL hab hfix
    have hpos' := (mem_r2Pos_iff _).mp hpos; refine ⟨hpos, ?_⟩; by_contra hne
    have hu_pos := Real.sqrt_pos.mpr hpos'.1; have hv_pos := Real.sqrt_pos.mpr hpos'.2
    have hu2 := Real.sq_sqrt hpos'.1.le; have hv2 := Real.sq_sqrt hpos'.2.le
    have hsL := Real.sqrt_pos.mpr hL; have hsL2 := Real.sq_sqrt hL.le
    generalize hu_def : Real.sqrt a = u at hu_pos hu2
    generalize hv_def : Real.sqrt b = v at hv_pos hv2
    generalize hsL_def : Real.sqrt L = sL at hsL hsL2
    have huv_ne : u - v ≠ 0 := fun h ↦ hne (by nlinarith)
    have hD : 0 < 1 + θ + u ^ 2 + v ^ 2 := by linarith [hu2, hv2, hpos'.1, hpos'.2]
    have hcoord : ∀ x : ℝ, 0 < x → L * ((1 + x ^ 2) / (1 + θ + u ^ 2 + v ^ 2)) ^ 2 = x ^ 2 →
        x * (1 + θ + u ^ 2 + v ^ 2) = sL * (1 + x ^ 2) := fun x hx hfx ↦ by
      have hrt : sL * ((1 + x ^ 2) / (1 + θ + u ^ 2 + v ^ 2)) = x := by
        have : 0 ≤ sL * ((1 + x ^ 2) / (1 + θ + u ^ 2 + v ^ 2)) := by positivity
        have : (sL * ((1 + x ^ 2) / (1 + θ + u ^ 2 + v ^ 2))) ^ 2 = x ^ 2 := by
          rw [mul_pow, hsL2]; exact hfx
        nlinarith
      calc x * (1 + θ + u ^ 2 + v ^ 2)
          = (sL * ((1 + x ^ 2) / (1 + θ + u ^ 2 + v ^ 2))) * (1 + θ + u ^ 2 + v ^ 2) := by rw [hrt]
        _ = sL * (1 + x ^ 2) := by field_simp [hD.ne']
    have h1 := hcoord u hu_pos (by rw [hu2, hv2]; exact congr_arg Prod.fst hfix)
    have h2 := hcoord v hv_pos (by rw [hu2, hv2]; exact congr_arg Prod.snd hfix)
    have hsub : 1 + θ + u ^ 2 + v ^ 2 = sL * (u + v) := mul_left_cancel₀ huv_ne
      (by linear_combination h1 - h2)
    have huv1 : u * v = 1 := by
      have hsq : sL * (u + v) ^ 2 = sL * (2 + u ^ 2 + v ^ 2) := by
        linear_combination h1 + h2 - (u + v) * hsub
      linarith [mul_left_cancel₀ hsL.ne' hsq]
    have hquad : (2 * (u + v) - sL) ^ 2 = L - 4 * (θ - 1) := by
      have : 1 + θ + (u + v) ^ 2 - 2 = sL * (u + v) := by linarith [hsub, huv1]
      nlinarith [hsL2, sq_nonneg (2 * (u + v) - sL)]
    nlinarith [sq_nonneg (2 * (u + v) - sL)]
  have huniq : ∀ p ∈ R2Nonneg, ∀ q ∈ R2Nonneg,
      IsFixedPt (opWSym θ L) p → IsFixedPt (opWSym θ L) q → p = q := by
    intro p hp q hq hfp hfq
    suffices h : p.1 = q.1 by
      obtain ⟨_, hp_eq⟩ := hdiag p hp hfp; obtain ⟨_, hq_eq⟩ := hdiag q hq hfq; ext <;> linarith
    by_contra hne; wlog hlt_pq : p.1 < q.1 generalizing p q
    · exact this q hq p hp hfq hfp (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt_pq) (Ne.symm hne))
    obtain ⟨hp_pos, hp_eq⟩ := hdiag p hp hfp; obtain ⟨hq_pos, hq_eq⟩ := hdiag q hq hfq
    have hp' := (mem_r2Pos_iff _).mp hp_pos; have hq' := (mem_r2Pos_iff _).mp hq_pos
    have hP0 : ∀ x : ℝ, 0 < x → L * ((1 + x) / (1 + θ + 2 * x)) ^ 2 = x →
        x * (1 + θ + 2 * x) ^ 2 - L * (1 + x) ^ 2 = 0 := fun x hx hfx ↦ by
      rw [div_pow, mul_div_assoc'] at hfx
      linarith [(div_eq_iff (pow_ne_zero 2 (by linarith : 1 + θ + 2 * x ≠ 0))).mp hfx]
    have hfp1 : L * ((1 + p.1) / (1 + θ + 2 * p.1)) ^ 2 = p.1 := by
      simpa [hp_eq, two_mul, add_assoc] using congr_arg Prod.fst hfp
    have hfq1 : L * ((1 + q.1) / (1 + θ + 2 * q.1)) ^ 2 = q.1 := by
      simpa [hq_eq, two_mul, add_assoc] using congr_arg Prod.fst hfq
    have hconv_id :
        (q.1 - p.1) * (-L) + p.1 * (q.1 * (1 + θ + 2 * q.1) ^ 2 - L * (1 + q.1) ^ 2) -
          q.1 * (p.1 * (1 + θ + 2 * p.1) ^ 2 - L * (1 + p.1) ^ 2) =
        p.1 * q.1 * (q.1 - p.1) * (4 * (1 + θ + p.1 + q.1) - L) := by ring
    rw [hP0 p.1 hp'.1 hfp1, hP0 q.1 hq'.1 hfq1] at hconv_id
    have hpos_rhs : 0 < p.1 * q.1 * (q.1 - p.1) * (4 * (1 + θ + p.1 + q.1) - L) :=
      mul_pos (mul_pos (mul_pos hp'.1 hq'.1) (by linarith)) (by linarith [hp'.1, hq'.1])
    nlinarith [hp'.1, hq'.1]
  obtain ⟨hell_eq, hconv_all⟩ := proposition1_b hθ hL huniq
  exact ⟨hdiag, huniq, ⟨(tendsto_ellSeq hθ hL).2.1, hell_eq⟩, fun z₀ hz₀ ↦ (hconv_all z₀ hz₀).1⟩

end JacobianAndProposition2

end Papers.arxiv_2402_15479
