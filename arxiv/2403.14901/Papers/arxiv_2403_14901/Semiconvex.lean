module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Václav Kryštof, "Functions on a convex set which are both ω-semiconvex and ω-semiconcave II",
arXiv:2403.14901 (v1), https://arxiv.org/abs/2403.14901v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2403_14901.Defs
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Regularity, Line-Derivative Characterizations, and `𝒢_n(ω)` Transfer for Semiconvex Functions

This module develops the analytical properties of functions on an open (convex) subset `G ⊆ ℝ^n`
that are `ω`-semiconvex and/or `ω`-semiconcave, together with the auxiliary transfer lemmas for
the class `𝒢_n(ω)`:

1. **Continuity of `ω`-semiconvex and `ω`-semiconcave functions**: every `ω`-semiconvex or
   `ω`-semiconcave function on an open subset of `ℝ^n` is continuous (`re_continuous` (i)).
2. **Fréchet differentiability, first-order Taylor bound, and `C¹` regularity**: every function
   that is both `ω`-semiconvex and `ω`-semiconcave on an open subset of `ℝ^n` is `C¹` and
   satisfies the global first-order Taylor estimate with modulus `ω` (`re_continuous` (ii)), and
   consequently the `C¹` requirement in the definition of `𝒢_n(ω)` is redundant (`re_gn` (i)).
3. **Three-way characterization along lines and via Taylor approximation**: on an open convex
   subset of `ℝ^n`, equivalence between being both `(C₁ ω)`-semiconvex and `(C₁ ω)`-semiconcave,
   having `(C₂ ω)`-uniformly continuous directional derivatives along all unit-speed lines, and
   satisfying a global first-order Taylor estimate with modulus `C₃ ω` (`le_lines`).
4. **Directional derivative increment criterion**: a differentiable function on a convex set whose
   Fréchet derivative satisfies `|f'(x + h)[h] - f'(x)[h]| ≤ ‖h‖ * ω ‖h‖` is both `ω`-semiconvex
   and `ω`-semiconcave (`[KZ, Lemma 2.3]`).
5. **Strip example and surjective linear transfer for `𝒢_n(ω)`**: membership of the open strip
   `ℝ × (0, 1)` in `𝒢_2(ω)` (`le_kz1`) and pullback of `𝒢_2(ω)` along a linear surjection
   `L : ℝ^m → ℝ²` satisfying `rec(L(G)) ⊆ L(rec(G))` (`le_kz2`).

## Main declarations

* `continuousOn_of_isOmegaSemiconvexOn`, `continuousOn_of_isOmegaSemiconcaveOn`
* `Papers.arxiv_2403_14901.hasFDerivAt_and_taylor_of_isOmegaSemiconvex_semiconcave`,
  `Papers.arxiv_2403_14901.contDiffOn_one_of_isOmegaSemiconvexOn_and_isOmegaSemiconcaveOn`,
  `Papers.arxiv_2403_14901.inCalG_iff_without_contDiff`
* `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_of_taylor`,
  `Papers.arxiv_2403_14901.lineDeriv_uniformContinuousWithModulusOn_of_taylor`,
  `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_of_lineDeriv`,
  `Papers.arxiv_2403_14901.tfae_isOmegaSemiconvex_lineDeriv_taylor`
* `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_of_fderiv_sub_le`
* `Papers.arxiv_2403_14901.strip_inCalG`, `Papers.arxiv_2403_14901.inCalG_of_linear_surj`

## Source correspondence

Read against `main.tex` (`arXiv:2403.14901v1`):
* `\label{re_continuous}` (lines 123–129): `continuousOn_of_isOmegaSemiconvexOn`,
  `continuousOn_of_isOmegaSemiconcaveOn`,
  `contDiffOn_one_of_isOmegaSemiconvexOn_and_isOmegaSemiconcaveOn`.
* `\label{le_lines}` (lines 133–147): `hasFDerivAt_and_taylor_of_isOmegaSemiconvex_semiconcave`,
  `isOmegaSemiconvex_and_semiconcave_of_taylor`,
  `lineDeriv_uniformContinuousWithModulusOn_of_taylor`,
  `isOmegaSemiconvex_and_semiconcave_of_lineDeriv`, `tfae_isOmegaSemiconvex_lineDeriv_taylor`.
* `\label{re_gn}` (i) (lines 181–188): `inCalG_iff_without_contDiff`.
* `\label{le_kz1}` (lines 193–199): `strip_inCalG`.
* `\label{le_kz2}` (lines 225–227): `inCalG_of_linear_surj`.
* Citation `[KZ, Lemma 2.3]` in the proof of `\label{le_g1}` (line 443):
  `isOmegaSemiconvex_and_semiconcave_of_fderiv_sub_le`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_14901

/-! ### Continuity of `ω`-Semiconvex and `ω`-Semiconcave Functions -/

section Continuity

private lemma norm_sub_le_of_coord_le {n : ℕ} {x x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) (hcoord : ∀ i : Fin n, |x i - x₀ i| ≤ r) :
    ‖x - x₀‖ ≤ (n : ℝ) * r := by
  have hsq : ‖x - x₀‖ ^ 2 ≤ ((n : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin n, ‖(x - x₀) i‖ ^ 2 ≤ ∑ _i : Fin n, r ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        have hi : ‖(x - x₀) i‖ ≤ r := by simpa [PiLp.sub_apply, Real.norm_eq_abs] using hcoord i
        exact sq_le_sq' (by linarith [norm_nonneg ((x - x₀) i)]) hi
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        nlinarith
    calc
      ∑ i : Fin n, ‖(x - x₀) i‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := hsum
      _ ≤ (n : ℝ) ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hn_sq (sq_nonneg r)
      _ = ((n : ℝ) * r) ^ 2 := by ring
  nlinarith [norm_nonneg (x - x₀), mul_nonneg (Nat.cast_nonneg n) hr]

private lemma bddAbove_on_cube_layer {n : ℕ} {G : Set (EuclideanSpace ℝ (Fin n))}
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsOmegaSemiconvexOn G ω f) {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hcube : ∀ x : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, |x i - x₀ i| ≤ r) → x ∈ G) :
    ∀ k : ℕ, k ≤ n →
      ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin n, |x i - x₀ i| ≤ r) →
        (∀ i : Fin n, k ≤ i.val → x i = x₀ i + r ∨ x i = x₀ i - r) →
        f x ≤ M
  | 0, _ => by
      classical
      let g : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) := fun b ↦
        WithLp.toLp 2 fun i ↦ if b i then x₀ i + r else x₀ i - r
      obtain ⟨M, hM⟩ := (Set.finite_range fun b ↦ f (g b)).bddAbove
      refine ⟨M, fun x _ hvert ↦ ?_⟩
      let b : Fin n → Bool := fun i ↦ decide (x i = x₀ i + r)
      have hxeq : x = g b := by
        ext i
        rcases hvert i (Nat.zero_le i.val) with hi | hi
        · simp [g, b, hi]
        · simp [g, b, hi]
      exact hxeq ▸ hM ⟨b, rfl⟩
  | k + 1, hkn => by
      classical
      obtain ⟨M, hM⟩ := bddAbove_on_cube_layer hω hf hr hcube k (Nat.le_of_succ_le hkn)
      refine ⟨M + 2 * r * ω (2 * r), fun x hcoord hvert ↦ ?_⟩
      let j : Fin n := ⟨k, hkn⟩
      let uPos : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ if i = j then x₀ i + r else x i
      let uNeg : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ if i = j then x₀ i - r else x i
      have huPos_at : ∀ i, uPos i = if i = j then x₀ i + r else x i := fun _ ↦ rfl
      have huNeg_at : ∀ i, uNeg i = if i = j then x₀ i - r else x i := fun _ ↦ rfl
      have huPos_coord : ∀ i : Fin n, |uPos i - x₀ i| ≤ r := fun i ↦ by
        rw [huPos_at]; split_ifs
        · simp [abs_of_pos hr]
        · exact hcoord i
      have huNeg_coord : ∀ i : Fin n, |uNeg i - x₀ i| ≤ r := fun i ↦ by
        rw [huNeg_at]; split_ifs
        · simp [abs_of_pos hr]
        · exact hcoord i
      have huPos_vert : ∀ i : Fin n, k ≤ i.val → uPos i = x₀ i + r ∨ uPos i = x₀ i - r := by
        intro i hi; rw [huPos_at]; split_ifs with hij
        · exact Or.inl rfl
        · exact hvert i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun h ↦ hij (Fin.ext h.symm)))
      have huNeg_vert : ∀ i : Fin n, k ≤ i.val → uNeg i = x₀ i + r ∨ uNeg i = x₀ i - r := by
        intro i hi; rw [huNeg_at]; split_ifs with hij
        · exact Or.inr rfl
        · exact hvert i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun h ↦ hij (Fin.ext h.symm)))
      let l : ℝ := (x j - (x₀ j - r)) / (2 * r)
      have hj_abs := abs_le.mp (hcoord j)
      have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
      have hl1 : l ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb : x = l • uPos + (1 - l) • uNeg := by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huPos_at, huNeg_at]
        split_ifs with hij
        · subst hij; dsimp only [l]; field_simp [hr.ne']; ring
        · ring
      have hnorm : ‖uPos - uNeg‖ = 2 * r := by
        have hdiff : uPos - uNeg = (2 * r) • EuclideanSpace.single j (1 : ℝ) := by
          ext i
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, huPos_at, huNeg_at,
            EuclideanSpace.single, PiLp.single_apply]
          split_ifs <;> ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
          EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
      have hsemi :=
        (isOmegaSemiconvexOn_iff G ω f).mp hf uPos (hcube uPos huPos_coord) uNeg
          (hcube uNeg huNeg_coord) l ⟨hl0, hl1⟩
      rw [← hcomb, hnorm] at hsemi
      have hfuPos : f uPos ≤ M := hM uPos huPos_coord huPos_vert
      have hfuNeg : f uNeg ≤ M := hM uNeg huNeg_coord huNeg_vert
      have hll_le : l * (1 - l) ≤ 1 := by nlinarith
      have hterm : l * (1 - l) * (2 * r) * ω (2 * r) ≤ 2 * r * ω (2 * r) := by
        have hnonneg : 0 ≤ (2 * r) * ω (2 * r) :=
          mul_nonneg (by linarith) (hω.nonneg (by linarith))
        calc
          l * (1 - l) * (2 * r) * ω (2 * r) = (l * (1 - l)) * ((2 * r) * ω (2 * r)) := by ring
          _ ≤ 1 * ((2 * r) * ω (2 * r)) := mul_le_mul_of_nonneg_right hll_le hnonneg
          _ = 2 * r * ω (2 * r) := by ring
      nlinarith

private lemma locally_bdd_of_isOmegaSemiconvexOn {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsOmegaSemiconvexOn G ω f) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ G) :
    ∃ r > 0, Metric.ball x₀ r ⊆ G ∧ ∃ M ≥ 0, ∀ x ∈ Metric.ball x₀ r, |f x| ≤ M := by
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hG_open x₀ hx₀
  let r : ℝ := R / (2 * ((n : ℝ) + 1))
  have hr_pos : 0 < r := div_pos hR_pos (by positivity)
  have hcube_sub : ∀ x : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, |x i - x₀ i| ≤ r) → x ∈ G := by
    intro x hcoord
    apply hR_ball
    rw [Metric.mem_ball, dist_eq_norm]
    have hnr : (n : ℝ) * r < R := by
      dsimp only [r]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1))]
      nlinarith
    exact lt_of_le_of_lt (norm_sub_le_of_coord_le hr_pos.le hcoord) hnr
  obtain ⟨M_hi, hM_hi⟩ := bddAbove_on_cube_layer hω hf hr_pos hcube_sub n le_rfl
  have hball_cube : ∀ x ∈ Metric.ball x₀ r, ∀ i : Fin n, |x i - x₀ i| ≤ r := fun x hx i ↦ by
    have hlt : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hi : ‖(x - x₀) i‖ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) i
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using hi.trans hlt.le
  have hball_G : Metric.ball x₀ r ⊆ G := fun x hx ↦ hcube_sub x (hball_cube x hx)
  have hball_hi : ∀ x ∈ Metric.ball x₀ r, f x ≤ M_hi :=
    fun x hx ↦ hM_hi x (hball_cube x hx) (fun i hi ↦ (not_le_of_gt i.isLt hi).elim)
  let M_lo : ℝ := 2 * f x₀ - M_hi - r * ω (2 * r)
  have hball_lo : ∀ x ∈ Metric.ball x₀ r, M_lo ≤ f x := by
    intro x hx
    let y : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • x₀ - x
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      have heq : y - x₀ = -(x - x₀) := by dsimp only [y]; module
      rwa [heq, norm_neg]
    have hmid : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y = x₀ := by dsimp only [y]; module
    have hxy_norm : ‖x - y‖ ≤ 2 * r := by
      have heq : x - y = (2 : ℝ) • (x - x₀) := by dsimp only [y]; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlt : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      linarith
    have hsemi := (isOmegaSemiconvexOn_iff G ω f).mp hf x (hball_G hx) y (hball_G hy_ball)
      (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hmid] at hsemi
    have hω_le : ω ‖x - y‖ ≤ ω (2 * r) :=
      hω.mono (norm_nonneg _) (show 0 ≤ 2 * r by linarith) hxy_norm
    have h1 : ‖x - y‖ * ω ‖x - y‖ ≤ (2 * r) * ω (2 * r) :=
      mul_le_mul hxy_norm hω_le (hω.nonneg (norm_nonneg _)) (by linarith)
    have hfy : f y ≤ M_hi := hball_hi y hy_ball
    dsimp only [M_lo]
    linarith
  let M : ℝ := max |M_hi| |M_lo|
  refine ⟨r, hr_pos, hball_G, M, le_trans (abs_nonneg _) (le_max_left _ _), fun x hx ↦ ?_⟩
  exact abs_le.mpr ⟨by linarith [hball_lo x hx, neg_abs_le M_lo, le_max_right |M_hi| |M_lo|],
    by linarith [hball_hi x hx, le_abs_self M_hi, le_max_left |M_hi| |M_lo|]⟩

/-- Every `ω`-semiconvex function on an open subset of `ℝ^n` is continuous. -/
theorem continuousOn_of_isOmegaSemiconvexOn {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsOmegaSemiconvexOn G ω f) :
    ContinuousOn f G := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨r, hr_pos, hball_G, M, hM_nonneg, hball_abs⟩ :=
    locally_bdd_of_isOmegaSemiconvexOn hG_open hω hf hx₀
  let L : ℝ := 4 * M / r + ω r
  have hL_nonneg : 0 ≤ L := add_nonneg (div_nonneg (by linarith) hr_pos.le) (hω.nonneg hr_pos.le)
  have hlip : ∀ x ∈ Metric.ball x₀ (r / 2), |f x - f x₀| ≤ L * ‖x - x₀‖ := by
    intro x hx
    have hx_lt : ‖x - x₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx_ball : x ∈ Metric.ball x₀ r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
    rcases eq_or_ne x x₀ with rfl | hx_ne
    · simp
    set d : ℝ := ‖x - x₀‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
    let l : ℝ := d / (r / 2)
    have hl_pos : 0 < l := div_pos hd_pos (half_pos hr_pos)
    have hl_lt : l < 1 := (div_lt_one (half_pos hr_pos)).mpr hx_lt
    have hfx₀_abs : |f x₀| ≤ M := hball_abs x₀ (Metric.mem_ball_self hr_pos)
    have hlin_bound : ∀ u ∈ Metric.ball x₀ r, l * (f u - f x₀) ≤ (4 * M / r) * d := by
      intro u hu
      have hfu : f u - f x₀ ≤ 2 * M := by
        linarith [(abs_le.mp (hball_abs u hu)).2, (abs_le.mp hfx₀_abs).1]
      have hl_eq : l = 2 * d / r := by dsimp only [l]; field_simp [hr_pos.ne']
      rw [hl_eq]
      calc
        2 * d / r * (f u - f x₀) ≤ 2 * d / r * (2 * M) :=
          mul_le_mul_of_nonneg_left hfu (div_nonneg (by linarith) hr_pos.le)
        _ = 4 * M / r * d := by ring
    have hupper : f x - f x₀ ≤ L * d := by
      let z : EuclideanSpace ℝ (Fin n) := x₀ + l⁻¹ • (x - x₀)
      have hz_norm : ‖z - x₀‖ = r / 2 := by
        have heq : z - x₀ = l⁻¹ • (x - x₀) := by dsimp only [z]; abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl_pos)]
        change l⁻¹ * d = r / 2; dsimp only [l]; field_simp [hr_pos.ne', hd_pos.ne']
      have hz_ball : z ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, hz_norm]; linarith
      have hx_comb : x = l • z + (1 - l) • x₀ := by
        dsimp only [z]; rw [smul_add, smul_smul, mul_inv_cancel₀ hl_pos.ne', one_smul]; module
      have hsemi :=
        (isOmegaSemiconvexOn_iff G ω f).mp hf z (hball_G hz_ball) x₀ hx₀ l ⟨hl_pos.le, hl_lt.le⟩
      rw [← hx_comb, hz_norm] at hsemi
      have hω_half : ω (r / 2) ≤ ω r := hω.mono (half_pos hr_pos).le hr_pos.le (by linarith)
      have hld : l * (r / 2) = d := div_mul_cancel₀ d (half_pos hr_pos).ne'
      have hterm : l * (1 - l) * (r / 2) * ω (r / 2) ≤ d * ω r :=
        mul_le_mul (by nlinarith) hω_half (hω.nonneg (half_pos hr_pos).le) hd_pos.le
      dsimp only [L]
      linarith [hlin_bound z hz_ball]
    have hlower : f x₀ - f x ≤ L * d := by
      let w : EuclideanSpace ℝ (Fin n) := x₀ - l⁻¹ • (x - x₀)
      have hw_norm : ‖w - x₀‖ = r / 2 := by
        have heq : w - x₀ = -(l⁻¹ • (x - x₀)) := by dsimp only [w]; abel
        rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl_pos)]
        change l⁻¹ * d = r / 2; dsimp only [l]; field_simp [hr_pos.ne', hd_pos.ne']
      have hw_ball : w ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, hw_norm]; linarith
      let t : ℝ := 1 / (1 + l)
      have h1l : (1 + l : ℝ) ≠ 0 := by linarith
      have h1mt : 1 - t = l / (1 + l) := by dsimp only [t]; field_simp [h1l]; ring
      have hx₀_comb : x₀ = t • x + (1 - t) • w := by
        rw [h1mt]; dsimp only [t, w]
        have hcoef : (l / (1 + l)) * l⁻¹ = 1 / (1 + l) := by field_simp [hl_pos.ne', h1l]
        have hsum1 : 1 / (1 + l) + l / (1 + l) = 1 := by field_simp [h1l]
        rw [smul_sub, smul_smul, hcoef]
        calc
          x₀ = (1 / (1 + l) + l / (1 + l)) • x₀ := by rw [hsum1, one_smul]
          _ = (1 / (1 + l)) • x₀ + (l / (1 + l)) • x₀ := add_smul _ _ _
          _ = (1 / (1 + l)) • x + ((l / (1 + l)) • x₀ - (1 / (1 + l)) • (x - x₀)) := by
            rw [smul_sub]; abel
      have hxw_norm : ‖x - w‖ = d + r / 2 := by
        have heq : x - w = (1 + l⁻¹) • (x - x₀) := by dsimp only [w]; rw [add_smul, one_smul]; abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        change (1 + l⁻¹) * d = d + r / 2; dsimp only [l]; field_simp [hr_pos.ne', hd_pos.ne']
      have hsemi := (isOmegaSemiconvexOn_iff G ω f).mp hf x (hball_G hx_ball) w (hball_G hw_ball) t
        ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      rw [← hx₀_comb, h1mt] at hsemi
      have hmul := mul_le_mul_of_nonneg_left hsemi (show 0 ≤ 1 + l by linarith)
      have hsimp : (1 + l) * (t * f x + l / (1 + l) * f w +
          t * (l / (1 + l)) * ‖x - w‖ * ω ‖x - w‖) =
          f x + l * f w + l / (1 + l) * ‖x - w‖ * ω ‖x - w‖ := by dsimp only [t]; field_simp [h1l]
      have hl_xw : l / (1 + l) * ‖x - w‖ = d := by
        rw [hxw_norm]; dsimp only [l]; field_simp [hr_pos.ne', h1l]; ring
      rw [hsimp, hl_xw] at hmul
      have hω_le : ω ‖x - w‖ ≤ ω r := hω.mono (norm_nonneg _) hr_pos.le (by rw [hxw_norm]; linarith)
      dsimp only [L]
      nlinarith [hlin_bound w hw_ball]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (r / 2) (ε / (L + 1)), lt_min (half_pos hr_pos) (div_pos hε (by linarith)),
    fun x hx ↦ ?_⟩
  have hx_lt : ‖x - x₀‖ < ε / (L + 1) := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hx (min_le_right _ _)
  rw [Real.dist_eq]
  calc
    |f x - f x₀| ≤ L * ‖x - x₀‖ := hlip x (lt_of_lt_of_le hx (min_le_left _ _))
    _ ≤ (L + 1) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hx_lt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Every `ω`-semiconcave function on an open subset of `ℝ^n` is continuous. -/
theorem continuousOn_of_isOmegaSemiconcaveOn {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsOmegaSemiconcaveOn G ω f) :
    ContinuousOn f G := by
  have hneg : ContinuousOn (-f) G :=
    continuousOn_of_isOmegaSemiconvexOn hG_open hω ((isOmegaSemiconcaveOn_iff G ω f).mp hf)
  simpa only [neg_neg] using hneg.neg

end Continuity

/-! ### Differentiability, Taylor Estimate, and `C¹` Regularity -/

section Differentiability

private lemma chord_diff_quotient_le {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcvx : IsOmegaSemiconvexOn G ω f) (hcav : IsOmegaSemiconcaveOn G ω f)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ G) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hxt : x + t • v ∈ G) :
    |(f (x + s • v) - f x) / s - (f (x + t • v) - f x) / t| ≤ ‖v‖ * ω (t * ‖v‖) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have habs := (isOmegaSemiconvex_and_semiconcave_iff G ω f).mp ⟨hcvx, hcav⟩
  let l : ℝ := s / t
  have hcomb : l • (x + t • v) + (1 - l) • x = x + s • v := by
    dsimp only [l]; rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne']; module
  have hstep := habs (x + t • v) hxt x hx l ⟨div_nonneg hs.le ht.le, (div_le_one ht).mpr hst⟩
  rw [hcomb, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hstep
  have hlhs : f (x + s • v) - (l * f (x + t • v) + (1 - l) * f x) =
      s * ((f (x + s • v) - f x) / s - (f (x + t • v) - f x) / t) := by
    dsimp only [l]; field_simp [hs.ne', ht.ne']; ring
  rw [hlhs, abs_mul, abs_of_pos hs] at hstep
  have hrhs : l * (1 - l) * (t * ‖v‖) * ω (t * ‖v‖) ≤ s * (‖v‖ * ω (t * ‖v‖)) := by
    have hcoeff : l * (1 - l) * t = s * (1 - l) := by dsimp only [l]; field_simp [ht.ne']
    have hnonneg : 0 ≤ ‖v‖ * ω (t * ‖v‖) :=
      mul_nonneg (norm_nonneg v) (hω.nonneg (mul_nonneg ht.le (norm_nonneg v)))
    calc
      l * (1 - l) * (t * ‖v‖) * ω (t * ‖v‖) = (l * (1 - l) * t) * (‖v‖ * ω (t * ‖v‖)) := by ring
      _ = s * (1 - l) * (‖v‖ * ω (t * ‖v‖)) := by rw [hcoeff]
      _ ≤ s * 1 * (‖v‖ * ω (t * ‖v‖)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [div_nonneg hs.le ht.le]) hnonneg
      _ = s * (‖v‖ * ω (t * ‖v‖)) := by ring
  exact le_of_mul_le_mul_left (hstep.trans hrhs) hs

private lemma exists_directional_deriv {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcvx : IsOmegaSemiconvexOn G ω f) (hcav : IsOmegaSemiconcaveOn G ω f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ G) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ L : ℝ, Filter.Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let q : ℝ → ℝ := fun t ↦ (f (x + t • v) - f x) / t
  have hcauchy : Cauchy (Filter.map q (nhdsWithin 0 (Set.Ioi 0))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))) q, fun ε hε ↦ ?_⟩
    by_cases hv : v = 0
    · refine ⟨q '' Set.Ioi 0, Filter.image_mem_map self_mem_nhdsWithin, ?_⟩
      rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩; simp [q, hv, hε]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hω.tendsto_zero (Iio_mem_nhds (div_pos hε hv_pos)))
      obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hG_open x hx
      let δ : ℝ := min (δ₁ / ‖v‖) (R / ‖v‖)
      have hδ_pos : 0 < δ := lt_min (div_pos hδ₁_pos hv_pos) (div_pos hR_pos hv_pos)
      refine ⟨q '' Set.Ioo 0 δ, Filter.image_mem_map (Ioo_mem_nhdsGT hδ_pos), ?_⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      have hstep_le : ∀ {a b : ℝ}, a ∈ Set.Ioo 0 δ → b ∈ Set.Ioo 0 δ → a ≤ b → |q a - q b| < ε := by
        intro a b ha hb hab
        have hxb : x + b • v ∈ G := hR_ball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hb.1]
          exact (lt_div_iff₀ hv_pos).mp (lt_of_lt_of_le hb.2 (min_le_right _ _)))
        have hbv_pos : 0 < b * ‖v‖ := mul_pos hb.1 hv_pos
        have hω_lt : ω (b * ‖v‖) < ε / ‖v‖ := hδ₁_lt ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hbv_pos]
          exact (lt_div_iff₀ hv_pos).mp (lt_of_lt_of_le hb.2 (min_le_left _ _)), hbv_pos⟩
        calc
          |q a - q b| ≤ ‖v‖ * ω (b * ‖v‖) := chord_diff_quotient_le hω hcvx hcav hx ha.1 hab hxb
          _ < ‖v‖ * (ε / ‖v‖) := mul_lt_mul_of_pos_left hω_lt hv_pos
          _ = ε := mul_div_cancel₀ ε hv_pos.ne'
      rw [Real.dist_eq]
      rcases le_total s t with hst | hts
      · exact hstep_le hs ht hst
      · rw [abs_sub_comm]; exact hstep_le ht hs hts
  exact CompleteSpace.complete hcauchy

private lemma tendsto_mul_const_nhdsWithin_Ioi {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ t * c) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h1 : Filter.Tendsto (fun t : ℝ ↦ t * c) (nhds 0) (nhds (0 * c)) := tendsto_id.mul_const c
    rw [zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hc

private lemma eventually_ray_mem_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Set E} (hG_open : IsOpen G) {x : E} (hx : x ∈ G) (v : E) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • v ∈ G := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 := hcont.continuousAt (x := (0 : ℝ)).tendsto
  rw [zero_smul, add_zero] at h0
  exact (h0.mono_left nhdsWithin_le_nhds) (hG_open.mem_nhds hx)

private lemma exists_hasFDerivAt_and_taylor_at {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcvx : IsOmegaSemiconvexOn G ω f) (hcav : IsOmegaSemiconcaveOn G ω f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ G) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasFDerivAt f L x ∧ ∀ h : EuclideanSpace ℝ (Fin n), x + h ∈ G →
        |f (x + h) - f x - L h| ≤ ‖h‖ * ω ‖h‖ := by
  have hex := fun v ↦ exists_directional_deriv hG_open hω hcvx hcav hx v
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ (hex v).choose
  have hD : ∀ v, Filter.Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (D v)) := fun v ↦ (hex v).choose_spec
  have hD_zero : D 0 = 0 := tendsto_nhds_unique (hD 0) (by simp)
  have hD_pos_smul : ∀ {c : ℝ}, 0 < c → ∀ v, D (c • v) = c * D v := by
    intro c hc v
    have h1 := ((hD v).comp (tendsto_mul_const_nhdsWithin_Ioi hc)).const_mul c
    have heq : (fun t : ℝ ↦ c * ((f (x + (t * c) • v) - f x) / (t * c))) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun t : ℝ ↦ (f (x + t • (c • v)) - f x) / t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_smul]; field_simp [ht.ne', hc.ne']
    exact tendsto_nhds_unique (hD (c • v)) (h1.congr' heq)
  have hω_scaled : ∀ {r : ℝ}, 0 ≤ r →
      Filter.Tendsto (fun t : ℝ ↦ ω (t * r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simpa only [mul_zero, hω.map_zero] using tendsto_const_nhds
    · exact hω.tendsto_zero.comp (tendsto_mul_const_nhdsWithin_Ioi hr_pos)
  have habs := (isOmegaSemiconvex_and_semiconcave_iff G ω f).mp ⟨hcvx, hcav⟩
  have hD_neg : ∀ v, D (-v) = -D v := by
    intro v
    have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        |(f (x + t • v) - f x) / t + (f (x + t • (-v)) - f x) / t| ≤
          ‖v‖ * ω (t * (2 * ‖v‖)) := by
      filter_upwards [self_mem_nhdsWithin, eventually_ray_mem_of_isOpen hG_open hx v,
        eventually_ray_mem_of_isOpen hG_open hx (-v)] with t ht h1 h2
      have hmid : (1 / 2 : ℝ) • (x + t • v) + (1 - 1 / 2 : ℝ) • (x + t • (-v)) = x := by module
      have hdiff : (x + t • v) - (x + t • (-v)) = (2 * t) • v := by module
      have h2t_pos : 0 < 2 * t := by linarith [Set.mem_Ioi.mp ht]
      have hnorm_diff : ‖(x + t • v) - (x + t • (-v))‖ = 2 * t * ‖v‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos h2t_pos]
      have hstep := habs (x + t • v) h1 (x + t • (-v)) h2 (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [hmid, hnorm_diff] at hstep
      have hlhs : f x - (1 / 2 * f (x + t • v) + (1 - 1 / 2) * f (x + t • (-v))) =
          -(t / 2) * ((f (x + t • v) - f x) / t + (f (x + t • (-v)) - f x) / t) := by
        field_simp [ht.ne']; ring
      rw [hlhs, abs_mul, abs_neg, abs_of_pos (half_pos ht)] at hstep
      have heq_rhs : (1 / 2 : ℝ) * (1 - 1 / 2) * (2 * t * ‖v‖) * ω (2 * t * ‖v‖) =
          (t / 2) * (‖v‖ * ω (t * (2 * ‖v‖))) := by ring_nf
      rw [heq_rhs] at hstep
      exact le_of_mul_le_mul_left hstep (half_pos ht)
    have hle0 : |D v + D (-v)| ≤ 0 := le_of_tendsto_of_tendsto (((hD v).add (hD (-v))).abs)
      (by simpa only [mul_zero] using (hω_scaled (by positivity : 0 ≤ 2 * ‖v‖)).const_mul ‖v‖)
      hbound
    linarith [abs_nonpos_iff.mp hle0]
  have hD_smul : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin n)), D (c • v) = c * D v := fun c v ↦ by
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · rw [show c • v = (-c) • (-v) by module, hD_pos_smul (neg_pos.mpr hc), hD_neg]; ring
    · simp [hD_zero]
    · exact hD_pos_smul hc v
  have hD_add : ∀ u v : EuclideanSpace ℝ (Fin n), D (u + v) = D u + D v := by
    intro u v
    have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        |(f (x + t • (u + v)) - f x) / t - (f (x + (t * 2) • u) - f x) / (t * 2) -
          (f (x + (t * 2) • v) - f x) / (t * 2)| ≤
          (1 / 2) * ‖u - v‖ * ω (t * (2 * ‖u - v‖)) := by
      filter_upwards [self_mem_nhdsWithin, eventually_ray_mem_of_isOpen hG_open hx ((2 : ℝ) • u),
        eventually_ray_mem_of_isOpen hG_open hx ((2 : ℝ) • v)] with t ht hu hv
      have hu' : x + (t * 2) • u ∈ G := by simpa only [smul_smul] using hu
      have hv' : x + (t * 2) • v ∈ G := by simpa only [smul_smul] using hv
      have hmid : (1 / 2 : ℝ) • (x + (t * 2) • u) + (1 - 1 / 2 : ℝ) • (x + (t * 2) • v) =
          x + t • (u + v) := by module
      have hdiff : (x + (t * 2) • u) - (x + (t * 2) • v) = (2 * t) • (u - v) := by module
      have h2t_pos : 0 < 2 * t := by linarith [Set.mem_Ioi.mp ht]
      have hnorm_diff : ‖(x + (t * 2) • u) - (x + (t * 2) • v)‖ = 2 * t * ‖u - v‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos h2t_pos]
      have hstep := habs (x + (t * 2) • u) hu' (x + (t * 2) • v) hv' (1 / 2)
        ⟨by norm_num, by norm_num⟩
      rw [hmid, hnorm_diff] at hstep
      have hlhs : f (x + t • (u + v)) -
          (1 / 2 * f (x + (t * 2) • u) + (1 - 1 / 2) * f (x + (t * 2) • v)) =
          t * ((f (x + t • (u + v)) - f x) / t - (f (x + (t * 2) • u) - f x) / (t * 2) -
            (f (x + (t * 2) • v) - f x) / (t * 2)) := by field_simp [ht.ne']; ring
      rw [hlhs, abs_mul, abs_of_pos ht] at hstep
      have heq_rhs : (1 / 2 : ℝ) * (1 - 1 / 2) * (2 * t * ‖u - v‖) * ω (2 * t * ‖u - v‖) =
          t * ((1 / 2) * ‖u - v‖ * ω (t * (2 * ‖u - v‖))) := by ring_nf
      rw [heq_rhs] at hstep
      exact le_of_mul_le_mul_left hstep ht
    have hDu2 := (hD u).comp (tendsto_mul_const_nhdsWithin_Ioi (by norm_num : (0 : ℝ) < 2))
    have hDv2 := (hD v).comp (tendsto_mul_const_nhdsWithin_Ioi (by norm_num : (0 : ℝ) < 2))
    have hle0 : |D (u + v) - D u - D v| ≤ 0 := le_of_tendsto_of_tendsto
      ((((hD (u + v)).sub hDu2).sub hDv2).abs)
      (by simpa only [mul_zero] using
        (hω_scaled (by positivity : 0 ≤ 2 * ‖u - v‖)).const_mul ((1 / 2) * ‖u - v‖))
      hbound
    linarith [abs_nonpos_iff.mp hle0]
  let D_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := D
      map_add' := hD_add
      map_smul' := fun c v ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using hD_smul c v }
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := D_lin.toContinuousLinearMap
  have htaylor : ∀ h : EuclideanSpace ℝ (Fin n), x + h ∈ G →
      |f (x + h) - f x - L h| ≤ ‖h‖ * ω ‖h‖ := by
    intro h hh
    have hbound : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
        |(f (x + s • h) - f x) / s - (f (x + h) - f x)| ≤ ‖h‖ * ω ‖h‖ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      have h1 := chord_diff_quotient_le hω hcvx hcav hx hs.1 hs.2.le
        (by simpa only [one_smul] using hh)
      simpa only [one_smul, div_one, one_mul] using h1
    have hle := le_of_tendsto (((hD h).sub tendsto_const_nhds).abs) hbound
    rwa [abs_sub_comm] at hle
  have hhas : HasFDerivAt f L x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := Metric.mem_nhdsWithin_iff.mp (hω.tendsto_zero (Iio_mem_nhds hc))
    obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hG_open x hx
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (lt_min hδ₁_pos hR_pos)]
      with h hh
    have hh_norm : ‖h‖ < min δ₁ R := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    have hxh : x + h ∈ G := hR_ball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hh_norm (min_le_right _ _))
    have hω_le : ω ‖h‖ ≤ c := by
      rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
      · rw [← h0, hω.map_zero]; exact hc.le
      · exact (hδ₁_lt ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
          exact lt_of_lt_of_le hh_norm (min_le_left _ _), hpos⟩).le
    rw [Real.norm_eq_abs]
    calc
      |f (x + h) - f x - L h| ≤ ‖h‖ * ω ‖h‖ := htaylor h hxh
      _ ≤ ‖h‖ * c := mul_le_mul_of_nonneg_left hω_le (norm_nonneg h)
      _ = c * ‖h‖ := mul_comm _ _
  exact ⟨L, hhas, htaylor⟩

/-- If `f` is both `ω`-semiconvex and `ω`-semiconcave on an open subset `G ⊆ ℝ^n`, then `f` is
Fréchet differentiable at every point of `G` and satisfies the global first-order Taylor estimate
`|f (x + h) - f x - fderiv ℝ f x h| ≤ ‖h‖ * ω ‖h‖` for all `x, x + h ∈ G`. -/
theorem hasFDerivAt_and_taylor_of_isOmegaSemiconvex_semiconcave {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcvx : IsOmegaSemiconvexOn G ω f) (hcav : IsOmegaSemiconcaveOn G ω f) :
    (∀ x ∈ G, DifferentiableAt ℝ f x) ∧
      ∀ x ∈ G, ∀ h : EuclideanSpace ℝ (Fin n), x + h ∈ G →
        |f (x + h) - f x - fderiv ℝ f x h| ≤ ‖h‖ * ω ‖h‖ := by
  refine ⟨fun x hx ↦
    (exists_hasFDerivAt_and_taylor_at hG_open hω hcvx hcav hx).choose_spec.1.differentiableAt,
    fun x hx h hh ↦ ?_⟩
  obtain ⟨L, hhas, htaylor⟩ := exists_hasFDerivAt_and_taylor_at hG_open hω hcvx hcav hx
  rw [hhas.fderiv]
  exact htaylor h hh

/-- Every function that is both `ω`-semiconvex and `ω`-semiconcave on an open subset of `ℝ^n`
belongs to `C¹(G)`. -/
theorem contDiffOn_one_of_isOmegaSemiconvexOn_and_isOmegaSemiconcaveOn {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcvx : IsOmegaSemiconvexOn G ω f) (hcav : IsOmegaSemiconcaveOn G ω f) :
    ContDiffOn ℝ 1 f G := by
  obtain ⟨hdiff, htaylor⟩ :=
    hasFDerivAt_and_taylor_of_isOmegaSemiconvex_semiconcave hG_open hω hcvx hcav
  have hf_cont : ContinuousOn f G := continuousOn_of_isOmegaSemiconvexOn hG_open hω hcvx
  have hderiv_cont : ContinuousOn (fderiv ℝ f) G := by
    intro x₀ hx₀
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hG_open x₀ hx₀
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hω.tendsto_zero (Iio_mem_nhds (by linarith : 0 < ε / 5)))
    let r : ℝ := min (R / 3) (δ₁ / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    have hω_r : ω r < ε / 5 := hδ₁_lt ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos), hr_pos⟩
    have hcb_sub : Metric.closedBall x₀ (2 * r) ⊆ G := fun y hy ↦ hR_ball (lt_of_le_of_lt
      (Metric.mem_closedBall.mp hy) (by linarith [min_le_left (R / 3) (δ₁ / 2)]))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall x₀ (2 * r)).uniformContinuousOn_of_continuous (hf_cont.mono hcb_sub))
      (r * (ε / 5)) (mul_pos hr_pos (by linarith))
    refine ⟨min r δ₂, lt_min hr_pos hδ₂_pos, fun x hx ↦ ?_⟩
    have hx_lt_r : dist x x₀ < r := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_lt_δ₂ : dist x x₀ < δ₂ := lt_of_lt_of_le hx (min_le_right _ _)
    have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) := by rw [Metric.mem_closedBall]; linarith
    have hx₀_cb : x₀ ∈ Metric.closedBall x₀ (2 * r) := Metric.mem_closedBall_self (by linarith)
    have hnorm_le : ‖fderiv ℝ f x - fderiv ℝ f x₀‖ ≤ (4 / 5) * ε := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
      rcases eq_or_ne v 0 with rfl | hv_ne
      · simp
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let h : EuclideanSpace ℝ (Fin n) := (r / ‖v‖) • v
      have hh_norm : ‖h‖ = r := by
        dsimp only [h]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hv_pos),
          div_mul_cancel₀ r hv_pos.ne']
      have hxh_cb : x + h ∈ Metric.closedBall x₀ (2 * r) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖x + h - x₀‖ ≤ ‖x - x₀‖ + ‖h‖ := by
          simpa only [add_sub_right_comm] using norm_add_le (x - x₀) h
        have hx_norm : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using hx_lt_r
        linarith
      have hx₀h_cb : x₀ + h ∈ Metric.closedBall x₀ (2 * r) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hh_norm]; linarith
      have hf_diff1 : |f (x + h) - f (x₀ + h)| < r * (ε / 5) := by
        simpa [Real.dist_eq] using hδ₂ (x + h) hxh_cb (x₀ + h) hx₀h_cb
          (by simpa [dist_eq_norm, add_sub_add_right_eq_sub] using hx_lt_δ₂)
      have hf_diff2 : |f x - f x₀| < r * (ε / 5) := by
        simpa [Real.dist_eq] using hδ₂ x hx_cb x₀ hx₀_cb hx_lt_δ₂
      have ht1 : |f (x + h) - f x - fderiv ℝ f x h| ≤ r * ω r := by
        simpa only [hh_norm] using htaylor x (hcb_sub hx_cb) h (hcb_sub hxh_cb)
      have ht2 : |f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h| ≤ r * ω r := by
        simpa only [hh_norm] using htaylor x₀ hx₀ h (hcb_sub hx₀h_cb)
      have hdecomp : (fderiv ℝ f x - fderiv ℝ f x₀) h =
          -(f (x + h) - f x - fderiv ℝ f x h) + (f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h) +
            (f (x + h) - f (x₀ + h)) - (f x - f x₀) := by simp only [sub_apply]; ring
      have habs_h : |(fderiv ℝ f x - fderiv ℝ f x₀) h| ≤ r * ((4 / 5) * ε) := by
        rw [hdecomp]
        have htri1 := abs_sub
          (-(f (x + h) - f x - fderiv ℝ f x h) + (f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h) +
            (f (x + h) - f (x₀ + h))) (f x - f x₀)
        have htri2 := abs_add_le
          (-(f (x + h) - f x - fderiv ℝ f x h) + (f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h))
          (f (x + h) - f (x₀ + h))
        have htri3 := abs_add_le
          (-(f (x + h) - f x - fderiv ℝ f x h)) (f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h)
        rw [abs_neg] at htri3
        linarith [mul_lt_mul_of_pos_left hω_r hr_pos]
      have hscale : (fderiv ℝ f x - fderiv ℝ f x₀) h =
          (r / ‖v‖) * (fderiv ℝ f x - fderiv ℝ f x₀) v := by
        dsimp only [h]; rw [map_smul, smul_eq_mul]
      rw [hscale, abs_mul, abs_of_pos (div_pos hr_pos hv_pos)] at habs_h
      have hmul := mul_le_mul_of_nonneg_left habs_h (div_nonneg hv_pos.le hr_pos.le)
      have hlhs : ‖v‖ / r * (r / ‖v‖ * |(fderiv ℝ f x - fderiv ℝ f x₀) v|) =
          |(fderiv ℝ f x - fderiv ℝ f x₀) v| := by field_simp [hr_pos.ne', hv_pos.ne']
      have hrhs : ‖v‖ / r * (r * (4 / 5 * ε)) = 4 / 5 * ε * ‖v‖ := by field_simp [hr_pos.ne']
      rw [hlhs, hrhs] at hmul
      simpa only [Real.norm_eq_abs] using hmul
    rw [dist_eq_norm]; linarith
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := rfl
  rw [h1, contDiffOn_succ_iff_fderivWithin hG_open.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hdiff x hx).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hderiv_cont.congr fun x hx ↦ fderivWithin_of_isOpen hG_open hx

/-- In the definition of `𝒢_n(ω)`, the `C¹` hypothesis is redundant because every function that
is both `ω`-semiconvex and `ω`-semiconcave on an open set `G ⊆ ℝ^n` is automatically `C¹(G)`. -/
theorem inCalG_iff_without_contDiff {n : ℕ} {ω : ℝ → ℝ} (hω : IsModulus ω)
    (G : Set (EuclideanSpace ℝ (Fin n))) :
    InCalG n ω G ↔
      IsOpen G ∧ Convex ℝ G ∧
        ∃ (a x : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
          a ∈ G ∧ x ≠ 0 ∧
            IsOmegaSemiconvexOn G ω f ∧ IsOmegaSemiconcaveOn G ω f ∧
            (∀ l : ℝ, 0 ≤ l → a + l • x ∈ G) ∧
            ∀ C > 0, ¬ UniformContinuousWithModulusOn (fderiv ℝ f)
              {y | ∃ l : ℝ, 0 ≤ l ∧ y = a + l • x} (fun t ↦ C * ω t) := by
  rw [inCalG_iff]
  constructor
  · rintro ⟨hopen, hconv, a, x, f, ha, hx, _, hcvx, hcav, hray, hnot⟩
    exact ⟨hopen, hconv, a, x, f, ha, hx, hcvx, hcav, hray, hnot⟩
  · rintro ⟨hopen, hconv, a, x, f, ha, hx, hcvx, hcav, hray, hnot⟩
    exact ⟨hopen, hconv, a, x, f, ha, hx,
      contDiffOn_one_of_isOmegaSemiconvexOn_and_isOmegaSemiconcaveOn hopen hω hcvx hcav,
      hcvx, hcav, hray, hnot⟩

end Differentiability

/-! ### Three-Way Characterization Along Lines and via Taylor Approximation -/

section LineCharacterization

/-- A function on a convex set satisfying a global first-order Taylor estimate with modulus `C * ω`
is both `(2 * C * ω)`-semiconvex and `(2 * C * ω)`-semiconcave. -/
theorem isOmegaSemiconvex_and_semiconcave_of_taylor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Set E} (hG_conv : Convex ℝ G) {ω : ℝ → ℝ} (hω : IsModulus ω)
    {f : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (htaylor : ∀ x ∈ G, ∀ h : E, x + h ∈ G →
      |f (x + h) - f x - fderiv ℝ f x h| ≤ C * ‖h‖ * ω ‖h‖) :
    IsOmegaSemiconvexOn G (fun t ↦ (2 * C) * ω t) f ∧
      IsOmegaSemiconcaveOn G (fun t ↦ (2 * C) * ω t) f := by
  rw [isOmegaSemiconvex_and_semiconcave_iff]
  intro x hx y hy l hl
  let z : E := l • x + (1 - l) • y
  have hz : z ∈ G := hG_conv hx hy hl.1 (sub_nonneg.mpr hl.2) (by ring)
  let h₁ : E := (1 - l) • (x - y)
  let h₂ : E := (-l) • (x - y)
  have hzh₁ : z + h₁ = x := by dsimp only [z, h₁]; module
  have hzh₂ : z + h₂ = y := by dsimp only [z, h₂]; module
  have h1 := htaylor z hz h₁ (by rwa [hzh₁])
  have h2 := htaylor z hz h₂ (by rwa [hzh₂])
  rw [hzh₁] at h1; rw [hzh₂] at h2
  have hl1_nonneg : 0 ≤ 1 - l := sub_nonneg.mpr hl.2
  have hn1 : ‖h₁‖ = (1 - l) * ‖x - y‖ := by
    dsimp only [h₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl1_nonneg]
  have hn2 : ‖h₂‖ = l * ‖x - y‖ := by
    dsimp only [h₂]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hl.1]
  have hω1 : ω ‖h₁‖ ≤ ω ‖x - y‖ :=
    hω.mono (norm_nonneg _) (norm_nonneg _) (by rw [hn1]; nlinarith [hl.1, norm_nonneg (x - y)])
  have hω2 : ω ‖h₂‖ ≤ ω ‖x - y‖ :=
    hω.mono (norm_nonneg _) (norm_nonneg _) (by rw [hn2]; nlinarith [hl.2, norm_nonneg (x - y)])
  have h1' : |f x - f z - fderiv ℝ f z h₁| ≤ C * (1 - l) * ‖x - y‖ * ω ‖x - y‖ := by
    calc
      |f x - f z - fderiv ℝ f z h₁| ≤ C * ‖h₁‖ * ω ‖h₁‖ := h1
      _ ≤ C * ‖h₁‖ * ω ‖x - y‖ := mul_le_mul_of_nonneg_left hω1 (mul_nonneg hC (norm_nonneg h₁))
      _ = C * (1 - l) * ‖x - y‖ * ω ‖x - y‖ := by rw [hn1]; ring
  have h2' : |f y - f z - fderiv ℝ f z h₂| ≤ C * l * ‖x - y‖ * ω ‖x - y‖ := by
    calc
      |f y - f z - fderiv ℝ f z h₂| ≤ C * ‖h₂‖ * ω ‖h₂‖ := h2
      _ ≤ C * ‖h₂‖ * ω ‖x - y‖ := mul_le_mul_of_nonneg_left hω2 (mul_nonneg hC (norm_nonneg h₂))
      _ = C * l * ‖x - y‖ * ω ‖x - y‖ := by rw [hn2]; ring
  have hcancel : l * fderiv ℝ f z h₁ + (1 - l) * fderiv ℝ f z h₂ = 0 := by
    dsimp only [h₁, h₂]; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hdecomp : l * f x + (1 - l) * f y - f z =
      l * (f x - f z - fderiv ℝ f z h₁) + (1 - l) * (f y - f z - fderiv ℝ f z h₂) := by linarith
  rw [abs_sub_comm]
  change |l * f x + (1 - l) * f y - f z| ≤ l * (1 - l) * ‖x - y‖ * (2 * C * ω ‖x - y‖)
  rw [hdecomp]
  have htri := abs_add_le (l * (f x - f z - fderiv ℝ f z h₁))
    ((1 - l) * (f y - f z - fderiv ℝ f z h₂))
  rw [abs_mul, abs_mul, abs_of_nonneg hl.1, abs_of_nonneg hl1_nonneg] at htri
  linarith [mul_le_mul_of_nonneg_left h1' hl.1, mul_le_mul_of_nonneg_left h2' hl1_nonneg]

/-- A Fréchet differentiable function satisfying a global first-order Taylor estimate with modulus
`C * ω` has `(2 * C * ω)`-uniformly continuous directional derivatives along every unit-speed
line. -/
theorem lineDeriv_uniformContinuousWithModulusOn_of_taylor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Set E} {ω : ℝ → ℝ} (hω : IsModulus ω) {f : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hdiff : ∀ x ∈ G, DifferentiableAt ℝ f x)
    (htaylor : ∀ x ∈ G, ∀ h : E, x + h ∈ G →
      |f (x + h) - f x - fderiv ℝ f x h| ≤ C * ‖h‖ * ω ‖h‖)
    {a v : E} (hv : ‖v‖ = 1) :
    (∀ t : ℝ, a + t • v ∈ G → DifferentiableAt ℝ (fun s ↦ f (a + s • v)) t) ∧
      UniformContinuousWithModulusOn (deriv fun s ↦ f (a + s • v))
        {t : ℝ | a + t • v ∈ G} (fun t ↦ (2 * C) * ω t) := by
  have hline_deriv : ∀ t : ℝ, a + t • v ∈ G →
      HasDerivAt (fun s : ℝ ↦ f (a + s • v)) (fderiv ℝ f (a + t • v) v) t := fun t ht ↦
    (hdiff (a + t • v) ht).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const v |>.const_add a)
  refine ⟨fun t ht ↦ (hline_deriv t ht).differentiableAt,
    (uniformContinuousWithModulusOn_iff _ _ _).mpr fun s hs t ht ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, (hline_deriv s hs).deriv, (hline_deriv t ht).deriv]
  rcases eq_or_ne s t with rfl | hne
  · simp [mul_nonneg (by linarith : 0 ≤ 2 * C) (hω.nonneg le_rfl)]
  have hstep : ∀ {p q : ℝ}, a + p • v ∈ G → a + q • v ∈ G → p < q →
      |fderiv ℝ f (a + q • v) v - fderiv ℝ f (a + p • v) v| ≤ (2 * C) * ω (q - p) := by
    intro p q hp hq hpq
    set d : ℝ := q - p
    have hd_pos : 0 < d := sub_pos.mpr hpq
    have hadd1 : (a + p • v) + d • v = a + q • v := by dsimp only [d]; module
    have hadd2 : (a + q • v) + (-d) • v = a + p • v := by dsimp only [d]; module
    have hnorm1 : ‖d • v‖ = d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, hv, mul_one]
    have hnorm2 : ‖(-d) • v‖ = d := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hd_pos, hv, mul_one]
    have h1 := htaylor (a + p • v) hp (d • v) (by rwa [hadd1])
    have h2 := htaylor (a + q • v) hq ((-d) • v) (by rwa [hadd2])
    rw [hadd1, hnorm1, map_smul, smul_eq_mul] at h1
    rw [hadd2, hnorm2, map_smul, smul_eq_mul] at h2
    have hsum : d * (fderiv ℝ f (a + q • v) v - fderiv ℝ f (a + p • v) v) =
        (f (a + q • v) - f (a + p • v) - d * fderiv ℝ f (a + p • v) v) +
        (f (a + p • v) - f (a + q • v) - (-d) * fderiv ℝ f (a + q • v) v) := by ring
    have habs_mul : d * |fderiv ℝ f (a + q • v) v - fderiv ℝ f (a + p • v) v| ≤
        d * ((2 * C) * ω d) := by
      rw [show d * |fderiv ℝ f (a + q • v) v - fderiv ℝ f (a + p • v) v| =
          |d * (fderiv ℝ f (a + q • v) v - fderiv ℝ f (a + p • v) v)| by
        rw [abs_mul, abs_of_pos hd_pos], hsum]
      calc
        |(f (a + q • v) - f (a + p • v) - d * fderiv ℝ f (a + p • v) v) +
            (f (a + p • v) - f (a + q • v) - (-d) * fderiv ℝ f (a + q • v) v)|
            ≤ |f (a + q • v) - f (a + p • v) - d * fderiv ℝ f (a + p • v) v| +
              |f (a + p • v) - f (a + q • v) - (-d) * fderiv ℝ f (a + q • v) v| :=
          abs_add_le _ _
        _ ≤ C * d * ω d + C * d * ω d := add_le_add h1 h2
        _ = d * ((2 * C) * ω d) := by ring
    exact le_of_mul_le_mul_left habs_mul hd_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_sub_comm (fderiv ℝ f (a + s • v) v), abs_sub_comm s t, abs_of_pos (sub_pos.mpr hlt)]
    exact hstep hs ht hlt
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hstep ht hs hgt

/-- If the directional derivative along every unit-speed line in a convex set `G` exists and is
uniformly continuous with modulus `C * ω`, then `f` is both `(C * ω)`-semiconvex and
`(C * ω)`-semiconcave on `G`. -/
theorem isOmegaSemiconvex_and_semiconcave_of_lineDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Set E} (hG_conv : Convex ℝ G) {ω : ℝ → ℝ} (hω : IsModulus ω)
    {f : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlines : ∀ a ∈ G, ∀ v : E, ‖v‖ = 1 →
      (∀ t : ℝ, a + t • v ∈ G → DifferentiableAt ℝ (fun s ↦ f (a + s • v)) t) ∧
        UniformContinuousWithModulusOn (deriv fun s ↦ f (a + s • v))
          {t : ℝ | a + t • v ∈ G} (fun t ↦ C * ω t)) :
    IsOmegaSemiconvexOn G (fun t ↦ C * ω t) f ∧
      IsOmegaSemiconcaveOn G (fun t ↦ C * ω t) f := by
  rw [isOmegaSemiconvex_and_semiconcave_iff]
  intro x hx y hy l hl
  rcases eq_or_ne x y with rfl | hxy
  · simp [show l • x + (1 - l) • x = x by module, show l * f x + (1 - l) * f x = f x by ring]
  rcases eq_or_lt_of_le hl.1 with rfl | hl_pos
  · simp
  rcases eq_or_lt_of_le hl.2 with rfl | hl_lt
  · simp
  set d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let v : E := d⁻¹ • (x - y)
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
  obtain ⟨hdiff, huc⟩ := hlines y hy v hv
  let g : ℝ → ℝ := fun s ↦ f (y + s • v)
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) d, y + s • v ∈ G := fun s hs ↦ by
    have hcomb : y + s • v = (s / d) • x + (1 - s / d) • y := by
      dsimp only [v]
      rw [smul_smul, show s * d⁻¹ = s / d by ring, smul_sub, sub_smul, one_smul]; abel
    rw [hcomb]
    exact hG_conv hx hy (div_nonneg hs.1 hd_pos.le)
      (sub_nonneg.mpr ((div_le_one hd_pos).mpr hs.2)) (by ring)
  have hg_diff_Icc : ∀ s ∈ Set.Icc (0 : ℝ) d, DifferentiableAt ℝ g s :=
    fun s hs ↦ hdiff s (hseg s hs)
  have hg_cont : ContinuousOn g (Set.Icc 0 d) :=
    fun s hs ↦ (hg_diff_Icc s hs).continuousAt.continuousWithinAt
  have hld_pos : 0 < l * d := mul_pos hl_pos hd_pos
  have hld_lt : l * d < d := by nlinarith
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_deriv_eq_slope g hld_pos
    (hg_cont.mono (Set.Icc_subset_Icc_right hld_lt.le))
    (fun s hs ↦ (hg_diff_Icc s ⟨hs.1.le, hs.2.le.trans hld_lt.le⟩).differentiableWithinAt)
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_deriv_eq_slope g hld_lt
    (hg_cont.mono (Set.Icc_subset_Icc_left hld_pos.le))
    (fun s hs ↦ (hg_diff_Icc s ⟨hld_pos.le.trans hs.1.le, hs.2.le⟩).differentiableWithinAt)
  have hg0 : g 0 = f y := by simp [g]
  have hgd : g d = f x := by
    dsimp only [g, v]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
  have hgld : g (l * d) = f (l • x + (1 - l) • y) := by
    dsimp only [g, v]; congr 1
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one, smul_sub, sub_smul, one_smul]
    abel
  have h1 : g (l * d) - g 0 = (l * d) * deriv g ξ₁ := by
    rw [hslope₁, sub_zero, mul_div_cancel₀ _ hld_pos.ne']
  have h2 : g d - g (l * d) = ((1 - l) * d) * deriv g ξ₂ := by
    rw [hslope₂, show d - l * d = (1 - l) * d by ring,
      mul_div_cancel₀ _ (mul_pos (sub_pos.mpr hl_lt) hd_pos).ne']
  have hcomb_eq : g (l * d) - (l * g d + (1 - l) * g 0) =
      l * (1 - l) * d * (deriv g ξ₁ - deriv g ξ₂) := by
    calc
      g (l * d) - (l * g d + (1 - l) * g 0)
          = (1 - l) * (g (l * d) - g 0) - l * (g d - g (l * d)) := by ring
      _ = (1 - l) * (l * d * deriv g ξ₁) - l * ((1 - l) * d * deriv g ξ₂) := by rw [h1, h2]
      _ = l * (1 - l) * d * (deriv g ξ₁ - deriv g ξ₂) := by ring
  rw [← hgld, ← hgd, ← hg0, hcomb_eq, abs_mul,
    abs_of_nonneg (mul_nonneg (mul_nonneg hl_pos.le (sub_nonneg.mpr hl_lt.le)) hd_pos.le)]
  have hderiv_diff : |deriv g ξ₁ - deriv g ξ₂| ≤ C * ω |ξ₁ - ξ₂| := by
    simpa only [Real.dist_eq] using (uniformContinuousWithModulusOn_iff _ _ _).mp huc
      ξ₁ (hseg ξ₁ ⟨hξ₁.1.le, hξ₁.2.le.trans hld_lt.le⟩)
      ξ₂ (hseg ξ₂ ⟨hld_pos.le.trans hξ₂.1.le, hξ₂.2.le⟩)
  have hω_le : ω |ξ₁ - ξ₂| ≤ ω d := hω.mono (abs_nonneg _) hd_pos.le
    (abs_le.mpr ⟨by linarith [hξ₁.1, hξ₂.2], by linarith [hξ₁.2, hξ₂.1]⟩)
  exact mul_le_mul_of_nonneg_left (hderiv_diff.trans (mul_le_mul_of_nonneg_left hω_le hC))
    (mul_nonneg (mul_nonneg hl_pos.le (sub_nonneg.mpr hl_lt.le)) hd_pos.le)

/-- Three-way equivalence on an open convex set `G ⊆ ℝ^n` between:
1. being both `(C₁ * ω)`-semiconvex and `(C₁ * ω)`-semiconcave for some `C₁ > 0`,
2. having `(C₂ * ω)`-uniformly continuous derivatives along every unit-speed line for some
   `C₂ > 0`, and
3. being Fréchet differentiable on `G` with a global first-order Taylor bound of modulus `C₃ * ω`
   for some `C₃ > 0`. -/
theorem tfae_isOmegaSemiconvex_lineDeriv_taylor {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG_open : IsOpen G) (hG_conv : Convex ℝ G)
    {ω : ℝ → ℝ} (hω : IsModulus ω) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    List.TFAE
      [∃ C₁ > 0, IsOmegaSemiconvexOn G (fun t ↦ C₁ * ω t) f ∧
          IsOmegaSemiconcaveOn G (fun t ↦ C₁ * ω t) f,
       ∃ C₂ > 0, ∀ a ∈ G, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
          (∀ t : ℝ, a + t • v ∈ G → DifferentiableAt ℝ (fun s ↦ f (a + s • v)) t) ∧
            UniformContinuousWithModulusOn (deriv fun s ↦ f (a + s • v))
              {t : ℝ | a + t • v ∈ G} (fun t ↦ C₂ * ω t),
       (∀ x ∈ G, DifferentiableAt ℝ f x) ∧
          ∃ C₃ > 0, ∀ x ∈ G, ∀ h : EuclideanSpace ℝ (Fin n), x + h ∈ G →
            |f (x + h) - f x - fderiv ℝ f x h| ≤ C₃ * ‖h‖ * ω ‖h‖] := by
  tfae_have 1 → 3 := by
    rintro ⟨C₁, hC₁, hcvx, hcav⟩
    obtain ⟨hdiff, htaylor⟩ :=
      hasFDerivAt_and_taylor_of_isOmegaSemiconvex_semiconcave hG_open (hω.const_mul hC₁.le)
        hcvx hcav
    exact ⟨hdiff, C₁, hC₁, fun x hx h hh ↦ by linarith [htaylor x hx h hh]⟩
  tfae_have 3 → 2 := by
    rintro ⟨hdiff, C₃, hC₃, htaylor⟩
    exact ⟨2 * C₃, by linarith, fun a _ v hv ↦
      lineDeriv_uniformContinuousWithModulusOn_of_taylor hω hC₃.le hdiff htaylor hv⟩
  tfae_have 2 → 1 := by
    rintro ⟨C₂, hC₂, hlines⟩
    exact ⟨C₂, hC₂, isOmegaSemiconvex_and_semiconcave_of_lineDeriv hG_conv hω hC₂.le hlines⟩
  tfae_finish

end LineCharacterization

/-! ### Directional Derivative Increment Criterion -/

section DerivativeIncrement

/-- If `f : E → ℝ` is Fréchet differentiable on a convex set `G` and satisfies
`|fderiv ℝ f (x + h) h - fderiv ℝ f x h| ≤ ‖h‖ * ω ‖h‖` whenever `x, x + h ∈ G`, then `f` is both
`ω`-semiconvex and `ω`-semiconcave on `G`. -/
theorem isOmegaSemiconvex_and_semiconcave_of_fderiv_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Set E} (hG_conv : Convex ℝ G) {ω : ℝ → ℝ} (hω : IsModulus ω)
    {f : E → ℝ} (hdiff : ∀ x ∈ G, DifferentiableAt ℝ f x)
    (hinc : ∀ x ∈ G, ∀ h : E, x + h ∈ G →
      |fderiv ℝ f (x + h) h - fderiv ℝ f x h| ≤ ‖h‖ * ω ‖h‖) :
    IsOmegaSemiconvexOn G ω f ∧ IsOmegaSemiconcaveOn G ω f := by
  rw [isOmegaSemiconvex_and_semiconcave_iff]
  intro x hx y hy l hl
  rcases eq_or_ne x y with rfl | hxy
  · simp [show l • x + (1 - l) • x = x by module, show l * f x + (1 - l) * f x = f x by ring]
  rcases eq_or_lt_of_le hl.1 with rfl | hl_pos
  · simp
  rcases eq_or_lt_of_le hl.2 with rfl | hl_lt
  · simp
  let h : E := x - y
  let φ : ℝ → ℝ := fun t ↦ f (y + t • h)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • h ∈ G := fun t ht ↦ by
    rw [show y + t • h = t • x + (1 - t) • y by dsimp only [h]; module]
    exact hG_conv hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hφ_hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ f (y + t • h) h) t :=
    fun t ht ↦ (hdiff (y + t • h) (hseg t ht)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const h |>.const_add y)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hφ_hasDeriv t ht).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hslope₁⟩ := exists_deriv_eq_slope φ hl_pos
    (hφ_cont.mono (Set.Icc_subset_Icc_right hl_lt.le))
    (fun t ht ↦
      (hφ_hasDeriv t ⟨ht.1.le, ht.2.le.trans hl_lt.le⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨t, ht, hslope₂⟩ := exists_deriv_eq_slope φ hl_lt
    (hφ_cont.mono (Set.Icc_subset_Icc_left hl_pos.le))
    (fun r hr ↦
      (hφ_hasDeriv r ⟨hl_pos.le.trans hr.1.le, hr.2.le⟩).differentiableAt.differentiableWithinAt)
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hl_lt.le⟩
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hl_pos.le.trans ht.1.le, ht.2.le⟩
  have hφ0 : φ 0 = f y := by simp [φ]
  have hφ1 : φ 1 = f x := by simp [φ, h]
  have hφl : φ l = f (l • x + (1 - l) • y) := by dsimp only [φ, h]; congr 1; module
  have h1 : φ l - φ 0 = l * deriv φ s := by rw [hslope₁, sub_zero, mul_div_cancel₀ _ hl_pos.ne']
  have h2 : φ 1 - φ l = (1 - l) * deriv φ t := by
    rw [hslope₂, mul_div_cancel₀ _ (sub_pos.mpr hl_lt).ne']
  have hcomb_eq : φ l - (l * φ 1 + (1 - l) * φ 0) = l * (1 - l) * (deriv φ s - deriv φ t) := by
    calc
      φ l - (l * φ 1 + (1 - l) * φ 0) = (1 - l) * (φ l - φ 0) - l * (φ 1 - φ l) := by ring
      _ = (1 - l) * (l * deriv φ s) - l * ((1 - l) * deriv φ t) := by rw [h1, h2]
      _ = l * (1 - l) * (deriv φ s - deriv φ t) := by ring
  rw [← hφl, ← hφ1, ← hφ0, hcomb_eq, abs_mul,
    abs_of_nonneg (mul_nonneg hl_pos.le (sub_nonneg.mpr hl_lt.le)),
    (hφ_hasDeriv s hs_Icc).deriv, (hφ_hasDeriv t ht_Icc).deriv, abs_sub_comm]
  set u : E := y + s • h
  set v : E := y + t • h
  have hts_pos : 0 < t - s := by linarith [hs.2, ht.1]
  have huv : u + (t - s) • h = v := by dsimp only [u, v]; module
  have hstep := hinc u (hseg s hs_Icc) ((t - s) • h) (by rw [huv]; exact hseg t ht_Icc)
  rw [huv, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos hts_pos, norm_smul, Real.norm_eq_abs, abs_of_pos hts_pos] at hstep
  have hderiv_le : |fderiv ℝ f v h - fderiv ℝ f u h| ≤ ‖h‖ * ω ‖h‖ := by
    have hω_le : ω ((t - s) * ‖h‖) ≤ ω ‖h‖ := hω.mono (mul_nonneg hts_pos.le (norm_nonneg h))
      (norm_nonneg h) (by nlinarith [hs.1, ht.2, norm_nonneg h])
    have hmul : (t - s) * |fderiv ℝ f v h - fderiv ℝ f u h| ≤ (t - s) * (‖h‖ * ω ‖h‖) := by
      calc
        (t - s) * |fderiv ℝ f v h - fderiv ℝ f u h|
            ≤ (t - s) * ‖h‖ * ω ((t - s) * ‖h‖) := hstep
        _ = (t - s) * (‖h‖ * ω ((t - s) * ‖h‖)) := by ring
        _ ≤ (t - s) * (‖h‖ * ω ‖h‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω_le (norm_nonneg h)) hts_pos.le
    exact le_of_mul_le_mul_left hmul hts_pos
  have hrhs_eq : l * (1 - l) * (‖x - y‖ * ω ‖x - y‖) =
      l * (1 - l) * ‖x - y‖ * ω ‖x - y‖ := by ring
  simpa only [h, hrhs_eq] using
    mul_le_mul_of_nonneg_left hderiv_le (mul_nonneg hl_pos.le (sub_nonneg.mpr hl_lt.le))

end DerivativeIncrement

/-! ### Strip Example and Surjective Linear Transfer for `𝒢_n(ω)` -/

section CalGTransfer

private lemma exists_pos_lt_liminf_ereal {ω : ℝ → ℝ}
    (hliminf : (0 : EReal) <
      Filter.liminf (fun h : ℝ ↦ ((ω h / h : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0))) :
    ∃ m > 0, ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), m < ω h / h := by
  set L : EReal := Filter.liminf (fun h : ℝ ↦ ((ω h / h : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0))
  obtain ⟨m, hm_pos, hm_lt⟩ : ∃ m : ℝ, 0 < m ∧ (m : EReal) < L := by
    cases hL : L with
    | bot => rw [hL] at hliminf; exact absurd hliminf (not_lt_of_ge bot_le)
    | top => exact ⟨1, one_pos, EReal.coe_lt_top 1⟩
    | coe r =>
        rw [hL] at hliminf
        have hr : 0 < r := EReal.coe_pos.mp hliminf
        exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩
  refine ⟨m, hm_pos, ?_⟩
  filter_upwards [Filter.eventually_lt_of_lt_liminf hm_lt] with h hh
  exact EReal.coe_lt_coe_iff.mp hh

/-- If `ω` is a modulus satisfying `liminf_{h → 0+} ω(h) / h > 0` and `lim_{h → ∞} ω(h) / h = 0`,
then the open strip `ℝ × (0, 1)` belongs to `𝒢_2(ω)`. -/
theorem strip_inCalG {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hliminf : (0 : EReal) <
      Filter.liminf (fun h : ℝ ↦ ((ω h / h : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)))
    (htendsto : Filter.Tendsto (fun h : ℝ ↦ ω h / h) Filter.atTop (nhds 0)) :
    InCalG 2 ω {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1 ∧ p 1 < 1} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 1 ∧ p 1 < 1}
  have hS_open : IsOpen S := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    exact (isOpen_Ioi.preimage hcont).inter (isOpen_Iio.preimage hcont)
  have hS_conv : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    change 0 < (a • p + b • q) 1 ∧ (a • p + b • q) 1 < 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hq.1, hq.2]
    · exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩
  obtain ⟨m, hm_pos, hev⟩ := exists_pos_lt_liminf_ereal hliminf
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ : ℝ := min (δ₁ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
  have hω_small : ∀ t : ℝ, 0 < t → t ≤ δ → m * t ≤ ω t := fun t ht htd ↦
    ((lt_div_iff₀ ht).mp (hδ₁ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; exact lt_of_le_of_lt htd hδ_lt,
      ht⟩)).le
  have hω_large : ∀ t : ℝ, δ ≤ t → m * δ ≤ ω t := fun t ht ↦
    (hω_small δ hδ_pos le_rfl).trans (hω.mono hδ_pos.le (hδ_pos.le.trans ht) ht)
  let c : ℝ := (m * δ) / 2
  have hc_pos : 0 < c := by positivity
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ c * p 0 * p 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  let a : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₁
  have ha_0 : a 0 = 0 := by simp [a, he₁_0]
  have ha_1 : a 1 = 1 / 2 := by simp [a, he₁_1]
  have ha_mem : a ∈ S := by change 0 < a 1 ∧ a 1 < 1; rw [ha_1]; norm_num
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    simp [he₀_0] at h
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp₀_apply : ∀ q : EuclideanSpace ℝ (Fin 2), p₀ q = q 0 := fun _ ↦ rfl
  have hp₁_apply : ∀ q : EuclideanSpace ℝ (Fin 2), p₁ q = q 1 := fun _ ↦ rfl
  have hf_fderiv : ∀ p : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f ((c * p 0) • p₁ + (c * p 1) • p₀) p := fun p ↦ by
    have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * q 0) (c • p₀) p :=
      (p₀.hasFDerivAt).const_mul c
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p₁ p := p₁.hasFDerivAt
    have hmul := h0.mul h1
    have hlin : (c * p 0) • p₁ + p 1 • (c • p₀) = (c * p 0) • p₁ + (c * p 1) • p₀ := by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    rwa [hlin] at hmul
  have hinc : ∀ p ∈ S, ∀ h : EuclideanSpace ℝ (Fin 2), p + h ∈ S →
      |fderiv ℝ f (p + h) h - fderiv ℝ f p h| ≤ ‖h‖ * ω ‖h‖ := by
    intro p hp h hph
    rw [(hf_fderiv (p + h)).fderiv, (hf_fderiv p).fderiv]
    have hcalc : ((c * (p + h) 0) • p₁ + (c * (p + h) 1) • p₀) h -
        ((c * p 0) • p₁ + (c * p 1) • p₀) h = 2 * c * h 0 * h 1 := by
      simp only [add_apply, smul_apply, smul_eq_mul, hp₀_apply, hp₁_apply, PiLp.add_apply]; ring
    rw [hcalc, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc_pos]
    have hh0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h (0 : Fin 2)
    have hh1_norm : |h 1| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h (1 : Fin 2)
    have hh1_lt1 : |h 1| ≤ 1 := by
      have h1 : 0 < p 1 ∧ p 1 < 1 := hp
      have h2 : 0 < (p + h) 1 ∧ (p + h) 1 < 1 := hph
      simp only [PiLp.add_apply] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le (norm_nonneg h) with hn0 | hn_pos
    · have h0 : |h 0| = 0 := le_antisymm (hh0.trans (by linarith)) (abs_nonneg _)
      rw [h0, mul_zero, zero_mul, ← hn0, zero_mul]
    · by_cases hle : ‖h‖ ≤ δ
      · have h2c : 2 * c ≤ m := by dsimp only [c]; nlinarith
        calc
          2 * c * |h 0| * |h 1| ≤ 2 * c * ‖h‖ * ‖h‖ := by
            have h1 := mul_le_mul hh0 hh1_norm (abs_nonneg _) (norm_nonneg h); nlinarith
          _ ≤ m * ‖h‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2c hn_pos.le) hn_pos.le
          _ = ‖h‖ * (m * ‖h‖) := by ring
          _ ≤ ‖h‖ * ω ‖h‖ := mul_le_mul_of_nonneg_left (hω_small ‖h‖ hn_pos hle) hn_pos.le
      · push Not at hle
        calc
          2 * c * |h 0| * |h 1| ≤ 2 * c * ‖h‖ * 1 := by
            have h1 := mul_le_mul hh0 hh1_lt1 (abs_nonneg _) (norm_nonneg h); nlinarith
          _ = ‖h‖ * (m * δ) := by dsimp only [c]; ring
          _ ≤ ‖h‖ * ω ‖h‖ := mul_le_mul_of_nonneg_left (hω_large ‖h‖ hle.le) hn_pos.le
  obtain ⟨hcvx, hcav⟩ := isOmegaSemiconvex_and_semiconcave_of_fderiv_sub_le hS_conv hω
    (fun p _ ↦ (hf_fderiv p).differentiableAt) hinc
  have hray : ∀ l : ℝ, 0 ≤ l → a + l • e₀ ∈ S := fun l _ ↦ by
    change 0 < (a + l • e₀) 1 ∧ (a + l • e₀) 1 < 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha_1, he₀_1]; norm_num
  have hnot : ∀ C > 0, ¬ UniformContinuousWithModulusOn (fderiv ℝ f)
      {y | ∃ l : ℝ, 0 ≤ l ∧ y = a + l • e₀} (fun t ↦ C * ω t) := by
    intro C hC huc
    have hbound : ∀ l : ℝ, 0 < l → c / C ≤ ω l / l := by
      intro l hl
      have hstep := (uniformContinuousWithModulusOn_iff _ _ _).mp huc
        (a + l • e₀) ⟨l, hl.le, rfl⟩ a ⟨0, le_rfl, by simp⟩
      have he₀_norm : ‖e₀‖ = 1 := by
        dsimp only [e₀]; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
      have he₁_norm : ‖e₁‖ = 1 := by
        dsimp only [e₁]; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
      have hdist_dom : dist (a + l • e₀) a = l := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl,
          he₀_norm, mul_one]
      have hdist_cod : c * l ≤ dist (fderiv ℝ f (a + l • e₀)) (fderiv ℝ f a) := by
        rw [dist_eq_norm]
        have heval := ContinuousLinearMap.le_opNorm (fderiv ℝ f (a + l • e₀) - fderiv ℝ f a) e₁
        rw [he₁_norm, mul_one] at heval
        have hval : (fderiv ℝ f (a + l • e₀) - fderiv ℝ f a) e₁ = c * l := by
          rw [sub_apply, (hf_fderiv (a + l • e₀)).fderiv, (hf_fderiv a).fderiv]
          simp only [add_apply, smul_apply, smul_eq_mul, hp₀_apply, hp₁_apply,
            PiLp.add_apply, PiLp.smul_apply, ha_0, ha_1, he₀_0, he₀_1, he₁_0, he₁_1]; ring
        rwa [hval, Real.norm_eq_abs, abs_of_pos (mul_pos hc_pos hl)] at heval
      rw [hdist_dom] at hstep
      rw [div_le_div_iff₀ hC hl]
      linarith [hdist_cod.trans hstep]
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (htendsto (Iio_mem_nhds (div_pos hc_pos hC)))
    have hlt : ω (max L 1) / max L 1 < c / C := hL (max L 1) (le_max_left L 1)
    linarith [hbound (max L 1) (lt_of_lt_of_le one_pos (le_max_right L 1))]
  rw [inCalG_iff]
  exact ⟨hS_open, hS_conv, a, e₀, f, ha_mem, he₀_ne,
    contDiffOn_one_of_isOmegaSemiconvexOn_and_isOmegaSemiconcaveOn hS_open hω hcvx hcav,
    hcvx, hcav, hray, hnot⟩

private lemma mem_recessionCone_of_open_convex_ray {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {a x : E} (hray : ∀ l : ℝ, 0 ≤ l → a + l • x ∈ U) :
    x ∈ Set.recessionCone ℝ U := by
  rw [Set.mem_recessionCone]
  intro y hy t ht
  obtain ⟨δ, hz, hδ_pos⟩ :=
    ((eventually_ray_mem_of_isOpen hU_open hy (y - a)).and self_mem_nhdsWithin).exists
  have h1δ : 0 < 1 + δ := by linarith
  have hw : a + ((1 + δ) / δ * t) • x ∈ U :=
    hray ((1 + δ) / δ * t) (mul_nonneg (div_nonneg h1δ.le hδ_pos.le) ht)
  have hcomb : (1 / (1 + δ)) • (y + δ • (y - a)) +
      (δ / (1 + δ)) • (a + ((1 + δ) / δ * t) • x) = y + t • x := by
    have hcoef1 : 1 / (1 + δ) + δ / (1 + δ) = 1 := by field_simp [h1δ.ne']
    have hcoef2 : (δ / (1 + δ)) * ((1 + δ) / δ * t) = t := by field_simp [h1δ.ne', hδ_pos.ne']
    have hcoef3 : (1 / (1 + δ)) * δ = δ / (1 + δ) := by ring
    calc
      (1 / (1 + δ)) • (y + δ • (y - a)) +
          (δ / (1 + δ)) • (a + ((1 + δ) / δ * t) • x)
          = (1 / (1 + δ)) • y + ((1 / (1 + δ)) * δ) • (y - a) +
            (δ / (1 + δ)) • a + ((δ / (1 + δ)) * ((1 + δ) / δ * t)) • x := by
        rw [smul_add, smul_add, smul_smul, smul_smul]; abel
      _ = (1 / (1 + δ) + δ / (1 + δ)) • y + t • x := by
        rw [hcoef2, hcoef3, smul_sub, add_smul]; abel
      _ = y + t • x := by rw [hcoef1, one_smul]
  rw [← hcomb]
  exact hU_conv hz hw (div_nonneg zero_le_one h1δ.le) (div_nonneg hδ_pos.le h1δ.le)
    (by field_simp [h1δ.ne'])

/-- If `G ⊆ ℝ^m` is open and convex, `ω` is a concave modulus, `L : ℝ^m →ₗ[ℝ] ℝ²` is surjective,
`L(G) ∈ 𝒢_2(ω)`, and `rec(L(G)) ⊆ L(rec(G))`, then `G ∈ 𝒢_m(ω)`. -/
theorem inCalG_of_linear_surj {m : ℕ} {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    {G : Set (EuclideanSpace ℝ (Fin m))} (hG_open : IsOpen G) (hG_conv : Convex ℝ G)
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL_surj : Function.Surjective L)
    (hLG : InCalG 2 ω (L '' G))
    (hrec : (Set.recessionCone ℝ (L '' G) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      L '' (Set.recessionCone ℝ G : Set (EuclideanSpace ℝ (Fin m)))) :
    InCalG m ω G := by
  obtain ⟨hLG_open, hLG_conv, a₂, x₂, f₂, ha₂, hx₂, hf₂_cd, hf₂_cvx, hf₂_cav, hray₂, hnot₂⟩ :=
    (inCalG_iff 2 ω (L '' G)).mp hLG
  obtain ⟨x₁, hx₁_rec, hx₁_eq⟩ :=
    hrec (mem_recessionCone_of_open_convex_ray hLG_open hLG_conv hray₂)
  obtain ⟨a₁, ha₁, ha₁_eq⟩ := ha₂
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₂ (by rw [← hx₁_eq, h0, map_zero])
  have hray₁ : ∀ l : ℝ, 0 ≤ l → a₁ + l • x₁ ∈ G :=
    fun l hl ↦ Set.mem_recessionCone.mp hx₁_rec a₁ ha₁ l hl
  let L_clm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 2) := L.toContinuousLinearMap
  let K : ℝ := max 1 ‖L_clm‖
  have hK_ge1 : 1 ≤ K := le_max_left 1 ‖L_clm‖
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK_ge1
  let c : ℝ := (K ^ 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (pow_pos hK_pos 2)
  let f₁ : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ c * f₂ (L u)
  have hf₁_cd : ContDiffOn ℝ 1 f₁ G :=
    contDiffOn_const.mul (hf₂_cd.comp L_clm.contDiff.contDiffOn fun u hu ↦ ⟨u, hu, rfl⟩)
  have hsemi₁ : IsOmegaSemiconvexOn G ω f₁ ∧ IsOmegaSemiconcaveOn G ω f₁ := by
    rw [isOmegaSemiconvex_and_semiconcave_iff]
    have habs₂ := (isOmegaSemiconvex_and_semiconcave_iff (L '' G) ω f₂).mp ⟨hf₂_cvx, hf₂_cav⟩
    intro u hu v hv l hl
    have hstep := habs₂ (L u) ⟨u, hu, rfl⟩ (L v) ⟨v, hv, rfl⟩ l hl
    have hlhs : f₁ (l • u + (1 - l) • v) - (l * f₁ u + (1 - l) * f₁ v) =
        c * (f₂ (l • L u + (1 - l) • L v) - (l * f₂ (L u) + (1 - l) * f₂ (L v))) := by
      dsimp only [f₁]; rw [map_add, map_smul, map_smul]; ring
    rw [hlhs, abs_mul, abs_of_pos hc_pos]
    have hnorm_L : ‖L u - L v‖ ≤ K * ‖u - v‖ := by
      rw [← map_sub]
      exact (L_clm.le_opNorm (u - v)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 ‖L_clm‖) (norm_nonneg (u - v)))
    have hprod_le : ‖L u - L v‖ * ω ‖L u - L v‖ ≤ K ^ 2 * (‖u - v‖ * ω ‖u - v‖) := by
      rcases eq_or_lt_of_le (norm_nonneg (u - v)) with h0 | hpos
      · have huv_eq : u - v = 0 := norm_eq_zero.mp h0.symm
        have hL0 : L u - L v = 0 := by rw [← map_sub, huv_eq, map_zero]
        simp [hL0, huv_eq]
      · have hω_le : ω ‖L u - L v‖ ≤ K * ω ‖u - v‖ :=
          (hω.mono (norm_nonneg _) (mul_nonneg hK_pos.le hpos.le) hnorm_L).trans
            (concaveOn_Ici_mul_le hω_conc (fun t ht ↦ hω.nonneg ht) hpos hK_ge1)
        calc
          ‖L u - L v‖ * ω ‖L u - L v‖ ≤ (K * ‖u - v‖) * (K * ω ‖u - v‖) :=
            mul_le_mul hnorm_L hω_le (hω.nonneg (norm_nonneg _)) (mul_nonneg hK_pos.le hpos.le)
          _ = K ^ 2 * (‖u - v‖ * ω ‖u - v‖) := by ring
    have hcoeff : 0 ≤ l * (1 - l) := mul_nonneg hl.1 (sub_nonneg.mpr hl.2)
    calc
      c * |f₂ (l • L u + (1 - l) • L v) - (l * f₂ (L u) + (1 - l) * f₂ (L v))|
          ≤ c * (l * (1 - l) * ‖L u - L v‖ * ω ‖L u - L v‖) :=
        mul_le_mul_of_nonneg_left hstep hc_pos.le
      _ = c * (l * (1 - l)) * (‖L u - L v‖ * ω ‖L u - L v‖) := by ring
      _ ≤ c * (l * (1 - l)) * (K ^ 2 * (‖u - v‖ * ω ‖u - v‖)) :=
        mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hc_pos.le hcoeff)
      _ = (c * K ^ 2) * (l * (1 - l) * ‖u - v‖ * ω ‖u - v‖) := by ring
      _ = l * (1 - l) * ‖u - v‖ * ω ‖u - v‖ := by
        dsimp only [c]; rw [inv_mul_cancel₀ (pow_ne_zero 2 hK_pos.ne'), one_mul]
  have hf₂_diff : ∀ y ∈ L '' G, DifferentiableAt ℝ f₂ y :=
    (hasFDerivAt_and_taylor_of_isOmegaSemiconvex_semiconcave hLG_open hω hf₂_cvx hf₂_cav).1
  have hf₁_fderiv : ∀ u ∈ G, fderiv ℝ f₁ u = c • ((fderiv ℝ f₂ (L u)).comp L_clm) := fun u hu ↦
    (((hf₂_diff (L u) ⟨u, hu, rfl⟩).hasFDerivAt.comp u L_clm.hasFDerivAt).const_mul c).fderiv
  obtain ⟨R, hLR⟩ :=
    LinearMap.exists_rightInverse_of_surjective L (LinearMap.range_eq_top.mpr hL_surj)
  let R_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m) := R.toContinuousLinearMap
  have hLR_apply : ∀ w : EuclideanSpace ℝ (Fin 2), L_clm (R_clm w) = w :=
    fun w ↦ LinearMap.congr_fun hLR w
  let M : ℝ := max 1 ‖R_clm‖
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 ‖R_clm‖)
  have hx₂_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr hx₂
  let r : ℝ := max 1 (‖x₁‖ / ‖x₂‖)
  have hr_ge1 : 1 ≤ r := le_max_left 1 _
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr_ge1
  have hnot₁ : ∀ C > 0, ¬ UniformContinuousWithModulusOn (fderiv ℝ f₁)
      {y | ∃ l : ℝ, 0 ≤ l ∧ y = a₁ + l • x₁} (fun t ↦ C * ω t) := by
    intro C hC huc
    let C₂ : ℝ := c⁻¹ * M * C * r
    apply hnot₂ C₂ (by positivity)
    rw [uniformContinuousWithModulusOn_iff]
    rintro y₁ ⟨s, hs, rfl⟩ y₂ ⟨t, ht, rfl⟩
    let u₁ : EuclideanSpace ℝ (Fin m) := a₁ + s • x₁
    let u₂ : EuclideanSpace ℝ (Fin m) := a₁ + t • x₁
    have hLu₁ : L u₁ = a₂ + s • x₂ := by dsimp only [u₁]; rw [map_add, map_smul, ha₁_eq, hx₁_eq]
    have hLu₂ : L u₂ = a₂ + t • x₂ := by dsimp only [u₂]; rw [map_add, map_smul, ha₁_eq, hx₁_eq]
    have hnorm_fderiv : ‖fderiv ℝ f₂ (a₂ + s • x₂) - fderiv ℝ f₂ (a₂ + t • x₂)‖ ≤
        c⁻¹ * M * ‖fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have heq_w : (fderiv ℝ f₂ (a₂ + s • x₂) - fderiv ℝ f₂ (a₂ + t • x₂)) w =
          c⁻¹ * (fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂) (R_clm w) := by
        rw [sub_apply, sub_apply, hf₁_fderiv u₁ (hray₁ s hs), hf₁_fderiv u₂ (hray₁ t ht),
          hLu₁, hLu₂]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hLR_apply]
        field_simp [hc_pos.ne']
      rw [heq_w, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      have h1 : |(fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂) (R_clm w)| ≤
          ‖fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂‖ * ‖R_clm w‖ := by
        simpa only [Real.norm_eq_abs] using (fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂).le_opNorm (R_clm w)
      have h2 : ‖R_clm w‖ ≤ M * ‖w‖ :=
        (R_clm.le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 ‖R_clm‖) (norm_nonneg w))
      calc
        c⁻¹ * |(fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂) (R_clm w)|
            ≤ c⁻¹ * (‖fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂‖ * (M * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
            (inv_nonneg.mpr hc_pos.le)
        _ = c⁻¹ * M * ‖fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂‖ * ‖w‖ := by ring
    have huc_step : ‖fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂‖ ≤ C * ω ‖u₁ - u₂‖ := by
      simpa only [dist_eq_norm] using
        (uniformContinuousWithModulusOn_iff _ _ _).mp huc u₁ ⟨s, hs, rfl⟩ u₂ ⟨t, ht, rfl⟩
    have hdist_u : ‖u₁ - u₂‖ = |s - t| * ‖x₁‖ := by
      rw [show u₁ - u₂ = (s - t) • x₁ by dsimp only [u₁, u₂]; module, norm_smul, Real.norm_eq_abs]
    have hdist_y : dist (a₂ + s • x₂) (a₂ + t • x₂) = |s - t| * ‖x₂‖ := by
      rw [dist_eq_norm, show (a₂ + s • x₂) - (a₂ + t • x₂) = (s - t) • x₂ by module,
        norm_smul, Real.norm_eq_abs]
    have hω_rel : ω ‖u₁ - u₂‖ ≤ r * ω (dist (a₂ + s • x₂) (a₂ + t • x₂)) := by
      rw [hdist_u, hdist_y]
      rcases eq_or_ne s t with rfl | hst
      · simp [hω.map_zero]
      · have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
        have hdy_pos : 0 < |s - t| * ‖x₂‖ := mul_pos hst_pos hx₂_pos
        have hle_r : |s - t| * ‖x₁‖ ≤ r * (|s - t| * ‖x₂‖) := by
          have h1 : ‖x₁‖ ≤ r * ‖x₂‖ := (div_le_iff₀ hx₂_pos).mp (le_max_right 1 _)
          calc
            |s - t| * ‖x₁‖ ≤ |s - t| * (r * ‖x₂‖) := mul_le_mul_of_nonneg_left h1 hst_pos.le
            _ = r * (|s - t| * ‖x₂‖) := by ring
        exact (hω.mono (mul_nonneg hst_pos.le (norm_nonneg x₁))
          (mul_nonneg hr_pos.le hdy_pos.le) hle_r).trans
          (concaveOn_Ici_mul_le hω_conc (fun z hz ↦ hω.nonneg hz) hdy_pos hr_ge1)
    rw [dist_eq_norm]
    calc
      ‖fderiv ℝ f₂ (a₂ + s • x₂) - fderiv ℝ f₂ (a₂ + t • x₂)‖
          ≤ c⁻¹ * M * ‖fderiv ℝ f₁ u₁ - fderiv ℝ f₁ u₂‖ := hnorm_fderiv
      _ ≤ c⁻¹ * M * (C * ω ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left huc_step (by positivity)
      _ ≤ c⁻¹ * M * (C * (r * ω (dist (a₂ + s • x₂) (a₂ + t • x₂)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω_rel hC.le) (by positivity)
      _ = C₂ * ω (dist (a₂ + s • x₂) (a₂ + t • x₂)) := by dsimp only [C₂]; ring
  rw [inCalG_iff]
  exact ⟨hG_open, hG_conv, a₁, x₁, f₁, ha₁, hx₁_ne, hf₁_cd, hsemi₁.1, hsemi₁.2, hray₁, hnot₁⟩

end CalGTransfer

end Papers.arxiv_2403_14901
