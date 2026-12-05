module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Improving Cauchy's
   Theorem in Constructive Analysis", arXiv:2410.11058, https://arxiv.org/abs/2410.11058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2410_11058.Defs
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.Polygonal
import TauCeti.Analysis.Contour.Curve.Integrability

/-!
# Polygonal Approximation and Affine Reparametrization

Formalizes Lemma `\ref{sep02l1}` from Douglas S. Bridges, *Improving Cauchy's Integral Theorem
in Constructive Analysis* (`arXiv:2410.11058`, 2024-10-14), constructing uniform polygonal
interpolants of continuous closed paths on `[0, 1]` and showing they are piecewise `C¹` and
within `ε` in supremum norm, together with affine reparametrization of piecewise-`C¹` paths and
contour integrals from `[a, b]` to `[0, 1]`.

## Main declarations

- `polygonalUniformInterp`: uniform-grid piecewise-affine interpolant on `[0, 1]`.
- `exists_polygonal_approx_of_continuousOn`: uniform polygonal (hence piecewise-`C¹`)
  approximation within `2 * ε / 3` pointwise and `ε` in `supNormOn`.
- `exists_piecewiseC1_approx_of_continuousOn`: Lemma `\ref{sep02l1}` (`main.tex:194-234`).
- `isPiecewiseC1On_comp_affine`: invariance of `TauCeti.IsPiecewiseC1On` under affine
  reparametrization from `[a, b]` (`a < b`) to `[0, 1]`.
- `contourIntegral_comp_affine`: invariance of contour integrals under affine reparametrization
  from `[a, b]` to `[0, 1]` (`main.tex:266-267`).
- `intervalIntegrable_contour_comp_affine`: interval integrability along the affine
  reparametrization of a piecewise-`C¹` path.

## Source correspondence

- `main.tex:194-234`: Lemma `\ref{sep02l1}` (`exists_polygonal_approx_of_continuousOn`,
  `exists_piecewiseC1_approx_of_continuousOn`).
- `main.tex:266-267`: reduction of `[a, b]` to `[0, 1]` (`isPiecewiseC1On_comp_affine`,
  `contourIntegral_comp_affine`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_11058

noncomputable section

open Metric Set Topology

section PolygonalInterpolation

/-- Piecewise-affine interpolant of `f : ℝ → ℂ` on `[0, 1]` over the uniform grid `k / n`
(`0 ≤ k ≤ n`) for `n ≥ 1`. Outside `(0, 1)` it takes the endpoint values `f 0` and `f 1`. -/
def polygonalUniformInterp (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  if x ≤ 0 then f 0
  else if 1 ≤ x then f 1
  else
    let i := min (Nat.floor ((n : ℝ) * x)) (n - 1)
    let t := (n : ℝ) * x - (i : ℝ)
    (1 - t) • f ((i : ℝ) / (n : ℝ)) + t • f (((i : ℝ) + 1) / (n : ℝ))

/-- Defining characterization of `polygonalUniformInterp`. -/
theorem polygonalUniformInterp_def (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    polygonalUniformInterp f n x =
      if x ≤ 0 then f 0
      else if 1 ≤ x then f 1
      else
        let i := min (Nat.floor ((n : ℝ) * x)) (n - 1)
        let t := (n : ℝ) * x - (i : ℝ)
        (1 - t) • f ((i : ℝ) / (n : ℝ)) + t • f (((i : ℝ) + 1) / (n : ℝ)) :=
  (rfl)

/-- Value of `polygonalUniformInterp` at `0`. -/
@[simp]
theorem polygonalUniformInterp_zero (f : ℝ → ℂ) (n : ℕ) :
    polygonalUniformInterp f n 0 = f 0 := by
  simp [polygonalUniformInterp_def]

/-- Value of `polygonalUniformInterp` at `1`. -/
@[simp]
theorem polygonalUniformInterp_one (f : ℝ → ℂ) (n : ℕ) :
    polygonalUniformInterp f n 1 = f 1 := by
  simp [polygonalUniformInterp_def]

/-- `polygonalUniformInterp` agrees with `f` at every grid node `j / n` (`j ≤ n`) when `0 < n`. -/
theorem polygonalUniformInterp_grid (f : ℝ → ℂ) {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j ≤ n) :
    polygonalUniformInterp f n ((j : ℝ) / (n : ℝ)) = f ((j : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  rcases eq_or_lt_of_le hj with rfl | hjn
  · simp [div_self hn0]
  have hx0 : ¬ (j : ℝ) / (n : ℝ) ≤ 0 :=
    not_le.mpr (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hn_pos)
  have hx1 : ¬ 1 ≤ (j : ℝ) / (n : ℝ) :=
    not_le.mpr ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hjn))
  have hmul : (n : ℝ) * ((j : ℝ) / (n : ℝ)) = (j : ℝ) := mul_div_cancel₀ _ hn0
  have hmin : min j (n - 1) = j := min_eq_left (Nat.le_sub_one_of_lt hjn)
  rw [polygonalUniformInterp_def, ite_eq_right hx0, ite_eq_right hx1]
  simp only [hmul, Nat.floor_natCast, hmin, sub_self, sub_zero, one_smul, zero_smul, add_zero]

/-- On each grid cell `[k / n, (k + 1) / n]` (`k < n`), `polygonalUniformInterp f n` equals the
convex combination of the cell endpoint values `f (k / n)` and `f ((k + 1) / n)`. -/
theorem polygonalUniformInterp_eq_on_cell (f : ℝ → ℂ) {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {x : ℝ} (hx : x ∈ Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) :
    polygonalUniformInterp f n x =
      (1 - ((n : ℝ) * x - (k : ℝ))) • f ((k : ℝ) / (n : ℝ)) +
        ((n : ℝ) * x - (k : ℝ)) • f (((k : ℝ) + 1) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hx.1 with rfl | hlt1
  · rw [polygonalUniformInterp_grid f hn hk.le, mul_div_cancel₀ _ hn0, sub_self, sub_zero,
      one_smul, zero_smul, add_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt2
  · have hgrid : polygonalUniformInterp f n (((k : ℝ) + 1) / (n : ℝ)) =
        f (((k : ℝ) + 1) / (n : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        polygonalUniformInterp_grid f hn (Nat.add_one_le_of_lt hk)
    rw [hgrid, mul_div_cancel₀ _ hn0, add_sub_cancel_left, sub_self, zero_smul, one_smul,
      zero_add]
  have hx0 : ¬ x ≤ 0 := by
    refine not_le.mpr (lt_of_le_of_lt ?_ hlt1)
    exact div_nonneg (Nat.cast_nonneg k) hn_pos.le
  have hx1 : ¬ 1 ≤ x := by
    refine not_le.mpr (lt_of_lt_of_le hlt2 ?_)
    rw [div_le_one hn_pos]
    exact_mod_cast Nat.add_one_le_of_lt hk
  have hmul_lo : (k : ℝ) < (n : ℝ) * x := (div_lt_iff₀' hn_pos).mp hlt1
  have hmul_hi : (n : ℝ) * x < (k : ℝ) + 1 := (lt_div_iff₀' hn_pos).mp hlt2
  have hfl : Nat.floor ((n : ℝ) * x) = k :=
    Nat.floor_eq_iff (mul_nonneg hn_pos.le (lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k)
      hn_pos.le) hlt1).le) |>.mpr ⟨hmul_lo.le, hmul_hi⟩
  have hmin : min k (n - 1) = k := min_eq_left (Nat.le_sub_one_of_lt hk)
  rw [polygonalUniformInterp_def, ite_eq_right hx0, ite_eq_right hx1]
  simp only [hfl, hmin]

/-- On each grid cell `[k / n, (k + 1) / n]`, `polygonalUniformInterp f n` equals the affine
interpolant between its own cell endpoint values (in the shape of `IsPolygonalOnInterval`). -/
theorem polygonalUniformInterp_eq_affine_on_cell (f : ℝ → ℂ) {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {x : ℝ} (hx : x ∈ Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) :
    polygonalUniformInterp f n x =
      polygonalUniformInterp f n ((k : ℝ) / (n : ℝ)) +
        ((x - (k : ℝ) / (n : ℝ)) / (((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ))) •
          (polygonalUniformInterp f n (((k : ℝ) + 1) / (n : ℝ)) -
            polygonalUniformInterp f n ((k : ℝ) / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [polygonalUniformInterp_eq_on_cell f hn hk hx, polygonalUniformInterp_grid f hn hk.le]
  have hgrid1 : polygonalUniformInterp f n (((k : ℝ) + 1) / (n : ℝ)) =
      f (((k : ℝ) + 1) / (n : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      polygonalUniformInterp_grid f hn (Nat.add_one_le_of_lt hk)
  rw [hgrid1]
  have hratio : (x - (k : ℝ) / (n : ℝ)) / (((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ)) =
      (n : ℝ) * x - (k : ℝ) := by
    have hden : (((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
      rw [← sub_div, add_sub_cancel_left]
    rw [hden, div_div_eq_mul_div, div_one, sub_mul, div_mul_cancel₀ _ hn0, mul_comm x (n : ℝ)]
  rw [hratio]
  simp only [sub_smul, one_smul, smul_sub]
  abel

/-- For `n ≥ 1`, `polygonalUniformInterp f n` is polygonal on `[0, 1]`. -/
theorem polygonalUniformInterp_isPolygonalOnInterval (f : ℝ → ℂ) {n : ℕ} (hn : 0 < n) :
    TauCeti.IsPolygonalOnInterval (polygonalUniformInterp f n) 0 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨n, hn, fun j : Fin (n + 1) ↦ (j : ℝ) / (n : ℝ), ?_, by simp, by simp [div_self hn0],
    fun i t ht ↦ ?_⟩
  · intro i j hij
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn_pos
  · simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at ht ⊢
    exact polygonalUniformInterp_eq_affine_on_cell f hn i.isLt ht

end PolygonalInterpolation

section LemmaSep02l1

/-- Constructive uniform polygonal (hence piecewise-`C¹`) approximation of a continuous
curve `f` on `[0, 1]`, satisfying `‖f x - g x‖ < 2 * ε / 3` everywhere on `[0, 1]` and
`supNormOn (fun x ↦ f x - g x) 0 1 ≤ ε`. -/
theorem exists_polygonal_approx_of_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, TauCeti.IsPolygonalOnInterval g 0 1 ∧ TauCeti.IsPiecewiseC1On g 0 1 ∧
      g 0 = f 0 ∧ g 1 = f 1 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x - g x‖ < 2 * ε / 3) ∧
      supNormOn (fun x ↦ f x - g x) 0 1 ≤ ε := by
  have huc : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / 3) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let n : ℕ := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_inv_lt : (1 : ℝ) / (n : ℝ) < δ := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using hm
  let g : ℝ → ℂ := polygonalUniformInterp f n
  have hg_poly : TauCeti.IsPolygonalOnInterval g 0 1 :=
    polygonalUniformInterp_isPolygonalOnInterval f hn
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x - g x‖ < 2 * ε / 3 := by
    intro x hx
    let k : ℕ := min (Nat.floor ((n : ℝ) * x)) (n - 1)
    have hk : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)
    have hkx_lo : (k : ℝ) / (n : ℝ) ≤ x := by
      refine (div_le_iff₀' hn_pos).mpr ?_
      exact le_trans (Nat.cast_le.mpr (min_le_left _ _))
        (Nat.floor_le (mul_nonneg hn_pos.le hx.1))
    have hkx_hi : x ≤ ((k : ℝ) + 1) / (n : ℝ) := by
      rcases le_or_gt (Nat.floor ((n : ℝ) * x)) (n - 1) with hle | hgt
      · have hkeq : k = Nat.floor ((n : ℝ) * x) := min_eq_left hle
        refine (le_div_iff₀' hn_pos).mpr ?_
        rw [hkeq]
        exact (Nat.lt_floor_add_one ((n : ℝ) * x)).le
      · have hkeq : k = n - 1 := min_eq_right hgt.le
        have hkn : (k : ℝ) + 1 = (n : ℝ) := by
          have hk1 : k + 1 = n := by rw [hkeq]; exact Nat.sub_add_cancel hn
          exact_mod_cast hk1
        rw [hkn, div_self hn_pos.ne']
        exact hx.2
    have hk_mem : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk.le)⟩
    have hk1_mem : ((k : ℝ) + 1) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by positivity) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
      exact_mod_cast Nat.add_one_le_of_lt hk
    have hdist1 : dist x ((k : ℝ) / (n : ℝ)) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hkx_lo)]
      have hdiff : x - (k : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by
        have hstep : ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          rw [← sub_div, add_sub_cancel_left]
        linarith
      exact lt_of_le_of_lt hdiff hn_inv_lt
    have hdist2 : dist (((k : ℝ) + 1) / (n : ℝ)) ((k : ℝ) / (n : ℝ)) < δ := by
      rw [Real.dist_eq, ← sub_div, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hn_pos)]
      exact hn_inv_lt
    have hf1 : ‖f x - f ((k : ℝ) / (n : ℝ))‖ < ε / 3 := by
      simpa only [Complex.dist_eq] using hδ_bound x hx ((k : ℝ) / (n : ℝ)) hk_mem hdist1
    have hf2 : ‖f (((k : ℝ) + 1) / (n : ℝ)) - f ((k : ℝ) / (n : ℝ))‖ < ε / 3 := by
      simpa only [Complex.dist_eq] using
        hδ_bound (((k : ℝ) + 1) / (n : ℝ)) hk1_mem ((k : ℝ) / (n : ℝ)) hk_mem hdist2
    have hgx : g x = (1 - ((n : ℝ) * x - (k : ℝ))) • f ((k : ℝ) / (n : ℝ)) +
        ((n : ℝ) * x - (k : ℝ)) • f (((k : ℝ) + 1) / (n : ℝ)) :=
      polygonalUniformInterp_eq_on_cell f hn hk ⟨hkx_lo, hkx_hi⟩
    let t : ℝ := (n : ℝ) * x - (k : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀' hn_pos).mp hkx_lo)
    have ht1 : t ≤ 1 := by
      have hmul : (n : ℝ) * x ≤ (k : ℝ) + 1 := (le_div_iff₀' hn_pos).mp hkx_hi
      linarith
    have hdiff_eq : f x - g x =
        (f x - f ((k : ℝ) / (n : ℝ))) -
          t • (f (((k : ℝ) + 1) / (n : ℝ)) - f ((k : ℝ) / (n : ℝ))) := by
      rw [hgx]
      change f x - ((1 - t) • f ((k : ℝ) / (n : ℝ)) + t • f (((k : ℝ) + 1) / (n : ℝ))) =
        (f x - f ((k : ℝ) / (n : ℝ))) -
          t • (f (((k : ℝ) + 1) / (n : ℝ)) - f ((k : ℝ) / (n : ℝ)))
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have htri : ‖f x - g x‖ ≤ ‖f x - f ((k : ℝ) / (n : ℝ))‖ +
        t * ‖f (((k : ℝ) + 1) / (n : ℝ)) - f ((k : ℝ) / (n : ℝ))‖ := by
      rw [hdiff_eq]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg ht0]
    have hsecond : t * ‖f (((k : ℝ) + 1) / (n : ℝ)) - f ((k : ℝ) / (n : ℝ))‖ ≤ ε / 3 := by
      calc
        t * ‖f (((k : ℝ) + 1) / (n : ℝ)) - f ((k : ℝ) / (n : ℝ))‖
            ≤ 1 * (ε / 3) :=
          mul_le_mul ht1 hf2.le (norm_nonneg _) zero_le_one
        _ = ε / 3 := one_mul _
    linarith
  have hsup : supNormOn (fun x ↦ f x - g x) 0 1 ≤ ε :=
    supNormOn_le_of_forall_norm_le zero_le_one fun x hx ↦ by linarith [hpt x hx]
  exact ⟨g, hg_poly, hg_poly.isPiecewiseC1On, polygonalUniformInterp_zero f n,
    polygonalUniformInterp_one f n, hpt, hsup⟩

/-- Every continuous closed curve `f` on `[0, 1]` can be uniformly approximated within `ε > 0` by a
piecewise-`C¹` closed curve `g` with `g 0 = f 0`, `g 1 = f 1`, and `g 0 = g 1`. -/
theorem exists_piecewiseC1_approx_of_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hclosed : f 0 = f 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, TauCeti.IsPiecewiseC1On g 0 1 ∧ g 0 = f 0 ∧ g 1 = f 1 ∧ g 0 = g 1 ∧
      supNormOn (fun x ↦ f x - g x) 0 1 ≤ ε := by
  obtain ⟨g, _, hgC1, hg0, hg1, _, hsup⟩ := exists_polygonal_approx_of_continuousOn hf hε
  exact ⟨g, hgC1, hg0, hg1, hg0.trans (hclosed.trans hg1.symm), hsup⟩

end LemmaSep02l1

section AffineReparametrization

/-- Affine reparametrization `u ↦ γ (a + (b - a) * u)` from `[0, 1]` to `[a, b]` (`a < b`)
preserves `TauCeti.IsPiecewiseC1On`. -/
theorem isPiecewiseC1On_comp_affine {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hab : a < b) : TauCeti.IsPiecewiseC1On (fun u : ℝ ↦ γ (a + (b - a) * u)) 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let L : ℝ → ℝ := fun u ↦ a + (b - a) * u
  have hmaps01 : Set.MapsTo L (uIcc (0 : ℝ) 1) (uIcc a b) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    rw [uIcc_of_le hab.le]
    exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  have hcont : ContinuousOn (fun u : ℝ ↦ γ (L u)) (uIcc (0 : ℝ) 1) :=
    hγ.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hmaps01
  obtain ⟨p, hp, hC1⟩ := hγ.exists_breakpoints
  let q : Finset ℝ := p.image (fun t ↦ (t - a) / (b - a))
  refine TauCeti.IsPiecewiseC1On.of_breakpoints hcont q ?_ fun c d hcd hdisj ↦ ?_
  · intro u hu
    simp only [q, Finset.coe_image, mem_image, Finset.mem_coe] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have htIoo : t ∈ Ioo a b := by
      simpa only [min_eq_left hab.le, max_eq_right hab.le] using hp ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
    exact ⟨div_pos (sub_pos.mpr htIoo.1) hba, (div_lt_one hba).mpr (by linarith [htIoo.2])⟩
  · rcases lt_or_ge d c with hdc | hcd_le
    · rw [Icc_eq_empty_of_lt hdc]
      exact contDiffOn_empty
    · have hcd01 : Icc c d ⊆ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hcd
      have hLsub : Icc (L c) (L d) ⊆ uIcc a b := by
        rw [uIcc_of_le hab.le]
        intro t ht
        have hc01 : c ∈ Icc (0 : ℝ) 1 := hcd01 ⟨le_rfl, hcd_le⟩
        have hd01 : d ∈ Icc (0 : ℝ) 1 := hcd01 ⟨hcd_le, le_rfl⟩
        exact ⟨le_trans (by nlinarith [hc01.1]) ht.1, le_trans ht.2 (by nlinarith [hd01.2])⟩
      have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (L c) (L d)) := by
        rw [Set.disjoint_left] at hdisj ⊢
        intro t htp htIoo
        refine hdisj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ htp)) ?_
        have hlt1 : c < (t - a) / (b - a) := (lt_div_iff₀ hba).mpr (by linarith [htIoo.1])
        have hlt2 : (t - a) / (b - a) < d := (div_lt_iff₀ hba).mpr (by linarith [htIoo.2])
        exact ⟨hlt1, hlt2⟩
      have hLmaps : Set.MapsTo L (Icc c d) (Icc (L c) (L d)) := fun u hu ↦
        ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have hLC1 : ContDiffOn ℝ 1 L (Icc c d) :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
      exact (hC1 (L c) (L d) hLsub hdisj').comp hLC1 hLmaps

/-- Affine reparametrization of a contour integral from `[a, b]` to `[0, 1]`
(`main.tex:266-267`). -/
theorem contourIntegral_comp_affine (γ : ℝ → ℂ) (f : ℂ → ℂ) (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, deriv (fun u ↦ γ (a + (b - a) * u)) u • f (γ (a + (b - a) * u))) =
      ∫ t in a..b, deriv γ t • f (γ t) := by
  have hderiv : ∀ u : ℝ, deriv (fun u ↦ γ (a + (b - a) * u)) u • f (γ (a + (b - a) * u)) =
      (b - a) • (deriv γ (a + (b - a) * u) • f (γ (a + (b - a) * u))) := by
    intro u
    have hd : deriv (fun u ↦ γ (a + (b - a) * u)) u = (b - a) • deriv γ (a + (b - a) * u) := by
      have h1 : deriv (fun u ↦ (fun s ↦ γ (a + s)) ((b - a) * u)) u =
          (b - a) • deriv (fun s ↦ γ (a + s)) ((b - a) * u) :=
        deriv_comp_mul_left (b - a) (fun s ↦ γ (a + s)) u
      simpa only [deriv_comp_const_add] using h1
    rw [hd, smul_assoc]
  simp_rw [hderiv]
  rw [intervalIntegral.integral_smul]
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
    intervalIntegral.smul_integral_comp_add_mul
      (f := fun t ↦ deriv γ t • f (γ t)) (b - a) a (a := 0) (b := 1)

/-- Interval integrability of the contour integrand along the affine reparametrization of a
piecewise-`C¹` path from `[a, b]` (`a < b`) to `[0, 1]`. -/
theorem intervalIntegrable_contour_comp_affine {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hab : a < b)
    (hf : ContinuousOn f (γ '' Set.Icc a b)) :
    IntervalIntegrable (fun u : ℝ ↦
      deriv (fun u ↦ γ (a + (b - a) * u)) u • f (γ (a + (b - a) * u)))
      MeasureTheory.volume 0 1 := by
  refine (isPiecewiseC1On_comp_affine hγ hab).intervalIntegrable_deriv_smul_comp ?_
  refine hf.mono ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [uIcc_of_le zero_le_one] at hu
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨a + (b - a) * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩

end AffineReparametrization

end

end Papers.arxiv_2410_11058
