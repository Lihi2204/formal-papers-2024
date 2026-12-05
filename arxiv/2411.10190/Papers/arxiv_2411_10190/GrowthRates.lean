module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Burkart, Alastair N. Fletcher, Daniel
   A. Nicks, "Interpolating quasiregular power mappings", arXiv:2411.10190,
   https://arxiv.org/abs/2411.10190, DOI: https://doi.org/10.1090/tran/9529. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10190.Interpolation
public import Papers.arxiv_2411_10190.Parameters

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Quasiregular Mappings with Prescribed Fast and Slow Growth Rates

Formalizes Section 5 of *Interpolating quasiregular power mappings* by Jack Burkart, Alastair N.
Fletcher, and Daniel A. Nicks (`arXiv:2411.10190`), constructing spatial quasiregular mappings by
alternating rescaled interpolation rings $A(R_n, S_n)$ with scaled Zorich power-map rings
$A(S_n, R_{n+1})$ controlled by multiplier parameters $(\lambda_n)_{n \ge 1}$ with
$\lambda_n \ge 1$.

## Main declarations

- **Piecewise growth map and shell formulas**:
  `growthMap`, `growthMap_zero`, `strictMono_growthR_succ`, `growthMap_eq_on_ball`,
  `growthMap_on_sphere_R`, `growthMap_eq_on_interp`, `growthMap_eq_on_power`,
  `growthMap_on_sphere_S`, `norm_growthMap_on_sphere_R`, `norm_growthMap_on_sphere_S`.
- **Lipschitz gluing, global quasiregularity, and the $\lambda_n \equiv 1$ ball map**:
  `lipschitzOnWith_growthMap_closedBall`, `continuousOn_growthMap_closedBall`,
  `isQuasiregularOn_growthMap_ball`, `isQuasiregularOn_growthMap`, `isQuasiregular_growthMap`,
  `continuous_growthMap`, `growthR_const_one_eq`, `tendsto_growthR_const_one`,
  `isQuasiregularOn_growthMap_const_one`, `isQuasiregular_growthMap_const_one`,
  `growthMap_const_one_sphere`, `norm_growthMap_const_one_sphere`.
- **Maximum modulus and closed-form sphere growth**:
  `maxModulus`, `maxModulus_def`, `exists_mem_sphere_norm_eq_maxModulus`, `norm_le_maxModulus`,
  `maxModulus_nonneg`, `maxModulus_eq_of_const_on_sphere`, `maxModulus_growthMap_R`,
  `maxModulus_growthMap_S`, `log_log_maxModulus_growthMap_R_div_log_growthR`.
- **Arbitrarily fast and arbitrarily slow growth theorems**:
  `thm_fast_growth`, `exists_quasiregular_fast_growth`, `thm_slow_growth`,
  `exists_quasiregular_slow_growth`.

## Source correspondence

Formalizes Section 5 (`\label{sec5}`, lines 759–838) of
`BFN_interp.tex`:
- Piecewise construction of $f$ from $(\lambda_n)$ with $\lambda_n \ge 1$ (lines 764–775):
  `growthMap`, `growthMap_eq_on_ball`, `growthMap_eq_on_interp`, `growthMap_eq_on_power`,
  `growthMap_on_sphere_R`, `growthMap_on_sphere_S`.
- Maximum modulus $M(r, f) = \max_{\lVert x \rVert = r} \lVert f(x) \rVert$ (line 777):
  `maxModulus`, `exists_mem_sphere_norm_eq_maxModulus`, `maxModulus_eq_of_const_on_sphere`.
- Lemma (`\label{lem:formulas}`, lines 779–790) and divergence condition
  `\eqref{eq:prod-lambda_j}` (lines 792–795): `maxModulus_growthMap_R`,
  `maxModulus_growthMap_S`, `isQuasiregularOn_growthMap`, `isQuasiregular_growthMap`
  (with `growthR_eq_formula` and `growthS_eq_formula` in `Parameters.lean`).
- Main growth theorem (`\eqref{eq:biggrowth}`, `\eqref{eq:slowgrowth}`, lines 798–833):
  `log_log_maxModulus_growthMap_R_div_log_growthR`, `thm_fast_growth`,
  `exists_quasiregular_fast_growth`, `thm_slow_growth`, `exists_quasiregular_slow_growth`.
- Closing remark for $\lambda_n = 1$ on $B(0, e^{1/2})$ (lines 835–837):
  `growthR_const_one_eq`, `tendsto_growthR_const_one`, `isQuasiregularOn_growthMap_const_one`,
  `isQuasiregular_growthMap_const_one`, `growthMap_const_one_sphere`,
  `norm_growthMap_const_one_sphere`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10190

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Piecewise construction of `growthMap` and shell evaluation formulas -/

section GrowthMapConstruction

/-- Piecewise quasiregular mapping constructed from a hemisphere base map `h` and multiplier
sequence `lam : ℕ → ℝ`: equal to $p_3$ on $\overline{B(0, R_1)}$, to the generalized interpolation
$F_{R_{n+1}, d_{n+1}, C_n}$ on each ring $A(R_{n+1}, S_{n+1})$, and to the scaled power mapping
$C_{n+1} \cdot p_{d_{n+2}}$ on each ring $A(S_{n+1}, R_{n+2})$ (defaulting to $0$ outside the
union of the shells when $R_n$ is bounded). -/
noncomputable def growthMap (h : ZorichBaseMap) (lam : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := by
  classical
  exact
    if ‖x‖ ≤ growthR lam 1 then
      zorichPowerMap h (hollowDeg 1) x
    else if hcov : ∃ n : ℕ, ‖x‖ ≤ growthR lam (n + 2) then
      let n := Nat.find hcov
      if ‖x‖ ≤ growthS lam (n + 1) then
        interpMapGen h (growthR lam (n + 1)) (hollowDeg (n + 1)) (growthC lam n) x
      else
        growthC lam (n + 1) • zorichPowerMap h (hollowDeg (n + 2)) x
    else 0

/-- Strict monotonicity of the shell radii $n \mapsto R_{n+1}$ whenever $\lambda_j \ge 1$ for all
$j \ge 1$. -/
theorem strictMono_growthR_succ {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) :
    StrictMono (fun n ↦ growthR lam (n + 1)) :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (growthR_lt_growthS hlam (n + 1))
      (growthS_le_growthR_succ hlam (Nat.le_add_left 1 n))

/-- Evaluation of `growthMap` on the closed inner ball $\overline{B(0, R_1)}$. -/
theorem growthMap_eq_on_ball (h : ZorichBaseMap) (lam : ℕ → ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ≤ growthR lam 1) :
    growthMap h lam x = zorichPowerMap h 3 x := by
  classical
  unfold growthMap
  rw [ite_eq_left hx, hollowDeg_one]

/-- At the origin, `growthMap h lam` evaluates to $0$. -/
@[simp] theorem growthMap_zero (h : ZorichBaseMap) (lam : ℕ → ℝ) : growthMap h lam 0 = 0 := by
  rw [growthMap_eq_on_ball h lam (by simp), zorichPowerMap_zero]

private lemma growthMap_of_gt_le (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} {x : E3}
    (hlo : growthR lam (n + 1) < ‖x‖) (hhi : ‖x‖ ≤ growthR lam (n + 2)) :
    growthMap h lam x =
      if ‖x‖ ≤ growthS lam (n + 1) then
        interpMapGen h (growthR lam (n + 1)) (hollowDeg (n + 1)) (growthC lam n) x
      else
        growthC lam (n + 1) • zorichPowerMap h (hollowDeg (n + 2)) x := by
  classical
  have hnot1 : ¬ ‖x‖ ≤ growthR lam 1 :=
    not_le.mpr (lt_of_le_of_lt ((strictMono_growthR_succ hlam).monotone (Nat.zero_le n)) hlo)
  have hcov : ∃ k : ℕ, ‖x‖ ≤ growthR lam (k + 2) := ⟨n, hhi⟩
  have hfind : Nat.find hcov = n := by
    refine le_antisymm (Nat.find_min' hcov hhi) ?_
    by_contra hlt
    have hm_le : Nat.find hcov + 1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge hlt)
    have hR_le : growthR lam (Nat.find hcov + 2) ≤ growthR lam (n + 1) :=
      (strictMono_growthR_succ hlam).monotone hm_le
    exact absurd (Nat.find_spec hcov) (not_le.mpr (lt_of_le_of_lt hR_le hlo))
  unfold growthMap
  rw [ite_eq_right hnot1, dite_eq_left hcov]
  dsimp only
  rw [hfind]

private lemma interpMapGen_at_growthS (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} {x : E3} (hx : ‖x‖ = growthS lam (n + 1)) :
    interpMapGen h (growthR lam (n + 1)) (hollowDeg (n + 1)) (growthC lam n) x =
      growthC lam (n + 1) • zorichPowerMap h (hollowDeg (n + 2)) x := by
  have hx' : ‖x‖ = growthR lam (n + 1) * Real.exp (1 / (hollowDeg (n + 1) : ℝ)) := by
    rw [hx, growthS_def, mul_comm]
  rw [interpMapGen_outer h (odd_hollowDeg (n + 1)) (growthR_pos hlam (n + 1)) hx',
    interpCoeffNext_def, ← growthC_succ, ← hollowDeg_succ]

/-- On each sphere $\{\lVert x \rVert = R_{n+1}\}$, `growthMap h lam` coincides with the scaled
power mapping $C_n \cdot p_{d_{n+1}}$. -/
theorem growthMap_on_sphere_R (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = growthR lam (n + 1)) :
    growthMap h lam x = growthC lam n • zorichPowerMap h (hollowDeg (n + 1)) x := by
  rcases n with _ | m
  · rw [growthMap_eq_on_ball h lam hx.le, growthC_zero, hollowDeg_one, one_smul]
  · have hlo : growthR lam (m + 1) < ‖x‖ := by
      rw [hx]
      exact strictMono_growthR_succ hlam (Nat.lt_succ_self m)
    rw [growthMap_of_gt_le h hlam hlo hx.le]
    split_ifs with hS
    · have hxS : ‖x‖ = growthS lam (m + 1) :=
        le_antisymm hS (hx ▸ growthS_le_growthR_succ hlam (Nat.le_add_left 1 m))
      exact interpMapGen_at_growthS h hlam hxS
    · rfl

/-- On each closed interpolation ring $A(R_{n+1}, S_{n+1})$, `growthMap h lam` equals the rescaled
interpolation map $F_{R_{n+1}, d_{n+1}, C_n}$. -/
theorem growthMap_eq_on_interp (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ roundRing (growthR lam (n + 1)) (growthS lam (n + 1))) :
    growthMap h lam x =
      interpMapGen h (growthR lam (n + 1)) (hollowDeg (n + 1)) (growthC lam n) x := by
  rcases hx.1.eq_or_lt with hEq | hLt
  · rw [growthMap_on_sphere_R h hlam hEq.symm,
      interpMapGen_inner h (odd_hollowDeg (n + 1)) (growthR_pos hlam (n + 1)) hEq.symm]
  · have hhi : ‖x‖ ≤ growthR lam (n + 2) :=
      hx.2.trans (growthS_le_growthR_succ hlam (Nat.le_add_left 1 n))
    rw [growthMap_of_gt_le h hlam hLt hhi, ite_eq_left hx.2]

/-- On each closed power-map ring $A(S_{n+1}, R_{n+2})$, `growthMap h lam` equals the scaled
power mapping $C_{n+1} \cdot p_{d_{n+2}}$. -/
theorem growthMap_eq_on_power (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ roundRing (growthS lam (n + 1)) (growthR lam (n + 2))) :
    growthMap h lam x = growthC lam (n + 1) • zorichPowerMap h (hollowDeg (n + 2)) x := by
  have hlo : growthR lam (n + 1) < ‖x‖ := (growthR_lt_growthS hlam (n + 1)).trans_le hx.1
  rw [growthMap_of_gt_le h hlam hlo hx.2]
  split_ifs with hS
  · exact interpMapGen_at_growthS h hlam (le_antisymm hS hx.1)
  · rfl

/-- On each sphere $\{\lVert x \rVert = S_{n+1}\}$, `growthMap h lam` coincides with the scaled
power mapping $C_{n+1} \cdot p_{d_{n+2}}$. -/
theorem growthMap_on_sphere_S (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = growthS lam (n + 1)) :
    growthMap h lam x = growthC lam (n + 1) • zorichPowerMap h (hollowDeg (n + 2)) x :=
  growthMap_eq_on_power h hlam
    ⟨hx.ge, hx.le.trans (growthS_le_growthR_succ hlam (Nat.le_add_left 1 n))⟩

/-- Constant Euclidean norm $\lVert f(x) \rVert = (\prod_{j=1}^n \lambda_j^{d_{j+1}}) e^{3n}$ on
the sphere $\{\lVert x \rVert = R_{n+1}\}$. -/
theorem norm_growthMap_on_sphere_R (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = growthR lam (n + 1)) :
    ‖growthMap h lam x‖ = growthModR lam n := by
  rw [growthMap_on_sphere_R h hlam hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (growthC_pos hlam n), norm_zorichPowerMap h (odd_hollowDeg (n + 1)), hx,
    growthC_mul_R_pow hlam n]

/-- Constant Euclidean norm $\lVert f(x) \rVert = (\prod_{j=1}^n \lambda_j^{d_{j+1}}) e^{3(n+1)}$
on the sphere $\{\lVert x \rVert = S_{n+1}\}$. -/
theorem norm_growthMap_on_sphere_S (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = growthS lam (n + 1)) :
    ‖growthMap h lam x‖ = growthModS lam n := by
  rw [growthMap_on_sphere_S h hlam hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (growthC_pos hlam (n + 1)), norm_zorichPowerMap h (odd_hollowDeg (n + 2)), hx,
    growthC_mul_S_pow hlam n]

end GrowthMapConstruction

/-! ### Lipschitz gluing, global quasiregularity, and the $\lambda_n \equiv 1$ ball map -/

section RegularityAndQuasiregularity

private lemma lipschitzOnWith_congr_set {f g : E3 → E3} {S : Set E3} {K : ℝ≥0}
    (hg : LipschitzOnWith K g S) (heq : EqOn f g S) : LipschitzOnWith K f S :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
    rw [heq hx, heq hy]; exact hg.dist_le_mul x hx y hy

private lemma lipschitzOnWith_closedBall_of_roundRing {f : E3 → E3} {r s : ℝ} {K₁ K₂ : ℝ≥0}
    (hrs : r ≤ s) (h₁ : LipschitzOnWith K₁ f (closedBall 0 r))
    (h₂ : LipschitzOnWith K₂ f (roundRing r s)) :
    LipschitzOnWith (max K₁ K₂) f (closedBall 0 s) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hcross : ∀ x y : E3, ‖x‖ ≤ r → r ≤ ‖y‖ → ‖y‖ ≤ s →
      dist (f x) (f y) ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) * dist x y := by
    intro x y hx hyr hys
    let φ : ℝ → ℝ := fun t ↦ ‖(1 - t) • x + t • y‖
    have hφ_cont : Continuous φ := by fun_prop
    have hφ0 : φ 0 = ‖x‖ := by simp [φ]
    have hφ1 : φ 1 = ‖y‖ := by simp [φ]
    have hr_mem : r ∈ Icc (φ 0) (φ 1) := by rw [hφ0, hφ1]; exact ⟨hx, hyr⟩
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hr_mem
    let z : E3 := (1 - t) • x + t • y
    have hzn : ‖z‖ = r := hφt
    have hz_ball : z ∈ closedBall (0 : E3) r := mem_closedBall_zero_iff.mpr hzn.le
    have hz_ring : z ∈ roundRing r s := ⟨hzn.ge, hzn.le.trans hrs⟩
    have hdxz : dist x z = t * dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show x - z = t • (x - y) by simp only [z, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hdzy : dist z y = (1 - t) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show z - y = (1 - t) • (x - y) by simp only [z, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    calc dist (f x) (f y)
        ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
      _ ≤ (K₁ : ℝ) * dist x z + (K₂ : ℝ) * dist z y :=
          add_le_add (h₁.dist_le_mul x (mem_closedBall_zero_iff.mpr hx) z hz_ball)
            (h₂.dist_le_mul z hz_ring y ⟨hyr, hys⟩)
      _ ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) * dist x z + ((max K₁ K₂ : ℝ≥0) : ℝ) * dist z y :=
          add_le_add
            (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
            (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)
      _ = ((max K₁ K₂ : ℝ≥0) : ℝ) * dist x y := by rw [hdxz, hdzy]; ring
  intro x hx y hy
  rw [mem_closedBall_zero_iff] at hx hy
  rcases le_total ‖x‖ r with hxr | hrx <;> rcases le_total ‖y‖ r with hyr | hry
  · exact (h₁.dist_le_mul x (mem_closedBall_zero_iff.mpr hxr)
        y (mem_closedBall_zero_iff.mpr hyr)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
  · exact hcross x y hxr hry hy
  · rw [dist_comm, dist_comm x y]
    exact hcross y x hyr hrx hx
  · exact (h₂.dist_le_mul x ⟨hrx, hx⟩ y ⟨hry, hy⟩).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)

/-- On every closed ball $\overline{B(0, R_{N+1})}$, `growthMap h lam` is globally Lipschitz
whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem lipschitzOnWith_growthMap_closedBall (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) (N : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (growthMap h lam) (closedBall 0 (growthR lam (N + 1))) := by
  induction N with
  | zero =>
    obtain ⟨K, hK⟩ := lipschitzOnWith_zorichPowerMap_closedBall h (by decide : Odd 3)
      (growthR_pos hlam 1).le
    exact ⟨K, lipschitzOnWith_congr_set hK fun x hx ↦
      growthMap_eq_on_ball h lam (mem_closedBall_zero_iff.mp hx)⟩
  | succ N ih =>
    obtain ⟨K₀, hK₀⟩ := ih
    obtain ⟨K₁, hK₁⟩ := lipschitzOnWith_interpMapGen h (odd_hollowDeg (N + 1))
      (growthR_pos hlam (N + 1)) (growthC_pos hlam N)
    have hring_eq : roundRing (growthR lam (N + 1))
        (growthR lam (N + 1) * Real.exp (1 / (hollowDeg (N + 1) : ℝ))) =
        roundRing (growthR lam (N + 1)) (growthS lam (N + 1)) := by
      rw [growthS_def, mul_comm]
    rw [hring_eq] at hK₁
    have hlip_interp : LipschitzOnWith K₁ (growthMap h lam)
        (roundRing (growthR lam (N + 1)) (growthS lam (N + 1))) :=
      lipschitzOnWith_congr_set hK₁ fun x hx ↦ growthMap_eq_on_interp h hlam hx
    have hlip_S := lipschitzOnWith_closedBall_of_roundRing
      (growthR_lt_growthS hlam (N + 1)).le hK₀ hlip_interp
    obtain ⟨KP, hKP⟩ := lipschitzOnWith_zorichPowerMap_closedBall h (odd_hollowDeg (N + 2))
      (growthR_pos hlam (N + 2)).le
    have hC_pos := growthC_pos hlam (N + 1)
    let K₂ : ℝ≥0 := ⟨growthC lam (N + 1), hC_pos.le⟩ * KP
    have hK₂_coe : (K₂ : ℝ) = growthC lam (N + 1) * (KP : ℝ) := rfl
    have hlip_pow : LipschitzOnWith K₂ (growthMap h lam)
        (roundRing (growthS lam (N + 1)) (growthR lam (N + 2))) := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
      rw [growthMap_eq_on_power h hlam hx, growthMap_eq_on_power h hlam hy, dist_smul₀,
        Real.norm_eq_abs, abs_of_pos hC_pos]
      have hd := hKP.dist_le_mul x (mem_closedBall_zero_iff.mpr hx.2)
        y (mem_closedBall_zero_iff.mpr hy.2)
      exact (mul_le_mul_of_nonneg_left hd hC_pos.le).trans_eq (by rw [hK₂_coe]; ring)
    exact ⟨_, lipschitzOnWith_closedBall_of_roundRing
      (growthS_le_growthR_succ hlam (Nat.le_add_left 1 N)) hlip_S hlip_pow⟩

/-- Continuity of `growthMap h lam` on every closed ball $\overline{B(0, R_{N+1})}$ whenever
$\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem continuousOn_growthMap_closedBall (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) (N : ℕ) :
    ContinuousOn (growthMap h lam) (closedBall 0 (growthR lam (N + 1))) :=
  (lipschitzOnWith_growthMap_closedBall h hlam N).choose_spec.continuousOn

private lemma isKQuasiregularOn_ball_of_roundRing {K : ℝ} {f : E3 → E3} {r s : ℝ} {L : ℝ≥0}
    (hK : 1 ≤ K) (hr : 0 < r) (hrs : r ≤ s)
    (hf₁ : IsKQuasiregularOn K f (ball 0 r))
    (hf₂ : IsKQuasiregularOn K f (interior (roundRing r s)))
    (hlip : LipschitzOnWith L f (closedBall 0 s)) :
    IsKQuasiregularOn K f (ball 0 s) := by
  have hlip_s : LocallyLipschitzOn (ball 0 s) f := fun _ hx ↦
    ⟨L, ball 0 s, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx),
      hlip.mono ball_subset_closedBall⟩
  let DistOk (x : E3) : Prop :=
    ‖fderiv ℝ f x‖ ^ 3 ≤ K * (fderiv ℝ f x).toLinearMap.det ∧
      (fderiv ℝ f x).toLinearMap.det ≤ K * (fderiv ℝ f x).minNorm ^ 3
  have hbad_null : ∀ {V : Set E3}, V ⊆ ball 0 s → IsKQuasiregularOn K f V →
      (volume : Measure E3) {x | x ∈ V ∧ ¬ DistOk x} = 0 := by
    intro V hVs hfV
    rcases hfV with ⟨_, _, hV, _, D, hD, _, hout, hin⟩
    have hlip_V : LocallyLipschitzOn V f := hlip_s.mono hVs
    have hae := (ae_restrict_iff' hV.measurableSet).mp
      (hD.ae_eq (hlip_V.hasWeakFDerivOn_fderiv (Ω := ⟨V, hV⟩)))
    rw [ae_restrict_iff' hV.measurableSet] at hout hin
    have hall : ∀ᵐ x ∂(volume : Measure E3), x ∈ V → DistOk x := by
      filter_upwards [hout, hin, hae] with x ho hi heq hx
      exact ⟨by simpa [heq hx] using ho hx, by simpa [heq hx] using hi hx⟩
    simpa [Classical.not_imp] using ae_iff.mp hall
  have hsub₁ : ball (0 : E3) r ⊆ ball 0 s := ball_subset_ball hrs
  have hsub₂ : interior (roundRing r s) ⊆ ball 0 s := by
    intro x hx; rw [interior_roundRing hr] at hx; exact mem_ball_zero_iff.mpr hx.2
  have : Nontrivial E3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hsphere_null : (volume : Measure E3) (sphere 0 r) = 0 := Measure.addHaar_sphere volume 0 r
  have hcov_null : (volume : Measure E3) {x | x ∈ ball 0 s ∧ ¬ DistOk x} = 0 := by
    refine measure_mono_null
      (t := {x | x ∈ ball 0 r ∧ ¬ DistOk x} ∪
        {x | x ∈ interior (roundRing r s) ∧ ¬ DistOk x} ∪ sphere 0 r)
      (fun x ⟨hx, hnot⟩ ↦ ?_)
      (measure_union_null (measure_union_null (hbad_null hsub₁ hf₁) (hbad_null hsub₂ hf₂))
        hsphere_null)
    rw [mem_ball_zero_iff] at hx
    rcases lt_trichotomy ‖x‖ r with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨mem_ball_zero_iff.mpr hlt, hnot⟩)
    · exact Or.inr (mem_sphere_zero_iff_norm.mpr heq)
    · exact Or.inl (Or.inr ⟨by rw [interior_roundRing hr]; exact ⟨hgt, hx⟩, hnot⟩)
  have hae_s : ∀ᵐ x ∂(volume.restrict (ball 0 s)), DistOk x := by
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    exact ae_iff.mpr (by simpa [Classical.not_imp] using hcov_null)
  exact isQuasiregularOn_of_locallyLipschitzOn hK hK isOpen_ball hlip_s
    (hae_s.mono fun _ h ↦ h.1) (hae_s.mono fun _ h ↦ h.2)

private lemma zorichPowerDilatation_le_interpDilatation (h : ZorichBaseMap) :
    zorichPowerDilatation h ≤ interpDilatation h := by
  have h1 : 1 ≤ zorichPowerDilatation h :=
    zorichPowerDilatation_def h ▸ one_le_pow₀ (isQuasiregularOn_zorichMap h).one_le_outer
  rw [interpDilatation_def]; linarith

/-- Uniform analytic quasiregularity of `growthMap h lam` on each open ball $B(0, R_{N+1})$ with
dilatation bound `interpDilatation h` independent of $N$ and $\lambda$. -/
theorem isQuasiregularOn_growthMap_ball (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) (N : ℕ) :
    IsKQuasiregularOn (interpDilatation h) (growthMap h lam)
      (ball 0 (growthR lam (N + 1))) := by
  have hK := one_le_interpDilatation h
  have hK_le := zorichPowerDilatation_le_interpDilatation h
  induction N with
  | zero =>
    have hqr_pow : IsKQuasiregularOn (interpDilatation h) (zorichPowerMap h 3)
        (ball 0 (growthR lam 1)) :=
      ((isQuasiregularOn_zorichPowerMap h (by decide : Odd 3)).mono_dilatation hK_le hK_le
        ).mono_open isOpen_ball (subset_univ _)
    exact hqr_pow.congr fun x hx ↦
      (growthMap_eq_on_ball h lam (mem_ball_zero_iff.mp hx).le).symm
  | succ N ih =>
    obtain ⟨L_S, hL_S⟩ := lipschitzOnWith_growthMap_closedBall h hlam (N + 1)
    have hring_eq : roundRing (growthR lam (N + 1))
        (growthR lam (N + 1) * Real.exp (1 / (hollowDeg (N + 1) : ℝ))) =
        roundRing (growthR lam (N + 1)) (growthS lam (N + 1)) := by
      rw [growthS_def, mul_comm]
    have hqr_gen := isQuasiregularOn_interpMapGen h (odd_hollowDeg (N + 1))
      (growthR_pos hlam (N + 1)) (growthC_pos hlam N)
    rw [hring_eq] at hqr_gen
    have hqr_interp : IsKQuasiregularOn (interpDilatation h) (growthMap h lam)
        (interior (roundRing (growthR lam (N + 1)) (growthS lam (N + 1)))) :=
      hqr_gen.congr fun x hx ↦ (growthMap_eq_on_interp h hlam (interior_subset hx)).symm
    have hS_le_R := growthS_le_growthR_succ hlam (Nat.le_add_left 1 N)
    have hqr_ball_S : IsKQuasiregularOn (interpDilatation h) (growthMap h lam)
        (ball 0 (growthS lam (N + 1))) :=
      isKQuasiregularOn_ball_of_roundRing hK (growthR_pos hlam (N + 1))
        (growthR_lt_growthS hlam (N + 1)).le ih hqr_interp
        (hL_S.mono (closedBall_subset_closedBall hS_le_R))
    have hqr_pow : IsKQuasiregularOn (interpDilatation h) (growthMap h lam)
        (interior (roundRing (growthS lam (N + 1)) (growthR lam (N + 2)))) :=
      ((((isQuasiregularOn_zorichPowerMap h (odd_hollowDeg (N + 2))).comp_smul_left
        (growthC_pos hlam (N + 1))).mono_dilatation hK_le hK_le).mono_open isOpen_interior
        (subset_univ _)).congr
        fun x hx ↦ (growthMap_eq_on_power h hlam (interior_subset hx)).symm
    exact isKQuasiregularOn_ball_of_roundRing hK (growthS_pos hlam (N + 1)) hS_le_R
      hqr_ball_S hqr_pow hL_S

/-- Global `interpDilatation h`-quasiregularity of `growthMap h lam` on $\mathbb{R}^3$ whenever
$\lambda_j \ge 1$ for all $j \ge 1$ and $\prod_{j=1}^n \lambda_j \to \infty$. -/
theorem isQuasiregularOn_growthMap (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j)
    (hprod : Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop) :
    IsKQuasiregularOn (interpDilatation h) (growthMap h lam) univ := by
  have hcov : (⋃ N : ℕ, ball (0 : E3) (growthR lam (N + 1))) = univ := by
    refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
    have htend : Tendsto (fun N ↦ growthR lam (N + 1)) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_growthR_of_tendsto_prod hlam hprod)
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp htend) (‖x‖ + 1)
    exact mem_iUnion.mpr ⟨N, mem_ball_zero_iff.mpr (by linarith [hN N le_rfl])⟩
  rw [← hcov]
  exact isQuasiregularOn_of_isOpen_iUnion (one_le_interpDilatation h) (one_le_interpDilatation h)
    fun N ↦ isQuasiregularOn_growthMap_ball h hlam N

/-- Global quasiregularity of `growthMap h lam` on $\mathbb{R}^3$ whenever $\lambda_j \ge 1$ for
all $j \ge 1$ and $\prod_{j=1}^n \lambda_j \to \infty$. -/
theorem isQuasiregular_growthMap (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j)
    (hprod : Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop) :
    IsQuasiregular (growthMap h lam) univ :=
  ⟨interpDilatation h, isQuasiregularOn_growthMap h hlam hprod⟩

/-- Global continuity of `growthMap h lam` on $\mathbb{R}^3$ whenever $\lambda_j \ge 1$ for all
$j \ge 1$ and $\prod_{j=1}^n \lambda_j \to \infty$. -/
theorem continuous_growthMap (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j)
    (hprod : Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop) :
    Continuous (growthMap h lam) :=
  continuousOn_univ.mp (isQuasiregularOn_growthMap h hlam hprod).continuousOn

/-- Closed-form radius $R_{n+1} = \exp(\frac{1}{2}(1 - 3^{-n}))$ when $\lambda_n = 1$ for all
$n$. -/
theorem growthR_const_one_eq (n : ℕ) :
    growthR (fun _ ↦ 1) (n + 1) = Real.exp ((1 - (3 : ℝ)⁻¹ ^ n) / 2) := by
  rw [growthR_eq_formula]
  simp only [Finset.prod_const_one, one_mul]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, hollowDeg_def]
    push_cast
    rw [pow_succ, mul_inv, ← inv_pow]
    ring

/-- Convergence $R_{n+1} \to e^{1/2}$ as $n \to \infty$ when $\lambda_n = 1$ for all $n$. -/
theorem tendsto_growthR_const_one :
    Tendsto (fun n ↦ growthR (fun _ ↦ 1) (n + 1)) atTop (𝓝 (Real.exp (1 / 2))) := by
  simp_rw [growthR_const_one_eq]
  have hpow : Tendsto (fun n : ℕ ↦ (3 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hexp : Tendsto (fun n : ℕ ↦ (1 - (3 : ℝ)⁻¹ ^ n) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub hpow).div_const 2
  rw [sub_zero] at hexp
  exact (Real.continuous_exp.tendsto (1 / 2)).comp hexp

/-- For the constant multiplier sequence $\lambda_n = 1$, `growthMap h (fun _ ↦ 1)` is
`interpDilatation h`-quasiregular on the open ball $B(0, e^{1/2})$. -/
theorem isQuasiregularOn_growthMap_const_one (h : ZorichBaseMap) :
    IsKQuasiregularOn (interpDilatation h) (growthMap h (fun _ ↦ 1))
      (ball 0 (Real.exp (1 / 2))) := by
  have hlam1 : ∀ j ≥ 1, (1 : ℝ) ≤ (fun _ ↦ 1) j := fun _ _ ↦ le_rfl
  have hcov : (⋃ N : ℕ, ball (0 : E3) (growthR (fun _ ↦ 1) (N + 1))) =
      ball 0 (Real.exp (1 / 2)) := by
    refine Subset.antisymm (iUnion_subset fun N ↦ ball_subset_ball ?_) fun x hx ↦ ?_
    · rw [growthR_const_one_eq]
      exact Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) < (3 : ℝ)⁻¹ ^ N by positivity])
    · rw [mem_ball_zero_iff] at hx
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (tendsto_growthR_const_one.eventually (Ioi_mem_nhds hx))
      exact mem_iUnion.mpr ⟨N, mem_ball_zero_iff.mpr (hN N le_rfl)⟩
  rw [← hcov]
  exact isQuasiregularOn_of_isOpen_iUnion (one_le_interpDilatation h) (one_le_interpDilatation h)
    fun N ↦ isQuasiregularOn_growthMap_ball h hlam1 N

/-- Quasiregularity of `growthMap h (fun _ ↦ 1)` on $B(0, e^{1/2})$. -/
theorem isQuasiregular_growthMap_const_one (h : ZorichBaseMap) :
    IsQuasiregular (growthMap h (fun _ ↦ 1)) (ball 0 (Real.exp (1 / 2))) :=
  ⟨interpDilatation h, isQuasiregularOn_growthMap_const_one h⟩

/-- On each sphere $\{\lVert x \rVert = \exp(\frac{1}{2}(1 - 3^{-n}))\}$, the $\lambda_n \equiv 1$
ball map coincides with the scaled power map $C_n \cdot p_{d_{n+1}}$. -/
theorem growthMap_const_one_sphere (h : ZorichBaseMap) {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = Real.exp ((1 - (3 : ℝ)⁻¹ ^ n) / 2)) :
    growthMap h (fun _ ↦ 1) x = growthC (fun _ ↦ 1) n • zorichPowerMap h (hollowDeg (n + 1)) x :=
  growthMap_on_sphere_R h (fun _ _ ↦ le_rfl) (hx.trans (growthR_const_one_eq n).symm)

/-- On each sphere $\{\lVert x \rVert = \exp(\frac{1}{2}(1 - 3^{-n}))\}$, the $\lambda_n \equiv 1$
ball map has constant Euclidean norm $\lVert f(x) \rVert = e^{3n}$. -/
theorem norm_growthMap_const_one_sphere (h : ZorichBaseMap) {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = Real.exp ((1 - (3 : ℝ)⁻¹ ^ n) / 2)) :
    ‖growthMap h (fun _ ↦ 1) x‖ = Real.exp (3 * (n : ℝ)) := by
  rw [norm_growthMap_on_sphere_R h (fun _ _ ↦ le_rfl) (hx.trans (growthR_const_one_eq n).symm),
    growthModR_def]
  simp

end RegularityAndQuasiregularity

/-! ### Maximum modulus and closed-form sphere growth -/

section MaxModulusAndFormulas

/-- Maximum modulus $M(r, f) = \sup_{\lVert x \rVert = r} \lVert f(x) \rVert$ of a spatial map
$f : \mathbb{R}^3 \to \mathbb{R}^3$ on the sphere of radius $r$. -/
noncomputable def maxModulus (r : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' sphere 0 r)

/-- Unfolding identity for `maxModulus`. -/
theorem maxModulus_def (r : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    maxModulus r f = sSup ((fun x ↦ ‖f x‖) '' sphere 0 r) := rfl

private lemma sphere_zero_nonempty {r : ℝ} (hr : 0 ≤ r) : (sphere (0 : E3) r).Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, 0, r], mem_sphere_zero_iff_norm.mpr ?_⟩
  have hsq : ‖(WithLp.toLp 2 ![0, 0, r] : E3)‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, r] : E3)]

/-- For $r \ge 0$ and any $f$ continuous on $\{\lVert x \rVert = r\}$, the maximum modulus
`maxModulus r f` is attained at a point of $\{\lVert x \rVert = r\}$ and bounds $\lVert f(x) \rVert$
for all $x$ on that sphere. -/
theorem exists_mem_sphere_norm_eq_maxModulus {r : ℝ} (hr : 0 ≤ r)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (sphere 0 r)) :
    (∃ x ∈ sphere 0 r, ‖f x‖ = maxModulus r f) ∧
      ∀ x ∈ sphere 0 r, ‖f x‖ ≤ maxModulus r f := by
  let S : Set ℝ := (fun x ↦ ‖f x‖) '' sphere 0 r
  have hS_ne : S.Nonempty := (sphere_zero_nonempty hr).image _
  have hS_comp : IsCompact S :=
    (isCompact_sphere (0 : E3) r).image_of_continuousOn (continuous_norm.comp_continuousOn hf)
  refine ⟨?_, fun x hx ↦ le_csSup hS_comp.bddAbove (mem_image_of_mem _ hx)⟩
  obtain ⟨x, hx, hfx⟩ := hS_comp.sSup_mem hS_ne
  exact ⟨x, hx, hfx⟩

/-- Pointwise upper bound $\lVert f(x) \rVert \le M(r, f)$ for $x \in S(0, r)$ when $f$ is
continuous on $S(0, r)$. -/
theorem norm_le_maxModulus {r : ℝ} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (sphere 0 r)) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphere 0 r) :
    ‖f x‖ ≤ maxModulus r f := by
  have hr : 0 ≤ r := by rw [← mem_sphere_zero_iff_norm.mp hx]; exact norm_nonneg x
  exact (exists_mem_sphere_norm_eq_maxModulus hr hf).2 x hx

/-- Nonnegativity of `maxModulus r f` for $r \ge 0$ when $f$ is continuous on $S(0, r)$. -/
theorem maxModulus_nonneg {r : ℝ} (hr : 0 ≤ r)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (sphere 0 r)) : 0 ≤ maxModulus r f := by
  obtain ⟨⟨x, _, hfx⟩, _⟩ := exists_mem_sphere_norm_eq_maxModulus hr hf
  rw [← hfx]; exact norm_nonneg (f x)

/-- If $\lVert f(x) \rVert = M$ for every $x$ with $\lVert x \rVert = r$ ($r \ge 0$), then
`maxModulus r f = M`. -/
theorem maxModulus_eq_of_const_on_sphere {r M : ℝ} (hr : 0 ≤ r)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hconst : ∀ x ∈ sphere 0 r, ‖f x‖ = M) :
    maxModulus r f = M := by
  rw [maxModulus_def]
  have himg : (fun x ↦ ‖f x‖) '' sphere 0 r = {M} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy.symm.trans (hconst x hx), fun hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := sphere_zero_nonempty hr
    exact ⟨x, hx, (hconst x hx).trans hy.symm⟩
  rw [himg, csSup_singleton]

/-- Closed-form maximum modulus on the sphere of radius $R_{n+1}$:
$M(R_{n+1}, f) = (\prod_{j=1}^n \lambda_j^{d_{j+1}}) e^{3n}$ whenever $\lambda_j \ge 1$ for all
$j \ge 1$. -/
theorem maxModulus_growthMap_R (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) :
    maxModulus (growthR lam (n + 1)) (growthMap h lam) =
      (∏ j ∈ Finset.Icc 1 n, lam j ^ hollowDeg (j + 1)) * Real.exp (3 * (n : ℝ)) := by
  rw [← growthModR_def]
  exact maxModulus_eq_of_const_on_sphere (growthR_pos hlam (n + 1)).le fun x hx ↦
    norm_growthMap_on_sphere_R h hlam (mem_sphere_zero_iff_norm.mp hx)

/-- Closed-form maximum modulus on the sphere of radius $S_{n+1}$:
$M(S_{n+1}, f) = (\prod_{j=1}^n \lambda_j^{d_{j+1}}) e^{3(n+1)}$ whenever $\lambda_j \ge 1$ for all
$j \ge 1$. -/
theorem maxModulus_growthMap_S (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) :
    maxModulus (growthS lam (n + 1)) (growthMap h lam) =
      (∏ j ∈ Finset.Icc 1 n, lam j ^ hollowDeg (j + 1)) * Real.exp (3 * ((n + 1 : ℕ) : ℝ)) := by
  rw [← growthModS_def]
  exact maxModulus_eq_of_const_on_sphere (growthS_pos hlam (n + 1)).le fun x hx ↦
    norm_growthMap_on_sphere_S h hlam (mem_sphere_zero_iff_norm.mp hx)

/-- Double-logarithmic ratio identity for `maxModulus (growthR lam (n + 1)) (growthMap h lam)`:
$$\frac{\log\log M(R_{n+1}, f)}{\log R_{n+1}} =
\frac{\log\left(\sum_{j=1}^n 3^{j+1}\log\lambda_j + 3n\right)}
{\sum_{j=1}^n \log\lambda_j + \sum_{j=1}^n 3^{-j}}$$
whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem log_log_maxModulus_growthMap_R_div_log_growthR (h : ZorichBaseMap) {lam : ℕ → ℝ}
    (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) :
    Real.log (Real.log (maxModulus (growthR lam (n + 1)) (growthMap h lam))) /
        Real.log (growthR lam (n + 1)) =
      Real.log ((∑ j ∈ Finset.Icc 1 n, (3 : ℝ) ^ (j + 1) * Real.log (lam j)) + 3 * (n : ℝ)) /
        ((∑ j ∈ Finset.Icc 1 n, Real.log (lam j)) +
          ∑ j ∈ Finset.Icc 1 n, (3 : ℝ) ^ (-(j : ℤ))) := by
  rw [maxModulus_growthMap_R h hlam n, ← growthModR_def, log_log_growthModR_div_log_growthR hlam]

end MaxModulusAndFormulas

/-! ### Arbitrarily fast and arbitrarily slow growth theorems -/

section PrescribedGrowthTheorems

private lemma exp_one_lt_growthModR {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) {m : ℕ}
    (hm : 1 ≤ m) : Real.exp 1 < growthModR lam m := by
  rw [growthModR_def]
  have hprod : 1 ≤ ∏ j ∈ Finset.Icc 1 m, lam j ^ hollowDeg (j + 1) := by
    rw [show (1 : ℝ) = ∏ _j ∈ Finset.Icc 1 m, (1 : ℝ) by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j hj ↦
      one_le_pow₀ (hlam j (Finset.mem_Icc.mp hj).1)
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp : Real.exp 1 < Real.exp (3 * (m : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
  nlinarith [Real.exp_pos (3 * (m : ℝ))]

/-- Arbitrarily fast growth: for any hemisphere base map `h` and any real sequence `η : ℕ → ℝ`,
there exist multipliers `lam : ℕ → ℝ` with $\lambda_n \ge 1$ and $\prod_{j=1}^n \lambda_j \to
\infty$ (so `growthMap h lam` is globally quasiregular on $\mathbb{R}^3$) and radii $r_k \to
\infty$ satisfying $1 < r_k < 2^k$, $e < M(r_k, f)$, and
$\frac{\log\log M(r_k, f)}{\log r_k} \ge \eta_k$ for all $k \ge 1$. -/
theorem thm_fast_growth (h : ZorichBaseMap) (η : ℕ → ℝ) :
    ∃ (lam : ℕ → ℝ) (r : ℕ → ℝ),
      (∀ n ≥ 1, 1 ≤ lam n) ∧
      Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop ∧
      IsQuasiregular (growthMap h lam) univ ∧
      Tendsto r atTop atTop ∧
      (∀ k ≥ 1, 1 < r k ∧ r k < (2 : ℝ) ^ k) ∧
      (∀ k ≥ 1, Real.exp 1 < maxModulus (r k) (growthMap h lam)) ∧
      (∀ k ≥ 1, η k ≤ Real.log (Real.log (maxModulus (r k) (growthMap h lam))) /
        Real.log (r k)) := by
  obtain ⟨lam, idx, hlam, hprod, _, hidx_ge1, hr_tendsto, hr_lt, hfast⟩ :=
    exists_fast_growth_params η
  refine ⟨lam, fun k ↦ growthR lam (idx k + 1), hlam, hprod,
    isQuasiregular_growthMap h hlam hprod, hr_tendsto, ?_, ?_, ?_⟩
  · intro k hk
    have h1lt : growthR lam (0 + 1) < growthR lam (idx k + 1) :=
      strictMono_growthR_succ hlam (hidx_ge1 k hk)
    rw [Nat.zero_add, growthR_one] at h1lt
    exact ⟨h1lt, hr_lt k hk⟩
  · intro k hk
    rw [maxModulus_growthMap_R h hlam (idx k), ← growthModR_def]
    exact exp_one_lt_growthModR hlam (hidx_ge1 k hk)
  · intro k hk
    rw [maxModulus_growthMap_R h hlam (idx k), ← growthModR_def]
    exact hfast k hk

/-- Concrete existence of a globally quasiregular mapping $f : \mathbb{R}^3 \to \mathbb{R}^3$
achieving arbitrarily fast double-logarithmic growth along a sequence $r_k \to \infty$ with
$1 < r_k < 2^k$. -/
theorem exists_quasiregular_fast_growth (η : ℕ → ℝ) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r : ℕ → ℝ),
      IsQuasiregular f univ ∧
      Tendsto r atTop atTop ∧
      (∀ k ≥ 1, 1 < r k ∧ r k < (2 : ℝ) ^ k) ∧
      (∀ k ≥ 1, Real.exp 1 < maxModulus (r k) f) ∧
      (∀ k ≥ 1, η k ≤ Real.log (Real.log (maxModulus (r k) f)) / Real.log (r k)) := by
  obtain ⟨lam, r, _, _, hqr, hr_top, hr_bounds, hM, hfast⟩ :=
    thm_fast_growth stdZorichBaseMap η
  exact ⟨growthMap stdZorichBaseMap lam, r, hqr, hr_top, hr_bounds, hM, hfast⟩

/-- Arbitrarily slow growth: for any hemisphere base map `h` and any sequence `ε : ℕ → ℝ` with
$\varepsilon_k > 0$ for all $k \ge 2$, there exist multipliers `lam : ℕ → ℝ` with
$\lambda_n \ge 1$ and $\prod_{j=1}^n \lambda_j \to \infty$ (so `growthMap h lam` is globally
quasiregular on $\mathbb{R}^3$) such that $1 < R_k$, $e < M(R_k, f)$, and
$\frac{\log\log M(R_k, f)}{\log R_k} \le \varepsilon_k$ for all $k \ge 2$. -/
theorem thm_slow_growth (h : ZorichBaseMap) (ε : ℕ → ℝ) (hε : ∀ k ≥ 2, 0 < ε k) :
    ∃ lam : ℕ → ℝ,
      (∀ n ≥ 1, 1 ≤ lam n) ∧
      Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop ∧
      IsQuasiregular (growthMap h lam) univ ∧
      (∀ k ≥ 2, 1 < growthR lam k ∧ Real.exp 1 < maxModulus (growthR lam k) (growthMap h lam)) ∧
      (∀ k ≥ 2, Real.log (Real.log (maxModulus (growthR lam k) (growthMap h lam))) /
        Real.log (growthR lam k) ≤ ε k) := by
  obtain ⟨lam, hlam, hprod, hslow⟩ := exists_slow_growth_params ε hε
  refine ⟨lam, hlam, hprod, isQuasiregular_growthMap h hlam hprod, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have h1lt : growthR lam (0 + 1) < growthR lam ((m + 1) + 1) :=
      strictMono_growthR_succ hlam hm1
    rw [Nat.zero_add, growthR_one] at h1lt
    have hM : Real.exp 1 < maxModulus (growthR lam (m + 2)) (growthMap h lam) := by
      rw [maxModulus_growthMap_R h hlam (m + 1), ← growthModR_def]
      exact exp_one_lt_growthModR hlam hm1
    exact ⟨h1lt, hM⟩
  · intro k hk
    have hk_eq : k - 1 + 1 = k := by omega
    have hM_eq : maxModulus (growthR lam k) (growthMap h lam) = growthModR lam (k - 1) := by
      conv_lhs => rw [← hk_eq, maxModulus_growthMap_R h hlam (k - 1), ← growthModR_def]
    rw [hM_eq]
    exact hslow k hk

/-- Concrete specialization of `thm_slow_growth` to Rickman's standard hemisphere base map
`stdZorichBaseMap`. -/
theorem exists_quasiregular_slow_growth (ε : ℕ → ℝ) (hε : ∀ k ≥ 2, 0 < ε k) :
    ∃ lam : ℕ → ℝ,
      (∀ n ≥ 1, 1 ≤ lam n) ∧
      Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop ∧
      IsQuasiregular (growthMap stdZorichBaseMap lam) univ ∧
      (∀ k ≥ 2, 1 < growthR lam k ∧
        Real.exp 1 < maxModulus (growthR lam k) (growthMap stdZorichBaseMap lam)) ∧
      (∀ k ≥ 2, Real.log (Real.log (maxModulus (growthR lam k) (growthMap stdZorichBaseMap lam))) /
        Real.log (growthR lam k) ≤ ε k) :=
  thm_slow_growth stdZorichBaseMap ε hε

end PrescribedGrowthTheorems

end Papers.arxiv_2411_10190
