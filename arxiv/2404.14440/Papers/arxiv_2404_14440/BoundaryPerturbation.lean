module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Ahmadi, Grigoriy Blekherman, Pablo
   A. Parrilo, "Convex Ternary Quartics Are SOS-Convex", arXiv:2404.14440,
   https://arxiv.org/abs/2404.14440, DOI: https://doi.org/10.1137/24m1655834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14440.FaceDimension

import PaperLib.Optimization.SumOfSquares.BivariateConvex
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Boundary Perturbation and Zero Extraction for Convex Ternary Quartics

This module formalizes the first two stages of the Reduction Lemma in
Section 3.1 (`\subsection{Reduction}`) of Amir Ali Ahmadi, Grigoriy Blekherman, and Pablo A.
Parrilo, *Convex Ternary Quartics Are SOS-Convex* (`arXiv:2404.14440`,
`ternary_quartics_sosconvex.tex`), inside
`namespace Papers.arxiv_2404_14440`:

1. **Boundary zero reduction to `faceU1`**: starting from any convex non-SOS-convex ternary
   quartic, subtracting a maximal nonnegative multiple of `(X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) ^ 2`
   produces a boundary convex non-SOS-convex quartic whose Hessian form vanishes at a linearly
   independent pair `(u, v) ∈ S² × S²`, which an explicit cross-product linear automorphism moves
   to `u₁ = (e₀, e₁)`.
2. **Global `polyF0` domination and uniform neighborhood boundary pushing**: the nine basis
   monomials `monSub9` in `subspaceU1` complementing `X 2 ^ 4` are dominated globally on `ℝ³ × ℝ³`
   by `2 * hessianForm polyF0`, and pushing any perturbation in a small `9`-dimensional box around
   `pHat` to the boundary of `faceU1` in direction `-X 2 ^ 4` produces a convex non-SOS-convex
   quartic whose Hessian form acquires an additional zero `(c, d) ∈ S² × S²` with `c 2 ≠ 0` and
   `d 2 ≠ 0`.

## Main declarations

* `Papers.arxiv_2404_14440.exists_boundary_zero_of_not_sosConvex`
* `Papers.arxiv_2404_14440.not_smul_of_hessianForm_zero`
* `Papers.arxiv_2404_14440.basisEquivOfSphere`
* `Papers.arxiv_2404_14440.boundary_push_exists_zero`

## Source correspondence

* Section 3.1 (`ternary_quartics_sosconvex.tex`, lines 941–1021):
  boundary-pushing and domination stages of `\label{lem:reduction}`.

## Formalization Notes

* Uses `polyF0` (from `FaceDimension.lean`) rather than the flawed perturbation form on line 906.
  See `README.md#formalization-notes`.
-/

public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2404_14440

/-! ### Part 1: Strictly convex quartic `polyR4` and boundary reduction to `faceU1` -/

section BoundaryReduction

private noncomputable def polyR4 : MvPolynomial (Fin 3) ℝ :=
  (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) ^ 2

private lemma polyR4_isHomogeneous : polyR4.IsHomogeneous 4 := by
  have hsq : ∀ i : Fin 3, (X i ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := fun i ↦ by
    simpa using (isHomogeneous_X ℝ i).pow 2
  simpa [polyR4] using (((hsq 0).add (hsq 1)).add (hsq 2)).pow 2

private noncomputable def polyR4Sub : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
  ⟨polyR4, polyR4_isHomogeneous⟩

private lemma eval_hessianForm_polyR4 (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) (hessianForm polyR4) =
      8 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 +
        4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
  let s : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
  have hs : ∀ i : Fin 3, pderiv i s = C 2 * X i := fun i ↦ by
    fin_cases i <;> simp [s, pderiv_X, map_ofNat]
  have hp1 : ∀ j : Fin 3, pderiv j polyR4 = C 4 * s * X j := fun j ↦ by
    change pderiv j (s ^ 2) = C 4 * s * X j
    rw [pderiv_pow, hs j, show (2 - 1 : ℕ) = 1 by rfl, pow_one, Nat.cast_ofNat]
    simp only [map_ofNat]; ring
  have hp2 : ∀ i j : Fin 3,
      pderiv i (pderiv j polyR4) = C 8 * X i * X j + (if j = i then C 4 * s else 0) := fun i j ↦ by
    rw [hp1 j, pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add, hs i, pderiv_X]
    by_cases hji : j = i
    · subst hji; simp [map_ofNat]; ring
    · simp [hji, map_ofNat]; ring
  have hev_s : eval x s = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by simp [s]
  rw [eval_hessianForm]
  simp only [hp2, map_add, map_mul, eval_C, eval_X, apply_ite, hev_s, Fin.sum_univ_three]
  norm_num; ring

private lemma polyR4_isSOSConvex : IsSOSConvex polyR4 := by
  rw [isSOSConvex_iff_isSumSq_hessianForm]
  have hid : hessianForm polyR4 =
      (C (Real.sqrt 8) * (X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1) +
        X (Sum.inl 2) * X (Sum.inr 2))) ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3, (C 2 * X (Sum.inl i) * X (Sum.inr j)) ^ 2 := by
    refine MvPolynomial.funext fun z ↦ ?_
    let x : Fin 3 → ℝ := z ∘ Sum.inl; let y : Fin 3 → ℝ := z ∘ Sum.inr
    have hz : z = Sum.elim x y := by ext k; rcases k with j | j <;> rfl
    rw [hz, eval_hessianForm_polyR4]
    simp only [map_add, map_pow, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_three]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num; ring
  rw [hid]
  exact (IsSquare.sq _).isSumSq.add (IsSumSq.sum fun _ _ ↦ IsSumSq.sum_sq Finset.univ _)

private lemma polyR4Sub_mem_sosConvexFormCone : polyR4Sub ∈ sosConvexFormCone (Fin 3) 4 := by
  rw [mem_sosConvexFormCone_iff]; exact polyR4_isSOSConvex

/-- The Euclidean unit sphere `S²` in `ℝ³`. -/
def sphere2 : Set (Fin 3 → ℝ) := {u | ∑ i : Fin 3, u i ^ 2 = 1}

/-- Membership characterization for `sphere2`. -/
@[simp]
theorem mem_sphere2_iff (u : Fin 3 → ℝ) : u ∈ sphere2 ↔ ∑ i : Fin 3, u i ^ 2 = 1 :=
  Iff.rfl

/-- The standard basis vector `e₂ = (0, 0, 1)` lies on `sphere2`. -/
theorem e2_mem_sphere2 : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ∈ sphere2 := by
  simp [mem_sphere2_iff, Fin.sum_univ_three]

private lemma isCompact_sphere2 : IsCompact sphere2 := by
  have hsub : sphere2 ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsum : u i ^ 2 ≤ 1 := by
      rw [← hu]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]; nlinarith [sq_abs (u i), abs_nonneg (u i)]
  exact (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) hsub

private lemma sphere2_mem_sum_sq {u : Fin 3 → ℝ} (hu : u ∈ sphere2) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  simpa [sphere2, Fin.sum_univ_three, add_assoc] using hu

private lemma sphere2_ne_zero {u : Fin 3 → ℝ} (hu : u ∈ sphere2) : u ≠ 0 := by
  intro h0; have h1 := sphere2_mem_sum_sq hu; rw [h0] at h1; norm_num at h1

private lemma hessianForm_polyR4_bounds_on_sphere2 {x y : Fin 3 → ℝ}
    (hx : x ∈ sphere2) (hy : y ∈ sphere2) :
    4 ≤ eval (Sum.elim x y) (hessianForm polyR4) ∧
      eval (Sum.elim x y) (hessianForm polyR4) ≤ 12 := by
  have hx1 := sphere2_mem_sum_sq hx; have hy1 := sphere2_mem_sum_sq hy
  rw [eval_hessianForm_polyR4, hx1, hy1]
  have hcs : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤ 1 := by
    have hid : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 +
        (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 +
        (x 1 * y 2 - x 2 * y 1) ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by ring
    rw [hx1, hy1, mul_one] at hid
    linarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  constructor <;> nlinarith [sq_nonneg (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)]

private lemma continuous_eval_hessianForm (p : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ eval (Sum.elim q.1 q.2) (hessianForm p)) :=
  (MvPolynomial.continuous_eval (p := hessianForm p)).comp (continuous_pi fun k ↦ by
    rcases k with i | i
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd)

/-- Subtracting a maximal nonnegative multiple of `(x₀² + x₁² + x₂²)²` from a convex non-SOS-convex
ternary quartic yields a convex non-SOS-convex ternary quartic whose Hessian form vanishes at a pair
`(u, v) ∈ S² × S²`. -/
theorem exists_boundary_zero_of_not_sosConvex
    {p0 : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4}
    (hp0_conv : p0 ∈ convexFormCone (Fin 3) 4)
    (hp0_not : p0 ∉ sosConvexFormCone (Fin 3) 4) :
    ∃ p1 : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4,
      p1 ∈ convexFormCone (Fin 3) 4 ∧ p1 ∉ sosConvexFormCone (Fin 3) 4 ∧
      ∃ u ∈ sphere2, ∃ v ∈ sphere2, eval (Sum.elim u v) (hessianForm p1.1) = 0 := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p0 - t • polyR4Sub ∈ convexFormCone (Fin 3) 4}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hp0_conv⟩
  have he0 : Pi.single 0 (1 : ℝ) ∈ sphere2 := by simp [sphere2, Fin.sum_univ_three]
  have hbdd : BddAbove S := by
    refine ⟨eval (Sum.elim (Pi.single 0 1) (Pi.single 0 1)) (hessianForm p0.1) / 4, ?_⟩
    rintro t ⟨_, ht⟩
    have hge := (convexOn_iff_forall_eval_hessianForm_nonneg _).mp
      ((mem_convexFormCone_iff 4 _).mp ht) (Pi.single 0 1) (Pi.single 0 1)
    have hsub : eval (Sum.elim (Pi.single 0 1) (Pi.single 0 1))
        (hessianForm (p0 - t • polyR4Sub).1) =
        eval (Sum.elim (Pi.single 0 1) (Pi.single 0 1)) (hessianForm p0.1) -
          t * eval (Sum.elim (Pi.single 0 1) (Pi.single 0 1)) (hessianForm polyR4) := by
      simp [polyR4Sub]
    have hlb := (hessianForm_polyR4_bounds_on_sphere2 he0 he0).1
    rw [hsub] at hge
    have h4t : 4 * t ≤ eval (Sum.elim (Pi.single 0 1) (Pi.single 0 1)) (hessianForm p0.1) := by
      nlinarith
    linarith
  let tStar : ℝ := sSup S
  have htStar_nonneg : 0 ≤ tStar := le_csSup hbdd h0S
  let p1 : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 := p0 - tStar • polyR4Sub
  have heval_sub : ∀ (t : ℝ) (u v : Fin 3 → ℝ),
      eval (Sum.elim u v) (hessianForm (p0 - t • polyR4Sub).1) =
        eval (Sum.elim u v) (hessianForm p0.1) - t * eval (Sum.elim u v) (hessianForm polyR4) :=
    fun t u v ↦ by simp [polyR4Sub]
  have hp1_sph : ∀ u ∈ sphere2, ∀ v ∈ sphere2, 0 ≤ eval (Sum.elim u v) (hessianForm p1.1) := by
    intro u hu v hv
    by_contra hlt
    push Not at hlt
    let gap : ℝ := -(eval (Sum.elim u v) (hessianForm p1.1))
    have hgap : 0 < gap := neg_pos.mpr hlt
    have hub := (hessianForm_polyR4_bounds_on_sphere2 hu hv).2
    obtain ⟨t, htS, hlt_t⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp
      (sub_lt_self tStar (by positivity : 0 < gap / 24))
    have hge := (convexOn_iff_forall_eval_hessianForm_nonneg _).mp
      ((mem_convexFormCone_iff 4 _).mp htS.2) u v
    rw [heval_sub t u v] at hge
    have hdiff12 : (tStar - t) * 12 < gap / 2 := by linarith
    have hle1 : (tStar - t) * eval (Sum.elim u v) (hessianForm polyR4) ≤ (tStar - t) * 12 :=
      mul_le_mul_of_nonneg_left hub (sub_nonneg.mpr (le_csSup hbdd htS))
    have hp1_eq := heval_sub tStar u v
    change eval (Sum.elim u v) (hessianForm p1.1) = _ at hp1_eq
    have hdiff_eq : eval (Sum.elim u v) (hessianForm p0.1) -
        t * eval (Sum.elim u v) (hessianForm polyR4) -
        (tStar - t) * eval (Sum.elim u v) (hessianForm polyR4) =
        eval (Sum.elim u v) (hessianForm p1.1) := by rw [hp1_eq]; ring
    have hgap_eq : eval (Sum.elim u v) (hessianForm p1.1) = -gap := by dsimp only [gap]; ring
    linarith
  have hp1_conv : p1 ∈ convexFormCone (Fin 3) 4 := by
    rw [mem_convexFormCone_iff, convexOn_iff_forall_eval_hessianForm_nonneg_sphere p1.2]
    exact fun u v hu hv ↦ hp1_sph u hu v hv
  have hp1_not : p1 ∉ sosConvexFormCone (Fin 3) 4 := by
    intro hsos
    have hsum : p1 + tStar • polyR4Sub ∈ sosConvexFormCone (Fin 3) 4 :=
      (sosConvexFormCone (Fin 3) 4).add_mem hsos
        (Submodule.smul_mem (sosConvexFormCone (Fin 3) 4) ⟨tStar, htStar_nonneg⟩
          polyR4Sub_mem_sosConvexFormCone)
    rw [show p1 + tStar • polyR4Sub = p0 from sub_add_cancel _ _] at hsum
    exact hp0_not hsum
  have hex_zero : ∃ u ∈ sphere2, ∃ v ∈ sphere2, eval (Sum.elim u v) (hessianForm p1.1) = 0 := by
    by_contra hall
    push Not at hall
    have hpos : ∀ q ∈ sphere2 ×ˢ sphere2, 0 < eval (Sum.elim q.1 q.2) (hessianForm p1.1) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩; exact lt_of_le_of_ne (hp1_sph u hu v hv) (Ne.symm (hall u hu v hv))
    let f : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun q ↦ eval (Sum.elim q.1 q.2) (hessianForm p1.1)
    obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_sphere2.prod isCompact_sphere2).exists_isMinOn
      ⟨(Pi.single 0 1, Pi.single 0 1), Set.mk_mem_prod he0 he0⟩
      (continuous_eval_hessianForm p1.1).continuousOn
    let δ : ℝ := f q₀ / 12
    have hδ : 0 < δ := div_pos (hpos q₀ hq₀) (by norm_num)
    have hδ12 : δ * 12 = f q₀ := by dsimp only [δ]; ring
    have hmem : tStar + δ ∈ S := by
      refine ⟨by linarith, ?_⟩
      rw [mem_convexFormCone_iff, convexOn_iff_forall_eval_hessianForm_nonneg_sphere
        (p0 - (tStar + δ) • polyR4Sub).2]
      intro u v hu hv
      rw [heval_sub (tStar + δ) u v]
      have hmin_uv : f q₀ ≤ f (u, v) := hmin (Set.mk_mem_prod hu hv)
      dsimp only [f] at hmin_uv
      have hp1_eq := heval_sub tStar u v
      change eval (Sum.elim u v) (hessianForm p1.1) = _ at hp1_eq
      have hub := (hessianForm_polyR4_bounds_on_sphere2 hu hv).2
      have hmul : δ * eval (Sum.elim u v) (hessianForm polyR4) ≤ δ * 12 :=
        mul_le_mul_of_nonneg_left hub hδ.le
      have hsplit : eval (Sum.elim u v) (hessianForm p0.1) -
          (tStar + δ) * eval (Sum.elim u v) (hessianForm polyR4) =
          eval (Sum.elim u v) (hessianForm p1.1) -
            δ * eval (Sum.elim u v) (hessianForm polyR4) := by rw [hp1_eq]; ring
      linarith
    have hle := le_csSup hbdd hmem
    linarith
  exact ⟨p1, hp1_conv, hp1_not, hex_zero⟩

/-- Any spherical zero `(u, v)` of the Hessian form of a convex non-SOS-convex ternary quartic is
linearly independent (`v ≠ r • u` for all `r : ℝ`), because a collinear zero forces `p(u) = 0` and
hence SOS-convexity by `BivariateConvex`. -/
theorem not_smul_of_hessianForm_zero {p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4}
    (hp_conv : p ∈ convexFormCone (Fin 3) 4) (hp_not : p ∉ sosConvexFormCone (Fin 3) 4)
    {u v : Fin 3 → ℝ} (hu : u ∈ sphere2) (hv : v ∈ sphere2)
    (hzero : eval (Sum.elim u v) (hessianForm p.1) = 0) :
    ∀ r : ℝ, v ≠ r • u := by
  intro r hr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hr
    exact sphere2_ne_zero hv hr
  have hb : IsBihomogeneous 2 2 (hessianForm p.1) :=
    isBihomogeneous_hessianForm_of_isHomogeneous (by norm_num) p.2
  have h1 : eval (Sum.elim u u) (hessianForm p.1) = 0 := by
    rw [hr, hb.eval_smul_right r u u] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hr0)
  rw [eval_hessianForm_diag p.2 u] at h1
  have h12 : ((4 * (4 - 1) : ℕ) : ℝ) ≠ 0 := by norm_num
  have hzu : eval u p.1 = 0 := (mul_eq_zero.mp h1).resolve_left h12
  exact hp_not (isSOSConvex_of_convexOn_of_isHomogeneous_fin_three_of_eval_eq_zero
    p.2 ((mem_convexFormCone_iff 4 p).mp hp_conv) hzu (sphere2_ne_zero hu))

private lemma basisEquivOfSphere_dot_ortho {u v : Fin 3 → ℝ} (hu : u ∈ sphere2) (hv : v ∈ sphere2)
    (hdep : ∀ r : ℝ, v ≠ r • u) :
    let w : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
    let D : ℝ := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2
    let r0' : Fin 3 → ℝ := ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]
    let r1' : Fin 3 → ℝ := ![w 1 * u 2 - w 2 * u 1, w 2 * u 0 - w 0 * u 2, w 0 * u 1 - w 1 * u 0]
    D ≠ 0 ∧ dotProduct r0' u = D ∧ dotProduct r0' v = 0 ∧ dotProduct r0' w = 0 ∧
      dotProduct r1' u = 0 ∧ dotProduct r1' v = D ∧ dotProduct r1' w = 0 ∧
      dotProduct w u = 0 ∧ dotProduct w v = 0 ∧ dotProduct w w = D ∧
      ∀ k : Fin 3, u k • r0' + v k • r1' + w k • w = D • Pi.single k 1 := by
  intro w D r0' r1'
  have hD : D ≠ 0 := by
    have hx1 := sphere2_mem_sum_sq hu
    have hy1 := sphere2_mem_sum_sq hv
    have hlag : D + (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      dsimp [D, w]; ring
    rw [hx1, hy1, mul_one] at hlag
    intro h0
    rw [h0, zero_add] at hlag
    rcases sq_eq_one_iff.mp hlag with hpos | hneg
    · have hsq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 = 0 := by linarith
      have h00 : u 0 - v 0 = 0 := by nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
      have h11 : u 1 - v 1 = 0 := by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 2 - v 2)]
      have h22 : u 2 - v 2 = 0 := by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
      exact hdep 1 (funext fun i ↦ by fin_cases i <;> simp <;> linarith)
    · have hsq : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 + (u 2 + v 2) ^ 2 = 0 := by linarith
      have h00 : u 0 + v 0 = 0 := by nlinarith [sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
      have h11 : u 1 + v 1 = 0 := by nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 2 + v 2)]
      have h22 : u 2 + v 2 = 0 := by nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
      exact hdep (-1) (funext fun i ↦ by fin_cases i <;> simp <;> linarith)
  refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three, r0', D, w]; ring
  · simp [dotProduct, Fin.sum_univ_three, r0', w]; ring
  · simp [dotProduct, Fin.sum_univ_three, r0', w]; ring
  · simp [dotProduct, Fin.sum_univ_three, r1', w]; ring
  · simp [dotProduct, Fin.sum_univ_three, r1', D, w]; ring
  · simp [dotProduct, Fin.sum_univ_three, r1', w]; ring
  · simp [dotProduct, Fin.sum_univ_three, w]; ring
  · simp [dotProduct, Fin.sum_univ_three, w]; ring
  · simp [dotProduct, Fin.sum_univ_three, D, w]; ring
  · intro k; ext j; fin_cases k <;> fin_cases j <;> · simp [r0', r1', D, w]; ring

/-- Explicit linear automorphism of `ℝ³` mapping `(e₀, e₁, e₂)` to `(u, v, u × v)` for any linearly
independent pair `(u, v) ∈ S² × S²`. -/
noncomputable def basisEquivOfSphere {u v : Fin 3 → ℝ} (hu : u ∈ sphere2)
    (hv : v ∈ sphere2) (hdep : ∀ r : ℝ, v ≠ r • u) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  let w : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  let D : ℝ := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2
  let r0' : Fin 3 → ℝ := ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]
  let r1' : Fin 3 → ℝ := ![w 1 * u 2 - w 2 * u 1, w 2 * u 0 - w 0 * u 2, w 0 * u 1 - w 1 * u 0]
  let r0 : Fin 3 → ℝ := D⁻¹ • r0'
  let r1 : Fin 3 → ℝ := D⁻¹ • r1'
  let r2 : Fin 3 → ℝ := D⁻¹ • w
  have horth := basisEquivOfSphere_dot_ortho hu hv hdep
  have hD : D ≠ 0 := horth.1
  have hr0_u : dotProduct r0' u = D := horth.2.1
  have hr0_v : dotProduct r0' v = 0 := horth.2.2.1
  have hr0_w : dotProduct r0' w = 0 := horth.2.2.2.1
  have hr1_u : dotProduct r1' u = 0 := horth.2.2.2.2.1
  have hr1_v : dotProduct r1' v = D := horth.2.2.2.2.2.1
  have hr1_w : dotProduct r1' w = 0 := horth.2.2.2.2.2.2.1
  have hr2_u : dotProduct w u = 0 := horth.2.2.2.2.2.2.2.1
  have hr2_v : dotProduct w v = 0 := horth.2.2.2.2.2.2.2.2.1
  have hr2_w : dotProduct w w = D := horth.2.2.2.2.2.2.2.2.2.1
  have hcol : ∀ k : Fin 3, u k • r0' + v k • r1' + w k • w = D • Pi.single k 1 :=
    horth.2.2.2.2.2.2.2.2.2.2
  { toFun := fun x ↦ x 0 • u + x 1 • v + x 2 • w
    map_add' := fun x y ↦ by ext i; simp; ring
    map_smul' := fun c x ↦ by ext i; simp [smul_eq_mul]; ring
    invFun := fun y ↦ ![dotProduct r0 y, dotProduct r1 y, dotProduct r2 y]
    left_inv := fun x ↦ by
      have hm0 : dotProduct r0' (x 0 • u + x 1 • v + x 2 • w) = D * x 0 := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hr0_u, hr0_v, hr0_w]; ring
      have hm1 : dotProduct r1' (x 0 • u + x 1 • v + x 2 • w) = D * x 1 := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hr1_u, hr1_v, hr1_w]; ring
      have hm2 : dotProduct w (x 0 • u + x 1 • v + x 2 • w) = D * x 2 := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hr2_u, hr2_v, hr2_w]; ring
      ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          r0, r1, r2, smul_dotProduct, smul_eq_mul]
      · rw [hm0, inv_mul_cancel_left₀ hD]
      · rw [hm1, inv_mul_cancel_left₀ hD]
      · rw [hm2, inv_mul_cancel_left₀ hD]
    right_inv := fun y ↦ by
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, r0, r1, r2, smul_dotProduct]
      have hlhs : (D⁻¹ * dotProduct r0' y) * u k + (D⁻¹ * dotProduct r1' y) * v k +
          (D⁻¹ * dotProduct w y) * w k = D⁻¹ * dotProduct (u k • r0' + v k • r1' + w k • w) y := by
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      rw [hlhs, hcol k, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul,
        inv_mul_cancel_left₀ hD] }

/-- `basisEquivOfSphere` maps `e₀` to `u`. -/
@[simp]
theorem basisEquivOfSphere_apply_e0 {u v : Fin 3 → ℝ} (hu : u ∈ sphere2)
    (hv : v ∈ sphere2) (hdep : ∀ r : ℝ, v ≠ r • u) :
    basisEquivOfSphere hu hv hdep (Pi.single 0 1) = u := by
  change (1 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • _ = u
  simp

/-- `basisEquivOfSphere` maps `e₁` to `v`. -/
@[simp]
theorem basisEquivOfSphere_apply_e1 {u v : Fin 3 → ℝ} (hu : u ∈ sphere2)
    (hv : v ∈ sphere2) (hdep : ∀ r : ℝ, v ≠ r • u) :
    basisEquivOfSphere hu hv hdep (Pi.single 1 1) = v := by
  change (0 : ℝ) • u + (1 : ℝ) • v + (0 : ℝ) • _ = v
  simp

end BoundaryReduction

/-! ### Part 2: Global `polyF0` domination and `subspaceU1` coordinate basis -/

section PolyF0AndBasis

/-- Second partial derivative evaluation of a fourth power of a linear form. -/
theorem eval_pderiv_fourthPower_red (u₀ u₁ u₂ : ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    eval x (pderiv i (pderiv j ((C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2) ^ 4))) =
      12 * (u₀ * x 0 + u₁ * x 1 + u₂ * x 2) ^ 2 * (![u₀, u₁, u₂] i) * (![u₀, u₁, u₂] j) := by
  let l : MvPolynomial (Fin 3) ℝ := C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2
  have hl : ∀ k : Fin 3, pderiv k l = C (![u₀, u₁, u₂] k) := fun k ↦ by
    fin_cases k <;> simp [l, pderiv_X]
  have h1 : pderiv j (l ^ 4) = C (4 * ![u₀, u₁, u₂] j) * l ^ 3 := by
    rw [pderiv_pow, hl j, show (4 - 1 : ℕ) = 3 by rfl, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have h2 : pderiv i (pderiv j (l ^ 4)) =
      C (12 * ![u₀, u₁, u₂] i * ![u₀, u₁, u₂] j) * l ^ 2 := by
    rw [h1, pderiv_C_mul, pderiv_pow, hl i, show (3 - 1 : ℕ) = 2 by rfl, Nat.cast_ofNat]
    simp only [map_mul, map_ofNat]; ring
  change eval x (pderiv i (pderiv j (l ^ 4))) = _
  rw [h2, map_mul, eval_C, map_pow, show eval x l = u₀ * x 0 + u₁ * x 1 + u₂ * x 2 by simp [l]]
  ring

private lemma polyF0_hessianForm_identity (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) (hessianForm polyF0) =
      6 * ((x 0 * y 0) ^ 2 + (x 1 * y 1) ^ 2 + (x 0 * y 2) ^ 2 + (x 2 * y 0) ^ 2 +
        (x 1 * y 2) ^ 2 + (x 2 * y 1) ^ 2 + 5 * (x 0 * y 0 + x 2 * y 2) ^ 2 +
        5 * (x 1 * y 1 + x 2 * y 2) ^ 2 + 3 * (x 0 * y 2 + x 2 * y 0) ^ 2 +
        3 * (x 1 * y 2 + x 2 * y 1) ^ 2) := by
  have hev4 : ∀ u₀ u₁ u₂ : ℝ,
      eval (Sum.elim x y) (hessianForm ((C u₀ * X 0 + C u₁ * X 1 + C u₂ * X 2) ^ 4)) =
        12 * ((u₀ * x 0 + u₁ * x 1 + u₂ * x 2) * (u₀ * y 0 + u₁ * y 1 + u₂ * y 2)) ^ 2 := by
    intro u₀ u₁ u₂
    rw [eval_hessianForm]
    simp only [eval_pderiv_fourthPower_red, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [polyF0_def]
  have hpow :
      X (0 : Fin 3) ^ 4 = (C 1 * X 0 + C 0 * X 1 + C 0 * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 ∧
      X (1 : Fin 3) ^ 4 = (C 0 * X 0 + C 1 * X 1 + C 0 * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 ∧
      X (2 : Fin 3) ^ 4 = (C 0 * X 0 + C 0 * X 1 + C 1 * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 ∧
      (X (0 : Fin 3) + X 2) ^ 4 =
        (C 1 * X 0 + C 0 * X 1 + C 1 * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 ∧
      (X (0 : Fin 3) - X 2) ^ 4 =
        (C 1 * X 0 + C 0 * X 1 + C (-1) * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 ∧
      (X (1 : Fin 3) + X 2) ^ 4 =
        (C 0 * X 0 + C 1 * X 1 + C 1 * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 ∧
      (X (1 : Fin 3) - X 2) ^ 4 =
        (C 0 * X 0 + C 1 * X 1 + C (-1) * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sub_eq_add_neg]
  rw [hpow.1, hpow.2.1, hpow.2.2.1, hpow.2.2.2.1, hpow.2.2.2.2.1, hpow.2.2.2.2.2.1,
    hpow.2.2.2.2.2.2]
  simp only [hessianForm_add, map_add, hev4]
  ring

/-- Global nonnegativity of the Hessian form of `polyF0`. -/
theorem eval_hessianForm_polyF0_nonneg (x y : Fin 3 → ℝ) :
    0 ≤ eval (Sum.elim x y) (hessianForm polyF0) := by
  rw [polyF0_hessianForm_identity]; positivity

private lemma polyF0_dom_mixed (x y : Fin 3 → ℝ) :
    6 * ((x 0 ^ 2 + x 1 ^ 2) * y 2 ^ 2 + x 2 ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) ≤
      eval (Sum.elim x y) (hessianForm polyF0) := by
  rw [polyF0_hessianForm_identity]
  nlinarith [sq_nonneg (x 0 * y 0), sq_nonneg (x 1 * y 1),
    sq_nonneg (x 0 * y 0 + x 2 * y 2), sq_nonneg (x 1 * y 1 + x 2 * y 2),
    sq_nonneg (x 0 * y 2 + x 2 * y 0), sq_nonneg (x 1 * y 2 + x 2 * y 1)]

private lemma polyF0_dom_seven_squares (x y : Fin 3 → ℝ) :
    6 * (x 0 * y 0) ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) ∧
    6 * (x 1 * y 1) ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) ∧
    6 * (x 2 * y 2) ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) ∧
    6 * (x 0 * y 2) ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) ∧
    6 * (x 2 * y 0) ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) ∧
    6 * (x 1 * y 2) ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) ∧
    6 * (x 2 * y 1) ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) := by
  have h0 := polyF0_hessianForm_identity x y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (x 0 * y 0), sq_nonneg (x 1 * y 1), sq_nonneg (x 2 * y 2),
      sq_nonneg (x 0 * y 2), sq_nonneg (x 2 * y 0), sq_nonneg (x 1 * y 2), sq_nonneg (x 2 * y 1),
      sq_nonneg (x 0 * y 0 + x 2 * y 2), sq_nonneg (x 1 * y 1 + x 2 * y 2),
      sq_nonneg (x 0 * y 2 + x 2 * y 0), sq_nonneg (x 1 * y 2 + x 2 * y 1),
      sq_nonneg (6 * x 0 * y 0 + 5 * x 2 * y 2), sq_nonneg (6 * x 1 * y 1 + 5 * x 2 * y 2)]

/-- Ternary monomial exponent `(a, b, c) : Fin 3 →₀ ℕ`. -/
noncomputable def mkExp (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- Coordinate `0` of `mkExp a b c` is `a`. -/
@[simp]
theorem mkExp_apply_zero (a b c : ℕ) : mkExp a b c 0 = a := by simp [mkExp]

/-- Coordinate `1` of `mkExp a b c` is `b`. -/
@[simp]
theorem mkExp_apply_one (a b c : ℕ) : mkExp a b c 1 = b := by simp [mkExp]

/-- Coordinate `2` of `mkExp a b c` is `c`. -/
@[simp]
theorem mkExp_apply_two (a b c : ℕ) : mkExp a b c 2 = c := by simp [mkExp]

/-- Total degree of `mkExp a b c` is `a + b + c`. -/
theorem mkExp_degree (a b c : ℕ) : (mkExp a b c).degree = a + b + c := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp [mkExp]

/-- Monomial expansion of `monomial (mkExp a b c) 1`. -/
theorem monomial_mkExp_eq (a b c : ℕ) :
    monomial (mkExp a b c) (1 : ℝ) = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [mkExp, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]

/-- The nine degree-4 exponents spanning `subspaceU1` modulo `X 2 ^ 4`. -/
noncomputable def exp9 : Fin 9 → (Fin 3 →₀ ℕ) :=
  ![mkExp 4 0 0, mkExp 3 0 1, mkExp 2 0 2, mkExp 1 0 3,
    mkExp 0 4 0, mkExp 0 3 1, mkExp 0 2 2, mkExp 0 1 3,
    mkExp 1 1 2]

/-- `exp9` is injective. -/
theorem exp9_inj : Function.Injective exp9 := by
  intro i j h
  have h012 : exp9 i 0 = exp9 j 0 ∧ exp9 i 1 = exp9 j 1 ∧ exp9 i 2 = exp9 j 2 :=
    ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1, DFunLike.congr_fun h 2⟩
  fin_cases i <;> fin_cases j <;> simp [exp9] at h012 <;> rfl

/-- None of the nine exponents in `exp9` equals `(0, 0, 4)`. -/
theorem exp9_ne_exp004 (i : Fin 9) : exp9 i ≠ mkExp 0 0 4 := by
  intro h
  have h012 : exp9 i 0 = mkExp 0 0 4 0 ∧ exp9 i 1 = mkExp 0 0 4 1 ∧ exp9 i 2 = mkExp 0 0 4 2 :=
    ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1, DFunLike.congr_fun h 2⟩
  fin_cases i <;> simp [exp9] at h012

/-- The nine monomial basis elements in `homogeneousSubmodule (Fin 3) ℝ 4` for `exp9`. -/
noncomputable def monSub9 (i : Fin 9) :
    MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
  ⟨monomial (exp9 i) 1, isHomogeneous_monomial 1 (by fin_cases i <;> simp [exp9, mkExp_degree])⟩

/-- Underlying polynomial of `monSub9 i`. -/
@[simp]
theorem monSub9_coe (i : Fin 9) : (monSub9 i).1 = monomial (exp9 i) 1 := by simp [monSub9]

/-- The monomial `X 2 ^ 4` viewed as an element of `homogeneousSubmodule (Fin 3) ℝ 4`. -/
noncomputable def qSub24 : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
  ⟨X 2 ^ 4, by simpa using (isHomogeneous_X ℝ (2 : Fin 3)).pow 4⟩

/-- Underlying polynomial of `qSub24` in monomial form. -/
theorem qSub24_coe : (qSub24.1 : MvPolynomial (Fin 3) ℝ) = monomial (mkExp 0 0 4) 1 := by
  change X (2 : Fin 3) ^ 4 = monomial (mkExp 0 0 4) 1
  simp [monomial_mkExp_eq]

/-- Closed-form evaluation of `pderiv i (pderiv j (monomial e 1))` at `x : Fin 3 → ℝ`. -/
theorem eval_pderiv2_monomial_apply (e : Fin 3 →₀ ℕ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    eval x (pderiv i (pderiv j (monomial e (1 : ℝ)))) =
      (e j : ℝ) * (((e - Finsupp.single j 1 : Fin 3 →₀ ℕ) i : ℝ)) *
        (x 0 ^ ((e - Finsupp.single j 1 - Finsupp.single i 1 : Fin 3 →₀ ℕ) 0) *
         x 1 ^ ((e - Finsupp.single j 1 - Finsupp.single i 1 : Fin 3 →₀ ℕ) 1) *
         x 2 ^ ((e - Finsupp.single j 1 - Finsupp.single i 1 : Fin 3 →₀ ℕ) 2)) := by
  rw [pderiv_monomial, pderiv_monomial, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]

private lemma eval_hessianForm_qSub24 (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) (hessianForm qSub24.1) = 12 * (x 2 * y 2) ^ 2 := by
  change eval (Sum.elim x y) (hessianForm (X (2 : Fin 3) ^ 4)) = _
  rw [show (X (2 : Fin 3) ^ 4 : MvPolynomial (Fin 3) ℝ) = monomial (mkExp 0 0 4) 1 by
    simp [monomial_mkExp_eq], eval_hessianForm]
  simp_rw [eval_pderiv2_monomial_apply]
  simp only [Fin.sum_univ_three, mkExp, Finsupp.tsub_apply, Finsupp.add_apply,
    Finsupp.single_apply, Fin.isValue]
  norm_num; ring

private lemma qSub24_mem_sosConvexFormCone : qSub24 ∈ sosConvexFormCone (Fin 3) 4 := by
  rw [mem_sosConvexFormCone_iff]
  change IsSOSConvex (X (2 : Fin 3) ^ 4)
  simpa using isSOSConvex_X_pow_even (2 : Fin 3) 2

private lemma eval_hessianForm_monSub9 (i : Fin 9) (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) (hessianForm (monSub9 i).1) =
      ![12 * (x 0 * y 0) ^ 2,
        6 * (x 0 * y 0) * (x 0 * y 2 + x 2 * y 0),
        2 * (x 0 * y 2) ^ 2 + 8 * (x 0 * y 0) * (x 2 * y 2) + 2 * (x 2 * y 0) ^ 2,
        6 * (x 2 * y 2) * (x 0 * y 2 + x 2 * y 0),
        12 * (x 1 * y 1) ^ 2,
        6 * (x 1 * y 1) * (x 1 * y 2 + x 2 * y 1),
        2 * (x 1 * y 2) ^ 2 + 8 * (x 1 * y 1) * (x 2 * y 2) + 2 * (x 2 * y 1) ^ 2,
        6 * (x 2 * y 2) * (x 1 * y 2 + x 2 * y 1),
        2 * (x 2 * y 0) * (x 2 * y 1) + 2 * (x 0 * y 2) * (x 1 * y 2) +
          4 * (x 2 * y 0) * (x 1 * y 2) + 4 * (x 0 * y 2) * (x 2 * y 1)] i := by
  change eval (Sum.elim x y) (hessianForm (monomial (exp9 i) (1 : ℝ))) = _
  rw [eval_hessianForm]
  fin_cases i <;>
  · dsimp [exp9]
    simp_rw [eval_pderiv2_monomial_apply]
    simp only [Fin.sum_univ_three, mkExp, Finsupp.tsub_apply, Finsupp.add_apply,
      Finsupp.single_apply, Fin.isValue]
    norm_num; ring

/-- Each of the nine basis forms `monSub9 i` has Hessian form vanishing at `u₁ = (e₀, e₁)`. -/
theorem monSub9_eval_u1 (i : Fin 9) :
    eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1)) (hessianForm (monSub9 i).1) = 0 := by
  rw [eval_hessianForm_monSub9]
  fin_cases i <;> simp

/-- Pointwise domination: the Hessian form of every `monSub9 i` is bounded in magnitude by
`2 * hessianForm polyF0` globally on `ℝ³ × ℝ³`. -/
theorem abs_eval_hessianForm_monSub9_le (i : Fin 9) (x y : Fin 3 → ℝ) :
    |eval (Sum.elim x y) (hessianForm (monSub9 i).1)| ≤
      2 * eval (Sum.elim x y) (hessianForm polyF0) := by
  have h7 := polyF0_dom_seven_squares x y
  have hprod : ∀ a b : ℝ,
      6 * a ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) →
      6 * b ^ 2 ≤ eval (Sum.elim x y) (hessianForm polyF0) →
      |6 * (a * b)| ≤ eval (Sum.elim x y) (hessianForm polyF0) := fun a b ha hb ↦ by
    have h1 : 6 * (a * b) ≤ eval (Sum.elim x y) (hessianForm polyF0) := by
      nlinarith [sq_nonneg (a - b)]
    have h2 : -(6 * (a * b)) ≤ eval (Sum.elim x y) (hessianForm polyF0) := by
      nlinarith [sq_nonneg (a + b)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [eval_hessianForm_monSub9]
  fin_cases i <;> dsimp
  · rw [abs_of_nonneg (by positivity)]; linarith [h7.1]
  · have h1 := hprod (x 0 * y 0) (x 0 * y 2) h7.1 h7.2.2.2.1
    have h2 := hprod (x 0 * y 0) (x 2 * y 0) h7.1 h7.2.2.2.2.1
    rw [abs_le] at h1 h2; rw [abs_le]; constructor <;> linarith
  · have h1 := hprod (x 0 * y 0) (x 2 * y 2) h7.1 h7.2.2.1
    rw [abs_le] at h1; rw [abs_le]
    constructor <;>
      linarith [sq_nonneg (x 0 * y 2), sq_nonneg (x 2 * y 0), h7.2.2.2.1, h7.2.2.2.2.1]
  · have h1 := hprod (x 2 * y 2) (x 0 * y 2) h7.2.2.1 h7.2.2.2.1
    have h2 := hprod (x 2 * y 2) (x 2 * y 0) h7.2.2.1 h7.2.2.2.2.1
    rw [abs_le] at h1 h2; rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonneg (by positivity)]; linarith [h7.2.1]
  · have h1 := hprod (x 1 * y 1) (x 1 * y 2) h7.2.1 h7.2.2.2.2.2.1
    have h2 := hprod (x 1 * y 1) (x 2 * y 1) h7.2.1 h7.2.2.2.2.2.2
    rw [abs_le] at h1 h2; rw [abs_le]; constructor <;> linarith
  · have h1 := hprod (x 1 * y 1) (x 2 * y 2) h7.2.1 h7.2.2.1
    rw [abs_le] at h1; rw [abs_le]
    constructor <;>
      linarith [sq_nonneg (x 1 * y 2), sq_nonneg (x 2 * y 1), h7.2.2.2.2.2.1, h7.2.2.2.2.2.2]
  · have h1 := hprod (x 2 * y 2) (x 1 * y 2) h7.2.2.1 h7.2.2.2.2.2.1
    have h2 := hprod (x 2 * y 2) (x 2 * y 1) h7.2.2.1 h7.2.2.2.2.2.2
    rw [abs_le] at h1 h2; rw [abs_le]; constructor <;> linarith
  · have h1 := hprod (x 2 * y 0) (x 2 * y 1) h7.2.2.2.2.1 h7.2.2.2.2.2.2
    have h2 := hprod (x 0 * y 2) (x 1 * y 2) h7.2.2.2.1 h7.2.2.2.2.2.1
    have h3 := hprod (x 2 * y 0) (x 1 * y 2) h7.2.2.2.2.1 h7.2.2.2.2.2.1
    have h4 := hprod (x 0 * y 2) (x 2 * y 1) h7.2.2.2.1 h7.2.2.2.2.2.2
    rw [abs_le] at h1 h2 h3 h4; rw [abs_le]
    constructor <;> linarith

end PolyF0AndBasis

/-! ### Part 3: Uniform boundary pushing in direction `-X 2 ^ 4` -/

section BoundaryPush

private lemma sphere2_coord2_sq_le_one {x : Fin 3 → ℝ} (hx : x ∈ sphere2) : x 2 ^ 2 ≤ 1 := by
  have hsum := sphere2_mem_sum_sq hx
  exact le_trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) hsum.le

/-- Pushing any `p_z z` in the `9`-dimensional box around `pHat` to the boundary of `faceU1` in
direction `-X 2 ^ 4` preserves membership in `faceU1 \ sosConvexFormCone` and forces an additional
spherical zero `(c, d) ∈ S² × S²` with `c 2 ≠ 0` and `d 2 ≠ 0`. -/
theorem boundary_push_exists_zero
    {t0 η : ℝ} (ht0 : 0 < t0)
    (p_z : (Fin 9 → ℝ) → MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)
    (hpz_not : ∀ z, (∀ i, z i ∈ Set.Icc (-η) η) → p_z z ∉ sosConvexFormCone (Fin 3) 4)
    (hpz_dom : ∀ z, (∀ i, z i ∈ Set.Icc (-η) η) → ∀ x y : Fin 3 → ℝ,
      (t0 / 2) * eval (Sum.elim x y) (hessianForm polyF0) ≤
        eval (Sum.elim x y) (hessianForm (p_z z).1))
    (hpz_face : ∀ z, (∀ i, z i ∈ Set.Icc (-η) η) → p_z z ∈ faceU1)
    (e2 : Fin 3 → ℝ) (he2_eq : e2 = Pi.single 2 1) (he2_sph : e2 ∈ sphere2)
    (M_top r : ℝ) (hr_pos : 0 < r) (hr_le_half : r ≤ 1 / 2)
    (hr_budget : 4 * r ^ 2 * (M_top / 12 + 1) ≤ t0 / 4)
    (hpz_le : ∀ z, (∀ i, z i ∈ Set.Icc (-η) η) →
      eval (Sum.elim e2 e2) (hessianForm (p_z z).1) ≤ M_top)
    (Sz : (Fin 9 → ℝ) → Set ℝ)
    (hSz_def : ∀ z, Sz z = {t : ℝ | 0 ≤ t ∧ p_z z - t • qSub24 ∈ convexFormCone (Fin 3) 4})
    (z : Fin 9 → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-η) η) :
    (p_z z - sSup (Sz z) • qSub24) ∈ faceU1 ∧
      (p_z z - sSup (Sz z) • qSub24) ∉ sosConvexFormCone (Fin 3) 4 ∧
      ∃ c d : Fin 3 → ℝ, c ∈ sphere2 ∧ d ∈ sphere2 ∧ c 2 ≠ 0 ∧ d 2 ≠ 0 ∧
        eval (Sum.elim c d) (hessianForm (p_z z - sSup (Sz z) • qSub24).1) = 0 := by
  have heval_t : ∀ (t : ℝ) (x y : Fin 3 → ℝ),
      eval (Sum.elim x y) (hessianForm (p_z z - t • qSub24).1) =
        eval (Sum.elim x y) (hessianForm (p_z z).1) - t * (12 * (x 2 * y 2) ^ 2) :=
    fun t x y ↦ by
      rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, hessianForm_sub, hessianForm_smul,
        map_sub, smul_eq_C_mul, map_mul, eval_C, eval_hessianForm_qSub24]
  have hSz_ub : ∀ t ∈ Sz z, t ≤ M_top / 12 := fun t ht ↦ by
    rw [hSz_def] at ht
    have hge := (convexOn_iff_forall_eval_hessianForm_nonneg _).mp
      ((mem_convexFormCone_iff 4 _).mp ht.2) e2 e2
    have hsub := heval_t t e2 e2; have hbd := hpz_le z hz
    rw [he2_eq] at hsub hge hbd
    simp only [Pi.single_eq_same, one_pow, mul_one] at hsub
    rw [hsub] at hge; linarith
  have h0Sz : 0 ∈ Sz z := by rw [hSz_def]; exact ⟨le_rfl, by simpa using (hpz_face z hz).1⟩
  have hbdd : BddAbove (Sz z) := ⟨M_top / 12, hSz_ub⟩
  let eps := sSup (Sz z)
  let gBar := p_z z - eps • qSub24
  have heps_nn : 0 ≤ eps := le_csSup hbdd h0Sz
  have heps_ub : eps ≤ M_top / 12 := csSup_le ⟨0, h0Sz⟩ hSz_ub
  have hgBar_sph : ∀ x ∈ sphere2, ∀ y ∈ sphere2,
      0 ≤ eval (Sum.elim x y) (hessianForm gBar.1) := by
    intro x hx y hy
    by_contra hlt
    push Not at hlt
    let gap : ℝ := -(eval (Sum.elim x y) (hessianForm gBar.1))
    have hgap : 0 < gap := neg_pos.mpr hlt
    have hq_le : 12 * (x 2 * y 2) ^ 2 ≤ 12 := by
      rw [mul_pow]; nlinarith [mul_le_mul (sphere2_coord2_sq_le_one hx)
        (sphere2_coord2_sq_le_one hy) (sq_nonneg _) zero_le_one]
    obtain ⟨t, htS, hlt_t⟩ := (lt_csSup_iff hbdd ⟨0, h0Sz⟩).mp
      (sub_lt_self eps (by positivity : 0 < gap / 24))
    have htS' := htS; rw [hSz_def] at htS'
    have hge := (convexOn_iff_forall_eval_hessianForm_nonneg _).mp
      ((mem_convexFormCone_iff 4 _).mp htS'.2) x y
    rw [heval_t t x y] at hge
    have hdiff12 : (eps - t) * 12 < gap / 2 := by linarith
    have hmul : (eps - t) * (12 * (x 2 * y 2) ^ 2) ≤ (eps - t) * 12 :=
      mul_le_mul_of_nonneg_left hq_le (sub_nonneg.mpr (le_csSup hbdd htS))
    have hg_eq := heval_t eps x y
    change eval (Sum.elim x y) (hessianForm gBar.1) = _ at hg_eq
    have hsplit : eval (Sum.elim x y) (hessianForm (p_z z).1) - t * (12 * (x 2 * y 2) ^ 2) -
        (eps - t) * (12 * (x 2 * y 2) ^ 2) = eval (Sum.elim x y) (hessianForm gBar.1) := by
      rw [hg_eq]; ring
    have hgap_eq : eval (Sum.elim x y) (hessianForm gBar.1) = -gap := by
      dsimp only [gap]; ring
    linarith
  have hgBar_conv : gBar ∈ convexFormCone (Fin 3) 4 := by
    rw [mem_convexFormCone_iff, convexOn_iff_forall_eval_hessianForm_nonneg_sphere gBar.2]
    exact fun u v hu hv ↦ hgBar_sph u hu v hv
  have hgBar_u1 : eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1)) (hessianForm gBar.1) = 0 := by
    change eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1))
      (hessianForm (p_z z - eps • qSub24).1) = 0
    rw [heval_t eps (Pi.single 0 1) (Pi.single 1 1)]; simp [(hpz_face z hz).2]
  have hgBar_not : gBar ∉ sosConvexFormCone (Fin 3) 4 := by
    intro hsos
    have hsum : gBar + eps • qSub24 ∈ sosConvexFormCone (Fin 3) 4 :=
      (sosConvexFormCone (Fin 3) 4).add_mem hsos
        (Submodule.smul_mem (sosConvexFormCone (Fin 3) 4) ⟨eps, heps_nn⟩
          qSub24_mem_sosConvexFormCone)
    rw [show gBar + eps • qSub24 = p_z z from sub_add_cancel _ _] at hsum
    exact hpz_not z hz hsum
  have hKin_dom : ∀ x ∈ sphere2, ∀ y ∈ sphere2, x 2 ^ 2 ≤ r ^ 2 → y 2 ^ 2 ≤ r ^ 2 →
      ∀ t : ℝ, 0 ≤ t → t ≤ M_top / 12 + 1 →
      (t0 / 4) * eval (Sum.elim x y) (hessianForm polyF0) ≤
        eval (Sum.elim x y) (hessianForm (p_z z - t • qSub24).1) := by
    intro x hx y hy hx2 hy2 t ht0' ht_ub
    have hr14 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hx01 : 1 / 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by linarith [sphere2_mem_sum_sq hx]
    have hy01 : 1 / 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by linarith [sphere2_mem_sum_sq hy]
    have hmix := polyF0_dom_mixed x y
    have h3xy : 3 * (x 2 ^ 2 + y 2 ^ 2) ≤ eval (Sum.elim x y) (hessianForm polyF0) := by
      nlinarith [sq_nonneg (x 2), sq_nonneg (y 2)]
    have hxy22 :
        12 * (x 2 * y 2) ^ 2 ≤ 4 * r ^ 2 * eval (Sum.elim x y) (hessianForm polyF0) := by
      have h1 : (x 2 * y 2) ^ 2 ≤ r ^ 2 * x 2 ^ 2 := by
        rw [mul_pow, mul_comm (r ^ 2) (x 2 ^ 2)]
        exact mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
      nlinarith [le_add_of_nonneg_right (a := x 2 ^ 2) (sq_nonneg (y 2))]
    rw [heval_t t x y]
    have hpz_d := hpz_dom z hz x y
    have hF0 := eval_hessianForm_polyF0_nonneg x y
    have htb : t * (4 * r ^ 2) ≤ t0 / 4 :=
      (mul_le_mul_of_nonneg_right ht_ub (by positivity)).trans (by linarith [hr_budget])
    have htq : t * (12 * (x 2 * y 2) ^ 2) ≤
        (t0 / 4) * eval (Sum.elim x y) (hessianForm polyF0) :=
      (mul_le_mul_of_nonneg_left hxy22 ht0').trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right htb hF0)
    linarith
  let K_out : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {q ∈ sphere2 ×ˢ sphere2 | r ^ 2 ≤ q.1 2 ^ 2 ∨ r ^ 2 ≤ q.2 2 ^ 2}
  have hK_comp : IsCompact K_out := (isCompact_sphere2.prod isCompact_sphere2).inter_right
    ((isClosed_le continuous_const ((continuous_apply 2).comp continuous_fst |>.pow 2)).union
      (isClosed_le continuous_const ((continuous_apply 2).comp continuous_snd |>.pow 2)))
  have he2_mem : (e2, e2) ∈ K_out := ⟨Set.mk_mem_prod he2_sph he2_sph, Or.inl (by
    have hr1 : r ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le_half 2
    simp only [he2_eq, Pi.single_eq_same, one_pow]; linarith)⟩
  have hex_Kout : ∃ q ∈ K_out, eval (Sum.elim q.1 q.2) (hessianForm gBar.1) = 0 := by
    by_contra hall
    push Not at hall
    have hpos : ∀ q ∈ K_out, 0 < eval (Sum.elim q.1 q.2) (hessianForm gBar.1) :=
      fun q hq ↦ lt_of_le_of_ne (hgBar_sph q.1 hq.1.1 q.2 hq.1.2) (Ne.symm (hall q hq))
    let f : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
      fun q ↦ eval (Sum.elim q.1 q.2) (hessianForm gBar.1)
    obtain ⟨q₀, hq₀, hmin⟩ := hK_comp.exists_isMinOn ⟨(e2, e2), he2_mem⟩
      (continuous_eval_hessianForm gBar.1).continuousOn
    let δz : ℝ := min (f q₀ / 12) 1
    have hδz : 0 < δz := lt_min (div_pos (hpos q₀ hq₀) (by norm_num)) one_pos
    have hδz12 : δz * 12 ≤ f q₀ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num)).trans
        (le_of_eq (div_mul_cancel₀ _ (by norm_num)))
    have hmem : eps + δz ∈ Sz z := by
      rw [hSz_def]
      refine ⟨add_nonneg heps_nn hδz.le, ?_⟩
      rw [mem_convexFormCone_iff, convexOn_iff_forall_eval_hessianForm_nonneg_sphere
        (p_z z - (eps + δz) • qSub24).2]
      intro x y hx hy
      by_cases hxy : x 2 ^ 2 ≤ r ^ 2 ∧ y 2 ^ 2 ≤ r ^ 2
      · exact le_trans (mul_nonneg (by positivity) (eval_hessianForm_polyF0_nonneg x y))
          (hKin_dom x hx y hy hxy.1 hxy.2 (eps + δz) (add_nonneg heps_nn hδz.le)
            (add_le_add heps_ub (min_le_right _ _)))
      · have hqK : (x, y) ∈ K_out := ⟨Set.mk_mem_prod hx hy, by
          by_contra hnor; push Not at hnor; exact hxy ⟨hnor.1.le, hnor.2.le⟩⟩
        have hmin_xy : f q₀ ≤ f (x, y) := hmin hqK
        dsimp only [f] at hmin_xy
        have hq_le : 12 * (x 2 * y 2) ^ 2 ≤ 12 := by
          rw [mul_pow]
          have hmul1 : x 2 ^ 2 * y 2 ^ 2 ≤ 1 := by
            simpa using mul_le_mul (sphere2_coord2_sq_le_one hx)
              (sphere2_coord2_sq_le_one hy) (sq_nonneg _) zero_le_one
          linarith
        have hmul : δz * (12 * (x 2 * y 2) ^ 2) ≤ δz * 12 :=
          mul_le_mul_of_nonneg_left hq_le hδz.le
        have hg_eq := heval_t eps x y
        change eval (Sum.elim x y) (hessianForm gBar.1) = _ at hg_eq
        have hsplit : eval (Sum.elim x y) (hessianForm (p_z z).1) -
            (eps + δz) * (12 * (x 2 * y 2) ^ 2) =
            eval (Sum.elim x y) (hessianForm gBar.1) - δz * (12 * (x 2 * y 2) ^ 2) := by
          rw [hg_eq]; ring
        rw [heval_t (eps + δz) x y, hsplit]
        exact sub_nonneg.mpr (hmul.trans (hδz12.trans hmin_xy))
    exact absurd (le_csSup hbdd hmem) (not_le_of_gt (lt_add_of_pos_right _ hδz))
  obtain ⟨⟨c, d⟩, ⟨⟨hc_sph, hd_sph⟩, hcd_out⟩, hcd_zero⟩ := hex_Kout
  have hcd_2 : c 2 ≠ 0 ∧ d 2 ≠ 0 := by
    have himp : c 2 = 0 ∨ d 2 = 0 → False := fun h0 ↦ by
      have hc2d2 : c 2 * d 2 = 0 := by rcases h0 with h | h <;> simp [h]
      have hpz0 : eval (Sum.elim c d) (hessianForm (p_z z).1) = 0 := by
        have hg_eq := heval_t eps c d
        change eval (Sum.elim c d) (hessianForm gBar.1) = _ at hg_eq
        rw [hcd_zero, hc2d2, zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero] at hg_eq
        exact hg_eq.symm
      have hF0_zero : eval (Sum.elim c d) (hessianForm polyF0) = 0 := by
        have h1 := hpz_dom z hz c d; have h2 := eval_hessianForm_polyF0_nonneg c d; nlinarith
      have hmix := polyF0_dom_mixed c d; rw [hF0_zero] at hmix
      have hc_sum : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1 := sphere2_mem_sum_sq hc_sph
      have hd_sum : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := sphere2_mem_sum_sq hd_sph
      have hsum0 : (c 0 ^ 2 + c 1 ^ 2) * d 2 ^ 2 + c 2 ^ 2 * (d 0 ^ 2 + d 1 ^ 2) = 0 := by
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2),
          sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
      rcases h0 with hc0 | hd0
      · rw [hc0] at hc_sum hsum0
        rw [show c 0 ^ 2 + c 1 ^ 2 = 1 by linarith, zero_pow two_ne_zero, zero_mul, add_zero,
          one_mul] at hsum0
        have hd20 : d 2 = 0 := sq_eq_zero_iff.mp hsum0
        rcases hcd_out with h | h <;> dsimp only at h <;> nlinarith [hc0, hd20]
      · rw [hd0] at hd_sum hsum0
        rw [show d 0 ^ 2 + d 1 ^ 2 = 1 by linarith, zero_pow two_ne_zero, mul_zero, zero_add,
          mul_one] at hsum0
        have hc20 : c 2 = 0 := sq_eq_zero_iff.mp hsum0
        rcases hcd_out with h | h <;> dsimp only at h <;> nlinarith [hd0, hc20]
    exact ⟨fun hc0 ↦ himp (Or.inl hc0), fun hd0 ↦ himp (Or.inr hd0)⟩
  exact ⟨⟨hgBar_conv, hgBar_u1⟩, hgBar_not, c, d, hc_sph, hd_sph, hcd_2.1, hcd_2.2, hcd_zero⟩

end BoundaryPush

end Papers.arxiv_2404_14440
