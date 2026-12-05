module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15022.ConvexOptimality
public import Papers.arxiv_2402_15022.NonconvexConvergence

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convex Sublinear Convergence Rate for Moving Taylor Approximations

Formalizes the one-step convex interpolation bound and the global `O(k^{-min(p, q)})` sublinear
convergence rate in function values (Theorem 5.1) for the Moving Higher-Order Taylor
Approximations (MTA) algorithm in Yassine Nabou and Ion Necoara, *Moving higher-order Taylor
approximations method for smooth constrained minimization problems* (`arXiv:2402.15022`,
`ex_article_rev2.tex`).

## Main declarations

- `Papers.arxiv_2402_15022.mta_convex_one_step_bound`
- `Papers.arxiv_2402_15022.mta_convex_sublinear_rate_of_bounds`
- `Papers.arxiv_2402_15022.mta_convex_sublinear_rate`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Theorem 5.1 (`\label{th:cvx}`, lines 960–1039):
  `mta_convex_one_step_bound`, `mta_convex_sublinear_rate_of_bounds`,
  `mta_convex_sublinear_rate`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### One-Step Convex Interpolation Bound and Global Sublinear Convergence Rate -/

section SublinearRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step convex interpolation bound for moving Taylor approximations: if `x_next` minimizes
`subproblemLagrangian` with nonnegative multipliers `u_next` (`∀ i, u_next i ≤ C_u`) satisfying
complementary slackness at `(x_curr, x_next)`, then for every `xStar ∈ feasibleSet F` and every
`α ∈ Set.Icc (0 : ℝ) 1`, `compositeObj F₀ h x_next` is bounded above by
`α * compositeObj F₀ h xStar + (1 - α) * compositeObj F₀ h x_curr +`
`α^(p + 1) * mtaConvexD1 p L_p M_p * ‖x_curr - xStar‖^(p + 1) +`
`α^(q + 1) * mtaConvexD2 q M C_u L_q M_q * ‖x_curr - xStar‖^(q + 1)`. -/
theorem mta_convex_one_step_bound {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M C_u : ℝ} {L_q M_q : Fin m → ℝ}
    {x_curr x_next xStar : E} {u_next : Fin m → ℝ}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hMp : L_p ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i)
    (hu_nn : ∀ i, 0 ≤ u_next i) (hCu : ∀ i, u_next i ≤ C_u)
    (hx_curr : x_curr ∈ feasibleSet F) (hxStar : xStar ∈ feasibleSet F)
    (hcomp : ∀ i, u_next i * mtaConModel (F i) q (M_q i) x_next x_curr = 0)
    (hlag_min : ∀ y : E, subproblemLagrangian F₀ h F p q M_p M M_q x_next x_curr u_next ≤
      subproblemLagrangian F₀ h F p q M_p M M_q y x_curr u_next)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    compositeObj F₀ h x_next ≤
      α * compositeObj F₀ h xStar + (1 - α) * compositeObj F₀ h x_curr +
        α ^ (p + 1) * mtaConvexD1 p L_p M_p * ‖x_curr - xStar‖ ^ (p + 1) +
        α ^ (q + 1) * mtaConvexD2 q M C_u L_q M_q * ‖x_curr - xStar‖ ^ (q + 1) := by
  rcases hasSmoothData_iff.mp hsmooth with
    ⟨hp, hq, _, hLq_pos, hF₀_cd, hF₀_lip, hF_cd, hF_lip, hh_conv, _⟩
  have hα0 : 0 ≤ α := hα.1
  have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hlhs_le_lag :
      compositeObj F₀ h x_next ≤
        subproblemLagrangian F₀ h F p q M_p M M_q x_next x_curr u_next := by
    have htay := hF₀_lip.hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hp hF₀_cd
      x_curr x_next
    have h1 : F₀ x_next - Optimization.highOrderTaylorPoly F₀ p x_curr x_next ≤
        (L_p / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) := (abs_le.mp htay).2
    have h2 : (L_p / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) ≤
        (M_p / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) := by gcongr
    have hM_nn : 0 ≤ (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) := by positivity
    have hsum0 : ∑ i : Fin m, u_next i * mtaConModel (F i) q (M_q i) x_next x_curr = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcomp i
    rw [compositeObj_apply, subproblemLagrangian_apply, hsum0, add_zero, mtaObjModel_def]
    linarith
  let y : E := α • xStar + (1 - α) • x_curr
  have hy_sub : y - x_curr = α • (xStar - x_curr) := by
    dsimp only [y]
    rw [sub_smul, one_smul, smul_sub]; abel
  have hy_norm : ‖y - x_curr‖ = α * ‖x_curr - xStar‖ := by
    rw [hy_sub, norm_smul, Real.norm_of_nonneg hα0, norm_sub_rev]
  have htay0_y := hF₀_lip.hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hp hF₀_cd
    x_curr y
  have hmta0_le : mtaObjModel F₀ p q M_p M y x_curr + h y ≤
      compositeObj F₀ h y + mtaConvexD1 p L_p M_p * ‖y - x_curr‖ ^ (p + 1) +
        (M / ((q + 1).factorial : ℝ)) * ‖y - x_curr‖ ^ (q + 1) := by
    have hlow : Optimization.highOrderTaylorPoly F₀ p x_curr y - F₀ y ≤
        (L_p / ((p + 1).factorial : ℝ)) * ‖y - x_curr‖ ^ (p + 1) := by
      linarith [(abs_le.mp htay0_y).1]
    rw [mtaObjModel_def, compositeObj_apply, mtaConvexD1_def, add_div]
    linarith
  have hobj_conv : compositeObj F₀ h y ≤
      α * compositeObj F₀ h xStar + (1 - α) * compositeObj F₀ h x_curr := by
    have hc0 := hF₀_conv.2 (Set.mem_univ xStar) (Set.mem_univ x_curr) hα0 hα1 (add_sub_cancel α 1)
    have hch := hh_conv.2 (Set.mem_univ xStar) (Set.mem_univ x_curr) hα0 hα1 (add_sub_cancel α 1)
    dsimp only [y]
    simp only [compositeObj_apply]
    simp only [smul_eq_mul] at hc0 hch
    linarith
  have hcon_sum_le : ∑ i : Fin m, u_next i * mtaConModel (F i) q (M_q i) y x_curr ≤
      ((∑ i : Fin m, C_u * (M_q i + L_q i)) / ((q + 1).factorial : ℝ)) *
        ‖y - x_curr‖ ^ (q + 1) := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htayi := (hF_lip i).hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hq
      (hF_cd i) x_curr y
    have hlow : Optimization.highOrderTaylorPoly (F i) q x_curr y - F i y ≤
        (L_q i / ((q + 1).factorial : ℝ)) * ‖y - x_curr‖ ^ (q + 1) := by
      linarith [(abs_le.mp htayi).1]
    have hFi_nonpos : F i y ≤ 0 :=
      mem_feasibleSet_iff.mp (convex_feasibleSet_of_convexOn hF_conv hxStar hx_curr hα0 hα1
        (add_sub_cancel α 1)) i
    have hmod_le : mtaConModel (F i) q (M_q i) y x_curr ≤
        ((M_q i + L_q i) / ((q + 1).factorial : ℝ)) * ‖y - x_curr‖ ^ (q + 1) := by
      rw [mtaConModel_def, add_div]; linarith
    have h1 := mul_le_mul_of_nonneg_left hmod_le (hu_nn i)
    have h2 : u_next i * (((M_q i + L_q i) / ((q + 1).factorial : ℝ)) * ‖y - x_curr‖ ^ (q + 1)) ≤
        (C_u * (M_q i + L_q i) / ((q + 1).factorial : ℝ)) * ‖y - x_curr‖ ^ (q + 1) := by
      have hnn : 0 ≤ ((M_q i + L_q i) / ((q + 1).factorial : ℝ)) * ‖y - x_curr‖ ^ (q + 1) := by
        have := hMq i; have := hLq_pos i; positivity
      exact (mul_le_mul_of_nonneg_right (hCu i) hnn).trans_eq (by ring)
    exact h1.trans h2
  have hlag_y := (hlhs_le_lag.trans (hlag_min y))
  rw [subproblemLagrangian_apply] at hlag_y
  have hcomb : compositeObj F₀ h x_next ≤
      α * compositeObj F₀ h xStar + (1 - α) * compositeObj F₀ h x_curr +
        mtaConvexD1 p L_p M_p * ‖y - x_curr‖ ^ (p + 1) +
        mtaConvexD2 q M C_u L_q M_q * ‖y - x_curr‖ ^ (q + 1) := by
    rw [mtaConvexD2_def, add_div, add_mul]
    linarith [hlag_y, hmta0_le, hobj_conv, hcon_sum_le]
  refine hcomb.trans_eq ?_
  rw [hy_norm, mul_pow, mul_pow]
  ring

private def risingProd (r t : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (r + 1), ((t + j : ℕ) : ℝ)

private lemma risingProd_zero (r : ℕ) : risingProd r 0 = 0 := by
  unfold risingProd
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos r)) ?_
  simp

private lemma risingProd_succ_pos (r t : ℕ) : 0 < risingProd r (t + 1) := by
  unfold risingProd
  exact Finset.prod_pos fun j _ ↦ by exact_mod_cast (by omega : 0 < t + 1 + j)

private lemma risingProd_succ_sub (r t : ℕ) :
    risingProd r (t + 1) - risingProd r t =
      ((r + 1 : ℕ) : ℝ) * ∏ j ∈ Finset.range r, ((t + 1 + j : ℕ) : ℝ) := by
  unfold risingProd
  rw [Finset.prod_range_succ, Finset.prod_range_succ']
  have hshift : (∏ j ∈ Finset.range r, ((t + (j + 1) : ℕ) : ℝ)) =
      ∏ j ∈ Finset.range r, ((t + 1 + j : ℕ) : ℝ) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 1; omega
  rw [hshift]
  push_cast
  ring

private lemma risingProd_succ_le_pow (r t : ℕ) :
    risingProd r (t + 1) ≤ ((t + 1 + r : ℕ) : ℝ) ^ (r + 1) := by
  unfold risingProd
  calc ∏ j ∈ Finset.range (r + 1), ((t + 1 + j : ℕ) : ℝ)
      ≤ ∏ _j ∈ Finset.range (r + 1), ((t + 1 + r : ℕ) : ℝ) := by
        gcongr with j hj
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        omega
    _ = ((t + 1 + r : ℕ) : ℝ) ^ (r + 1) := by rw [Finset.prod_const, Finset.card_range]

private lemma pow_le_risingProd (r k : ℕ) :
    (k : ℝ) ^ (r + 1) ≤ risingProd r k := by
  unfold risingProd
  calc (k : ℝ) ^ (r + 1)
      = ∏ _j ∈ Finset.range (r + 1), (k : ℝ) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range (r + 1), ((k + j : ℕ) : ℝ) := by
        gcongr with j _
        exact Nat.le_add_right k j

private lemma sublinear_rate_from_alpha_rec {Δ : ℕ → ℝ} {r : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hΔ_nn : ∀ t, 0 ≤ Δ t)
    (hrec : ∀ t, ∀ α ∈ Set.Icc (0 : ℝ) 1, Δ (t + 1) ≤ (1 - α) * Δ t + α ^ (r + 1) * K)
    {k : ℕ} (hk : 1 ≤ k) :
    Δ k ≤ (((r + 1 : ℕ) : ℝ) ^ (r + 1) * K) / (k : ℝ) ^ r := by
  have hstep : ∀ t : ℕ, risingProd r (t + 1) * Δ (t + 1) - risingProd r t * Δ t ≤
      ((r + 1 : ℕ) : ℝ) ^ (r + 1) * K := fun t ↦ by
    let α : ℝ := ((r + 1 : ℕ) : ℝ) / ((t + 1 + r : ℕ) : ℝ)
    have hden_pos : (0 : ℝ) < ((t + 1 + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t + 1 + r)
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hden_pos.le,
        div_le_one_of_le₀ (by exact_mod_cast (by omega : r + 1 ≤ t + 1 + r)) hden_pos.le⟩
    have hA_pos : 0 < risingProd r (t + 1) := risingProd_succ_pos r t
    have hα_eq : α = (risingProd r (t + 1) - risingProd r t) / risingProd r (t + 1) := by
      rw [risingProd_succ_sub]
      unfold risingProd
      rw [Finset.prod_range_succ]
      have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.range r, ((t + 1 + j : ℕ) : ℝ) :=
        Finset.prod_pos fun j _ ↦ by exact_mod_cast (by omega : 0 < t + 1 + j)
      dsimp only [α]
      field_simp [hden_pos.ne', hprod_pos.ne']
    have h1mα : (1 - α) * risingProd r (t + 1) = risingProd r t := by
      rw [hα_eq]
      field_simp [hA_pos.ne']
      ring
    have hmul := mul_le_mul_of_nonneg_left (hrec t α hα_mem) hA_pos.le
    have hpow_le : risingProd r (t + 1) * (α ^ (r + 1) * K) ≤
        ((r + 1 : ℕ) : ℝ) ^ (r + 1) * K := by
      dsimp only [α]
      rw [div_pow]
      have h1 : risingProd r (t + 1) * (((r + 1 : ℕ) : ℝ) ^ (r + 1) /
            ((t + 1 + r : ℕ) : ℝ) ^ (r + 1)) ≤
          ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by
        rw [mul_div_assoc', div_le_iff₀ (pow_pos hden_pos (r + 1)), mul_comm]
        exact mul_le_mul_of_nonneg_left (risingProd_succ_le_pow r t) (by positivity)
      exact (by ring_nf : risingProd r (t + 1) * (((r + 1 : ℕ) : ℝ) ^ (r + 1) /
          ((t + 1 + r : ℕ) : ℝ) ^ (r + 1) * K) =
        (risingProd r (t + 1) * (((r + 1 : ℕ) : ℝ) ^ (r + 1) /
          ((t + 1 + r : ℕ) : ℝ) ^ (r + 1))) * K) ▸
        mul_le_mul_of_nonneg_right h1 hK
    have hexp : risingProd r (t + 1) * ((1 - α) * Δ t + α ^ (r + 1) * K) =
        risingProd r t * Δ t + risingProd r (t + 1) * (α ^ (r + 1) * K) := by
      calc risingProd r (t + 1) * ((1 - α) * Δ t + α ^ (r + 1) * K)
          = ((1 - α) * risingProd r (t + 1)) * Δ t + risingProd r (t + 1) * (α ^ (r + 1) * K) := by
            ring
        _ = risingProd r t * Δ t + risingProd r (t + 1) * (α ^ (r + 1) * K) := by rw [h1mα]
    linarith
  have htele : ∀ N : ℕ, risingProd r N * Δ N - risingProd r 0 * Δ 0 =
      ∑ t ∈ Finset.range N, (risingProd r (t + 1) * Δ (t + 1) - risingProd r t * Δ t) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range k) ↦ hstep t
  rw [← htele k, risingProd_zero, zero_mul, sub_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ r := pow_pos hk_pos r
  have hprod_lb : (k : ℝ) * ((k : ℝ) ^ r * Δ k) ≤ risingProd r k * Δ k := by
    have h1 := mul_le_mul_of_nonneg_right (pow_le_risingProd r k) (hΔ_nn k)
    rwa [pow_succ', mul_assoc] at h1
  have hcancel : (k : ℝ) ^ r * Δ k ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1) * K :=
    le_of_mul_le_mul_left (hprod_lb.trans hsum) hk_pos
  rw [le_div_iff₀ hpow_pos]
  linarith

/-- Explicit constant-parameterized global sublinear convergence rate `O(k^{-min(p, q)})` in
function values for convex moving Taylor approximations, establishing both the sharper
`((min p q + 1)^(min p q + 1) * (D₁ * (2D)^(p + 1) + D₂ * (2D)^(q + 1))) / k^(min p q)` bound and
the `2 * max((p + 1)^(p + 1), (q + 1)^(q + 1))` bound for all `k ≥ 1`. -/
theorem mta_convex_sublinear_rate_of_bounds {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M C_u D : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {xStar : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hMp : L_p ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i)
    (hu_nn : ∀ k i, 0 ≤ u (k + 1) i) (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u)
    (hD : ∀ k, ‖x k‖ ≤ D) (hxStar_D : ‖xStar‖ ≤ D)
    (hfeas : ∀ k, x k ∈ feasibleSet F) (hxStar : xStar ∈ feasibleSet F)
    (hxStar_min : ∀ y ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h y)
    (hcomp : ∀ k i, u (k + 1) i * mtaConModel (F i) q (M_q i) (x (k + 1)) (x k) = 0)
    (hlag_min : ∀ k y,
      subproblemLagrangian F₀ h F p q M_p M M_q (x (k + 1)) (x k) (u (k + 1)) ≤
        subproblemLagrangian F₀ h F p q M_p M M_q y (x k) (u (k + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    let D₁ := mtaConvexD1 p L_p M_p
    let D₂ := mtaConvexD2 q M C_u L_q M_q
    compositeObj F₀ h (x k) - compositeObj F₀ h xStar ≤
      (((min p q + 1 : ℕ) : ℝ) ^ (min p q + 1) *
        (D₁ * (2 * D) ^ (p + 1) + D₂ * (2 * D) ^ (q + 1))) / (k : ℝ) ^ min p q ∧
    compositeObj F₀ h (x k) - compositeObj F₀ h xStar ≤
      (2 * max (((p + 1 : ℕ) : ℝ) ^ (p + 1)) (((q + 1 : ℕ) : ℝ) ^ (q + 1)) *
        (D₁ * (2 * D) ^ (p + 1) + D₂ * (2 * D) ^ (q + 1))) / (k : ℝ) ^ min p q := by
  dsimp only
  set D₁ := mtaConvexD1 p L_p M_p
  set D₂ := mtaConvexD2 q M C_u L_q M_q
  set K := D₁ * (2 * D) ^ (p + 1) + D₂ * (2 * D) ^ (q + 1)
  have hLp_pos := (hasSmoothData_iff.mp hsmooth).2.2.1
  have hLq_pos := (hasSmoothData_iff.mp hsmooth).2.2.2.1
  have hD₁_nn : 0 ≤ D₁ := mtaConvexD1_nonneg hLp_pos.le (hLp_pos.le.trans hMp)
  have hD₂_nn : 0 ≤ D₂ := mtaConvexD2_nonneg hM hCu_nn (fun i ↦ (hLq_pos i).le) hMq
  have hD_nn : 0 ≤ D := (norm_nonneg (x 0)).trans (hD 0)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let Δ : ℕ → ℝ := fun t ↦ compositeObj F₀ h (x t) - compositeObj F₀ h xStar
  have hΔ_nn : ∀ t, 0 ≤ Δ t := fun t ↦ sub_nonneg.mpr (hxStar_min (x t) (hfeas t))
  have hrec : ∀ t, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Δ (t + 1) ≤ (1 - α) * Δ t + α ^ (min p q + 1) * K := by
    intro t α hα
    have hone := mta_convex_one_step_bound hsmooth hF₀_conv hF_conv hMp hM hMq
      (hu_nn t) (hCu t) (hfeas t) hxStar (hcomp t) (hlag_min t) hα
    have hdist : ‖x t - xStar‖ ≤ 2 * D :=
      (norm_sub_le _ _).trans ((add_le_add (hD t) hxStar_D).trans_eq (by ring))
    have hp1 : ‖x t - xStar‖ ^ (p + 1) ≤ (2 * D) ^ (p + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hdist (p + 1)
    have hq1 : ‖x t - xStar‖ ^ (q + 1) ≤ (2 * D) ^ (q + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hdist (q + 1)
    have hα_p : α ^ (p + 1) ≤ α ^ (min p q + 1) :=
      pow_le_pow_of_le_one hα.1 hα.2 (Nat.add_le_add_right (Nat.min_le_left p q) 1)
    have hα_q : α ^ (q + 1) ≤ α ^ (min p q + 1) :=
      pow_le_pow_of_le_one hα.1 hα.2 (Nat.add_le_add_right (Nat.min_le_right p q) 1)
    have ht1 : α ^ (p + 1) * D₁ * ‖x t - xStar‖ ^ (p + 1) ≤
        α ^ (min p q + 1) * (D₁ * (2 * D) ^ (p + 1)) := by
      calc α ^ (p + 1) * D₁ * ‖x t - xStar‖ ^ (p + 1)
          = α ^ (p + 1) * (D₁ * ‖x t - xStar‖ ^ (p + 1)) := by ring
        _ ≤ α ^ (min p q + 1) * (D₁ * (2 * D) ^ (p + 1)) :=
            mul_le_mul hα_p (mul_le_mul_of_nonneg_left hp1 hD₁_nn)
              (mul_nonneg hD₁_nn (pow_nonneg (norm_nonneg _) _)) (pow_nonneg hα.1 _)
    have ht2 : α ^ (q + 1) * D₂ * ‖x t - xStar‖ ^ (q + 1) ≤
        α ^ (min p q + 1) * (D₂ * (2 * D) ^ (q + 1)) := by
      calc α ^ (q + 1) * D₂ * ‖x t - xStar‖ ^ (q + 1)
          = α ^ (q + 1) * (D₂ * ‖x t - xStar‖ ^ (q + 1)) := by ring
        _ ≤ α ^ (min p q + 1) * (D₂ * (2 * D) ^ (q + 1)) :=
            mul_le_mul hα_q (mul_le_mul_of_nonneg_left hq1 hD₂_nn)
              (mul_nonneg hD₂_nn (pow_nonneg (norm_nonneg _) _)) (pow_nonneg hα.1 _)
    dsimp only [Δ, K]
    linarith
  have hsharp := sublinear_rate_from_alpha_rec hK_nn hΔ_nn hrec hk
  refine ⟨hsharp, hsharp.trans ?_⟩
  have hmax_le : ((min p q + 1 : ℕ) : ℝ) ^ (min p q + 1) ≤
      2 * max (((p + 1 : ℕ) : ℝ) ^ (p + 1)) (((q + 1 : ℕ) : ℝ) ^ (q + 1)) := by
    have h1 : ((min p q + 1 : ℕ) : ℝ) ^ (min p q + 1) ≤
        max (((p + 1 : ℕ) : ℝ) ^ (p + 1)) (((q + 1 : ℕ) : ℝ) ^ (q + 1)) := by
      rcases min_cases p q with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hmax_nn : 0 ≤ max (((p + 1 : ℕ) : ℝ) ^ (p + 1)) (((q + 1 : ℕ) : ℝ) ^ (q + 1)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmax_le hK_nn) (by positivity)

/-- End-to-end global sublinear convergence rate `O(k^{-min(p, q)})` in function values on a
finite-dimensional real inner product space when `F₀` and all `F i` are convex, `HasSmoothData`,
`HasFeasibleBoundedSublevels`, and `HasMFCQ` hold, `(p : ℝ) * L_p ≤ M_p`, `0 < M`,
`(q : ℝ) * L_q i ≤ M_q i`, `x 0 ∈ feasibleSet F`, and every `x (k + 1)` globally minimizes the
convex regularized Taylor subproblem at `x k`. -/
theorem mta_convex_sublinear_rate [FiniteDimensional ℝ E] {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M : ℝ} {L_q M_q : Fin m → ℝ} {x : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hmfcq : HasMFCQ F)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hx0 : x 0 ∈ feasibleSet F)
    (hMp : (p : ℝ) * L_p ≤ M_p) (hM : 0 < M) (hMq : ∀ i, (q : ℝ) * L_q i ≤ M_q i)
    (hx_sub_feas : ∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F q M_q (x k))
    (hx_sub_min : ∀ k, ∀ y ∈ mtaSubproblemFeasibleSet F q M_q (x k),
      mtaObjModel F₀ p q M_p M (x (k + 1)) (x k) + h (x (k + 1)) ≤
        mtaObjModel F₀ p q M_p M y (x k) + h y) :
    ∃ (xStar : E) (D C_u : ℝ),
      xStar ∈ feasibleSet F ∧
      (∀ y ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h y) ∧
      (∃ ΛStar ∈ convexSubdiff h xStar,
        ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫) ∧
      0 < D ∧ 0 < C_u ∧
      (∀ k, x k ∈ feasibleSet F) ∧
      (∀ k, ‖x k‖ ≤ D) ∧ ‖xStar‖ ≤ D ∧
      (∀ k, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        compositeObj F₀ h (x (k + 1)) ≤
          α * compositeObj F₀ h xStar + (1 - α) * compositeObj F₀ h (x k) +
            α ^ (p + 1) * mtaConvexD1 p L_p M_p * ‖x k - xStar‖ ^ (p + 1) +
            α ^ (q + 1) * mtaConvexD2 q M C_u L_q M_q * ‖x k - xStar‖ ^ (q + 1)) ∧
      (∀ k, 1 ≤ k →
        let D₁ := mtaConvexD1 p L_p M_p
        let D₂ := mtaConvexD2 q M C_u L_q M_q
        compositeObj F₀ h (x k) - compositeObj F₀ h xStar ≤
          (((min p q + 1 : ℕ) : ℝ) ^ (min p q + 1) *
            (D₁ * (2 * D) ^ (p + 1) + D₂ * (2 * D) ^ (q + 1))) / (k : ℝ) ^ min p q ∧
        compositeObj F₀ h (x k) - compositeObj F₀ h xStar ≤
          (2 * max (((p + 1 : ℕ) : ℝ) ^ (p + 1)) (((q + 1 : ℕ) : ℝ) ^ (q + 1)) *
            (D₁ * (2 * D) ^ (p + 1) + D₂ * (2 * D) ^ (q + 1))) / (k : ℝ) ^ min p q) := by
  rcases hasSmoothData_iff.mp hsmooth with
    ⟨hp, hq, hLp_pos, hLq_pos, hF₀_cd, hF₀_lip, hF_cd, hF_lip, _, _⟩
  have hMp_le : L_p ≤ M_p := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    nlinarith
  have hMq_le : ∀ i, L_q i ≤ M_q i := fun i ↦ by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith [hLq_pos i, hMq i]
  have hMq_nn : ∀ i, 0 ≤ M_q i := fun i ↦ (hLq_pos i).le.trans (hMq_le i)
  have hfeas : ∀ k, x k ∈ feasibleSet F := fun k ↦ by
    cases k with
    | zero => exact hx0
    | succ t =>
      exact mtaSubproblemFeasibleSet_subset_feasibleSet hq hF_cd hF_lip hMq_le (x t)
        (hx_sub_feas t)
  have hkkt_all : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)) ∧
      ∃ (u_next : Fin m → ℝ) (Λ_next : E),
        (∀ i, 0 ≤ u_next i) ∧
        (∀ i, u_next i * mtaConModel (F i) q (M_q i) (x (k + 1)) (x k) = 0) ∧
        (∀ y : E, subproblemLagrangian F₀ h F p q M_p M M_q (x (k + 1)) (x k) u_next ≤
          subproblemLagrangian F₀ h F p q M_p M M_q y (x k) u_next) ∧
        Λ_next ∈ convexSubdiff h (x (k + 1)) ∧
        ∇ (fun y ↦ mtaObjModel F₀ p q M_p M y (x k)) (x (k + 1)) + Λ_next +
          ∑ i : Fin m, u_next i •
            ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y (x k)) (x (k + 1)) = 0 ∧
        IsMTAApproxKKT F₀ h F p q M_p M M_q 0 0 0 (x k) (x (k + 1)) u_next Λ_next := fun k ↦
    exists_subproblem_kkt_and_lagrangian_min_of_convex hsmooth hF₀_conv hF_conv hMp hM.le hMq
      hmfcq (hfeas k) (hx_sub_feas k) (hx_sub_min k)
  let u : ℕ → Fin m → ℝ := fun k ↦
    match k with
    | 0 => 0
    | t + 1 => Classical.choose (hkkt_all t).2
  let Λ : ℕ → E := fun k ↦
    match k with
    | 0 => 0
    | t + 1 => Classical.choose (Classical.choose_spec (hkkt_all t).2)
  have hu_spec := fun t ↦ Classical.choose_spec (Classical.choose_spec (hkkt_all t).2)
  have hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)) := fun k ↦ (hkkt_all k).1
  have hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q 0 0 0 (x k) (x (k + 1)) (u (k + 1))
      (Λ (k + 1)) := fun k ↦ (hu_spec k).2.2.2.2.2
  have hMq0 : ∀ i, L_q i + 0 ≤ M_q i := fun i ↦ by simpa using hMq_le i
  obtain ⟨_, _, hsublvl, _, hbdd_range, _, ⟨F_inf, _, hFinf_le⟩⟩ :=
    mta_iterates_feasible_bounded hsmooth hsub hx0 hMp_le hM.le le_rfl hMq0 hdesc hakkt
  have hsum_q : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ (q + 1)) := by
    let c : ℝ := M / ((q + 1).factorial : ℝ)
    have hc_pos : 0 < c := div_pos hM (by positivity)
    refine summable_of_sum_range_le (fun _ ↦ by positivity)
      (c := (compositeObj F₀ h (x 0) - F_inf) / c) fun N ↦ ?_
    rw [le_div_iff₀ hc_pos, mul_comm, Finset.mul_sum]
    have hle : ∀ t ∈ Finset.range N,
        c * ‖x (t + 1) - x t‖ ^ (q + 1) ≤
          compositeObj F₀ h (x t) - compositeObj F₀ h (x (t + 1)) := fun t _ ↦ by
      have hst := mta_descent_step hp hF₀_cd hF₀_lip (hdesc t)
      have hnn : 0 ≤ ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ (p + 1) := by
        have : 0 ≤ M_p - L_p := sub_nonneg.mpr hMp_le
        positivity
      dsimp only [c]; linarith
    have htele : ∀ n : ℕ, ∑ t ∈ Finset.range n,
        (compositeObj F₀ h (x t) - compositeObj F₀ h (x (t + 1))) =
        compositeObj F₀ h (x 0) - compositeObj F₀ h (x n) := by
      intro n; induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    exact (Finset.sum_le_sum hle).trans ((htele N).le.trans (sub_le_sub_left (hFinf_le N) _))
  have hstep_zero := tendsto_step_norm_zero_of_summable_pow hsum_q
  obtain ⟨C_u, hCu_pos, hCu_sum, _⟩ :=
    mta_multipliers_bounded hsmooth hmfcq hfeas hstep_zero hbdd_range hakkt
  have hu_nn : ∀ k i, 0 ≤ u (k + 1) i := fun k ↦ (hu_spec k).1
  have hCu_i : ∀ k i, u (k + 1) i ≤ C_u := fun k i ↦
    (Finset.single_le_sum (fun j _ ↦ hu_nn k j) (Finset.mem_univ i)).trans (hCu_sum k)
  obtain ⟨xStar, hxStar_feas, hxStar_min, hfo⟩ :=
    exists_optimal_and_first_order_of_convex hsmooth hsub hF_conv
  obtain ⟨R, hR⟩ := ((hasFeasibleBoundedSublevels_iff.mp hsub).2 (x 0) hx0).subset_closedBall 0
  let D : ℝ := max R 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hD_sub : ∀ y ∈ sublevelSet F₀ h F (x 0), ‖y‖ ≤ D := fun y hy ↦ by
    have hmem := hR hy
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 1)
  have hD_iter : ∀ k, ‖x k‖ ≤ D := fun k ↦ hD_sub (x k) (hsublvl k)
  have hxStar_D : ‖xStar‖ ≤ D :=
    hD_sub xStar (mem_sublevelSet_iff.mpr ⟨hxStar_feas, hxStar_min (x 0) hx0⟩)
  exact ⟨xStar, D, C_u, hxStar_feas, hxStar_min, hfo, hD_pos, hCu_pos, hfeas, hD_iter, hxStar_D,
    fun k α hα ↦ mta_convex_one_step_bound hsmooth hF₀_conv hF_conv hMp_le hM.le hMq_nn
      (hu_nn k) (hCu_i k) (hfeas k) hxStar_feas (hu_spec k).2.1 (hu_spec k).2.2.1 hα,
    fun k hk ↦ mta_convex_sublinear_rate_of_bounds hsmooth hF₀_conv hF_conv hMp_le hM.le hMq_nn
      hu_nn hCu_i hCu_pos.le hD_iter hxStar_D hfeas hxStar_feas hxStar_min
      (fun t ↦ (hu_spec t).2.1) (fun t ↦ (hu_spec t).2.2.1) hk⟩

end SublinearRate

end Papers.arxiv_2402_15022
