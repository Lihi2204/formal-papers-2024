module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2410_14811.FunctionInterp
import Papers.arxiv_2410_14811.SetInterpolationSuff

/-!
# Smooth Function Interpolation as a Set-Interpolation Limit

Formalization of Section 3 of `Interpolation.tex` and
Appendix A.1 of
`Appendix.tex` from `arXiv:2410.14811`:
1. Exact `O(η^2)` algebraic expansion and `η → 0+` convergence from `qHatSet (η^2 * μ) (η^2 * L)` on
   rescaled epigraph data `(η⁻¹ • x_i, η • g_i, f_i)` to `qHatFunc μ L` for `0 ≤ μ < L`
   (`Lem:SetFuncConditionsEta`).
2. Dominance `(epiQuadUB f g x L y : EReal) ≤ epiBallUB f g x L y` (with equality iff `y = x`),
   equivalence between smooth-ball inclusion in `epiSet`, `epiBallUB`, and `IsEpiSmooth`, and the
   implication that every `L`-smooth convex function is `L`-epismooth.
3. Equivalence between `F_{0, L}` function interpolability and `C_{0, η^2 L, ∞}` epigraph set
   interpolability for all `η > 0` (`Thm:SetFuncInterp_Smooth`, plus its homothety counterpart at
   `C_{0, L, ∞}`), asymptotic necessity for `0 ≤ μ < L`, and failure of all-`η` equivalence for
   `0 < μ < L`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_14811

section EpigraphHelpers

private lemma epigraph_ext {α β : Type*} {p q : WithLp 2 (α × β)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma epigraphNormal_ne_zero {E : Type*} [NormedAddCommGroup E] (g : E) :
    (WithLp.toLp 2 (g, (-1 : ℝ)) : WithLp 2 (E × ℝ)) ≠ 0 := fun h ↦ by
  have hsnd : (-1 : ℝ) = 0 := congrArg (fun p : WithLp 2 (E × ℝ) ↦ p.snd) h; norm_num at hsnd

private lemma norm_epigraphNormal {E : Type*} [NormedAddCommGroup E] (g : E) :
    ‖(WithLp.toLp 2 (g, (-1 : ℝ)) : WithLp 2 (E × ℝ))‖ = Real.sqrt (‖g‖ ^ 2 + 1) := by
  have hsq : ‖(WithLp.toLp 2 (g, (-1 : ℝ)) : WithLp 2 (E × ℝ))‖ ^ 2 = ‖g‖ ^ 2 + 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma inv_sqrt_eta_sub_one (η : ℝ) {G : ℝ} (hG : 0 ≤ G) :
    let s := Real.sqrt (η ^ 2 * G + 1)
    1 / s - 1 = -η ^ 2 * (G / (s * (s + 1))) := by
  intro s
  have hs_sq : s ^ 2 = η ^ 2 * G + 1 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs1_pos : 0 < s + 1 := by linarith
  field_simp [hs_pos.ne', hs1_pos.ne']; linear_combination -hs_sq

private lemma tau_sub_half_sq (η : ℝ) {G : ℝ} (hG : 0 ≤ G) :
    let s := Real.sqrt (η ^ 2 * G + 1)
    G / (s * (s + 1)) - G / 2 = -η ^ 2 * (G ^ 2 * (s + 2) / (2 * s * (s + 1) ^ 2)) := by
  intro s
  have hs_sq : s ^ 2 = η ^ 2 * G + 1 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs1_pos : 0 < s + 1 := by linarith
  field_simp [hs_pos.ne', hs1_pos.ne']; linear_combination -G * (s + 2) * hs_sq

private lemma unitVec_mem_normalCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : Set V} {z v : V} (hv : v ∈ Optimization.normalCone C z) :
    unitVec v ∈ Optimization.normalCone C z :=
  ⟨hv.1, fun p hp ↦ by
    rw [unitVec_def, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (hv.2 p hp)⟩

private lemma mem_frontier_of_unit_normal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {C : Set V} (hC_cl : IsClosed C) {z n : V}
    (hn : n ∈ Optimization.normalCone C z) (hn1 : ‖n‖ = 1) : z ∈ frontier C := by
  refine ⟨hC_cl.closure_eq.symm ▸ hn.1, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hp : z + (ε / 2) • n ∈ C := hb <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hε).le, hn1, mul_one]; exact half_lt_self hε
  have hineq := hn.2 _ hp
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1] at hineq
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma unitVec_epigraphNormal (g : E) :
    unitVec (WithLp.toLp 2 (g, (-1 : ℝ)) : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 ((1 / Real.sqrt (‖g‖ ^ 2 + 1)) • g, -1 / Real.sqrt (‖g‖ ^ 2 + 1)) := by
  rw [unitVec_def, norm_epigraphNormal]; exact epigraph_ext (by simp [one_div]) (by simp [neg_div])

private lemma norm_unit_epigraph (g : E) :
    ‖(WithLp.toLp 2 ((1 / Real.sqrt (‖g‖ ^ 2 + 1)) • g,
      -1 / Real.sqrt (‖g‖ ^ 2 + 1)) : WithLp 2 (E × ℝ))‖ = 1 := by
  rw [← unitVec_epigraphNormal]; exact norm_unitVec (epigraphNormal_ne_zero g)

private lemma norm_sq_sub_norm_sq (a b : E) :
    ‖a‖ ^ 2 - ‖b‖ ^ 2 = ⟪a + b, a - b⟫_ℝ := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

end EpigraphHelpers

section EpigraphQuadraticForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unified expression for `qHatSet μ L` across all `0 ≤ μ < L` (avoiding the `μ = 0` vs `μ > 0`
branch by expanding `(1 / γ) ^ 2 - ‖d + (1 / γ) • n_i‖ ^ 2` with `‖n_i‖ = 1`). -/
theorem qHatSet_eq_unified {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    qHatSet μ L xi gi fi xj gj fj =
      let si := Real.sqrt (‖gi‖ ^ 2 + 1); let sj := Real.sqrt (‖gj‖ ^ 2 + 1)
      let zi : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xi, fi)
      let zj : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xj, fj)
      let ni : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / si) • gi, -1 / si)
      let nj : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / sj) • gj, -1 / sj)
      let γ := μ / (1 - μ / L)
      ⟪ni, (zi - (1 / L) • ni) - (zj - (1 / L) • nj)⟫_ℝ -
        (γ / 2) * ‖(zj - (1 / L) • nj) - (zi - (1 / L) • ni)‖ ^ 2 := by
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  rw [qHatSet_def]; dsimp only
  rcases hμ.eq_or_lt with rfl | hμpos
  · simp
  · simp only [hμpos.ne', ↓reduceIte]
    set si : ℝ := Real.sqrt (‖gi‖ ^ 2 + 1); set sj : ℝ := Real.sqrt (‖gj‖ ^ 2 + 1)
    set zi : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xi, fi)
    set zj : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xj, fj)
    set ni : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / si) • gi, -1 / si)
    set nj : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / sj) • gj, -1 / sj)
    set γ : ℝ := μ / (1 - μ / L)
    have h1m : 0 < 1 - μ / L := sub_pos.2 ((div_lt_one hL).2 hμL)
    have hγpos : 0 < γ := div_pos hμpos h1m
    have hinv_μ : 1 / μ = 1 / L + 1 / γ := by
      dsimp only [γ]; field_simp [hμpos.ne', hL.ne', h1m.ne']; ring
    set d : WithLp 2 (E × ℝ) := (zj - (1 / L) • nj) - (zi - (1 / L) • ni)
    have hvec : (zj - (1 / L) • nj) - (zi - (1 / μ) • ni) = d + (1 / γ) • ni := by
      dsimp only [d]; rw [hinv_μ, add_smul]; abel
    have hnsq : ‖d + (1 / γ) • ni‖ ^ 2 = ‖d‖ ^ 2 + 2 * (1 / γ) * ⟪ni, d⟫_ℝ + (1 / γ) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hγpos.le),
        norm_unit_epigraph gi, mul_one, real_inner_smul_right, real_inner_comm d ni]
      ring
    have hneg : ⟪ni, (zi - (1 / L) • ni) - (zj - (1 / L) • nj)⟫_ℝ = -⟪ni, d⟫_ℝ := by
      rw [show (zi - (1 / L) • ni) - (zj - (1 / L) • nj) = -d by dsimp only [d]; abel,
        inner_neg_right]
    rw [hvec, hnsq, hneg]; field_simp [hγpos.ne']; ring

/-- Homogeneity relation between `(x / η, η g, f)` at `(η^2 μ, η^2 L)` and `(η x, η g, η^2 f)` at
`(μ, L)` for `0 ≤ μ < L` and `η ≠ 0`. -/
theorem qHatSet_homothety_eq {μ L η : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) (hη : η ≠ 0)
    (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    (1 / η ^ 2) * qHatSet μ L (η • xi) (η • gi) (η ^ 2 * fi) (η • xj) (η • gj) (η ^ 2 * fj) =
      qHatSet (η ^ 2 * μ) (η ^ 2 * L) (η⁻¹ • xi) (η • gi) fi (η⁻¹ • xj) (η • gj) fj := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  rw [qHatSet_eq_unified hμ hμL,
    qHatSet_eq_unified (mul_nonneg hη2.le hμ) (mul_lt_mul_of_pos_left hμL hη2)]; dsimp only
  set si : ℝ := Real.sqrt (‖η • gi‖ ^ 2 + 1); set sj : ℝ := Real.sqrt (‖η • gj‖ ^ 2 + 1)
  set ni : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / si) • (η • gi), -1 / si)
  set nj : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / sj) • (η • gj), -1 / sj)
  set dη : WithLp 2 (E × ℝ) :=
    (WithLp.toLp 2 (η⁻¹ • xj, fj) - (1 / (η ^ 2 * L)) • nj) -
      (WithLp.toLp 2 (η⁻¹ • xi, fi) - (1 / (η ^ 2 * L)) • ni)
  have hd_scale : (WithLp.toLp 2 (η • xj, η ^ 2 * fj) - (1 / L) • nj) -
      (WithLp.toLp 2 (η • xi, η ^ 2 * fi) - (1 / L) • ni) = (η ^ 2) • dη := by
    refine epigraph_ext ?_ ?_
    · change (η • xj - (1 / L) • ((1 / sj) • (η • gj))) -
          (η • xi - (1 / L) • ((1 / si) • (η • gi))) =
        (η ^ 2) • ((η⁻¹ • xj - (1 / (η ^ 2 * L)) • ((1 / sj) • (η • gj))) -
          (η⁻¹ • xi - (1 / (η ^ 2 * L)) • ((1 / si) • (η • gi))))
      simp only [smul_sub, smul_smul]
      rw [show η ^ 2 * η⁻¹ = η by field_simp [hη],
        show η ^ 2 * (1 / (η ^ 2 * L) * (1 / sj * η)) = 1 / L * (1 / sj * η) by
          field_simp [hη, hL.ne'],
        show η ^ 2 * (1 / (η ^ 2 * L) * (1 / si * η)) = 1 / L * (1 / si * η) by
          field_simp [hη, hL.ne']]
    · change (η ^ 2 * fj - (1 / L) * (-1 / sj)) - (η ^ 2 * fi - (1 / L) * (-1 / si)) =
        η ^ 2 * ((fj - (1 / (η ^ 2 * L)) * (-1 / sj)) - (fi - (1 / (η ^ 2 * L)) * (-1 / si)))
      field_simp [hη, hL.ne']
  have hd_neg : (WithLp.toLp 2 (η • xi, η ^ 2 * fi) - (1 / L) • ni) -
      (WithLp.toLp 2 (η • xj, η ^ 2 * fj) - (1 / L) • nj) =
      (η ^ 2) • ((WithLp.toLp 2 (η⁻¹ • xi, fi) - (1 / (η ^ 2 * L)) • ni) -
        (WithLp.toLp 2 (η⁻¹ • xj, fj) - (1 / (η ^ 2 * L)) • nj)) := by
    rw [show (WithLp.toLp 2 (η • xi, η ^ 2 * fi) - (1 / L) • ni) -
        (WithLp.toLp 2 (η • xj, η ^ 2 * fj) - (1 / L) • nj) = -((η ^ 2) • dη) by
      rw [← hd_scale]; abel, ← smul_neg]
    congr 1; dsimp only [dη]; abel
  have hγ_scale : (η ^ 2 * μ) / (1 - (η ^ 2 * μ) / (η ^ 2 * L)) = η ^ 2 * (μ / (1 - μ / L)) := by
    rw [mul_div_mul_left μ L hη2.ne', mul_div_assoc]
  rw [hd_scale, hd_neg, hγ_scale, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hη2.le, mul_pow]
  field_simp [hη2.ne']

/-- Explicit continuous remainder `c(x, g, f, μ, L, η)` in Lemma `Lem:SetFuncConditionsEta`. -/
noncomputable def qHatSetRescaledRem (μ L : ℝ) (xi gi : E) (fi : ℝ)
    (xj gj : E) (fj : ℝ) (η : ℝ) : ℝ :=
  let si := Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1); let sj := Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1)
  let τi := ‖gi‖ ^ 2 / (si * (si + 1)); let τj := ‖gj‖ ^ 2 / (sj * (sj + 1))
  let σi := ‖gi‖ ^ 4 * (si + 2) / (2 * si * (si + 1) ^ 2)
  let σj := ‖gj‖ ^ 4 * (sj + 2) / (2 * sj * (sj + 1) ^ 2)
  let u := (xi - xj) - (1 / (L * si)) • gi + (1 / (L * sj)) • gj
  let u0 := (xi - xj) - (1 / L) • (gi - gj); let du := (τi / L) • gi - (τj / L) • gj
  let B := (fi - fj) + (τj - τi) / L; let dB := (σi - σj) / L; let γ := μ / (1 - μ / L)
  ⟪gi, du⟫_ℝ - τi * (⟪gi, u⟫_ℝ - B) - dB - (γ / 2) * ⟪u + u0, du⟫_ℝ - (γ / 2) * B ^ 2

/-- Definitional unfolding of `qHatSetRescaledRem`. -/
theorem qHatSetRescaledRem_def (μ L : ℝ) (xi gi : E) (fi : ℝ)
    (xj gj : E) (fj : ℝ) (η : ℝ) :
    qHatSetRescaledRem μ L xi gi fi xj gj fj η =
      (let si := Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1); let sj := Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1)
       let τi := ‖gi‖ ^ 2 / (si * (si + 1)); let τj := ‖gj‖ ^ 2 / (sj * (sj + 1))
       let σi := ‖gi‖ ^ 4 * (si + 2) / (2 * si * (si + 1) ^ 2)
       let σj := ‖gj‖ ^ 4 * (sj + 2) / (2 * sj * (sj + 1) ^ 2)
       let u := (xi - xj) - (1 / (L * si)) • gi + (1 / (L * sj)) • gj
       let u0 := (xi - xj) - (1 / L) • (gi - gj); let du := (τi / L) • gi - (τj / L) • gj
       let B := (fi - fj) + (τj - τi) / L; let dB := (σi - σj) / L; let γ := μ / (1 - μ / L)
       ⟪gi, du⟫_ℝ - τi * (⟪gi, u⟫_ℝ - B) - dB -
         (γ / 2) * ⟪u + u0, du⟫_ℝ - (γ / 2) * B ^ 2) := by rfl

/-- **Lemma `Lem:SetFuncConditionsEta` (exact `O(η^2)` algebraic decomposition)**:
for any `0 ≤ μ < L` and `η ≠ 0`, `qHatSet` on the rescaled data `(η⁻¹ • x, η • g, f)` with
parameters `(η^2 * μ, η^2 * L)` decomposes into `qHatFunc μ L` plus `η^2 * qHatSetRescaledRem`. -/
theorem qHatSet_rescaled_eq_qHatFunc_add_sq_mul {μ L η : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ < L) (hη : η ≠ 0) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    qHatSet (η ^ 2 * μ) (η ^ 2 * L) (η⁻¹ • xi) (η • gi) fi (η⁻¹ • xj) (η • gj) fj =
      qHatFunc μ L xi gi fi xj gj fj +
        η ^ 2 * qHatSetRescaledRem μ L xi gi fi xj gj fj η := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  have h1m : 0 < 1 - μ / L := sub_pos.2 ((div_lt_one hL).2 hμL)
  rw [qHatSet_eq_unified (mul_nonneg hη2.le hμ) (mul_lt_mul_of_pos_left hμL hη2),
    qHatSetRescaledRem_def]; dsimp only
  have hnorm_gi : ‖η • gi‖ ^ 2 = η ^ 2 * ‖gi‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hnorm_gj : ‖η • gj‖ ^ 2 = η ^ 2 * ‖gj‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_gi, hnorm_gj]
  set si : ℝ := Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1); set sj : ℝ := Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1)
  have hsi_pos : 0 < si := Real.sqrt_pos.2 (by positivity)
  have hsj_pos : 0 < sj := Real.sqrt_pos.2 (by positivity)
  set τi : ℝ := ‖gi‖ ^ 2 / (si * (si + 1)); set τj : ℝ := ‖gj‖ ^ 2 / (sj * (sj + 1))
  set σi : ℝ := ‖gi‖ ^ 4 * (si + 2) / (2 * si * (si + 1) ^ 2)
  set σj : ℝ := ‖gj‖ ^ 4 * (sj + 2) / (2 * sj * (sj + 1) ^ 2)
  set u : E := (xi - xj) - (1 / (L * si)) • gi + (1 / (L * sj)) • gj
  set u0 : E := (xi - xj) - (1 / L) • (gi - gj); set du : E := (τi / L) • gi - (τj / L) • gj
  set B : ℝ := (fi - fj) + (τj - τi) / L
  set B0 : ℝ := (fi - fj) + (‖gj‖ ^ 2 / 2 - ‖gi‖ ^ 2 / 2) / L
  set dB : ℝ := (σi - σj) / L; set γ : ℝ := μ / (1 - μ / L)
  have hsi_inv : 1 / si - 1 = -η ^ 2 * τi := inv_sqrt_eta_sub_one η (sq_nonneg ‖gi‖)
  have hsj_inv : 1 / sj - 1 = -η ^ 2 * τj := inv_sqrt_eta_sub_one η (sq_nonneg ‖gj‖)
  have hτi_sub : τi - ‖gi‖ ^ 2 / 2 = -η ^ 2 * σi := by
    have h := tau_sub_half_sq η (sq_nonneg ‖gi‖); dsimp only at h; rwa [← pow_mul] at h
  have hτj_sub : τj - ‖gj‖ ^ 2 / 2 = -η ^ 2 * σj := by
    have h := tau_sub_half_sq η (sq_nonneg ‖gj‖); dsimp only at h; rwa [← pow_mul] at h
  set ni : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / si) • (η • gi), -1 / si)
  set nj : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / sj) • (η • gj), -1 / sj)
  set diff : WithLp 2 (E × ℝ) :=
    (WithLp.toLp 2 (η⁻¹ • xi, fi) - (1 / (η ^ 2 * L)) • ni) -
      (WithLp.toLp 2 (η⁻¹ • xj, fj) - (1 / (η ^ 2 * L)) • nj)
  have hdiff_fst : diff.fst = η⁻¹ • u := by
    change (η⁻¹ • xi - (1 / (η ^ 2 * L)) • ((1 / si) • (η • gi))) -
        (η⁻¹ • xj - (1 / (η ^ 2 * L)) • ((1 / sj) • (η • gj))) =
      η⁻¹ • ((xi - xj) - (1 / (L * si)) • gi + (1 / (L * sj)) • gj)
    simp only [smul_add, smul_sub, smul_smul]
    have hc1 : 1 / (η ^ 2 * L) * (1 / si * η) = η⁻¹ * (1 / (L * si)) := by
      field_simp [hη, hL.ne', hsi_pos.ne']
    have hc2 : 1 / (η ^ 2 * L) * (1 / sj * η) = η⁻¹ * (1 / (L * sj)) := by
      field_simp [hη, hL.ne', hsj_pos.ne']
    rw [hc1, hc2]; abel
  have hdiff_snd : diff.snd = B := by
    change (fi - (1 / (η ^ 2 * L)) * (-1 / si)) - (fj - (1 / (η ^ 2 * L)) * (-1 / sj)) =
      (fi - fj) + (τj - τi) / L
    have h1 : 1 / si = 1 - η ^ 2 * τi := by linarith
    have h2 : 1 / sj = 1 - η ^ 2 * τj := by linarith
    rw [neg_div si 1, neg_div sj 1, h1, h2]
    field_simp [hη2.ne', hL.ne']; ring
  have hinner_term : ⟪ni, diff⟫_ℝ = (1 / si) * (⟪gi, u⟫_ℝ - B) := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, hdiff_fst, hdiff_snd]
    change ⟪(1 / si) • (η • gi), η⁻¹ • u⟫_ℝ + ⟪-1 / si, B⟫_ℝ = (1 / si) * (⟪gi, u⟫_ℝ - B)
    rw [smul_smul, real_inner_smul_left, real_inner_smul_right, RCLike.inner_apply, conj_trivial]
    field_simp [hη, hsi_pos.ne']; ring
  have hγ_eta : (η ^ 2 * μ) / (1 - (η ^ 2 * μ) / (η ^ 2 * L)) = η ^ 2 * γ := by
    rw [mul_div_mul_left μ L hη2.ne', mul_div_assoc]
  have hnorm_term :
      ‖(WithLp.toLp 2 (η⁻¹ • xj, fj) - (1 / (η ^ 2 * L)) • nj) -
        (WithLp.toLp 2 (η⁻¹ • xi, fi) - (1 / (η ^ 2 * L)) • ni)‖ ^ 2 =
        (η ^ 2)⁻¹ * ‖u‖ ^ 2 + B ^ 2 := by
    rw [show (WithLp.toLp 2 (η⁻¹ • xj, fj) - (1 / (η ^ 2 * L)) • nj) -
        (WithLp.toLp 2 (η⁻¹ • xi, fi) - (1 / (η ^ 2 * L)) • ni) = -diff by dsimp only [diff]; abel,
      norm_neg, WithLp.prod_norm_sq_eq_of_L2, hdiff_fst, hdiff_snd,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.norm_eq_abs, sq_abs]
  rw [hinner_term, hγ_eta, hnorm_term]
  have hphi_eta :
      (1 / si) * (⟪gi, u⟫_ℝ - B) - (η ^ 2 * γ / 2) * ((η ^ 2)⁻¹ * ‖u‖ ^ 2 + B ^ 2) =
        (1 / si) * (⟪gi, u⟫_ℝ - B) - (γ / 2) * ‖u‖ ^ 2 - η ^ 2 * (γ / 2) * B ^ 2 := by
    field_simp [hη2.ne']; ring
  rw [hphi_eta]
  have hu_diff : u - u0 = η ^ 2 • du := by
    dsimp only [u, u0, du]
    have hc1 : -(1 / (L * si)) + 1 / L = η ^ 2 * (τi / L) := by
      have h1 : -(1 / (L * si)) + 1 / L = -(1 / L) * (1 / si - 1) := by
        field_simp [hL.ne', hsi_pos.ne']; ring
      rw [h1, hsi_inv]; ring
    have hc2 : 1 / (L * sj) - 1 / L = -(η ^ 2 * (τj / L)) := by
      have h1 : 1 / (L * sj) - 1 / L = (1 / L) * (1 / sj - 1) := by
        field_simp [hL.ne', hsj_pos.ne']
      rw [h1, hsj_inv]; ring
    calc ((xi - xj) - (1 / (L * si)) • gi + (1 / (L * sj)) • gj) -
          ((xi - xj) - (1 / L) • (gi - gj))
        = (-(1 / (L * si)) + 1 / L) • gi + (1 / (L * sj) - 1 / L) • gj := by module
      _ = (η ^ 2 * (τi / L)) • gi + (-(η ^ 2 * (τj / L))) • gj := by rw [hc1, hc2]
      _ = η ^ 2 • ((τi / L) • gi - (τj / L) • gj) := by module
  have hB_diff : B - B0 = η ^ 2 * dB := by
    dsimp only [B, B0, dB]
    have h1 : ((fi - fj) + (τj - τi) / L) - ((fi - fj) + (‖gj‖ ^ 2 / 2 - ‖gi‖ ^ 2 / 2) / L) =
        ((τj - ‖gj‖ ^ 2 / 2) - (τi - ‖gi‖ ^ 2 / 2)) / L := by ring
    rw [h1, hτj_sub, hτi_sub]; ring
  have hnorm_u_diff : ‖u‖ ^ 2 - ‖u0‖ ^ 2 = η ^ 2 * ⟪u + u0, du⟫_ℝ := by
    rw [norm_sq_sub_norm_sq u u0, hu_diff, real_inner_smul_right]
  have hphi0 : ⟪gi, u0⟫_ℝ - B0 - (γ / 2) * ‖u0‖ ^ 2 = qHatFunc μ L xi gi fi xj gj fj := by
    rw [qHatFunc_def]; dsimp only [u0, B0, γ]
    have hu0_sq : ‖(xi - xj) - (1 / L) • (gi - gj)‖ ^ 2 =
        ‖xi - xj‖ ^ 2 - (2 / L) * ⟪gi - gj, xi - xj⟫_ℝ + (1 / L ^ 2) * ‖gi - gj‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, real_inner_comm (xi - xj) (gi - gj)]
      ring
    have hinner_u0 : ⟪gi, (xi - xj) - (1 / L) • (gi - gj)⟫_ℝ =
        -⟪gi, xj - xi⟫_ℝ - (1 / L) * (‖gi‖ ^ 2 - ⟪gi, gj⟫_ℝ) := by
      simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [hu0_sq, hinner_u0, norm_sub_sq_real gi gj]
    field_simp [hL.ne', h1m.ne']; ring
  have hgi_diff : ⟪gi, u⟫_ℝ - ⟪gi, u0⟫_ℝ = η ^ 2 * ⟪gi, du⟫_ℝ := by
    rw [← inner_sub_right, hu_diff, real_inner_smul_right]
  linear_combination
    hsi_inv * (⟪gi, u⟫_ℝ - B) + hgi_diff - hB_diff - (γ / 2) * hnorm_u_diff + hphi0

/-- Continuity of the rescaled remainder `qHatSetRescaledRem` across all `η ∈ ℝ`. -/
theorem continuous_qHatSetRescaledRem (μ L : ℝ) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    Continuous (qHatSetRescaledRem μ L xi gi fi xj gj fj) := by
  rw [funext (qHatSetRescaledRem_def μ L xi gi fi xj gj fj)]
  dsimp only
  have hsi : Continuous fun η : ℝ ↦ Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1) :=
    (((continuous_id.pow 2).mul continuous_const).add continuous_const).sqrt
  have hsj : Continuous fun η : ℝ ↦ Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1) :=
    (((continuous_id.pow 2).mul continuous_const).add continuous_const).sqrt
  have hsi_ne : ∀ η : ℝ, Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1) ≠ 0 :=
    fun _ ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have hsj_ne : ∀ η : ℝ, Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1) ≠ 0 :=
    fun _ ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have hsi1_ne : ∀ η : ℝ, Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1) + 1 ≠ 0 :=
    fun η ↦ by linarith [Real.sqrt_nonneg (η ^ 2 * ‖gi‖ ^ 2 + 1)]
  have hsj1_ne : ∀ η : ℝ, Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1) + 1 ≠ 0 :=
    fun η ↦ by linarith [Real.sqrt_nonneg (η ^ 2 * ‖gj‖ ^ 2 + 1)]
  have hτi : Continuous fun η : ℝ ↦
      ‖gi‖ ^ 2 / (Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1) * (Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1) + 1)) :=
    continuous_const.div (hsi.mul (hsi.add continuous_const))
      fun η ↦ mul_ne_zero (hsi_ne η) (hsi1_ne η)
  have hτj : Continuous fun η : ℝ ↦
      ‖gj‖ ^ 2 / (Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1) * (Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1) + 1)) :=
    continuous_const.div (hsj.mul (hsj.add continuous_const))
      fun η ↦ mul_ne_zero (hsj_ne η) (hsj1_ne η)
  have hσi : Continuous fun η : ℝ ↦
      ‖gi‖ ^ 4 * (Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1) + 2) /
        (2 * Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1) * (Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1) + 1) ^ 2) :=
    (continuous_const.mul (hsi.add continuous_const)).div
      ((continuous_const.mul hsi).mul ((hsi.add continuous_const).pow 2))
      fun η ↦ mul_ne_zero (mul_ne_zero two_ne_zero (hsi_ne η)) (pow_ne_zero 2 (hsi1_ne η))
  have hσj : Continuous fun η : ℝ ↦
      ‖gj‖ ^ 4 * (Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1) + 2) /
        (2 * Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1) * (Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1) + 1) ^ 2) :=
    (continuous_const.mul (hsj.add continuous_const)).div
      ((continuous_const.mul hsj).mul ((hsj.add continuous_const).pow 2))
      fun η ↦ mul_ne_zero (mul_ne_zero two_ne_zero (hsj_ne η)) (pow_ne_zero 2 (hsj1_ne η))
  have hLsi : Continuous fun η : ℝ ↦ 1 / (L * Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1)) := by
    by_cases hL0 : L = 0
    · subst hL0; simp only [zero_mul, div_zero]; exact continuous_const
    · exact continuous_const.div (continuous_const.mul hsi) fun η ↦ mul_ne_zero hL0 (hsi_ne η)
  have hLsj : Continuous fun η : ℝ ↦ 1 / (L * Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1)) := by
    by_cases hL0 : L = 0
    · subst hL0; simp only [zero_mul, div_zero]; exact continuous_const
    · exact continuous_const.div (continuous_const.mul hsj) fun η ↦ mul_ne_zero hL0 (hsj_ne η)
  have hu : Continuous fun η : ℝ ↦
      (xi - xj) - (1 / (L * Real.sqrt (η ^ 2 * ‖gi‖ ^ 2 + 1))) • gi +
        (1 / (L * Real.sqrt (η ^ 2 * ‖gj‖ ^ 2 + 1))) • gj :=
    (continuous_const.sub (hLsi.smul continuous_const)).add (hLsj.smul continuous_const)
  have hdu := ((hτi.div_const L).smul (continuous_const : Continuous fun _ : ℝ ↦ gi)).sub
    ((hτj.div_const L).smul (continuous_const : Continuous fun _ : ℝ ↦ gj))
  have hB := (continuous_const : Continuous fun _ : ℝ ↦ fi - fj).add ((hτj.sub hτi).div_const L)
  have hdB := (hσi.sub hσj).div_const L
  exact (((((continuous_const : Continuous fun _ : ℝ ↦ gi).inner hdu).sub
    (hτi.mul (((continuous_const : Continuous fun _ : ℝ ↦ gi).inner hu).sub hB))).sub hdB).sub
    (continuous_const.mul
      ((hu.add (continuous_const : Continuous fun _ : ℝ ↦
        (xi - xj) - (1 / L) • (gi - gj))).inner hdu))).sub
    (continuous_const.mul (hB.pow 2))

/-- Quantitative `O(η^2)` bound on `[−1, 1] \ {0}` for the set-to-function quadratic gap. -/
theorem exists_abs_qHatSet_rescaled_sub_qHatFunc_le_mul_sq {μ L : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ < L) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ η : ℝ, η ≠ 0 → |η| ≤ 1 →
      |qHatSet (η ^ 2 * μ) (η ^ 2 * L) (η⁻¹ • xi) (η • gi) fi (η⁻¹ • xj) (η • gj) fj -
        qHatFunc μ L xi gi fi xj gj fj| ≤ M * η ^ 2 := by
  obtain ⟨η₀, -, hmax⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.2 zero_le_one)
    (continuous_qHatSetRescaledRem μ L xi gi fi xj gj fj).abs.continuousOn
  refine ⟨|qHatSetRescaledRem μ L xi gi fi xj gj fj η₀|, abs_nonneg _, fun η hη hle ↦ ?_⟩
  rw [qHatSet_rescaled_eq_qHatFunc_add_sq_mul hμ hμL hη, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (sq_nonneg η), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hmax (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)) (sq_nonneg η)

/-- **Lemma `Lem:SetFuncConditionsEta`** (`Appendix.tex`, Section A.1):
for any `0 ≤ μ < L`, the difference between the rescaled epigraph set-interpolation form
`qHatSet (η^2 * μ) (η^2 * L) (η⁻¹ • xi) (η • gi) fi (η⁻¹ • xj) (η • gj) fj` and
`qHatFunc μ L xi gi fi xj gj fj` tends to `0` as `η → 0+`. -/
theorem qHatSet_rescaled_sub_qHatFunc_tendsto_zero {μ L : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ < L) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    Tendsto (fun η : ℝ ↦
        qHatSet (η ^ 2 * μ) (η ^ 2 * L) (η⁻¹ • xi) (η • gi) fi (η⁻¹ • xj) (η • gj) fj -
          qHatFunc μ L xi gi fi xj gj fj)
      (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous fun η : ℝ ↦ η ^ 2 * qHatSetRescaledRem μ L xi gi fi xj gj fj η :=
    (continuous_id.pow 2).mul (continuous_qHatSetRescaledRem μ L xi gi fi xj gj fj)
  have htend0 : Tendsto (fun η : ℝ ↦
      η ^ 2 * qHatSetRescaledRem μ L xi gi fi xj gj fj η) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ 2 * qHatSetRescaledRem μ L xi gi fi xj gj fj 0 = 0 := by ring
    simpa only [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine htend0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [qHatSet_rescaled_eq_qHatFunc_add_sq_mul hμ hμL hη.ne', add_sub_cancel_left]

/-- Limit form of `Lem:SetFuncConditionsEta`: `qHatSet` on `(η⁻¹ • x, η • g, f)` at
`(η^2 * μ, η^2 * L)` converges to `qHatFunc μ L` as `η → 0+`. -/
theorem qHatSet_rescaled_tendsto_qHatFunc {μ L : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ < L) (xi gi : E) (fi : ℝ) (xj gj : E) (fj : ℝ) :
    Tendsto (fun η : ℝ ↦
        qHatSet (η ^ 2 * μ) (η ^ 2 * L) (η⁻¹ • xi) (η • gi) fi (η⁻¹ • xj) (η • gj) fj)
      (𝓝[>] 0) (𝓝 (qHatFunc μ L xi gi fi xj gj fj)) := by
  simpa using (qHatSet_rescaled_sub_qHatFunc_tendsto_zero hμ hμL xi gi fi xj gj fj).add
    (tendsto_const_nhds (x := qHatFunc μ L xi gi fi xj gj fj))

end EpigraphQuadraticForms

section EpigraphUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of `epiQuadUB` on the diagonal `y = x`. -/
@[simp] theorem epiQuadUB_self (f : E → ℝ) (g : E → E) (x : E) (L : ℝ) :
    epiQuadUB f g x L x = f x := by simp [epiQuadUB_def]

/-- Evaluation of `epiBallUB` on the diagonal `y = x` for `0 < L`. -/
theorem epiBallUB_self {L : ℝ} (hL : 0 < L) (f : E → ℝ) (g : E → E) (x : E) :
    epiBallUB f g x L x = (f x : EReal) := by
  rw [epiBallUB_def]; dsimp only
  set s : ℝ := Real.sqrt (‖g x‖ ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = ‖g x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hr2 : (1 / L) ^ 2 - ‖x - x + (1 / (L * s)) • g x‖ ^ 2 = (1 / (L * s)) ^ 2 := by
    rw [sub_self, zero_add, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    field_simp [hL.ne', hs_pos.ne']; linear_combination hs_sq
  have hnn : 0 ≤ (1 / (L * s)) ^ 2 := sq_nonneg _
  simp only [hr2, hnn, ↓reduceIte, Real.sqrt_sq (by positivity : 0 ≤ 1 / (L * s)),
    add_sub_cancel_right]

private lemma epiBallUB_rad_sq_diff {L s : ℝ} (hL : 0 < L) {g : E} (d : E)
    (hs : s = Real.sqrt (‖g‖ ^ 2 + 1)) :
    ((1 / L) ^ 2 - ‖d + (1 / (L * s)) • g‖ ^ 2 =
      1 / (L * s) ^ 2 - (2 / (L * s)) * ⟪g, d⟫_ℝ - ‖d‖ ^ 2) ∧
    ((1 / (L * s) - ⟪g, d⟫_ℝ - (L / 2) * ‖d‖ ^ 2) ^ 2 -
      ((1 / L) ^ 2 - ‖d + (1 / (L * s)) • g‖ ^ 2) =
      (1 - 1 / s) * ‖d‖ ^ 2 + (⟪g, d⟫_ℝ + (L / 2) * ‖d‖ ^ 2) ^ 2) := by
  have hs_pos : 0 < s := hs ▸ Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = ‖g‖ ^ 2 + 1 := hs ▸ Real.sq_sqrt (by positivity)
  have hr2_exp : (1 / L) ^ 2 - ‖d + (1 / (L * s)) • g‖ ^ 2 =
      1 / (L * s) ^ 2 - (2 / (L * s)) * ⟪g, d⟫_ℝ - ‖d‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_of_nonneg (by positivity), real_inner_comm d g]
    field_simp [hL.ne', hs_pos.ne']; linear_combination hs_sq
  refine ⟨hr2_exp, ?_⟩
  rw [hr2_exp]; field_simp [hL.ne', hs_pos.ne']; ring

/-- **Epigraphical ball upper bound dominates quadratic upper bound** (`Appendix.tex`, §A.1):
for any `0 < L`, `(epiQuadUB f g x L y : EReal) ≤ epiBallUB f g x L y`. -/
theorem epiQuadUB_le_epiBallUB {L : ℝ} (hL : 0 < L) (f : E → ℝ) (g : E → E) (x y : E) :
    (epiQuadUB f g x L y : EReal) ≤ epiBallUB f g x L y := by
  rw [epiQuadUB_def, epiBallUB_def]; dsimp only
  set s : ℝ := Real.sqrt (‖g x‖ ^ 2 + 1)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖g x‖])
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  obtain ⟨hr2_exp, hsq_diff⟩ := epiBallUB_rad_sq_diff hL (y - x) (rfl : s = _)
  set r2 : ℝ := (1 / L) ^ 2 - ‖y - x + (1 / (L * s)) • g x‖ ^ 2
  by_cases hr2 : 0 ≤ r2
  · simp only [hr2, ↓reduceIte, EReal.coe_le_coe_iff]
    set A : ℝ := 1 / (L * s) - ⟪g x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2
    have hA_pos : 0 < A := by
      have hmul : 0 ≤ (L * s / 2) * r2 := mul_nonneg (by positivity) hr2
      have h2 : A = (L * s / 2) * r2 + 1 / (2 * (L * s)) + (L * (s - 1) / 2) * ‖y - x‖ ^ 2 := by
        dsimp only [A]; rw [hr2_exp]; field_simp [hL.ne', hs_pos.ne']; ring
      have hnn : 0 ≤ (L * (s - 1) / 2) * ‖y - x‖ ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg hL.le (sub_nonneg.2 hs_ge1)) zero_le_two) (sq_nonneg _)
      have hinv_pos : 0 < 1 / (2 * (L * s)) := by positivity
      linarith
    have h1s_nn : 0 ≤ 1 - 1 / s := sub_nonneg.2 ((div_le_one hs_pos).2 hs_ge1)
    have hsq_le : r2 ≤ A ^ 2 := by
      nlinarith [hsq_diff, mul_nonneg h1s_nn (sq_nonneg ‖y - x‖),
        sq_nonneg (⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2)]
    have hsqrt_le : Real.sqrt r2 ≤ A := (Real.sqrt_le_iff).2 ⟨hA_pos.le, hsq_le⟩
    dsimp only [A] at hsqrt_le; linarith
  · simp only [hr2, ↓reduceIte, le_top]

/-- **Strictness characterization of `epiQuadUB ≤ epiBallUB`** (`Appendix.tex`, line 29):
for `0 < L`, `(epiQuadUB f g x L y : EReal) = epiBallUB f g x L y` holds if and only if `y = x`. -/
theorem epiQuadUB_eq_epiBallUB_iff {L : ℝ} (hL : 0 < L) (f : E → ℝ) (g : E → E) (x y : E) :
    (epiQuadUB f g x L y : EReal) = epiBallUB f g x L y ↔ y = x := by
  refine ⟨fun hEq ↦ ?_, fun hxy ↦ by subst hxy; rw [epiQuadUB_self, epiBallUB_self hL]⟩
  rw [epiQuadUB_def, epiBallUB_def] at hEq; dsimp only at hEq
  set s : ℝ := Real.sqrt (‖g x‖ ^ 2 + 1)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖g x‖])
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  obtain ⟨-, hsq_diff⟩ := epiBallUB_rad_sq_diff hL (y - x) (rfl : s = _)
  set r2 : ℝ := (1 / L) ^ 2 - ‖y - x + (1 / (L * s)) • g x‖ ^ 2
  by_cases hr2 : 0 ≤ r2
  · simp only [hr2, ↓reduceIte, EReal.coe_eq_coe_iff] at hEq
    set A : ℝ := 1 / (L * s) - ⟪g x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2
    have hsqrt_eq : Real.sqrt r2 = A := by dsimp only [A]; linarith
    have hr2_A2 : r2 = A ^ 2 := by rw [← hsqrt_eq, Real.sq_sqrt hr2]
    have hzero :
        (1 - 1 / s) * ‖y - x‖ ^ 2 + (⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2) ^ 2 = 0 := by
      linarith [hsq_diff, hr2_A2]
    have h1s_nn : 0 ≤ 1 - 1 / s := sub_nonneg.2 ((div_le_one hs_pos).2 hs_ge1)
    have hterm1 : (1 - 1 / s) * ‖y - x‖ ^ 2 = 0 := by
      nlinarith [mul_nonneg h1s_nn (sq_nonneg ‖y - x‖),
        sq_nonneg (⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2)]
    have hterm2 : ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 = 0 := sq_eq_zero_iff.1 (by linarith)
    by_cases hgx : g x = 0
    · rw [hgx, inner_zero_left, zero_add] at hterm2
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
        ((mul_eq_zero.1 hterm2).resolve_left (by positivity))))
    · have hgt : 1 < s := Real.sqrt_one ▸
        Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos (norm_pos_iff.2 hgx)])
      have h1s_pos : 0 < 1 - 1 / s := sub_pos.2 ((div_lt_one hs_pos).2 hgt)
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
        ((mul_eq_zero.1 hterm1).resolve_left h1s_pos.ne')))
  · simp only [hr2, ↓reduceIte] at hEq
    exact absurd hEq (EReal.coe_ne_top _)

/-- Any subgradient `g ∈ ∂φ(x)` with `φ(x) = fx` yields the epigraph normal
`(g, -1) ∈ N_{epi φ}(x, fx)` (`Appendix.tex`, line 28). -/
theorem epigraphNormal_mem_normalCone_epiSet {φ : E → EReal} {x g : E} {fx : ℝ}
    (hfx : φ x = (fx : EReal)) (hg : g ∈ Optimization.erealSubdifferential φ x) :
    WithLp.toLp 2 (g, (-1 : ℝ)) ∈
      Optimization.normalCone (epiSet φ) (WithLp.toLp 2 (x, fx)) := by
  rw [Optimization.erealSubdifferential_def, TauCeti.mem_subdifferential_iff] at hg
  refine ⟨by rw [mem_epiSet_iff]; exact hfx.le, fun p hp ↦ ?_⟩
  rw [mem_epiSet_iff] at hp
  have hsub := hg.2.2 p.fst
  rw [hfx, innerₗ_apply_apply, real_inner_comm] at hsub
  have hreal : fx + ⟪g, p.fst - x⟫_ℝ ≤ p.snd :=
    EReal.coe_le_coe_iff.1 ((EReal.coe_add fx ⟪g, p.fst - x⟫_ℝ ▸ hsub).trans hp)
  rw [WithLp.prod_inner_apply]
  change ⟪g, p.fst - x⟫_ℝ + ⟪(-1 : ℝ), p.snd - fx⟫_ℝ ≤ 0
  rw [RCLike.inner_apply, conj_trivial]; linarith

/-- Equivalence between the epigraphical smooth-ball inclusion
`closedBall (z - L⁻¹ • n) L⁻¹ ⊆ epiSet φ` at `z = (x, f x)`, `n = unitVec (g x, -1)` and the
global `epiBallUB` inequality `∀ y, φ y ≤ epiBallUB f g x L y` (`EpiSmooth.tex`, line 37). -/
theorem closedBall_subset_epiSet_iff_le_epiBallUB {L : ℝ} (hL : 0 < L)
    (φ : E → EReal) (f : E → ℝ) (g : E → E) (x : E) :
    let s := Real.sqrt (‖g x‖ ^ 2 + 1)
    let z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, f x)
    let n : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((1 / s) • g x, -1 / s)
    Metric.closedBall (z - L⁻¹ • n) L⁻¹ ⊆ epiSet φ ↔
      ∀ y : E, φ y ≤ epiBallUB f g x L y := by
  intro s z n
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hLinv_nn : 0 ≤ L⁻¹ := inv_nonneg.2 hL.le
  have hLs : L⁻¹ * (1 / s) = 1 / (L * s) := by field_simp [hL.ne', hs_pos.ne']
  constructor
  · intro hsub y
    rw [epiBallUB_def]; dsimp only
    set r2 : ℝ := (1 / L) ^ 2 - ‖y - x + (1 / (L * s)) • g x‖ ^ 2
    by_cases hr2 : 0 ≤ r2
    · simp only [hr2, ↓reduceIte]
      set t : ℝ := f x + 1 / (L * s) - Real.sqrt r2
      have hmem : WithLp.toLp 2 (y, t) ∈ Metric.closedBall (z - L⁻¹ • n) L⁻¹ := by
        rw [Metric.mem_closedBall, dist_eq_norm,
          ← sq_le_sq₀ (norm_nonneg _) hLinv_nn, WithLp.prod_norm_sq_eq_of_L2]
        have hfst : (WithLp.toLp 2 (y, t) - (z - L⁻¹ • n)).fst =
            y - x + (1 / (L * s)) • g x := by
          change y - (x - L⁻¹ • ((1 / s) • g x)) = y - x + (1 / (L * s)) • g x
          rw [smul_smul, hLs]; abel
        have hsnd : (WithLp.toLp 2 (y, t) - (z - L⁻¹ • n)).snd = -Real.sqrt r2 := by
          change t - (f x - L⁻¹ * (-1 / s)) = -Real.sqrt r2
          dsimp only [t]; field_simp [hL.ne', hs_pos.ne']; ring
        rw [hfst, hsnd, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt hr2]
        dsimp only [r2]; simp only [one_div]; linarith
      exact mem_epiSet_iff.1 (hsub hmem)
    · simp only [hr2, ↓reduceIte, le_top]
  · intro hub p hp
    rw [mem_epiSet_iff]
    rw [Metric.mem_closedBall, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) hLinv_nn, WithLp.prod_norm_sq_eq_of_L2] at hp
    have hfst : (p - (z - L⁻¹ • n)).fst = p.fst - x + (1 / (L * s)) • g x := by
      change p.fst - (x - L⁻¹ • ((1 / s) • g x)) = p.fst - x + (1 / (L * s)) • g x
      rw [smul_smul, hLs]; abel
    have hsnd : (p - (z - L⁻¹ • n)).snd = p.snd - (f x + 1 / (L * s)) := by
      change p.snd - (f x - L⁻¹ * (-1 / s)) = p.snd - (f x + 1 / (L * s))
      field_simp [hL.ne', hs_pos.ne']; ring
    rw [hfst, hsnd, Real.norm_eq_abs, sq_abs] at hp
    have hub_y := hub p.fst
    rw [epiBallUB_def] at hub_y; dsimp only at hub_y
    set r2 : ℝ := (1 / L) ^ 2 - ‖p.fst - x + (1 / (L * Real.sqrt (‖g x‖ ^ 2 + 1))) • g x‖ ^ 2
    have hsq_le : (p.snd - (f x + 1 / (L * s))) ^ 2 ≤ r2 := by
      change (p.snd - (f x + 1 / (L * s))) ^ 2 ≤ (1 / L) ^ 2 - ‖p.fst - x + (1 / (L * s)) • g x‖ ^ 2
      simp only [one_div] at hp ⊢; linarith
    have hr2 : 0 ≤ r2 := (sq_nonneg _).trans hsq_le
    have habs : |p.snd - (f x + 1 / (L * s))| ≤ Real.sqrt r2 := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
    have ht_le : f x + 1 / (L * Real.sqrt (‖g x‖ ^ 2 + 1)) - Real.sqrt r2 ≤ p.snd := by
      change f x + 1 / (L * s) - Real.sqrt r2 ≤ p.snd
      linarith [neg_le_abs (p.snd - (f x + 1 / (L * s)))]
    simp only [hr2, ↓reduceIte] at hub_y
    exact hub_y.trans (EReal.coe_le_coe_iff.2 ht_le)

private lemma unit_normal_epiSet_coe_eq {f : E → ℝ} {g : E → E}
    (hcv : ConvexOn ℝ univ f) (hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {z n : WithLp 2 (E × ℝ)}
    (hn_cone : n ∈ Optimization.normalCone (epiSet (fun u ↦ (f u : EReal))) z) (hn1 : ‖n‖ = 1) :
    let s := Real.sqrt (‖g z.fst‖ ^ 2 + 1)
    z = WithLp.toLp 2 (z.fst, f z.fst) ∧ n = WithLp.toLp 2 ((1 / s) • g z.fst, -1 / s) := by
  intro s
  have hfz_le : f z.fst ≤ z.snd := EReal.coe_le_coe_iff.1 (mem_epiSet_iff.1 hn_cone.1)
  have hnorm_n : ‖n.fst‖ ^ 2 + n.snd ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn1, one_pow]
    rwa [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at h1
  have hineq : ∀ (y : E) (r : ℝ), f y ≤ r →
      ⟪n.fst, y - z.fst⟫_ℝ + n.snd * (r - z.snd) ≤ 0 := fun y r hyr ↦ by
    have hp : WithLp.toLp 2 (y, r) ∈ epiSet (fun u ↦ (f u : EReal)) :=
      mem_epiSet_iff.2 (EReal.coe_le_coe_iff.2 hyr)
    have h := hn_cone.2 (WithLp.toLp 2 (y, r)) hp
    rw [WithLp.prod_inner_apply] at h
    change ⟪n.fst, y - z.fst⟫_ℝ + ⟪n.snd, r - z.snd⟫_ℝ ≤ 0 at h
    rw [RCLike.inner_apply, conj_trivial] at h; linarith
  have hτ_le : n.snd ≤ 0 := by
    have h := hineq z.fst (z.snd + 1) (by linarith)
    simpa only [sub_self, inner_zero_right, zero_add, add_sub_cancel_left, mul_one] using h
  have hτ_neg : n.snd < 0 := by
    rcases hτ_le.eq_or_lt with hτ0 | hlt
    · exfalso
      have hwf : ‖n.fst‖ ^ 2 = 1 := by rw [hτ0] at hnorm_n; linarith
      have h := hineq (z.fst + n.fst) (f (z.fst + n.fst)) le_rfl
      rw [hτ0, zero_mul, add_zero, add_sub_cancel_left, real_inner_self_eq_norm_sq, hwf] at h
      linarith
    · exact hlt
  have hzsnd : z.snd = f z.fst := by
    have h := hineq z.fst (f z.fst) le_rfl
    simp only [sub_self, inner_zero_right, zero_add] at h
    linarith [nonneg_of_mul_nonpos_right h hτ_neg]
  have hpos_neg : 0 < -n.snd := neg_pos.2 hτ_neg
  have hw_eq_grad : (-n.snd)⁻¹ • n.fst = g z.fst := by
    refine (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      (g := fun _ ↦ g z.fst) hcv (hderiv z.fst)).1 ?_
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff,
      real_inner_smul_left]
    have h := hineq y (f y) le_rfl; rw [hzsnd] at h
    linarith [(inv_mul_le_iff₀ hpos_neg).2 (by linarith : ⟪n.fst, y - z.fst⟫_ℝ ≤
      (-n.snd) * (f y - f z.fst))]
  have hnfst : n.fst = (-n.snd) • g z.fst := by rw [← hw_eq_grad, smul_inv_smul₀ hpos_neg.ne']
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = ‖g z.fst‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hnsnd_val : n.snd = -1 / s := by
    rw [hnfst, norm_smul, mul_pow, Real.norm_of_nonneg hpos_neg.le] at hnorm_n
    have h1 : (-n.snd) ^ 2 * s ^ 2 = 1 := by rw [hs_sq]; linarith
    have h2 : -n.snd * s = 1 := by nlinarith [mul_pos hpos_neg hs_pos]
    field_simp [hs_pos.ne']; linarith
  exact ⟨epigraph_ext rfl hzsnd, epigraph_ext (by rw [hnfst, hnsnd_val]; congr 1; ring) hnsnd_val⟩

/-- **Characterization of epismoothness via `epiBallUB`** (`Appendix.tex`, line 28):
for `0 < L` and any differentiable convex function `f : E → ℝ` with gradient `g`,
`fun u ↦ (f u : EReal)` is `L`-epismooth if and only if
`∀ x y : E, (f y : EReal) ≤ epiBallUB f g x L y`. -/
theorem isEpiSmooth_coe_iff_forall_le_epiBallUB {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hcv : ConvexOn ℝ univ f) (hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsEpiSmooth (ENNReal.ofReal L) (fun u ↦ (f u : EReal)) ↔
      ∀ x y : E, (f y : EReal) ≤ epiBallUB f g x L y := by
  rw [isEpiSmooth_iff, isSmoothSet_iff_of_ne_zero (ENNReal.ofReal_pos.2 hL).ne',
    ENNReal.toReal_ofReal hL.le]
  set C : Set (WithLp 2 (E × ℝ)) := epiSet (fun u ↦ (f u : EReal))
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt
  have hC_ne : C.Nonempty := ⟨WithLp.toLp 2 (0, f 0), mem_epiSet_iff.2 le_rfl⟩
  have hC_cl : IsClosed C := by
    rw [show C = {p : WithLp 2 (E × ℝ) | f p.fst ≤ p.snd} by ext p; simp [C, mem_epiSet_iff]]
    exact isClosed_le (hcont.comp (WithLp.fstL 2 ℝ E ℝ).continuous)
      (WithLp.sndL 2 ℝ E ℝ).continuous
  have hC_cv : Convex ℝ C := fun p hp q hq a b ha hb hab ↦ by
    rw [mem_epiSet_iff, EReal.coe_le_coe_iff] at hp hq ⊢
    exact (hcv.2 trivial trivial ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))
  constructor
  · rintro ⟨-, -, -, hball⟩ x y
    set z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, f x)
    set n : WithLp 2 (E × ℝ) := unitVec (WithLp.toLp 2 (g x, -1))
    have hsub : g x ∈ Optimization.erealSubdifferential (fun u ↦ (f u : EReal)) x := by
      rw [Optimization.erealSubdifferential_def]
      exact (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        (g := g) hcv (hderiv x)).2 rfl
    have hn_cone : n ∈ Optimization.normalCone C z :=
      unitVec_mem_normalCone (epigraphNormal_mem_normalCone_epiSet rfl hsub)
    have hn1 : ‖n‖ = 1 := norm_unitVec (epigraphNormal_ne_zero (g x))
    have hb := hball z (mem_frontier_of_unit_normal hC_cl hn_cone hn1) n hn_cone hn1
    dsimp only [z, n] at hb; rw [unitVec_epigraphNormal] at hb
    exact (closedBall_subset_epiSet_iff_le_epiBallUB hL (fun u ↦ (f u : EReal)) f g x).1 hb y
  · intro hub
    refine ⟨hC_ne, hC_cl, hC_cv, fun z _ n hn hn1 ↦ ?_⟩
    obtain ⟨hz_eq, hn_eq⟩ := unit_normal_epiSet_coe_eq hcv hderiv hn hn1
    rw [hz_eq, hn_eq]
    exact (closedBall_subset_epiSet_iff_le_epiBallUB hL (fun u ↦ (f u : EReal)) f g z.fst).2
      (hub z.fst)

/-- **Every `L`-smooth convex function (`0 < L`) has an `L`-smooth epigraph**
(`Appendix.tex`, lines 36–37, and `EpiSmooth.tex`, line 6): if `f : E → ℝ` is convex with
`L`-Lipschitz gradient `g`, then `fun u ↦ (f u : EReal)` is `L`-epismooth (`IsEpiSmooth`). -/
theorem isEpiSmooth_of_hasLipschitzGrad {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hcv : ConvexOn ℝ univ f) (hLip : TauCeti.HasLipschitzGrad L f g) :
    IsEpiSmooth (ENNReal.ofReal L) (fun u ↦ (f u : EReal)) :=
  (isEpiSmooth_coe_iff_forall_le_epiBallUB hL hcv hLip.hasFDerivAt).2 fun x y ↦
    (EReal.coe_le_coe_iff.2 <| by
      rw [epiQuadUB_def]; exact hLip.apply_le_add_inner_add_div_norm_sq x y).trans
      (epiQuadUB_le_epiBallUB hL f g x y)

private lemma exists_convex_lipschitzGrad_of_inFuncClass [CompleteSpace E]
    {L : ℝ} (hL : 0 < L) {φ : E → EReal} (hφ : InFuncClass 0 (ENNReal.ofReal L) φ) :
    ∃ (f₀ : E → ℝ) (g₀ : E → E),
      φ = (fun u ↦ (f₀ u : EReal)) ∧ ConvexOn ℝ univ f₀ ∧ TauCeti.HasLipschitzGrad L f₀ g₀ := by
  rw [inFuncClass_iff] at hφ
  rcases hφ with ⟨hprop, hlsc, hsc, hsm⟩
  have hsmL : VariationalAnalysis.IsStronglySmoothWith L φ := by
    have h2 := hsm.2.resolve_left (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    rwa [inv_inv, ENNReal.toReal_ofReal hL.le] at h2
  have hfin : ∀ z : E, φ z ≠ ⊥ ∧ φ z ≠ ⊤ := hsmL.1
  have hgrad := ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg hprop hsm.1 hlsc
    hL.le).out 1 2).1 hsmL
  rcases hgrad.2 with ⟨g₀, hLip⟩
  have hconv : ConvexOn ℝ univ (fun z : E ↦ (φ z).toReal) := by
    have hdom : {z : E | φ z ≠ ⊤} = univ := Set.eq_univ_of_forall fun z ↦ (hfin z).2
    have h0 := VariationalAnalysis.isEpsConvex_zero_iff.1 hsc
    rwa [← VariationalAnalysis.isStronglyConvexWith_zero_iff,
      VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hprop.ne_bot, hdom,
      strongConvexOn_zero] at h0
  exact ⟨fun u ↦ (φ u).toReal, g₀,
    funext fun u ↦ (EReal.coe_toReal (hfin u).2 (hfin u).1).symm, hconv, hLip⟩

/-- Every function `φ ∈ F_{0, L}` (`0 < L < ∞`) in a complete inner product space is
`L`-epismooth (`EpiSmooth.tex`, line 6). -/
theorem isEpiSmooth_of_inFuncClass [CompleteSpace E] {L : ℝ} (hL : 0 < L) {φ : E → EReal}
    (hφ : InFuncClass 0 (ENNReal.ofReal L) φ) :
    IsEpiSmooth (ENNReal.ofReal L) φ := by
  obtain ⟨f₀, g₀, rfl, hconv, hLip⟩ := exists_convex_lipschitzGrad_of_inFuncClass hL hφ
  exact isEpiSmooth_of_hasLipschitzGrad hL hconv hLip

end EpigraphUpperBounds

section SetFuncInterpEquivalence

private lemma nontrivial_epigraph {E : Type*} [NormedAddCommGroup E] :
    Nontrivial (WithLp 2 (E × ℝ)) :=
  ⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), fun h ↦ by
    have hsnd : (0 : ℝ) = 1 := congrArg (fun p : WithLp 2 (E × ℝ) ↦ p.snd) h
    norm_num at hsnd⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma finiteDimensional_epigraph [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (WithLp 2 (E × ℝ)) :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm

private lemma isSetInterpolable_epigraph_of_hasLipschitzGrad {ι : Type*} {L : ℝ} (hL : 0 < L)
    {f₀ : E → ℝ} {g₀ : E → E} (hcv : ConvexOn ℝ univ f₀)
    (hLip : TauCeti.HasLipschitzGrad L f₀ g₀) {x g : ι → E} {f : ι → ℝ}
    (hf : ∀ i : ι, f₀ (x i) = f i) (hg : ∀ i : ι, g₀ (x i) = g i) :
    IsSetInterpolable 0 (ENNReal.ofReal L) ⊤
      (fun i ↦ WithLp.toLp 2 (x i, f i)) (fun i ↦ WithLp.toLp 2 (g i, -1))
      Empty.elim Empty.elim := by
  have hepi_sm : IsSmoothSet (ENNReal.ofReal L) (epiSet (fun u ↦ (f₀ u : EReal))) :=
    isEpiSmooth_iff.1 (isEpiSmooth_of_hasLipschitzGrad hL hcv hLip)
  have hepi_sc : IsStronglyConvexSet 0 (epiSet (fun u ↦ (f₀ u : EReal))) := by
    have hsm' := hepi_sm; rw [isSmoothSet_def] at hsm'
    exact isStronglyConvexSet_zero_iff.2 ⟨hsm'.1, hsm'.2.1, hsm'.2.2.1⟩
  rw [isSetInterpolable_iff]
  refine ⟨epiSet (fun u ↦ (f₀ u : EReal)),
    inSetClass_iff.2 ⟨hepi_sc, hepi_sm, Or.inl rfl⟩, fun i ↦ ?_, fun k ↦ Empty.elim k⟩
  have hsub : g₀ (x i) ∈ Optimization.erealSubdifferential (fun u ↦ (f₀ u : EReal)) (x i) := by
    rw [Optimization.erealSubdifferential_def]
    exact (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      (g := g₀) hcv (hLip.hasFDerivAt (x i))).2 rfl
  rw [hg i] at hsub
  exact ⟨mem_epiSet_iff.2 (EReal.coe_le_coe_iff.2 (hf i).le),
    epigraphNormal_mem_normalCone_epiSet (congrArg (fun r : ℝ ↦ (r : EReal)) (hf i)) hsub⟩

/-- Direct smooth-set necessity for epigraph observations (`μ = 0`, arbitrary inner product space):
if `({((x_i, f_i), (g_i, -1))}_{i ∈ ι}, ∅)` is `C_{0, L, ∞}`-interpolable (`0 < L`), then
`0 ≤ qHatSet 0 L (x i) (g i) (f i) (x j) (g j) (f j)` for all `i, j`. -/
theorem qHatSet_zero_nonneg_of_isSetInterpolable {ι : Type*} {L : ℝ} (hL : 0 < L)
    {x g : ι → E} {f : ι → ℝ}
    (hInt : IsSetInterpolable 0 (ENNReal.ofReal L) ⊤
      (fun i ↦ WithLp.toLp 2 (x i, f i)) (fun i ↦ WithLp.toLp 2 (g i, -1))
      Empty.elim Empty.elim) :
    ∀ i j : ι, 0 ≤ qHatSet 0 L (x i) (g i) (f i) (x j) (g j) (f j) := by
  rw [isSetInterpolable_iff] at hInt
  obtain ⟨C, hC_cls, hzv, -⟩ := hInt
  rw [inSetClass_iff] at hC_cls
  have hsm := (isSmoothSet_iff_of_ne_zero (ENNReal.ofReal_pos.2 hL).ne').1 hC_cls.2.1
  rw [ENNReal.toReal_ofReal hL.le] at hsm
  rcases hsm with ⟨-, hC_cl, -, hC_ball⟩
  intro i j
  set zi : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x i, f i)
  set zj : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x j, f j)
  set ni : WithLp 2 (E × ℝ) := unitVec (WithLp.toLp 2 (g i, -1))
  set nj : WithLp 2 (E × ℝ) := unitVec (WithLp.toLp 2 (g j, -1))
  have hni1 : ‖ni‖ = 1 := norm_unitVec (epigraphNormal_ne_zero (g i))
  have hnj1 : ‖nj‖ = 1 := norm_unitVec (epigraphNormal_ne_zero (g j))
  have hni_cone : ni ∈ Optimization.normalCone C zi :=
    unitVec_mem_normalCone ⟨(hzv i).1, (hzv i).2.2⟩
  have hnj_cone : nj ∈ Optimization.normalCone C zj :=
    unitVec_mem_normalCone ⟨(hzv j).1, (hzv j).2.2⟩
  have hp_mem : zj - L⁻¹ • nj + L⁻¹ • ni ∈ C :=
    hC_ball zj (mem_frontier_of_unit_normal hC_cl hnj_cone hnj1) nj hnj_cone hnj1 <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hL.le), hni1, mul_one]
  have hineq := hni_cone.2 _ hp_mem
  have hneg : ⟪ni, (zi - L⁻¹ • ni) - (zj - L⁻¹ • nj)⟫_ℝ =
      -⟪ni, (zj - L⁻¹ • nj + L⁻¹ • ni) - zi⟫_ℝ := by rw [← inner_neg_right]; congr 1; abel
  have hge : 0 ≤ ⟪ni, (zi - L⁻¹ • ni) - (zj - L⁻¹ • nj)⟫_ℝ := by linarith
  rw [qHatSet_def]; simp only [↓reduceIte, one_div]
  dsimp only [ni, nj, zi, zj] at hge
  rw [unitVec_epigraphNormal, unitVec_epigraphNormal] at hge
  simpa only [one_div] using hge

/-- **Epigraph set-interpolation characterization (`Appendix.tex`, line 16)**:
for `0 ≤ μ < L` on a finite-dimensional real inner product space `E`,
`({((x_i, f_i), (g_i, -1))}_{i ∈ ι}, ∅)` is `C_{μ, L, ∞}`-interpolable iff
`0 ≤ qHatSet μ L (x i) (g i) (f i) (x j) (g j) (f j)` for all `i, j ∈ ι`. -/
theorem isSetInterpolable_epigraph_iff_qHatSet_nonneg [FiniteDimensional ℝ E]
    {ι : Type*} {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) (x g : ι → E) (f : ι → ℝ) :
    IsSetInterpolable (ENNReal.ofReal μ) (ENNReal.ofReal L) ⊤
      (fun i ↦ WithLp.toLp 2 (x i, f i)) (fun i ↦ WithLp.toLp 2 (g i, -1))
      Empty.elim Empty.elim ↔
      ∀ i j : ι, 0 ≤ qHatSet μ L (x i) (g i) (f i) (x j) (g j) (f j) := by
  have : FiniteDimensional ℝ (WithLp 2 (E × ℝ)) := finiteDimensional_epigraph
  have : Nontrivial (WithLp 2 (E × ℝ)) := nontrivial_epigraph
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  have hβ₀ : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  have hαβ : ENNReal.ofReal μ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hμL.le
  rw [isSetInterpolable_iff_interpConditions_of_noSlack hβ₀ hαβ
    (fun i ↦ epigraphNormal_ne_zero (g i)) (fun k ↦ Empty.elim k) (Or.inl rfl)
    (Or.inr (Or.inr inferInstance)) (Or.inr le_top), interpConditions_def]
  have hrSm : (ENNReal.ofReal L)⁻¹.toReal = 1 / L := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hL.le, one_div]
  have hγ_ne_top : effGamma (ENNReal.ofReal μ) (ENNReal.ofReal L) ≠ ⊤ := by
    rcases hμ.eq_or_lt with rfl | hμpos
    · rw [ENNReal.ofReal_zero, effGamma_zero hβ₀]; exact ENNReal.zero_ne_top
    · rw [effGamma_def, ne_eq, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
      exact ENNReal.inv_lt_inv.2 ((ENNReal.ofReal_lt_ofReal_iff hL).2 hμL)
  have hγ_toReal : (effGamma (ENNReal.ofReal μ) (ENNReal.ofReal L)).toReal = μ / (1 - μ / L) := by
    rcases hμ.eq_or_lt with rfl | hμpos
    · rw [ENNReal.ofReal_zero, effGamma_zero hβ₀, ENNReal.toReal_zero, zero_div]
    · rw [effGamma_def, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le (ENNReal.inv_le_inv.2 hαβ)
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hμpos).ne'), ENNReal.toReal_inv,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal hμpos.le, ENNReal.toReal_ofReal hL.le]
      have h1m : 0 < 1 - μ / L := sub_pos.2 ((div_lt_one hL).2 hμL)
      field_simp [hμpos.ne', hL.ne', h1m.ne']
  have hpair_iff : ∀ i j : ι,
      (let n_i : WithLp 2 (E × ℝ) := WithLp.toLp 2
         ((1 / Real.sqrt (‖g i‖ ^ 2 + 1)) • g i, -1 / Real.sqrt (‖g i‖ ^ 2 + 1))
       let n_j : WithLp 2 (E × ℝ) := WithLp.toLp 2
         ((1 / Real.sqrt (‖g j‖ ^ 2 + 1)) • g j, -1 / Real.sqrt (‖g j‖ ^ 2 + 1))
       let c_i : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x i, f i) - (1 / L) • n_i
       let c_j : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x j, f j) - (1 / L) • n_j
       ⟪n_i, c_j - c_i⟫_ℝ + (μ / (1 - μ / L) / 2) * ‖c_i - c_j‖ ^ 2 ≤ 0) ↔
      0 ≤ qHatSet μ L (x i) (g i) (f i) (x j) (g j) (f j) := fun i j ↦ by
    rw [qHatSet_eq_unified hμ hμL]; dsimp only
    set n_i : WithLp 2 (E × ℝ) := WithLp.toLp 2
      ((1 / Real.sqrt (‖g i‖ ^ 2 + 1)) • g i, -1 / Real.sqrt (‖g i‖ ^ 2 + 1))
    set n_j : WithLp 2 (E × ℝ) := WithLp.toLp 2
      ((1 / Real.sqrt (‖g j‖ ^ 2 + 1)) • g j, -1 / Real.sqrt (‖g j‖ ^ 2 + 1))
    set c_i : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x i, f i) - (1 / L) • n_i
    set c_j : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x j, f j) - (1 / L) • n_j
    rw [show ⟪n_i, c_i - c_j⟫_ℝ = -⟪n_i, c_j - c_i⟫_ℝ by rw [← inner_neg_right]; congr 1; abel,
      norm_sub_rev c_j c_i]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨fun ⟨_, hw⟩ i j ↦ ?_, fun hq ↦ ⟨Empty.elim, ?_⟩⟩
  · rw [interpConditionsWith_def] at hw
    have hij := hw.1 i j
    simp only [hγ_ne_top, ↓reduceIte, hrSm, hγ_toReal, unitVec_epigraphNormal] at hij
    exact (hpair_iff i j).1 hij
  · rw [interpConditionsWith_def]
    refine ⟨fun i j ↦ ?_, fun _ k ↦ Empty.elim k, fun k ↦ Empty.elim k, Or.inl rfl⟩
    simp only [hγ_ne_top, ↓reduceIte, hrSm, hγ_toReal, unitVec_epigraphNormal]
    exact (hpair_iff i j).2 (hq i j)

private lemma exists_convex_lipschitzGrad_of_isFuncInterpolable [CompleteSpace E]
    {ι : Type*} {L : ℝ} (hL : 0 < L) {x g : ι → E} {f : ι → ℝ}
    (hFunc : IsFuncInterpolable 0 (ENNReal.ofReal L) x g f) :
    ∃ (f₀ : E → ℝ) (g₀ : E → E), ConvexOn ℝ univ f₀ ∧ TauCeti.HasLipschitzGrad L f₀ g₀ ∧
      (∀ i : ι, f₀ (x i) = f i) ∧ (∀ i : ι, g₀ (x i) = g i) := by
  rw [isFuncInterpolable_iff] at hFunc
  obtain ⟨φ, hφ_cls, hint⟩ := hFunc
  obtain ⟨f₀, g₀, rfl, hconv, hLip⟩ := exists_convex_lipschitzGrad_of_inFuncClass hL hφ_cls
  refine ⟨f₀, g₀, hconv, hLip, fun i ↦ EReal.coe_eq_coe_iff.1 (hint i).1, fun i ↦ ?_⟩
  have hi := (hint i).2; rw [Optimization.erealSubdifferential_def] at hi
  exact ((TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
    (g := fun _ ↦ g₀ (x i)) hconv (hLip.hasFDerivAt (x i))).1 hi).symm

/-- **Theorem 4 (`Thm:SetFuncInterp_Smooth`, `Interpolation.tex` lines 148–151)**:
for `0 < L` in a complete real inner product space `E`, `{(x_i, g_i, f_i)}_{i ∈ ι}` is
`F_{0, L}`-interpolable iff `({((η⁻¹ • x_i, f_i), (η • g_i, -1))}_{i ∈ ι}, ∅)` is
`C_{0, η^2 * L, ∞}`-interpolable for all `η > 0`. -/
theorem isFuncInterpolable_zero_iff_setInterpolable_rescaled [CompleteSpace E]
    {ι : Type*} {L : ℝ} (hL : 0 < L) (x g : ι → E) (f : ι → ℝ) :
    IsFuncInterpolable 0 (ENNReal.ofReal L) x g f ↔
      ∀ η : ℝ, 0 < η →
        IsSetInterpolable 0 (ENNReal.ofReal (η ^ 2 * L)) ⊤
          (fun i ↦ WithLp.toLp 2 (η⁻¹ • x i, f i)) (fun i ↦ WithLp.toLp 2 (η • g i, -1))
          Empty.elim Empty.elim := by
  constructor
  · intro hFunc η hη
    obtain ⟨f₀, g₀, hconv, hLip, hfi, hgi⟩ :=
      exists_convex_lipschitzGrad_of_isFuncInterpolable hL hFunc
    let fHat : E → ℝ := fun u ↦ f₀ (η • u)
    let gHat : E → E := fun u ↦ η • g₀ (η • u)
    have hfHat_cv : ConvexOn ℝ univ fHat :=
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        dsimp only [fHat]; rw [show η • (a • u + b • v) = a • (η • u) + b • (η • v) by module]
        exact hconv.2 trivial trivial ha hb hab⟩
    have hfHat_deriv : ∀ u : E, HasFDerivAt fHat (innerSL ℝ (gHat u)) u := fun u ↦
      (((hLip.hasFDerivAt (η • u)).comp u ((hasFDerivAt_id u).const_smul η)).congr_fderiv <| by
        ext w; simp [gHat])
    have hη2L : 0 < η ^ 2 * L := by positivity
    have hfHat_Lip : TauCeti.HasLipschitzGrad (η ^ 2 * L) fHat gHat :=
      ⟨hη2L.le, hfHat_deriv, fun u v ↦ by
        dsimp only [gHat]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hη.le]
        calc η * ‖g₀ (η • u) - g₀ (η • v)‖
            ≤ η * (L * ‖η • u - η • v‖) := mul_le_mul_of_nonneg_left (hLip.lipschitz _ _) hη.le
          _ = (η ^ 2 * L) * ‖u - v‖ := by
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg hη.le]; ring⟩
    exact isSetInterpolable_epigraph_of_hasLipschitzGrad hη2L hfHat_cv hfHat_Lip
      (fun i ↦ by dsimp only [fHat]; rw [smul_inv_smul₀ hη.ne', hfi i])
      (fun i ↦ by dsimp only [gHat]; rw [smul_inv_smul₀ hη.ne', hgi i])
  · intro hSet
    rw [funcInterp_zero_lt_iff hL]; intro i j
    have hq_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        0 ≤ qHatSet 0 (η ^ 2 * L) (η⁻¹ • x i) (η • g i) (f i) (η⁻¹ • x j) (η • g j) (f j) := by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact qHatSet_zero_nonneg_of_isSetInterpolable (by positivity) (hSet η hη) i j
    have hlim :=
      qHatSet_rescaled_tendsto_qHatFunc (le_refl 0) hL (x i) (g i) (f i) (x j) (g j) (f j)
    simp only [mul_zero] at hlim
    have hq0 := ge_of_tendsto hlim hq_nn
    rw [qHatFunc_zero] at hq0; linarith

/-- Homothety-rescaled counterpart of `Thm:SetFuncInterp_Smooth` keeping `L` fixed:
`{(x_i, g_i, f_i)}` is `F_{0, L}`-interpolable iff `({((η • x_i, η^2 * f_i), (η • g_i, -1))}, ∅)`
is `C_{0, L, ∞}`-interpolable for all `η > 0`. -/
theorem isFuncInterpolable_zero_iff_setInterpolable_homothety [CompleteSpace E]
    {ι : Type*} {L : ℝ} (hL : 0 < L) (x g : ι → E) (f : ι → ℝ) :
    IsFuncInterpolable 0 (ENNReal.ofReal L) x g f ↔
      ∀ η : ℝ, 0 < η →
        IsSetInterpolable 0 (ENNReal.ofReal L) ⊤
          (fun i ↦ WithLp.toLp 2 (η • x i, η ^ 2 * f i)) (fun i ↦ WithLp.toLp 2 (η • g i, -1))
          Empty.elim Empty.elim := by
  constructor
  · intro hFunc η hη
    obtain ⟨f₀, g₀, hconv, hLip, hfi, hgi⟩ :=
      exists_convex_lipschitzGrad_of_isFuncInterpolable hL hFunc
    let fη : E → ℝ := fun u ↦ η ^ 2 * f₀ (η⁻¹ • u)
    let gη : E → E := fun u ↦ η • g₀ (η⁻¹ • u)
    have hfη_cv : ConvexOn ℝ univ fη :=
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        dsimp only [fη]; rw [show η⁻¹ • (a • u + b • v) = a • (η⁻¹ • u) + b • (η⁻¹ • v) by module]
        have hc := hconv.2 (x := η⁻¹ • u) trivial (y := η⁻¹ • v) trivial ha hb hab
        simp only [smul_eq_mul] at hc ⊢; nlinarith⟩
    have hfη_deriv : ∀ u : E, HasFDerivAt fη (innerSL ℝ (gη u)) u := fun u ↦ by
      refine (((hLip.hasFDerivAt (η⁻¹ • u)).comp u
        ((hasFDerivAt_id u).const_smul η⁻¹)).const_mul (η ^ 2)).congr_fderiv ?_
      ext w
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
        id_eq, innerSL_apply_apply, real_inner_smul_right, real_inner_smul_left, smul_eq_mul, gη]
      field_simp [hη.ne']
    have hfη_Lip : TauCeti.HasLipschitzGrad L fη gη :=
      ⟨hL.le, hfη_deriv, fun u v ↦ by
        dsimp only [gη]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hη.le]
        calc η * ‖g₀ (η⁻¹ • u) - g₀ (η⁻¹ • v)‖
            ≤ η * (L * ‖η⁻¹ • u - η⁻¹ • v‖) := mul_le_mul_of_nonneg_left (hLip.lipschitz _ _) hη.le
          _ = L * ‖u - v‖ := by
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
              field_simp [hη.ne']⟩
    exact isSetInterpolable_epigraph_of_hasLipschitzGrad hL hfη_cv hfη_Lip
      (fun i ↦ by dsimp only [fη]; rw [inv_smul_smul₀ hη.ne', hfi i])
      (fun i ↦ by dsimp only [gη]; rw [inv_smul_smul₀ hη.ne', hgi i])
  · intro hSet
    rw [funcInterp_zero_lt_iff hL]; intro i j
    have hq_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        0 ≤ qHatSet 0 (η ^ 2 * L) (η⁻¹ • x i) (η • g i) (f i) (η⁻¹ • x j) (η • g j) (f j) := by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      have h0 := qHatSet_zero_nonneg_of_isSetInterpolable hL (hSet η hη) i j
      have hhom := qHatSet_homothety_eq (le_refl 0) hL hη.ne' (x i) (g i) (f i) (x j) (g j) (f j)
      simp only [mul_zero] at hhom; rw [← hhom]
      exact mul_nonneg (one_div_nonneg.2 (sq_nonneg η)) h0
    have hlim :=
      qHatSet_rescaled_tendsto_qHatFunc (le_refl 0) hL (x i) (g i) (f i) (x j) (g j) (f j)
    simp only [mul_zero] at hlim
    have hq0 := ge_of_tendsto hlim hq_nn
    rw [qHatFunc_zero] at hq0; linarith

/-- **Asymptotic necessity for general `0 ≤ μ < L`** (`Appendix.tex`, line 273):
on a finite-dimensional Hilbert space `E`, if the rescaled epigraph data is
`C_{η^2 * μ, η^2 * L, ∞}`-interpolable for all sufficiently small `η > 0`, then
`{(x_i, g_i, f_i)}_{i ∈ ι}` is `F_{μ, L}`-interpolable. -/
theorem isFuncInterpolable_of_eventually_setInterpolable_rescaled [FiniteDimensional ℝ E]
    {ι : Type*} {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) {x g : ι → E} {f : ι → ℝ}
    (hSet : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsSetInterpolable (ENNReal.ofReal (η ^ 2 * μ)) (ENNReal.ofReal (η ^ 2 * L)) ⊤
        (fun i ↦ WithLp.toLp 2 (η⁻¹ • x i, f i)) (fun i ↦ WithLp.toLp 2 (η • g i, -1))
        Empty.elim Empty.elim) :
    IsFuncInterpolable (ENNReal.ofReal μ) (ENNReal.ofReal L) x g f := by
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  have hlt : ENNReal.ofReal μ < ENNReal.ofReal L := (ENNReal.ofReal_lt_ofReal_iff hL).2 hμL
  rw [funcInterp_iff hlt.le]; intro i j
  rw [funcInterpCond_of_lt hlt ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hμ, ENNReal.toReal_ofReal hL.le]
  have hq_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      0 ≤ qHatSet (η ^ 2 * μ) (η ^ 2 * L) (η⁻¹ • x i) (η • g i) (f i)
        (η⁻¹ • x j) (η • g j) (f j) := by
    filter_upwards [hSet, self_mem_nhdsWithin] with η hηInt (hη : 0 < η)
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    exact (isSetInterpolable_epigraph_iff_qHatSet_nonneg
      (mul_nonneg hη2.le hμ) (mul_lt_mul_of_pos_left hμL hη2) _ _ _).1 hηInt i j
  exact ge_of_tendsto
    (qHatSet_rescaled_tendsto_qHatFunc hμ hμL (x i) (g i) (f i) (x j) (g j) (f j)) hq_nn

/-- **Failure of all-`η` equivalence for `0 < μ < L`**: for any `0 < μ < L` on a nontrivial
finite-dimensional Hilbert space `E`, sampling `u ↦ (μ / 2) * ‖u‖ ^ 2` at `0` and a unit vector
gives an `F_{μ, L}`-interpolable pair whose rescaled epigraph data has `qHatSet < 0` and fails
`C_{η^2 * μ, η^2 * L, ∞}`-interpolability for every `η > 0`. -/
theorem exists_funcInterpolable_pos_mu_not_setInterpolable_rescaled
    [FiniteDimensional ℝ E] [Nontrivial E] {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    ∃ (x g : Fin 2 → E) (f : Fin 2 → ℝ),
      IsFuncInterpolable (ENNReal.ofReal μ) (ENNReal.ofReal L) x g f ∧
      ∀ η : ℝ, 0 < η →
        qHatSet (η ^ 2 * μ) (η ^ 2 * L) (η⁻¹ • x 0) (η • g 0) (f 0)
          (η⁻¹ • x 1) (η • g 1) (f 1) < 0 ∧
        ¬ IsSetInterpolable (ENNReal.ofReal (η ^ 2 * μ)) (ENNReal.ofReal (η ^ 2 * L)) ⊤
          (fun i ↦ WithLp.toLp 2 (η⁻¹ • x i, f i)) (fun i ↦ WithLp.toLp 2 (η • g i, -1))
          Empty.elim Empty.elim := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e : E := unitVec v₀
  have he1 : ‖e‖ = 1 := norm_unitVec hv₀
  have hL : 0 < L := hμ.trans hμL
  have h1m : 0 < 1 - μ / L := sub_pos.2 ((div_lt_one hL).2 hμL)
  have hnorm_me : ‖μ • e‖ = μ := by rw [norm_smul, Real.norm_of_nonneg hμ.le, he1, mul_one]
  have hinner_me : ⟪μ • e, e⟫_ℝ = μ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he1, one_pow, mul_one]
  have hq01 : qHatFunc μ L 0 0 0 e (μ • e) (μ / 2) = 0 := by
    rw [qHatFunc_def, sub_zero, zero_sub, zero_sub, inner_zero_left, norm_neg, norm_neg,
      inner_neg_left, inner_neg_right, neg_neg, hnorm_me, he1, hinner_me]
    field_simp [hL.ne', h1m.ne']; ring
  let x : Fin 2 → E := fun i ↦ if i = 0 then 0 else e
  let g : Fin 2 → E := fun i ↦ if i = 0 then 0 else μ • e
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else μ / 2
  have hx0 : x 0 = 0 := by simp [x]
  have hx1 : x 1 = e := by simp [x]
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = μ • e := by simp [g]
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = μ / 2 := by simp [f]
  refine ⟨x, g, f, ?_, fun η hη ↦ ?_⟩
  · have hlt : ENNReal.ofReal μ < ENNReal.ofReal L := (ENNReal.ofReal_lt_ofReal_iff hL).2 hμL
    rw [funcInterp_iff hlt.le]
    simp_rw [Fin.forall_fin_two, funcInterpCond_of_lt hlt ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hμ.le, ENNReal.toReal_ofReal hL.le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hx0, hg0, hf0, qHatFunc_def]; simp
    · rw [hx0, hx1, hg0, hg1, hf0, hf1, hq01]
    · rw [hx0, hx1, hg0, hg1, hf0, hf1, qHatFunc_def, zero_sub, zero_sub, sub_zero, sub_zero,
        inner_neg_right, hnorm_me, he1, hinner_me]
      field_simp [hL.ne', h1m.ne']; linarith
    · rw [hx1, hg1, hf1, qHatFunc_def]; simp
  · have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    have hneg : qHatSet (η ^ 2 * μ) (η ^ 2 * L) (η⁻¹ • x 0) (η • g 0) (f 0)
        (η⁻¹ • x 1) (η • g 1) (f 1) < 0 := by
      rw [hx0, hx1, hg0, hg1, hf0, hf1, qHatSet_rescaled_eq_qHatFunc_add_sq_mul hμ.le hμL hη.ne',
        hq01, zero_add, qHatSetRescaledRem_def]
      dsimp only
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, Real.sqrt_one, zero_div, inner_zero_left, sub_zero, smul_zero, zero_sub,
        hnorm_me]
      set s : ℝ := Real.sqrt (η ^ 2 * μ ^ 2 + 1)
      have hs_gt1 : 1 < s := Real.sqrt_one ▸
        Real.sqrt_lt_sqrt zero_le_one (by linarith [mul_pos hη2 (sq_pos_of_pos hμ)])
      have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
      have hs1_pos : 0 < s + 1 := by linarith
      have hs_sq : s ^ 2 = η ^ 2 * μ ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hu_simp : (-e + (1 / (L * s)) • (μ • e)) + (-e - (1 / L) • (-(μ • e))) =
          (-2 + μ / (L * s) + μ / L) • e := by module
      have hdu_simp : -((μ ^ 2 / (s * (s + 1)) / L) • (μ • e)) =
          (-(μ ^ 3 / (L * s * (s + 1)))) • e := by
        rw [smul_smul, ← neg_smul]; congr 1; field_simp [hL.ne', hs_pos.ne', hs1_pos.ne']
      rw [hu_simp, hdu_simp, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he1, one_pow, mul_one]
      have hη_eq : η ^ 2 = (s ^ 2 - 1) / μ ^ 2 := by
        rw [show s ^ 2 - 1 = η ^ 2 * μ ^ 2 by linarith,
          mul_div_cancel_right₀ _ (sq_pos_of_pos hμ).ne']
      have hnum_neg : μ * (s - 1) * (4 * (μ / L) - s * (s + 1) ^ 2) < 0 := by
        have hs_cube : 4 < s * (s + 1) ^ 2 := by nlinarith [sq_nonneg (s - 1)]
        have hθ_lt1 : μ / L < 1 := (div_lt_one hL).2 hμL
        exact mul_neg_of_pos_of_neg (mul_pos hμ (sub_pos.2 hs_gt1)) (by linarith)
      have hquot_neg :
          μ * (s - 1) * (4 * (μ / L) - s * (s + 1) ^ 2) / (8 * (1 - μ / L) * s * (s + 1)) < 0 :=
        div_neg_of_neg_of_pos hnum_neg (by positivity)
      refine lt_of_eq_of_lt ?_ hquot_neg
      rw [hη_eq]; field_simp [hL.ne', hμ.ne', hs_pos.ne', hs1_pos.ne', h1m.ne']; ring
    refine ⟨hneg, fun hInt ↦ ?_⟩
    linarith [(isSetInterpolable_epigraph_iff_qHatSet_nonneg
      (mul_nonneg hη2.le hμ.le) (mul_lt_mul_of_pos_left hμL hη2) _ _ _).1 hInt 0 1]

/-- Non-vacuous witness: on any nontrivial complete real inner product space `E` and `0 < L`,
sampling `u ↦ (L / 2) * ‖u‖ ^ 2` at `0` and `e ≠ 0` yields a non-constant 2-point family that is
`F_{0, L}`-interpolable, `C_{0, η^2 * L, ∞}`-epigraph-interpolable for all `η > 0`, and backed by
an `L`-epismooth potential. -/
theorem quadSmooth_funcAndSetInterpolable_witness [CompleteSpace E] [Nontrivial E]
    {L : ℝ} (hL : 0 < L) :
    ∃ (x g : Fin 2 → E) (f : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧ g 0 ≠ g 1 ∧
      IsEpiSmooth (ENNReal.ofReal L) (fun u : E ↦ (((L / 2) * ‖u‖ ^ 2 : ℝ) : EReal)) ∧
      IsFuncInterpolable 0 (ENNReal.ofReal L) x g f ∧
      (∀ η : ℝ, 0 < η →
        IsSetInterpolable 0 (ENNReal.ofReal (η ^ 2 * L)) ⊤
          (fun i ↦ WithLp.toLp 2 (η⁻¹ • x i, f i)) (fun i ↦ WithLp.toLp 2 (η • g i, -1))
          Empty.elim Empty.elim) := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let x : Fin 2 → E := fun i ↦ if i = 0 then 0 else e
  let g : Fin 2 → E := fun i ↦ if i = 0 then 0 else L • e
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else (L / 2) * ‖e‖ ^ 2
  have hx0 : x 0 = 0 := by simp [x]
  have hx1 : x 1 = e := by simp [x]
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = L • e := by simp [g]
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = (L / 2) * ‖e‖ ^ 2 := by simp [f]
  have hnorm_Le : ‖L • e‖ = L * ‖e‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
  have hinner_Le : ⟪L • e, e⟫_ℝ = L * ‖e‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hepi : IsEpiSmooth (ENNReal.ofReal L) (fun u : E ↦ (((L / 2) * ‖u‖ ^ 2 : ℝ) : EReal)) :=
    isEpiSmooth_of_hasLipschitzGrad hL (TauCeti.convexOn_half_mul_norm_sq hL.le)
      (TauCeti.hasLipschitzGrad_half_mul_norm_sq hL.le)
  have hFunc : IsFuncInterpolable 0 (ENNReal.ofReal L) x g f := by
    rw [funcInterp_zero_lt_iff hL]
    simp_rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hx0, hg0, hf0]; simp
    · rw [hx0, hx1, hg0, hg1, hf0, hf1, sub_zero, zero_sub, inner_zero_left, norm_neg, hnorm_Le]
      field_simp [hL.ne']; linarith
    · rw [hx0, hx1, hg0, hg1, hf0, hf1, zero_sub, zero_sub, sub_zero, inner_neg_right, hnorm_Le,
        hinner_Le]
      field_simp [hL.ne']; linarith
    · rw [hx1, hg1, hf1]; simp
  refine ⟨x, g, f, ?_, ?_, hepi, hFunc,
    (isFuncInterpolable_zero_iff_setInterpolable_rescaled hL x g f).1 hFunc⟩
  · rw [hx0, hx1]; exact he.symm
  · rw [hg0, hg1]; exact fun h0 ↦ he (smul_eq_zero.1 h0.symm |>.resolve_left hL.ne')

end SetFuncInterpEquivalence

end Papers.arxiv_2410_14811
