module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Kwan Deok Bae, Do Sang
   Kim, "Optimality conditions at infinity for nonsmooth minimax programming", arXiv:2405.09869,
   https://arxiv.org/abs/2405.09869. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfinityExtremalCalculus
public import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 2.1 Definitions, Singular Subdifferential Witness, and Core Lemmas for `arXiv:2405.09869`

Formalizes Section 2.1 (Painlevé–Kuratowski outer limits, Fréchet and limiting normal cones,
epigraphical subdifferential characterizations, a counterexample witness for the fixed-point
singular subdifferential formula in Definition 2.1, Fermat rule Lemma 2.1, maximum subdifferential
rule Lemma 2.2, and Ekeland variational principle Lemma 2.3) from Nguyen Van Tuyen, Kwan Deok Bae,
and Do Sang Kim, *"Optimality conditions at infinity for nonsmooth minimax programming"*
(`arXiv:2405.09869`), reusing canonical carriers from `PaperLib.Optimization.VariationalAnalysis`.

## Main declarations

- `Papers.arxiv_2405_09869.painleveKuratowskiLimsup`,
  `Papers.arxiv_2405_09869.paperFrechetNormalCone`,
  `Papers.arxiv_2405_09869.paperLimitingNormalCone`, and equivalences with
  `VariationalAnalysis.innerFrechetNormalCone` / `VariationalAnalysis.innerLimitingNormalCone`.
- `Papers.arxiv_2405_09869.fixedPointSingularSubdiff` and the counterexample witness
  `Papers.arxiv_2405_09869.erratum_fixedPointSingularSubdiff_ne_epigraphNormal` (Definition 2.1),
  paired with `Papers.arxiv_2405_09869.horizonSubdiff_eq_epigraphNormal` and
  `Papers.arxiv_2405_09869.indicator_subdiff_eq_normalCone`.
- `Papers.arxiv_2405_09869.lemma22_fermatRule`,
  `Papers.arxiv_2405_09869.lemma23_maxSubdiff_of_neZero`,
  `Papers.arxiv_2405_09869.lemma23_maxSubdiff`,
  `Papers.arxiv_2405_09869.lemma26_ekeland`.

## Source correspondence

- `main.tex:116-139`: `painleveKuratowskiLimsup`, `paperFrechetNormalCone`,
  `paperLimitingNormalCone`, `paperFrechetNormalCone_subset_paperLimitingNormalCone`.
- `main.tex:143-177` (Definition 2.1): `frechetSubdiff_eq_epigraphNormal`,
  `limitingSubdiff_eq_epigraphNormal`, `fixedPointSingularSubdiff`,
  `erratum_fixedPointSingularSubdiff_ne_epigraphNormal`, `horizonSubdiff_eq_epigraphNormal`,
  `indicator_subdiff_eq_normalCone`.
- `main.tex:182-184` (Lemma 2.1): `lemma22_fermatRule`.
- `main.tex:186-192` (Lemma 2.2): `lemma23_maxSubdiff`.
- `main.tex:194-205` (Lemma 2.3): `lemma26_ekeland`.

## Formalization notes

- Definition 2.1 (`main.tex:154`): the singular subdifferential formula writes `v_k ∈ ∂̂ f(x̄)` at
  the fixed point `x̄` instead of `v_k ∈ ∂̂ f(x_k)` along sequences `x_k →^f x̄`. Under the literal
  fixed-point formula, the equality `∂^∞ f(x̄) = {v | (v, 0) ∈ N_{epi f}(x̄, f(x̄))}` claimed at
  `main.tex:169` fails for `f(x) = -√|x|` at `0` (proved in
  `erratum_fixedPointSingularSubdiff_ne_epigraphNormal`). Downstream results use the standard
  Mordukhovich singular subdifferential `VariationalAnalysis.innerHorizonSubdiff`.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2405_09869

/-! ### Section 2.1: Painlevé–Kuratowski Limits and Normal Cones -/

section PainleveKuratowski

variable {H : Type*} [TopologicalSpace H]

/-- **Painlevé–Kuratowski outer limit** along a constrained domain: `y` lies in
`Limsup_{x →^Ω xBar} F x` if there exist sequences `x k ∈ Ω` with `x k → xBar` and
`w k ∈ F (x k)` with `w k → y`. -/
@[expose] def painleveKuratowskiLimsup (Ω : Set H) (F : H → Set H) (xBar : H) : Set H :=
  {y | ∃ x w : ℕ → H, (∀ k, x k ∈ Ω) ∧ Tendsto x atTop (𝓝 xBar) ∧
    (∀ k, w k ∈ F (x k)) ∧ Tendsto w atTop (𝓝 y)}

/-- Definitional unfolding of `painleveKuratowskiLimsup`. -/
theorem painleveKuratowskiLimsup_def (Ω : Set H) (F : H → Set H) (xBar : H) :
    painleveKuratowskiLimsup Ω F xBar =
      {y | ∃ x w : ℕ → H, (∀ k, x k ∈ Ω) ∧ Tendsto x atTop (𝓝 xBar) ∧
        (∀ k, w k ∈ F (x k)) ∧ Tendsto w atTop (𝓝 y)} :=
  rfl

/-- Membership characterization for `painleveKuratowskiLimsup`. -/
@[simp]
theorem mem_painleveKuratowskiLimsup_iff {Ω : Set H} {F : H → Set H} {xBar y : H} :
    y ∈ painleveKuratowskiLimsup Ω F xBar ↔
      ∃ x w : ℕ → H, (∀ k, x k ∈ Ω) ∧ Tendsto x atTop (𝓝 xBar) ∧
        (∀ k, w k ∈ F (x k)) ∧ Tendsto w atTop (𝓝 y) :=
  Iff.rfl

end PainleveKuratowski

section NormalConesAndSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Regular/Fréchet normal cone** (`main.tex:124-134`): empty for `xBar ∉ Ω`, and for
`xBar ∈ Ω` defined by the `ε`-`δ` quotient inner-product inequality. -/
@[expose] def paperFrechetNormalCone (Ω : Set H) (xBar : H) : Set H :=
  {v | xBar ∈ Ω ∧
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Ω, x ≠ xBar → ‖x - xBar‖ < δ →
      ⟪v, x - xBar⟫_ℝ / ‖x - xBar‖ ≤ ε}

/-- Definitional unfolding of `paperFrechetNormalCone`. -/
theorem paperFrechetNormalCone_def (Ω : Set H) (xBar : H) :
    paperFrechetNormalCone Ω xBar =
      {v | xBar ∈ Ω ∧
        ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Ω, x ≠ xBar → ‖x - xBar‖ < δ →
          ⟪v, x - xBar⟫_ℝ / ‖x - xBar‖ ≤ ε} :=
  rfl

/-- `paperFrechetNormalCone` coincides with `VariationalAnalysis.innerFrechetNormalCone`. -/
theorem paperFrechetNormalCone_eq_innerFrechetNormalCone (Ω : Set H) (xBar : H) :
    paperFrechetNormalCone Ω xBar = VariationalAnalysis.innerFrechetNormalCone Ω xBar := by
  ext v
  rw [paperFrechetNormalCone_def, mem_ofPred_eq,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
  refine and_congr_right' (forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right' ?_)
  constructor
  · intro h x hx hnorm
    by_cases hxeq : x = xBar
    · subst hxeq; simp
    · have hpos : 0 < ‖x - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxeq)
      exact (div_le_iff₀ hpos).1 (h x hx hxeq hnorm)
  · intro h x hx hxeq hnorm
    have hpos : 0 < ‖x - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hxeq)
    exact (div_le_iff₀ hpos).2 (h x hx hnorm)

/-- **Limiting/Mordukhovich normal cone** (`main.tex:129-134`): `Limsup_{x →^Ω xBar} N̂(x, Ω)`
for `xBar ∈ Ω`, and `∅` for `xBar ∉ Ω`. -/
@[expose] def paperLimitingNormalCone (Ω : Set H) (xBar : H) : Set H :=
  {v | xBar ∈ Ω ∧ v ∈ painleveKuratowskiLimsup Ω (paperFrechetNormalCone Ω) xBar}

/-- Definitional unfolding of `paperLimitingNormalCone`. -/
theorem paperLimitingNormalCone_def (Ω : Set H) (xBar : H) :
    paperLimitingNormalCone Ω xBar =
      {v | xBar ∈ Ω ∧ v ∈ painleveKuratowskiLimsup Ω (paperFrechetNormalCone Ω) xBar} :=
  rfl

/-- When `xBar ∈ Ω`, `paperLimitingNormalCone Ω xBar` equals the Painlevé–Kuratowski outer limit
of `paperFrechetNormalCone Ω`. -/
theorem paperLimitingNormalCone_of_mem {Ω : Set H} {xBar : H} (hx : xBar ∈ Ω) :
    paperLimitingNormalCone Ω xBar =
      painleveKuratowskiLimsup Ω (paperFrechetNormalCone Ω) xBar := by
  ext v
  simp [paperLimitingNormalCone_def, hx]

/-- When `xBar ∉ Ω`, `paperLimitingNormalCone Ω xBar = ∅`. -/
theorem paperLimitingNormalCone_of_notMem {Ω : Set H} {xBar : H} (hx : xBar ∉ Ω) :
    paperLimitingNormalCone Ω xBar = ∅ := by
  ext v
  simp [paperLimitingNormalCone_def, hx]

/-- At `xBar ∈ Ω`, `paperLimitingNormalCone` equals `VariationalAnalysis.innerLimitingNormalCone`
in any complete inner product space. -/
theorem paperLimitingNormalCone_eq_innerLimitingNormalCone_of_mem [CompleteSpace H]
    {Ω : Set H} {xBar : H} (hx : xBar ∈ Ω) :
    paperLimitingNormalCone Ω xBar = VariationalAnalysis.innerLimitingNormalCone Ω xBar := by
  ext v
  simp only [paperLimitingNormalCone_of_mem hx, mem_painleveKuratowskiLimsup_iff,
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
  constructor
  · rintro ⟨x, w, hxΩ, hx_lim, hw, hw_lim⟩
    refine ⟨x, w, hxΩ, hx_lim, hw_lim, fun k ↦ ?_⟩
    rw [← paperFrechetNormalCone_eq_innerFrechetNormalCone]
    exact hw k
  · rintro ⟨x, w, hxΩ, hx_lim, hw_lim, hw⟩
    refine ⟨x, w, hxΩ, hx_lim, fun k ↦ ?_, hw_lim⟩
    rw [paperFrechetNormalCone_eq_innerFrechetNormalCone]
    exact hw k

/-- On a closed set `Ω`, `paperLimitingNormalCone Ω xBar` coincides everywhere with
`VariationalAnalysis.innerLimitingNormalCone Ω xBar`. -/
theorem paperLimitingNormalCone_eq_innerLimitingNormalCone_of_isClosed [CompleteSpace H]
    {Ω : Set H} (hΩ : IsClosed Ω) (xBar : H) :
    paperLimitingNormalCone Ω xBar = VariationalAnalysis.innerLimitingNormalCone Ω xBar := by
  by_cases hx : xBar ∈ Ω
  · exact paperLimitingNormalCone_eq_innerLimitingNormalCone_of_mem hx
  · rw [paperLimitingNormalCone_of_notMem hx]
    ext v
    simp only [mem_empty_iff_false, false_iff]
    intro hv
    exact hx (VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone hΩ
      ⟨_, VariationalAnalysis.mem_innerLimitingNormalCone_iff.1 hv⟩)

/-- Inclusion `N̂(x, Ω) ⊆ N(x, Ω)` (`main.tex:137-139`). -/
theorem paperFrechetNormalCone_subset_paperLimitingNormalCone (Ω : Set H) (x : H) :
    paperFrechetNormalCone Ω x ⊆ paperLimitingNormalCone Ω x := by
  intro v hv
  exact ⟨hv.1, fun _ ↦ x, fun _ ↦ v, fun _ ↦ hv.1, tendsto_const_nhds, fun _ ↦ hv,
    tendsto_const_nhds⟩

/-- Epigraphical `WithLp 2` normal-cone characterization of `innerFrechetSubdiff`
(`main.tex:147`). -/
theorem frechetSubdiff_eq_epigraphNormal {f : H → EReal} {xBar : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) :
    VariationalAnalysis.innerFrechetSubdiff f xBar =
      {v : H | WithLp.toLp 2 (v, (-1 : ℝ)) ∈
        VariationalAnalysis.innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' VariationalAnalysis.epigraph f)
          (WithLp.toLp 2 (xBar, (f xBar).toReal))} := by
  ext v
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hr : f xBar = ((f xBar).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  have hlin : (innerSL ℝ (WithLp.toLp 2 (v, (-1 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) =
      VariationalAnalysis.epigraphLinear (innerSL ℝ v) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change ⟪WithLp.toLp 2 (v, (-1 : ℝ)), WithLp.toLp 2 (p.1, p.2)⟫_ℝ = ⟪v, p.1⟫_ℝ - p.2
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  dsimp only [mem_ofPred_eq]
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff]
  change _ ↔ innerSL ℝ (WithLp.toLp 2 (v, (-1 : ℝ))) ∈
    VariationalAnalysis.frechetNormalCone (e ⁻¹' VariationalAnalysis.epigraph f)
      (WithLp.toLp 2 (xBar, (f xBar).toReal))
  rw [VariationalAnalysis.mem_frechetNormalCone_preimage_iff e, hlin]
  rfl

/-- Epigraphical `WithLp 2` normal-cone characterization of `innerLimitingSubdiff`
(`main.tex:151`). -/
theorem limitingSubdiff_eq_epigraphNormal {f : H → EReal} {xBar : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) :
    VariationalAnalysis.innerLimitingSubdiff f xBar =
      {v : H | WithLp.toLp 2 (v, (-1 : ℝ)) ∈
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' VariationalAnalysis.epigraph f)
          (WithLp.toLp 2 (xBar, (f xBar).toReal))} := by
  ext v
  dsimp only [mem_ofPred_eq]
  exact VariationalAnalysis.mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
    (EReal.coe_toReal htop hbot).symm

/-- Epigraphical `WithLp 2` normal-cone characterization of the repaired singular subdifferential
`VariationalAnalysis.innerHorizonSubdiff` when `f` is locally lower semicontinuous at `xBar`
(`main.tex:169`). -/
theorem horizonSubdiff_eq_epigraphNormal [FiniteDimensional ℝ H] {f : H → EReal} {xBar : H}
    (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f xBar) :
    VariationalAnalysis.innerHorizonSubdiff f xBar =
      {v : H | WithLp.toLp 2 (v, (0 : ℝ)) ∈
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' VariationalAnalysis.epigraph f)
          (WithLp.toLp 2 (xBar, (f xBar).toReal))} := by
  ext v
  dsimp only [mem_ofPred_eq]
  exact VariationalAnalysis.mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
    hf

/-- Literal fixed-point formula written in Definition 2.1 (`main.tex:154`):
`{v | ∃ v_k ∈ ∂̂ f(xBar), λ_k ↓ 0, λ_k v_k → v}`. -/
@[expose] def fixedPointSingularSubdiff (f : H → EReal) (xBar : H) : Set H :=
  {v | ∃ (vSeq : ℕ → H) (lam : ℕ → ℝ),
    (∀ k, vSeq k ∈ VariationalAnalysis.innerFrechetSubdiff f xBar) ∧
    (∀ k, 0 < lam k) ∧ Tendsto lam atTop (𝓝 0) ∧
    Tendsto (fun k ↦ lam k • vSeq k) atTop (𝓝 v)}

/-- Definitional unfolding of `fixedPointSingularSubdiff`. -/
theorem fixedPointSingularSubdiff_def (f : H → EReal) (xBar : H) :
    fixedPointSingularSubdiff f xBar =
      {v | ∃ (vSeq : ℕ → H) (lam : ℕ → ℝ),
        (∀ k, vSeq k ∈ VariationalAnalysis.innerFrechetSubdiff f xBar) ∧
        (∀ k, 0 < lam k) ∧ Tendsto lam atTop (𝓝 0) ∧
        Tendsto (fun k ↦ lam k • vSeq k) atTop (𝓝 v)} :=
  rfl

/-- **Fixed-point singular subdifferential counterexample (Definition 2.1, `main.tex:154, 169`)**:
under the literal fixed-point formula in Definition 2.1 (`main.tex:154`), equality with
`{v | (v, 0) ∈ N_{epi f}(x̄, f(x̄))}` fails for the continuous function `f(x) = -√|x|` at `x̄ = 0`:
`fixedPointSingularSubdiff f 0 = ∅` while `(1, 0) ∈ N_{epi f}(0, 0)` (and
`1 ∈ VariationalAnalysis.innerHorizonSubdiff f 0`). -/
theorem erratum_fixedPointSingularSubdiff_ne_epigraphNormal :
    let f : ℝ → EReal := fun t ↦ ((-Real.sqrt |t| : ℝ) : EReal)
    Continuous f ∧
      fixedPointSingularSubdiff f 0 = ∅ ∧
      WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) ∈
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' VariationalAnalysis.epigraph f)
          (WithLp.toLp 2 ((0 : ℝ), (f 0).toReal)) ∧
      (1 : ℝ) ∈ VariationalAnalysis.innerHorizonSubdiff f 0 := by
  let g : ℝ → ℝ := fun t ↦ -Real.sqrt |t|
  let f : ℝ → EReal := fun t ↦ (g t : EReal)
  have hg_cont : Continuous g := (Real.continuous_sqrt.comp continuous_abs).neg
  have hf_cont : Continuous f := continuous_coe_real_ereal.comp hg_cont
  have hfre_empty : VariationalAnalysis.innerFrechetSubdiff f 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv ↦ ?_
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hv
    obtain ⟨_, _, hball⟩ := hv
    obtain ⟨δ, hδ, hδ_ball⟩ := hball 1 zero_lt_one
    let y : ℝ := min (δ / 2) (1 / ((|v| + 2) ^ 2 + 1))
    have hy_pos : 0 < y := lt_min (half_pos hδ) (by positivity)
    have hy_lt : ‖y - 0‖ < δ := by
      rw [sub_zero, Real.norm_of_nonneg hy_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hineq := EReal.coe_le_coe_iff.1 (hδ_ball y hy_lt)
    have hf0 : (f 0).toReal = 0 := by simp [f, g]
    have hgy : g y = -Real.sqrt y := by simp [g, abs_of_pos hy_pos]
    change (f 0).toReal + ⟪v, y - 0⟫_ℝ - 1 * ‖y - 0‖ ≤ g y at hineq
    rw [hf0, zero_add, hgy, sub_zero, Real.norm_of_nonneg hy_pos.le] at hineq
    simp only [RCLike.inner_apply, conj_trivial] at hineq
    have hv_le : -(y * v) ≤ |v| * y := by
      rw [mul_comm y v, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs v) hy_pos.le
    have hvy_le : (|v| + 2) * Real.sqrt y ≤ 1 := by
      have hsq_le : y ≤ 1 / ((|v| + 2) ^ 2 + 1) := min_le_right _ _
      have hsq_lt : y < 1 / (|v| + 2) ^ 2 := by
        refine lt_of_le_of_lt hsq_le ?_
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hrt : Real.sqrt y < 1 / (|v| + 2) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (|v| + 2)),
          Real.sqrt_lt_sqrt_iff hy_pos.le, one_div_pow]
        exact hsq_lt
      calc (|v| + 2) * Real.sqrt y ≤ (|v| + 2) * (1 / (|v| + 2)) :=
            mul_le_mul_of_nonneg_left hrt.le (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    have h1 : y * (|v| + 2) ≤ Real.sqrt y := by
      have hm := mul_le_mul_of_nonneg_left hvy_le (Real.sqrt_nonneg y)
      calc y * (|v| + 2) = (|v| + 2) * (Real.sqrt y * Real.sqrt y) := by rw [hsq, mul_comm]
        _ = Real.sqrt y * ((|v| + 2) * Real.sqrt y) := by ring
        _ ≤ Real.sqrt y * 1 := hm
        _ = Real.sqrt y := mul_one _
    have h2 : Real.sqrt y ≤ (|v| + 1) * y := by
      have hsub : Real.sqrt y ≤ y + -(y * v) := by linarith
      calc Real.sqrt y ≤ y + -(y * v) := hsub
        _ ≤ y + |v| * y := add_le_add le_rfl hv_le
        _ = (|v| + 1) * y := by ring
    have h3 : y ≤ 0 := by linarith [h1.trans h2, show y * (|v| + 2) - (|v| + 1) * y = y by ring]
    linarith
  have hfixed_empty : fixedPointSingularSubdiff f 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun v ⟨vSeq, _, hvSeq, _, _, _⟩ ↦ ?_
    have h := hvSeq 0
    rw [hfre_empty] at h
    exact h
  have hhor : (1 : ℝ) ∈ VariationalAnalysis.innerHorizonSubdiff f 0 := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
    let u : ℕ → ℝ := fun n ↦ -(((n : ℝ) + 1)⁻¹ ^ 2)
    let d : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / 2
    let t : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) + 1)⁻¹
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfu : ∀ n : ℕ, (f (u n)).toReal = -((n : ℝ) + 1)⁻¹ := fun n ↦ by
      change (g (u n) : EReal).toReal = -((n : ℝ) + 1)⁻¹
      rw [EReal.toReal_coe]
      dsimp [g, u]
      rw [abs_neg, abs_of_pos (by positivity), Real.sqrt_sq (by positivity)]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, d, t,
      fun n ↦ by dsimp [t]; positivity, by simpa [t] using hinv.const_mul 2, fun n ↦ ?_,
      by simpa [u] using (hinv.pow 2).neg, ?_, ?_⟩
    · have hloc : g =ᶠ[𝓝 (u n)] (fun x : ℝ ↦ -Real.sqrt (-x)) := by
        filter_upwards [isOpen_Iio.mem_nhds
          (neg_lt_zero.2 (by positivity) : u n < 0)] with x hx
        dsimp [g]; rw [abs_of_neg hx]
      have hne : -u n ≠ 0 := ne_of_gt (by dsimp [u]; rw [neg_neg]; positivity)
      have hderiv : HasDerivAt (fun x : ℝ ↦ -Real.sqrt (-x)) (((n : ℝ) + 1) / 2) (u n) := by
        have h1 := (Real.hasDerivAt_sqrt hne).comp (u n) (hasDerivAt_neg (u n))
        have h2 := h1.neg
        change HasDerivAt (fun x : ℝ ↦ -Real.sqrt (-x)) _ (u n) at h2
        have hsqrt : Real.sqrt (-u n) = ((n : ℝ) + 1)⁻¹ := by
          dsimp [u]; rw [neg_neg, Real.sqrt_sq (by positivity)]
        have hval : -(1 / (2 * Real.sqrt (-u n)) * -1) = ((n : ℝ) + 1) / 2 := by
          rw [hsqrt]; field_simp
        exact hval ▸ h2
      have hfre_g : HasFDerivAt g (innerSL ℝ (d n)) (u n) :=
        ((hderiv.congr_of_eventuallyEq hloc).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun x ↦ by simp [d])
      exact VariationalAnalysis.mem_innerFrechetSubdiff_iff.2 hfre_g.mem_frechetSubdiff
    · simp only [hfu, f, g, abs_zero, Real.sqrt_zero, neg_zero, EReal.coe_zero, EReal.toReal_zero]
      simpa using hinv.neg
    · have heq : (fun n : ℕ ↦ t n • d n) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
        dsimp [t, d]
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        change (2 * ((n : ℝ) + 1)⁻¹) * (((n : ℝ) + 1) / 2) = 1
        field_simp
      rw [heq]
      exact tendsto_const_nhds
  have heq_hor := horizonSubdiff_eq_epigraphNormal
    (hf_cont.lowerSemicontinuous.isLocallyLowerSemicontinuousAt
      (x := (0 : ℝ)) (EReal.coe_ne_bot (g 0)) (EReal.coe_ne_top (g 0)))
  dsimp only
  refine ⟨hf_cont, hfixed_empty, ?_, hhor⟩
  have hmem := hhor
  rw [heq_hor] at hmem
  dsimp only [mem_ofPred_eq] at hmem
  exact hmem

/-- Indicator limiting and singular subdifferentials equal the limiting normal cone
(`main.tex:177`): `∂δ_Ω(x) = ∂^∞ δ_Ω(x) = N_Ω(x)` for any `Ω : Set H` and `x ∈ Ω`. -/
theorem indicator_subdiff_eq_normalCone [CompleteSpace H] {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    VariationalAnalysis.innerLimitingSubdiff (VariationalAnalysis.charIndicator Ω) x =
        VariationalAnalysis.innerLimitingNormalCone Ω x ∧
      VariationalAnalysis.innerHorizonSubdiff (VariationalAnalysis.charIndicator Ω) x =
        VariationalAnalysis.innerLimitingNormalCone Ω x := by
  constructor
  · ext v
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_innerLimitingNormalCone_iff]
    exact VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx
  · classical
    have hfre : ∀ u : H,
        VariationalAnalysis.innerFrechetSubdiff (VariationalAnalysis.charIndicator Ω) u =
          if u ∈ Ω then VariationalAnalysis.innerFrechetNormalCone Ω u else ∅ := fun u ↦ by
      ext v
      by_cases hu : u ∈ Ω
      · rw [ite_eq_left hu, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos,
          VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
        have h0 : VariationalAnalysis.charIndicator Ω u = 0 :=
          VariationalAnalysis.charIndicator_of_mem hu
        refine ⟨fun ⟨_, _, h⟩ ↦ ⟨hu, fun ε hε ↦ ?_⟩,
          fun ⟨_, h⟩ ↦ ⟨by simp [h0], by simp [h0], fun ε hε ↦ ?_⟩⟩
        · obtain ⟨δ, hδ, hball⟩ := h ε hε
          refine ⟨δ, hδ, fun y hy hy_norm ↦ ?_⟩
          have h1 := hball y hy_norm
          rw [h0, VariationalAnalysis.charIndicator_of_mem hy, EReal.toReal_zero, zero_add,
            ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
          linarith
        · obtain ⟨δ, hδ, hball⟩ := h ε hε
          refine ⟨δ, hδ, fun y hy_norm ↦ ?_⟩
          by_cases hy : y ∈ Ω
          · rw [h0, VariationalAnalysis.charIndicator_of_mem hy, EReal.toReal_zero, zero_add,
              ← EReal.coe_zero, EReal.coe_le_coe_iff]
            linarith [hball y hy hy_norm]
          · simp [VariationalAnalysis.charIndicator_of_notMem hy]
      · rw [ite_eq_right hu]
        refine iff_of_false (fun hv ↦ ?_) (Set.notMem_empty v)
        exact (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.1
          (VariationalAnalysis.charIndicator_of_notMem hu)
    ext v
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq,
      VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    have h0x : VariationalAnalysis.charIndicator Ω x = 0 :=
      VariationalAnalysis.charIndicator_of_mem hx
    constructor
    · rintro ⟨_, _, u, d, t, ht_pos, _, hmem, hu, _, hlim⟩
      have hcone : ∀ n, t n • d n ∈ VariationalAnalysis.innerFrechetNormalCone Ω (u n) := fun n ↦ by
        have hn := hmem n
        rw [hfre (u n)] at hn
        split_ifs at hn with hun
        · exact VariationalAnalysis.smul_mem_innerFrechetNormalCone (ht_pos n).le hn
        · exact False.elim (Set.notMem_empty _ hn)
      exact ⟨u, fun n ↦ t n • d n, fun n ↦ (hcone n).1, hu, hlim, hcone⟩
    · rintro ⟨u, w, huΩ, hu, hw, hcone⟩
      refine ⟨by simp [h0x], by simp [h0x], u, fun n ↦ ((n : ℝ) + 1) • w n,
        fun n ↦ ((n : ℝ) + 1)⁻¹, fun n ↦ inv_pos.2 (by positivity),
        tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ one_div _),
        fun n ↦ ?_, hu, ?_, ?_⟩
      · rw [hfre (u n), ite_eq_left (huΩ n)]
        exact VariationalAnalysis.smul_mem_innerFrechetNormalCone (by positivity) (hcone n)
      · exact tendsto_const_nhds.congr fun n ↦ by
          simp [h0x, VariationalAnalysis.charIndicator_of_mem (huΩ n)]
      · have heq : (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • ((n : ℝ) + 1) • w n) = w := funext fun n ↦ by
          rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        rwa [heq]

/-- **Fermat rule** (`lema22`, `main.tex:182-184`): if a proper function `f : H → EReal` has a
local minimum at `xBar`, then `0 ∈ ∂̂ f(xBar) ⊆ ∂ f(xBar)`. -/
theorem lemma22_fermatRule {f : H → EReal} {xBar : H}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) (hmin : IsLocalMin f xBar) :
    (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff f xBar ∧
      VariationalAnalysis.innerFrechetSubdiff f xBar ⊆
        VariationalAnalysis.innerLimitingSubdiff f xBar := by
  refine ⟨?_, VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f xBar⟩
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin hbot htop hmin

private lemma mem_finset_sum_set_iff {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (S : ι → Set M) (x : M) :
    x ∈ ∑ i ∈ s, S i ↔ ∃ a : ι → M, (∀ i ∈ s, a i ∈ S i) ∧ ∑ i ∈ s, a i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, exists_const]
    exact eq_comm
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb, Set.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (ih v).1 hv
      refine ⟨fun i ↦ if i = b then u else a i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hit
        · simpa using hu
        · have hne : i ≠ b := fun h ↦ hb (h ▸ hit)
          simpa [hne] using ha i hit
      · rw [Finset.sum_insert hb]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun i hit ↦ by
          have hne : i ≠ b := fun h ↦ hb (h ▸ hit)
          simp [hne]
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.sum_insert hb]
      exact ⟨a b, ha b (Finset.mem_insert_self b t), ∑ i ∈ t, a i,
        (ih _).2 ⟨a, fun i hit ↦ ha i (Finset.mem_insert_of_mem hit), rfl⟩, rfl⟩

omit [InnerProductSpace ℝ H] in
private lemma isLocallyLipschitzAt_const_mul (c : ℝ) {f : H → ℝ} {xBar : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f xBar) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ c * f z) xBar := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  calc |c * f y - c * f z| = |c| * |f y - f z| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)
    _ = (|c| * K) * ‖y - z‖ := by ring

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih => simp [Finset.sum_insert hb, ih, EReal.coe_add]

private lemma coe_finset_sup'_ereal {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    ((s.sup' hs g : ℝ) : EReal) = s.sup' hs fun i ↦ (g i : EReal) := by
  refine le_antisymm ?_
    (Finset.sup'_le hs _ fun i hi ↦ EReal.coe_le_coe_iff.2 (Finset.le_sup' g hi))
  obtain ⟨i, hi, hle⟩ := Finset.exists_mem_eq_sup' hs g
  exact hle ▸ (EReal.coe_le_coe_iff.2 le_rfl).trans (Finset.le_sup' (fun j ↦ (g j : EReal)) hi)

/-- Pointwise maximum subdifferential rule (`lema23` generalized to any `m ≥ 1`,
`main.tex:186-192`). -/
theorem lemma23_maxSubdiff_of_neZero [FiniteDimensional ℝ H] {m : ℕ} [NeZero m]
    {f : Fin m → H → EReal} {xBar : H}
    (hf : ∀ i, ∃ g : H → ℝ, VariationalAnalysis.IsLocallyLipschitzAt g xBar ∧
      ∀ᶠ z in 𝓝 xBar, f i z = (g z : EReal)) :
    VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z))
        xBar ⊆
      {u | ∃ (lam : Fin m → ℝ) (v : Fin m → H),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, f i xBar ≠ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j xBar) →
          lam i = 0) ∧
        (∑ i : Fin m with f i xBar =
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j xBar), lam i) = 1 ∧
        (∀ i, v i ∈ VariationalAnalysis.innerLimitingSubdiff (f i) xBar) ∧
        u = ∑ i : Fin m with f i xBar =
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j xBar), lam i • v i} := by
  classical
  intro u hu
  obtain ⟨w, hw_mem, huw⟩ := Set.mem_iUnion₂.1
    (VariationalAnalysis.innerLimitingSubdiff_sup'_ereal_subset hf hu)
  choose gf hgf_lip hgf_eq using hf
  have hall : ∀ᶠ z in 𝓝 xBar, ∀ i, f i z = (gf i z : EReal) := Filter.eventually_all.2 hgf_eq
  rcases hw_mem with ⟨hw_nn, hw_sum, hw_slack⟩
  let g : Fin m → H → ℝ := fun i z ↦ w i * gf i z
  have hg_lip : ∀ i ∈ Finset.univ, VariationalAnalysis.IsLocallyLipschitzAt (g i) xBar :=
    fun i _ ↦ isLocallyLipschitzAt_const_mul (w i) (hgf_lip i)
  have hsum_eq : (fun z ↦ ∑ i, (w i : EReal) * f i z) =ᶠ[𝓝 xBar]
      fun z ↦ ((∑ i, g i z : ℝ) : EReal) :=
    hall.mono fun z hz ↦ by
      dsimp only
      rw [coe_finset_sum_ereal]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i, EReal.coe_mul]
  rw [VariationalAnalysis.innerLimitingSubdiff_congr_nhds hsum_eq] at huw
  have hu_in_sum :=
    VariationalAnalysis.innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt Finset.univ hg_lip
      huw
  obtain ⟨a, ha_mem, ha_sum⟩ := (mem_finset_sum_set_iff Finset.univ _ u).1 hu_in_sum
  have hv_ex : ∀ i : Fin m,
      ∃ v ∈ VariationalAnalysis.innerLimitingSubdiff (f i) xBar, w i • v = a i := fun i ↦ by
    have hi := ha_mem i (Finset.mem_univ i)
    have hfun : (fun z ↦ ((g i z : ℝ) : EReal)) = fun z ↦ ((w i * gf i z : ℝ) : EReal) := rfl
    rw [hfun, VariationalAnalysis.innerLimitingSubdiff_smul_of_nonneg (hw_nn i) (hgf_lip i)] at hi
    obtain ⟨v, hv_gf, hweq⟩ := hi
    refine ⟨v, ?_, hweq⟩
    rwa [VariationalAnalysis.innerLimitingSubdiff_congr_nhds (hgf_eq i)]
  choose v hv_mem hv_eq using hv_ex
  have hfx_eq : ∀ i, f i xBar = (gf i xBar : EReal) := fun i ↦ (hgf_eq i).self_of_nhds
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j xBar) =
      ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ gf j xBar) : ℝ) : EReal) := by
    rw [coe_finset_sup'_ereal]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ hfx_eq j
  have hzero_off : ∀ i : Fin m,
      f i xBar ≠ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j xBar) → w i = 0 := by
    intro i hne
    have hne_real : (f i xBar).toReal ≠
        (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j xBar)).toReal := by
      intro heq
      apply hne
      rw [hfx_eq i, hsup_eq]
      rw [hfx_eq i, hsup_eq, EReal.toReal_coe, EReal.toReal_coe] at heq
      rw [heq]
    exact mul_eq_zero.mp (hw_slack i) |>.resolve_right (sub_ne_zero.2 hne_real)
  let act : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ f i xBar = Finset.univ.sup' Finset.univ_nonempty fun j ↦ f j xBar
  have hact_sum : ∑ i ∈ act, w i = 1 := by
    have hsub : act ⊆ Finset.univ := Finset.filter_subset _ Finset.univ
    rw [← hw_sum]
    refine Finset.sum_subset hsub fun i _ hi_not ↦ ?_
    rw [Finset.mem_filter, not_and] at hi_not
    exact hzero_off i (hi_not (Finset.mem_univ i))
  have hact_vec : ∑ i ∈ act, w i • v i = u := by
    have hsub : act ⊆ Finset.univ := Finset.filter_subset _ Finset.univ
    have hdrop : ∑ i ∈ act, w i • v i = ∑ i : Fin m, w i • v i := by
      refine Finset.sum_subset hsub fun i _ hi_not ↦ ?_
      rw [Finset.mem_filter, not_and] at hi_not
      rw [hzero_off i (hi_not (Finset.mem_univ i)), zero_smul]
    rw [hdrop, ← ha_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hv_eq i
  exact ⟨w, v, hw_nn, hzero_off, hact_sum, hv_mem, hact_vec.symm⟩

/-- **Local maximum subdifferential rule** (`lema23`, `main.tex:186-192`): if `f i : H → EReal`
(`i : Fin m`, `m ≥ 2`) agree on a neighborhood of `xBar` with locally Lipschitz real functions,
then `∂ (max_i f_i)(xBar)` is contained in
`{∑_{i ∈ I(xBar)} λ_i v_i | λ_i ≥ 0, ∑_{i ∈ I(xBar)} λ_i = 1, v_i ∈ ∂f_i(xBar)}`
where `I(xBar) = {i | f_i(xBar) = max_j f_j(xBar)}`. -/
theorem lemma23_maxSubdiff [FiniteDimensional ℝ H] {m : ℕ} (hm : 2 ≤ m)
    {f : Fin m → H → EReal} {xBar : H}
    (hf : ∀ i, ∃ g : H → ℝ, VariationalAnalysis.IsLocallyLipschitzAt g xBar ∧
      ∀ᶠ z in 𝓝 xBar, f i z = (g z : EReal)) :
    VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ f i z))
        xBar ⊆
      {u | ∃ (lam : Fin m → ℝ) (v : Fin m → H),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, f i xBar ≠
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ f j xBar) →
          lam i = 0) ∧
        (∑ i : Fin m with f i xBar =
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ f j xBar),
          lam i) = 1 ∧
        (∀ i, v i ∈ VariationalAnalysis.innerLimitingSubdiff (f i) xBar) ∧
        u = ∑ i : Fin m with f i xBar =
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ f j xBar),
          lam i • v i} :=
  @lemma23_maxSubdiff_of_neZero H _ _ _ m ⟨by omega⟩ f xBar hf

omit [InnerProductSpace ℝ H] in
/-- **Ekeland variational principle** (`lema26`, `main.tex:194-205`): for a proper,
lower semicontinuous, bounded-below function `f : H → EReal` on a complete inner product space,
if `f x₀ ≤ inf f + ε` and `lam > 0`, there exists `x₁` with `f x₁ ≤ f x₀`, `‖x₁ - x₀‖ ≤ lam`,
and `f x₁ ≤ f x + (ε / lam) * ‖x - x₁‖` for all `x`. -/
theorem lemma26_ekeland [CompleteSpace H] {f : H → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥)
    (hproper : ∃ x, f x ≠ ⊤) {m : ℝ} (hm : ∀ z, (m : EReal) ≤ f z)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : H}
    (hx₀ : f x₀ ≤ (((⨅ z : H, f z).toReal + ε : ℝ) : EReal)) :
    ∃ x₁ : H, f x₁ ≤ f x₀ ∧ ‖x₁ - x₀‖ ≤ lam ∧
      ∀ x : H, f x₁ ≤ f x + (((ε / lam) * ‖x - x₁‖ : ℝ) : EReal) := by
  let infVal : EReal := ⨅ z : H, f z
  have hinf_bot : infVal ≠ ⊥ := ne_of_gt <| (EReal.bot_lt_coe m).trans_le (le_iInf hm)
  obtain ⟨xp, hxp⟩ := hproper
  have hinf_top : infVal ≠ ⊤ := ne_of_lt <| (iInf_le f xp).trans_lt (lt_top_iff_ne_top.2 hxp)
  have hinf_le : ∀ z : H, (infVal.toReal : EReal) ≤ f z := fun z ↦ by
    rw [EReal.coe_toReal hinf_top hinf_bot]
    exact iInf_le f z
  obtain ⟨x₁, _, _, hfx₁, hdist, hmin⟩ :=
    VariationalAnalysis.exists_ekeland_ereal_two_param_on isClosed_univ
      (hf.lowerSemicontinuousOn Set.univ) (fun z _ ↦ hbot z) (fun z _ ↦ hinf_le z)
      hε hlam (Set.mem_univ x₀) hx₀
  refine ⟨x₁, hfx₁, by simpa [dist_eq_norm] using hdist, fun x ↦ ?_⟩
  by_cases hxx : x = x₁
  · subst hxx; simp
  · simpa [dist_eq_norm] using (hmin x (Set.mem_univ x) hxx).le

end NormalConesAndSubdiff

end Papers.arxiv_2405_09869
