module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Francois Glineur, Ion
   Necoara, "Proximal gradient methods with inexact oracle of degree q for composite
   optimization", arXiv:2401.10624, https://arxiv.org/abs/2401.10624. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, François Glineur, and Ion Necoara,
"Proximal gradient methods with inexact oracle of degree q for composite optimization",
arXiv:2401.10624 (arXiv:2401.10624v1), https://arxiv.org/abs/2401.10624 (Optimization Letters,
2024). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_10624/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

import TauCeti.Analysis.Convex.Strong

/-!
# Variational, Smoothness, and Weighted AM–GM Preliminaries

Subdifferential coincidence and composite subgradient calculus bridges, two-sided quadratic
smoothness bounds, and weighted AM–GM inequalities for degree-`q` inexact first-order oracles on
a real inner product space `H`.

## Main declarations

* `Papers.arxiv_2401_10624.subdifferential_subset_innerFrechetSubdiff`
* `Papers.arxiv_2401_10624.innerFrechetSubdiff_eq_subdifferential_of_convex_epigraph`
* `Papers.arxiv_2401_10624.innerLimitingSubdiff_eq_innerFrechetSubdiff_of_convex_epigraph`
* `Papers.arxiv_2401_10624.innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph`
* `Papers.arxiv_2401_10624.mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasFDerivAt`
* `Papers.arxiv_2401_10624.add_mem_innerFrechetSubdiff_erealCompositeObj_of_hasFDerivAt`
* `Papers.arxiv_2401_10624.add_mem_innerLimitingSubdiff_erealCompositeObj_of_hasFDerivAt`
* `Papers.arxiv_2401_10624.add_mem_innerFrechetSubdiff_erealCompositeObj`
* `Papers.arxiv_2401_10624.add_mem_innerLimitingSubdiff_erealCompositeObj`
* `Papers.arxiv_2401_10624.abs_sub_add_inner_le_div_norm_sq`
* `Papers.arxiv_2401_10624.inexactOracle_rpow_le_quad_add`

## Source correspondence

Read against `sn-article.tex` (`arXiv:2401.10624v1`):

* `\label{eq:opt_prblm}` (Section 1, lines 88–91): composite objective modeled directly via
  `TauCeti.erealCompositeObj` and `TauCeti.compositeObj`, with regularizer domain
  `{x | h x ≠ ⊤}` and proximal map `TauCeti.proximalMap`.
* Section 2, Definition 1 & subdifferential preliminaries (lines 116–135): Riesz-identified
  Fréchet and limiting subdifferentials `VariationalAnalysis.innerFrechetSubdiff` and
  `VariationalAnalysis.innerLimitingSubdiff`, together with convex-epigraph coincidence and
  composite subgradient inclusion rules.
* `\label{eq:smth}` (Section 2, lines 137–144): `abs_sub_add_inner_le_div_norm_sq`.
* `\label{eq:apd1}` (Section 2, lines 145–153): `inexactOracle_rpow_le_quad_add`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_10624

open Filter Set Topology
open scoped NNReal InnerProductSpace

/-! ### Convex subdifferential coincidence and composite subgradient calculus -/

section SubdifferentialCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma mem_subdifferential_innerₗ_iff_evalPairing {h : H → EReal} {x g : H} :
    g ∈ TauCeti.subdifferential (innerₗ H) h x ↔
      innerSL ℝ g ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing H) h x := by
  simp only [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply,
    VariationalAnalysis.evalPairing_apply, innerSL_apply_apply]
  refine and_congr_right' (and_congr_right' (forall_congr' fun y ↦ ?_))
  rw [real_inner_comm]

/-- Every global subgradient in `TauCeti.subdifferential (innerₗ H) h x` belongs to the primal
Fréchet subdifferential `VariationalAnalysis.innerFrechetSubdiff h x`. -/
theorem subdifferential_subset_innerFrechetSubdiff (h : H → EReal) (x : H) :
    TauCeti.subdifferential (innerₗ H) h x ⊆ VariationalAnalysis.innerFrechetSubdiff h x :=
  fun _ hg ↦ VariationalAnalysis.mem_innerFrechetSubdiff_iff.2
    (VariationalAnalysis.subdifferential_subset_frechetSubdiff
      (mem_subdifferential_innerₗ_iff_evalPairing.1 hg))

/-- For an extended-real functional `h : H → EReal` with convex epigraph on a real inner product
space `H`, the primal Fréchet subdifferential `VariationalAnalysis.innerFrechetSubdiff h x`
coincides with the global convex subdifferential `TauCeti.subdifferential (innerₗ H) h x`. -/
theorem innerFrechetSubdiff_eq_subdifferential_of_convex_epigraph {h : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff h x = TauCeti.subdifferential (innerₗ H) h x := by
  ext g
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    mem_subdifferential_innerₗ_iff_evalPairing]

/-- For an extended-real functional `h : H → EReal` with convex epigraph on a real inner product
space `H`, the primal limiting subdifferential `VariationalAnalysis.innerLimitingSubdiff h x`
coincides with the primal Fréchet subdifferential `VariationalAnalysis.innerFrechetSubdiff h x`. -/
theorem innerLimitingSubdiff_eq_innerFrechetSubdiff_of_convex_epigraph {h : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff h x = VariationalAnalysis.innerFrechetSubdiff h x := by
  refine Subset.antisymm ?_
    (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff h x)
  intro g hg
  rw [innerFrechetSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    mem_subdifferential_innerₗ_iff_evalPairing]
  rcases VariationalAnalysis.mem_limitingSubdiff_iff.1
    (VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 hg) with
    ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hsub : ∀ n, η n ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing H) h (u n) :=
    fun n ↦ (VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hconv) ▸
      hmem n
  have hall_bot : ∀ z, h z ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential _ (hsub 0)
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hall_bot htop]
  intro y hy_top
  rw [VariationalAnalysis.evalPairing_apply]
  have hle : ∀ n, (h (u n)).toReal + η n (y - u n) ≤ (h y).toReal := fun n ↦
    TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ (hsub n) hy_top
  have hdiff0 : Tendsto (fun n ↦ (η n - innerSL ℝ g) (y - u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (η n - innerSL ℝ g).le_opNorm (y - u n)) ?_
    have h1 : Tendsto (fun n ↦ ‖η n - innerSL ℝ g‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hη.sub_const (innerSL ℝ g))
    have h2 : Tendsto (fun n ↦ ‖y - u n‖) atTop (𝓝 ‖y - x‖) :=
      (tendsto_const_nhds.sub hu).norm
    simpa using h1.mul h2
  have hbase : Tendsto (fun n ↦ (innerSL ℝ g) (y - u n)) atTop (𝓝 ((innerSL ℝ g) (y - x))) :=
    ((innerSL ℝ g).continuous.tendsto (y - x)).comp (tendsto_const_nhds.sub hu)
  have hpair : Tendsto (fun n ↦ η n (y - u n)) atTop (𝓝 ((innerSL ℝ g) (y - x))) := by
    simpa [sub_apply] using hdiff0.add hbase
  exact le_of_tendsto' (hval.add hpair) hle

/-- For an extended-real functional `h : H → EReal` with convex epigraph on a real inner product
space `H`, the primal limiting subdifferential `VariationalAnalysis.innerLimitingSubdiff h x`
coincides with the global convex subdifferential `TauCeti.subdifferential (innerₗ H) h x`. -/
theorem innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph {h : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff h x = TauCeti.subdifferential (innerₗ H) h x := by
  rw [innerLimitingSubdiff_eq_innerFrechetSubdiff_of_convex_epigraph hconv,
    innerFrechetSubdiff_eq_subdifferential_of_convex_epigraph hconv]

/-- Smooth perturbation invariance of `VariationalAnalysis.innerFrechetSubdiff` for the composite
objective `TauCeti.erealCompositeObj F h`: if `F` has Fréchet derivative `innerSL ℝ gx` at `x`, then
`v ∈ innerFrechetSubdiff (erealCompositeObj F h) x ↔ v - gx ∈ innerFrechetSubdiff h x`. -/
theorem mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasFDerivAt
    {F : H → ℝ} {gx : H} {h : H → EReal} {x v : H} (hF : HasFDerivAt F (innerSL ℝ gx) x) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj F h) x ↔
      v - gx ∈ VariationalAnalysis.innerFrechetSubdiff h x := by
  have hcomm : TauCeti.erealCompositeObj F h = fun y ↦ h y + (F y : EReal) :=
    funext fun y ↦ by rw [TauCeti.erealCompositeObj_def, add_comm]
  rw [hcomm, VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hF,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_sub]

/-- If `F : H → ℝ` has Fréchet derivative `innerSL ℝ gx` at `x` and
`p ∈ TauCeti.subdifferential (innerₗ H) h x`, then `gx + p` belongs to the primal Fréchet
subdifferential of `TauCeti.erealCompositeObj F h` at `x`. -/
theorem add_mem_innerFrechetSubdiff_erealCompositeObj_of_hasFDerivAt
    {F : H → ℝ} {gx : H} {h : H → EReal} {x p : H}
    (hF : HasFDerivAt F (innerSL ℝ gx) x) (hp : p ∈ TauCeti.subdifferential (innerₗ H) h x) :
    gx + p ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj F h) x := by
  rw [mem_innerFrechetSubdiff_erealCompositeObj_iff_of_hasFDerivAt hF, add_sub_cancel_left]
  exact subdifferential_subset_innerFrechetSubdiff h x hp

/-- If `F : H → ℝ` has Fréchet derivative `innerSL ℝ gx` at `x` and
`p ∈ TauCeti.subdifferential (innerₗ H) h x`, then `gx + p` belongs to the primal limiting
subdifferential of `TauCeti.erealCompositeObj F h` at `x`. -/
theorem add_mem_innerLimitingSubdiff_erealCompositeObj_of_hasFDerivAt
    {F : H → ℝ} {gx : H} {h : H → EReal} {x p : H}
    (hF : HasFDerivAt F (innerSL ℝ gx) x) (hp : p ∈ TauCeti.subdifferential (innerₗ H) h x) :
    gx + p ∈ VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h) x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ x
    (add_mem_innerFrechetSubdiff_erealCompositeObj_of_hasFDerivAt hF hp)

/-- Superadditivity of `VariationalAnalysis.innerFrechetSubdiff` on `TauCeti.erealCompositeObj F h`
when `gx` is a primal Fréchet subgradient of `F` at `x` and `p` is a global convex subgradient of
`h` at `x`. -/
theorem add_mem_innerFrechetSubdiff_erealCompositeObj
    {F : H → ℝ} {gx : H} {h : H → EReal} {x p : H}
    (hg : gx ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (F y : EReal)) x)
    (hp : p ∈ TauCeti.subdifferential (innerₗ H) h x) :
    gx + p ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj F h) x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_add]
  have hp_fr : innerSL ℝ p ∈ VariationalAnalysis.frechetSubdiff h x :=
    VariationalAnalysis.mem_innerFrechetSubdiff_iff.1
      (subdifferential_subset_innerFrechetSubdiff h x hp)
  have hbot_h : ∀ z, h z ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hp
  have hsum := VariationalAnalysis.add_mem_frechetSubdiff
    (fun z ↦ EReal.coe_ne_bot (F z)) hbot_h
    (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 hg) hp_fr
  rwa [show ((fun y ↦ (F y : EReal)) + h) = TauCeti.erealCompositeObj F h from
    funext fun y ↦ (TauCeti.erealCompositeObj_def F h y).symm] at hsum

/-- If `gx` is a primal Fréchet subgradient of `F` at `x` and `p` is a global convex subgradient of
`h` at `x`, then `gx + p` belongs to `VariationalAnalysis.innerLimitingSubdiff` of
`TauCeti.erealCompositeObj F h` at `x`. -/
theorem add_mem_innerLimitingSubdiff_erealCompositeObj
    {F : H → ℝ} {gx : H} {h : H → EReal} {x p : H}
    (hg : gx ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (F y : EReal)) x)
    (hp : p ∈ TauCeti.subdifferential (innerₗ H) h x) :
    gx + p ∈ VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj F h) x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ x
    (add_mem_innerFrechetSubdiff_erealCompositeObj hg hp)

/-- **Two-sided quadratic smoothness sandwich:** if `F : H → ℝ` has Fréchet derivative
`innerSL ℝ (gradF z)` everywhere and `gradF` is `L_F`-Lipschitz, then
`|F x - (F y + ⟪gradF y, x - y⟫_ℝ)| ≤ (L_F / 2) * ‖x - y‖ ^ 2` for all `x, y : H`. -/
theorem abs_sub_add_inner_le_div_norm_sq {F : H → ℝ} {gradF : H → H} {L_F : ℝ}
    (hderiv : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    (hlip : ∀ x y : H, ‖gradF x - gradF y‖ ≤ L_F * ‖x - y‖) (x y : H) :
    |F x - (F y + ⟪gradF y, x - y⟫_ℝ)| ≤ (L_F / 2) * ‖x - y‖ ^ 2 := by
  have hup := TauCeti.apply_le_add_inner_add_div_norm_sq hderiv hlip y x
  have hneg_deriv : ∀ z : H, HasFDerivAt (-F) (innerSL ℝ ((-gradF) z)) z := fun z ↦ by
    simpa only [Pi.neg_apply, map_neg] using (hderiv z).neg
  have hneg_lip : ∀ u v : H, ‖(-gradF) u - (-gradF) v‖ ≤ L_F * ‖u - v‖ := fun u v ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact hlip u v
  have hlow := TauCeti.apply_le_add_inner_add_div_norm_sq hneg_deriv hneg_lip y x
  simp only [Pi.neg_apply, inner_neg_left] at hlow
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SubdifferentialCalculus

/-! ### Weighted AM–GM quadratic upper bound for degree-`q` error terms -/

section WeightedAMGM

variable {H : Type*} [NormedAddCommGroup H]

/-- **Weighted AM–GM quadratic upper bound on degree-`q` oracle error terms:** for `0 ≤ δ`,
`0 < ρ`, and `0 ≤ q < 2`,
`δ * ‖x - y‖ ^ q ≤ q * ρ * ‖x - y‖ ^ 2 / 2 + (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))`.
-/
theorem inexactOracle_rpow_le_quad_add {δ ρ q : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hq0 : 0 ≤ q) (hq2 : q < 2) (x y : H) :
    δ * ‖x - y‖ ^ q ≤
      q * ρ * ‖x - y‖ ^ 2 / 2 + (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  have h2q : 0 < 2 - q := sub_pos.2 hq2
  let w₁ : ℝ := q / 2
  let w₂ : ℝ := (2 - q) / 2
  let p₁ : ℝ := ρ * ‖x - y‖ ^ 2
  let p₂ : ℝ := δ ^ (2 / (2 - q)) / ρ ^ (q / (2 - q))
  have hw₁ : 0 ≤ w₁ := div_nonneg hq0 zero_le_two
  have hw₂ : 0 ≤ w₂ := div_nonneg h2q.le zero_le_two
  have hp₁ : 0 ≤ p₁ := mul_nonneg hρ.le (sq_nonneg _)
  have hp₂ : 0 ≤ p₂ := div_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hρ.le _)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ (by dsimp [w₁, w₂]; ring)
  have hp₁_pow : p₁ ^ w₁ = ρ ^ (q / 2) * ‖x - y‖ ^ q := by
    dsimp [p₁, w₁]
    rw [Real.mul_rpow hρ.le (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  have hp₂_pow : p₂ ^ w₂ = δ / ρ ^ (q / 2) := by
    dsimp [p₂, w₂]
    rw [Real.div_rpow (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hρ.le _),
      ← Real.rpow_mul hδ, ← Real.rpow_mul hρ.le,
      show 2 / (2 - q) * ((2 - q) / 2) = 1 by field_simp [h2q.ne'],
      show q / (2 - q) * ((2 - q) / 2) = q / 2 by field_simp [h2q.ne'],
      Real.rpow_one]
  have hlhs : p₁ ^ w₁ * p₂ ^ w₂ = δ * ‖x - y‖ ^ q := by
    have hρ_ne : ρ ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    rw [hp₁_pow, hp₂_pow]
    field_simp [hρ_ne]
  have hrhs : w₁ * p₁ + w₂ * p₂ =
      q * ρ * ‖x - y‖ ^ 2 / 2 + (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
    dsimp [w₁, w₂, p₁, p₂]
    ring
  rwa [hlhs, hrhs] at hamgm

end WeightedAMGM

end Papers.arxiv_2401_10624
