module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zih-Syuan Huang, Ching-pei Lee,
   "Regularized Adaptive Momentum Dual Averaging with an Efficient Inexact Subproblem Solver for
   Training Structured Neural Network", arXiv:2403.14398 (v1), https://arxiv.org/abs/2403.14398.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2403_14398.Defs

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proximal-Gradient Subproblem Solver Complexity (`arXiv:2403.14398v1`)

This module formalizes the complexity analysis of the proximal-gradient (PG) inexact subproblem
solver for both the RAMDA dual-averaging subproblem and the ProxGen subproblem. Nuclear-norm
proximal formulas, active constant-rank manifold characterizations, witnesses, and Case-1 errata
counterexamples are formalized in `Papers.arxiv_2403_14398.NuclearNormAndWitnesses`.

All declarations reside in `namespace Papers.arxiv_2403_14398` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Smoothness, strong convexity, and subproblem scaling**:
  `hasLipschitzGrad_pgSmoothPart`, `hasLipschitzGrad_pgSmoothPart_maxDiag`, `ramdaMaxDiag_smul`,
  `hasLipschitzGrad_ramdaScaledSmoothPart`, `hasLipschitzGrad_proxGenSmoothPart`,
  `strongConvex_pgSmoothPart`, `ramdaSmoothPart_eq_mul_ramdaScaledSmoothPart`,
  `ramdaSubproblemObj_eq_mul_ramdaScaledSubproblemObj`,
  `smul_mem_innerLimitingSubdiff_ramdaSubproblemObj`,
  `satisfiesInexactSubproblem_ramda_of_scaled`.
* **PG subproblem solver complexity**:
  `pgStepSubgrad`, `norm_pgStepSubgrad_le`, `pgSolverIter_subgrad_mem_of_resolvent`,
  `pgSolverIter_subgrad_mem_convex`, `pgSolverIter_subgrad_mem_nonconvex`,
  `pgSolverIter_subgrad_bound_of_resolvent`, `pgSolverIter_convex_contraction`,
  `pgSolverIter_convex_suboptimality`, `pgSolverIter_convex_step_norm_sq_le`,
  `pgSolverIter_convex_obj_le`, `pgSolverIter_convex_satisfiesInexactSubproblem`,
  `pgSolverRun_convex_satisfiesInexactSubproblem`, `pgSolverRun_convex_ramda_satisfies`,
  `pgSolverRun_convex_proxGen_satisfies`, `pgSolverRun_nonconvex_satisfiesInexactSubproblem`,
  `pgSolverRun_nonconvex_ramda_satisfies`, `pgSolverRun_nonconvex_proxGen_satisfies`.

## Source correspondence

* Diagonal smoothness and strong convexity (`ramda.tex`:503–507, 564–568, 605–609, 1143–1148):
  `hasLipschitzGrad_pgSmoothPart`, `hasLipschitzGrad_ramdaScaledSmoothPart`,
  `hasLipschitzGrad_proxGenSmoothPart`, `strongConvex_pgSmoothPart`.
* Subproblem scaling `Q_t = α_t Q̄_t` (`ramda.tex`:547–549, 1144–1146):
  `ramdaSubproblemObj_eq_mul_ramdaScaledSubproblemObj`,
  `smul_mem_innerLimitingSubdiff_ramdaSubproblemObj`,
  `satisfiesInexactSubproblem_ramda_of_scaled`.
* `\label{eq:subgradbound}` (`ramda.tex`:1162–1168): `pgStepSubgrad`, `norm_pgStepSubgrad_le`,
  `pgSolverIter_subgrad_mem_of_resolvent`, `pgSolverIter_subgrad_mem_convex`,
  `pgSolverIter_subgrad_mem_nonconvex`, `pgSolverIter_subgrad_bound_of_resolvent`.
* `\label{thm:subproblem}` and `\label{eq:norm2}` (`ramda.tex`:664–673, 1172–1200):
  `pgSolverIter_convex_contraction`, `pgSolverIter_convex_suboptimality`,
  `pgSolverRun_convex_satisfiesInexactSubproblem`, `pgSolverRun_convex_ramda_satisfies`,
  `pgSolverRun_convex_proxGen_satisfies`, `pgSolverRun_nonconvex_satisfiesInexactSubproblem`,
  `pgSolverRun_nonconvex_ramda_satisfies`, `pgSolverRun_nonconvex_proxGen_satisfies`.

## Formalization Notes

See `README.md#formalization-notes` and `NuclearNormAndWitnesses.lean`. Specifically: (1)
Algorithm 1 (`ramda.tex`:547–549) passes unscaled `ε_t` rather than `ε_t / α_t` to `PG` on
`α_t⁻¹ Q_t` (repaired in `pgSolverRun_convex_ramda_satisfies` and
`pgSolverRun_nonconvex_ramda_satisfies`); (2) Algorithm 3 (`ramda.tex`:1526–1531) sets
`θ_t = 1 / ‖P^t‖₂` despite passing `η_t⁻¹ P^t` to `PG` (repaired via
`1 / ramdaMaxDiag (η⁻¹ • p)` in `pgSolverRun_convex_proxGen_satisfies` and
`pgSolverRun_nonconvex_proxGen_satisfies`); (3) Appendix B contains restatement/proof slips
(`ramda.tex`:1138 `O(ε_t⁻¹)` vs `O(log(ε_t⁻¹))`, `ramda.tex`:1174, 1183 `ε`- vs
`(ε / α_t)`-strong convexity, `ramda.tex`:1179 missing exponent `2` in `\label{eq:norm1}`, and
`ramda.tex`:1193 dummy index `k`).
-/

public section

open Filter Finset Function Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_14398

/-! ### Smoothness, strong convexity, and subdifferential scaling of quadratic subproblems -/

section SmoothnessAndScaling

variable {ι : Type*} [Fintype ι]

/-- The quadratic smooth part `pgSmoothPart wAnchor v p` has `L`-Lipschitz Fréchet gradient
`pgSmoothGrad wAnchor v p` whenever `0 ≤ L` and `∀ i, |p i| ≤ L`. -/
theorem hasLipschitzGrad_pgSmoothPart (wAnchor v : EuclideanSpace ℝ ι) {p : ι → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hp : ∀ i, |p i| ≤ L) :
    TauCeti.HasLipschitzGrad L (pgSmoothPart wAnchor v p) (pgSmoothGrad wAnchor v p) := by
  refine ⟨hL, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hfn : pgSmoothPart wAnchor v p =
        fun z ↦ ⟪v, z⟫ + (1 / 2 : ℝ) * ⟪z - wAnchor, diagLin p (z - wAnchor)⟫ := by
      ext z; exact pgSmoothPart_apply wAnchor v p z
    rw [hfn, pgSmoothGrad_apply]
    exact hasFDerivAt_quad_diagLin p wAnchor v w
  · have hdiff : pgSmoothGrad wAnchor v p x - pgSmoothGrad wAnchor v p y = diagLin p (x - y) := by
      rw [pgSmoothGrad_apply, pgSmoothGrad_apply, add_sub_add_left_eq_sub, ← map_sub,
        sub_sub_sub_cancel_right]
    rw [hdiff]
    exact norm_diagLin_apply_le hL hp (x - y)

/-- Specialization of `hasLipschitzGrad_pgSmoothPart` to a nonnegative diagonal preconditioner on
a nonempty finite index type, with smoothness constant `ramdaMaxDiag p`. -/
theorem hasLipschitzGrad_pgSmoothPart_maxDiag [Nonempty ι] (wAnchor v : EuclideanSpace ℝ ι)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    TauCeti.HasLipschitzGrad (ramdaMaxDiag p)
      (pgSmoothPart wAnchor v p) (pgSmoothGrad wAnchor v p) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmax_nonneg : 0 ≤ ramdaMaxDiag p := (hp i₀).trans (le_ramdaMaxDiag p i₀)
  refine hasLipschitzGrad_pgSmoothPart wAnchor v hmax_nonneg fun i ↦ ?_
  rw [abs_of_nonneg (hp i)]
  exact le_ramdaMaxDiag p i

/-- Positive homogeneous scaling of `ramdaMaxDiag` under scalar multiplication. -/
theorem ramdaMaxDiag_smul [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (p : ι → ℝ) :
    ramdaMaxDiag (c • p) = c * ramdaMaxDiag p := by
  refine le_antisymm ?_ ?_
  · rw [ramdaMaxDiag_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_ramdaMaxDiag p i) hc
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
    rw [ramdaMaxDiag_def, hi]
    exact le_ramdaMaxDiag (c • p) i

/-- The scaled RAMDA smooth part `ramdaScaledSmoothPart α w₀ v p` has `L`-Lipschitz gradient
`ramdaScaledSmoothGrad α w₀ v p` whenever `0 ≤ L` and `∀ i, |α⁻¹ * p i| ≤ L`. -/
theorem hasLipschitzGrad_ramdaScaledSmoothPart (α : ℝ) (w₀ v : EuclideanSpace ℝ ι) {p : ι → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hp : ∀ i, |α⁻¹ * p i| ≤ L) :
    TauCeti.HasLipschitzGrad L
      (ramdaScaledSmoothPart α w₀ v p) (ramdaScaledSmoothGrad α w₀ v p) := by
  rw [ramdaScaledSmoothPart_def, ramdaScaledSmoothGrad_def, ← pgSmoothPart_def,
    ← pgSmoothGrad_def]
  exact hasLipschitzGrad_pgSmoothPart w₀ (α⁻¹ • v) hL hp

/-- The ProxGen smooth part `proxGenSmoothPart wPrev m η p` has `L`-Lipschitz gradient
`proxGenSmoothGrad wPrev m η p` whenever `0 ≤ L` and `∀ i, |η⁻¹ * p i| ≤ L`. -/
theorem hasLipschitzGrad_proxGenSmoothPart (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) {p : ι → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hp : ∀ i, |η⁻¹ * p i| ≤ L) :
    TauCeti.HasLipschitzGrad L
      (proxGenSmoothPart wPrev m η p) (proxGenSmoothGrad wPrev m η p) := by
  rw [proxGenSmoothPart_eq_pgSmoothPart]
  have hgrad : proxGenSmoothGrad wPrev m η p = pgSmoothGrad wPrev m (η⁻¹ • p) := by
    ext w i
    rw [proxGenSmoothGrad_apply, pgSmoothGrad_apply]
  rw [hgrad]
  exact hasLipschitzGrad_pgSmoothPart wPrev m hL hp

/-- Strong convexity inequality for `pgSmoothPart wAnchor v p` whenever every diagonal entry
satisfies `μ ≤ p i`. -/
theorem strongConvex_pgSmoothPart (wAnchor v : EuclideanSpace ℝ ι) {p : ι → ℝ} {μ : ℝ}
    (hp : ∀ i, μ ≤ p i) (x z : EuclideanSpace ℝ ι) :
    pgSmoothPart wAnchor v p x + ⟪pgSmoothGrad wAnchor v p x, z - x⟫ + (μ / 2) * ‖z - x‖ ^ 2 ≤
      pgSmoothPart wAnchor v p z := by
  have hexp := quad_diagLin_add_eq p wAnchor v x (z - x)
  have hxz : x + (z - x) = z := by abel
  rw [hxz] at hexp
  have hlow := lower_quad_diagLin hp (z - x)
  rw [pgSmoothPart_apply, pgSmoothPart_apply, pgSmoothGrad_apply]
  linarith

/-- Pointwise scaling between the unscaled RAMDA smooth part and the normalized smooth part when
`α ≠ 0`. -/
theorem ramdaSmoothPart_eq_mul_ramdaScaledSmoothPart {α : ℝ} (hα : α ≠ 0)
    (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) (w : EuclideanSpace ℝ ι) :
    ramdaSmoothPart w₀ v p w = α * ramdaScaledSmoothPart α w₀ v p w := by
  rw [ramdaSmoothPart_apply, ramdaScaledSmoothPart_apply, diagLin_smul,
    FunLike.coe_smul, Pi.smul_apply, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  field_simp [hα]

/-- Pointwise extended-real scaling `ramdaSubproblemObj ψ α w₀ v p w = (α : EReal) *
ramdaScaledSubproblemObj ψ α w₀ v p w` for any `α > 0`. -/
theorem ramdaSubproblemObj_eq_mul_ramdaScaledSubproblemObj (ψ : EuclideanSpace ℝ ι → EReal)
    {α : ℝ} (hα : 0 < α) (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) (w : EuclideanSpace ℝ ι) :
    ramdaSubproblemObj ψ α w₀ v p w =
      (α : EReal) * ramdaScaledSubproblemObj ψ α w₀ v p w := by
  rw [ramdaSubproblemObj_apply, ramdaScaledSubproblemObj_apply,
    ramdaSmoothPart_eq_mul_ramdaScaledSmoothPart hα.ne' w₀ v p w]
  cases hψw : ψ w with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hα, EReal.add_bot, EReal.add_bot, EReal.coe_mul_bot_of_pos hα]
  | top =>
    rw [EReal.coe_mul_top_of_pos hα, EReal.coe_add_top, EReal.coe_add_top,
      EReal.coe_mul_top_of_pos hα]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    ring

/-- Positive scaling of limiting subgradients from the normalized RAMDA objective to the unscaled
RAMDA objective. -/
theorem smul_mem_innerLimitingSubdiff_ramdaSubproblemObj (ψ : EuclideanSpace ℝ ι → EReal)
    {α : ℝ} (hα : 0 < α) (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) {w sBar : EuclideanSpace ℝ ι}
    (hs : sBar ∈ VariationalAnalysis.innerLimitingSubdiff
      (ramdaScaledSubproblemObj ψ α w₀ v p) w) :
    α • sBar ∈ VariationalAnalysis.innerLimitingSubdiff (ramdaSubproblemObj ψ α w₀ v p) w := by
  have hfn : ramdaSubproblemObj ψ α w₀ v p =
      fun z ↦ (α : EReal) * ramdaScaledSubproblemObj ψ α w₀ v p z :=
    funext fun z ↦ ramdaSubproblemObj_eq_mul_ramdaScaledSubproblemObj ψ hα w₀ v p z
  rw [hfn, VariationalAnalysis.innerLimitingSubdiff_smul_of_pos hα]
  exact ⟨sBar, hs, rfl⟩

/-- Reduction of the unscaled RAMDA subproblem inexactness criterion at tolerance `εTol` to the
normalized RAMDA subproblem at tolerance `εTol / α`. -/
theorem satisfiesInexactSubproblem_ramda_of_scaled {ψ : EuclideanSpace ℝ ι → EReal} {α : ℝ}
    (hα : 0 < α) {w₀ v wPrev wHat : EuclideanSpace ℝ ι} {p : ι → ℝ} {εTol : ℝ}
    (hscaled : SatisfiesInexactSubproblem
      (ramdaScaledSubproblemObj ψ α w₀ v p) wPrev wHat (εTol / α)) :
    SatisfiesInexactSubproblem (ramdaSubproblemObj ψ α w₀ v p) wPrev wHat εTol := by
  rw [satisfiesInexactSubproblem_iff] at hscaled ⊢
  rcases hscaled with ⟨⟨sBar, hs_mem, hs_norm⟩, hdesc⟩
  refine ⟨⟨α • sBar, smul_mem_innerLimitingSubdiff_ramdaSubproblemObj ψ hα w₀ v p hs_mem, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hα.le]
    exact (mul_le_mul_of_nonneg_left hs_norm hα.le).trans_eq (mul_div_cancel₀ εTol hα.ne')
  · rw [ramdaSubproblemObj_eq_mul_ramdaScaledSubproblemObj ψ hα w₀ v p wHat,
      ramdaSubproblemObj_eq_mul_ramdaScaledSubproblemObj ψ hα w₀ v p wPrev]
    exact mul_le_mul_of_nonneg_left hdesc (by exact_mod_cast hα.le)

end SmoothnessAndScaling

/-! ### Proximal-gradient subproblem solver rates (convex and nonconvex) -/

section SubproblemSolverRates

variable {ι : Type*} [Fintype ι]

/-- Subgradient residual `∇f(Z^{j+1}) - ∇f(Z^j) - θEff⁻¹ (Z^{j+1} - Z^j)` along a trajectory `Z`
for the quadratic smooth part `pgSmoothPart wAnchor v p`. -/
noncomputable def pgStepSubgrad (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ) (θEff : ℝ≥0)
    (Z : ℕ → EuclideanSpace ℝ ι) (j : ℕ) : EuclideanSpace ℝ ι :=
  pgSmoothGrad wAnchor v p (Z (j + 1)) - pgSmoothGrad wAnchor v p (Z j) -
    (θEff : ℝ)⁻¹ • (Z (j + 1) - Z j)

theorem pgStepSubgrad_def (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ) (θEff : ℝ≥0)
    (Z : ℕ → EuclideanSpace ℝ ι) :
    pgStepSubgrad wAnchor v p θEff Z =
      fun j ↦ pgSmoothGrad wAnchor v p (Z (j + 1)) - pgSmoothGrad wAnchor v p (Z j) -
        (θEff : ℝ)⁻¹ • (Z (j + 1) - Z j) := by rfl

@[simp, grind =]
theorem pgStepSubgrad_apply (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ) (θEff : ℝ≥0)
    (Z : ℕ → EuclideanSpace ℝ ι) (j : ℕ) :
    pgStepSubgrad wAnchor v p θEff Z j =
      pgSmoothGrad wAnchor v p (Z (j + 1)) - pgSmoothGrad wAnchor v p (Z j) -
        (θEff : ℝ)⁻¹ • (Z (j + 1) - Z j) := by rfl

/-- Unconditional residual norm bound `‖pgStepSubgrad ...‖ ≤ (L + θEff⁻¹) * ‖Z (j + 1) - Z j‖`
when `|p i| ≤ L`. -/
theorem norm_pgStepSubgrad_le (wAnchor v : EuclideanSpace ℝ ι) {p : ι → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hp : ∀ i, |p i| ≤ L) (θEff : ℝ≥0) (Z : ℕ → EuclideanSpace ℝ ι) (j : ℕ) :
    ‖pgStepSubgrad wAnchor v p θEff Z j‖ ≤ (L + (θEff : ℝ)⁻¹) * ‖Z (j + 1) - Z j‖ := by
  rw [pgStepSubgrad_apply]
  exact Optimization.norm_sub_inv_smul_le
    ((hasLipschitzGrad_pgSmoothPart wAnchor v hL hp).lipschitz _ _)

/-- Composite limiting-subgradient inclusion along `pgSolverIter` under a resolvent step. -/
theorem pgSolverIter_subgrad_mem_of_resolvent {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {L : ℝ} {θEff : ℝ≥0}
    (hL : 0 ≤ L) (hp : ∀ i, |p i| ≤ L) (hψ : TauCeti.IsProper ψ) (hθ : 0 < θEff) (j : ℕ)
    (hres : pgSolverIter ψ wAnchor v p θEff z₀ (j + 1) ∈
      TauCeti.moreauYosidaResolvent ψ θEff
        (pgSolverIter ψ wAnchor v p θEff z₀ j -
          (θEff : ℝ) • pgSmoothGrad wAnchor v p (pgSolverIter ψ wAnchor v p θEff z₀ j))) :
    pgStepSubgrad wAnchor v p θEff (pgSolverIter ψ wAnchor v p θEff z₀) j ∈
      VariationalAnalysis.innerLimitingSubdiff
        (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ)
        (pgSolverIter ψ wAnchor v p θEff z₀ (j + 1)) :=
  (Optimization.sub_inv_smul_mem_innerLimitingSubdiff_and_norm_le
    (hasLipschitzGrad_pgSmoothPart wAnchor v hL hp) hψ hθ hres).1

/-- Composite limiting-subgradient inclusion for convex, lower semicontinuous, proper regularizers
along `pgSolverIter`. -/
theorem pgSolverIter_subgrad_mem_convex {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {L : ℝ} {θEff : ℝ≥0}
    (hL : 0 ≤ L) (hp : ∀ i, |p i| ≤ L) (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hθ : 0 < θEff) (j : ℕ) :
    pgStepSubgrad wAnchor v p θEff (pgSolverIter ψ wAnchor v p θEff z₀) j ∈
      VariationalAnalysis.innerLimitingSubdiff
        (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ)
        (pgSolverIter ψ wAnchor v p θEff z₀ (j + 1)) := by
  refine pgSolverIter_subgrad_mem_of_resolvent wAnchor v z₀ hL hp hψ hθ j ?_
  rw [pgSolverIter_succ, TauCeti.proxGradStep_def]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent hψ hconv hlsc hθ _

/-- Composite limiting-subgradient inclusion for general nonconvex proper, lower semicontinuous,
bounded-below regularizers along `pgSolverIter`. -/
theorem pgSolverIter_subgrad_mem_nonconvex {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {L : ℝ} {θEff : ℝ≥0}
    (hL : 0 ≤ L) (hp : ∀ i, |p i| ≤ L) (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hbdd : ∃ c : ℝ, ∀ z, (c : EReal) ≤ ψ z)
    (hθ : 0 < θEff) (j : ℕ) :
    pgStepSubgrad wAnchor v p θEff (pgSolverIter ψ wAnchor v p θEff z₀) j ∈
      VariationalAnalysis.innerLimitingSubdiff
        (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ)
        (pgSolverIter ψ wAnchor v p θEff z₀ (j + 1)) := by
  refine pgSolverIter_subgrad_mem_of_resolvent wAnchor v z₀ hL hp hψ hθ j ?_
  rw [pgSolverIter_def]
  exact Optimization.proxGradIter_succ_mem_moreauYosidaResolvent_of_bddBelow
    (pgSmoothGrad wAnchor v p) hlsc hbdd θEff z₀ j

/-- Full explicit composite subgradient inclusion and step-difference residual bound along
`pgSolverIter` whenever the resolvent inclusion holds at step `j`. -/
theorem pgSolverIter_subgrad_bound_of_resolvent {ψ : EuclideanSpace ℝ ι → EReal}
    {wAnchor v z₀ : EuclideanSpace ℝ ι} {p : ι → ℝ} {L : ℝ} {θEff : ℝ≥0}
    (hL : 0 ≤ L) (hp : ∀ i, |p i| ≤ L) (hψ : TauCeti.IsProper ψ) (hθ : 0 < θEff) (j : ℕ)
    (hres : pgSolverIter ψ wAnchor v p θEff z₀ (j + 1) ∈
      TauCeti.moreauYosidaResolvent ψ θEff
        (pgSolverIter ψ wAnchor v p θEff z₀ j -
          (θEff : ℝ) • pgSmoothGrad wAnchor v p (pgSolverIter ψ wAnchor v p θEff z₀ j))) :
    let Z := pgSolverIter ψ wAnchor v p θEff z₀
    pgSmoothGrad wAnchor v p (Z (j + 1)) - pgSmoothGrad wAnchor v p (Z j) -
        (θEff : ℝ)⁻¹ • (Z (j + 1) - Z j) ∈
      VariationalAnalysis.innerLimitingSubdiff
        (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ) (Z (j + 1)) ∧
    ‖pgSmoothGrad wAnchor v p (Z (j + 1)) - pgSmoothGrad wAnchor v p (Z j) -
        (θEff : ℝ)⁻¹ • (Z (j + 1) - Z j)‖ ≤
      (L + (θEff : ℝ)⁻¹) * ‖Z (j + 1) - Z j‖ :=
  ⟨pgSolverIter_subgrad_mem_of_resolvent wAnchor v z₀ hL hp hψ hθ j hres,
    norm_pgStepSubgrad_le wAnchor v hL hp θEff _ j⟩

omit [Fintype ι] in
private lemma pgSolverIter_convex_params {p : ι → ℝ} {μ L : ℝ} {θ : ℝ≥0}
    (hμ : 0 < μ) (hp_lower : ∀ i, μ ≤ p i) (hp_upper : ∀ i, p i ≤ L)
    (hμL : μ ≤ L) (hθ_eq : (θ : ℝ) = 1 / L) :
    0 < L ∧ (∀ i, |p i| ≤ L) ∧ 0 < θ ∧ (θ : ℝ) * μ ≤ 1 ∧ (θ : ℝ) * L ≤ 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  refine ⟨hL, fun i ↦ ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (hμ.trans_le (hp_lower i))]
    exact hp_upper i
  · exact_mod_cast (by rw [hθ_eq]; positivity : (0 : ℝ) < θ)
  · rw [hθ_eq, one_div, inv_mul_le_iff₀ hL]
    linarith
  · rw [hθ_eq]
    field_simp [hL.ne']
    rfl

/-- Linear iterate contraction for `pgSolverIter` in the strongly convex (`0 < μ ≤ p i ≤ L`)
convex-regularizer regime with step size `(θ : ℝ) = 1 / L`. -/
theorem pgSolverIter_convex_contraction {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {μ L : ℝ} {θ : ℝ≥0}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hμ : 0 < μ) (hp_lower : ∀ i, μ ≤ p i) (hp_upper : ∀ i, p i ≤ L)
    (hμL : μ ≤ L) (hθ_eq : (θ : ℝ) = 1 / L)
    {zStar : EuclideanSpace ℝ ι} (hzStar_dom : ψ zStar ≠ ⊤)
    (hzStar_min : ∀ y, ψ y ≠ ⊤ →
      TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ zStar ≤
        TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ y)
    (j : ℕ) :
    ‖pgSolverIter ψ wAnchor v p θ z₀ j - zStar‖ ^ 2 ≤
      (1 - μ / L) ^ j * ‖z₀ - zStar‖ ^ 2 := by
  obtain ⟨hL, hp_abs, hθ, hθμ, hθL⟩ :=
    pgSolverIter_convex_params hμ hp_lower hp_upper hμL hθ_eq
  have hsmooth :=
    (hasLipschitzGrad_pgSmoothPart wAnchor v hL.le hp_abs).apply_le_add_inner_add_div_norm_sq
  have hrate := TauCeti.norm_proxGradIter_sub_sq_le hψ hlsc hconv hθ hsmooth
    (strongConvex_pgSmoothPart wAnchor v hp_lower) hθμ hθL hzStar_dom hzStar_min z₀ j
  have hbase : 1 - (θ : ℝ) * μ = 1 - μ / L := by rw [hθ_eq]; ring
  simpa only [pgSolverIter_def, hbase] using hrate

/-- Linear objective suboptimality decay for `pgSolverIter` in the strongly convex convex regime
with step size `(θ : ℝ) = 1 / L`. -/
theorem pgSolverIter_convex_suboptimality {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {μ L : ℝ} {θ : ℝ≥0}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hμ : 0 < μ) (hp_lower : ∀ i, μ ≤ p i) (hp_upper : ∀ i, p i ≤ L)
    (hμL : μ ≤ L) (hθ_eq : (θ : ℝ) = 1 / L)
    {zStar : EuclideanSpace ℝ ι} (hzStar_dom : ψ zStar ≠ ⊤)
    (hzStar_min : ∀ y, ψ y ≠ ⊤ →
      TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ zStar ≤
        TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ y)
    (j : ℕ) :
    TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ (pgSolverIter ψ wAnchor v p θ z₀ (j + 1)) -
        TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ zStar ≤
      (1 - μ / L) ^ j * (L / 2) * ‖z₀ - zStar‖ ^ 2 := by
  obtain ⟨hL, hp_abs, hθ, hθμ, hθL⟩ :=
    pgSolverIter_convex_params hμ hp_lower hp_upper hμL hθ_eq
  have hsmooth :=
    (hasLipschitzGrad_pgSmoothPart wAnchor v hL.le hp_abs).apply_le_add_inner_add_div_norm_sq
  have hrate := TauCeti.compositeObj_proxGradIter_succ_sub_le hψ hlsc hconv hθ hsmooth
    (strongConvex_pgSmoothPart wAnchor v hp_lower) hμ hθμ hθL hzStar_dom hzStar_min z₀ j
  have hbase : 1 - (θ : ℝ) * μ = 1 - μ / L := by rw [hθ_eq]; ring
  have hdiv : (1 - μ / L) ^ j / (2 * (θ : ℝ)) = (1 - μ / L) ^ j * (L / 2) := by
    rw [hθ_eq]
    field_simp [hL.ne']
  rw [← pgSolverIter_def, hbase, hdiv] at hrate
  exact hrate

/-- Squared step-norm bound `‖Z (j + 1) - Z j‖ ^ 2 ≤ 4 * (1 - μ / L) ^ j * ‖z₀ - zStar‖ ^ 2`
for `pgSolverIter` in the strongly convex convex regime. -/
theorem pgSolverIter_convex_step_norm_sq_le {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {μ L : ℝ} {θ : ℝ≥0}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hμ : 0 < μ) (hp_lower : ∀ i, μ ≤ p i) (hp_upper : ∀ i, p i ≤ L)
    (hμL : μ ≤ L) (hθ_eq : (θ : ℝ) = 1 / L)
    {zStar : EuclideanSpace ℝ ι} (hzStar_dom : ψ zStar ≠ ⊤)
    (hzStar_min : ∀ y, ψ y ≠ ⊤ →
      TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ zStar ≤
        TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ y)
    (j : ℕ) :
    ‖pgSolverIter ψ wAnchor v p θ z₀ (j + 1) - pgSolverIter ψ wAnchor v p θ z₀ j‖ ^ 2 ≤
      4 * (1 - μ / L) ^ j * ‖z₀ - zStar‖ ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hratio_nonneg : 0 ≤ 1 - μ / L := by
    rw [sub_nonneg, div_le_one hL]
    exact hμL
  have hratio_le_one : 1 - μ / L ≤ 1 := by
    have hpos : 0 < μ / L := div_pos hμ hL
    linarith
  have hcontr_j := pgSolverIter_convex_contraction wAnchor v z₀ hψ hlsc hconv hμ hp_lower hp_upper
    hμL hθ_eq hzStar_dom hzStar_min j
  have hcontr_succ := pgSolverIter_convex_contraction wAnchor v z₀ hψ hlsc hconv hμ hp_lower
    hp_upper hμL hθ_eq hzStar_dom hzStar_min (j + 1)
  have hpow_le : (1 - μ / L) ^ (j + 1) ≤ (1 - μ / L) ^ j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hratio_nonneg j) hratio_le_one
  have hcontr_succ' : ‖pgSolverIter ψ wAnchor v p θ z₀ (j + 1) - zStar‖ ^ 2 ≤
      (1 - μ / L) ^ j * ‖z₀ - zStar‖ ^ 2 :=
    hcontr_succ.trans (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _))
  set a : ℝ := ‖pgSolverIter ψ wAnchor v p θ z₀ (j + 1) - zStar‖
  set b : ℝ := ‖pgSolverIter ψ wAnchor v p θ z₀ j - zStar‖
  have htri : ‖pgSolverIter ψ wAnchor v p θ z₀ (j + 1) -
      pgSolverIter ψ wAnchor v p θ z₀ j‖ ≤ a + b := by
    have hsplit : pgSolverIter ψ wAnchor v p θ z₀ (j + 1) -
        pgSolverIter ψ wAnchor v p θ z₀ j =
        (pgSolverIter ψ wAnchor v p θ z₀ (j + 1) - zStar) -
          (pgSolverIter ψ wAnchor v p θ z₀ j - zStar) := by abel
    rw [hsplit]
    exact norm_sub_le _ _
  have hsq_tri : ‖pgSolverIter ψ wAnchor v p θ z₀ (j + 1) -
      pgSolverIter ψ wAnchor v p θ z₀ j‖ ^ 2 ≤ (a + b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hab_sq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  linarith

/-- Objective non-increase along `pgSolverIter` relative to the starting iterate `z₀` when
`(θ : ℝ) = 1 / L` and `∀ i, |p i| ≤ L`. -/
theorem pgSolverIter_convex_obj_le {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {L : ℝ} {θ : ℝ≥0}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hL : 0 < L) (hp : ∀ i, |p i| ≤ L) (hθ_eq : (θ : ℝ) = 1 / L) (j : ℕ) :
    TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ
        (pgSolverIter ψ wAnchor v p θ z₀ (j + 1)) ≤
      TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ z₀ := by
  by_cases hz₀_top : ψ z₀ = ⊤
  · rw [TauCeti.erealCompositeObj_eq_top_iff.2 hz₀_top]
    exact le_top
  · have hθ : 0 < θ := by exact_mod_cast (by rw [hθ_eq]; positivity : (0 : ℝ) < θ)
    have hsmooth :=
      (hasLipschitzGrad_pgSmoothPart wAnchor v hL.le hp).apply_le_add_inner_add_div_norm_sq
    have hθL : (θ : ℝ) * L ≤ 1 := by
      rw [hθ_eq]
      field_simp [hL.ne']
      rfl
    have hmono : ∀ k : ℕ,
        TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ
            (pgSolverIter ψ wAnchor v p θ z₀ (k + 1)) ≤
          TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ z₀ := by
      intro k
      induction k with
      | zero =>
        rw [pgSolverIter_succ, pgSolverIter_zero]
        have hstep := TauCeti.compositeObj_proxGradStep_le hψ hlsc hconv hθ hsmooth hz₀_top
        have hcoeff : 0 ≤ (θ : ℝ) * (1 - (θ : ℝ) * L / 2) := by
          have h1 : 0 ≤ 1 - (θ : ℝ) * L / 2 := by linarith
          exact mul_nonneg (NNReal.coe_nonneg θ) h1
        have hgrad_sq :
            0 ≤ ‖TauCeti.gradMapping (pgSmoothGrad wAnchor v p) ψ θ z₀‖ ^ 2 := sq_nonneg _
        linarith [mul_nonneg hcoeff hgrad_sq]
      | succ k ih =>
        have hstep := TauCeti.compositeObj_proxGradIter_succ_le hψ hlsc hconv hθ hsmooth hθL
          z₀ (Nat.succ_pos k)
        rw [← pgSolverIter_def] at hstep
        exact hstep.trans ih
    have hj_top : ψ (pgSolverIter ψ wAnchor v p θ z₀ (j + 1)) ≠ ⊤ := by
      rw [pgSolverIter_def]
      exact TauCeti.apply_proxGradIter_ne_top _ hψ hlsc hconv hθ z₀ (Nat.succ_pos j)
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) hj_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) hz₀_top, EReal.coe_le_coe_iff]
    exact hmono j

private lemma pow_one_sub_mul_le_of_log_ceil {μ L R εTol : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hR : 0 ≤ R) (hε : 0 < εTol) {j : ℕ}
    (hj : Nat.ceil (2 * (L / μ) * Real.log (R / εTol)) ≤ j) :
    (1 - μ / L) ^ j * R ^ 2 ≤ εTol ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hratio_nonneg : 0 ≤ 1 - μ / L := sub_nonneg.2 ((div_le_one hL).2 hμL)
  have hratio_le_one : 1 - μ / L ≤ 1 := by linarith [div_pos hμ hL]
  by_cases hR_le : R ≤ εTol
  · have hpow_le : (1 - μ / L) ^ j ≤ 1 := pow_le_one₀ hratio_nonneg hratio_le_one
    have hR2 : R ^ 2 ≤ εTol ^ 2 := pow_le_pow_left₀ hR hR_le 2
    exact (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg R)).trans (by simpa using hR2)
  · push Not at hR_le
    have hR_pos : 0 < R := hε.trans hR_le
    have hj_real : 2 * (L / μ) * Real.log (R / εTol) ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hj)
    have hmuL_pos : 0 < μ / L := div_pos hμ hL
    have hjx : 2 * Real.log (R / εTol) ≤ (j : ℝ) * (μ / L) := by
      have hmul := mul_le_mul_of_nonneg_right hj_real hmuL_pos.le
      have hsimp : 2 * (L / μ) * Real.log (R / εTol) * (μ / L) = 2 * Real.log (R / εTol) := by
        field_simp [hμ.ne', hL.ne']
      linarith [hsimp]
    have hexp_base : 1 - μ / L ≤ Real.exp (-(μ / L)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(μ / L))
    have hpow_exp : (1 - μ / L) ^ j ≤ Real.exp (-((j : ℝ) * (μ / L))) := by
      calc
        (1 - μ / L) ^ j ≤ (Real.exp (-(μ / L))) ^ j :=
          pow_le_pow_left₀ hratio_nonneg hexp_base j
        _ = Real.exp ((j : ℕ) * (-(μ / L))) := (Real.exp_nat_mul _ j).symm
        _ = Real.exp (-((j : ℝ) * (μ / L))) := by ring_nf
    have hlog_sq : 2 * Real.log (R / εTol) = Real.log ((R / εTol) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    have hexp_bound : Real.exp (-((j : ℝ) * (μ / L))) ≤ εTol ^ 2 / R ^ 2 := by
      have h1 : Real.exp (-((j : ℝ) * (μ / L))) ≤ Real.exp (-Real.log ((R / εTol) ^ 2)) :=
        Real.exp_le_exp.2 (by linarith)
      have hpos_sq : 0 < (R / εTol) ^ 2 := by positivity
      have h2 : Real.exp (-Real.log ((R / εTol) ^ 2)) = εTol ^ 2 / R ^ 2 := by
        rw [Real.exp_neg, Real.exp_log hpos_sq, div_pow, inv_div]
      exact h1.trans_eq h2
    have hprod := mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_bound) (sq_nonneg R)
    have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_pos.ne'
    have hcancel : εTol ^ 2 / R ^ 2 * R ^ 2 = εTol ^ 2 := by field_simp [hR2_ne]
    linarith [hcancel]

/-- Explicit logarithmic iteration complexity of `pgSolverIter` in the convex strongly convex
regime: for any `εTol > 0` and
`j ≥ Nat.ceil (2 * (L / μ) * Real.log (4 * L * ‖z₀ - zStar‖ / εTol))`,
the iterate `Z (j + 1)` satisfies `SatisfiesInexactSubproblem` at precision `εTol`. -/
theorem pgSolverIter_convex_satisfiesInexactSubproblem {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {μ L εTol : ℝ} {θ : ℝ≥0}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hμ : 0 < μ) (hp_lower : ∀ i, μ ≤ p i) (hp_upper : ∀ i, p i ≤ L)
    (hμL : μ ≤ L) (hθ_eq : (θ : ℝ) = 1 / L)
    {zStar : EuclideanSpace ℝ ι} (hzStar_dom : ψ zStar ≠ ⊤)
    (hzStar_min : ∀ y, ψ y ≠ ⊤ →
      TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ zStar ≤
        TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ y)
    (hε : 0 < εTol) {j : ℕ}
    (hj : Nat.ceil (2 * (L / μ) * Real.log (4 * L * ‖z₀ - zStar‖ / εTol)) ≤ j) :
    SatisfiesInexactSubproblem (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ)
      z₀ (pgSolverIter ψ wAnchor v p θ z₀ (j + 1)) εTol := by
  obtain ⟨hL, hp_abs, hθ, _, _⟩ :=
    pgSolverIter_convex_params hμ hp_lower hp_upper hμL hθ_eq
  have hs_mem := pgSolverIter_subgrad_mem_convex wAnchor v z₀ hL.le hp_abs hψ hlsc hconv hθ j
  have hs_norm := norm_pgStepSubgrad_le wAnchor v hL.le hp_abs θ
    (pgSolverIter ψ wAnchor v p θ z₀) j
  have hstep_sq := pgSolverIter_convex_step_norm_sq_le wAnchor v z₀ hψ hlsc hconv hμ hp_lower
    hp_upper hμL hθ_eq hzStar_dom hzStar_min j
  have hdesc := pgSolverIter_convex_obj_le wAnchor v z₀ hψ hlsc hconv hL hp_abs hθ_eq j
  have hcoeff : L + (θ : ℝ)⁻¹ = 2 * L := by
    rw [hθ_eq, one_div, inv_inv]
    ring
  have hR_bound := pow_one_sub_mul_le_of_log_ceil hμ hμL
    (by positivity : 0 ≤ 4 * L * ‖z₀ - zStar‖) hε hj
  let s := pgStepSubgrad wAnchor v p θ (pgSolverIter ψ wAnchor v p θ z₀) j
  have hs_sq : ‖s‖ ^ 2 ≤ εTol ^ 2 := by
    calc
      ‖s‖ ^ 2 ≤ ((L + (θ : ℝ)⁻¹) *
          ‖pgSolverIter ψ wAnchor v p θ z₀ (j + 1) -
            pgSolverIter ψ wAnchor v p θ z₀ j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hs_norm 2
      _ = (2 * L) ^ 2 *
          ‖pgSolverIter ψ wAnchor v p θ z₀ (j + 1) -
            pgSolverIter ψ wAnchor v p θ z₀ j‖ ^ 2 := by
        rw [hcoeff, mul_pow]
      _ ≤ (2 * L) ^ 2 * (4 * (1 - μ / L) ^ j * ‖z₀ - zStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep_sq (sq_nonneg _)
      _ = (1 - μ / L) ^ j * (4 * L * ‖z₀ - zStar‖) ^ 2 := by ring
      _ ≤ εTol ^ 2 := hR_bound
  have hs_le : ‖s‖ ≤ εTol := by
    have habs := sq_le_sq.1 hs_sq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε] at habs
  rw [satisfiesInexactSubproblem_iff]
  exact ⟨⟨s, hs_mem, hs_le⟩, hdesc⟩

/-- `pgSolverRun` in convex mode (`isConvex = true`) achieves `SatisfiesInexactSubproblem` in at
most `Nat.ceil (2 * (L / μ) * Real.log (4 * L * ‖z₀ - zStar‖ / εTol)) + 1` iterations
(`O(log(ε_t⁻¹))`). -/
theorem pgSolverRun_convex_satisfiesInexactSubproblem {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {μ L εTol : ℝ} {θ : ℝ≥0} {T₂ : ℕ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hμ : 0 < μ) (hp_lower : ∀ i, μ ≤ p i) (hp_upper : ∀ i, p i ≤ L)
    (hμL : μ ≤ L) (hθ_eq : (θ : ℝ) = 1 / L)
    {zStar : EuclideanSpace ℝ ι} (hzStar_dom : ψ zStar ≠ ⊤)
    (hzStar_min : ∀ y, ψ y ≠ ⊤ →
      TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ zStar ≤
        TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ y)
    (hε : 0 < εTol)
    (hT₂ : Nat.ceil (2 * (L / μ) * Real.log (4 * L * ‖z₀ - zStar‖ / εTol)) + 1 ≤ T₂) :
    SatisfiesInexactSubproblem (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ) z₀
      (pgSolverRun (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ) ψ true
        z₀ wAnchor v p θ T₂ εTol) εTol := by
  refine pgSolverRun_satisfies_of_exists ⟨Nat.ceil (2 * (L / μ) *
    Real.log (4 * L * ‖z₀ - zStar‖ / εTol)) + 1, by omega, hT₂, ?_⟩
  rw [pgEffectiveStep_true]
  exact pgSolverIter_convex_satisfiesInexactSubproblem wAnchor v z₀ hψ hlsc hconv hμ hp_lower
    hp_upper hμL hθ_eq hzStar_dom hzStar_min hε le_rfl

/-- Convex `O(log(ε_t⁻¹))` iteration complexity of `pgSolverRun` specialized to the RAMDA
subproblem `ramdaSubproblemObj` via its normalized call (`μ = εStab / α`, `L = LUnscaled / α`). -/
theorem pgSolverRun_convex_ramda_satisfies [Nonempty ι] {ψ : EuclideanSpace ℝ ι → EReal}
    {α εStab εTol : ℝ} (w₀ v wPrev : EuclideanSpace ℝ ι) {p : ι → ℝ} {θScaled : ℝ≥0} {T₂ : ℕ}
    (hα : 0 < α) (hεStab : 0 < εStab)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hp_lower : ∀ i, εStab ≤ p i)
    (hθ_eq : (θScaled : ℝ) = 1 / ramdaMaxDiag (α⁻¹ • p))
    {zStar : EuclideanSpace ℝ ι} (hzStar_dom : ψ zStar ≠ ⊤)
    (hzStar_min : ∀ y, ψ y ≠ ⊤ →
      TauCeti.compositeObj (ramdaScaledSmoothPart α w₀ v p) ψ zStar ≤
        TauCeti.compositeObj (ramdaScaledSmoothPart α w₀ v p) ψ y)
    (hε : 0 < εTol)
    (hT₂ : Nat.ceil (2 * (ramdaMaxDiag p / εStab) *
        Real.log (4 * ramdaMaxDiag p * ‖wPrev - zStar‖ / εTol)) + 1 ≤ T₂) :
    SatisfiesInexactSubproblem (ramdaSubproblemObj ψ α w₀ v p) wPrev
      (pgSolverRun (ramdaScaledSubproblemObj ψ α w₀ v p) ψ true
        wPrev w₀ (α⁻¹ • v) (α⁻¹ • p) θScaled T₂ (εTol / α)) εTol := by
  refine satisfiesInexactSubproblem_ramda_of_scaled hα ?_
  have hp_scaled_pos : ∀ i, εStab / α ≤ (α⁻¹ • p) i := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hp_lower i) hα.le
  have hmax_eq : ramdaMaxDiag (α⁻¹ • p) = α⁻¹ * ramdaMaxDiag p :=
    ramdaMaxDiag_smul (inv_nonneg.2 hα.le) p
  have hμ_pos : 0 < εStab / α := div_pos hεStab hα
  have hμL : εStab / α ≤ ramdaMaxDiag (α⁻¹ • p) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hp_scaled_pos i₀).trans (le_ramdaMaxDiag (α⁻¹ • p) i₀)
  have hT₂' : Nat.ceil (2 * (ramdaMaxDiag (α⁻¹ • p) / (εStab / α)) *
      Real.log (4 * ramdaMaxDiag (α⁻¹ • p) * ‖wPrev - zStar‖ / (εTol / α))) + 1 ≤ T₂ := by
    have h1 : ramdaMaxDiag (α⁻¹ • p) / (εStab / α) = ramdaMaxDiag p / εStab := by
      rw [hmax_eq]
      field_simp [hα.ne', hεStab.ne']
    have h2 : 4 * ramdaMaxDiag (α⁻¹ • p) * ‖wPrev - zStar‖ / (εTol / α) =
        4 * ramdaMaxDiag p * ‖wPrev - zStar‖ / εTol := by
      rw [hmax_eq]
      field_simp [hα.ne', hε.ne']
    rwa [h1, h2]
  rw [ramdaScaledSubproblemObj_def, ramdaScaledSmoothPart_def, ← pgSmoothPart_def]
  refine pgSolverRun_convex_satisfiesInexactSubproblem w₀ (α⁻¹ • v) wPrev hψ hlsc hconv
    hμ_pos hp_scaled_pos (le_ramdaMaxDiag (α⁻¹ • p)) hμL hθ_eq hzStar_dom ?_
    (div_pos hε hα) hT₂'
  intro y hy
  simpa only [pgSmoothPart_def, ← ramdaScaledSmoothPart_def] using hzStar_min y hy

/-- Convex `O(log(ε_t⁻¹))` iteration complexity of `pgSolverRun` specialized to the ProxGen
subproblem `proxGenSubproblemObj` (`μ = δ / η`, `L = ramdaMaxDiag (η⁻¹ • p)`). -/
theorem pgSolverRun_convex_proxGen_satisfies [Nonempty ι] {ψ : EuclideanSpace ℝ ι → EReal}
    {η δ εTol : ℝ} (wPrev m : EuclideanSpace ℝ ι) {p : ι → ℝ} {θ : ℝ≥0} {T₂ : ℕ}
    (hη : 0 < η) (hδ : 0 < δ)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ ι × ℝ | ψ q.1 ≤ q.2})
    (hp_lower : ∀ i, δ ≤ p i)
    (hθ_eq : (θ : ℝ) = 1 / ramdaMaxDiag (η⁻¹ • p))
    {zStar : EuclideanSpace ℝ ι} (hzStar_dom : ψ zStar ≠ ⊤)
    (hzStar_min : ∀ y, ψ y ≠ ⊤ →
      TauCeti.compositeObj (proxGenSmoothPart wPrev m η p) ψ zStar ≤
        TauCeti.compositeObj (proxGenSmoothPart wPrev m η p) ψ y)
    (hε : 0 < εTol)
    (hT₂ : Nat.ceil (2 * (ramdaMaxDiag p / δ) *
        Real.log (4 * ramdaMaxDiag (η⁻¹ • p) * ‖wPrev - zStar‖ / εTol)) + 1 ≤ T₂) :
    SatisfiesInexactSubproblem (proxGenSubproblemObj ψ wPrev m η p) wPrev
      (pgSolverRun (proxGenSubproblemObj ψ wPrev m η p) ψ true
        wPrev wPrev m (η⁻¹ • p) θ T₂ εTol) εTol := by
  have hp_scaled_pos : ∀ i, δ / η ≤ (η⁻¹ • p) i := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hp_lower i) hη.le
  have hmax_eq : ramdaMaxDiag (η⁻¹ • p) = η⁻¹ * ramdaMaxDiag p :=
    ramdaMaxDiag_smul (inv_nonneg.2 hη.le) p
  have hμ_pos : 0 < δ / η := div_pos hδ hη
  have hμL : δ / η ≤ ramdaMaxDiag (η⁻¹ • p) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hp_scaled_pos i₀).trans (le_ramdaMaxDiag (η⁻¹ • p) i₀)
  have hT₂' : Nat.ceil (2 * (ramdaMaxDiag (η⁻¹ • p) / (δ / η)) *
      Real.log (4 * ramdaMaxDiag (η⁻¹ • p) * ‖wPrev - zStar‖ / εTol)) + 1 ≤ T₂ := by
    have h1 : ramdaMaxDiag (η⁻¹ • p) / (δ / η) = ramdaMaxDiag p / δ := by
      rw [hmax_eq]
      field_simp [hη.ne', hδ.ne']
    rwa [h1]
  rw [proxGenSubproblemObj_def, proxGenSmoothPart_eq_pgSmoothPart]
  refine pgSolverRun_convex_satisfiesInexactSubproblem wPrev m wPrev hψ hlsc hconv
    hμ_pos hp_scaled_pos (le_ramdaMaxDiag (η⁻¹ • p)) hμL hθ_eq hzStar_dom ?_ hε hT₂'
  intro y hy
  simpa only [← proxGenSmoothPart_eq_pgSmoothPart] using hzStar_min y hy

private lemma moreauYosidaResolvent_nonempty_of_pgSmooth_bddBelow
    {ψ : EuclideanSpace ℝ ι → EReal} {wAnchor v : EuclideanSpace ℝ ι} {p : ι → ℝ}
    {L QStar : ℝ} {θEff : ℝ≥0} (hL : 0 < L) (hp : ∀ i, |p i| ≤ L)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ) (hθEff : (θEff : ℝ) = 1 / (2 * L))
    (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ z)
    (x : EuclideanSpace ℝ ι) :
    (TauCeti.moreauYosidaResolvent ψ θEff x).Nonempty := by
  let τ₀ : ℝ≥0 := (3 / 2 : ℝ≥0) * θEff
  have hθ_pos : 0 < θEff := by exact_mod_cast (by rw [hθEff]; positivity : (0 : ℝ) < θEff)
  have hτ_lt : θEff < τ₀ := lt_mul_of_one_lt_left hθ_pos (by norm_num)
  have hτ_pos : 0 < τ₀ := hθ_pos.trans hτ_lt
  have hτ_eq : (τ₀ : ℝ) = 3 / (4 * L) := by
    simp only [τ₀, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, hθEff]
    ring
  refine TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous (x₀ := wAnchor)
    hlsc hτ_lt ?_
  let c₀ : ℝ := QStar - ⟪v, wAnchor⟫ - 3 * ‖v‖ ^ 2 / (2 * L)
  have hle : (c₀ : EReal) ≤ TauCeti.moreauYosida ψ τ₀ wAnchor := by
    rw [TauCeti.moreauYosida_eq_iInf]
    refine le_iInf fun z ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos wAnchor z]
    by_cases hz : ψ z = ⊤
    · rw [hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · rw [← EReal.coe_toReal hz (hψ.ne_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff,
        dist_comm, dist_eq_norm]
      have hq := hQStar z hz
      rw [TauCeti.compositeObj_def, pgSmoothPart_apply] at hq
      have hquad : ⟪z - wAnchor, diagLin p (z - wAnchor)⟫ ≤ L * ‖z - wAnchor‖ ^ 2 :=
        upper_quad_diagLin (fun i ↦ (le_abs_self (p i)).trans (hp i)) (z - wAnchor)
      have hlin : ⟪v, z⟫ ≤ ⟪v, wAnchor⟫ + ‖v‖ * ‖z - wAnchor‖ := by
        have hdecomp : ⟪v, z⟫ = ⟪v, wAnchor⟫ + ⟪v, z - wAnchor⟫ := by
          rw [inner_sub_right]
          ring
        linarith [real_inner_le_norm v (z - wAnchor)]
      have hsq : 0 ≤ (L * ‖z - wAnchor‖ - 3 * ‖v‖) ^ 2 := sq_nonneg _
      have hdiv_tau : ‖z - wAnchor‖ ^ 2 / (2 * (τ₀ : ℝ)) = (2 * L / 3) * ‖z - wAnchor‖ ^ 2 := by
        rw [hτ_eq]
        field_simp [hL.ne']
        ring
      have hc₀_mul : 6 * L * c₀ = 6 * L * QStar - 6 * L * ⟪v, wAnchor⟫ - 9 * ‖v‖ ^ 2 := by
        simp only [c₀]
        field_simp [hL.ne']
        ring
      have hmul : 6 * L * c₀ ≤ 6 * L * ((ψ z).toReal + ‖z - wAnchor‖ ^ 2 / (2 * (τ₀ : ℝ))) := by
        rw [hdiv_tau]
        nlinarith [hq, hquad, hlin, hsq, hc₀_mul]
      exact le_of_mul_le_mul_left hmul (by positivity : 0 < 6 * L)
  intro hbot
  rw [hbot] at hle
  exact EReal.coe_ne_bot c₀ (le_bot_iff.1 hle)

/-- Nonconvex `O(ε_t⁻²)` iteration complexity of `pgSolverRun` (`isConvex = false`, halved step
size `pgEffectiveStep false θ = θ / 2 = 1 / (2 * L)`): whenever `1 ≤ T₂` and
`18 * L * (compositeObj (pgSmoothPart wAnchor v p) ψ z₀ - QStar) ≤ εTol ^ 2 * T₂`,
`pgSolverRun` returns an iterate satisfying `SatisfiesInexactSubproblem`. -/
theorem pgSolverRun_nonconvex_satisfiesInexactSubproblem {ψ : EuclideanSpace ℝ ι → EReal}
    (wAnchor v z₀ : EuclideanSpace ℝ ι) {p : ι → ℝ} {L QStar εTol : ℝ} {θ : ℝ≥0} {T₂ : ℕ}
    (hL : 0 < L) (hp : ∀ i, |p i| ≤ L)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ) (hθ_eq : (θ : ℝ) = 1 / L)
    (hz₀ : ψ z₀ ≠ ⊤)
    (hQStar : ∀ z, ψ z ≠ ⊤ →
      QStar ≤ TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ z)
    (hε : 0 < εTol) (hT₂_pos : 1 ≤ T₂)
    (hT₂ : 18 * L * (TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ z₀ - QStar) ≤
      εTol ^ 2 * (T₂ : ℝ)) :
    SatisfiesInexactSubproblem (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ) z₀
      (pgSolverRun (TauCeti.erealCompositeObj (pgSmoothPart wAnchor v p) ψ) ψ false
        z₀ wAnchor v p θ T₂ εTol) εTol := by
  have hsmooth := hasLipschitzGrad_pgSmoothPart wAnchor v hL.le hp
  have hθEff_eq : ((pgEffectiveStep false θ : ℝ≥0) : ℝ) = 1 / (2 * L) := by
    rw [pgEffectiveStep_false, NNReal.coe_div, NNReal.coe_ofNat, hθ_eq]
    ring
  have hθEff_pos : 0 < pgEffectiveStep false θ := by
    exact_mod_cast (by rw [hθEff_eq]; positivity : (0 : ℝ) < pgEffectiveStep false θ)
  have hθL : ((pgEffectiveStep false θ : ℝ≥0) : ℝ) * L < 1 := by
    rw [hθEff_eq]
    have : 1 / (2 * L) * L = 1 / 2 := by field_simp [hL.ne']
    linarith
  have hbound : (L + ((pgEffectiveStep false θ : ℝ≥0) : ℝ)⁻¹) ^ 2 *
      (TauCeti.compositeObj (pgSmoothPart wAnchor v p) ψ z₀ - QStar) ≤
      (1 / (2 * ((pgEffectiveStep false θ : ℝ≥0) : ℝ)) - L / 2) * εTol ^ 2 * (T₂ : ℝ) := by
    have h1 : L + ((pgEffectiveStep false θ : ℝ≥0) : ℝ)⁻¹ = 3 * L := by
      rw [hθEff_eq]
      field_simp [hL.ne']
      ring
    have h2 : 1 / (2 * ((pgEffectiveStep false θ : ℝ≥0) : ℝ)) - L / 2 = L / 2 := by
      rw [hθEff_eq]
      field_simp [hL.ne']
      ring
    rw [h1, h2]
    nlinarith [hL]
  have hne : ∀ k, (TauCeti.moreauYosidaResolvent ψ (pgEffectiveStep false θ)
      (TauCeti.proxGradIter (pgSmoothGrad wAnchor v p) ψ (pgEffectiveStep false θ) z₀ k -
        ((pgEffectiveStep false θ : ℝ≥0) : ℝ) •
          pgSmoothGrad wAnchor v p
            (TauCeti.proxGradIter (pgSmoothGrad wAnchor v p) ψ
              (pgEffectiveStep false θ) z₀ k))).Nonempty :=
    fun _ ↦ moreauYosidaResolvent_nonempty_of_pgSmooth_bddBelow hL hp hψ hlsc hθEff_eq hQStar _
  obtain ⟨j, hj_lt, s, hs_mem, hs_norm, hdesc⟩ :=
    Optimization.exists_mem_innerLimitingSubdiff_proxGradIter
      hsmooth hψ hθEff_pos hθL hz₀ hne hQStar hε hT₂_pos hbound
  refine pgSolverRun_satisfies_of_exists ⟨j + 1, Nat.succ_pos j, hj_lt, ?_⟩
  rw [satisfiesInexactSubproblem_iff]
  have hres := TauCeti.proximalMap_mem_of_nonempty (hne j)
  rw [← TauCeti.proxGradStep_def, ← TauCeti.proxGradIter_succ] at hres
  have hjk_top : ψ (TauCeti.proxGradIter (pgSmoothGrad wAnchor v p) ψ
      (pgEffectiveStep false θ) z₀ (j + 1)) ≠ ⊤ :=
    Optimization.apply_ne_top_of_mem_moreauYosidaResolvent_of_isProper hψ hθEff_pos hres
  rw [pgSolverIter_def]
  refine ⟨⟨s, hs_mem, hs_norm⟩, ?_⟩
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) hjk_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) hz₀, EReal.coe_le_coe_iff]
  exact hdesc

/-- Nonconvex `O(ε_t⁻²)` iteration complexity of `pgSolverRun` specialized to the RAMDA
subproblem `ramdaSubproblemObj` via its normalized call. -/
theorem pgSolverRun_nonconvex_ramda_satisfies [Nonempty ι] {ψ : EuclideanSpace ℝ ι → EReal}
    {α QBarStar εTol : ℝ} (w₀ v wPrev : EuclideanSpace ℝ ι) {p : ι → ℝ} {θScaled : ℝ≥0}
    {T₂ : ℕ} (hα : 0 < α) (hp : ∀ i, 0 < p i)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hθ_eq : (θScaled : ℝ) = 1 / ramdaMaxDiag (α⁻¹ • p))
    (hwPrev : ψ wPrev ≠ ⊤)
    (hQBarStar : ∀ z, ψ z ≠ ⊤ →
      QBarStar ≤ TauCeti.compositeObj (ramdaScaledSmoothPart α w₀ v p) ψ z)
    (hε : 0 < εTol) (hT₂_pos : 1 ≤ T₂)
    (hT₂ : 18 * ramdaMaxDiag (α⁻¹ • p) *
        (TauCeti.compositeObj (ramdaScaledSmoothPart α w₀ v p) ψ wPrev - QBarStar) ≤
      (εTol / α) ^ 2 * (T₂ : ℝ)) :
    SatisfiesInexactSubproblem (ramdaSubproblemObj ψ α w₀ v p) wPrev
      (pgSolverRun (ramdaScaledSubproblemObj ψ α w₀ v p) ψ false
        wPrev w₀ (α⁻¹ • v) (α⁻¹ • p) θScaled T₂ (εTol / α)) εTol := by
  refine satisfiesInexactSubproblem_ramda_of_scaled hα ?_
  have hp_scaled_pos : ∀ i, 0 < (α⁻¹ • p) i := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hα) (hp i)
  have hL_pos : 0 < ramdaMaxDiag (α⁻¹ • p) := ramdaMaxDiag_pos hp_scaled_pos
  have hp_abs : ∀ i, |(α⁻¹ • p) i| ≤ ramdaMaxDiag (α⁻¹ • p) := fun i ↦ by
    rw [abs_of_pos (hp_scaled_pos i)]
    exact le_ramdaMaxDiag (α⁻¹ • p) i
  rw [ramdaScaledSubproblemObj_def, ramdaScaledSmoothPart_def, ← pgSmoothPart_def]
  refine pgSolverRun_nonconvex_satisfiesInexactSubproblem (QStar := QBarStar) w₀ (α⁻¹ • v) wPrev
    hL_pos hp_abs hψ hlsc hθ_eq hwPrev ?_ (div_pos hε hα) hT₂_pos ?_
  · intro z hz
    simpa only [pgSmoothPart_def, ← ramdaScaledSmoothPart_def] using hQBarStar z hz
  · simpa only [pgSmoothPart_def, ← ramdaScaledSmoothPart_def] using hT₂

/-- Nonconvex `O(ε_t⁻²)` iteration complexity of `pgSolverRun` specialized to the ProxGen
subproblem `proxGenSubproblemObj`. -/
theorem pgSolverRun_nonconvex_proxGen_satisfies [Nonempty ι] {ψ : EuclideanSpace ℝ ι → EReal}
    {η QStar εTol : ℝ} (wPrev m : EuclideanSpace ℝ ι) {p : ι → ℝ} {θ : ℝ≥0} {T₂ : ℕ}
    (hη : 0 < η) (hp : ∀ i, 0 < p i)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hθ_eq : (θ : ℝ) = 1 / ramdaMaxDiag (η⁻¹ • p))
    (hwPrev : ψ wPrev ≠ ⊤)
    (hQStar : ∀ z, ψ z ≠ ⊤ →
      QStar ≤ TauCeti.compositeObj (proxGenSmoothPart wPrev m η p) ψ z)
    (hε : 0 < εTol) (hT₂_pos : 1 ≤ T₂)
    (hT₂ : 18 * ramdaMaxDiag (η⁻¹ • p) *
        (TauCeti.compositeObj (proxGenSmoothPart wPrev m η p) ψ wPrev - QStar) ≤
      εTol ^ 2 * (T₂ : ℝ)) :
    SatisfiesInexactSubproblem (proxGenSubproblemObj ψ wPrev m η p) wPrev
      (pgSolverRun (proxGenSubproblemObj ψ wPrev m η p) ψ false
        wPrev wPrev m (η⁻¹ • p) θ T₂ εTol) εTol := by
  have hp_scaled_pos : ∀ i, 0 < (η⁻¹ • p) i := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hη) (hp i)
  have hL_pos : 0 < ramdaMaxDiag (η⁻¹ • p) := ramdaMaxDiag_pos hp_scaled_pos
  have hp_abs : ∀ i, |(η⁻¹ • p) i| ≤ ramdaMaxDiag (η⁻¹ • p) := fun i ↦ by
    rw [abs_of_pos (hp_scaled_pos i)]
    exact le_ramdaMaxDiag (η⁻¹ • p) i
  rw [proxGenSubproblemObj_def, proxGenSmoothPart_eq_pgSmoothPart]
  refine pgSolverRun_nonconvex_satisfiesInexactSubproblem (QStar := QStar) wPrev m wPrev hL_pos
    hp_abs hψ hlsc hθ_eq hwPrev ?_ hε hT₂_pos ?_
  · intro z hz
    simpa only [← proxGenSmoothPart_eq_pgSmoothPart] using hQStar z hz
  · simpa only [← proxGenSmoothPart_eq_pgSmoothPart] using hT₂

end SubproblemSolverRates

end Papers.arxiv_2403_14398
