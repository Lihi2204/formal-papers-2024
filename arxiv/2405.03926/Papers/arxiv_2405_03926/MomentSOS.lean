module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyoung Choi, Jiawang Nie, Xindong Tang,
   Suhan Zhong, "Generalized Nash equilibrium problems with quasi-linear constraints",
   arXiv:2405.03926, https://arxiv.org/abs/2405.03926. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Optimization.SumOfSquares.FiniteVariety
public import Papers.arxiv_2405_03926.BranchingDefs
public import Papers.arxiv_2405_03926.Examples
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Moment–SOS Relaxations, Flat Truncation, and Finite-Variety Convergence

This module formalizes Section 5 ("Solving Polynomial Optimization") and the Section 2.1–2.2
Moment–SOS preliminaries on `PolyOptProblem` of `arXiv:2405.03926`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_03926.PolyOptProblem.constraintHalfDeg`,
  `Papers.arxiv_2405_03926.PolyOptProblem.minRelaxOrder`,
  `Papers.arxiv_2405_03926.PolyOptProblem.momentFeasibleSet`,
  `Papers.arxiv_2405_03926.PolyOptProblem.momentOptVal`,
  `Papers.arxiv_2405_03926.PolyOptProblem.momentOptValEReal`,
  `Papers.arxiv_2405_03926.PolyOptProblem.IsMomentMinimizer`,
  `Papers.arxiv_2405_03926.PolyOptProblem.sosFeasibleSet`,
  `Papers.arxiv_2405_03926.PolyOptProblem.sosOptVal`,
  `Papers.arxiv_2405_03926.PolyOptProblem.sosOptValEReal`: relaxation degrees `d₀`, `d₁`,
  primal moment relaxation `(5.2)`, dual SOS relaxation `(5.3)`, and weak duality bounds.
- `Papers.arxiv_2405_03926.PolyOptProblem.idealPlusQMod`,
  `Papers.arxiv_2405_03926.mem_idealPlusQMod_of_forall_eval_pos`,
  `Papers.arxiv_2405_03926.tendsto_sosOptVal_atTop_optVal`,
  `Papers.arxiv_2405_03926.tendsto_momentOptVal_atTop_optVal`: Archimedean quadratic modules
  `Ideal[Φ] + QM[Ψ]`, Putinar's Positivstellensatz, and asymptotic Moment–SOS convergence.
- `Papers.arxiv_2405_03926.extract_minimizers_of_isMomentMinimizer_of_isFlatMomentMatrix`,
  `Papers.arxiv_2405_03926.momentFeasibleSet_eq_empty_imp_feasibleSet_eq_empty`,
  `Papers.arxiv_2405_03926.mem_playerMinimizerSet_of_verifyGNEPOP_momentOptValEReal_nonneg`:
  Curto–Fialkow flat truncation `(5.4)` minimizer extraction, Algorithm 5.1 infeasibility
  certificates, and early-stopping GNE verification `(4.2)`.
- `Papers.arxiv_2405_03926.extractedFirstMomentVec`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.IsBranchingPOP`,
  `Papers.arxiv_2405_03926.branchingPOP_infeasible_eventually_moment_infeasible`,
  `Papers.arxiv_2405_03926.branchingPOP_feasible_eventually_exact_and_flat`,
  `Papers.arxiv_2405_03926.ae_firstKKTPOP_or_branchMinPOP_eventually_unique_minimizer`:
  first-order moment extraction `u^{(k)}` `(5.5)`, finite-variety convergence, and rank-`1`
  uniqueness for generic positive-definite `Θ`.
- `Papers.arxiv_2405_03926.example3_1_firstKKTPOP_zeroLocus_finite`,
  `Papers.arxiv_2405_03926.example3_1_firstKKTPOP_eventually_rank_one`: joint intended-domain
  non-vacuity on `example3_1GNEP`.

## Source correspondence

- `main.tex`, Section 2 (`Ideal[h] + QM[g]`, Archimedean
  condition, Putinar's Positivstellensatz, lines 513–597).
- `main.tex`, Section 5 (`eq:pop`, `eq:mom`, `eq:sos`, `eq:rank`,
  `alg:mom-sos`, `eq:uk`, and finite-variety convergence theorem, lines 1384–1560).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_03926

open MvPolynomial Optimization.SumOfSquares

/-! ### Relaxation degrees, primal moment `(5.2)`, dual SOS `(5.3)`, and weak duality -/

namespace PolyOptProblem

/-- Half-degree ceiling `d₀ = max_{p ∈ Φ ∪ Ψ} ⌈deg(p)/2⌉` of the constraints of a POP. -/
noncomputable def constraintHalfDeg {σ : Type*} (P : PolyOptProblem σ) : ℕ :=
  max (P.eqPolys.sup polyHalfDegree) (P.ineqPolys.sup polyHalfDegree)

/-- Definitional unfolding of `PolyOptProblem.constraintHalfDeg`. -/
theorem constraintHalfDeg_def {σ : Type*} (P : PolyOptProblem σ) :
    P.constraintHalfDeg = max (P.eqPolys.sup polyHalfDegree) (P.ineqPolys.sup polyHalfDegree) := by
  rfl

/-- Alternative characterization of `constraintHalfDeg` as the supremum over `eqPolys ∪ ineqPolys`.
-/
theorem constraintHalfDeg_eq_sup_union {σ : Type*} (P : PolyOptProblem σ) :
    P.constraintHalfDeg =
      (@Max.max (Finset _) (@Finset.instMax _ (Classical.decEq _))
        P.eqPolys P.ineqPolys).sup polyHalfDegree := by
  rw [constraintHalfDeg_def,
    @Finset.sup_union _ _ _ _ P.eqPolys P.ineqPolys _ (Classical.decEq _)]

/-- Every equality constraint polynomial has half-degree at most `P.constraintHalfDeg`. -/
theorem polyHalfDegree_le_constraintHalfDeg_of_mem_eqPolys {σ : Type*} {P : PolyOptProblem σ}
    {p : MvPolynomial σ ℝ} (hp : p ∈ P.eqPolys) :
    polyHalfDegree p ≤ P.constraintHalfDeg :=
  (Finset.le_sup hp).trans (le_max_left _ _)

/-- Every inequality constraint polynomial has half-degree at most `P.constraintHalfDeg`. -/
theorem polyHalfDegree_le_constraintHalfDeg_of_mem_ineqPolys {σ : Type*} {P : PolyOptProblem σ}
    {q : MvPolynomial σ ℝ} (hq : q ∈ P.ineqPolys) :
    polyHalfDegree q ≤ P.constraintHalfDeg :=
  (Finset.le_sup hq).trans (le_max_right _ _)

/-- Minimum Moment–SOS relaxation order `d₁ = max(⌈deg(f)/2⌉, d₀)` of a POP. -/
noncomputable def minRelaxOrder {σ : Type*} (P : PolyOptProblem σ) : ℕ :=
  max (polyHalfDegree P.obj) P.constraintHalfDeg

/-- Definitional unfolding of `PolyOptProblem.minRelaxOrder`. -/
theorem minRelaxOrder_def {σ : Type*} (P : PolyOptProblem σ) :
    P.minRelaxOrder = max (polyHalfDegree P.obj) P.constraintHalfDeg := by
  rfl

/-- The constraint half-degree `d₀` is bounded above by `P.minRelaxOrder`. -/
theorem constraintHalfDeg_le_minRelaxOrder {σ : Type*} (P : PolyOptProblem σ) :
    P.constraintHalfDeg ≤ P.minRelaxOrder :=
  le_max_right _ _

/-- The objective half-degree `⌈deg(f)/2⌉` is bounded above by `P.minRelaxOrder`. -/
theorem polyHalfDegree_obj_le_minRelaxOrder {σ : Type*} (P : PolyOptProblem σ) :
    polyHalfDegree P.obj ≤ P.minRelaxOrder :=
  le_max_left _ _

/-- Feasible set of the order-`k` moment relaxation (`y_0 = 1`, `M_k[y] ⪰ 0`, `L_p^{(k)}[y] = 0`
for `p ∈ Φ`, and `L_q^{(k)}[y] ⪰ 0` for `q ∈ Ψ`). -/
def momentFeasibleSet {σ : Type*} [Fintype σ] (P : PolyOptProblem σ) (k : ℕ) :
    Set (BoundedDegreeIndex σ (2 * k) → ℝ) :=
  {y | IsMomentOrderRel P.eqPolys P.ineqPolys k y}

/-- Definitional unfolding of `PolyOptProblem.momentFeasibleSet`. -/
theorem momentFeasibleSet_def {σ : Type*} [Fintype σ] (P : PolyOptProblem σ) (k : ℕ) :
    P.momentFeasibleSet k = {y | IsMomentOrderRel P.eqPolys P.ineqPolys k y} := by
  rfl

/-- Membership characterization for `PolyOptProblem.momentFeasibleSet`. -/
@[simp] theorem mem_momentFeasibleSet_iff {σ : Type*} [Fintype σ] {P : PolyOptProblem σ}
    {k : ℕ} {y : BoundedDegreeIndex σ (2 * k) → ℝ} :
    y ∈ P.momentFeasibleSet k ↔ IsMomentOrderRel P.eqPolys P.ineqPolys k y := by
  rfl

/-- Real-valued optimal value `f_{mom, k} = inf_{y ∈ momFeas(k)} ⟨f, y⟩` of the order-`k` moment
relaxation. -/
noncomputable def momentOptVal {σ : Type*} [Fintype σ] (P : PolyOptProblem σ) (k : ℕ) : ℝ :=
  sInf ((fun y ↦ truncatedRieszMap k y P.obj) '' P.momentFeasibleSet k)

/-- Definitional unfolding of `PolyOptProblem.momentOptVal`. -/
theorem momentOptVal_def {σ : Type*} [Fintype σ] (P : PolyOptProblem σ) (k : ℕ) :
    P.momentOptVal k = sInf ((fun y ↦ truncatedRieszMap k y P.obj) '' P.momentFeasibleSet k) := by
  rfl

/-- Extended-real optimal value of the order-`k` moment relaxation (`⊤` when infeasible). -/
noncomputable def momentOptValEReal {σ : Type*} [Fintype σ] (P : PolyOptProblem σ) (k : ℕ) :
    EReal :=
  ⨅ y ∈ P.momentFeasibleSet k, (truncatedRieszMap k y P.obj : EReal)

/-- Definitional unfolding of `PolyOptProblem.momentOptValEReal`. -/
theorem momentOptValEReal_def {σ : Type*} [Fintype σ] (P : PolyOptProblem σ) (k : ℕ) :
    P.momentOptValEReal k =
      ⨅ y ∈ P.momentFeasibleSet k, (truncatedRieszMap k y P.obj : EReal) := by
  rfl

/-- Extended-real optimal value of the underlying polynomial optimization problem (`⊤` when
infeasible). -/
noncomputable def optValEReal {σ : Type*} (P : PolyOptProblem σ) : EReal :=
  ⨅ z ∈ P.feasibleSet, (MvPolynomial.eval z P.obj : EReal)

/-- Definitional unfolding of `PolyOptProblem.optValEReal`. -/
theorem optValEReal_def {σ : Type*} (P : PolyOptProblem σ) :
    P.optValEReal = ⨅ z ∈ P.feasibleSet, (MvPolynomial.eval z P.obj : EReal) := by
  rfl

/-- Global minimizer predicate `IsMomentMinimizer P k y` for the order-`k` moment relaxation. -/
def IsMomentMinimizer {σ : Type*} [Fintype σ] (P : PolyOptProblem σ) (k : ℕ)
    (y : BoundedDegreeIndex σ (2 * k) → ℝ) : Prop :=
  y ∈ P.momentFeasibleSet k ∧
    ∀ y' ∈ P.momentFeasibleSet k, truncatedRieszMap k y P.obj ≤ truncatedRieszMap k y' P.obj

/-- Definitional unfolding of `PolyOptProblem.IsMomentMinimizer`. -/
theorem isMomentMinimizer_def {σ : Type*} [Fintype σ] (P : PolyOptProblem σ) (k : ℕ)
    (y : BoundedDegreeIndex σ (2 * k) → ℝ) :
    P.IsMomentMinimizer k y =
      (y ∈ P.momentFeasibleSet k ∧
        ∀ y' ∈ P.momentFeasibleSet k,
          truncatedRieszMap k y P.obj ≤ truncatedRieszMap k y' P.obj) := by
  rfl

/-- Unfolding equivalence for `PolyOptProblem.IsMomentMinimizer`. -/
@[simp] theorem isMomentMinimizer_iff {σ : Type*} [Fintype σ] {P : PolyOptProblem σ} {k : ℕ}
    {y : BoundedDegreeIndex σ (2 * k) → ℝ} :
    P.IsMomentMinimizer k y ↔
      y ∈ P.momentFeasibleSet k ∧
        ∀ y' ∈ P.momentFeasibleSet k,
          truncatedRieszMap k y P.obj ≤ truncatedRieszMap k y' P.obj := by
  rfl

/-- Objective value of a moment minimizer equals `P.momentOptVal k`. -/
theorem IsMomentMinimizer.eval_eq_momentOptVal {σ : Type*} [Fintype σ] {P : PolyOptProblem σ}
    {k : ℕ} {y : BoundedDegreeIndex σ (2 * k) → ℝ} (hy : P.IsMomentMinimizer k y) :
    truncatedRieszMap k y P.obj = P.momentOptVal k := by
  rw [momentOptVal_def]
  have hleast : IsLeast ((fun y' ↦ truncatedRieszMap k y' P.obj) '' P.momentFeasibleSet k)
      (truncatedRieszMap k y P.obj) :=
    ⟨⟨y, hy.1, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hy.2 y' hy'⟩
  exact hleast.csInf_eq.symm

/-- Feasible set of the order-`k` dual SOS relaxation
`{γ ∈ ℝ | f - C γ ∈ Ideal[Φ]_{2k} + QM[Ψ]_{2k}}`. -/
def sosFeasibleSet {σ : Type*} (P : PolyOptProblem σ) (k : ℕ) : Set ℝ :=
  {γ : ℝ | ∃ h g, P.obj - MvPolynomial.C γ = h + g ∧
    IsOrderIdealMem P.eqPolys k h ∧ IsOrderQModMem P.ineqPolys k g}

/-- Definitional unfolding of `PolyOptProblem.sosFeasibleSet`. -/
theorem sosFeasibleSet_def {σ : Type*} (P : PolyOptProblem σ) (k : ℕ) :
    P.sosFeasibleSet k =
      {γ : ℝ | ∃ h g, P.obj - MvPolynomial.C γ = h + g ∧
        IsOrderIdealMem P.eqPolys k h ∧ IsOrderQModMem P.ineqPolys k g} := by
  rfl

/-- Membership characterization for `PolyOptProblem.sosFeasibleSet`. -/
@[simp] theorem mem_sosFeasibleSet_iff {σ : Type*} {P : PolyOptProblem σ} {k : ℕ} {γ : ℝ} :
    γ ∈ P.sosFeasibleSet k ↔
      ∃ h g, P.obj - MvPolynomial.C γ = h + g ∧
        IsOrderIdealMem P.eqPolys k h ∧ IsOrderQModMem P.ineqPolys k g := by
  rfl

/-- Real-valued optimal value `f_{sos, k} = sup {γ | γ ∈ sosFeasibleSet k}` of the order-`k` SOS
relaxation. -/
noncomputable def sosOptVal {σ : Type*} (P : PolyOptProblem σ) (k : ℕ) : ℝ :=
  sSup (P.sosFeasibleSet k)

/-- Definitional unfolding of `PolyOptProblem.sosOptVal`. -/
theorem sosOptVal_def {σ : Type*} (P : PolyOptProblem σ) (k : ℕ) :
    P.sosOptVal k = sSup (P.sosFeasibleSet k) := by
  rfl

/-- Extended-real optimal value of the order-`k` SOS relaxation (`⊥` when infeasible). -/
noncomputable def sosOptValEReal {σ : Type*} (P : PolyOptProblem σ) (k : ℕ) : EReal :=
  ⨆ γ ∈ P.sosFeasibleSet k, (γ : EReal)

/-- Definitional unfolding of `PolyOptProblem.sosOptValEReal`. -/
theorem sosOptValEReal_def {σ : Type*} (P : PolyOptProblem σ) (k : ℕ) :
    P.sosOptValEReal k = ⨆ γ ∈ P.sosFeasibleSet k, (γ : EReal) := by
  rfl

end PolyOptProblem

private lemma truncatedRieszMap_monomialVec_eq_eval {σ : Type*} [Fintype σ] {k : ℕ}
    (z : σ → ℝ) {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2 * k) :
    truncatedRieszMap k (monomialVec (2 * k) z) p = MvPolynomial.eval z p := by
  classical
  rw [truncatedRieszMap_apply]
  let sEmb : BoundedDegreeIndex σ (2 * k) ↪ σ →₀ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : p.support ⊆ (Finset.univ : Finset (BoundedDegreeIndex σ (2 * k))).map sEmb :=
    fun s hs ↦ Finset.mem_map.mpr
      ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
  calc ∑ α : BoundedDegreeIndex σ (2 * k), p.coeff α.1 * monomialVec (2 * k) z α
      = ∑ α : BoundedDegreeIndex σ (2 * k),
          MvPolynomial.eval z (MvPolynomial.monomial α.1 (p.coeff α.1)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← eval_monomial_eq_monomialVec z α, MvPolynomial.eval_monomial,
          MvPolynomial.eval_monomial, one_mul]
    _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex σ (2 * k))).map sEmb,
          MvPolynomial.eval z (MvPolynomial.monomial s (p.coeff s)) := by
        rw [Finset.sum_map]; rfl
    _ = ∑ s ∈ p.support, MvPolynomial.eval z (MvPolynomial.monomial s (p.coeff s)) :=
        (Finset.sum_subset hsub fun s _ hs ↦ by
          rw [MvPolynomial.notMem_support_iff.mp hs, MvPolynomial.monomial_zero, map_zero]).symm
    _ = MvPolynomial.eval z p := by rw [← map_sum, ← p.as_sum]

/-- Point-evaluation moment vector `[z]_{2k}` of any feasible point `z ∈ P.feasibleSet` is
feasible for the order-`k` moment relaxation whenever `P.constraintHalfDeg ≤ k`. -/
theorem monomialVec_mem_momentFeasibleSet {σ : Type*} [Fintype σ] {P : PolyOptProblem σ}
    {z : σ → ℝ} (hz : z ∈ P.feasibleSet) {k : ℕ} (hk : P.constraintHalfDeg ≤ k) :
    monomialVec (2 * k) z ∈ P.momentFeasibleSet k := by
  classical
  rw [PolyOptProblem.mem_momentFeasibleSet_iff, isMomentOrderRel_iff]
  rw [PolyOptProblem.mem_feasibleSet_iff] at hz
  have hL_eq : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * k →
      truncatedRieszMap k (monomialVec (2 * k) z) p = MvPolynomial.eval z p :=
    fun p hp ↦ truncatedRieszMap_monomialVec_eq_eval z hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL_eq 1 (by simp), map_one]
  · rw [posSemidef_momentMatrix_iff]
    intro p hp
    rw [hL_eq p hp.totalDegree_le]
    exact hp.eval_nonneg z
  · intro p hp
    have hpk : polyHalfDegree p ≤ k :=
      (PolyOptProblem.polyHalfDegree_le_constraintHalfDeg_of_mem_eqPolys hp).trans hk
    refine ⟨hpk, localizingMatrix_eq_zero_iff_forall_mul_eq_zero.mpr fun q hq ↦ ?_⟩
    have hdeg_pq : (p * q).totalDegree ≤ 2 * k :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        have hp2 := totalDegree_le_two_mul_polyHalfDegree p
        omega)
    rw [hL_eq _ hdeg_pq, map_mul, hz.1 p hp, zero_mul]
  · intro q hq
    have hqk : polyHalfDegree q ≤ k :=
      (PolyOptProblem.polyHalfDegree_le_constraintHalfDeg_of_mem_ineqPolys hq).trans hk
    refine ⟨hqk, posSemidef_localizingMatrix_iff.mpr fun p hp ↦ ?_⟩
    have hdeg_qp : (q * p).totalDegree ≤ 2 * k :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        have hq2 := totalDegree_le_two_mul_polyHalfDegree q
        have hp2 := hp.totalDegree_le
        omega)
    rw [hL_eq _ hdeg_qp, map_mul]
    exact mul_nonneg (hz.2 q hq) (hp.eval_nonneg z)

/-- On any order `k ≥ P.minRelaxOrder`, evaluating `truncatedRieszMap k (monomialVec (2 * k) z)`
at `P.obj` equals `MvPolynomial.eval z P.obj`. -/
theorem truncatedRieszMap_monomialVec_obj_eq_eval {σ : Type*} [Fintype σ] {P : PolyOptProblem σ}
    (z : σ → ℝ) {k : ℕ} (hk : P.minRelaxOrder ≤ k) :
    truncatedRieszMap k (monomialVec (2 * k) z) P.obj = MvPolynomial.eval z P.obj :=
  truncatedRieszMap_monomialVec_eq_eval z
    (polyHalfDegree_le_iff.mp ((P.polyHalfDegree_obj_le_minRelaxOrder).trans hk))

/-- Extended-real weak duality `f_{sos, k} ≤ f_{mom, k}` between the order-`k` SOS and moment
relaxations. -/
theorem sosOptValEReal_le_momentOptValEReal {σ : Type*} [Fintype σ]
    (P : PolyOptProblem σ) (k : ℕ) :
    P.sosOptValEReal k ≤ P.momentOptValEReal k := by
  rw [PolyOptProblem.sosOptValEReal_def, PolyOptProblem.momentOptValEReal_def]
  refine iSup₂_le fun γ hγ ↦ le_iInf₂ fun y hy ↦ ?_
  rcases PolyOptProblem.mem_sosFeasibleSet_iff.mp hγ with ⟨h, g, hdec, hh, hg⟩
  exact EReal.coe_le_coe_iff.mpr
    (weakDuality_orderRelaxation (PolyOptProblem.mem_momentFeasibleSet_iff.mp hy) hdec hh hg)

/-- Extended-real relaxation bound `f_{mom, k} ≤ f_{min}` for every `k ≥ P.minRelaxOrder`. -/
theorem momentOptValEReal_le_optValEReal {σ : Type*} [Fintype σ]
    (P : PolyOptProblem σ) {k : ℕ} (hk : P.minRelaxOrder ≤ k) :
    P.momentOptValEReal k ≤ P.optValEReal := by
  rw [PolyOptProblem.momentOptValEReal_def, PolyOptProblem.optValEReal_def]
  refine le_iInf₂ fun z hz ↦ ?_
  have hy := monomialVec_mem_momentFeasibleSet hz (P.constraintHalfDeg_le_minRelaxOrder.trans hk)
  refine (iInf₂_le (monomialVec (2 * k) z) hy).trans_eq ?_
  rw [truncatedRieszMap_monomialVec_obj_eq_eval z hk]

/-- Real-valued weak duality `f_{sos, k} ≤ f_{mom, k}` when both relaxations are feasible. -/
theorem sosOptVal_le_momentOptVal {σ : Type*} [Fintype σ] {P : PolyOptProblem σ} {k : ℕ}
    (hsos : (P.sosFeasibleSet k).Nonempty) (hmom : (P.momentFeasibleSet k).Nonempty) :
    P.sosOptVal k ≤ P.momentOptVal k := by
  rw [PolyOptProblem.sosOptVal_def, PolyOptProblem.momentOptVal_def]
  refine csSup_le hsos fun γ hγ ↦ le_csInf (hmom.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  rcases PolyOptProblem.mem_sosFeasibleSet_iff.mp hγ with ⟨h, g, hdec, hh, hg⟩
  exact weakDuality_orderRelaxation (PolyOptProblem.mem_momentFeasibleSet_iff.mp hy) hdec hh hg

/-- Real-valued relaxation bound `f_{mom, k} ≤ f_{min}` for `k ≥ P.minRelaxOrder` when the moment
objective values are bounded below and `P.feasibleSet` is nonempty. -/
theorem momentOptVal_le_optVal {σ : Type*} [Fintype σ] {P : PolyOptProblem σ} {k : ℕ}
    (hk : P.minRelaxOrder ≤ k) (hfeas : P.feasibleSet.Nonempty)
    (hbdd : BddBelow ((fun y ↦ truncatedRieszMap k y P.obj) '' P.momentFeasibleSet k)) :
    P.momentOptVal k ≤ P.optVal := by
  rw [PolyOptProblem.momentOptVal_def, PolyOptProblem.optVal_def]
  refine le_csInf (hfeas.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hy := monomialVec_mem_momentFeasibleSet hz (P.constraintHalfDeg_le_minRelaxOrder.trans hk)
  refine (csInf_le hbdd ⟨monomialVec (2 * k) z, hy, rfl⟩).trans_eq ?_
  exact truncatedRieszMap_monomialVec_obj_eq_eval z hk

/-- Monotonicity of `P.sosFeasibleSet k` with respect to relaxation order `k₁ ≤ k₂`. -/
theorem sosFeasibleSet_mono {σ : Type*} (P : PolyOptProblem σ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    P.sosFeasibleSet k₁ ⊆ P.sosFeasibleSet k₂ := by
  intro γ hγ
  rcases PolyOptProblem.mem_sosFeasibleSet_iff.mp hγ with ⟨h, g, hdec, hh, hg⟩
  rw [PolyOptProblem.mem_sosFeasibleSet_iff]
  refine ⟨h, g, hdec, ?_, ?_⟩
  · rcases isOrderIdealMem_iff.mp hh with ⟨u, hu, rfl⟩
    exact isOrderIdealMem_iff.mpr ⟨u, fun p hp ↦ (hu p hp).imp id fun ⟨hp1, hp2⟩ ↦
      ⟨hp1.trans hk, hp2.trans (by omega)⟩, rfl⟩
  · rcases isOrderQModMem_iff.mp hg with ⟨s₀, s, hs₀, hs, rfl⟩
    exact isOrderQModMem_iff.mpr ⟨s₀, s, hs₀.mono hk, fun q hq ↦ (hs q hq).imp id
      fun ⟨hq1, hq2⟩ ↦ ⟨hq1.trans hk, hq2.mono (by omega)⟩, rfl⟩

/-- Monotonicity `f_{sos, k₁} ≤ f_{sos, k₂}` for `k₁ ≤ k₂` when the lower SOS relaxation is
feasible and `P.feasibleSet` is nonempty. -/
theorem sosOptVal_mono {σ : Type*} {P : PolyOptProblem σ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hsos₁ : (P.sosFeasibleSet k₁).Nonempty) (hfeas : P.feasibleSet.Nonempty) :
    P.sosOptVal k₁ ≤ P.sosOptVal k₂ := by
  rw [PolyOptProblem.sosOptVal_def, PolyOptProblem.sosOptVal_def]
  refine csSup_le_csSup ?_ hsos₁ (sosFeasibleSet_mono P hk)
  rcases hfeas with ⟨z, hz⟩
  rw [PolyOptProblem.mem_feasibleSet_iff] at hz
  refine ⟨MvPolynomial.eval z P.obj, fun γ hγ ↦ ?_⟩
  rcases PolyOptProblem.mem_sosFeasibleSet_iff.mp hγ with ⟨h, g, hdec, hh, hg⟩
  have hev := congrArg (MvPolynomial.eval z) hdec
  rw [map_sub, MvPolynomial.eval_C, map_add] at hev
  have hh0 : MvPolynomial.eval z h = 0 := by
    rcases isOrderIdealMem_iff.mp hh with ⟨u, _, rfl⟩
    rw [map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ by rw [map_mul, hz.1 p hp, mul_zero]
  have hg0 : 0 ≤ MvPolynomial.eval z g := by
    rcases isOrderQModMem_iff.mp hg with ⟨s₀, s, hs₀, hs, rfl⟩
    rw [map_add, map_sum]
    refine add_nonneg (hs₀.eval_nonneg z) (Finset.sum_nonneg fun q hq ↦ ?_)
    rcases hs q hq with hsq | ⟨_, hsq⟩
    · simp [hsq]
    · rw [map_mul]; exact mul_nonneg (hz.2 q hq) (hsq.eval_nonneg z)
  linarith

private lemma isOrderQModMem_add {σ : Type*} {Ψ : Finset (MvPolynomial σ ℝ)} {k₁ k₂ : ℕ}
    {g₁ g₂ : MvPolynomial σ ℝ} (hg₁ : IsOrderQModMem Ψ k₁ g₁) (hg₂ : IsOrderQModMem Ψ k₂ g₂) :
    IsOrderQModMem Ψ (max k₁ k₂) (g₁ + g₂) := by
  rcases isOrderQModMem_iff.mp hg₁ with ⟨s₀₁, s₁, hs₀₁, hs₁, rfl⟩
  rcases isOrderQModMem_iff.mp hg₂ with ⟨s₀₂, s₂, hs₀₂, hs₂, rfl⟩
  rw [isOrderQModMem_iff]
  refine ⟨s₀₁ + s₀₂, fun q ↦ s₁ q + s₂ q,
    (hs₀₁.mono (le_max_left _ _)).add (hs₀₂.mono (le_max_right _ _)), fun q hq ↦ ?_, ?_⟩
  · rcases hs₁ q hq with h1 | ⟨hq1, hs1⟩ <;> rcases hs₂ q hq with h2 | ⟨hq2, hs2⟩
    · simp [h1, h2]
    · right; refine ⟨hq2.trans (le_max_right _ _), ?_⟩
      simpa [h1] using hs2.mono (by omega)
    · right; refine ⟨hq1.trans (le_max_left _ _), ?_⟩
      simpa [h2] using hs1.mono (by omega)
    · right; refine ⟨hq1.trans (le_max_left _ _), ?_⟩
      exact (hs1.mono (by omega)).add (hs2.mono (by omega))
  · simp_rw [mul_add, Finset.sum_add_distrib]; ring

/-! ### Archimedean `Ideal[Φ] + QM[Ψ]`, Putinar's Positivstellensatz, and asymptotic convergence -/

namespace PolyOptProblem

/-- Algebraic sum `Ideal[Φ] + QM[Ψ]` in `MvPolynomial σ ℝ` associated to a POP. -/
noncomputable def idealPlusQMod {σ : Type*} (P : PolyOptProblem σ) :
    AddSubmonoid (MvPolynomial σ ℝ) :=
  (Ideal.span (P.eqPolys : Set (MvPolynomial σ ℝ))).toAddSubgroup.toAddSubmonoid ⊔
    AddSubmonoid.quadraticModuleClosure (P.ineqPolys : Set (MvPolynomial σ ℝ))

/-- Definitional unfolding of `PolyOptProblem.idealPlusQMod`. -/
theorem idealPlusQMod_def {σ : Type*} (P : PolyOptProblem σ) :
    P.idealPlusQMod =
      (Ideal.span (P.eqPolys : Set (MvPolynomial σ ℝ))).toAddSubgroup.toAddSubmonoid ⊔
        AddSubmonoid.quadraticModuleClosure (P.ineqPolys : Set (MvPolynomial σ ℝ)) := by
  rfl

/-- Membership characterization for `Ideal[Φ] + QM[Ψ]`. -/
theorem mem_idealPlusQMod_iff {σ : Type*} {P : PolyOptProblem σ} {f : MvPolynomial σ ℝ} :
    f ∈ P.idealPlusQMod ↔
      ∃ h ∈ Ideal.span (P.eqPolys : Set (MvPolynomial σ ℝ)),
        ∃ g ∈ AddSubmonoid.quadraticModuleClosure (P.ineqPolys : Set (MvPolynomial σ ℝ)),
          h + g = f :=
  AddSubmonoid.mem_sup

/-- The polynomial ideal generated by `P.eqPolys` embeds into `P.idealPlusQMod`. -/
theorem idealSpan_le_idealPlusQMod {σ : Type*} (P : PolyOptProblem σ) :
    (Ideal.span (P.eqPolys : Set (MvPolynomial σ ℝ))).toAddSubgroup.toAddSubmonoid ≤
      P.idealPlusQMod :=
  le_sup_left

/-- The quadratic module generated by `P.ineqPolys` embeds into `P.idealPlusQMod`. -/
theorem quadraticModuleClosure_le_idealPlusQMod {σ : Type*} (P : PolyOptProblem σ) :
    AddSubmonoid.quadraticModuleClosure (P.ineqPolys : Set (MvPolynomial σ ℝ)) ≤
      P.idealPlusQMod :=
  le_sup_right

/-- `P.idealPlusQMod` is a quadratic module on `MvPolynomial σ ℝ`. -/
theorem idealPlusQMod_isQuadraticModule {σ : Type*} (P : PolyOptProblem σ) :
    P.idealPlusQMod.IsQuadraticModule := by
  refine AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨AddSubmonoid.mem_sup_right
        (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).one_mem, fun a x hx ↦ ?_⟩
  rcases mem_idealPlusQMod_iff.mp hx with ⟨h, hh, g, hg, rfl⟩
  rw [mul_add]
  exact AddSubmonoid.add_mem _
    (AddSubmonoid.mem_sup_left (Ideal.mul_mem_left _ (a ^ 2) hh))
    (AddSubmonoid.mem_sup_right
      ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).sq_mul_mem a hg))

/-- The basic closed semialgebraic locus of `Ideal[Φ] + QM[Ψ]` coincides with `P.feasibleSet`. -/
@[simp] theorem basicClosedSet_idealPlusQMod_eq_feasibleSet {σ : Type*} (P : PolyOptProblem σ) :
    MvPolynomial.basicClosedSet (P.idealPlusQMod : Set (MvPolynomial σ ℝ)) = P.feasibleSet := by
  ext z
  rw [MvPolynomial.mem_basicClosedSet_iff, mem_feasibleSet_iff]
  constructor
  · intro hz
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · have hpI : p ∈ Ideal.span (P.eqPolys : Set (MvPolynomial σ ℝ)) := Ideal.subset_span hp
      have hp_nonneg : 0 ≤ MvPolynomial.eval z p := hz p (idealSpan_le_idealPlusQMod P hpI)
      have hnp_nonneg : 0 ≤ MvPolynomial.eval z (-p) :=
        hz (-p) (idealSpan_le_idealPlusQMod P (Submodule.neg_mem _ hpI))
      rw [map_neg] at hnp_nonneg
      linarith
    · exact hz q (quadraticModuleClosure_le_idealPlusQMod P
        (AddSubmonoid.subset_quadraticModuleClosure _ hq))
  · intro hz f hf
    rcases mem_idealPlusQMod_iff.mp hf with ⟨h, hh, g, hg, rfl⟩
    have hh0 : MvPolynomial.eval z h = 0 := by
      have hmem_ker : h ∈ RingHom.ker (MvPolynomial.eval z) := by
        refine (Ideal.span_le.mpr fun p hp ↦ hz.1 p hp) hh
      exact RingHom.mem_ker.mp hmem_ker
    have hg0 : 0 ≤ MvPolynomial.eval z g := by
      have hz_qm : z ∈ MvPolynomial.basicClosedSet
          (AddSubmonoid.quadraticModuleClosure (P.ineqPolys : Set (MvPolynomial σ ℝ)) :
            Set (MvPolynomial σ ℝ)) := by
        rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]
        exact hz.2
      exact hz_qm g hg
    rw [map_add, hh0, zero_add]
    exact hg0

end PolyOptProblem

private lemma mem_idealPlusQMod_of_mem_quadraticModuleClosure_singleton {σ : Type*}
    {P : PolyOptProblem σ} {q : MvPolynomial σ ℝ} (hq : q ∈ P.idealPlusQMod) :
    AddSubmonoid.quadraticModuleClosure ({q} : Set (MvPolynomial σ ℝ)) ≤ P.idealPlusQMod :=
  (AddSubmonoid.quadraticModuleClosure_le_iff P.idealPlusQMod_isQuadraticModule).mpr
    (Set.singleton_subset_iff.mpr hq)

/-- Characterization of Archimedean `Ideal[Φ] + QM[Ψ]` by existence of `q ∈ Ideal[Φ] + QM[Ψ]`
with compact superlevel set `S(q) = {z | 0 ≤ q(z)}`. -/
theorem isArchimedeanQuadraticModule_idealPlusQMod_iff_exists_compact_superlevel {σ : Type*}
    [Finite σ] {P : PolyOptProblem σ} :
    P.idealPlusQMod.IsArchimedeanQuadraticModule ↔
      ∃ q ∈ P.idealPlusQMod, IsCompact {z : σ → ℝ | 0 ≤ MvPolynomial.eval z q} := by
  cases nonempty_fintype σ
  constructor
  · intro hArch
    obtain ⟨-, N, hN⟩ := AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mp hArch
    refine ⟨(N : MvPolynomial σ ℝ) - ∑ i : σ, MvPolynomial.X i ^ 2, hN, ?_⟩
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : σ ↦ isCompact_Icc (a := -((N : ℝ) + 1)) (b := (N : ℝ) + 1))
      (isClosed_le continuous_const (MvPolynomial.continuous_eval
        ((N : MvPolynomial σ ℝ) - ∑ i : σ, MvPolynomial.X i ^ 2))) fun z hz i _ ↦ ?_
    simp only [Set.mem_ofPred_eq, map_sub, map_natCast, map_sum, MvPolynomial.eval_pow,
      MvPolynomial.eval_X] at hz
    have hxi : z i ^ 2 ≤ ∑ j : σ, z j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity)
  · rintro ⟨q, hq_mem, hq_cpt⟩
    let u : MvPolynomial σ ℝ := ∑ i : σ, MvPolynomial.X i ^ 2
    have hq_cpt' : IsCompact (MvPolynomial.basicClosedSet ({q} : Set (MvPolynomial σ ℝ))) := by
      simpa [MvPolynomial.basicClosedSet_def] using hq_cpt
    obtain ⟨B, hB⟩ := (hq_cpt'.image (MvPolynomial.continuous_eval (p := u))).bddAbove
    let N : ℕ := ⌈B⌉₊ + 1
    have hpos : ∀ z ∈ MvPolynomial.basicClosedSet ({q} : Set (MvPolynomial σ ℝ)),
        0 < MvPolynomial.eval z ((N : MvPolynomial σ ℝ) - u) := fun z hz ↦ by
      have hzu : MvPolynomial.eval z u ≤ B := hB ⟨z, hz, rfl⟩
      have hceil : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      rw [map_sub, map_natCast, show (N : ℝ) = (⌈B⌉₊ : ℝ) + 1 by dsimp [N]; push_cast; rfl]
      linarith
    have hpre : (N : MvPolynomial σ ℝ) - u ∈
        Subsemiring.preorderingClosure ({q} : Set (MvPolynomial σ ℝ)) :=
      MvPolynomial.mem_preorderingClosure_of_isCompact_of_forall_eval_pos
        (Set.finite_singleton q) hq_cpt' hpos
    have hM_arch :
        (AddSubmonoid.quadraticModuleClosure ({q} : Set (MvPolynomial σ ℝ))).IsQuadraticModule :=
      AddSubmonoid.isQuadraticModule_quadraticModuleClosure {q}
    have hpre_sub : (Subsemiring.preorderingClosure ({q} : Set (MvPolynomial σ ℝ))).toAddSubmonoid ≤
        AddSubmonoid.quadraticModuleClosure ({q} : Set (MvPolynomial σ ℝ)) := by
      rw [Subsemiring.preorderingClosure_toAddSubmonoid_eq_quadraticModuleClosure]
      rw [AddSubmonoid.quadraticModuleClosure_le_iff hM_arch]
      intro g hg
      induction hg using Submonoid.closure_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.mp hx]
        exact AddSubmonoid.subset_quadraticModuleClosure {q} (Set.mem_singleton q)
      | one => exact hM_arch.one_mem
      | mul x y hx hy _ _ =>
        rcases Submonoid.mem_closure_singleton.mp hx with ⟨a, rfl⟩
        rcases Submonoid.mem_closure_singleton.mp hy with ⟨b, rfl⟩
        rw [← pow_add]
        rcases Nat.even_or_odd (a + b) with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm, ← two_mul, pow_mul']
          exact hM_arch.sq_mem (q ^ m)
        · rw [hm, pow_succ, pow_mul']
          exact hM_arch.sq_mul_mem (q ^ m)
            (AddSubmonoid.subset_quadraticModuleClosure {q} (Set.mem_singleton q))
    have hN_qm : (N : MvPolynomial σ ℝ) - u ∈
        AddSubmonoid.quadraticModuleClosure ({q} : Set (MvPolynomial σ ℝ)) := hpre_sub hpre
    exact AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
      ⟨P.idealPlusQMod_isQuadraticModule, N,
        mem_idealPlusQMod_of_mem_quadraticModuleClosure_singleton hq_mem hN_qm⟩

/-- **Putinar's Positivstellensatz on `PolyOptProblem`**: if `P.idealPlusQMod` is Archimedean and
`0 < eval z f` on `P.feasibleSet`, then `f ∈ P.idealPlusQMod`. -/
theorem mem_idealPlusQMod_of_forall_eval_pos {σ : Type*} [Finite σ] {P : PolyOptProblem σ}
    (hArch : P.idealPlusQMod.IsArchimedeanQuadraticModule) {f : MvPolynomial σ ℝ}
    (hf : ∀ z ∈ P.feasibleSet, 0 < MvPolynomial.eval z f) :
    f ∈ P.idealPlusQMod := by
  refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch fun z hz ↦ ?_
  rw [P.basicClosedSet_idealPlusQMod_eq_feasibleSet] at hz
  exact hf z hz

private lemma exists_order_of_mem_idealSpan {σ : Type*} {Φ : Finset (MvPolynomial σ ℝ)}
    {h : MvPolynomial σ ℝ} (hh : h ∈ Ideal.span (Φ : Set (MvPolynomial σ ℝ))) :
    ∃ k : ℕ, IsOrderIdealMem Φ k h := by
  classical
  obtain ⟨u, -, hu⟩ := Submodule.mem_span_finset.mp hh
  let degFun : MvPolynomial σ ℝ → ℕ := fun p ↦ polyHalfDegree p + polyHalfDegree (u p)
  let K : ℕ := Φ.sup degFun
  refine ⟨K, isOrderIdealMem_iff.mpr
    ⟨u, fun p hp ↦ Or.inr ?_, by simpa [smul_eq_mul] using hu.symm⟩⟩
  have hle : degFun p ≤ K := Finset.le_sup (f := degFun) hp
  dsimp only [degFun] at hle
  refine ⟨by omega, (totalDegree_le_two_mul_polyHalfDegree (u p)).trans (by omega)⟩

private lemma exists_order_of_mem_quadraticModuleClosure {σ : Type*}
    {Ψ : Finset (MvPolynomial σ ℝ)} {g : MvPolynomial σ ℝ}
    (hg : g ∈ AddSubmonoid.quadraticModuleClosure (Ψ : Set (MvPolynomial σ ℝ))) :
    ∃ k : ℕ, IsOrderQModMem Ψ k g := by
  classical
  rw [AddSubmonoid.quadraticModuleClosure_def] at hg
  induction hg using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, q, hq, rfl⟩
    · exact ⟨a.totalDegree, isOrderQModMem_iff.mpr
        ⟨a ^ 2, fun _ ↦ 0, isBoundedDegreeSOS_sq le_rfl, fun _ _ ↦ Or.inl rfl, by simp⟩⟩
    · refine ⟨polyHalfDegree q + a.totalDegree, isOrderQModMem_iff.mpr
        ⟨0, fun r ↦ if r = q then a ^ 2 else 0, isBoundedDegreeSOS_zero _, fun r hr ↦ ?_, ?_⟩⟩
      · by_cases hrq : r = q
        · subst hrq; right
          refine ⟨Nat.le_add_right _ _, ?_⟩
          dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact isBoundedDegreeSOS_sq
            (Nat.le_of_eq (Nat.add_sub_cancel_left (polyHalfDegree r) a.totalDegree).symm)
        · exact Or.inl (ite_eq_right_iff.mpr fun h ↦ absurd h hrq)
      · rw [zero_add, Finset.sum_eq_single q]
        · dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_comm]
        · intro r _ hrq
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrq, mul_zero]
        · intro hnq; exact absurd hq hnq
  | zero =>
    exact ⟨0, isOrderQModMem_iff.mpr
      ⟨0, fun _ ↦ 0, isBoundedDegreeSOS_zero 0, fun _ _ ↦ Or.inl rfl, by simp⟩⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨k₁, hx⟩ := ihx
    obtain ⟨k₂, hy⟩ := ihy
    exact ⟨max k₁ k₂, isOrderQModMem_add hx hy⟩

/-- Every element of `Ideal[Φ] + QM[Ψ]` belongs to `Ideal[Φ]_{2k} + QM[Ψ]_{2k}` for some
sufficiently large truncation order `k`. -/
theorem exists_orderIdeal_add_orderQMod_of_mem_idealPlusQMod {σ : Type*} {P : PolyOptProblem σ}
    {f : MvPolynomial σ ℝ} (hf : f ∈ P.idealPlusQMod) :
    ∃ k : ℕ, ∃ h g, f = h + g ∧ IsOrderIdealMem P.eqPolys k h ∧ IsOrderQModMem P.ineqPolys k g := by
  rcases PolyOptProblem.mem_idealPlusQMod_iff.mp hf with ⟨h, hh, g, hg, rfl⟩
  obtain ⟨k₁, hh₁⟩ := exists_order_of_mem_idealSpan hh
  obtain ⟨k₂, hg₂⟩ := exists_order_of_mem_quadraticModuleClosure hg
  refine ⟨max k₁ k₂, h, g, rfl, ?_, ?_⟩
  · rcases isOrderIdealMem_iff.mp hh₁ with ⟨u, hu, rfl⟩
    exact isOrderIdealMem_iff.mpr ⟨u, fun p hp ↦ (hu p hp).imp id fun ⟨hp1, hp2⟩ ↦
      ⟨hp1.trans (le_max_left _ _), hp2.trans (by omega)⟩, rfl⟩
  · rcases isOrderQModMem_iff.mp hg₂ with ⟨s₀, s, hs₀, hs, rfl⟩
    exact isOrderQModMem_iff.mpr ⟨s₀, s, hs₀.mono (le_max_right _ _),
      fun q hq ↦ (hs q hq).imp id fun ⟨hq1, hq2⟩ ↦
        ⟨hq1.trans (le_max_right _ _), hq2.mono (by omega)⟩, rfl⟩

/-- **Asymptotic SOS Convergence**: if `P.idealPlusQMod` is Archimedean and `P.feasibleSet` is
nonempty, then `f_{sos, k} → f_{min}` as `k → ∞`. -/
theorem tendsto_sosOptVal_atTop_optVal {σ : Type*} [Finite σ] {P : PolyOptProblem σ}
    (hArch : P.idealPlusQMod.IsArchimedeanQuadraticModule) (hfeas : P.feasibleSet.Nonempty) :
    Filter.Tendsto P.sosOptVal Filter.atTop (nhds P.optVal) := by
  have hfeasible_cpt : IsCompact P.feasibleSet := by
    rw [← P.basicClosedSet_idealPlusQMod_eq_feasibleSet]
    exact hArch.isCompact_basicClosedSet
  have hmin_exists : ∃ zStar ∈ P.feasibleSet,
      MvPolynomial.eval zStar P.obj = P.optVal := by
    obtain ⟨zStar, hzStar, hmin⟩ :=
      hfeasible_cpt.exists_isMinOn hfeas (MvPolynomial.continuous_eval P.obj).continuousOn
    have hminim : P.IsMinimizer zStar :=
      PolyOptProblem.isMinimizer_iff.mpr ⟨hzStar, fun w hw ↦ hmin hw⟩
    exact ⟨zStar, hzStar, hminim.eval_eq_optVal⟩
  have hupper : ∀ k γ, γ ∈ P.sosFeasibleSet k → γ ≤ P.optVal := by
    intro k γ hγ
    rcases PolyOptProblem.mem_sosFeasibleSet_iff.mp hγ with ⟨h, g, hdec, hh, hg⟩
    obtain ⟨zStar, hzStar, hzStar_eq⟩ := hmin_exists
    rw [PolyOptProblem.mem_feasibleSet_iff] at hzStar
    have hev := congrArg (MvPolynomial.eval zStar) hdec
    rw [map_sub, MvPolynomial.eval_C, map_add] at hev
    have hh0 : MvPolynomial.eval zStar h = 0 := by
      rcases isOrderIdealMem_iff.mp hh with ⟨u, _, rfl⟩
      rw [map_sum]
      exact Finset.sum_eq_zero fun p hp ↦ by rw [map_mul, hzStar.1 p hp, mul_zero]
    have hg0 : 0 ≤ MvPolynomial.eval zStar g := by
      rcases isOrderQModMem_iff.mp hg with ⟨s₀, s, hs₀, hs, rfl⟩
      rw [map_add, map_sum]
      refine add_nonneg (hs₀.eval_nonneg zStar) (Finset.sum_nonneg fun q hq ↦ ?_)
      rcases hs q hq with hsq | ⟨_, hsq⟩
      · simp [hsq]
      · rw [map_mul]; exact mul_nonneg (hzStar.2 q hq) (hsq.eval_nonneg zStar)
    linarith
  have hput_eps : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, P.optVal - ε ∈ P.sosFeasibleSet K := by
    intro ε hε
    have hpos : ∀ z ∈ P.feasibleSet,
        0 < MvPolynomial.eval z (P.obj - MvPolynomial.C (P.optVal - ε)) := by
      intro z hz
      rw [map_sub, MvPolynomial.eval_C]
      have hle : P.optVal ≤ MvPolynomial.eval z P.obj := by
        rw [PolyOptProblem.optVal_def]
        exact csInf_le ((hfeasible_cpt.image (MvPolynomial.continuous_eval P.obj)).bddBelow)
          ⟨z, hz, rfl⟩
      linarith
    have hmem := mem_idealPlusQMod_of_forall_eval_pos hArch hpos
    exact exists_orderIdeal_add_orderQMod_of_mem_idealPlusQMod hmem
  obtain ⟨K₀, hK₀⟩ := hput_eps 1 one_pos
  have hne_from : ∀ k ≥ K₀, (P.sosFeasibleSet k).Nonempty := fun k hk ↦
    ⟨P.optVal - 1, sosFeasibleSet_mono P hk hK₀⟩
  have hle_opt : ∀ k ≥ K₀, P.sosOptVal k ≤ P.optVal := fun k hk ↦
    csSup_le (hne_from k hk) (hupper k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hput_eps (ε / 2) (half_pos hε)
  refine ⟨max K₀ K₁, fun k hk ↦ ?_⟩
  have hk0 : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk1 : K₁ ≤ k := (le_max_right _ _).trans hk
  have hmem_k : P.optVal - ε / 2 ∈ P.sosFeasibleSet k := sosFeasibleSet_mono P hk1 hK₁
  have hbdd_k : BddAbove (P.sosFeasibleSet k) := ⟨P.optVal, hupper k⟩
  have hlow : P.optVal - ε / 2 ≤ P.sosOptVal k := le_csSup hbdd_k hmem_k
  have hhi : P.sosOptVal k ≤ P.optVal := hle_opt k hk0
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Asymptotic Moment Convergence**: if `P.idealPlusQMod` is Archimedean and `P.feasibleSet` is
nonempty, then `f_{mom, k} → f_{min}` as `k → ∞`. -/
theorem tendsto_momentOptVal_atTop_optVal {σ : Type*} [Fintype σ] {P : PolyOptProblem σ}
    (hArch : P.idealPlusQMod.IsArchimedeanQuadraticModule) (hfeas : P.feasibleSet.Nonempty) :
    Filter.Tendsto P.momentOptVal Filter.atTop (nhds P.optVal) := by
  have hsos := tendsto_sosOptVal_atTop_optVal hArch hfeas
  have hfeasible_cpt : IsCompact P.feasibleSet := by
    rw [← P.basicClosedSet_idealPlusQMod_eq_feasibleSet]
    exact hArch.isCompact_basicClosedSet
  have hput1 : ∃ K₀ : ℕ, P.optVal - 1 ∈ P.sosFeasibleSet K₀ := by
    have hpos : ∀ z ∈ P.feasibleSet,
        0 < MvPolynomial.eval z (P.obj - MvPolynomial.C (P.optVal - 1)) := by
      intro z hz
      rw [map_sub, MvPolynomial.eval_C]
      have hle : P.optVal ≤ MvPolynomial.eval z P.obj := by
        rw [PolyOptProblem.optVal_def]
        exact csInf_le ((hfeasible_cpt.image (MvPolynomial.continuous_eval P.obj)).bddBelow)
          ⟨z, hz, rfl⟩
      linarith
    exact exists_orderIdeal_add_orderQMod_of_mem_idealPlusQMod
      (mem_idealPlusQMod_of_forall_eval_pos hArch hpos)
  obtain ⟨K₀, hK₀⟩ := hput1
  have hbound : ∀ᶠ k in Filter.atTop,
      P.sosOptVal k ≤ P.momentOptVal k ∧ P.momentOptVal k ≤ P.optVal := by
    refine Filter.eventually_atTop.mpr ⟨max K₀ P.minRelaxOrder, fun k hk ↦ ?_⟩
    have hk0 : K₀ ≤ k := (le_max_left _ _).trans hk
    have hkd1 : P.minRelaxOrder ≤ k := (le_max_right _ _).trans hk
    have hsos_ne : (P.sosFeasibleSet k).Nonempty :=
      ⟨P.optVal - 1, sosFeasibleSet_mono P hk0 hK₀⟩
    obtain ⟨z₀, hz₀⟩ := hfeas
    have hmom_ne : (P.momentFeasibleSet k).Nonempty :=
      ⟨monomialVec (2 * k) z₀,
        monomialVec_mem_momentFeasibleSet hz₀ (P.constraintHalfDeg_le_minRelaxOrder.trans hkd1)⟩
    have hbdd_mom : BddBelow ((fun y ↦ truncatedRieszMap k y P.obj) '' P.momentFeasibleSet k) := by
      refine ⟨P.optVal - 1, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rcases PolyOptProblem.mem_sosFeasibleSet_iff.mp (sosFeasibleSet_mono P hk0 hK₀) with
        ⟨h, g, hdec, hh, hg⟩
      exact weakDuality_orderRelaxation (PolyOptProblem.mem_momentFeasibleSet_iff.mp hy) hdec hh hg
    exact ⟨sosOptVal_le_momentOptVal hsos_ne hmom_ne,
      momentOptVal_le_optVal hkd1 ⟨z₀, hz₀⟩ hbdd_mom⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsos tendsto_const_nhds
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-! ### Flat truncation `(5.4)`, Curto–Fialkow minimizer extraction, and Algorithm 5.1 -/

/-- **Curto–Fialkow Minimizer Extraction**: if `y` is a minimizer of the order-`k` moment
relaxation satisfying flat truncation `IsFlatMomentMatrix t (max P.constraintHalfDeg 1) L` for
some `t ∈ [P.minRelaxOrder, k]`, then `f_{mom, k} = f_{min}` and `L = truncatedRieszMap k y` is
a convex combination of `r = rank M_t(y) ≥ 1` distinct global minimizers of `P`. -/
theorem extract_minimizers_of_isMomentMinimizer_of_isFlatMomentMatrix {σ : Type*} [Fintype σ]
    {P : PolyOptProblem σ} {k t : ℕ} {y : BoundedDegreeIndex σ (2 * k) → ℝ}
    (hy : P.IsMomentMinimizer k y) (ht_lo : P.minRelaxOrder ≤ t) (ht_hi : t ≤ k)
    (hflat : IsFlatMomentMatrix t (max P.constraintHalfDeg 1) (truncatedRieszMap k y)) :
    let L := truncatedRieszMap k y
    let r := (momentMatrix t L).rank
    L P.obj = P.optVal ∧ 1 ≤ r ∧
      ∃ (pts : Fin r → (σ → ℝ)) (w : Fin r → ℝ),
        Function.Injective pts ∧ (∀ i, P.IsMinimizer (pts i)) ∧
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * t →
          L p = ∑ i, w i * MvPolynomial.eval (pts i) p := by
  intro L r
  obtain ⟨h1, hM_k, hΦ, hΨ⟩ :=
    isMomentOrderRel_iff.mp (PolyOptProblem.mem_momentFeasibleSet_iff.mp hy.1)
  have hM_t : (momentMatrix t L).PosSemidef := by
    rw [posSemidef_momentMatrix_iff]
    intro p hp
    exact (posSemidef_momentMatrix_iff.mp hM_k) p (hp.mono ht_hi)
  obtain ⟨pts, w, interp, hpts_inj, hw_pos, hw_sum1, _, hrep, hinterp_deg, hinterp_eval⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hM_t hflat
  have hw_sum : ∑ i, w i = 1 := hw_sum1.trans h1
  have hr_pos : 1 ≤ r := one_le_rank_momentMatrix_of_map_one h1
  have hpts_feas : ∀ i : Fin r, pts i ∈ P.feasibleSet := by
    intro i
    rw [PolyOptProblem.mem_feasibleSet_iff]
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · have hp_d0 : polyHalfDegree p ≤ P.constraintHalfDeg :=
        PolyOptProblem.polyHalfDegree_le_constraintHalfDeg_of_mem_eqPolys hp
      have hp_t : polyHalfDegree p ≤ max P.constraintHalfDeg 1 :=
        hp_d0.trans (le_max_left _ _)
      have hp_deg : p.totalDegree ≤ 2 * polyHalfDegree p :=
        totalDegree_le_two_mul_polyHalfDegree p
      refine eval_eq_zero_of_forall_mul_eq_zero hflat.2.1 hp_t hp_deg hw_pos hrep
        hinterp_deg hinterp_eval (fun q hq_deg ↦ ?_) i
      refine (localizingMatrix_eq_zero_iff_forall_mul_eq_zero.mp (hΦ p hp).2) q ?_
      exact hq_deg.trans (by omega)
    · have hq_d0 : polyHalfDegree q ≤ P.constraintHalfDeg :=
        PolyOptProblem.polyHalfDegree_le_constraintHalfDeg_of_mem_ineqPolys hq
      have hq_t : polyHalfDegree q ≤ max P.constraintHalfDeg 1 :=
        hq_d0.trans (le_max_left _ _)
      have hq_deg : q.totalDegree ≤ 2 * polyHalfDegree q :=
        totalDegree_le_two_mul_polyHalfDegree q
      have hloc_t : (localizingMatrix (t - polyHalfDegree q) q L).PosSemidef := by
        rw [posSemidef_localizingMatrix_iff]
        intro s hs
        exact (posSemidef_localizingMatrix_iff.mp (hΨ q hq).2) s
          (hs.mono (Nat.sub_le_sub_right ht_hi _))
      exact eval_nonneg_of_posSemidef_localizingMatrix hflat.2.1 hq_t hq_deg hw_pos hrep
        hinterp_deg hinterp_eval hloc_t i
  have hf_deg : P.obj.totalDegree ≤ 2 * t :=
    (totalDegree_le_two_mul_polyHalfDegree P.obj).trans
      (Nat.mul_le_mul_left 2 (P.polyHalfDegree_obj_le_minRelaxOrder.trans ht_lo))
  have hL_obj : L P.obj = ∑ i, w i * MvPolynomial.eval (pts i) P.obj := hrep P.obj hf_deg
  have hle_pt : ∀ z ∈ P.feasibleSet, L P.obj ≤ MvPolynomial.eval z P.obj := fun z hz ↦ by
    have hyz := monomialVec_mem_momentFeasibleSet hz
      (P.constraintHalfDeg_le_minRelaxOrder.trans (ht_lo.trans ht_hi))
    exact (hy.2 _ hyz).trans_eq
      (truncatedRieszMap_monomialVec_obj_eq_eval z (ht_lo.trans ht_hi))
  have hpts_min : ∀ i : Fin r, P.IsMinimizer (pts i) := by
    intro i
    rw [PolyOptProblem.isMinimizer_iff]
    refine ⟨hpts_feas i, fun z hz ↦ ?_⟩
    by_contra! hlt
    have hall_le : ∀ j : Fin r, L P.obj ≤ MvPolynomial.eval (pts j) P.obj :=
      fun j ↦ hle_pt (pts j) (hpts_feas j)
    have hsum_zero : ∑ j : Fin r, w j * (MvPolynomial.eval (pts j) P.obj - L P.obj) = 0 := by
      calc ∑ j : Fin r, w j * (MvPolynomial.eval (pts j) P.obj - L P.obj)
          = (∑ j : Fin r, w j * MvPolynomial.eval (pts j) P.obj) -
              (∑ j : Fin r, w j) * L P.obj := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = L P.obj - 1 * L P.obj := by rw [hL_obj, hw_sum]
        _ = 0 := by ring
    have hterm_zero : ∀ j : Fin r,
        w j * (MvPolynomial.eval (pts j) P.obj - L P.obj) = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦
        mul_nonneg (hw_pos l).le (sub_nonneg.mpr (hall_le l)))).mp hsum_zero j
        (Finset.mem_univ j)
    have hpt_eq : MvPolynomial.eval (pts i) P.obj = L P.obj :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hterm_zero i)).resolve_left (hw_pos i).ne')
    have hzeq := hle_pt z hz
    linarith
  have hL_opt : L P.obj = P.optVal := by
    have hall_opt : ∀ i : Fin r, MvPolynomial.eval (pts i) P.obj = P.optVal := fun i ↦
      (hpts_min i).eval_eq_optVal
    rw [hL_obj]
    simp_rw [hall_opt, ← Finset.sum_mul, hw_sum, one_mul]
  exact ⟨hL_opt, hr_pos, pts, w, hpts_inj, hpts_min, hw_pos, hw_sum, hrep⟩

/-- **Moment Relaxation Infeasibility Certificate**: if `P.constraintHalfDeg ≤ k` and the order-`k`
moment relaxation is infeasible, then `P.feasibleSet = ∅`. -/
theorem momentFeasibleSet_eq_empty_imp_feasibleSet_eq_empty {σ : Type*} [Fintype σ]
    {P : PolyOptProblem σ} {k : ℕ} (hk : P.constraintHalfDeg ≤ k)
    (hemp : P.momentFeasibleSet k = ∅) :
    P.feasibleSet = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hy := monomialVec_mem_momentFeasibleSet hz hk
  rw [hemp] at hy
  exact hy

/-- **GNE Verification Early-Stopping Criterion**: for any feasible profile `u ∈ G.feasibleSet`
and relaxation order `k ≥ (G.verifyGNEPOP i u).minRelaxOrder`, if `0 ≤ momentOptValEReal k`, then
player `i`'s strategy `u i` already lies in `G.playerMinimizerSet i u` without minimizer
extraction. -/
theorem mem_playerMinimizerSet_of_verifyGNEPOP_momentOptValEReal_nonneg {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {u : StrategyProfile N n} (hu : u ∈ G.feasibleSet)
    {k : ℕ} (hk : (G.verifyGNEPOP i u).minRelaxOrder ≤ k)
    (hnonneg : (0 : EReal) ≤ (G.verifyGNEPOP i u).momentOptValEReal k) :
    u i ∈ G.playerMinimizerSet i u := by
  rw [mem_playerMinimizerSet_iff]
  refine ⟨(mem_feasibleSet_iff.mp hu) i, fun xi hxi ↦ ?_⟩
  have hle_opt := momentOptValEReal_le_optValEReal (G.verifyGNEPOP i u) hk
  have h0_le_opt : (0 : EReal) ≤ (G.verifyGNEPOP i u).optValEReal := hnonneg.trans hle_opt
  have hxi_feas : xi ∈ (G.verifyGNEPOP i u).feasibleSet :=
    mem_feasibleSet_verifyGNEPOP_iff.mpr hxi
  have hxi_ge : (0 : EReal) ≤ (MvPolynomial.eval xi (G.verifyGNEPOP i u).obj : EReal) :=
    h0_le_opt.trans (iInf₂_le xi hxi_feas)
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, eval_obj_verifyGNEPOP, verifyGap_def,
    sub_nonneg] at hxi_ge
  simpa only [Function.update_eq_self] using hxi_ge

/-! ### First-order moment vector `u^{(k)}` `(5.5)` and Theorem 5.2 -/

/-- First-order moment vector `u^{(k)} = (y_{e_1}, ..., y_{e_n})` extracted from a truncated
multi-sequence `y : BoundedDegreeIndex σ (2 * k) → ℝ` (totalized to `0` when `k = 0`). -/
noncomputable def extractedFirstMomentVec {σ : Type*} (k : ℕ)
    (y : BoundedDegreeIndex σ (2 * k) → ℝ) : σ → ℝ :=
  fun idx ↦ if hk : 1 ≤ k then y ⟨Finsupp.single idx 1, by simp; omega⟩ else 0

/-- Definitional unfolding of `extractedFirstMomentVec`. -/
theorem extractedFirstMomentVec_def {σ : Type*} (k : ℕ)
    (y : BoundedDegreeIndex σ (2 * k) → ℝ) :
    extractedFirstMomentVec k y =
      fun idx ↦ if hk : 1 ≤ k then y ⟨Finsupp.single idx 1, by simp; omega⟩ else 0 := by
  rfl

/-- Agreement between `extractedFirstMomentVec k y idx` and `truncatedRieszMap k y (X idx)` for
relaxation orders `k ≥ 1`. -/
@[simp] theorem extractedFirstMomentVec_eq_truncatedRieszMap_X {σ : Type*} [Fintype σ]
    {k : ℕ} (hk : 1 ≤ k) (y : BoundedDegreeIndex σ (2 * k) → ℝ) (idx : σ) :
    extractedFirstMomentVec k y idx = truncatedRieszMap k y (MvPolynomial.X idx) := by
  rw [extractedFirstMomentVec_def, truncatedRieszMap_X hk y idx]
  split_ifs; rfl

/-- Predicate classifying the three branching POPs solved along the branching tree:
`firstKKTPOP`, `branchMinPOP`, and `branchMaxPOP`. -/
def QuasiLinearGNEP.IsBranchingPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (P : PolyOptProblem (StrategyIdx N n)) : Prop :=
  P = G.firstKKTPOP J Θ ∨ (∃ uj δ, P = G.branchMinPOP J Θ uj δ) ∨
    (∃ uj δ, P = G.branchMaxPOP J Θ uj δ)

/-- Definitional unfolding of `QuasiLinearGNEP.IsBranchingPOP`. -/
theorem isBranchingPOP_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (P : PolyOptProblem (StrategyIdx N n)) :
    G.IsBranchingPOP J Θ P =
      (P = G.firstKKTPOP J Θ ∨ (∃ uj δ, P = G.branchMinPOP J Θ uj δ) ∨
        (∃ uj δ, P = G.branchMaxPOP J Θ uj δ)) := by
  rfl

/-- Unfolding equivalence for `QuasiLinearGNEP.IsBranchingPOP`. -/
@[simp] theorem isBranchingPOP_iff {N : ℕ} {n m : Fin N → ℕ} {G : QuasiLinearGNEP N n m}
    {J : LabelTuple N m} {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {P : PolyOptProblem (StrategyIdx N n)} :
    G.IsBranchingPOP J Θ P ↔
      P = G.firstKKTPOP J Θ ∨ (∃ uj δ, P = G.branchMinPOP J Θ uj δ) ∨
        (∃ uj δ, P = G.branchMaxPOP J Θ uj δ) := by
  rfl

/-- **Infeasibility Detection on Finite Varieties**: if `P` is one of the branching POPs with
finite equality variety `P.zeroLocus.Finite` and `P.feasibleSet = ∅`, then the order-`k` moment
relaxation is infeasible for all sufficiently large `k`. -/
theorem branchingPOP_infeasible_eventually_moment_infeasible {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {P : PolyOptProblem (StrategyIdx N n)} (_hbr : G.IsBranchingPOP J Θ P)
    (hZ : P.zeroLocus.Finite) (hfeas : P.feasibleSet = ∅) :
    ∃ K ≥ P.minRelaxOrder, ∀ k ≥ K, P.momentFeasibleSet k = ∅ := by
  have hZ' :
      ({x | ∀ p ∈ P.eqPolys, MvPolynomial.eval x p = 0} : Set (StrategyIdx N n → ℝ)).Finite := by
    simpa only [PolyOptProblem.zeroLocus_def] using hZ
  have hfeas' : ({x | (∀ p ∈ P.eqPolys, MvPolynomial.eval x p = 0) ∧
      ∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval x q} : Set (StrategyIdx N n → ℝ)) = ∅ := by
    simpa only [PolyOptProblem.feasibleSet_def] using hfeas
  have hconv := exists_finiteVariety_moment_convergence P.eqPolys P.ineqPolys hZ' P.obj
  obtain ⟨T₀, _, K, _, hmain⟩ := hconv
  refine ⟨max K P.minRelaxOrder, le_max_right _ _, fun k hk ↦ ?_⟩
  have hk_K : K ≤ k := (le_max_left _ _).trans hk
  have hno := (hmain k hk_K).1 hfeas'
  ext y
  simp only [PolyOptProblem.mem_momentFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
  exact hno y

/-- **Feasible Exactness and Flat Truncation on Finite Varieties**: if `P` is one of the branching
POPs with `P.zeroLocus.Finite` and `P.feasibleSet.Nonempty`, then for sufficiently large `T₀` and
`k ≥ K`, `P.momentFeasibleSet k` admits a minimizer, `f_{mom, k} = f_{min}`, and every
moment-feasible point satisfies flat truncation (with matching rank `rank M_{T₀} = rank M_{T₀ - d₀}`
whenever `1 ≤ P.constraintHalfDeg`). -/
theorem branchingPOP_feasible_eventually_exact_and_flat {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {P : PolyOptProblem (StrategyIdx N n)} (_hbr : G.IsBranchingPOP J Θ P)
    (hZ : P.zeroLocus.Finite) (hfeas : P.feasibleSet.Nonempty) :
    ∃ T₀ ≥ max P.minRelaxOrder 1, ∃ K ≥ T₀, ∀ k ≥ K,
      (∃ y, P.IsMomentMinimizer k y) ∧ P.momentOptVal k = P.optVal ∧
      ∀ y ∈ P.momentFeasibleSet k,
        IsFlatMomentMatrix T₀ (max P.constraintHalfDeg 1) (truncatedRieszMap k y) ∧
        (1 ≤ P.constraintHalfDeg →
          (momentMatrix T₀ (truncatedRieszMap k y)).rank =
            (momentMatrix (T₀ - P.constraintHalfDeg) (truncatedRieszMap k y)).rank) := by
  have hZ' :
      ({x | ∀ p ∈ P.eqPolys, MvPolynomial.eval x p = 0} : Set (StrategyIdx N n → ℝ)).Finite := by
    simpa only [PolyOptProblem.zeroLocus_def] using hZ
  have hfeas_fin : P.feasibleSet.Finite := hZ.subset fun z hz ↦
    PolyOptProblem.mem_zeroLocus_iff.mpr (PolyOptProblem.mem_feasibleSet_iff.mp hz).1
  have hconv := exists_finiteVariety_moment_convergence P.eqPolys P.ineqPolys hZ' P.obj
  obtain ⟨T₀, hT₀, K, hK, hmain⟩ := hconv
  have hT₀_ge : max P.minRelaxOrder 1 ≤ T₀ := hT₀
  refine ⟨T₀, hT₀_ge, K, hK, fun k hk ↦ ?_⟩
  have hk_d1 : P.minRelaxOrder ≤ k :=
    P.minRelaxOrder.le_refl.trans
      ((le_max_left P.minRelaxOrder 1).trans (hT₀_ge.trans (hK.trans hk)))
  have hkd0 : P.constraintHalfDeg ≤ k := P.constraintHalfDeg_le_minRelaxOrder.trans hk_d1
  obtain ⟨zStar, hzStar, hmin_z⟩ :=
    Set.exists_min_image P.feasibleSet (fun z ↦ MvPolynomial.eval z P.obj) hfeas_fin hfeas
  have hzStar_min : P.IsMinimizer zStar := PolyOptProblem.isMinimizer_iff.mpr ⟨hzStar, hmin_z⟩
  have hzStar_opt : MvPolynomial.eval zStar P.obj = P.optVal := hzStar_min.eval_eq_optVal
  let yStar : BoundedDegreeIndex (StrategyIdx N n) (2 * k) → ℝ := monomialVec (2 * k) zStar
  have hyStar_feas : yStar ∈ P.momentFeasibleSet k := monomialVec_mem_momentFeasibleSet hzStar hkd0
  have hyStar_obj : truncatedRieszMap k yStar P.obj = P.optVal :=
    (truncatedRieszMap_monomialVec_obj_eq_eval zStar hk_d1).trans hzStar_opt
  have hlow : ∀ y ∈ P.momentFeasibleSet k, P.optVal ≤ truncatedRieszMap k y P.obj := by
    intro y hy
    have hinf :=
      ((hmain k hk).2 y hy).2.1 (by simpa only [PolyOptProblem.feasibleSet_def] using hfeas)
    simpa only [PolyOptProblem.optVal_def, PolyOptProblem.feasibleSet_def] using hinf
  have hyStar_min : P.IsMomentMinimizer k yStar :=
    PolyOptProblem.isMomentMinimizer_iff.mpr
      ⟨hyStar_feas, fun y' hy' ↦ hyStar_obj.symm ▸ hlow y' hy'⟩
  refine ⟨⟨yStar, hyStar_min⟩, ?_, fun y hy ↦ ?_⟩
  · rw [← hyStar_min.eval_eq_momentOptVal, hyStar_obj]
  · have hflat :
        IsFlatMomentMatrix T₀ (max P.constraintHalfDeg 1) (truncatedRieszMap k y) := by
      simpa only [← PolyOptProblem.constraintHalfDeg_def] using ((hmain k hk).2 y hy).2.2.1
    refine ⟨hflat, fun hd0 ↦ ?_⟩
    have hmax : max P.constraintHalfDeg 1 = P.constraintHalfDeg := max_eq_left hd0
    have hrank := (isFlatMomentMatrix_iff.mp hflat).2.2
    rw [hmax] at hrank
    exact hrank

private lemma ae_injOn_thetaEval_of_finite {N : ℕ} {n : Fin N → ℕ}
    {Z : Set (StrategyProfile N n)} (hZ : Z.Finite) :
    ∀ᵐ θ ∂(MeasureTheory.volume : MeasureTheory.Measure (QuadCoeffSpace N n)),
      Set.InjOn (thetaEval (symmMatOfQuadCoeffs θ)) Z := by
  classical
  let badPairs : Finset (StrategyProfile N n × StrategyProfile N n) :=
    (hZ.toFinset ×ˢ hZ.toFinset).filter fun p ↦ p.1 ≠ p.2
  have hzero : ∀ p ∈ badPairs,
      MeasureTheory.volume {θ : QuadCoeffSpace N n |
        thetaEval (symmMatOfQuadCoeffs θ) p.1 = thetaEval (symmMatOfQuadCoeffs θ) p.2} = 0 := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let v : QuadCoeffSpace N n := quadFeatureVec p.1 - quadFeatureVec p.2
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr (quadFeatureVec_injective.ne hp_ne)
    let L : QuadCoeffSpace N n →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
    have hL_ne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have hv_ker : v ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
      have hvv : inner ℝ v v = 0 := by simpa [L] using hv_ker
      exact hv_ne (inner_self_eq_zero.mp hvv)
    have hset : {θ : QuadCoeffSpace N n |
        thetaEval (symmMatOfQuadCoeffs θ) p.1 = thetaEval (symmMatOfQuadCoeffs θ) p.2} =
        (LinearMap.ker L : Set (QuadCoeffSpace N n)) := by
      ext θ
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker]
      change thetaEval (symmMatOfQuadCoeffs θ) p.1 = thetaEval (symmMatOfQuadCoeffs θ) p.2 ↔
        inner ℝ v θ = 0
      rw [inner_sub_left, inner_quadFeatureVec_left, inner_quadFeatureVec_left, sub_eq_zero]
    rw [hset]
    exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker L) hL_ne
  have hUnion : MeasureTheory.volume (⋃ p ∈ badPairs,
      {θ : QuadCoeffSpace N n |
        thetaEval (symmMatOfQuadCoeffs θ) p.1 = thetaEval (symmMatOfQuadCoeffs θ) p.2}) = 0 :=
    MeasureTheory.measure_biUnion_null_iff badPairs.countable_toSet |>.mpr hzero
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun θ hθ ↦ ?_) hUnion
  simp only [Set.mem_ofPred_eq, Set.InjOn, not_forall] at hθ
  rcases hθ with ⟨x, hx, y, hy, hxy, hne⟩
  exact Set.mem_iUnion₂.mpr ⟨(x, y),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hZ.mem_toFinset.mpr hx, hZ.mem_toFinset.mpr hy⟩, hne⟩, hxy⟩

private lemma zeroLocus_eq_firstKKTPOP_of_isFirstOrBranchMin {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {P : PolyOptProblem (StrategyIdx N n)}
    (hP : P = G.firstKKTPOP J Θ ∨ ∃ uj δ, P = G.branchMinPOP J Θ uj δ) :
    P.zeroLocus = (G.firstKKTPOP J Θ).zeroLocus := by
  ext z
  rw [PolyOptProblem.mem_zeroLocus_iff, PolyOptProblem.mem_zeroLocus_iff]
  rcases hP with rfl | ⟨uj, δ, rfl⟩
  · exact Iff.rfl
  · simp

private lemma obj_eq_thetaPoly_of_isFirstOrBranchMin {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {P : PolyOptProblem (StrategyIdx N n)}
    (hP : P = G.firstKKTPOP J Θ ∨ ∃ uj δ, P = G.branchMinPOP J Θ uj δ) :
    P.obj = thetaPoly Θ := by
  rcases hP with rfl | ⟨uj, δ, rfl⟩ <;> simp

/-- **Generic Rank-1 Uniqueness on Finite Varieties**: for almost every `θ : QuadCoeffSpace N n`,
whenever `Θ = symmMatOfQuadCoeffs θ` is positive definite and `P` is `firstKKTPOP` or
`branchMinPOP` with finite `P.zeroLocus` and nonempty `P.feasibleSet`, `P` has a unique minimizer
and for all sufficiently large `k` every moment minimizer `yk` satisfies `extractedFirstMomentVec
k yk` is that unique minimizer and `rank M_{T₀}(yk) = 1`. -/
theorem ae_firstKKTPOP_or_branchMinPOP_eventually_unique_minimizer {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) :
    ∀ᵐ θ ∂(MeasureTheory.volume : MeasureTheory.Measure (QuadCoeffSpace N n)),
      let Θ := symmMatOfQuadCoeffs θ
      Θ.PosDef → ∀ P : PolyOptProblem (StrategyIdx N n),
        (P = G.firstKKTPOP J Θ ∨ ∃ uj δ, P = G.branchMinPOP J Θ uj δ) →
        P.zeroLocus.Finite → P.feasibleSet.Nonempty →
        (∃! zStar, P.IsMinimizer zStar) ∧
        ∃ T₀ ≥ max P.minRelaxOrder 1, ∃ K ≥ T₀, ∀ k ≥ K,
          ∀ yk : BoundedDegreeIndex (StrategyIdx N n) (2 * k) → ℝ,
            P.IsMomentMinimizer k yk →
            P.IsMinimizer (extractedFirstMomentVec k yk) ∧
            (∀ z, P.IsMinimizer z → z = extractedFirstMomentVec k yk) ∧
            (momentMatrix T₀ (truncatedRieszMap k yk)).rank = 1 := by
  classical
  let Z0 : Set (StrategyProfile N n) :=
    unflatStrategy '' {z | ∀ p ∈ G.kktSliceEqPolys J, MvPolynomial.eval z p = 0}
  by_cases hZ0 : Z0.Finite
  · filter_upwards [ae_injOn_thetaEval_of_finite hZ0] with θ hInj _Θ _hPosDef P hP hZ hfeas
    have hP_obj : P.obj = thetaPoly (symmMatOfQuadCoeffs θ) :=
      obj_eq_thetaPoly_of_isFirstOrBranchMin hP
    have hInj_P : Set.InjOn (fun z ↦ MvPolynomial.eval z P.obj) P.feasibleSet := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hz₁_Z : z₁ ∈ {z | ∀ p ∈ G.kktSliceEqPolys J, MvPolynomial.eval z p = 0} := by
        have hz₁' := PolyOptProblem.mem_zeroLocus_iff.mp
          (zeroLocus_eq_firstKKTPOP_of_isFirstOrBranchMin hP ▸
            (PolyOptProblem.mem_zeroLocus_iff.mpr (PolyOptProblem.mem_feasibleSet_iff.mp hz₁).1))
        simpa using hz₁'
      have hz₂_Z : z₂ ∈ {z | ∀ p ∈ G.kktSliceEqPolys J, MvPolynomial.eval z p = 0} := by
        have hz₂' := PolyOptProblem.mem_zeroLocus_iff.mp
          (zeroLocus_eq_firstKKTPOP_of_isFirstOrBranchMin hP ▸
            (PolyOptProblem.mem_zeroLocus_iff.mpr (PolyOptProblem.mem_feasibleSet_iff.mp hz₂).1))
        simpa using hz₂'
      have hEq_theta : thetaEval (symmMatOfQuadCoeffs θ) (unflatStrategy z₁) =
          thetaEval (symmMatOfQuadCoeffs θ) (unflatStrategy z₂) := by
        simpa only [hP_obj, eval_thetaPoly_flat] using hEq
      have hu := hInj ⟨z₁, hz₁_Z, rfl⟩ ⟨z₂, hz₂_Z, rfl⟩ hEq_theta
      rw [← flatStrategy_unflatStrategy z₁, ← flatStrategy_unflatStrategy z₂, hu]
    have hfeas_fin : P.feasibleSet.Finite := hZ.subset fun z hz ↦
      PolyOptProblem.mem_zeroLocus_iff.mpr (PolyOptProblem.mem_feasibleSet_iff.mp hz).1
    obtain ⟨zStar, hzStar, hmin_z⟩ :=
      Set.exists_min_image P.feasibleSet (fun z ↦ MvPolynomial.eval z P.obj) hfeas_fin hfeas
    have hzStar_min : P.IsMinimizer zStar := PolyOptProblem.isMinimizer_iff.mpr ⟨hzStar, hmin_z⟩
    have hzStar_uniq_min : ∀ z, P.IsMinimizer z → z = zStar := fun z hz ↦ by
      have hz_feas : z ∈ P.feasibleSet := (PolyOptProblem.isMinimizer_iff.mp hz).1
      have hle1 : MvPolynomial.eval z P.obj ≤ MvPolynomial.eval zStar P.obj :=
        (PolyOptProblem.isMinimizer_iff.mp hz).2 zStar hzStar
      have hle2 : MvPolynomial.eval zStar P.obj ≤ MvPolynomial.eval z P.obj := hmin_z z hz_feas
      exact hInj_P hz_feas hzStar (le_antisymm hle1 hle2)
    have hzStar_strict : ∀ z ∈ P.feasibleSet, z ≠ zStar →
        MvPolynomial.eval zStar P.obj < MvPolynomial.eval z P.obj := fun z hz hne ↦
      lt_of_le_of_ne (hmin_z z hz) fun hEq ↦ hne (hInj_P hzStar hz hEq).symm
    have hZ' :
        ({x | ∀ p ∈ P.eqPolys, MvPolynomial.eval x p = 0} : Set (StrategyIdx N n → ℝ)).Finite := by
      simpa only [PolyOptProblem.zeroLocus_def] using hZ
    obtain ⟨T₀, hT₀, K, hK, hmain⟩ :=
      exists_finiteVariety_moment_convergence P.eqPolys P.ineqPolys hZ' P.obj
    have hT₀_ge : max P.minRelaxOrder 1 ≤ T₀ := hT₀
    refine ⟨⟨zStar, hzStar_min, hzStar_uniq_min⟩, T₀, hT₀_ge, K, hK, fun k hk yk hyk ↦ ?_⟩
    have hk_d1 : P.minRelaxOrder ≤ k :=
      P.minRelaxOrder.le_refl.trans
        ((le_max_left P.minRelaxOrder 1).trans (hT₀_ge.trans (hK.trans hk)))
    have hkd0 : P.constraintHalfDeg ≤ k := P.constraintHalfDeg_le_minRelaxOrder.trans hk_d1
    have hyStar_feas : monomialVec (2 * k) zStar ∈ P.momentFeasibleSet k :=
      monomialVec_mem_momentFeasibleSet hzStar hkd0
    have hL_le : truncatedRieszMap k yk P.obj ≤ MvPolynomial.eval zStar P.obj :=
      ((PolyOptProblem.isMomentMinimizer_iff.mp hyk).2 _ hyStar_feas).trans_eq
        (truncatedRieszMap_monomialVec_obj_eq_eval zStar hk_d1)
    have hzStar_strict' : ∀ z ∈ ({x | (∀ p ∈ P.eqPolys, MvPolynomial.eval x p = 0) ∧
        ∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval x q} : Set (StrategyIdx N n → ℝ)),
        z ≠ zStar → MvPolynomial.eval zStar P.obj < MvPolynomial.eval z P.obj := by
      simpa only [← PolyOptProblem.feasibleSet_def] using hzStar_strict
    have huniq := ((hmain k hk).2 yk (PolyOptProblem.mem_momentFeasibleSet_iff.mp
      (PolyOptProblem.isMomentMinimizer_iff.mp hyk).1)).2.2.2 zStar
      (PolyOptProblem.mem_feasibleSet_iff.mp hzStar) hzStar_strict' hL_le
    have hk_pos : 1 ≤ k :=
      (le_max_right P.minRelaxOrder 1).trans (hT₀_ge.trans (hK.trans hk))
    have hvec_eq : extractedFirstMomentVec k yk = zStar := by
      ext idx
      rw [extractedFirstMomentVec_eq_truncatedRieszMap_X hk_pos]
      exact huniq.2.1 idx
    rw [hvec_eq]
    exact ⟨hzStar_min, hzStar_uniq_min, huniq.2.2⟩
  · refine Filter.Eventually.of_forall fun θ _ P hP hZ _ ↦ False.elim (hZ0 ?_)
    have hZ_eq : Z0 = unflatStrategy '' P.zeroLocus := by
      rw [zeroLocus_eq_firstKKTPOP_of_isFirstOrBranchMin hP]
      ext x; simp [Z0, PolyOptProblem.zeroLocus_def]
    rw [hZ_eq]
    exact hZ.image unflatStrategy

/-! ### Joint intended-domain non-vacuity on `example3_1GNEP` -/

/-- The equality variety `(example3_1GNEP.firstKKTPOP example3_5LabelTuple 1).zeroLocus` of the
initial KKT POP on `example3_1GNEP` is finite. -/
theorem example3_1_firstKKTPOP_zeroLocus_finite :
    (example3_1GNEP.firstKKTPOP example3_5LabelTuple 1).zeroLocus.Finite := by
  let P := example3_1GNEP.firstKKTPOP example3_5LabelTuple 1
  have hsub : P.zeroLocus ⊆ {z : StrategyIdx 2 (fun _ ↦ 2) → ℝ |
      (z ⟨0, 0⟩ - 6 * z ⟨0, 1⟩) * (2 - (z ⟨0, 0⟩ + z ⟨0, 1⟩)) = 0 ∧
      (z ⟨0, 0⟩ - z ⟨0, 1⟩) *
        (6 * z ⟨0, 0⟩ + z ⟨0, 1⟩ - (z ⟨1, 0⟩ + z ⟨1, 1⟩) - 1) = 0 ∧
      z ⟨1, 1⟩ * (2 * z ⟨0, 0⟩ - z ⟨1, 0⟩ + z ⟨1, 1⟩ - 2) = 0 ∧
      (z ⟨1, 0⟩ + z ⟨1, 1⟩) * z ⟨1, 0⟩ = 0} := by
    intro z hz
    rw [PolyOptProblem.mem_zeroLocus_iff, eqPolys_firstKKTPOP] at hz
    have h00_mem : (0 : Fin 4) ∈ example3_5LabelTuple 0 := by
      rw [example3_5LabelTuple_zero]; decide
    have h03_mem : (3 : Fin 4) ∈ example3_5LabelTuple 0 := by
      rw [example3_5LabelTuple_zero]; decide
    have h10_mem : (0 : Fin 4) ∈ example3_5LabelTuple 1 := by
      rw [example3_5LabelTuple_one]; decide
    have h11_mem : (1 : Fin 4) ∈ example3_5LabelTuple 1 := by
      rw [example3_5LabelTuple_one]; decide
    have h00 : MvPolynomial.eval z
        (example3_1GNEP.complPoly example3_5LabelTuple 0 ⟨0, h00_mem⟩) = 0 :=
      hz _ (mem_kktSliceEqPolys_iff.mpr (Or.inr ⟨0, ⟨0, h00_mem⟩, rfl⟩))
    have h03 : MvPolynomial.eval z
        (example3_1GNEP.complPoly example3_5LabelTuple 0 ⟨3, h03_mem⟩) = 0 :=
      hz _ (mem_kktSliceEqPolys_iff.mpr (Or.inr ⟨0, ⟨3, h03_mem⟩, rfl⟩))
    have h10 : MvPolynomial.eval z
        (example3_1GNEP.complPoly example3_5LabelTuple 1 ⟨0, h10_mem⟩) = 0 :=
      hz _ (mem_kktSliceEqPolys_iff.mpr (Or.inr ⟨1, ⟨0, h10_mem⟩, rfl⟩))
    have h11 : MvPolynomial.eval z
        (example3_1GNEP.complPoly example3_5LabelTuple 1 ⟨1, h11_mem⟩) = 0 :=
      hz _ (mem_kktSliceEqPolys_iff.mpr (Or.inr ⟨1, ⟨1, h11_mem⟩, rfl⟩))
    have hev_eq : ∀ i (k : example3_5LabelTuple i), MvPolynomial.eval z
        (example3_1GNEP.complPoly example3_5LabelTuple i k) =
        example3_1GNEP.pLME i (example3_5LabelTuple i) (unflatStrategy z) k *
          example3_1GNEP.constraintSlack i (unflatStrategy z) k.1 := fun i k ↦ by
      simpa only [flatStrategy_unflatStrategy] using
        eval_complPoly example3_1GNEP example3_5LabelTuple i k (unflatStrategy z)
    rw [hev_eq] at h00 h03 h10 h11
    have hp00 : example3_1GNEP.pLME 0 (example3_5LabelTuple 0) (unflatStrategy z)
        ⟨0, h00_mem⟩ = (2 / 5 : ℝ) * (z ⟨0, 0⟩ - 6 * z ⟨0, 1⟩) := by
      have hfst := example3_1_pLME_zero_pair03_fst (unflatStrategy z)
      generalize hS : example3_5LabelTuple 0 = S at h00_mem ⊢
      have hSeq : S = {0, 3} := hS.symm.trans example3_5LabelTuple_zero
      subst hSeq
      simpa only [unflatStrategy_apply] using hfst
    have hp03 : example3_1GNEP.pLME 0 (example3_5LabelTuple 0) (unflatStrategy z)
        ⟨3, h03_mem⟩ = (2 / 5 : ℝ) * (z ⟨0, 0⟩ - z ⟨0, 1⟩) := by
      have hsnd := example3_1_pLME_zero_pair03_snd (unflatStrategy z)
      generalize hS : example3_5LabelTuple 0 = S at h03_mem ⊢
      have hSeq : S = {0, 3} := hS.symm.trans example3_5LabelTuple_zero
      subst hSeq
      simpa only [unflatStrategy_apply] using hsnd
    have hp10 : example3_1GNEP.pLME 1 (example3_5LabelTuple 1) (unflatStrategy z)
        ⟨0, h10_mem⟩ = 2 * z ⟨1, 1⟩ := by
      have hfst := example3_1_pLME_one_pair01_fst (unflatStrategy z)
      generalize hS : example3_5LabelTuple 1 = S at h10_mem ⊢
      have hSeq : S = {0, 1} := hS.symm.trans example3_5LabelTuple_one
      subst hSeq
      simpa only [unflatStrategy_apply] using hfst
    have hp11 : example3_1GNEP.pLME 1 (example3_5LabelTuple 1) (unflatStrategy z)
        ⟨1, h11_mem⟩ = 2 * (z ⟨1, 0⟩ + z ⟨1, 1⟩) := by
      have hsnd := example3_1_pLME_one_pair01_snd (unflatStrategy z)
      generalize hS : example3_5LabelTuple 1 = S at h11_mem ⊢
      have hSeq : S = {0, 1} := hS.symm.trans example3_5LabelTuple_one
      subst hSeq
      simpa only [unflatStrategy_apply] using hsnd
    rw [hp00, example3_1GNEP_constraintSlack_zero] at h00
    rw [hp03, example3_1GNEP_constraintSlack_zero] at h03
    rw [hp10, example3_1GNEP_constraintSlack_one] at h10
    rw [hp11, example3_1GNEP_constraintSlack_one] at h11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, unflatStrategy_apply] at h00 h03 h10 h11
    have h03' : (2 / 5 : ℝ) * (z ⟨0, 0⟩ - z ⟨0, 1⟩) *
        (6 * z ⟨0, 0⟩ + z ⟨0, 1⟩ - (z ⟨1, 0⟩ + z ⟨1, 1⟩) - 1) = 0 := by
      simpa only [Matrix.cons_val] using h03
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (5 / 2 : ℝ) * h00
    · linear_combination (5 / 2 : ℝ) * h03'
    · linear_combination (1 / 2 : ℝ) * h10
    · linear_combination (1 / 2 : ℝ) * h11
  let mkPt : ℝ → ℝ → ℝ → ℝ → (StrategyIdx 2 (fun _ ↦ 2) → ℝ) := fun a b c d idx ↦
    match idx with
    | ⟨0, 0⟩ => a
    | ⟨0, 1⟩ => b
    | ⟨1, 0⟩ => c
    | ⟨1, 1⟩ => d
  let branch16 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → (StrategyIdx 2 (fun _ ↦ 2) → ℝ)
    | 0, 0, 0, 0 => mkPt 0 0 0 0
    | 0, 0, 0, 1 => mkPt (6 / 37) (1 / 37) 0 0
    | 0, 0, 1, 0 => mkPt 1 1 0 0
    | 0, 0, 1, 1 => mkPt (-1 / 5) (11 / 5) 0 0
    | 0, 1, 0, 0 => mkPt 0 0 (-1) 1
    | 0, 1, 0, 1 => mkPt (6 / 37) (1 / 37) (-31 / 37) (31 / 37)
    | 0, 1, 1, 0 => mkPt 1 1 0 0
    | 0, 1, 1, 1 => mkPt (-1 / 5) (11 / 5) (-6 / 5) (6 / 5)
    | 1, 0, 0, 0 => mkPt 0 0 0 0
    | 1, 0, 0, 1 => mkPt (6 / 37) (1 / 37) 0 0
    | 1, 0, 1, 0 => mkPt 1 1 0 0
    | 1, 0, 1, 1 => mkPt (-1 / 5) (11 / 5) 0 0
    | 1, 1, 0, 0 => mkPt 0 0 0 2
    | 1, 1, 0, 1 => mkPt (18 / 49) (3 / 49) 0 (62 / 49)
    | 1, 1, 1, 0 => mkPt 1 1 0 0
    | 1, 1, 1, 1 => mkPt (1 / 7) (13 / 7) 0 (12 / 7)
  refine ((Set.finite_range (fun q : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦
    branch16 q.1 q.2.1 q.2.2.1 q.2.2.2)).subset fun z hz ↦ ?_).subset hsub
  rcases hz with ⟨hc1, hc2, hc3, hc4⟩
  have hzeq : ∀ a b c d, z ⟨0, 0⟩ = a → z ⟨0, 1⟩ = b → z ⟨1, 0⟩ = c → z ⟨1, 1⟩ = d →
      z = mkPt a b c d := by
    intro a b c d ha hb hc hd
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [mkPt, ha, hb, hc, hd]
  have hp1 : z ⟨0, 0⟩ - 6 * z ⟨0, 1⟩ = 0 ∨ 2 - (z ⟨0, 0⟩ + z ⟨0, 1⟩) = 0 := mul_eq_zero.mp hc1
  have hp2 : z ⟨0, 0⟩ - z ⟨0, 1⟩ = 0 ∨
      6 * z ⟨0, 0⟩ + z ⟨0, 1⟩ - (z ⟨1, 0⟩ + z ⟨1, 1⟩) - 1 = 0 := mul_eq_zero.mp hc2
  have hp3 : z ⟨1, 1⟩ = 0 ∨ 2 * z ⟨0, 0⟩ - z ⟨1, 0⟩ + z ⟨1, 1⟩ - 2 = 0 := mul_eq_zero.mp hc3
  have hp4 : z ⟨1, 0⟩ + z ⟨1, 1⟩ = 0 ∨ z ⟨1, 0⟩ = 0 := mul_eq_zero.mp hc4
  rcases hp4 with hsum1 | hz10
  · rcases hp3 with hz11 | hlin3
    · have hz10' : z ⟨1, 0⟩ = 0 := by linarith
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact ⟨(0, 0, 0, 0), (hzeq 0 0 0 0 (by linarith) (by linarith) hz10' hz11).symm⟩
      · exact ⟨(0, 0, 0, 1),
          (hzeq (6 / 37) (1 / 37) 0 0 (by linarith) (by linarith) hz10' hz11).symm⟩
      · exact ⟨(0, 0, 1, 0), (hzeq 1 1 0 0 (by linarith) (by linarith) hz10' hz11).symm⟩
      · exact ⟨(0, 0, 1, 1),
          (hzeq (-1 / 5) (11 / 5) 0 0 (by linarith) (by linarith) hz10' hz11).symm⟩
    · rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact ⟨(0, 1, 0, 0),
          (hzeq 0 0 (-1) 1 (by linarith) (by linarith) (by linarith) (by linarith)).symm⟩
      · exact ⟨(0, 1, 0, 1), (hzeq (6 / 37) (1 / 37) (-31 / 37) (31 / 37)
          (by linarith) (by linarith) (by linarith) (by linarith)).symm⟩
      · exact ⟨(0, 1, 1, 0),
          (hzeq 1 1 0 0 (by linarith) (by linarith) (by linarith) (by linarith)).symm⟩
      · exact ⟨(0, 1, 1, 1), (hzeq (-1 / 5) (11 / 5) (-6 / 5) (6 / 5)
          (by linarith) (by linarith) (by linarith) (by linarith)).symm⟩
  · rcases hp3 with hz11 | hlin3
    · rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact ⟨(1, 0, 0, 0), (hzeq 0 0 0 0 (by linarith) (by linarith) hz10 hz11).symm⟩
      · exact ⟨(1, 0, 0, 1),
          (hzeq (6 / 37) (1 / 37) 0 0 (by linarith) (by linarith) hz10 hz11).symm⟩
      · exact ⟨(1, 0, 1, 0), (hzeq 1 1 0 0 (by linarith) (by linarith) hz10 hz11).symm⟩
      · exact ⟨(1, 0, 1, 1),
          (hzeq (-1 / 5) (11 / 5) 0 0 (by linarith) (by linarith) hz10 hz11).symm⟩
    · rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact ⟨(1, 1, 0, 0),
          (hzeq 0 0 0 2 (by linarith) (by linarith) hz10 (by linarith)).symm⟩
      · exact ⟨(1, 1, 0, 1), (hzeq (18 / 49) (3 / 49) 0 (62 / 49)
          (by linarith) (by linarith) hz10 (by linarith)).symm⟩
      · exact ⟨(1, 1, 1, 0),
          (hzeq 1 1 0 0 (by linarith) (by linarith) hz10 (by linarith)).symm⟩
      · exact ⟨(1, 1, 1, 1), (hzeq (1 / 7) (13 / 7) 0 (12 / 7)
          (by linarith) (by linarith) hz10 (by linarith)).symm⟩

/-- **Joint Intended-Domain Non-Vacuity on `example3_1GNEP`**: for the identity matrix `Θ = 1`
(which is positive definite) and `J = example3_5LabelTuple`, the initial KKT POP has singleton
feasible set `{flatStrategy example3_5Profile}`, finite zero locus, and for sufficiently large `k`
every moment minimizer `yk` achieves exact optimal value `f_{mom, k} = f_{min}`, rank-`1` flat
truncation, and unique extracted first-order moment vector `flatStrategy example3_5Profile`. -/
theorem example3_1_firstKKTPOP_eventually_rank_one :
    let P := example3_1GNEP.firstKKTPOP example3_5LabelTuple 1
    (1 : Matrix (AugStrategyIdx 2 (fun _ ↦ 2)) (AugStrategyIdx 2 (fun _ ↦ 2)) ℝ).PosDef ∧
    P.zeroLocus.Finite ∧
    P.feasibleSet = {flatStrategy example3_5Profile} ∧
    ∃ T₀ ≥ max P.minRelaxOrder 1, ∃ K ≥ T₀, ∀ k ≥ K,
      (∃ y, P.IsMomentMinimizer k y) ∧
      P.momentOptVal k = P.optVal ∧
      ∀ yk : BoundedDegreeIndex (StrategyIdx 2 (fun _ ↦ 2)) (2 * k) → ℝ,
        P.IsMomentMinimizer k yk →
        extractedFirstMomentVec k yk = flatStrategy example3_5Profile ∧
        (momentMatrix T₀ (truncatedRieszMap k yk)).rank = 1 ∧
        IsFlatMomentMatrix T₀ (max P.constraintHalfDeg 1) (truncatedRieszMap k yk) := by
  intro P
  have hfeas_eq : P.feasibleSet = {flatStrategy example3_5Profile} := by
    ext z
    rw [mem_feasibleSet_firstKKTPOP_iff, example3_5_kktSlice_eq_singleton,
      Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' := congrArg flatStrategy h
      simpa only [flatStrategy_unflatStrategy] using h'
    · intro h
      rw [h, unflatStrategy_flatStrategy]
  let zStar : StrategyIdx 2 (fun _ ↦ 2) → ℝ := flatStrategy example3_5Profile
  have hzStar_feas : zStar ∈ P.feasibleSet := by rw [hfeas_eq]; exact Set.mem_singleton zStar
  have hzStar_strict : ∀ z ∈ P.feasibleSet, z ≠ zStar →
      MvPolynomial.eval zStar P.obj < MvPolynomial.eval z P.obj := fun z hz hne ↦ by
    rw [hfeas_eq, Set.mem_singleton_iff] at hz
    exact absurd hz hne
  have hZ_fin : P.zeroLocus.Finite := example3_1_firstKKTPOP_zeroLocus_finite
  have hZ' : ({x | ∀ p ∈ P.eqPolys, MvPolynomial.eval x p = 0} :
      Set (StrategyIdx 2 (fun _ ↦ 2) → ℝ)).Finite := by
    simpa only [PolyOptProblem.zeroLocus_def] using hZ_fin
  obtain ⟨T₀, hT₀, K, hK, hmain⟩ :=
    exists_finiteVariety_moment_convergence P.eqPolys P.ineqPolys hZ' P.obj
  have hT₀_ge : max P.minRelaxOrder 1 ≤ T₀ := hT₀
  refine ⟨Matrix.PosDef.one, hZ_fin, hfeas_eq, T₀, hT₀_ge, K, hK, fun k hk ↦ ?_⟩
  have hk_d1 : P.minRelaxOrder ≤ k :=
    P.minRelaxOrder.le_refl.trans
      ((le_max_left P.minRelaxOrder 1).trans (hT₀_ge.trans (hK.trans hk)))
  have hkd0 : P.constraintHalfDeg ≤ k := P.constraintHalfDeg_le_minRelaxOrder.trans hk_d1
  have hzStar_min : P.IsMinimizer zStar := PolyOptProblem.isMinimizer_iff.mpr ⟨hzStar_feas,
    fun w hw ↦ by rw [hfeas_eq, Set.mem_singleton_iff] at hw; subst hw; exact le_rfl⟩
  have hzStar_opt : MvPolynomial.eval zStar P.obj = P.optVal := hzStar_min.eval_eq_optVal
  let yStar := monomialVec (2 * k) zStar
  have hyStar_feas : yStar ∈ P.momentFeasibleSet k :=
    monomialVec_mem_momentFeasibleSet hzStar_feas hkd0
  have hyStar_obj : truncatedRieszMap k yStar P.obj = MvPolynomial.eval zStar P.obj :=
    truncatedRieszMap_monomialVec_obj_eq_eval zStar hk_d1
  have hlow : ∀ y ∈ P.momentFeasibleSet k, P.optVal ≤ truncatedRieszMap k y P.obj := by
    intro y hy
    have hinf := ((hmain k hk).2 y hy).2.1
      ⟨zStar, PolyOptProblem.mem_feasibleSet_iff.mp hzStar_feas⟩
    simpa only [PolyOptProblem.optVal_def, PolyOptProblem.feasibleSet_def] using hinf
  have hyStar_min : P.IsMomentMinimizer k yStar := PolyOptProblem.isMomentMinimizer_iff.mpr
    ⟨hyStar_feas, fun y' hy' ↦ by rw [hyStar_obj, hzStar_opt]; exact hlow y' hy'⟩
  refine ⟨⟨yStar, hyStar_min⟩, by rw [← hyStar_min.eval_eq_momentOptVal, hyStar_obj, hzStar_opt],
    fun yk hyk ↦ ?_⟩
  have hL_le : truncatedRieszMap k yk P.obj ≤ MvPolynomial.eval zStar P.obj :=
    ((PolyOptProblem.isMomentMinimizer_iff.mp hyk).2 _ hyStar_feas).trans_eq hyStar_obj
  have hspec := (hmain k hk).2 yk
    (PolyOptProblem.mem_momentFeasibleSet_iff.mp (PolyOptProblem.isMomentMinimizer_iff.mp hyk).1)
  have hfeas_raw : zStar ∈ ({x | (∀ p ∈ P.eqPolys, MvPolynomial.eval x p = 0) ∧
      ∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval x q} :
      Set (StrategyIdx 2 (fun _ ↦ 2) → ℝ)) :=
    PolyOptProblem.mem_feasibleSet_iff.mp hzStar_feas
  have hzStar_strict' : ∀ z ∈ ({x | (∀ p ∈ P.eqPolys, MvPolynomial.eval x p = 0) ∧
      ∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval x q} :
      Set (StrategyIdx 2 (fun _ ↦ 2) → ℝ)),
      z ≠ zStar → MvPolynomial.eval zStar P.obj < MvPolynomial.eval z P.obj := by
    simpa only [← PolyOptProblem.feasibleSet_def] using hzStar_strict
  have huniq := hspec.2.2.2 zStar hfeas_raw hzStar_strict' hL_le
  have hk_pos : 1 ≤ k := (le_max_right P.minRelaxOrder 1).trans (hT₀_ge.trans (hK.trans hk))
  refine ⟨?_, huniq.2.2, hspec.2.2.1⟩
  ext idx
  rw [extractedFirstMomentVec_eq_truncatedRieszMap_X hk_pos]
  exact huniq.2.1 idx

end Papers.arxiv_2405_03926
