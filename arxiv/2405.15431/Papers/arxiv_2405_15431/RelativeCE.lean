module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Ş. İlker Birbil, Dick den
   Hertog, "Counterfactual Explanations for Linear Optimization", arXiv:2405.15431 (v1),
   https://arxiv.org/abs/2405.15431. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15431.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Relative Counterfactual Explanations: Compactness, Homogenization, and Convexity

Formalization of the geometry and convex reformulation of the relative counterfactual explanation
problem (`RCEP`) from Section 3.3 and the Appendix of `arXiv:2405.15431v1`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_15431.example_rcep_paramProj_eq`,
  `Papers.arxiv_2405_15431.not_convex_example_rcep_paramProj`,
  `Papers.arxiv_2405_15431.example_rcep_paramProj_erratum_witness`,
  `Papers.arxiv_2405_15431.example_rcepFeasible_paramProj_not_convex`:
  non-convexity of the `(c, A, b)`-projection of `RCEP` and erratum witness for the printed
  interval bound.
- `Papers.arxiv_2405_15431.isCompact_rcepFeasible`,
  `Papers.arxiv_2405_15431.isCompact_rcepParamProjection`,
  `Papers.arxiv_2405_15431.isCompact_rcepXProjection`:
  compactness of the `RCEP` feasible set and its projections under compact `H` and `D`.
- `Papers.arxiv_2405_15431.exists_isMinOn_rcep_of_nonempty`,
  `Papers.arxiv_2405_15431.rcep_optimal_or_infeasible`:
  existence of an optimal `RCEP` solution whenever the feasible set is nonempty.
- `Papers.arxiv_2405_15431.convex_closedPerspectiveCone`,
  `Papers.arxiv_2405_15431.rcepTransformedFeasible_of_rcepFeasible`,
  `Papers.arxiv_2405_15431.exists_rcepFeasible_of_rcepTransformedFeasible`,
  `Papers.arxiv_2405_15431.exists_rcepFeasible_iff_exists_rcepTransformedFeasible`,
  `Papers.arxiv_2405_15431.convex_rcepTransformedFeasible`:
  exact homogenization equivalence and convexity of the transformed feasible set `P`.
- `Papers.arxiv_2405_15431.convex_rcepXProjection`:
  convexity of the projection of the `RCEP` feasible region onto the `x`-variables.
- `Papers.arxiv_2405_15431.example_nonneg_required_rcep_x`,
  `Papers.arxiv_2405_15431.example_columnwise_required_rcep_x`,
  `Papers.arxiv_2405_15431.example_columnwise_required_rcepFeasible`:
  examples demonstrating the necessity of nonnegativity (`x ≥ 0`) and the columnwise parameter
  structure for convexity of the `x`-projection.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_15431

/-! ### Non-convexity of the `(c, A, b)`-projection -/

section NonConvexParamProjection

/-- Exact characterization of the two-parameter projection of the bilinear constraint system
`x = β`, `α x = 1`, `0 ≤ x ≤ 1`, `0 ≤ α ≤ 2`, `0 ≤ β ≤ 1`. -/
theorem example_rcep_paramProj_eq :
    {p : ℝ × ℝ | ∃ x : ℝ, x = p.2 ∧ p.1 * x = 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
        0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} =
      {p : ℝ × ℝ | p.2 = 1 / p.1 ∧ 1 ≤ p.1 ∧ p.1 ≤ 2} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨x, rfl, hmul, hx0, hx1, ha0, ha2, -, -⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      norm_num at hmul
    have ha_pos : 0 < a := lt_of_le_of_ne ha0 ha_ne.symm
    refine ⟨?_, ?_, ha2⟩
    · rw [eq_one_div_of_mul_eq_one_right hmul]
    · nlinarith
  · rintro ⟨hb, ha1, ha2⟩
    dsimp only at hb ha1 ha2
    have ha_pos : 0 < a := by linarith
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hb0 : 0 ≤ b := by
      rw [hb]
      positivity
    have hb1 : b ≤ 1 := by
      rw [hb, div_le_one ha_pos]
      exact ha1
    refine ⟨b, rfl, ?_, hb0, hb1, by linarith, ha2, hb0, hb1⟩
    dsimp only
    rw [hb]
    exact mul_one_div_cancel ha_ne

/-- The hyperbola arc `{(α, β) | β = 1 / α, 1 ≤ α ≤ 2}` is not convex. -/
theorem not_convex_example_rcep_paramProj :
    ¬ Convex ℝ {p : ℝ × ℝ | p.2 = 1 / p.1 ∧ 1 ≤ p.1 ∧ p.1 ≤ 2} := by
  intro hconv
  have hp1 : ((1 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | p.2 = 1 / p.1 ∧ 1 ≤ p.1 ∧ p.1 ≤ 2} := by
    norm_num
  have hp2 : ((2 : ℝ), (1 / 2 : ℝ)) ∈ {p : ℝ × ℝ | p.2 = 1 / p.1 ∧ 1 ≤ p.1 ∧ p.1 ≤ 2} := by
    norm_num
  have hmid := hconv hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rcases hmid with ⟨heq, -, -⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at heq
  norm_num at heq

/-- Erratum witness for the printed range `1/2 ≤ α ≤ 1` in the `(α, β)`-projection example:
`(1/2, 2)` satisfies `β = 1 / α` and `1/2 ≤ α ≤ 1` yet violates `β ≤ 1`, whereas `(2, 1/2)` lies
in the feasible projection yet violates `α ≤ 1`. -/
theorem example_rcep_paramProj_erratum_witness :
    let S := {p : ℝ × ℝ | ∃ x : ℝ, x = p.2 ∧ p.1 * x = 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
      0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
    let T := {p : ℝ × ℝ | p.2 = 1 / p.1 ∧ 1 / 2 ≤ p.1 ∧ p.1 ≤ 1}
    (((1 / 2 : ℝ), (2 : ℝ)) ∈ T ∧ ((1 / 2 : ℝ), (2 : ℝ)) ∉ S) ∧
      (((2 : ℝ), (1 / 2 : ℝ)) ∈ S ∧ ((2 : ℝ), (1 / 2 : ℝ)) ∉ T) := by
  dsimp only
  rw [example_rcep_paramProj_eq]
  norm_num

/-- Realization of the non-convex `(c, A, b)`-projection example directly on `rcepFeasible` over
`Fin 4 × Fin 1`: the projection of the `RCEP` feasible set onto the `(c, A, b)`-space is not
convex. -/
theorem example_rcepFeasible_paramProj_not_convex :
    ∃ (H : Set ((Fin 1 → ℝ) × Matrix (Fin 4) (Fin 1) ℝ × (Fin 4 → ℝ))) (D : Set (Fin 1 → ℝ))
      (cHat xHat : Fin 1 → ℝ) (α : ℝ),
      ¬ Convex ℝ {p : (Fin 1 → ℝ) × Matrix (Fin 4) (Fin 1) ℝ × (Fin 4 → ℝ) |
        ∃ x : Fin 1 → ℝ, rcepFeasible H D cHat xHat α p.1 p.2.1 p.2.2 x} := by
  let mkParam : ℝ × ℝ → (Fin 1 → ℝ) × Matrix (Fin 4) (Fin 1) ℝ × (Fin 4 → ℝ) :=
    fun p ↦ (fun _ ↦ 1, Matrix.of ![![p.1], ![-p.1], ![1], ![-1]], ![1, -1, p.2, -p.2])
  let H : Set ((Fin 1 → ℝ) × Matrix (Fin 4) (Fin 1) ℝ × (Fin 4 → ℝ)) :=
    {q | ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ q = mkParam p}
  let D : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let cHat : Fin 1 → ℝ := fun _ ↦ 1
  let xHat : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨H, D, cHat, xHat, 1, ?_⟩
  intro hconv
  have hp1 : mkParam (1, 1) ∈ {p | ∃ x, rcepFeasible H D cHat xHat 1 p.1 p.2.1 p.2.2 x} := by
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [rcepFeasible_iff]
    refine ⟨⟨(1, 1), by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩,
      ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rw [LinearProgramming.isIneqPrimalFeasible_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ by fin_cases j; norm_num⟩
      fin_cases i <;> simp [mkParam, Matrix.mulVec, dotProduct]
    · simp [mkParam, cHat, xHat, dotProduct]
  have hp2 : mkParam (2, 1 / 2) ∈
      {p | ∃ x, rcepFeasible H D cHat xHat 1 p.1 p.2.1 p.2.2 x} := by
    refine ⟨fun _ ↦ 1 / 2, ?_⟩
    rw [rcepFeasible_iff]
    refine ⟨⟨(2, 1 / 2), by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩,
      ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rw [LinearProgramming.isIneqPrimalFeasible_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ by fin_cases j; norm_num⟩
      fin_cases i <;> simp [mkParam, Matrix.mulVec, dotProduct]
    · simp [mkParam, cHat, xHat, dotProduct]
      norm_num
  have hmid := hconv hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rcases hmid with ⟨x, hx⟩
  rw [rcepFeasible_iff] at hx
  rcases hx with ⟨-, -, hxFeas, -⟩
  have h0 := hxFeas.le_mulVec 0
  have h1 := hxFeas.le_mulVec 1
  have h2 := hxFeas.le_mulVec 2
  have h3 := hxFeas.le_mulVec 3
  simp only [mkParam, Prod.smul_mk, Prod.mk_add_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 h3
  linarith

end NonConvexParamProjection

/-! ### Compactness and existence of optimal solutions -/

section CompactnessAndExistence

variable {m n : Type*} [Fintype n]

/-- Under compact mutable parameter space `H` and compact favored solution set `D`, the joint
feasible region `{(c, A, b, x) | rcepFeasible H D cHat xHat α c A b x}` of `RCEP` is compact. -/
theorem isCompact_rcepFeasible
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ}
    (hH : IsCompact H) (hD : IsCompact D) :
    IsCompact {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
      rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} := by
  let S_ineq : Set (((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ)) :=
    ⋂ i : m, {z | z.1.2.2 i ≤ (z.1.2.1 *ᵥ z.2) i}
  let S_nonneg : Set (((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ)) :=
    ⋂ j : n, {z | 0 ≤ z.2 j}
  let S_obj : Set (((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ)) :=
    {z | z.1.1 ⬝ᵥ z.2 ≤ α * (cHat ⬝ᵥ xHat)}
  have hEq :
      {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
        rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} =
        (H ×ˢ D) ∩ (S_ineq ∩ S_nonneg ∩ S_obj) := by
    ext ⟨⟨c, A, b⟩, x⟩
    simp only [Set.mem_ofPred_eq, rcepFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff,
      Set.mem_inter_iff, Set.mem_prod, S_ineq, S_nonneg, S_obj, Set.mem_iInter]
    tauto
  rw [hEq]
  have hClosed_ineq : IsClosed S_ineq := by
    refine isClosed_iInter fun i ↦ isClosed_le ?_ ?_
    · exact (continuous_apply i).comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))
    · have hmul : Continuous
          (fun z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) ↦
            ∑ j : n, z.1.2.1 i j * z.2 j) := by
        refine continuous_finsetSum Finset.univ fun j _ ↦ Continuous.mul ?_ ?_
        · exact (continuous_apply j).comp ((continuous_apply i).comp
            (continuous_fst.comp (continuous_snd.comp continuous_fst)))
        · exact (continuous_apply j).comp continuous_snd
      simpa [Matrix.mulVec, dotProduct] using hmul
  have hClosed_nonneg : IsClosed S_nonneg := by
    refine isClosed_iInter fun j ↦ isClosed_le continuous_const ?_
    exact (continuous_apply j).comp continuous_snd
  have hClosed_obj : IsClosed S_obj := by
    refine isClosed_le ?_ continuous_const
    have hdot : Continuous
        (fun z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) ↦
          ∑ j : n, z.1.1 j * z.2 j) := by
      refine continuous_finsetSum Finset.univ fun j _ ↦ Continuous.mul ?_ ?_
      · exact (continuous_apply j).comp (continuous_fst.comp continuous_fst)
      · exact (continuous_apply j).comp continuous_snd
    simpa [dotProduct] using hdot
  exact (hH.prod hD).inter_right ((hClosed_ineq.inter hClosed_nonneg).inter hClosed_obj)

/-- Under compact `H` and `D`, the projection of the `RCEP` feasible region onto the
`(c, A, b)`-space is compact. -/
theorem isCompact_rcepParamProjection
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ}
    (hH : IsCompact H) (hD : IsCompact D) :
    IsCompact {p : (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
      ∃ x : n → ℝ, rcepFeasible H D cHat xHat α p.1 p.2.1 p.2.2 x} := by
  have hEq :
      {p : (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
        ∃ x : n → ℝ, rcepFeasible H D cHat xHat α p.1 p.2.1 p.2.2 x} =
        Prod.fst '' {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
          rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
  rw [hEq]
  exact (isCompact_rcepFeasible hH hD).image continuous_fst

/-- Under compact `H` and `D`, the projection of the `RCEP` feasible region onto the `x`-space is
compact. -/
theorem isCompact_rcepXProjection
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ}
    (hH : IsCompact H) (hD : IsCompact D) :
    IsCompact {x : n → ℝ |
      ∃ c A b, rcepFeasible H D cHat xHat α c A b x} := by
  have hEq :
      {x : n → ℝ | ∃ c A b, rcepFeasible H D cHat xHat α c A b x} =
        Prod.snd '' {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
          rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_eq_right]
  rw [hEq]
  exact (isCompact_rcepFeasible hH hD).image continuous_snd

/-- If `H` and `D` are compact, `δ · pHat` is continuous on `H`, and the `RCEP` feasible region is
nonempty, then there exists a feasible point `(p*, x*)` minimizing `δ · pHat` over both the joint
`RCEP` feasible set and its `(c, A, b)`-projection. -/
theorem exists_isMinOn_rcep_of_nonempty
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ}
    {δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ}
    {pHat : (n → ℝ) × Matrix m n ℝ × (m → ℝ)}
    (hH : IsCompact H) (hD : IsCompact D)
    (hδ : ContinuousOn (fun p ↦ δ p pHat) H)
    (hne : {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
      rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2}.Nonempty) :
    ∃ (p : (n → ℝ) × Matrix m n ℝ × (m → ℝ)) (x : n → ℝ),
      rcepFeasible H D cHat xHat α p.1 p.2.1 p.2.2 x ∧
      IsMinOn (fun z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) ↦ δ z.1 pHat)
        {z | rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} (p, x) ∧
      IsMinOn (fun q ↦ δ q pHat)
        {q | ∃ y, rcepFeasible H D cHat xHat α q.1 q.2.1 q.2.2 y} p := by
  let S : Set (((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ)) :=
    {z | rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2}
  have hcomp : IsCompact S := isCompact_rcepFeasible hH hD
  have hcont : ContinuousOn (fun z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) ↦ δ z.1 pHat)
      S :=
    hδ.comp continuous_fst.continuousOn (fun z hz ↦ (rcepFeasible_iff.mp hz).1)
  obtain ⟨⟨p, x⟩, hpxS, hmin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨p, x, hpxS, hmin, ?_⟩
  rintro q ⟨y, hqy⟩
  exact hmin (show (q, y) ∈ S from hqy)

/-- Under compact `H` and `D` and continuous `δ · pHat` on `H`, `RCEP` is either infeasible or
attains a global minimum. -/
theorem rcep_optimal_or_infeasible
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ}
    {δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ}
    {pHat : (n → ℝ) × Matrix m n ℝ × (m → ℝ)}
    (hH : IsCompact H) (hD : IsCompact D)
    (hδ : ContinuousOn (fun p ↦ δ p pHat) H) :
    {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
      rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} = ∅ ∨
    ∃ (p : (n → ℝ) × Matrix m n ℝ × (m → ℝ)) (x : n → ℝ),
      rcepFeasible H D cHat xHat α p.1 p.2.1 p.2.2 x ∧
      IsMinOn (fun z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) ↦ δ z.1 pHat)
        {z | rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} (p, x) ∧
      IsMinOn (fun q ↦ δ q pHat)
        {q | ∃ y, rcepFeasible H D cHat xHat α q.1 q.2.1 q.2.2 y} p := by
  rcases Set.eq_empty_or_nonempty
      {z : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) × (n → ℝ) |
        rcepFeasible H D cHat xHat α z.1.1 z.1.2.1 z.1.2.2 z.2} with hempty | hne
  · exact Or.inl hempty
  · exact Or.inr (exists_isMinOn_rcep_of_nonempty hH hD hδ hne)

end CompactnessAndExistence

/-! ### Homogenization and convexity of the transformed feasible region -/

section HomogenizationAndConvexity

/-- The closed perspective cone `{(u, t) ∈ E × ℝ | 0 ≤ t ∧ ∃ h ∈ S, u = t • h}` over a convex set
`S` in a real vector space is convex. -/
theorem convex_closedPerspectiveCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {p : E × ℝ | 0 ≤ p.2 ∧ ∃ h ∈ S, p.1 = p.2 • h} := by
  rintro ⟨u₁, t₁⟩ ⟨ht₁, h₁, hh₁, hu₁⟩ ⟨u₂, t₂⟩ ⟨ht₂, h₂, hh₂, hu₂⟩ a b ha hb hab
  dsimp only at ht₁ hu₁ ht₂ hu₂
  have ht : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
  refine ⟨ht, ?_⟩
  rcases ht.eq_or_lt with hzero | hpos
  · have h1 : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    have h2 : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    refine ⟨h₁, hh₁, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [hu₁, hu₂, smul_smul, smul_smul, h1, h2, zero_smul, zero_smul, zero_add, add_zero,
      zero_smul]
  · let t : ℝ := a * t₁ + b * t₂
    have ht_ne : t ≠ 0 := ne_of_gt hpos
    have hμ₁ : 0 ≤ (a * t₁) / t := div_nonneg (mul_nonneg ha ht₁) (le_of_lt hpos)
    have hμ₂ : 0 ≤ (b * t₂) / t := div_nonneg (mul_nonneg hb ht₂) (le_of_lt hpos)
    have hμsum : (a * t₁) / t + (b * t₂) / t = 1 := by
      rw [← add_div, div_self ht_ne]
    refine ⟨((a * t₁) / t) • h₁ + ((b * t₂) / t) • h₂,
      hS hh₁ hh₂ hμ₁ hμ₂ hμsum, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_add, smul_smul]
    rw [hu₁, hu₂, smul_smul, smul_smul]
    change (a * t₁) • h₁ + (b * t₂) • h₂ =
      (t * (a * t₁ / t)) • h₁ + (t * (b * t₂ / t)) • h₂
    rw [mul_div_cancel₀ _ ht_ne, mul_div_cancel₀ _ ht_ne]

variable {m n : Type*} [Fintype n]

/-- Forward direction of the homogenization equivalence: every `RCEP`-feasible tuple
`(c, A, b, x)` maps via `w_j = c_j x_j`, `U_{ij} = A_{ij} x_j` to a point in the transformed
feasible set `P`. -/
theorem rcepTransformedFeasible_of_rcepFeasible
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hH : ColumnwiseParamSpace H H_col H_rhs)
    (hf : rcepFeasible H D cHat xHat α c A b x) :
    rcepTransformedFeasible H_col H_rhs D cHat xHat α x
      (fun j ↦ c j * x j) (Matrix.of fun i j ↦ A i j * x j) b := by
  rw [rcepFeasible_iff] at hf
  rcases hf with ⟨hpH, hxD, hxFeas, hobj⟩
  have hcol := ((columnwiseParamSpace_iff.mp hH) c A b).mp hpH
  rw [rcepTransformedFeasible_iff]
  refine ⟨?_, ?_, hxD, ?_, hcol.2, hxFeas.nonneg⟩
  · simpa [dotProduct] using hobj
  · intro i
    simpa [Matrix.mulVec, dotProduct] using hxFeas.le_mulVec i
  · intro j
    refine ⟨(c j, fun i ↦ A i j), hcol.1 j, ?_⟩
    ext
    · simp [mul_comm]
    · simp [mul_comm]

/-- Backward direction of the homogenization equivalence: every point `(x, w, U, b)` in the
transformed feasible set `P` lifts to an `RCEP`-feasible tuple `(c, A, b, x)` by setting
`(c_j, A_j) = x_j⁻¹ • (w_j, U_j)` when `x_j > 0` and `(cHat_j, AHat_j)` when `x_j = 0`. -/
theorem exists_rcepFeasible_of_rcepTransformedFeasible
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {bHat : m → ℝ} {α : ℝ}
    {x w : n → ℝ} {U : Matrix m n ℝ} {b : m → ℝ}
    (hH : ColumnwiseParamSpace H H_col H_rhs)
    (hpHat : (cHat, AHat, bHat) ∈ H)
    (ht : rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b) :
    ∃ (c : n → ℝ) (A : Matrix m n ℝ), rcepFeasible H D cHat xHat α c A b x := by
  classical
  rw [rcepTransformedFeasible_iff] at ht
  rcases ht with ⟨hwObj, hUineq, hxD, hcone, hbRhs, hxNonneg⟩
  have hpHatCol := ((columnwiseParamSpace_iff.mp hH) cHat AHat bHat).mp hpHat
  let c : n → ℝ := fun j ↦ if x j = 0 then cHat j else w j / x j
  let A : Matrix m n ℝ := Matrix.of fun i j ↦ if x j = 0 then AHat i j else U i j / x j
  have hcx : ∀ j : n, c j * x j = w j := by
    intro j
    rcases hcone j with ⟨h, -, hEq⟩
    by_cases hxj : x j = 0
    · have hwj : w j = 0 := by
        have h1 := congrArg Prod.fst hEq
        simpa [hxj] using h1
      simp [c, hxj, hwj]
    · simp [c, hxj, div_mul_cancel₀ _ hxj]
  have hAx : ∀ i j, A i j * x j = U i j := by
    intro i j
    rcases hcone j with ⟨h, -, hEq⟩
    by_cases hxj : x j = 0
    · have hUij : U i j = 0 := by
        have h2 := congrFun (congrArg Prod.snd hEq) i
        simpa [hxj] using h2
      simp [A, hxj, hUij]
    · simp [A, hxj, div_mul_cancel₀ _ hxj]
  refine ⟨c, A, ?_⟩
  rw [rcepFeasible_iff]
  refine ⟨?_, hxD, ?_, ?_⟩
  · refine ((columnwiseParamSpace_iff.mp hH) c A b).mpr ⟨fun j ↦ ?_, hbRhs⟩
    by_cases hxj : x j = 0
    · simpa [c, A, hxj] using hpHatCol.1 j
    · rcases hcone j with ⟨⟨h1, h2⟩, hh, hEq⟩
      have hwj : w j / x j = h1 := by
        have hf := congrArg Prod.fst hEq
        simp only [Prod.smul_mk, smul_eq_mul] at hf
        rw [hf, mul_div_cancel_left₀ _ hxj]
      have hUj : ∀ i : m, U i j / x j = h2 i := by
        intro i
        have hs := congrFun (congrArg Prod.snd hEq) i
        simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul] at hs
        rw [hs, mul_div_cancel_left₀ _ hxj]
      have hpair : (c j, fun i ↦ A i j) = (h1, h2) := by
        ext i
        · simp [c, hxj, hwj]
        · simp [A, hxj, hUj i]
      rw [hpair]
      exact hh
  · rw [LinearProgramming.isIneqPrimalFeasible_iff]
    refine ⟨fun i ↦ ?_, hxNonneg⟩
    simpa [Matrix.mulVec, dotProduct, hAx] using hUineq i
  · simpa [dotProduct, hcx] using hwObj

/-- Equivalence of the `x`-projections of the bilinear `RCEP` feasible set and its homogenized
reformulation `P` under a columnwise parameter space containing `(cHat, AHat, bHat)`. -/
theorem exists_rcepFeasible_iff_exists_rcepTransformedFeasible
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {bHat : m → ℝ} {α : ℝ} {x : n → ℝ}
    (hH : ColumnwiseParamSpace H H_col H_rhs)
    (hpHat : (cHat, AHat, bHat) ∈ H) :
    (∃ c A b, rcepFeasible H D cHat xHat α c A b x) ↔
      (∃ w U b, rcepTransformedFeasible H_col H_rhs D cHat xHat α x w U b) := by
  constructor
  · rintro ⟨c, A, b, hf⟩
    exact ⟨fun j ↦ c j * x j, Matrix.of fun i j ↦ A i j * x j, b,
      rcepTransformedFeasible_of_rcepFeasible hH hf⟩
  · rintro ⟨w, U, b, ht⟩
    obtain ⟨c, A, hf⟩ := exists_rcepFeasible_of_rcepTransformedFeasible hH hpHat ht
    exact ⟨c, A, b, hf⟩

/-- When each column parameter set `H_col j`, the right-hand side set `H_rhs`, and the favored
solution space `D` are convex, the homogenized feasible set `P` is convex. -/
theorem convex_rcepTransformedFeasible
    {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {α : ℝ}
    (hH_col : ∀ j : n, Convex ℝ (H_col j))
    (hH_rhs : Convex ℝ H_rhs)
    (hD : Convex ℝ D) :
    Convex ℝ {z : (n → ℝ) × (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
      rcepTransformedFeasible H_col H_rhs D cHat xHat α z.1 z.2.1 z.2.2.1 z.2.2.2} := by
  rintro ⟨x₁, w₁, U₁, b₁⟩ hz₁ ⟨x₂, w₂, U₂, b₂⟩ hz₂ t₁ t₂ ht₁ ht₂ hsum
  rw [Set.mem_ofPred_eq, rcepTransformedFeasible_iff] at hz₁ hz₂ ⊢
  dsimp only at hz₁ hz₂
  rcases hz₁ with ⟨hw₁, hU₁, hx₁D, hcone₁, hb₁, hx₁Nonneg⟩
  rcases hz₂ with ⟨hw₂, hU₂, hx₂D, hcone₂, hb₂, hx₂Nonneg⟩
  refine ⟨?_, ?_, hD hx₁D hx₂D ht₁ ht₂ hsum, ?_, hH_rhs hb₁ hb₂ ht₁ ht₂ hsum, ?_⟩
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hw₁ ht₁
    have h2 := mul_le_mul_of_nonneg_left hw₂ ht₂
    calc
      t₁ * ∑ j : n, w₁ j + t₂ * ∑ j : n, w₂ j
          ≤ t₁ * (α * (cHat ⬝ᵥ xHat)) + t₂ * (α * (cHat ⬝ᵥ xHat)) := add_le_add h1 h2
      _ = (t₁ + t₂) * (α * (cHat ⬝ᵥ xHat)) := by ring
      _ = α * (cHat ⬝ᵥ xHat) := by rw [hsum, one_mul]
  · intro i
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hU₁ i) ht₁
    have h2 := mul_le_mul_of_nonneg_left (hU₂ i) ht₂
    linarith
  · intro j
    have hconvCone := convex_closedPerspectiveCone (hH_col j)
    have hp₁ : ((w₁ j, fun i ↦ U₁ i j), x₁ j) ∈
        {p : (ℝ × (m → ℝ)) × ℝ | 0 ≤ p.2 ∧ ∃ h ∈ H_col j, p.1 = p.2 • h} :=
      ⟨hx₁Nonneg j, hcone₁ j⟩
    have hp₂ : ((w₂ j, fun i ↦ U₂ i j), x₂ j) ∈
        {p : (ℝ × (m → ℝ)) × ℝ | 0 ≤ p.2 ∧ ∃ h ∈ H_col j, p.1 = p.2 • h} :=
      ⟨hx₂Nonneg j, hcone₂ j⟩
    rcases (hconvCone hp₁ hp₂ ht₁ ht₂ hsum).2 with ⟨h, hh, hEq⟩
    refine ⟨h, hh, ?_⟩
    ext i
    · have hf := congrArg Prod.fst hEq
      simpa [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hf
    · have hs := congrFun (congrArg Prod.snd hEq) i
      simpa [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul] using hs
  · intro j
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ht₁ (hx₁Nonneg j)) (mul_nonneg ht₂ (hx₂Nonneg j))

/-- Under a columnwise convex mutable parameter space `H` containing `(cHat, AHat, bHat)` and a
convex favored solution space `D`, the projection of the `RCEP` feasible region onto the
`x`-variables is convex. -/
theorem convex_rcepXProjection
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))}
    {H_col : n → Set (ℝ × (m → ℝ))} {H_rhs : Set (m → ℝ)} {D : Set (n → ℝ)}
    {cHat xHat : n → ℝ} {AHat : Matrix m n ℝ} {bHat : m → ℝ} {α : ℝ}
    (hH : ColumnwiseParamSpace H H_col H_rhs)
    (hpHat : (cHat, AHat, bHat) ∈ H)
    (hH_col : ∀ j : n, Convex ℝ (H_col j))
    (hH_rhs : Convex ℝ H_rhs)
    (hD : Convex ℝ D) :
    Convex ℝ {x : n → ℝ | ∃ c A b, rcepFeasible H D cHat xHat α c A b x} := by
  have hEq :
      {x : n → ℝ | ∃ c A b, rcepFeasible H D cHat xHat α c A b x} =
        LinearMap.fst ℝ (n → ℝ) ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) ''
          {z : (n → ℝ) × (n → ℝ) × Matrix m n ℝ × (m → ℝ) |
            rcepTransformedFeasible H_col H_rhs D cHat xHat α z.1 z.2.1 z.2.2.1 z.2.2.2} := by
    ext x
    rw [Set.mem_ofPred_eq, exists_rcepFeasible_iff_exists_rcepTransformedFeasible hH hpHat]
    simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.fst_apply, Prod.exists,
      exists_and_right, exists_eq_right]
  rw [hEq]
  exact (convex_rcepTransformedFeasible hH_col hH_rhs hD).linear_image _

end HomogenizationAndConvexity

/-! ### Necessity of nonnegativity and columnwise structure -/

section NecessityExamples

/-- Without the nonnegativity constraint `x ≥ 0`, the projection onto the `x`-space of the
bilinear constraint `α x = 1` with `-1 ≤ x ≤ 1` and `-1 ≤ α ≤ 1` equals `{-1, 1}`, which is not
convex. -/
theorem example_nonneg_required_rcep_x :
    {x : ℝ | ∃ α : ℝ, α * x = 1 ∧ -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ α ∧ α ≤ 1} = {-1, 1} ∧
      ¬ Convex ℝ ({-1, 1} : Set ℝ) := by
  constructor
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, hmul, hx1, hx2, ha1, ha2⟩
      have hsq : x ^ 2 = 1 := by
        have ha_sq : a ^ 2 ≤ 1 := by nlinarith
        have hx_sq : x ^ 2 ≤ 1 := by nlinarith
        have hmul_sq : a ^ 2 * x ^ 2 = 1 := by
          calc
            a ^ 2 * x ^ 2 = (a * x) ^ 2 := by ring
            _ = 1 := by rw [hmul]; norm_num
        nlinarith [sq_nonneg x]
      have hfac : (x + 1) * (x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact ⟨-1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro hconv
    have hmid := hconv (Set.mem_insert (-1 : ℝ) _) (Set.mem_insert_of_mem _ rfl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
    norm_num at hmid

/-- Without the columnwise parameter assumption on `H`, the projection onto the `x`-space of
`α (x₁ - x₂) = 1` with `0 ≤ x₁, x₂ ≤ 1` and `-1 ≤ α ≤ 1` equals `{(1, 0), (0, 1)}`, which is not
convex. -/
theorem example_columnwise_required_rcep_x :
    {x : Fin 2 → ℝ | ∃ α : ℝ, α * (x 0 - x 1) = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧
        0 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ α ∧ α ≤ 1} = {![1, 0], ![0, 1]} ∧
      ¬ Convex ℝ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) := by
  constructor
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, hmul, hx00, hx01, hx10, hx11, ha1, ha2⟩
      have hd_sq : (x 0 - x 1) ^ 2 = 1 := by
        have ha_sq : a ^ 2 ≤ 1 := by nlinarith
        have hd_le : (x 0 - x 1) ^ 2 ≤ 1 := by nlinarith
        have hmul_sq : a ^ 2 * (x 0 - x 1) ^ 2 = 1 := by
          calc
            a ^ 2 * (x 0 - x 1) ^ 2 = (a * (x 0 - x 1)) ^ 2 := by ring
            _ = 1 := by rw [hmul]; norm_num
        nlinarith [sq_nonneg (x 0 - x 1)]
      have hfac : (x 0 - x 1 - 1) * (x 0 - x 1 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left
        ext j
        fin_cases j <;> simp <;> linarith
      · right
        ext j
        fin_cases j <;> simp <;> linarith
    · rintro (rfl | rfl)
      · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num⟩
      · exact ⟨-1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num⟩
  · intro hconv
    have hmid := hconv (Set.mem_insert (![(1 : ℝ), 0]) _) (Set.mem_insert_of_mem _ rfl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rcases hmid with h1 | h2
    · have h0 := congrFun h1 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero] at h0
      norm_num at h0
    · have h0 := congrFun h2 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero] at h0
      norm_num at h0

/-- Realization of the non-columnwise necessity example directly on `rcepFeasible` over
`Fin 2 × Fin 2`: a compact convex non-columnwise `H` and compact convex `D` yield a non-convex
`x`-projection `{![1, 0], ![0, 1]}`. -/
theorem example_columnwise_required_rcepFeasible :
    ∃ (H : Set ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ))) (D : Set (Fin 2 → ℝ))
      (cHat xHat : Fin 2 → ℝ) (α : ℝ),
      {x : Fin 2 → ℝ | ∃ c A b, rcepFeasible H D cHat xHat α c A b x} =
        {![1, 0], ![0, 1]} ∧
      ¬ Convex ℝ {x : Fin 2 → ℝ | ∃ c A b, rcepFeasible H D cHat xHat α c A b x} := by
  let A_of : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a ↦ Matrix.of ![![a, -a], ![-a, a]]
  let H : Set ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ)) :=
    {p | ∃ a : ℝ, -1 ≤ a ∧ a ≤ 1 ∧ p = (0, A_of a, ![1, -1])}
  let D : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  refine ⟨H, D, 0, 0, 1, ?_⟩
  have hEq :
      {x : Fin 2 → ℝ | ∃ c A b, rcepFeasible H D 0 0 1 c A b x} =
        {x : Fin 2 → ℝ | ∃ a : ℝ, a * (x 0 - x 1) = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧
          0 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ a ∧ a ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, rcepFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
    constructor
    · rintro ⟨c, A, b, ⟨a, ha1, ha2, hp⟩, ⟨hx00, hx01, hx10, hx11⟩, ⟨hAx, -⟩, -⟩
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      have h0 := hAx 0
      have h1 := hAx 1
      simp only [A_of, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨a, by linarith, hx00, hx01, hx10, hx11, ha1, ha2⟩
    · rintro ⟨a, hmul, hx00, hx01, hx10, hx11, ha1, ha2⟩
      refine ⟨0, A_of a, ![1, -1], ⟨a, ha1, ha2, rfl⟩, ⟨hx00, hx01, hx10, hx11⟩, ⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i <;>
          simp [A_of, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
          linarith
      · intro j
        fin_cases j <;> assumption
      · simp
  rw [hEq, example_columnwise_required_rcep_x.1]
  exact ⟨rfl, example_columnwise_required_rcep_x.2⟩

end NecessityExamples

end Papers.arxiv_2405_15431
