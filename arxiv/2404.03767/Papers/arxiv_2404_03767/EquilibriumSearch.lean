module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Forrest Laine, "Mathematical Program
   Networks", arXiv:2404.03767, https://arxiv.org/abs/2404.03767. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2404_03767.Formulation

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Tactic.Linarith

/-!
# Mathematical Program Networks: LMCPs, Unconnected QP Nash Equilibria, and Equilibrium Search

Formalizes Linear Mixed Complementarity Problems (`LMCP`), Algorithm 4, topological depth
mappings, and Algorithm 5 from Section 5 (`comp.tex`) of Forrest Laine, *Mathematical Program
Networks* (`arXiv:2404.03767v2`), under standard Lean axioms.

## Main declarations
- `LMCP`, `LMCP.IsSolution`, `QuadraticProgram.mem_subvectorSolGraph_iff_kkt`, `unconnectedQPN`,
  `isAcyclic_unconnectedQPN`, `nashDecisionUnion`, `NashLMCPIdx`, `nashQPLMCP`,
  `nashQPLMCPLiteralZeroUpper`, `reconstructFromNashLMCP`,
  `nashQPLMCP_isSolution_iff_isEquilibrium`, `exists_counterexample_nashQPLMCP_literalZeroUpper`.
- `MPN.IsTopologicalDepthMap`, `MPN.exists_isTopologicalDepthMap_iff_isAcyclic`,
  `MPN.exists_nonunique_isTopologicalDepthMap`, `MPN.isEquilibrium_of_layerAgreement`,
  `MPN.mem_solutionGraph_of_reachable_of_mem_piece`,
  `MPN.exists_counterexample_layerCheck_privateDecisionIndices`.

## Source correspondence
- `comp.tex:7-16`: `LMCP`, `LMCP.IsSolution`.
- `comp.tex:154-243`: `unconnectedQPN`, `nashQPLMCP`,
  `reconstructFromNashLMCP`, `nashQPLMCP_isSolution_iff_isEquilibrium`.
- `comp.tex:246-304`:
  `MPN.IsTopologicalDepthMap`, `MPN.exists_isTopologicalDepthMap_iff_isAcyclic`,
  `MPN.exists_nonunique_isTopologicalDepthMap`, `MPN.isEquilibrium_of_layerAgreement`,
  `MPN.mem_solutionGraph_of_reachable_of_mem_piece`.

## Formalization Notes
1. In Algorithm 4 (`comp.tex:214`), `u_3` is written `0_m` instead of `+∞_m` (and `comp.tex:192`
   writes `A^i_{J^i, J}` where `A^i_{·, J^i}` matches `-Ãᵀ`), forcing `λ = 0` and dropping
   feasibility (`exists_counterexample_nashQPLMCP_literalZeroUpper`); `u_3 = +∞_m` (`nashQPLMCP`)
   restores exact KKT equivalence.
2. In Algorithm 5 (`comp.tex:263, 268`), piece-wise optimality uses private indices `J^i` instead
   of descendant indices `I^i` (`MPN.exists_counterexample_layerCheck_privateDecisionIndices`);
   testing `I^i` yields soundness (`MPN.isEquilibrium_of_layerAgreement`).
-/

public section
namespace Papers.arxiv_2404_03767
open Filter Relation Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Linear Mixed Complementarity Problems -/

/-- A Linear Mixed Complementarity Problem (LMCP) indexed by `ι` with square matrix `M`, affine
offset `q`, and extended-real variable bounds `l, u : ι → EReal`. -/
@[ext] structure LMCP (ι : Type*) where
  /-- Square linear-map matrix `M ∈ ℝ^{ι × ι}`. -/ M : Matrix ι ι ℝ
  /-- Affine vector offset `q ∈ ℝ^ι`. -/ q : ι → ℝ
  /-- Componentwise lower bounds `l : ι → EReal` (allowing `-∞ = ⊥`). -/ l : ι → EReal
  /-- Componentwise upper bounds `u : ι → EReal` (allowing `+∞ = ⊤`). -/ u : ι → EReal

namespace LMCP
/-- A vector `z : ι → ℝ` solves `L` if `M z + q = w₁ - w₂` for `w₁, w₂ ≥ 0` complementary to
`z - l ≥ 0` and `u - z ≥ 0`. -/
def IsSolution {ι : Type*} [Fintype ι] (L : LMCP ι) (z : ι → ℝ) : Prop :=
  ∃ w₁ w₂ : ι → ℝ, L.M.mulVec z + L.q = w₁ - w₂ ∧
    (∀ r, L.l r ≤ (z r : EReal) ∧ 0 ≤ w₁ r ∧ (L.l r < (z r : EReal) → w₁ r = 0)) ∧
    ∀ r, (z r : EReal) ≤ L.u r ∧ 0 ≤ w₂ r ∧ ((z r : EReal) < L.u r → w₂ r = 0)
theorem isSolution_def {ι : Type*} [Fintype ι] (L : LMCP ι) (z : ι → ℝ) :
    L.IsSolution z = (∃ w₁ w₂ : ι → ℝ, L.M.mulVec z + L.q = w₁ - w₂ ∧
      (∀ r, L.l r ≤ (z r : EReal) ∧ 0 ≤ w₁ r ∧ (L.l r < (z r : EReal) → w₁ r = 0)) ∧
      ∀ r, (z r : EReal) ≤ L.u r ∧ 0 ≤ w₂ r ∧ ((z r : EReal) < L.u r → w₂ r = 0)) := by rfl
@[simp, grind =] theorem isSolution_iff {ι : Type*} [Fintype ι] {L : LMCP ι} {z : ι → ℝ} :
    L.IsSolution z ↔ ∃ w₁ w₂ : ι → ℝ, L.M.mulVec z + L.q = w₁ - w₂ ∧
      (∀ r, L.l r ≤ (z r : EReal) ∧ 0 ≤ w₁ r ∧ (L.l r < (z r : EReal) → w₁ r = 0)) ∧
      ∀ r, (z r : EReal) ≤ L.u r ∧ 0 ≤ w₂ r ∧ ((z r : EReal) < L.u r → w₂ r = 0) := by rfl
/-- At a free coordinate (`l r = ⊥` and `u r = ⊤`), `(M z + q) r = 0`. -/
theorem IsSolution.eval_eq_zero_of_free {ι : Type*} [Fintype ι] {L : LMCP ι} {z : ι → ℝ}
    (hz : L.IsSolution z) {r : ι} (hl : L.l r = ⊥) (hu : L.u r = ⊤) :
    (L.M.mulVec z + L.q) r = 0 := by
  obtain ⟨w₁, w₂, heq, hw₁, hw₂⟩ := hz; have hr := congr_fun heq r; simp only [Pi.sub_apply] at hr
  linarith [(hw₁ r).2.2 (hl ▸ EReal.bot_lt_coe (z r)), (hw₂ r).2.2 (hu ▸ EReal.coe_lt_top (z r))]
/-- At a nonnegative complementary coordinate (`l r = 0` and `u r = ⊤`), `0 ≤ z r`,
`0 ≤ (M z + q) r`, and `z r * (M z + q) r = 0`. -/
theorem IsSolution.nonneg_and_compl_of_lower_zero_upper_top {ι : Type*} [Fintype ι]
    {L : LMCP ι} {z : ι → ℝ} (hz : L.IsSolution z) {r : ι} (hl : L.l r = 0) (hu : L.u r = ⊤) :
    0 ≤ z r ∧ 0 ≤ (L.M.mulVec z + L.q) r ∧ z r * (L.M.mulVec z + L.q) r = 0 := by
  obtain ⟨w₁, w₂, heq, hw₁, hw₂⟩ := hz; have hzr : 0 ≤ z r := EReal.coe_nonneg.mp (hl ▸ (hw₁ r).1)
  have hr : (L.M.mulVec z + L.q) r = w₁ r := by
    have h := congr_fun heq r; simp only [Pi.sub_apply] at h
    linarith [(hw₂ r).2.2 (hu ▸ EReal.coe_lt_top (z r))]
  rcases eq_or_lt_of_le hzr with hx0 | hx_pos; · exact ⟨hzr, hr ▸ (hw₁ r).2.1, by simp [← hx0]⟩
  exact ⟨hzr, hr ▸ (hw₁ r).2.1, by simp [hr, (hw₁ r).2.2 (hl ▸ EReal.coe_pos.mpr hx_pos)]⟩
/-- At a zero-pinned degenerate coordinate (`l r = 0` and `u r = 0`), `z r = 0`. -/
theorem IsSolution.eq_zero_of_lower_zero_upper_zero {ι : Type*} [Fintype ι] {L : LMCP ι}
    {z : ι → ℝ} (hz : L.IsSolution z) {r : ι} (hl : L.l r = 0) (hu : L.u r = 0) : z r = 0 := by
  obtain ⟨_, _, _, hw₁, hw₂⟩ := hz
  linarith [EReal.coe_nonneg.mp (hl ▸ (hw₁ r).1), EReal.coe_le_coe_iff.mp (hu ▸ (hw₂ r).1)]
end LMCP

/-! ### 2. Subvector KKT Conditions and Unconnected QP Nash Equilibria -/

private lemma convexOn_comp_recombineByIndices {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (I : Finset (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun x ↦ f (recombineByIndices I x xStar)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hc : recombineByIndices I (a • u + b • v) xStar =
      a • recombineByIndices I u xStar + b • recombineByIndices I v xStar := by
    ext k; by_cases hk : k ∈ I <;> simp [hk, ← add_mul, hab]
  dsimp only; rw [hc]; exact hf.2 (mem_univ _) (mem_univ _) ha hb hab
private lemma sum_eq_sum_of_out {n : ℕ} {J : Finset (Fin n)} {d : Fin n → ℝ}
    (hd : ∀ k ∉ J, d k = 0) (c : Fin n → ℝ) : (∑ k : Fin n, c k * d k) = ∑ j ∈ J, c j * d j :=
  (Finset.sum_subset (Finset.subset_univ J) fun k _ hk ↦ by simp [hd k hk]).symm

namespace QuadraticProgram
private lemma toEuclideanLin_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Matrix.toEuclideanLin Q x j = Q.mulVec x.ofLp j := rfl
private lemma symm_inner_toEuclideanLin {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Q x, y⟫ = ⟪x, Matrix.toEuclideanLin Q y⟫ := by
  change ⟪WithLp.toLp 2 (Q.mulVec x.ofLp), y⟫ = ⟪x, WithLp.toLp 2 (Q.mulVec y.ofLp)⟫
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hQ.apply i j]; ring
private lemma cost_add_eq {n m : ℕ} {P : QuadraticProgram n m} (hQ : P.Q.IsSymm)
    (x d : EuclideanSpace ℝ (Fin n)) : P.cost (x + d) = P.cost x +
      ⟪Matrix.toEuclideanLin P.Q x + P.q, d⟫ +
        (1 / 2 : ℝ) * ⟪d, Matrix.toEuclideanLin P.Q d⟫ := by
  have hsym := (symm_inner_toEuclideanLin hQ x d).symm
  have hd_comm := real_inner_comm (Matrix.toEuclideanLin P.Q x) d
  simp only [cost_apply, map_add, inner_add_left, inner_add_right]; linarith
private lemma convexOn_cost_of_nonneg {n m : ℕ} {P : QuadraticProgram n m} (hQ : P.Q.IsSymm)
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, Matrix.toEuclideanLin P.Q d⟫) :
    ConvexOn ℝ Set.univ P.cost := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  set z := a • u + b • v; set d := u - v
  have hu : u = z + b • d := by ext k; simp [z, d, hb_eq]; ring
  have hv : v = z + (-a) • d := by ext k; simp [z, d, hb_eq]; ring
  rw [smul_eq_mul, smul_eq_mul, hu, hv, cost_add_eq hQ z (b • d), cost_add_eq hQ z ((-a) • d)]
  simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  subst hb_eq; nlinarith [mul_nonneg (mul_nonneg ha hb) (hpsd d)]

/-- KKT characterization of `subvectorSolGraph` for a convex matrix-form `QuadraticProgram`. -/
theorem mem_subvectorSolGraph_iff_kkt {n m : ℕ} {P : QuadraticProgram n m} (hQ : P.Q.IsSymm)
    (hconv : ∀ xStar : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ Set.univ (fun x ↦ P.cost (recombineByIndices P.decisionIndices x xStar)))
    {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ subvectorSolGraph P.cost P.feasibleSet P.decisionIndices ↔
      xStar ∈ P.feasibleSet ∧ ∃ lam : Fin m → ℝ, (∀ r, 0 ≤ lam r) ∧
        (∀ r, lam r * (P.A.mulVec xStar.ofLp r + P.b r) = 0) ∧
        ∀ j ∈ P.decisionIndices,
          P.Q.mulVec xStar.ofLp j + P.q j = ∑ r : Fin m, lam r * P.A r j := by
  rw [mem_subvectorSolGraph_iff]; let J := P.decisionIndices; constructor
  · rintro ⟨hx_feas, ε, hε, hloc⟩
    let X := {x : EuclideanSpace ℝ (Fin n) | ∀ k ∉ J, x k = xStar k}
    have hX_poly : TauCeti.IsConvexPolyhedron X := by
      let g : {k : Fin n // k ∉ J} ⊕ {k : Fin n // k ∉ J} → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) :=
        Sum.elim (fun k ↦ halfspaceAffineMap (EuclideanSpace.single k.1 1) (xStar k.1))
          (fun k ↦ halfspaceAffineMap (-EuclideanSpace.single k.1 1) (-xStar k.1))
      refine (show X = {x | ∀ u, g u x ≤ 0} from ?_) ▸ TauCeti.isConvexPolyhedron_setOf_forall g
      ext x; simp only [X, mem_ofPred_eq, Sum.forall, g, Sum.elim_inl, Sum.elim_inr,
        halfspaceAffineMap_apply, inner_neg_left, EuclideanSpace.inner_single_left, map_one,
        one_mul, sub_nonpos, sub_neg_eq_add]
      exact ⟨fun hx ↦ ⟨fun k ↦ by linarith [hx k.1 k.2], fun k ↦ by linarith [hx k.1 k.2]⟩,
        fun ⟨h₁, h₂⟩ k hk ↦ by linarith [h₁ ⟨k, hk⟩, h₂ ⟨k, hk⟩]⟩
    let a : Fin m → EuclideanSpace ℝ (Fin n) := fun r ↦ WithLp.toLp 2 (P.A r)
    have ha_inner : ∀ r x, ⟪a r, x⟫ = P.A.mulVec x.ofLp r := fun _ _ ↦ by
      simp only [a, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec,
        dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hfeas_eq : P.feasibleSet = {x | ∀ r : Fin m, -P.b r - ⟪a r, x⟫ ≤ 0} := by
      ext x; simp only [mem_feasibleSet_iff, mem_ofPred_eq, ha_inner]
      exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hmin : IsLocalMinOn P.cost (X ∩ {x | ∀ r : Fin m, -P.b r - ⟪a r, x⟫ ≤ 0}) xStar := by
      rw [IsLocalMinOn, IsMinFilter, nhdsWithin, eventually_inf_principal,
        Metric.eventually_nhds_iff]; refine ⟨ε, hε, fun x hx_dist ⟨hxX, hxP⟩ ↦ ?_⟩
      have hrec : recombineByIndices J x xStar = x := by
        ext k; by_cases hk : k ∈ J <;> simp [J, hk, hxX k]
      have h := hloc x (by rwa [hrec, ← dist_eq_norm]) (by rwa [hrec, hfeas_eq]); rwa [hrec] at h
    let Qclm := (Matrix.toEuclideanLin P.Q).toContinuousLinearMap
    have hgrad : HasGradientAt P.cost (Qclm xStar + P.q) xStar :=
      (show P.cost = fun z ↦ (1 / 2 : ℝ) * ⟪z, Qclm z⟫ + ⟪P.q, z⟫ + 0 by ext z; simp [Qclm]) ▸
        IsQuadraticFunc.hasGradientAt (symm_inner_toEuclideanLin hQ) xStar
    obtain ⟨lam, hlam_nn, hlam_comp, hvi, _⟩ :=
      VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron_sub
        hX_poly a (fun r ↦ -P.b r) ⟨fun _ _ ↦ rfl, hfeas_eq ▸ hx_feas⟩ hmin hgrad
    refine ⟨hx_feas, lam, hlam_nn,
      fun r ↦ by have hc := hlam_comp r; rw [ha_inner] at hc; linarith, fun j hj ↦ ?_⟩
    have hv (s : ℝ) := hvi (xStar + s • EuclideanSpace.single j 1) fun k hk ↦ by
      simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]
    have hv₁ := hv 1; have hv₂ := hv (-1)
    simp only [add_sub_cancel_left, one_smul, neg_one_smul, inner_neg_right] at hv₁ hv₂
    have heq0 : ⟪Qclm xStar + P.q - ∑ r, lam r • a r, EuclideanSpace.single j 1⟫ = 0 := by
      linarith
    rw [inner_sub_left, sum_inner] at heq0
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, PiLp.add_apply,
      Qclm, LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply, PiLp.smul_apply,
      smul_eq_mul, a] at heq0; linarith
  · rintro ⟨hx_feas, lam, hlam_nn, hlam_comp, hstat⟩
    refine ⟨hx_feas, 1, zero_lt_one, fun x _ hy_feas ↦ ?_⟩; set y := recombineByIndices J x xStar
    set d := y - xStar; have hd_out : ∀ k ∉ J, d k = 0 := fun k hk ↦ by simp [d, y, hk]
    have hrec_d (s : ℝ) : recombineByIndices J (xStar + s • d) xStar = xStar + s • d := by
      ext k; by_cases hk : k ∈ J <;> simp [hk, hd_out k]
    have hmid := (hconv xStar).2 (mem_univ (xStar + (1 : ℝ) • d))
      (mem_univ (xStar + (-1 : ℝ) • d)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_pt : (1 / 2 : ℝ) • (xStar + (1 : ℝ) • d) + (1 / 2 : ℝ) • (xStar + (-1 : ℝ) • d) =
        xStar := by ext k; simp; ring
    dsimp only at hmid; rw [hmid_pt, recombineByIndices_self, smul_eq_mul, smul_eq_mul, hrec_d 1,
      hrec_d (-1), one_smul, neg_one_smul, cost_add_eq hQ xStar d, cost_add_eq hQ xStar (-d)]
      at hmid; simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg] at hmid
    have hinner_eq : ⟪Matrix.toEuclideanLin P.Q xStar + P.q, d⟫ = ∑ r : Fin m,
        lam r * ((P.A.mulVec y.ofLp r + P.b r) - (P.A.mulVec xStar.ofLp r + P.b r)) := by
      have h₁ : ⟪Matrix.toEuclideanLin P.Q xStar + P.q, d⟫ =
          ∑ j ∈ J, (∑ r : Fin m, lam r * P.A r j) * d j := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          PiLp.add_apply, toEuclideanLin_apply]
        rw [(Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _ : ∑ k, _ = _), sum_eq_sum_of_out hd_out]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hstat j hj]
      rw [h₁]; simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.mul_sum, ← sum_eq_sum_of_out hd_out]
      refine congr_arg (lam r * ·) ?_
      simp only [Matrix.mulVec, dotProduct, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [d]; ring
    have hgrad_nn : 0 ≤ ⟪Matrix.toEuclideanLin P.Q xStar + P.q, d⟫ :=
      hinner_eq ▸ Finset.sum_nonneg fun r _ ↦ by
        rw [mul_sub, hlam_comp r, sub_zero]
        exact mul_nonneg (hlam_nn r) (mem_feasibleSet_iff.mp hy_feas r)
    rw [show y = xStar + d by simp [d], cost_add_eq hQ xStar d]; linarith

end QuadraticProgram

section UnconnectedQPN
variable {N n : ℕ} {m : Fin N → ℕ} (P : ∀ i : Fin N, QuadraticProgram n (m i))

/-- Unconnected Quadratic Program Network `({P i}_{i ∈ [N]}, ⊥)` on `N` matrix-form QPs. -/
noncomputable def unconnectedQPN : MPN N n := { nodes := fun i ↦ (P i).toMPNNode, graph := ⊥ }
theorem unconnectedQPN_def :
    unconnectedQPN P = { nodes := fun i ↦ (P i).toMPNNode, graph := ⊥ } := by rfl
@[simp] theorem unconnectedQPN_nodes (i : Fin N) :
    (unconnectedQPN P).nodes i = (P i).toMPNNode := by rfl
@[simp] theorem unconnectedQPN_graph : (unconnectedQPN P).graph = ⊥ := by rfl

/-- Any unconnected QPN has an acyclic (empty) edge graph. -/
theorem isAcyclic_unconnectedQPN : (unconnectedQPN P).IsAcyclic := by
  rw [MPN.isAcyclic_def]; exact Digraph.isAcyclic_bot

/-- In `unconnectedQPN P`, each node's solution graph reduces to its own subvector QP solution
graph. -/
theorem solutionGraph_unconnectedQPN (i : Fin N) :
    (unconnectedQPN P).solutionGraph (isAcyclic_unconnectedQPN P) i =
      subvectorSolGraph (P i).cost (P i).feasibleSet (P i).decisionIndices := by
  rw [(unconnectedQPN P).solutionGraph_eq_nodeSolGraphStep (isAcyclic_unconnectedQPN P) i,
    MPN.nodeSolGraphStep_def]
  have hfeas : (unconnectedQPN P).nodeFeasibleSet
      ((unconnectedQPN P).solutionGraph (isAcyclic_unconnectedQPN P)) i = (P i).feasibleSet := by
    ext x; simp [MPN.mem_nodeFeasibleSet_iff]
  have hdesc : (unconnectedQPN P).descendantDecisionIndices i = (P i).decisionIndices := by
    ext j; simp only [MPN.mem_descendantDecisionIndices_iff, MPN.mem_descendants_iff,
      MPN.reachable_iff, unconnectedQPN_graph, unconnectedQPN_nodes,
      QuadraticProgram.toMPNNode_decisionIndices]
    have hnot : ∀ k : Fin N, ¬ TransGen (⊥ : Digraph (Fin N)).Adj i k :=
      fun _ hk ↦ by cases hk <;> simp_all
    simp [hnot]
  simp [hfeas, hdesc]

end UnconnectedQPN

/-- Equilibrium characterization for `unconnectedQPN P`. -/
theorem isEquilibrium_unconnectedQPN_iff {N n : ℕ} {m : Fin N → ℕ}
    {P : ∀ i : Fin N, QuadraticProgram n (m i)} {x : EuclideanSpace ℝ (Fin n)} :
    (unconnectedQPN P).IsEquilibrium (isAcyclic_unconnectedQPN P) x ↔
      ∀ i : Fin N, x ∈ subvectorSolGraph (P i).cost (P i).feasibleSet (P i).decisionIndices := by
  simp [MPN.isEquilibrium_iff, solutionGraph_unconnectedQPN]
/-- Combined decision-variable index set `J = ⋃_i J^i` across `N` quadratic programs. -/
abbrev nashDecisionUnion {N n : ℕ} {m : Fin N → ℕ} (P : ∀ i : Fin N, QuadraticProgram n (m i)) :
    Finset (Fin n) := Finset.univ.biUnion fun i ↦ (P i).decisionIndices
/-- Three-block variable index type `J ⊕ (∐_i J^i) ⊕ (∐_i [m^i])` for `nashQPLMCP`. -/
abbrev NashLMCPIdx {N n : ℕ} {m : Fin N → ℕ} (P : ∀ i : Fin N, QuadraticProgram n (m i)) : Type :=
  {j : Fin n // j ∈ nashDecisionUnion P} ⊕
    (Σ i : Fin N, {j : Fin n // j ∈ (P i).decisionIndices}) ⊕ (Σ i : Fin N, Fin (m i))

/-- KKT LMCP for an unconnected collection of `N` QPs with upper bound `u = +∞`. -/
noncomputable def nashQPLMCP {N n : ℕ} {m : Fin N → ℕ} (P : ∀ i : Fin N, QuadraticProgram n (m i))
    (xCand : EuclideanSpace ℝ (Fin n)) : LMCP (NashLMCPIdx P) where
  M | Sum.inl _, _ => 0 | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inl ⟨i, j⟩), Sum.inl k => (P i).Q j.1 k.1
    | Sum.inr (Sum.inl ⟨i, j⟩), Sum.inr (Sum.inr ⟨i', r⟩) =>
        if h : i' = i then -(P i).A (h ▸ r) j.1 else 0
    | Sum.inr (Sum.inr ⟨i, r⟩), Sum.inl k => (P i).A r k.1 | Sum.inr (Sum.inr _), Sum.inr _ => 0
  q | Sum.inl _ => 0
    | Sum.inr (Sum.inl ⟨i, j⟩) =>
        (∑ k ∈ Finset.univ \ nashDecisionUnion P, (P i).Q j.1 k * xCand k) + (P i).q j.1
    | Sum.inr (Sum.inr ⟨i, r⟩) =>
        (∑ k ∈ Finset.univ \ nashDecisionUnion P, (P i).A r k * xCand k) + (P i).b r
  l | Sum.inl _ => ⊥ | Sum.inr (Sum.inl _) => ⊥ | Sum.inr (Sum.inr _) => 0
  u := fun _ ↦ ⊤
/-- Variant of `nashQPLMCP` setting the dual-multiplier upper bound block to `u_3 = 0`. -/
noncomputable def nashQPLMCPLiteralZeroUpper {N n : ℕ} {m : Fin N → ℕ}
    (P : ∀ i : Fin N, QuadraticProgram n (m i)) (xCand : EuclideanSpace ℝ (Fin n)) :
    LMCP (NashLMCPIdx P) where
  M := (nashQPLMCP P xCand).M; q := (nashQPLMCP P xCand).q; l := (nashQPLMCP P xCand).l
  u | Sum.inl _ => ⊤ | Sum.inr (Sum.inl _) => ⊤ | Sum.inr (Sum.inr _) => 0

section NashLMCPAPI
variable {N n : ℕ} {m : Fin N → ℕ} (P : ∀ i : Fin N, QuadraticProgram n (m i))
  (xCand : EuclideanSpace ℝ (Fin n))
@[simp] theorem nashQPLMCP_M_inl (k) (c) : (nashQPLMCP P xCand).M (.inl k) c = 0 := by rfl
@[simp] theorem nashQPLMCP_M_mid_inl (ij) (k) :
    (nashQPLMCP P xCand).M (.inr (.inl ij)) (.inl k) = (P ij.1).Q ij.2.1 k.1 := by rfl
@[simp] theorem nashQPLMCP_M_mid_mid (ij) (ij') :
    (nashQPLMCP P xCand).M (.inr (.inl ij)) (.inr (.inl ij')) = 0 := by rfl
@[simp] theorem nashQPLMCP_M_mid_bot (ij) (ir) :
    (nashQPLMCP P xCand).M (.inr (.inl ij)) (.inr (.inr ir)) =
      if h : ir.1 = ij.1 then -(P ij.1).A (h ▸ ir.2) ij.2.1 else 0 := by rfl
@[simp] theorem nashQPLMCP_M_bot_inl (ir) (k) :
    (nashQPLMCP P xCand).M (.inr (.inr ir)) (.inl k) = (P ir.1).A ir.2 k.1 := by rfl
@[simp] theorem nashQPLMCP_M_bot_inr (ir) (c) :
    (nashQPLMCP P xCand).M (.inr (.inr ir)) (.inr c) = 0 := by rfl
@[simp] theorem nashQPLMCP_q_inl (k) : (nashQPLMCP P xCand).q (.inl k) = 0 := by rfl
@[simp] theorem nashQPLMCP_q_mid (ij) : (nashQPLMCP P xCand).q (.inr (.inl ij)) =
    (∑ k ∈ Finset.univ \ nashDecisionUnion P, (P ij.1).Q ij.2.1 k * xCand k) +
      (P ij.1).q ij.2.1 := by rfl
@[simp] theorem nashQPLMCP_q_bot (ir) : (nashQPLMCP P xCand).q (.inr (.inr ir)) =
    (∑ k ∈ Finset.univ \ nashDecisionUnion P, (P ir.1).A ir.2 k * xCand k) +
      (P ir.1).b ir.2 := by rfl
@[simp] theorem nashQPLMCP_l_inl (k) : (nashQPLMCP P xCand).l (.inl k) = ⊥ := by rfl
@[simp] theorem nashQPLMCP_l_mid (ij) : (nashQPLMCP P xCand).l (.inr (.inl ij)) = ⊥ := by rfl
@[simp] theorem nashQPLMCP_l_bot (ir) : (nashQPLMCP P xCand).l (.inr (.inr ir)) = 0 := by rfl
@[simp] theorem nashQPLMCP_u (r) : (nashQPLMCP P xCand).u r = ⊤ := by rfl
@[simp] theorem nashQPLMCPLiteralZeroUpper_M :
    (nashQPLMCPLiteralZeroUpper P xCand).M = (nashQPLMCP P xCand).M := by rfl
@[simp] theorem nashQPLMCPLiteralZeroUpper_q :
    (nashQPLMCPLiteralZeroUpper P xCand).q = (nashQPLMCP P xCand).q := by rfl
@[simp] theorem nashQPLMCPLiteralZeroUpper_l :
    (nashQPLMCPLiteralZeroUpper P xCand).l = (nashQPLMCP P xCand).l := by rfl
@[simp] theorem nashQPLMCPLiteralZeroUpper_u_inl (k) :
    (nashQPLMCPLiteralZeroUpper P xCand).u (.inl k) = ⊤ := by rfl
@[simp] theorem nashQPLMCPLiteralZeroUpper_u_mid (ij) :
    (nashQPLMCPLiteralZeroUpper P xCand).u (.inr (.inl ij)) = ⊤ := by rfl
@[simp] theorem nashQPLMCPLiteralZeroUpper_u_bot (ir) :
    (nashQPLMCPLiteralZeroUpper P xCand).u (.inr (.inr ir)) = 0 := by rfl

/-- Reconstructs `x ∈ ℝ^n` from `z : NashLMCPIdx P → ℝ` on `J` and `xCand` outside `J`. -/
def reconstructFromNashLMCP (z : NashLMCPIdx P → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ if hk : k ∈ nashDecisionUnion P then z (Sum.inl ⟨k, hk⟩) else xCand k
theorem reconstructFromNashLMCP_def (z : NashLMCPIdx P → ℝ) : reconstructFromNashLMCP P xCand z =
    WithLp.toLp 2 fun k ↦
      if hk : k ∈ nashDecisionUnion P then z (Sum.inl ⟨k, hk⟩) else xCand k := by rfl
@[simp, grind =] theorem reconstructFromNashLMCP_apply (z : NashLMCPIdx P → ℝ) (k : Fin n) :
    reconstructFromNashLMCP P xCand z k =
      if hk : k ∈ nashDecisionUnion P then z (Sum.inl ⟨k, hk⟩) else xCand k := by rfl

private lemma sum_split_reconstructFromNashLMCP (z : NashLMCPIdx P → ℝ) (c : Fin n → ℝ) :
    (∑ k : {k : Fin n // k ∈ nashDecisionUnion P}, c k.1 * z (Sum.inl k)) +
      (∑ k ∈ Finset.univ \ nashDecisionUnion P, c k * xCand k) =
      ∑ k : Fin n, c k * reconstructFromNashLMCP P xCand z k := by
  have h₁ : (∑ k : {k : Fin n // k ∈ nashDecisionUnion P}, c k.1 * z (Sum.inl k)) =
      ∑ k ∈ nashDecisionUnion P, c k * reconstructFromNashLMCP P xCand z k := by
    rw [← Finset.sum_attach (nashDecisionUnion P)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  have h₂ : (∑ k ∈ Finset.univ \ nashDecisionUnion P, c k * xCand k) =
      ∑ k ∈ Finset.univ \ nashDecisionUnion P, c k * reconstructFromNashLMCP P xCand z k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_sdiff.mp hk).2]
  rw [h₁, h₂, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]

private lemma nashQPLMCP_affine_eval_inl (z : NashLMCPIdx P → ℝ)
    (k : {j : Fin n // j ∈ nashDecisionUnion P}) :
    ((nashQPLMCP P xCand).M.mulVec z + (nashQPLMCP P xCand).q) (Sum.inl k) = 0 := by
  simp [Matrix.mulVec, dotProduct]
private lemma nashQPLMCP_affine_eval_mid (z : NashLMCPIdx P → ℝ) (i : Fin N)
    (j : {j : Fin n // j ∈ (P i).decisionIndices}) :
    ((nashQPLMCP P xCand).M.mulVec z + (nashQPLMCP P xCand).q) (Sum.inr (Sum.inl ⟨i, j⟩)) =
      (P i).Q.mulVec (reconstructFromNashLMCP P xCand z).ofLp j.1 + (P i).q j.1 -
        ∑ r : Fin (m i), z (Sum.inr (Sum.inr ⟨i, r⟩)) * (P i).A r j.1 := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
    nashQPLMCP_M_mid_inl, nashQPLMCP_M_mid_mid, nashQPLMCP_M_mid_bot, nashQPLMCP_q_mid,
    zero_mul, Finset.sum_const_zero]
  have hdiag : (∑ i' : Fin N, ∑ r : Fin (m i'),
      (if h : i' = i then -(P i).A (h ▸ r) j.1 else 0) * z (Sum.inr (Sum.inr ⟨i', r⟩))) =
      -∑ r : Fin (m i), z (Sum.inr (Sum.inr ⟨i, r⟩)) * (P i).A r j.1 := by
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi'])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp only [↓reduceDIte, neg_mul,
      Finset.sum_neg_distrib]
    exact congr_arg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [hdiag]; linarith [sum_split_reconstructFromNashLMCP P xCand z (fun k ↦ (P i).Q j.1 k)]
private lemma nashQPLMCP_affine_eval_bot (z : NashLMCPIdx P → ℝ) (i : Fin N) (r : Fin (m i)) :
    ((nashQPLMCP P xCand).M.mulVec z + (nashQPLMCP P xCand).q) (Sum.inr (Sum.inr ⟨i, r⟩)) =
      (P i).A.mulVec (reconstructFromNashLMCP P xCand z).ofLp r + (P i).b r := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, nashQPLMCP_M_bot_inl,
    nashQPLMCP_M_bot_inr, nashQPLMCP_q_bot, zero_mul, Finset.sum_const_zero, add_zero]
  linarith [sum_split_reconstructFromNashLMCP P xCand z (fun k ↦ (P i).A r k)]
end NashLMCPAPI

/-- Any solution `z` of `nashQPLMCP P xCand` reconstructs an equilibrium of `unconnectedQPN P`. -/
theorem isEquilibrium_reconstructFromNashLMCP_of_isSolution {N n : ℕ} {m : Fin N → ℕ}
    {P : ∀ i : Fin N, QuadraticProgram n (m i)} (hQ : ∀ i, (P i).Q.IsSymm)
    (hconv : ∀ i xStar,
      ConvexOn ℝ Set.univ (fun x ↦ (P i).cost (recombineByIndices (P i).decisionIndices x xStar)))
    {xCand : EuclideanSpace ℝ (Fin n)} {z : NashLMCPIdx P → ℝ}
    (hz : (nashQPLMCP P xCand).IsSolution z) :
    (unconnectedQPN P).IsEquilibrium (isAcyclic_unconnectedQPN P)
      (reconstructFromNashLMCP P xCand z) := by
  rw [isEquilibrium_unconnectedQPN_iff]; intro i
  rw [(P i).mem_subvectorSolGraph_iff_kkt (hQ i) (hconv i), QuadraticProgram.mem_feasibleSet_iff]
  set x := reconstructFromNashLMCP P xCand z; let lam := fun r ↦ z (Sum.inr (Sum.inr ⟨i, r⟩))
  have hbot : ∀ r : Fin (m i), 0 ≤ lam r ∧ 0 ≤ (P i).A.mulVec x.ofLp r + (P i).b r ∧
      lam r * ((P i).A.mulVec x.ofLp r + (P i).b r) = 0 := fun r ↦ by
    have hc := hz.nonneg_and_compl_of_lower_zero_upper_top (r := Sum.inr (Sum.inr ⟨i, r⟩)) rfl rfl
    rwa [nashQPLMCP_affine_eval_bot] at hc
  refine ⟨fun r ↦ (hbot r).2.1, lam, fun r ↦ (hbot r).1, fun r ↦ (hbot r).2.2, fun j hj ↦ ?_⟩
  have hmid := hz.eval_eq_zero_of_free (r := Sum.inr (Sum.inl ⟨i, ⟨j, hj⟩⟩)) rfl rfl
  rw [nashQPLMCP_affine_eval_mid] at hmid; linarith

/-- A vector `x` agreeing with `xCand` outside `J = ⋃_i J^i` is an equilibrium of
`unconnectedQPN P` if and only if it is reconstructed from a solution of `nashQPLMCP P xCand`. -/
theorem nashQPLMCP_isSolution_iff_isEquilibrium {N n : ℕ} {m : Fin N → ℕ}
    {P : ∀ i : Fin N, QuadraticProgram n (m i)} (hQ : ∀ i, (P i).Q.IsSymm)
    (hconv : ∀ i xStar,
      ConvexOn ℝ Set.univ (fun x ↦ (P i).cost (recombineByIndices (P i).decisionIndices x xStar)))
    {xCand x : EuclideanSpace ℝ (Fin n)} (hxCand : ∀ j ∉ nashDecisionUnion P, x j = xCand j) :
    (∃ z : NashLMCPIdx P → ℝ,
      (nashQPLMCP P xCand).IsSolution z ∧ reconstructFromNashLMCP P xCand z = x) ↔
      (unconnectedQPN P).IsEquilibrium (isAcyclic_unconnectedQPN P) x := by
  refine ⟨fun ⟨z, hz, h⟩ ↦ h ▸ isEquilibrium_reconstructFromNashLMCP_of_isSolution hQ hconv hz,
    fun heq ↦ ?_⟩; rw [isEquilibrium_unconnectedQPN_iff] at heq
  have hkkt := fun i ↦ ((P i).mem_subvectorSolGraph_iff_kkt (hQ i) (hconv i)).mp (heq i)
  choose lam hlam using fun i ↦ (hkkt i).2
  let z : NashLMCPIdx P → ℝ := fun
    | Sum.inl k => x k.1 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr ⟨i, r⟩) => lam i r
  have hrec : reconstructFromNashLMCP P xCand z = x := by
    ext k; by_cases hk : k ∈ nashDecisionUnion P <;> simp [hk, z, hxCand k]
  let w₁ := (nashQPLMCP P xCand).M.mulVec z + (nashQPLMCP P xCand).q
  refine ⟨z, ⟨w₁, 0, (sub_zero w₁).symm, ?_, fun _ ↦ ⟨le_top, le_rfl, fun _ ↦ rfl⟩⟩, hrec⟩
  rintro (k | (⟨i, j, hj⟩ | ⟨i, r⟩))
  · have hw := nashQPLMCP_affine_eval_inl P xCand z k; exact ⟨bot_le, by linarith, fun _ ↦ hw⟩
  · have hw : w₁ (Sum.inr (Sum.inl ⟨i, ⟨j, hj⟩⟩)) = 0 := by
      change ((nashQPLMCP P xCand).M.mulVec z + (nashQPLMCP P xCand).q) _ = 0
      rw [nashQPLMCP_affine_eval_mid, hrec]; have hst := (hlam i).2.2 j hj
      dsimp only [z]; linarith
    exact ⟨bot_le, by linarith, fun _ ↦ hw⟩
  · have hw : w₁ (Sum.inr (Sum.inr ⟨i, r⟩)) = (P i).A.mulVec x.ofLp r + (P i).b r := by
      change ((nashQPLMCP P xCand).M.mulVec z + (nashQPLMCP P xCand).q) _ = _
      rw [nashQPLMCP_affine_eval_bot, hrec]
    refine ⟨EReal.coe_nonneg.mpr ((hlam i).1 r),
      hw ▸ QuadraticProgram.mem_feasibleSet_iff.mp (hkkt i).1 r, fun hpos ↦ ?_⟩
    exact hw.trans ((mul_eq_zero.mp ((hlam i).2.1 r)).resolve_left (EReal.coe_pos.mp hpos).ne')

/-- Counterexample showing that setting `u_3 = 0` breaks Nash-KKT equivalence: on a 1-node 1D
strictly convex QP (`f(x) = (1/2) x_0^2 + x_0`, `x_0 ≥ 0`), `0` is the unique equilibrium of
`unconnectedQPN P`, yet `nashQPLMCPLiteralZeroUpper P 0` admits no solution reconstructing `0` and
accepts an infeasible reconstruction `x_0 = -1`. -/
theorem exists_counterexample_nashQPLMCP_literalZeroUpper :
    ∃ (P : ∀ _ : Fin 1, QuadraticProgram 1 1), (∀ i, (P i).Q.IsSymm) ∧
      (∀ i xStar, ConvexOn ℝ Set.univ
        (fun x ↦ (P i).cost (recombineByIndices (P i).decisionIndices x xStar))) ∧
      (∀ x, (unconnectedQPN P).IsEquilibrium (isAcyclic_unconnectedQPN P) x ↔ x = 0) ∧
      (¬ ∃ z, (nashQPLMCPLiteralZeroUpper P 0).IsSolution z ∧ reconstructFromNashLMCP P 0 z = 0) ∧
      ∃ z, (nashQPLMCPLiteralZeroUpper P 0).IsSolution z ∧
        reconstructFromNashLMCP P 0 z ∉ (P 0).feasibleSet := by
  let P₀ : QuadraticProgram 1 1 :=
    { Q := Matrix.of fun _ _ ↦ 1, q := WithLp.toLp 2 fun _ ↦ 1,
      A := Matrix.of fun _ _ ↦ 1, b := fun _ ↦ 0, decisionIndices := {0} }
  let P := fun _ : Fin 1 ↦ P₀; have hQ : ∀ i, (P i).Q.IsSymm := fun _ ↦ .ext fun _ _ ↦ rfl
  have hconv_base : ConvexOn ℝ Set.univ P₀.cost := P₀.convexOn_cost_of_nonneg (hQ 0) fun d ↦ by
    simpa [P₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      QuadraticProgram.toEuclideanLin_apply, Matrix.mulVec] using mul_self_nonneg (d 0)
  have hconv := fun (i : Fin 1) s ↦
    convexOn_comp_recombineByIndices hconv_base (P i).decisionIndices s
  have heq_iff : ∀ x,
      (unconnectedQPN P).IsEquilibrium (isAcyclic_unconnectedQPN P) x ↔ x = 0 := by
    intro x; rw [isEquilibrium_unconnectedQPN_iff]; refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨hf, lam, _, hcs, hst⟩ :=
        (P₀.mem_subvectorSolGraph_iff_kkt (hQ 0) (hconv 0)).mp (hx 0)
      have hx0 : 0 ≤ x 0 := by
        simpa [P₀, Matrix.mulVec, dotProduct] using QuadraticProgram.mem_feasibleSet_iff.mp hf 0
      have hst0 : x 0 + 1 = lam 0 := by
        simpa [P₀, Matrix.mulVec, dotProduct] using hst 0 (by simp [P₀])
      have hcs0 : lam 0 * x 0 = 0 := by simpa [P₀, Matrix.mulVec, dotProduct] using hcs 0
      ext k; obtain rfl := Subsingleton.elim k 0; exact (by nlinarith : x 0 = 0)
    · rintro rfl i; obtain rfl := Subsingleton.elim i 0
      rw [P₀.mem_subvectorSolGraph_iff_kkt (hQ 0) (hconv 0), QuadraticProgram.mem_feasibleSet_iff]
      exact ⟨fun _ ↦ by simp [P₀, Matrix.mulVec, dotProduct], fun _ ↦ 1, fun _ ↦ zero_le_one,
        fun _ ↦ by simp [P₀, Matrix.mulVec, dotProduct], fun j _ ↦ by
          obtain rfl := Subsingleton.elim j 0; simp [P₀, Matrix.mulVec, dotProduct]⟩
  refine ⟨P, hQ, hconv, heq_iff, fun ⟨z, hz, hrec⟩ ↦ ?_, ?_⟩
  · have hlam0 : z (Sum.inr (Sum.inr ⟨0, 0⟩)) = 0 := hz.eq_zero_of_lower_zero_upper_zero rfl rfl
    have hmid := hz.eval_eq_zero_of_free (r := .inr (.inl ⟨0, ⟨0, by simp [P, P₀]⟩⟩)) rfl rfl
    simp only [nashQPLMCPLiteralZeroUpper_M, nashQPLMCPLiteralZeroUpper_q,
      nashQPLMCP_affine_eval_mid, hrec] at hmid
    simp [hlam0, P, P₀, Matrix.mulVec, dotProduct] at hmid
  · have hmem0 : (0 : Fin 1) ∈ nashDecisionUnion P := by simp [P, P₀]
    let zBad : NashLMCPIdx P → ℝ := fun | .inl _ => -1 | .inr (.inl _) => 0 | .inr (.inr _) => 0
    have hrecBad : reconstructFromNashLMCP P 0 zBad = WithLp.toLp 2 (fun _ ↦ -1) := by
      ext k; obtain rfl := Subsingleton.elim k 0; change reconstructFromNashLMCP P 0 zBad 0 = -1
      rw [reconstructFromNashLMCP_apply, dite_eq_left_iff.mpr fun h ↦ (h hmem0).elim]
    let w₂ := -((nashQPLMCP P 0).M.mulVec zBad + (nashQPLMCP P 0).q)
    refine ⟨zBad, ⟨0, w₂, by simp [w₂], fun r ↦ ?_, fun r ↦ ?_⟩, ?_⟩
    · rcases r with _ | (_ | _) <;>
        first | exact ⟨bot_le, le_rfl, fun _ ↦ rfl⟩ | exact ⟨le_rfl, le_rfl, fun _ ↦ rfl⟩
    · rcases r with k | (⟨i, j⟩ | ⟨i, r⟩)
      · have hw : w₂ (Sum.inl k) = 0 := neg_eq_zero.mpr (nashQPLMCP_affine_eval_inl P 0 zBad k)
        exact ⟨le_top, by linarith, fun _ ↦ hw⟩
      · obtain rfl := Subsingleton.elim i 0
        obtain rfl : j = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Subsingleton.elim j.1 0)
        have hw : w₂ (Sum.inr (Sum.inl ⟨0, ⟨0, Finset.mem_singleton_self 0⟩⟩)) = 0 := by
          change -(((nashQPLMCP P 0).M.mulVec zBad + (nashQPLMCP P 0).q) _) = 0
          rw [nashQPLMCP_affine_eval_mid, hrecBad]; simp [zBad, P, P₀, Matrix.mulVec, dotProduct]
        exact ⟨le_top, by linarith, fun _ ↦ hw⟩
      · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim r 0
        have hw : w₂ (Sum.inr (Sum.inr ⟨0, 0⟩)) = 1 := by
          change -(((nashQPLMCP P 0).M.mulVec zBad + (nashQPLMCP P 0).q) _) = 1
          rw [nashQPLMCP_affine_eval_bot, hrecBad]; simp [P, P₀, Matrix.mulVec, dotProduct]
        exact ⟨le_rfl, by linarith, fun h ↦ (lt_irrefl _ h).elim⟩
    · rw [hrecBad, QuadraticProgram.mem_feasibleSet_iff]; intro hfeas
      have h0 := hfeas 0; simp [P, P₀, Matrix.mulVec, dotProduct] at h0; linarith

/-! ### 3. Topological Depth Mappings and Bottom-Up Equilibrium Search -/

namespace MPN
/-- A topological depth mapping `L : Fin D → Finset (Fin N)` partitions the nodes of `M` into `D`
layers such that every directed edge `(i, j) ∈ E` strictly increases layer depth (`d₁ < d₂`). -/
def IsTopologicalDepthMap {N n D : ℕ} (M : MPN N n) (L : Fin D → Finset (Fin N)) : Prop :=
  (∀ i : Fin N, ∃! d : Fin D, i ∈ L d) ∧
    ∀ ⦃d₁ d₂ : Fin D⦄ ⦃i j : Fin N⦄, i ∈ L d₁ → j ∈ L d₂ → M.graph.Adj i j → d₁ < d₂
theorem isTopologicalDepthMap_def {N n D : ℕ} (M : MPN N n) (L : Fin D → Finset (Fin N)) :
    M.IsTopologicalDepthMap L = ((∀ i : Fin N, ∃! d : Fin D, i ∈ L d) ∧
      ∀ ⦃d₁ d₂ : Fin D⦄ ⦃i j : Fin N⦄, i ∈ L d₁ → j ∈ L d₂ → M.graph.Adj i j → d₁ < d₂) := by rfl
@[simp, grind =] theorem isTopologicalDepthMap_iff {N n D : ℕ} {M : MPN N n}
    {L : Fin D → Finset (Fin N)} : M.IsTopologicalDepthMap L ↔
      (∀ i : Fin N, ∃! d : Fin D, i ∈ L d) ∧
        ∀ ⦃d₁ d₂ : Fin D⦄ ⦃i j : Fin N⦄, i ∈ L d₁ → j ∈ L d₂ → M.graph.Adj i j → d₁ < d₂ := by rfl

/-- Reachable transitions strictly increase layer depth under any topological depth mapping. -/
theorem IsTopologicalDepthMap.lt_of_reachable {N n D : ℕ} {M : MPN N n}
    {L : Fin D → Finset (Fin N)} (hL : M.IsTopologicalDepthMap L) {d₁ d₂ : Fin D} {i j : Fin N}
    (hi : i ∈ L d₁) (hj : j ∈ L d₂) (hreach : M.Reachable i j) : d₁ < d₂ := by
  rw [reachable_iff] at hreach; induction hreach generalizing d₂ with
  | single hadj => exact hL.2 hi hj hadj
  | tail _ hadj ih => obtain ⟨dk, hdk, _⟩ := hL.1 _; exact (ih hdk).trans (hL.2 hdk hj hadj)
/-- Any MPN admitting a topological depth mapping is acyclic. -/
theorem IsTopologicalDepthMap.isAcyclic {N n D : ℕ} {M : MPN N n} {L : Fin D → Finset (Fin N)}
    (hL : M.IsTopologicalDepthMap L) : M.IsAcyclic :=
  isAcyclic_iff.mpr fun i h ↦ let ⟨d, hd, _⟩ := hL.1 i; lt_irrefl d (hL.lt_of_reachable hd hd h)
/-- An MPN admits a topological depth mapping if and only if it is acyclic. -/
theorem exists_isTopologicalDepthMap_iff_isAcyclic {N n : ℕ} {M : MPN N n} :
    (∃ (D : ℕ) (L : Fin D → Finset (Fin N)), M.IsTopologicalDepthMap L) ↔ M.IsAcyclic := by
  refine ⟨fun ⟨_, _, hL⟩ ↦ hL.isAcyclic, fun hacyc ↦ ?_⟩
  rw [isAcyclic_def, Digraph.isAcyclic_iff_exists_equiv_fin] at hacyc; obtain ⟨σ, hσ⟩ := hacyc
  let τ : Fin N ≃ Fin N := σ.trans (finCongr (Fintype.card_fin N))
  refine ⟨N, fun d ↦ {τ.symm d}, ⟨fun i ↦ ⟨τ i, by simp, fun _ hd ↦
    τ.symm_apply_eq.mp (Finset.mem_singleton.mp hd).symm⟩, fun _ _ _ _ hi hj hadj ↦ ?_⟩⟩
  rw [Finset.mem_singleton] at hi hj; subst hi hj; simpa [τ] using hσ hadj

/-- An acyclic 3-node QPN admitting both a depth-2 and a depth-3 topological depth mapping with
nonempty layers. -/
theorem exists_nonunique_isTopologicalDepthMap :
    ∃ (M : MPN 3 1) (L₁ : Fin 2 → Finset (Fin 3)) (L₂ : Fin 3 → Finset (Fin 3)),
      M.IsQPN ∧ M.IsAcyclic ∧ M.IsTopologicalDepthMap L₁ ∧ M.IsTopologicalDepthMap L₂ ∧
      (∀ d, (L₁ d).Nonempty) ∧ (∀ d, (L₂ d).Nonempty) := by
  let P₀ : QuadraticProgram 1 0 :=
    { Q := Matrix.of fun _ _ ↦ 1, q := 0, A := 0, b := 0, decisionIndices := {0} }
  let M : MPN 3 1 :=
    { nodes := fun _ ↦ P₀.toMPNNode, graph := { Adj := fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2 } }
  let L₁ : Fin 2 → Finset (Fin 3) := fun d ↦ if d = 0 then {0, 1} else {2}
  have hL₁ : M.IsTopologicalDepthMap L₁ := ⟨fun i ↦ by fin_cases i <;> first
      | exact ⟨0, by decide, fun d hd ↦ by fin_cases d <;> simp_all [L₁]⟩
      | exact ⟨1, by decide, fun d hd ↦ by fin_cases d <;> simp_all [L₁]⟩,
    fun d₁ d₂ _ _ hi hj hadj ↦ by
      rcases hadj with ⟨rfl | rfl, rfl⟩ <;> fin_cases d₁ <;> fin_cases d₂ <;> simp_all [L₁]⟩
  have hL₂ : M.IsTopologicalDepthMap (fun d : Fin 3 ↦ ({d} : Finset (Fin 3))) :=
    ⟨fun i ↦ ⟨i, Finset.mem_singleton_self i, fun _ hd ↦ (Finset.mem_singleton.mp hd).symm⟩,
      fun _ _ _ _ hi hj hadj ↦ by
        rcases Finset.mem_singleton.mp hi with rfl; rcases Finset.mem_singleton.mp hj with rfl
        rcases hadj with ⟨rfl | rfl, rfl⟩ <;> decide⟩
  have hQ : P₀.Q.IsSymm := .ext fun _ _ ↦ rfl; have hM0 (i) : M.nodes i = P₀.toMPNNode := rfl
  have hconv : ConvexOn ℝ Set.univ P₀.cost := P₀.convexOn_cost_of_nonneg hQ fun d ↦ by
    simpa [P₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      QuadraticProgram.toEuclideanLin_apply, Matrix.mulVec] using mul_self_nonneg (d 0)
  have hqpn : M.IsQPN := by
    rw [isQPN_iff]; intro i; simp_rw [hM0 i, QuadraticProgram.toMPNNode_cost,
      QuadraticProgram.toMPNNode_feasibleSet, M.recombine_def]
    exact ⟨P₀.isQuadraticFunc_cost hQ, fun s ↦ convexOn_comp_recombineByIndices hconv _ s,
      P₀.isMixedPolyhedron_feasibleSet⟩
  exact ⟨M, L₁, _, hqpn, hL₁.isAcyclic, hL₁, hL₂,
    fun d ↦ by fin_cases d <;> decide, fun d ↦ ⟨d, Finset.mem_singleton_self d⟩⟩

/-- If `L` is a topological depth mapping of `M`, `x` is feasible for every node, each node's
combined feasible set agrees locally around `x` with `⋃ l : K i, C_piece i l`, and at every layer
`d` and `i ∈ L d`, `x` solves the subvector problem on `closure (C_piece i l)` over
`M.descendantDecisionIndices i` whenever `x ∈ closure (C_piece i l)`, then `x` is an
equilibrium. -/
theorem isEquilibrium_of_layerAgreement {N n D : ℕ} {M : MPN N n} {L : Fin D → Finset (Fin N)}
    (hL : M.IsTopologicalDepthMap L) {hacyc : M.IsAcyclic} {x : EuclideanSpace ℝ (Fin n)}
    {K : Fin N → Type*} [∀ i, Finite (K i)]
    {C_piece : ∀ i : Fin N, K i → Set (EuclideanSpace ℝ (Fin n))}
    (hfeas : ∀ i : Fin N, x ∈ (M.nodes i).feasibleSet)
    (hlocal : ∀ i : Fin N, ∃ ε > 0,
      Metric.ball x ε ∩ M.nodeFeasibleSet (M.solutionGraph hacyc) i =
        Metric.ball x ε ∩ ⋃ l : K i, C_piece i l)
    (hcheck : ∀ (d : Fin D), ∀ i ∈ L d, ∀ l : K i, x ∈ closure (C_piece i l) →
      x ∈ subvectorSolGraph (M.nodes i).cost (closure (C_piece i l))
        (M.descendantDecisionIndices i)) : M.IsEquilibrium hacyc x := by
  have hwf : WellFounded (fun d' d : Fin D ↦ d < d') := by
    have : Std.Irrefl (fun d' d : Fin D ↦ d < d') := ⟨lt_irrefl⟩
    have : IsTrans (Fin D) (fun d' d : Fin D ↦ d < d') := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have hlayer : ∀ d, ∀ i ∈ L d, x ∈ M.solutionGraph hacyc i := fun d ↦ WellFounded.induction
    (C := fun d ↦ ∀ i ∈ L d, x ∈ M.solutionGraph hacyc i) hwf d fun d ih i hi ↦ by
      have hx_nf : x ∈ M.nodeFeasibleSet (M.solutionGraph hacyc) i :=
        mem_nodeFeasibleSet_iff.mpr ⟨hfeas i, fun j hadj ↦
          let ⟨d', hd', _⟩ := hL.1 j; ih d' (hL.2 hi hd' hadj) j hd'⟩
      rw [M.solutionGraph_eq_nodeSolGraphStep hacyc i, nodeSolGraphStep_def,
        mem_subvectorSolGraph_iff]; obtain ⟨ε, hε, hball_eq⟩ := hlocal i
      have hev_piece : ∀ l : K i, ∀ᶠ z in 𝓝 x,
          ∀ y, z = recombineByIndices (M.descendantDecisionIndices i) y x →
            z ∈ closure (C_piece i l) → (M.nodes i).cost x ≤ (M.nodes i).cost z := fun l ↦ by
        by_cases hx_cl : x ∈ closure (C_piece i l)
        · obtain ⟨_, δ_l, hδ_l, hopt_l⟩ := mem_subvectorSolGraph_iff.mp (hcheck d i hi l hx_cl)
          filter_upwards [Metric.ball_mem_nhds x hδ_l] with z hz y hzy hz_cl
          exact hzy ▸ hopt_l y (by rw [← hzy, ← dist_eq_norm]; exact Metric.mem_ball.mp hz)
            (hzy ▸ hz_cl)
        · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_cl] with _ hnc _ _ hcl
          exact (hnc hcl).elim
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
        (Eventually.and (Metric.ball_mem_nhds x hε) (eventually_all.mpr hev_piece))
      refine ⟨hx_nf, δ, hδ, fun y hy_norm hy_feas ↦ ?_⟩
      obtain ⟨hz_ball, hz_all⟩ := hδ_prop (by rwa [dist_eq_norm])
      have hz_u : recombineByIndices (M.descendantDecisionIndices i) y x ∈
          Metric.ball x ε ∩ ⋃ l : K i, C_piece i l := hball_eq ▸ ⟨hz_ball, hy_feas⟩
      obtain ⟨l, hzl⟩ := mem_iUnion.mp hz_u.2; exact hz_all l y rfl (subset_closure hzl)
  exact isEquilibrium_iff.mpr fun i ↦ let ⟨d, hd, _⟩ := hL.1 i; hlayer d i hd

/-- If an iterate `x'` belongs to a piece `C_sel ⊆ M.nodeFeasibleSet (M.solutionGraph hacyc) i`,
then `x' ∈ M.solutionGraph hacyc k` for every downstream node `k` reachable from `i`. -/
theorem mem_solutionGraph_of_reachable_of_mem_piece {N n : ℕ} {M : MPN N n} (hacyc : M.IsAcyclic)
    {i k : Fin N} {C_sel : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : C_sel ⊆ M.nodeFeasibleSet (M.solutionGraph hacyc) i) {x' : EuclideanSpace ℝ (Fin n)}
    (hx' : x' ∈ C_sel) (hreach : M.Reachable i k) : x' ∈ M.solutionGraph hacyc k := by
  obtain ⟨j, hij, hjk⟩ := TransGen.head'_iff.mp (reachable_iff.mp hreach)
  exact (M.isSolutionGraphFamily_solutionGraph hacyc).subset_of_mem_descendants
    (mem_descendants_iff_reflTransGen.mpr hjk) ((mem_nodeFeasibleSet_iff.mp (hsub hx')).2 j hij)
/-- Counterexample showing that testing piece-wise optimality with private decision indices `J^i`
instead of descendant decision indices `I^i` fails soundness: on a 2-node bilevel QPN (`0 → 1` on
`ℝ^4`) at `x = [1, 1, 0, 0]`, checking `subvectorSolGraph` with `(M.nodes i).decisionIndices` on
the closure of every piece of `nodeFeasibleSet` succeeds at every layer, yet
`x ∉ M.equilibriumSet hacyc`. -/
theorem exists_counterexample_layerCheck_privateDecisionIndices :
    ∃ (M : MPN 2 4) (L : Fin 2 → Finset (Fin 2)) (hacyc : M.IsAcyclic)
      (x : EuclideanSpace ℝ (Fin 4)) (C_piece : Fin 2 → Fin 2 → Set (EuclideanSpace ℝ (Fin 4))),
      M.IsQPN ∧ M.IsTopologicalDepthMap L ∧ (∀ i : Fin 2, x ∈ (M.nodes i).feasibleSet) ∧
      (∀ i : Fin 2, M.nodeFeasibleSet (M.solutionGraph hacyc) i = ⋃ l : Fin 2, C_piece i l) ∧
      (∀ (d : Fin 2), ∀ i ∈ L d, ∀ l : Fin 2, x ∈ closure (C_piece i l) →
        x ∈ subvectorSolGraph (M.nodes i).cost (closure (C_piece i l))
          (M.nodes i).decisionIndices) ∧ x ∉ M.equilibriumSet hacyc := by
  let v₀ : Fin 4 → ℝ := ![-1, 0, 1, 0]; let w₀ : Fin 4 → ℝ := ![0, -1, 0, 1]
  let v₁ : Fin 4 → ℝ := ![0, 0, -1, 1]; let L : Fin 2 → Finset (Fin 2) := fun d ↦ {d}
  let G : Digraph (Fin 2) := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  let P₀ : QuadraticProgram 4 0 :=
    { Q := Matrix.of fun r s ↦ v₀ r * v₀ s + w₀ r * w₀ s, q := 0, A := 0, b := 0,
      decisionIndices := {2} }
  let P₁ : QuadraticProgram 4 1 :=
    { Q := Matrix.of fun r s ↦ v₁ r * v₁ s, q := 0,
      A := Matrix.of fun _ s ↦ if s = 3 then 1 else 0, b := 0, decisionIndices := {3} }
  let M : MPN 2 4 := { nodes := fun i ↦ if i = 0 then P₀.toMPNNode else P₁.toMPNNode, graph := G }
  have hL : M.IsTopologicalDepthMap L := ⟨fun i ↦ ⟨i, Finset.mem_singleton_self i,
      fun _ hd ↦ (Finset.mem_singleton.mp hd).symm⟩, fun _ _ _ _ hi hj hadj ↦ by
        rcases Finset.mem_singleton.mp hi with rfl; rcases Finset.mem_singleton.mp hj with rfl
        rcases hadj with ⟨rfl, rfl⟩; decide⟩
  let hacyc := hL.isAcyclic; have hQ₀ : P₀.Q.IsSymm := .ext fun _ _ ↦ by simp [P₀]; ring
  have hQ₁ : P₁.Q.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ by simp [P₁]; ring
  have hcost₀ : ∀ z, P₀.cost z = (1 / 2 : ℝ) * ((z 2 - z 0) ^ 2 + (z 3 - z 1) ^ 2) := fun z ↦ by
    simp only [QuadraticProgram.cost_apply, P₀, inner_zero_left, add_zero,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      QuadraticProgram.toEuclideanLin_apply, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four,
      v₀, w₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hcost₁ : ∀ z, P₁.cost z = (1 / 2 : ℝ) * (z 3 - z 2) ^ 2 := fun z ↦ by
    simp only [QuadraticProgram.cost_apply, P₁, inner_zero_left, add_zero,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      QuadraticProgram.toEuclideanLin_apply, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four,
      v₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hfeas₁ : ∀ z, z ∈ P₁.feasibleSet ↔ 0 ≤ z 3 := fun z ↦ by
    simp [QuadraticProgram.mem_feasibleSet_iff, P₁, Matrix.mulVec, dotProduct]
  have hnodes0 : M.nodes 0 = P₀.toMPNNode := rfl; have hnodes1 : M.nodes 1 = P₁.toMPNNode := rfl
  have hconv₀ : ConvexOn ℝ Set.univ P₀.cost := P₀.convexOn_cost_of_nonneg hQ₀ fun d ↦ by
    have h := hcost₀ d; simp only [QuadraticProgram.cost_apply, P₀, inner_zero_left, add_zero]
      at h; nlinarith [sq_nonneg (d 2 - d 0), sq_nonneg (d 3 - d 1)]
  have hconv₁ : ConvexOn ℝ Set.univ P₁.cost := P₁.convexOn_cost_of_nonneg hQ₁ fun d ↦ by
    have h := hcost₁ d; simp only [QuadraticProgram.cost_apply, P₁, inner_zero_left, add_zero]
      at h; nlinarith [sq_nonneg (d 3 - d 2)]
  have hqpn : M.IsQPN := by
    rw [isQPN_iff, Fin.forall_fin_two]; simp_rw [hnodes0, hnodes1,
      QuadraticProgram.toMPNNode_cost, QuadraticProgram.toMPNNode_feasibleSet, M.recombine_def]
    exact ⟨⟨P₀.isQuadraticFunc_cost hQ₀, fun s ↦ convexOn_comp_recombineByIndices hconv₀ _ s,
        P₀.isMixedPolyhedron_feasibleSet⟩,
      ⟨P₁.isQuadraticFunc_cost hQ₁, fun s ↦ convexOn_comp_recombineByIndices hconv₁ _ s,
        P₁.isMixedPolyhedron_feasibleSet⟩⟩
  have hdesc₁ : M.descendantDecisionIndices 1 = {3} := by
    ext k; simp only [mem_descendantDecisionIndices_iff, mem_descendants_iff, reachable_iff]
    have hno (j) : ¬ TransGen M.graph.Adj 1 j := fun hj ↦ by
      cases hj with | single h => exact (by decide : (1 : Fin 2) ≠ 0) h.1 | tail h₁ _ =>
        cases h₁ <;> simp_all [M, G]
    simp [hno, M, P₁]
  have hdesc₀ : M.descendantDecisionIndices 0 = {2, 3} := by
    ext k; simp only [mem_descendantDecisionIndices_iff, mem_descendants_iff, reachable_iff]
    refine ⟨fun ⟨j, _, hjk⟩ ↦ by fin_cases j <;> simp_all [M, P₀, P₁], fun hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk3; · exact ⟨0, Or.inl rfl, by simp [M, P₀]⟩
    exact ⟨1, Or.inr (TransGen.single ⟨rfl, rfl⟩), by simp [M, P₁, Finset.mem_singleton.mp hk3]⟩
  let P₁a : Set (EuclideanSpace ℝ (Fin 4)) := {z | z 3 = 0 ∧ z 2 ≤ 0}
  let P₁b : Set (EuclideanSpace ℝ (Fin 4)) := {z | z 3 = z 2 ∧ 0 ≤ z 2}
  have hP₁a_cl : IsClosed P₁a := (isClosed_eq (PiLp.continuous_apply 2 _ 3)
    continuous_const).inter (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const)
  have hP₁b_cl : IsClosed P₁b := (isClosed_eq (PiLp.continuous_apply 2 _ 3)
    (PiLp.continuous_apply 2 _ 2)).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2))
  have hmul3 : ∀ z : EuclideanSpace ℝ (Fin 4), P₁.Q.mulVec z.ofLp 3 = z 3 - z 2 := fun z ↦ by
    simp [P₁, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hS₁ : M.solutionGraph hacyc 1 = P₁a ∪ P₁b := by
    rw [M.solutionGraph_eq_nodeSolGraphStep hacyc 1, nodeSolGraphStep_def, hdesc₁]
    have hnf₁ : M.nodeFeasibleSet (M.solutionGraph hacyc) 1 = P₁.feasibleSet := by
      ext z; simp [mem_nodeFeasibleSet_iff, M, G]
    rw [hnf₁, hnodes1, QuadraticProgram.toMPNNode_cost]; ext z
    rw [P₁.mem_subvectorSolGraph_iff_kkt hQ₁
      (fun s ↦ convexOn_comp_recombineByIndices hconv₁ _ s), hfeas₁, mem_union]
    refine ⟨fun ⟨hz3, lam, hlam_nn, hlam_cs, hstat⟩ ↦ ?_, ?_⟩
    · have hst := hstat 3 (Finset.mem_singleton_self 3); rw [hmul3] at hst
      simp only [P₁, PiLp.zero_apply, add_zero, Fin.sum_univ_one, ↓reduceIte, Matrix.of_apply,
        mul_one] at hst
      have hcs : lam 0 * z 3 = 0 := by simpa [P₁, Matrix.mulVec, dotProduct] using hlam_cs 0
      exact (mul_eq_zero.mp hcs).elim
        (fun _ ↦ Or.inr ⟨by linarith [hlam_nn 0], by linarith [hlam_nn 0]⟩)
        (fun hz30 ↦ Or.inl ⟨hz30, by linarith [hlam_nn 0]⟩)
    · rintro (⟨hz3, hz2⟩ | ⟨hz3, hz2⟩)
      · exact ⟨by linarith, fun _ ↦ -z 2, fun _ ↦ by linarith,
          fun _ ↦ by simp [P₁, Matrix.mulVec, dotProduct, hz3],
          fun j hj ↦ by rw [Finset.mem_singleton.mp hj, hmul3]; simp [P₁, hz3]⟩
      · exact ⟨by linarith, 0, fun _ ↦ le_rfl, fun _ ↦ by simp,
          fun j hj ↦ by rw [Finset.mem_singleton.mp hj, hmul3]; simp [P₁, hz3]⟩
  let C_piece : Fin 2 → Fin 2 → Set (EuclideanSpace ℝ (Fin 4))
    | 0, 0 => P₁a | 0, 1 => P₁b | 1, _ => P₁.feasibleSet
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]
  refine ⟨M, L, hacyc, x, C_piece, hqpn, hL, ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]; exact ⟨by simp [hnodes0, P₀, QuadraticProgram.mem_feasibleSet_iff],
      by simp [hnodes1, hfeas₁, x]⟩
  · rw [Fin.forall_fin_two]; refine ⟨?_, by ext z; simp [mem_nodeFeasibleSet_iff, M, G, C_piece]⟩
    ext z; simp only [mem_nodeFeasibleSet_iff, mem_iUnion, Fin.exists_fin_two, C_piece, hnodes0,
      QuadraticProgram.toMPNNode_feasibleSet, P₀, QuadraticProgram.mem_feasibleSet_iff,
      IsEmpty.forall_iff, true_and]
    exact ⟨fun h ↦ by simpa [hS₁, mem_union] using h 1 ⟨rfl, rfl⟩,
      fun h j hj ↦ by rcases hj with ⟨_, rfl⟩; rwa [hS₁, mem_union]⟩
  · intro _ i _ l _; rw [mem_subvectorSolGraph_iff]; fin_cases i
    · rw [Fin.zero_eta]; simp only [hnodes0, QuadraticProgram.toMPNNode_cost,
        QuadraticProgram.toMPNNode_decisionIndices, hcost₀]; fin_cases l
      · simp only [Fin.zero_eta, C_piece, hP₁a_cl.closure_eq]
        refine ⟨⟨rfl, le_rfl⟩, 1, zero_lt_one, fun y _ hy ↦ ?_⟩
        have hy2 : y 2 ≤ 0 := by simpa [P₁a, P₀, recombineByIndices_apply] using hy.2
        simp only [P₀, recombineByIndices_apply, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte,
          x, Matrix.cons_val]; nlinarith
      · simp only [Fin.mk_one, C_piece, hP₁b_cl.closure_eq]
        refine ⟨⟨rfl, le_rfl⟩, 1, zero_lt_one, fun y _ hy ↦ ?_⟩
        have hy2 : (0 : ℝ) = y 2 := by simpa [P₁b, P₀, recombineByIndices_apply, x] using hy.1
        simp only [P₀, recombineByIndices_apply, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte,
          x, Matrix.cons_val, ← hy2]; linarith
    · simp only [Fin.mk_one, C_piece, P₁.isConvexPolyhedron_feasibleSet.isClosed.closure_eq,
        hnodes1, QuadraticProgram.toMPNNode_cost, QuadraticProgram.toMPNNode_decisionIndices,
        hcost₁]; refine ⟨by simp [hfeas₁, x], 1, zero_lt_one, fun y _ _ ↦ ?_⟩
      simp only [P₁, recombineByIndices_apply, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte,
        x, Matrix.cons_val, sub_zero]; nlinarith [sq_nonneg (y 3)]
  · rw [mem_equilibriumSet_iff]; intro heq; have hx0 := heq 0
    rw [M.solutionGraph_eq_nodeSolGraphStep hacyc 0, nodeSolGraphStep_def, hdesc₀,
      mem_subvectorSolGraph_iff] at hx0; obtain ⟨_, ε, hε, hopt⟩ := hx0
    let t := min (ε / 2) 1; have ht_pos : 0 < t := lt_min (half_pos hε) zero_lt_one
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, t, t]
    have hrec_y : recombineByIndices {2, 3} y x = y := by ext k; fin_cases k <;> simp [y, x]
    have hnorm_y : ‖recombineByIndices {2, 3} y x - x‖ < ε := by
      have hsq : ‖recombineByIndices {2, 3} y x - x‖ ^ 2 < ε ^ 2 := by
        rw [norm_recombineByIndices_sub_sq, Finset.sum_pair (by decide)]
        simp only [y, x, Matrix.cons_val, sub_zero]; nlinarith [min_le_left (ε / 2) 1]
      nlinarith [norm_nonneg (recombineByIndices {2, 3} y x - x)]
    have hy_feas :
        recombineByIndices {2, 3} y x ∈ M.nodeFeasibleSet (M.solutionGraph hacyc) 0 := by
      rw [hrec_y, mem_nodeFeasibleSet_iff]
      refine ⟨by simp [hnodes0, P₀, QuadraticProgram.mem_feasibleSet_iff], fun j hj ↦ ?_⟩
      rcases hj with ⟨_, rfl⟩; rw [hS₁, mem_union]; exact Or.inr ⟨rfl, ht_pos.le⟩
    have hineq := hopt y hnorm_y hy_feas; rw [hrec_y, hnodes0, QuadraticProgram.toMPNNode_cost]
      at hineq; simp only [hcost₀, x, y, Matrix.cons_val] at hineq
    nlinarith [min_le_right (ε / 2) 1]

end MPN

end Papers.arxiv_2404_03767
