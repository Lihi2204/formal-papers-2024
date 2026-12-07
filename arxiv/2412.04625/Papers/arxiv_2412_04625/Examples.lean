module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
   "Global minimization of a minimum of a finite collection of functions", arXiv:2412.04625,
   https://arxiv.org/abs/2412.04625v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2412_04625.LocalOptimality

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Problem Families, Reformulation Equivalences, and 1D Toy Benchmark for `(MS)`

This module formalizes the concrete minimum-structured optimization problem families, exact
epigraph and subset reformulations, and the 1D analytical nonconvex constrained benchmark from
Sections 1–2.2 of Guillaume Van Dessel and François Glineur, *"Global minimization of a minimum of a
finite collection of functions"* (`arXiv:2412.04625v1`), proved under standard Lean axioms.
Visual iteration traces and the pessimistic-optimistic piecewise-linear programming benchmark live
in `Papers.arxiv_2412_04625.Benchmarks`.

## Main declarations

- **Optimistic Robust LP**: `hypercubeVertices`, `orlp_ncard_hypercubeVertices`,
  `orlp_affine_perturbation_symm_mean`, `orlp_quad_expand`,
  `lpClosedBall_top_eq_convexHull_hypercubeVertices`, `orlp_convexOn_quad`,
  `orlp_exists_vertex_isMaxOn_quad`, `orlp_sup_sample_le_sSup`, `orlp_sup_sample_eq_sSup_of_subset`,
  `orlpMSProblem`, `hasConvexContinuousPieces_orlpMSProblem`, `orlpMSProblem_optVal_eq`,
  `orlpMSProblem_nominal_optVal_eq`, `orlpMSProblem_optVal_eq_robust`.
- **Sum of Minimum-of-Convex (`SMC`) and $\lambda$-truncated convex problems**:
  `smcIndexEquiv`, `smcMSProblem`, `smcMSProblem_minPiece_eq`, `smcMSProblem_optVal_eq`,
  `hasConvexContinuousPieces_smcMSProblem`, `truncCvxIndexEquiv`, `truncCvxMSProblem`,
  `truncCvxMSProblem_minPiece_eq`, `truncCvxMSProblem_optVal_eq`,
  `hasConvexContinuousPieces_truncCvxMSProblem`.
- **1D nonconvex constrained benchmark**: `toy1DMSProblem`, `toy1DXStar`,
  `hasConvexContinuousPieces_toy1DMSProblem`, `toy1DMSProblem_constraint_convex_and_not_convex`,
  `effDom_toy1DMSProblem_obj`, `toy1DMSProblem_unique_global_min`, `toy1DMSProblem_optVal`.
- **Piecewise-linear DC and relaxed disjunctive programming**: `plDCObj`, `plProgMSProblem`,
  `hasConvexContinuousPieces_plProgMSProblem`, `plProgMSProblem_optVal_eq`, `rdpExcessDist_eq`,
  `rdpProgObj`, `rdpProgMSProblem`, `hasConvexContinuousPieces_rdpProgMSProblem`,
  `rdpProgMSProblem_constraint_convex`, `rdpProgMSProblem_optVal_eq`.

## Source correspondence

- Section 1, Example: `hypercubeVertices`,
  `orlp_affine_perturbation_symm_mean`, `orlp_quad_expand`,
  `lpClosedBall_top_eq_convexHull_hypercubeVertices`, `orlpMSProblem`, `orlpMSProblem_optVal_eq`,
  `orlpMSProblem_nominal_optVal_eq`, `orlpMSProblem_optVal_eq_robust`.
- Section 1.1: `smcMSProblem`,
  `smcMSProblem_minPiece_eq`, `smcMSProblem_optVal_eq`, `truncCvxMSProblem`,
  `truncCvxMSProblem_minPiece_eq`, `truncCvxMSProblem_optVal_eq`.
- Section 2.1: `toy1DMSProblem`,
  `effDom_toy1DMSProblem_obj`, `toy1DMSProblem_unique_global_min`, `toy1DMSProblem_optVal`.
- Section 2.2: `plDCObj`, `plProgMSProblem`, `plProgMSProblem_optVal_eq`,
  `rdpExcessDist_eq`, `rdpProgMSProblem`, `rdpProgMSProblem_optVal_eq`.

## Formalization Notes

None for this module.
-/

public section

open Filter Set Function
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2412_04625

/-! ### Internal Coordinate-Splitting and Convexity Helpers -/

private noncomputable def headProjLM (p : ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun x := WithLp.toLp 2 (fun l ↦ x l.castSucc)
  map_add' _ _ := by ext l; rfl
  map_smul' _ _ := by ext l; rfl

private noncomputable def headProjCLM (p : ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (headProjLM p).toContinuousLinearMap

private noncomputable def snocVec {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.snoc u.ofLp η)

@[simp]
private lemma headProj_snocVec {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    WithLp.toLp 2 (fun l : Fin p ↦ snocVec u η l.castSucc) = u := by
  ext l; simp [snocVec]

@[simp]
private lemma snocVec_last {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    snocVec u η (Fin.last p) = η := by
  simp [snocVec]

private lemma continuous_finset_sum_euclid {ι : Type*} {d : ℕ} (s : Finset ι)
    {φ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hc : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a t, φ i x) = fun x ↦ φ a x + ∑ i ∈ t, φ i x := by
      ext x; exact Finset.sum_insert hat
    rw [hfn]
    exact (hc a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

private lemma convexOn_finset_sum_euclid {ι : Type*} {d : ℕ} (s : Finset ι)
    {φ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hcvx : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a t hat ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a t, φ i x) = fun x ↦ φ a x + ∑ i ∈ t, φ i x := by
      ext x; exact Finset.sum_insert hat
    rw [hfn]
    exact (hcvx a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hcvx i (Finset.mem_insert_of_mem hi))

private lemma convexOn_univ_affine {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ L x + c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hL : L (a • x + b • y) = a * L x + b * L y := by simp [map_add, map_smul]
  change L (a • x + b • y) + c ≤ a * (L x + c) + b * (L y + c)
  rw [hL]
  have hc : c = (a + b) * c := by rw [hab, one_mul]
  linarith

/-! ### 1. Optimistic Robust Linear Programming (`orlp`) -/

/-- The set of sign-vector vertices $\{v \in \mathbb{R}^p \mid \forall l,\, v_l \in
\{\bar{\alpha}, -\bar{\alpha}\}\}$ of the $\ell_\infty$ hypercube $\mathbb{B}_\infty(0;
\bar{\alpha})$. -/
def hypercubeVertices (p : ℕ) (αBar : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {v | ∀ l : Fin p, v l = αBar ∨ v l = -αBar}

/-- Definitional unfolding of `hypercubeVertices`. -/
theorem hypercubeVertices_def (p : ℕ) (αBar : ℝ) :
    hypercubeVertices p αBar = {v | ∀ l : Fin p, v l = αBar ∨ v l = -αBar} := by rfl

/-- Membership characterization for `hypercubeVertices`. -/
@[simp, grind =]
theorem mem_hypercubeVertices_iff {p : ℕ} {αBar : ℝ} {v : EuclideanSpace ℝ (Fin p)} :
    v ∈ hypercubeVertices p αBar ↔ ∀ l : Fin p, v l = αBar ∨ v l = -αBar := by rfl

/-- For $\bar{\alpha} > 0$, `hypercubeVertices p αBar` has exact cardinality $2^p$. -/
theorem orlp_ncard_hypercubeVertices (p : ℕ) {αBar : ℝ} (hα : 0 < αBar) :
    (hypercubeVertices p αBar).ncard = 2 ^ p := by
  let φ : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) :=
    fun b ↦ WithLp.toLp 2 (fun l ↦ if b l then αBar else -αBar)
  have hrange : Set.range φ = hypercubeVertices p αBar := by
    ext v
    simp only [Set.mem_range, mem_hypercubeVertices_iff]
    constructor
    · rintro ⟨b, rfl⟩ l
      by_cases h : b l <;> simp [φ, h]
    · intro hv
      refine ⟨fun l ↦ decide (v l = αBar), ?_⟩
      ext l
      rcases hv l with h | h
      · simp [φ, h]
      · have hne : -αBar ≠ αBar := by linarith
        simp [φ, h, hne]
  have hinj : Function.Injective φ := fun b₁ b₂ heq ↦ by
    ext l
    have hl := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v l) heq
    cases hb₁ : b₁ l <;> cases hb₂ : b₂ l
    · rfl
    · simp [φ, hb₁, hb₂] at hl; linarith
    · simp [φ, hb₁, hb₂] at hl; linarith
    · rfl
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]

/-- Quadratic expansion $\langle B(u + \delta), u + \delta \rangle = \langle Bu, u \rangle +
\langle 2 B\delta, u \rangle + \langle B\delta, \delta \rangle$ for symmetric $B$. -/
theorem orlp_quad_expand {p : ℕ} {B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hB : B.IsSymmetric) (u δ : EuclideanSpace ℝ (Fin p)) :
    ⟪B (u + δ), u + δ⟫_ℝ = ⟪B u, u⟫_ℝ + ⟪(2 : ℝ) • B δ, u⟫_ℝ + ⟪B δ, δ⟫_ℝ := by
  have hsym : ⟪B u, δ⟫_ℝ = ⟪B δ, u⟫_ℝ := (hB u δ).trans (real_inner_comm (B δ) u)
  simp only [map_add, inner_add_left, inner_add_right, real_inner_smul_left, hsym]
  ring

/-- For $\bar{\alpha} \ge 0$, the closed $\ell_\infty$ ball $\mathbb{B}_\infty(0; \bar{\alpha})$
coincides with the convex hull of `hypercubeVertices p αBar`. -/
theorem lpClosedBall_top_eq_convexHull_hypercubeVertices (p : ℕ) {αBar : ℝ} (hα : 0 ≤ αBar) :
    lpClosedBall ⊤ (0 : EuclideanSpace ℝ (Fin p)) αBar =
      convexHull ℝ (hypercubeVertices p αBar) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · induction p with
    | zero =>
      intro x _
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      exact subset_convexHull ℝ _ (fun l ↦ l.elim0)
    | succ p ih =>
      intro x hx
      rw [mem_lpClosedBall_top_iff hα] at hx
      let xHead : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun l ↦ x l.castSucc)
      have hxHead_mem : xHead ∈ lpClosedBall ⊤ (0 : EuclideanSpace ℝ (Fin p)) αBar := by
        rw [mem_lpClosedBall_top_iff hα]
        intro l
        simpa [xHead] using hx l.castSucc
      have hxHead_hull : xHead ∈ convexHull ℝ (hypercubeVertices p αBar) := ih hxHead_mem
      have hlift : ∀ sgn : ℝ, (sgn = αBar ∨ sgn = -αBar) →
          snocVec xHead sgn ∈ convexHull ℝ (hypercubeVertices (p + 1) αBar) := fun sgn hsgn ↦ by
        let S : Set (EuclideanSpace ℝ (Fin p)) :=
          {y | snocVec y sgn ∈ convexHull ℝ (hypercubeVertices (p + 1) αBar)}
        have hsub : hypercubeVertices p αBar ⊆ S := fun y hy ↦
          subset_convexHull ℝ _ fun k ↦
            Fin.lastCases (by simpa [snocVec] using hsgn) (fun l ↦ by simpa [snocVec] using hy l) k
        have hcvxS : Convex ℝ S := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
          have hcomb : snocVec (a • y₁ + b • y₂) sgn =
              a • snocVec y₁ sgn + b • snocVec y₂ sgn := by
            ext k
            refine Fin.lastCases ?_ (fun l ↦ ?_) k
            · simp only [snocVec_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              calc sgn = (a + b) * sgn := by rw [hab, one_mul]
                _ = a * sgn + b * sgn := add_mul a b sgn
            · simp [snocVec]
          change snocVec (a • y₁ + b • y₂) sgn ∈ convexHull ℝ (hypercubeVertices (p + 1) αBar)
          rw [hcomb]
          exact (convex_convexHull ℝ _ ) hy₁ hy₂ ha hb hab
        exact convexHull_min hsub hcvxS hxHead_hull
      have hlast_abs : |x (Fin.last p)| ≤ αBar := by simpa using hx (Fin.last p)
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hlast0 : x (Fin.last p) = 0 := abs_nonpos_iff.mp hlast_abs
        have hx_eq : x = snocVec xHead 0 := by
          ext k; refine Fin.lastCases ?_ (fun l ↦ ?_) k <;> simp [snocVec, xHead, hlast0]
        rw [hx_eq]
        exact hlift 0 (Or.inl rfl)
      · obtain ⟨hlo, hhi⟩ := abs_le.mp hlast_abs
        let a : ℝ := (x (Fin.last p) + αBar) / (2 * αBar)
        let b : ℝ := (αBar - x (Fin.last p)) / (2 * αBar)
        have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
        have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
        have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
        have hx_eq : x = a • snocVec xHead αBar + b • snocVec xHead (-αBar) := by
          ext k
          refine Fin.lastCases ?_ (fun l ↦ ?_) k
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, snocVec_last]
            dsimp [a, b]; field_simp; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, snocVec, Fin.snoc_castSucc]
            calc x l.castSucc = (a + b) * x l.castSucc := by rw [hab, one_mul]
              _ = a * xHead l + b * xHead l := by simp [xHead, add_mul]
        rw [hx_eq]
        exact (convex_convexHull ℝ _) (hlift αBar (Or.inl rfl)) (hlift (-αBar) (Or.inr rfl))
          ha hb hab
  · intro v hv
    rw [mem_lpClosedBall_top_iff hα]
    intro l
    rcases hv l with h | h <;> simp [h, abs_of_nonneg hα]
  · intro x hx y hy a b ha hb hab
    rw [mem_lpClosedBall_top_iff hα] at hx hy ⊢
    intro l
    simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc |a * x l + b * y l| ≤ |a * x l| + |b * y l| := abs_add_le _ _
      _ = a * |x l| + b * |y l| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * αBar + b * αBar := add_le_add (mul_le_mul_of_nonneg_left (hx l) ha)
          (mul_le_mul_of_nonneg_left (hy l) hb)
      _ = αBar := by rw [← add_mul, hab, one_mul]

/-- When $B$ is positive semidefinite (`B.IsPositive`), the perturbed budget function
$\delta \mapsto \langle B(u + \delta), u + \delta \rangle$ is convex on $\mathbb{R}^p$. -/
theorem orlp_convexOn_quad {p : ℕ} {B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hB : B.IsPositive) (u : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ (fun δ ↦ ⟪B (u + δ), u + δ⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let x' := u + x
  let y' := u + y
  have hcomb : u + (a • x + b • y) = a • x' + b • y' := by
    calc u + (a • x + b • y) = (a + b) • u + (a • x + b • y) := by rw [hab, one_smul]
      _ = a • x' + b • y' := by simp [x', y', add_smul, smul_add]; abel
  have hsym : ⟪B y', x'⟫_ℝ = ⟪B x', y'⟫_ℝ :=
    (hB.isSymmetric y' x').trans (real_inner_comm (B x') y')
  have hpsd : 0 ≤ ⟪B (x' - y'), x' - y'⟫_ℝ := hB.inner_nonneg_left (x' - y')
  have hexp_diff : ⟪B (x' - y'), x' - y'⟫_ℝ =
      ⟪B x', x'⟫_ℝ - 2 * ⟪B x', y'⟫_ℝ + ⟪B y', y'⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsym]; ring
  have hexp_comb : ⟪B (a • x' + b • y'), a • x' + b • y'⟫_ℝ =
      a ^ 2 * ⟪B x', x'⟫_ℝ + 2 * a * b * ⟪B x', y'⟫_ℝ + b ^ 2 * ⟪B y', y'⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym]; ring
  have hdiff_nonneg : 0 ≤ a * b * (⟪B x', x'⟫_ℝ - 2 * ⟪B x', y'⟫_ℝ + ⟪B y', y'⟫_ℝ) :=
    mul_nonneg (mul_nonneg ha hb) (hexp_diff ▸ hpsd)
  have halg : a * ⟪B x', x'⟫_ℝ + b * ⟪B y', y'⟫_ℝ -
      (a ^ 2 * ⟪B x', x'⟫_ℝ + 2 * a * b * ⟪B x', y'⟫_ℝ + b ^ 2 * ⟪B y', y'⟫_ℝ) =
      -(a + b - 1) * (a * ⟪B x', x'⟫_ℝ + b * ⟪B y', y'⟫_ℝ) +
        a * b * (⟪B x', x'⟫_ℝ - 2 * ⟪B x', y'⟫_ℝ + ⟪B y', y'⟫_ℝ) := by ring
  rw [hab, sub_self, neg_zero, zero_mul, zero_add] at halg
  change ⟪B (u + (a • x + b • y)), u + (a • x + b • y)⟫_ℝ ≤
    a * ⟪B x', x'⟫_ℝ + b * ⟪B y', y'⟫_ℝ
  rw [hcomb, hexp_comb]
  linarith

/-- **Hypercube vertex attainment**: for positive-semidefinite $B$ and $\bar{\alpha} \ge 0$, the
supremum of $\delta \mapsto \langle B(u + \delta), u + \delta \rangle$ over
$\mathbb{B}_\infty(0; \bar{\alpha})$ is attained at a sign-vector vertex in
`hypercubeVertices p αBar`. -/
theorem orlp_exists_vertex_isMaxOn_quad {p : ℕ}
    {B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)} (hB : B.IsPositive)
    (u : EuclideanSpace ℝ (Fin p)) {αBar : ℝ} (hα : 0 ≤ αBar) :
    ∃ vStar ∈ hypercubeVertices p αBar,
      IsMaxOn (fun δ ↦ ⟪B (u + δ), u + δ⟫_ℝ) (lpClosedBall ⊤ 0 αBar) vStar ∧
        sSup ((fun δ ↦ ⟪B (u + δ), u + δ⟫_ℝ) '' lpClosedBall ⊤ 0 αBar) =
          ⟪B (u + vStar), u + vStar⟫_ℝ := by
  let φ : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) :=
    fun b ↦ WithLp.toLp 2 (fun l ↦ if b l then αBar else -αBar)
  let q : EuclideanSpace ℝ (Fin p) → ℝ := fun δ ↦ ⟪B (u + δ), u + δ⟫_ℝ
  obtain ⟨bStar, _, hbMax⟩ :=
    Finset.exists_max_image Finset.univ (fun b ↦ q (φ b)) Finset.univ_nonempty
  let vStar := φ bStar
  have hvStar_vert : vStar ∈ hypercubeVertices p αBar := fun l ↦ by
    by_cases h : bStar l <;> simp [vStar, φ, h]
  have hv_le_vStar : ∀ v ∈ hypercubeVertices p αBar, q v ≤ q vStar := fun v hv ↦ by
    let bv : Fin p → Bool := fun l ↦ decide (v l = αBar)
    have hφbv : φ bv = v := by
      ext l
      rcases hv l with h | h
      · simp [φ, bv, h]
      · by_cases h0 : -αBar = αBar
        · simp [φ, bv, h, h0]
        · simp [φ, bv, h, h0]
    simpa [vStar, hφbv] using hbMax bv (Finset.mem_univ bv)
  have hball_eq := lpClosedBall_top_eq_convexHull_hypercubeVertices p hα
  have hmax : IsMaxOn q (lpClosedBall ⊤ 0 αBar) vStar := fun δ hδ ↦ by
    rw [hball_eq] at hδ
    obtain ⟨v, hv, hle⟩ :=
      (orlp_convexOn_quad hB u).exists_ge_of_mem_convexHull (Set.subset_univ _) hδ
    exact hle.trans (hv_le_vStar v hv)
  have hvStar_ball : vStar ∈ lpClosedBall ⊤ 0 αBar := by
    rw [hball_eq]; exact subset_convexHull ℝ _ hvStar_vert
  have hbdd : BddAbove (q '' lpClosedBall ⊤ 0 αBar) := ⟨q vStar, by
    rintro _ ⟨δ, hδ, rfl⟩; exact hmax hδ⟩
  have hsup : sSup (q '' lpClosedBall ⊤ 0 αBar) = q vStar :=
    le_antisymm (csSup_le ⟨q vStar, ⟨vStar, hvStar_ball, rfl⟩⟩
      (by rintro _ ⟨δ, hδ, rfl⟩; exact hmax hδ))
      (le_csSup hbdd ⟨vStar, hvStar_ball, rfl⟩)
  exact ⟨vStar, hvStar_vert, hmax, hsup⟩

/-- Any nonempty sampled family $\Delta : \mathrm{Fin}\,m \to \mathbb{B}_\infty(0; \bar{\alpha})$
under-approximates the worst-case robust quadratic budget. -/
theorem orlp_sup_sample_le_sSup {p m : ℕ} [NeZero m]
    {B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)} (hB : B.IsPositive)
    (u : EuclideanSpace ℝ (Fin p)) {αBar : ℝ} (hα : 0 ≤ αBar)
    {Δ : Fin m → EuclideanSpace ℝ (Fin p)} (hΔ : ∀ j, Δ j ∈ lpClosedBall ⊤ 0 αBar) :
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪B (u + Δ j), u + Δ j⟫_ℝ) ≤
      sSup ((fun δ ↦ ⟪B (u + δ), u + δ⟫_ℝ) '' lpClosedBall ⊤ 0 αBar) := by
  obtain ⟨vStar, _, hmax, hsup⟩ := orlp_exists_vertex_isMaxOn_quad hB u hα
  rw [hsup]
  exact Finset.sup'_le _ _ fun j _ ↦ hmax (hΔ j)

/-- When the sampled family $\Delta : \mathrm{Fin}\,m \to \mathbb{B}_\infty(0; \bar{\alpha})$
covers `hypercubeVertices p αBar`, the finite sample maximum equals the exact robust supremum over
$\mathbb{B}_\infty(0; \bar{\alpha})$. -/
theorem orlp_sup_sample_eq_sSup_of_subset {p m : ℕ} [NeZero m]
    {B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)} (hB : B.IsPositive)
    (u : EuclideanSpace ℝ (Fin p)) {αBar : ℝ} (hα : 0 ≤ αBar)
    {Δ : Fin m → EuclideanSpace ℝ (Fin p)} (hΔ : ∀ j, Δ j ∈ lpClosedBall ⊤ 0 αBar)
    (hvert : hypercubeVertices p αBar ⊆ Set.range Δ) :
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪B (u + Δ j), u + Δ j⟫_ℝ) =
      sSup ((fun δ ↦ ⟪B (u + δ), u + δ⟫_ℝ) '' lpClosedBall ⊤ 0 αBar) := by
  refine le_antisymm (orlp_sup_sample_le_sSup hB u hα hΔ) ?_
  obtain ⟨vStar, hvStar, _, hsup⟩ := orlp_exists_vertex_isMaxOn_quad hB u hα
  obtain ⟨jStar, hjStar⟩ := hvert hvStar
  rw [hsup, ← hjStar]
  exact Finset.le_sup' (fun j ↦ ⟪B (u + Δ j), u + Δ j⟫_ℝ) (Finset.mem_univ jStar)

/-- Minimum-structured `(MS)` translation of the Optimistic Robust LP on $\mathbb{R}^{p + 1}$,
splitting $x \in \mathbb{R}^{p + 1}$ into $u = (x_0, \dots, x_{p - 1}) \in \mathbb{R}^p$ and
$\eta = x_p \in \mathbb{R}$. -/
@[expose]
noncomputable def orlpMSProblem {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) (R : ℝ)
    (Δ : Fin m → EuclideanSpace ℝ (Fin p)) : MSProblem (p + 1) n m where
  baseSet := {x | (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc) ∈ U ∧
    ⟪B (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc),
      WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ ≤ x (Fin.last p)}
  piece i x := ⟪β i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ + γ i
  constraint j x := x (Fin.last p) +
    ⟪(2 : ℝ) • B (Δ j), WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ +
    ⟪B (Δ j), Δ j⟫_ℝ - R

/-- Base set of `orlpMSProblem`. -/
theorem orlpMSProblem_baseSet {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) (R : ℝ)
    (Δ : Fin m → EuclideanSpace ℝ (Fin p)) :
    (orlpMSProblem U β γ B R Δ).baseSet =
      {x | (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc) ∈ U ∧
        ⟪B (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc),
          WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ ≤ x (Fin.last p)} := by rfl

/-- Piece evaluation of `orlpMSProblem`. -/
theorem orlpMSProblem_piece {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) (R : ℝ)
    (Δ : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin n) (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (orlpMSProblem U β γ B R Δ).piece i x =
      ⟪β i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ + γ i := by rfl

/-- Constraint evaluation of `orlpMSProblem`. -/
theorem orlpMSProblem_constraint {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) (R : ℝ)
    (Δ : Fin m → EuclideanSpace ℝ (Fin p)) (j : Fin m) (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (orlpMSProblem U β γ B R Δ).constraint j x =
      x (Fin.last p) +
        ⟪(2 : ℝ) • B (Δ j), WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ +
        ⟪B (Δ j), Δ j⟫_ℝ - R := by rfl

/-- Every objective piece of `orlpMSProblem` is continuous and affine (hence convex) on
$\mathbb{R}^{p + 1}$. -/
theorem hasConvexContinuousPieces_orlpMSProblem {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) (R : ℝ)
    (Δ : Fin m → EuclideanSpace ℝ (Fin p)) :
    HasConvexContinuousPieces (orlpMSProblem U β γ B R Δ) := by
  rw [hasConvexContinuousPieces_iff]
  intro i
  let L : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := (innerSL ℝ (β i)).comp (headProjCLM p)
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · exact (L.continuous.add continuous_const).continuousOn
  · exact convexOn_univ_affine L (γ i)

/-- **Exact optimal-value equivalence for Optimistic Robust LP**: when $n \ge 1$ and $B$ is
symmetric, `(orlpMSProblem U β γ B R Δ).optVal` equals the optimal value of minimizing
$\min_{i \in [n]} (\langle \beta^{(i)}, u \rangle + \gamma^{(i)})$ over $u \in \mathcal{U}$ subject
to $\langle B(u + \Delta^{(j)}), u + \Delta^{(j)} \rangle \le R$ for all $j \in [m]$. -/
theorem orlpMSProblem_optVal_eq {p n m : ℕ} [NeZero n] (U : Set (EuclideanSpace ℝ (Fin p)))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    {B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)} (hB : B.IsSymmetric) (R : ℝ)
    (Δ : Fin m → EuclideanSpace ℝ (Fin p)) :
    (orlpMSProblem U β γ B R Δ).optVal =
      ⨅ u ∈ {u ∈ U | ∀ j : Fin m, ⟪B (u + Δ j), u + Δ j⟫_ℝ ≤ R},
        ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟪β i, u⟫_ℝ + γ i : ℝ) : EReal) := by
  rw [(orlpMSProblem U β γ B R Δ).optVal_eq_iInf_fullFeasible]
  refine le_antisymm (le_iInf₂ fun u ⟨huU, huR⟩ ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · let x : EuclideanSpace ℝ (Fin (p + 1)) := snocVec u ⟪B u, u⟫_ℝ
    have hxFeas : x ∈ (orlpMSProblem U β γ B R Δ).fullFeasible := by
      rw [MSProblem.mem_fullFeasible_iff]
      refine ⟨⟨by simpa [orlpMSProblem, x] using huU, by simp [x]⟩, fun j ↦ ?_⟩
      simp only [orlpMSProblem, x, headProj_snocVec, snocVec_last]
      linarith [huR j, orlp_quad_expand hB u (Δ j)]
    have hval : (orlpMSProblem U β γ B R Δ).minPiece x =
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ⟪β i, u⟫_ℝ + γ i) := by
      simp [MSProblem.minPiece_def, orlpMSProblem, x]
    exact hval ▸ iInf₂_le x hxFeas
  · rw [MSProblem.mem_fullFeasible_iff] at hx
    obtain ⟨⟨huU, hη⟩, hc⟩ := hx
    let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun l ↦ x l.castSucc)
    have huFeas : u ∈ {u ∈ U | ∀ j : Fin m, ⟪B (u + Δ j), u + Δ j⟫_ℝ ≤ R} := by
      refine ⟨huU, fun j ↦ ?_⟩
      have hcj : x (Fin.last p) + ⟪(2 : ℝ) • B (Δ j), u⟫_ℝ + ⟪B (Δ j), Δ j⟫_ℝ - R ≤ 0 := hc j
      have hBu : ⟪B u, u⟫_ℝ ≤ x (Fin.last p) := hη
      linarith [orlp_quad_expand hB u (Δ j)]
    have hval : (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟪β i, u⟫_ℝ + γ i) =
        (orlpMSProblem U β γ B R Δ).minPiece x := by rw [MSProblem.minPiece_def]; rfl
    exact hval ▸ iInf₂_le u huFeas

/-- Symmetric perturbation mean identity: for any affine piece $u \mapsto \langle \beta, u \rangle +
\gamma$ and any perturbation $\delta \in \mathbb{R}^p$, averaging over $+\delta$ and $-\delta$
preserves the nominal affine cost $\langle \beta, u \rangle + \gamma$. -/
theorem orlp_affine_perturbation_symm_mean {p : ℕ} (β u δ : EuclideanSpace ℝ (Fin p)) (γ : ℝ) :
    ((⟪β, u + δ⟫_ℝ + γ) + (⟪β, u - δ⟫_ℝ + γ)) / 2 = ⟪β, u⟫_ℝ + γ := by
  rw [inner_add_right, inner_sub_right]; ring

/-- **Nominal Optimistic LP specialization**: with a single zero perturbation $\Delta^{(0)} = 0$,
`(orlpMSProblem U β γ B R (fun _ : Fin 1 ↦ 0)).optVal` equals the nominal optimal value of
minimizing $\min_{i \in [n]} (\langle \beta^{(i)}, u \rangle + \gamma^{(i)})$ over $u \in
\mathcal{U}$ subject to $\langle Bu, u \rangle \le R$. -/
theorem orlpMSProblem_nominal_optVal_eq {p n : ℕ} [NeZero n] (U : Set (EuclideanSpace ℝ (Fin p)))
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    {B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)} (hB : B.IsSymmetric) (R : ℝ) :
    (orlpMSProblem U β γ B R (fun _ : Fin 1 ↦ 0)).optVal =
      ⨅ u ∈ {u ∈ U | ⟪B u, u⟫_ℝ ≤ R},
        ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟪β i, u⟫_ℝ + γ i : ℝ) : EReal) := by
  rw [orlpMSProblem_optVal_eq U β γ hB R (fun _ : Fin 1 ↦ 0)]
  have hset : {u ∈ U | ∀ _ : Fin 1, ⟪B (u + 0), u + 0⟫_ℝ ≤ R} = {u ∈ U | ⟪B u, u⟫_ℝ ≤ R} := by
    ext u; simp
  rw [hset]

/-- When $B$ is positive semidefinite and the sampled perturbations $\Delta$ lie in
$\mathbb{B}_\infty(0; \bar{\alpha})$ and cover `hypercubeVertices p αBar`,
`(orlpMSProblem U β γ B R Δ).optVal` equals the exact robust counterpart optimal value over
$\mathbb{B}_\infty(0; \bar{\alpha})$. -/
theorem orlpMSProblem_optVal_eq_robust {p n m : ℕ} [NeZero n]
    (U : Set (EuclideanSpace ℝ (Fin p))) (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    {B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)} (hB : B.IsPositive) (R : ℝ)
    {αBar : ℝ} (hα : 0 ≤ αBar) {Δ : Fin m → EuclideanSpace ℝ (Fin p)}
    (hΔ : ∀ j, Δ j ∈ lpClosedBall ⊤ 0 αBar) (hvert : hypercubeVertices p αBar ⊆ Set.range Δ) :
    (orlpMSProblem U β γ B R Δ).optVal =
      ⨅ u ∈ {u ∈ U | ∀ δ ∈ lpClosedBall ⊤ 0 αBar, ⟪B (u + δ), u + δ⟫_ℝ ≤ R},
        ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟪β i, u⟫_ℝ + γ i : ℝ) : EReal) := by
  rw [orlpMSProblem_optVal_eq U β γ hB.isSymmetric R Δ]
  have hset : {u ∈ U | ∀ j : Fin m, ⟪B (u + Δ j), u + Δ j⟫_ℝ ≤ R} =
      {u ∈ U | ∀ δ ∈ lpClosedBall ⊤ 0 αBar, ⟪B (u + δ), u + δ⟫_ℝ ≤ R} := by
    ext u
    simp only [Set.mem_sep_iff, and_congr_right_iff]
    intro _
    constructor
    · intro hj δ hδ
      obtain ⟨vStar, hvStar, hmax, _⟩ := orlp_exists_vertex_isMaxOn_quad hB u hα
      obtain ⟨jStar, hjStar⟩ := hvert hvStar
      exact (hmax hδ).trans (hjStar ▸ hj jStar)
    · exact fun hball j ↦ hball (Δ j) (hΔ j)
  rw [hset]

/-! ### 2. Sum of Minimum-of-Convex (`SMC`) and $\lambda$-Truncated Convex Problems -/

/-- Scoped `NeZero` synthesis for a finite product of nonzero component counts $\prod_s n_s$. -/
scoped instance smcProdNeZero {N : ℕ} (ns : Fin N → ℕ) [∀ s, NeZero (ns s)] :
    NeZero (∏ s, ns s) :=
  ⟨(Finset.prod_pos fun s _ ↦ NeZero.pos (ns s)).ne'⟩

/-- Canonical bijection between tuple selections $\sigma \in \prod_{s : \mathrm{Fin}\,N}
\mathrm{Fin}(n_s)$ and piece indices $\mathrm{Fin}(\prod_s n_s)$. -/
noncomputable def smcIndexEquiv {N : ℕ} (ns : Fin N → ℕ) :
    (∀ s : Fin N, Fin (ns s)) ≃ Fin (∏ s, ns s) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Minimum-structured `(MS)` reformulation of the Sum of Minimum-of-Convex (`SMC`) problem on
$\mathbb{R}^d$ with $\prod_{s=1}^N n_s$ pieces and $m = 0$ constraints. -/
@[expose]
noncomputable def smcMSProblem {d N : ℕ} (ns : Fin N → ℕ)
    (h : (s : Fin N) → Fin (ns s) → EuclideanSpace ℝ (Fin d) → ℝ) :
    MSProblem d (∏ s, ns s) 0 where
  baseSet := Set.univ
  piece i x := (N : ℝ)⁻¹ * ∑ s : Fin N, h s ((smcIndexEquiv ns).symm i s) x
  constraint := Fin.elim0

/-- Base set of `smcMSProblem`. -/
theorem smcMSProblem_baseSet {d N : ℕ} (ns : Fin N → ℕ)
    (h : (s : Fin N) → Fin (ns s) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (smcMSProblem ns h).baseSet = Set.univ := by rfl

/-- Piece evaluation of `smcMSProblem`. -/
theorem smcMSProblem_piece {d N : ℕ} (ns : Fin N → ℕ)
    (h : (s : Fin N) → Fin (ns s) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin (∏ s, ns s)) (x : EuclideanSpace ℝ (Fin d)) :
    (smcMSProblem ns h).piece i x =
      (N : ℝ)⁻¹ * ∑ s : Fin N, h s ((smcIndexEquiv ns).symm i s) x := by rfl

/-- Constraint evaluation of `smcMSProblem`. -/
theorem smcMSProblem_constraint {d N : ℕ} (ns : Fin N → ℕ)
    (h : (s : Fin N) → Fin (ns s) → EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin 0) (x : EuclideanSpace ℝ (Fin d)) :
    (smcMSProblem ns h).constraint j x = Fin.elim0 j := Fin.elim0 j

/-- **Pointwise equivalence for `SMC`**: for any $N \in \mathbb{N}$ and $n_s \ge 1$,
$N^{-1} \sum_{s=1}^N \min_{l \in [n_s]} h_l^{(s)}(x) =
(\mathrm{smcMSProblem}\,n_s\,h).\mathrm{minPiece}\,x$. -/
theorem smcMSProblem_minPiece_eq {d N : ℕ} (ns : Fin N → ℕ) [∀ s, NeZero (ns s)]
    (h : (s : Fin N) → Fin (ns s) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (N : ℝ)⁻¹ * (∑ s : Fin N, Finset.univ.inf' Finset.univ_nonempty (fun l ↦ h s l x)) =
      (smcMSProblem ns h).minPiece x := by
  refine le_antisymm ?_ ?_
  · rw [MSProblem.le_minPiece_iff]
    intro i
    dsimp [smcMSProblem]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
    exact Finset.inf'_le (fun l ↦ h s l x) (Finset.mem_univ _)
  · choose σ _ hσ using fun s : Fin N ↦
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun l : Fin (ns s) ↦ h s l x)
    let iStar : Fin (∏ s, ns s) := smcIndexEquiv ns σ
    calc (smcMSProblem ns h).minPiece x ≤ (smcMSProblem ns h).piece iStar x :=
          (smcMSProblem ns h).minPiece_le_piece iStar x
      _ = (N : ℝ)⁻¹ * ∑ s : Fin N, Finset.univ.inf' Finset.univ_nonempty (fun l ↦ h s l x) := by
          simp [smcMSProblem, iStar, hσ]

/-- **Optimal-value equivalence for `SMC`**: for any $N \in \mathbb{N}$ and $n_s \ge 1$,
`(smcMSProblem ns h).optVal` equals the global infimum of
$N^{-1} \sum_{s=1}^N \min_{l \in [n_s]} h_l^{(s)}(x)$ over $\mathbb{R}^d$. -/
theorem smcMSProblem_optVal_eq {d N : ℕ} (ns : Fin N → ℕ) [∀ s, NeZero (ns s)]
    (h : (s : Fin N) → Fin (ns s) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (smcMSProblem ns h).optVal =
      ⨅ x : EuclideanSpace ℝ (Fin d),
        (((N : ℝ)⁻¹ * ∑ s : Fin N,
          Finset.univ.inf' Finset.univ_nonempty (fun l ↦ h s l x) : ℝ) : EReal) := by
  have hfeas : (smcMSProblem ns h).fullFeasible = Set.univ := by
    ext x; simp [MSProblem.mem_fullFeasible_iff, smcMSProblem]
  rw [(smcMSProblem ns h).optVal_eq_iInf_fullFeasible, hfeas, iInf_univ]
  exact iInf_congr fun x ↦ by rw [smcMSProblem_minPiece_eq]

/-- When all component losses $h_l^{(s)}$ are continuous and convex on $\mathbb{R}^d$,
`smcMSProblem ns h` satisfies `HasConvexContinuousPieces`. -/
theorem hasConvexContinuousPieces_smcMSProblem {d N : ℕ} (ns : Fin N → ℕ)
    {h : (s : Fin N) → Fin (ns s) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ∀ s l, Continuous (h s l)) (hcvx : ∀ s l, ConvexOn ℝ Set.univ (h s l)) :
    HasConvexContinuousPieces (smcMSProblem ns h) := by
  rw [hasConvexContinuousPieces_iff]
  intro i
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · dsimp [smcMSProblem]
    exact (continuous_const.mul
      (continuous_finset_sum_euclid Finset.univ fun s _ ↦ hcont s _)).continuousOn
  · dsimp [smcMSProblem]
    exact (convexOn_finset_sum_euclid Finset.univ
      fun s _ ↦ hcvx s ((smcIndexEquiv ns).symm i s)).smul (by positivity)

/-- Canonical bijection between subsets $I \subseteq \mathrm{Fin}\,N$ and piece indices
$\mathrm{Fin}(2^N)$. -/
noncomputable def truncCvxIndexEquiv (N : ℕ) : Finset (Fin N) ≃ Fin (2 ^ N) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Minimum-structured `(MS)` reformulation of the $\lambda$-truncated convex loss problem on
$\mathbb{R}^d$ with $2^N$ subset pieces and $m = 0$ constraints. -/
@[expose]
noncomputable def truncCvxMSProblem {d N : ℕ} (h₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) : MSProblem d (2 ^ N) 0 where
  baseSet := Set.univ
  piece i x :=
    let I := (truncCvxIndexEquiv N).symm i
    (N : ℝ)⁻¹ * ((∑ s ∈ I, h₁ s x) + ∑ s ∈ Finset.univ \ I, lam s)
  constraint := Fin.elim0

/-- Base set of `truncCvxMSProblem`. -/
theorem truncCvxMSProblem_baseSet {d N : ℕ} (h₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) : (truncCvxMSProblem h₁ lam).baseSet = Set.univ := by rfl

/-- Piece evaluation of `truncCvxMSProblem`. -/
theorem truncCvxMSProblem_piece {d N : ℕ} (h₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) (i : Fin (2 ^ N)) (x : EuclideanSpace ℝ (Fin d)) :
    (truncCvxMSProblem h₁ lam).piece i x =
      let I := (truncCvxIndexEquiv N).symm i
      (N : ℝ)⁻¹ * ((∑ s ∈ I, h₁ s x) + ∑ s ∈ Finset.univ \ I, lam s) := by rfl

/-- Constraint evaluation of `truncCvxMSProblem`. -/
theorem truncCvxMSProblem_constraint {d N : ℕ} (h₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) (j : Fin 0) (x : EuclideanSpace ℝ (Fin d)) :
    (truncCvxMSProblem h₁ lam).constraint j x = Fin.elim0 j := Fin.elim0 j

private lemma truncCvx_sum_eq_ite {d N : ℕ} (h₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) (I : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ s ∈ I, h₁ s x) + (∑ s ∈ Finset.univ \ I, lam s) =
      ∑ s : Fin N, if s ∈ I then h₁ s x else lam s := by
  classical
  have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
  have hunion : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (by simp)
  calc (∑ s ∈ I, h₁ s x) + (∑ s ∈ Finset.univ \ I, lam s)
      = (∑ s ∈ I, if s ∈ I then h₁ s x else lam s) +
          ∑ s ∈ Finset.univ \ I, if s ∈ I then h₁ s x else lam s := by
          congr 1
          · exact Finset.sum_congr rfl fun s hs ↦ by simp [hs]
          · exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_sdiff.mp hs).2]
    _ = ∑ s ∈ I ∪ (Finset.univ \ I), if s ∈ I then h₁ s x else lam s :=
        (Finset.sum_union hdisj).symm
    _ = ∑ s : Fin N, if s ∈ I then h₁ s x else lam s := by rw [hunion]

/-- **Pointwise equivalence for $\lambda$-truncated convex losses**: for any $N \in \mathbb{N}$,
$N^{-1} \sum_{s=1}^N \min\{h_1^{(s)}(x), \lambda^{(s)}\} =
(\mathrm{truncCvxMSProblem}\,h_1\,\lambda).\mathrm{minPiece}\,x$. -/
theorem truncCvxMSProblem_minPiece_eq {d N : ℕ}
    (h₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (N : ℝ)⁻¹ * (∑ s : Fin N, min (h₁ s x) (lam s)) =
      (truncCvxMSProblem h₁ lam).minPiece x := by
  classical
  refine le_antisymm ?_ ?_
  · rw [MSProblem.le_minPiece_iff]
    intro i
    dsimp [truncCvxMSProblem]
    rw [truncCvx_sum_eq_ite]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  · let IStar : Finset (Fin N) := Finset.univ.filter fun s ↦ h₁ s x ≤ lam s
    let iStar : Fin (2 ^ N) := truncCvxIndexEquiv N IStar
    calc (truncCvxMSProblem h₁ lam).minPiece x ≤ (truncCvxMSProblem h₁ lam).piece iStar x :=
          (truncCvxMSProblem h₁ lam).minPiece_le_piece iStar x
      _ = (N : ℝ)⁻¹ * (∑ s : Fin N, min (h₁ s x) (lam s)) := by
          dsimp [truncCvxMSProblem, iStar]
          rw [Equiv.symm_apply_apply, truncCvx_sum_eq_ite]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hs : h₁ s x ≤ lam s
          · simp [IStar, hs]
          · simp [IStar, hs, le_of_not_ge hs]

/-- **Optimal-value equivalence for $\lambda$-truncated convex losses**: for any $N \in \mathbb{N}$,
`(truncCvxMSProblem h₁ lam).optVal` equals the global infimum of
$N^{-1} \sum_{s=1}^N \min\{h_1^{(s)}(x), \lambda^{(s)}\}$ over $\mathbb{R}^d$. -/
theorem truncCvxMSProblem_optVal_eq {d N : ℕ}
    (h₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) :
    (truncCvxMSProblem h₁ lam).optVal =
      ⨅ x : EuclideanSpace ℝ (Fin d),
        (((N : ℝ)⁻¹ * ∑ s : Fin N, min (h₁ s x) (lam s) : ℝ) : EReal) := by
  have hfeas : (truncCvxMSProblem h₁ lam).fullFeasible = Set.univ := by
    ext x; simp [MSProblem.mem_fullFeasible_iff, truncCvxMSProblem]
  rw [(truncCvxMSProblem h₁ lam).optVal_eq_iInf_fullFeasible, hfeas, iInf_univ]
  exact iInf_congr fun x ↦ by rw [truncCvxMSProblem_minPiece_eq]

/-- When all component losses $h_1^{(s)}$ are continuous and convex on $\mathbb{R}^d$,
`truncCvxMSProblem h₁ lam` satisfies `HasConvexContinuousPieces`. -/
theorem hasConvexContinuousPieces_truncCvxMSProblem {d N : ℕ}
    {h₁ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (lam : Fin N → ℝ)
    (hcont : ∀ s, Continuous (h₁ s)) (hcvx : ∀ s, ConvexOn ℝ Set.univ (h₁ s)) :
    HasConvexContinuousPieces (truncCvxMSProblem h₁ lam) := by
  rw [hasConvexContinuousPieces_iff]
  intro i
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · dsimp [truncCvxMSProblem]
    exact (continuous_const.mul
      ((continuous_finset_sum_euclid _ fun s _ ↦ hcont s).add continuous_const)).continuousOn
  · dsimp [truncCvxMSProblem]
    exact ((convexOn_finset_sum_euclid _ fun s _ ↦ hcvx s).add
      (convexOn_const _ convex_univ)).smul (by positivity)

/-! ### 3. 1D Toy Nonconvex Constrained Benchmark (`toy1D`) -/

/-- The 1D nonconvex constrained benchmark `MSProblem 1 4 3` on $\mathcal{X} = \mathbb{R}$ with
convex pieces $f^{(0)}(x) = \frac{1}{10}(x_0 - 1)^2$,
$f^{(1)}(x) = \max(x_0 - 2, -2 x_0) - 1$, $f^{(2)}(x) = 1 + \exp(x_0 / 5)$,
$f^{(3)}(x) = 10 (x_0 + 4)^2$, and constraints $c^{(0)}(x) = 3 / 2 - x_0^2$,
$c^{(1)}(x) = x_0 - 5$, $c^{(2)}(x) = -x_0 - 5$. -/
@[expose]
noncomputable def toy1DMSProblem : MSProblem 1 4 3 where
  baseSet := Set.univ
  piece i x := match i with
    | ⟨0, _⟩ => (1 / 10 : ℝ) * (x 0 - 1) ^ 2
    | ⟨1, _⟩ => max (x 0 - 2) (-2 * x 0) - 1
    | ⟨2, _⟩ => 1 + Real.exp (x 0 / 5)
    | ⟨3, _⟩ => 10 * (x 0 + 4) ^ 2
  constraint j x := match j with
    | ⟨0, _⟩ => (3 / 2 : ℝ) - (x 0) ^ 2
    | ⟨1, _⟩ => x 0 - 5
    | ⟨2, _⟩ => -x 0 - 5

/-- Base set of `toy1DMSProblem`. -/
theorem toy1DMSProblem_baseSet : toy1DMSProblem.baseSet = Set.univ := by rfl

/-- Piece evaluation of `toy1DMSProblem`. -/
theorem toy1DMSProblem_piece (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    toy1DMSProblem.piece i x = match i with
      | ⟨0, _⟩ => (1 / 10 : ℝ) * (x 0 - 1) ^ 2
      | ⟨1, _⟩ => max (x 0 - 2) (-2 * x 0) - 1
      | ⟨2, _⟩ => 1 + Real.exp (x 0 / 5)
      | ⟨3, _⟩ => 10 * (x 0 + 4) ^ 2 := by rfl

/-- Constraint evaluation of `toy1DMSProblem`. -/
theorem toy1DMSProblem_constraint (j : Fin 3) (x : EuclideanSpace ℝ (Fin 1)) :
    toy1DMSProblem.constraint j x = match j with
      | ⟨0, _⟩ => (3 / 2 : ℝ) - (x 0) ^ 2
      | ⟨1, _⟩ => x 0 - 5
      | ⟨2, _⟩ => -x 0 - 5 := by rfl

/-- Unique global minimizer $x^* = \sqrt{3 / 2} \cdot e_0 \in \mathbb{R}^1$ of `toy1DMSProblem`. -/
noncomputable def toy1DXStar : EuclideanSpace ℝ (Fin 1) :=
  Real.sqrt (3 / 2) • EuclideanSpace.single 0 1

@[simp]
private lemma toy1DXStar_zero : toy1DXStar 0 = Real.sqrt (3 / 2) := by
  simp [toy1DXStar]

private lemma convexOn_univ_shifted_sq {d : ℕ} (k : Fin d) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x k + c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid : a * x k + b * y k + c = a * (x k + c) + b * (y k + c) := by
    calc a * x k + b * y k + c = a * x k + b * y k + (a + b) * c := by rw [hab, one_mul]
      _ = a * (x k + c) + b * (y k + c) := by ring
  have hdiff : 0 ≤ a * b * ((x k + c) - (y k + c)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h1 : (a * (x k + c) + b * (y k + c)) ^ 2 =
      (a + b) * (a * (x k + c) ^ 2 + b * (y k + c) ^ 2) -
        a * b * ((x k + c) - (y k + c)) ^ 2 := by ring
  rw [hid]; rw [hab, one_mul] at h1; linarith

/-- All four objective pieces of `toy1DMSProblem` are continuous and convex on $\mathbb{R}^1$. -/
theorem hasConvexContinuousPieces_toy1DMSProblem : HasConvexContinuousPieces toy1DMSProblem := by
  rw [hasConvexContinuousPieces_iff]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  intro i
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · fin_cases i
    · exact (continuous_const.mul ((proj0.continuous.sub continuous_const).pow 2)).continuousOn
    · exact (((proj0.continuous.sub continuous_const).max
        (continuous_const.mul proj0.continuous)).sub continuous_const).continuousOn
    · exact (continuous_const.add
        (Real.continuous_exp.comp (proj0.continuous.div_const 5))).continuousOn
    · exact (continuous_const.mul ((proj0.continuous.add continuous_const).pow 2)).continuousOn
  · fin_cases i
    · have hsq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2) := by
        simpa [sub_eq_add_neg] using convexOn_univ_shifted_sq (0 : Fin 1) (-1)
      exact hsq.smul (by norm_num)
    · have h1 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 2) := by
        simpa [proj0, sub_eq_add_neg] using convexOn_univ_affine proj0 (-2)
      have h2 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -2 * x 0) := by
        simpa [proj0] using convexOn_univ_affine ((-2 : ℝ) • proj0) 0
      have hsub : (fun x : EuclideanSpace ℝ (Fin 1) ↦ max (x 0 - 2) (-2 * x 0) - 1) =
          fun x ↦ max (x 0 - 2) (-2 * x 0) + (-1) := by ext x; ring
      dsimp [toy1DMSProblem]
      rw [hsub]
      exact (h1.sup h2).add (convexOn_const (-1) convex_univ)
    · have hexp : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (x 0 / 5)) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        have hce := convexOn_exp.2 (Set.mem_univ (x 0 / 5)) (Set.mem_univ (y 0 / 5)) ha hb hab
        have hlin : (a • x + b • y) 0 / 5 = a * (x 0 / 5) + b * (y 0 / 5) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        change Real.exp ((a • x + b • y) 0 / 5) ≤ a * Real.exp (x 0 / 5) + b * Real.exp (y 0 / 5)
        rw [hlin]; exact hce
      exact (convexOn_const 1 convex_univ).add hexp
    · exact (convexOn_univ_shifted_sq (0 : Fin 1) 4).smul (by norm_num)

/-- In `toy1DMSProblem`, constraints `1` and `2` are convex on $\mathbb{R}^1$, whereas constraint
`0` ($3 / 2 - x_0^2$) is not convex on $\mathbb{R}^1$. -/
theorem toy1DMSProblem_constraint_convex_and_not_convex :
    ConvexOn ℝ Set.univ (toy1DMSProblem.constraint 1) ∧
      ConvexOn ℝ Set.univ (toy1DMSProblem.constraint 2) ∧
      ¬ ConvexOn ℝ Set.univ (toy1DMSProblem.constraint 0) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨?_, ?_, fun hcvx ↦ ?_⟩
  · simpa [toy1DMSProblem, proj0, sub_eq_add_neg] using convexOn_univ_affine proj0 (-5)
  · simpa [toy1DMSProblem, proj0, sub_eq_add_neg] using convexOn_univ_affine (-proj0) (-5)
  · let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    have hmid := hcvx.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    dsimp [toy1DMSProblem, x, y] at hmid
    norm_num at hmid

/-- Exact effective domain of `toy1DMSProblem.obj`:
$\mathrm{dom}\,F = \{x \mid x_0 \in [-5, -\sqrt{3/2}] \cup [\sqrt{3/2}, 5]\}$. -/
theorem effDom_toy1DMSProblem_obj :
    effDom toy1DMSProblem.obj =
      {x | x 0 ∈ Set.Icc (-5) (-Real.sqrt (3 / 2)) ∪ Set.Icc (Real.sqrt (3 / 2)) 5} := by
  rw [toy1DMSProblem.effDom_obj]
  ext x
  have hdom : (∀ j : Fin 3, toy1DMSProblem.constraint j x ≤ 0) ↔
      (3 / 2 : ℝ) - (x 0) ^ 2 ≤ 0 ∧ x 0 - 5 ≤ 0 ∧ -x 0 - 5 ≤ 0 := by
    constructor
    · intro h
      exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩⟩
    · rintro ⟨h0, h1, h2⟩ j
      fin_cases j <;> assumption
  rw [MSProblem.mem_fullDom_iff, hdom]
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
  have hsq_iff : (3 / 2 : ℝ) - (x 0) ^ 2 ≤ 0 ↔
      x 0 ≤ -Real.sqrt (3 / 2) ∨ Real.sqrt (3 / 2) ≤ x 0 := by
    have hs_nonneg : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
    have hs_sq : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    calc (3 / 2 : ℝ) - (x 0) ^ 2 ≤ 0 ↔ (Real.sqrt (3 / 2)) ^ 2 ≤ (x 0) ^ 2 := by
          rw [hs_sq]; constructor <;> intro h <;> linarith
      _ ↔ |Real.sqrt (3 / 2)| ≤ |x 0| := sq_le_sq
      _ ↔ Real.sqrt (3 / 2) ≤ |x 0| := by rw [abs_of_nonneg hs_nonneg]
      _ ↔ x 0 ≤ -Real.sqrt (3 / 2) ∨ Real.sqrt (3 / 2) ≤ x 0 := by
          rw [le_abs', or_comm]
  rw [hsq_iff]
  constructor
  · rintro ⟨h1 | h2, h3, h4⟩
    · exact Or.inl ⟨by linarith, h1⟩
    · exact Or.inr ⟨h2, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hs : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
      exact ⟨Or.inl h2, by linarith, by linarith⟩
    · have hs : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
      exact ⟨Or.inr h1, by linarith, by linarith⟩

/-- **$x^* = \sqrt{3 / 2} \cdot e_0$ is the unique global minimizer of `toy1DMSProblem`**:
$x^* \in \mathrm{fullFeasible}$, `toy1DMSProblem.minPiece toy1DXStar = Real.sqrt (3 / 2) - 3`, and
every feasible $x \neq x^*$ has strictly larger objective value. -/
theorem toy1DMSProblem_unique_global_min :
    toy1DXStar ∈ toy1DMSProblem.fullFeasible ∧
      toy1DMSProblem.minPiece toy1DXStar = Real.sqrt (3 / 2) - 3 ∧
      ∀ x ∈ toy1DMSProblem.fullFeasible, x ≠ toy1DXStar →
        toy1DMSProblem.minPiece toy1DXStar < toy1DMSProblem.minPiece x := by
  let s : ℝ := Real.sqrt (3 / 2)
  have hs_sq : s ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hs_gt_one : 1 < s := by
    simpa [s] using Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3 / 2)
  have hs_lt_two : s < 2 := by
    by_contra h
    nlinarith [hs_sq]
  have hfeas_iff : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ toy1DMSProblem.fullFeasible ↔
      x 0 ∈ Set.Icc (-5) (-s) ∪ Set.Icc s 5 := fun x ↦ by
    have heff := Set.ext_iff.mp effDom_toy1DMSProblem_obj x
    rw [toy1DMSProblem.effDom_obj] at heff
    simpa [MSProblem.fullFeasible_def, MSProblem.feasibleSet_def, toy1DMSProblem,
      MSProblem.fullDom_def, s] using heff
  have hxStar_feas : toy1DXStar ∈ toy1DMSProblem.fullFeasible := by
    rw [hfeas_iff, toy1DXStar_zero]
    exact Or.inr ⟨le_rfl, by linarith⟩
  have hmin_xStar : toy1DMSProblem.minPiece toy1DXStar = s - 3 := by
    refine le_antisymm ?_ ?_
    · calc toy1DMSProblem.minPiece toy1DXStar ≤ toy1DMSProblem.piece 1 toy1DXStar :=
            toy1DMSProblem.minPiece_le_piece 1 toy1DXStar
        _ = max (s - 2) (-2 * s) - 1 := by simp [toy1DMSProblem, s]
        _ = s - 3 := by rw [max_eq_left (by linarith)]; ring
    · rw [MSProblem.le_minPiece_iff]
      intro i
      fin_cases i
      · dsimp [toy1DMSProblem]; rw [toy1DXStar_zero]; nlinarith [sq_nonneg (s - 1)]
      · dsimp [toy1DMSProblem]; rw [toy1DXStar_zero]; linarith [le_max_left (s - 2) (-2 * s)]
      · dsimp [toy1DMSProblem]; rw [toy1DXStar_zero]; linarith [Real.exp_pos (s / 5)]
      · dsimp [toy1DMSProblem]; rw [toy1DXStar_zero]; nlinarith [sq_nonneg (s + 4)]
  refine ⟨hxStar_feas, hmin_xStar, fun x hx hne ↦ ?_⟩
  rw [hmin_xStar]
  have ht_ne : x 0 ≠ s := fun h0 ↦ hne <| by
    ext k; fin_cases k; simpa [s] using h0
  obtain ⟨i₀, hi₀⟩ := toy1DMSProblem.exists_piece_eq_minPiece x
  rw [← hi₀]
  fin_cases i₀
  · dsimp [toy1DMSProblem]; nlinarith [sq_nonneg (x 0 - 1)]
  · dsimp [toy1DMSProblem]
    rcases (hfeas_iff x).mp hx with ⟨_, hhi⟩ | ⟨hlo, _⟩
    · linarith [le_max_right (x 0 - 2) (-2 * x 0)]
    · have hlt : s < x 0 := lt_of_le_of_ne hlo ht_ne.symm
      linarith [le_max_left (x 0 - 2) (-2 * x 0)]
  · dsimp [toy1DMSProblem]; linarith [Real.exp_pos (x 0 / 5)]
  · dsimp [toy1DMSProblem]; nlinarith [sq_nonneg (x 0 + 4)]

/-- Exact optimal value of `toy1DMSProblem`: $F^* = \sqrt{3 / 2} - 3$. -/
theorem toy1DMSProblem_optVal :
    toy1DMSProblem.optVal = ((Real.sqrt (3 / 2) - 3 : ℝ) : EReal) := by
  obtain ⟨hxStar, hval, hstrict⟩ := toy1DMSProblem_unique_global_min
  rw [toy1DMSProblem.optVal_eq_iInf_fullFeasible, ← hval]
  refine le_antisymm (iInf₂_le toy1DXStar hxStar) (le_iInf₂ fun x hx ↦ ?_)
  rw [EReal.coe_le_coe_iff]
  by_cases h : x = toy1DXStar
  · rw [h]
  · exact (hstrict x hx h).le

/-! ### 4. Piecewise-Linear DC (`plProg`) and Relaxed Disjunctive Programming (`rdpProg`) -/

/-- Difference-of-convex piecewise-linear objective
$f(u) = \max_{j \in [m]} (\langle \beta_1^{(j)}, u \rangle + \gamma_1^{(j)}) -
\max_{i \in [n]} (\langle \beta_2^{(i)}, u \rangle + \gamma_2^{(i)})$. -/
noncomputable def plDCObj {p n m : ℕ} [NeZero n] [NeZero m]
    (β₁ : Fin m → EuclideanSpace ℝ (Fin p)) (γ₁ : Fin m → ℝ)
    (β₂ : Fin n → EuclideanSpace ℝ (Fin p)) (γ₂ : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪β₁ j, u⟫_ℝ + γ₁ j) -
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪β₂ i, u⟫_ℝ + γ₂ i

/-- Definitional unfolding of `plDCObj`. -/
theorem plDCObj_def {p n m : ℕ} [NeZero n] [NeZero m]
    (β₁ : Fin m → EuclideanSpace ℝ (Fin p)) (γ₁ : Fin m → ℝ)
    (β₂ : Fin n → EuclideanSpace ℝ (Fin p)) (γ₂ : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    plDCObj β₁ γ₁ β₂ γ₂ u =
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪β₁ j, u⟫_ℝ + γ₁ j) -
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪β₂ i, u⟫_ℝ + γ₂ i := by rfl

/-- Minimum-structured `(MS)` epigraph translation of minimizing `plDCObj` over
$\mathcal{U} \subseteq \mathbb{R}^p$ on $\mathcal{U} \times \mathbb{R} \subseteq
\mathbb{R}^{p + 1}$. -/
@[expose]
noncomputable def plProgMSProblem {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β₁ : Fin m → EuclideanSpace ℝ (Fin p)) (γ₁ : Fin m → ℝ)
    (β₂ : Fin n → EuclideanSpace ℝ (Fin p)) (γ₂ : Fin n → ℝ) : MSProblem (p + 1) n m where
  baseSet := {x | (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc) ∈ U}
  piece i x := x (Fin.last p) - γ₂ i -
    ⟪β₂ i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ
  constraint j x := -x (Fin.last p) + γ₁ j +
    ⟪β₁ j, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ

/-- Base set of `plProgMSProblem`. -/
theorem plProgMSProblem_baseSet {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β₁ : Fin m → EuclideanSpace ℝ (Fin p)) (γ₁ : Fin m → ℝ)
    (β₂ : Fin n → EuclideanSpace ℝ (Fin p)) (γ₂ : Fin n → ℝ) :
    (plProgMSProblem U β₁ γ₁ β₂ γ₂).baseSet =
      {x | (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc) ∈ U} := by rfl

/-- Piece evaluation of `plProgMSProblem`. -/
theorem plProgMSProblem_piece {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β₁ : Fin m → EuclideanSpace ℝ (Fin p)) (γ₁ : Fin m → ℝ)
    (β₂ : Fin n → EuclideanSpace ℝ (Fin p)) (γ₂ : Fin n → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (plProgMSProblem U β₁ γ₁ β₂ γ₂).piece i x =
      x (Fin.last p) - γ₂ i - ⟪β₂ i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ := by rfl

/-- Constraint evaluation of `plProgMSProblem`. -/
theorem plProgMSProblem_constraint {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β₁ : Fin m → EuclideanSpace ℝ (Fin p)) (γ₁ : Fin m → ℝ)
    (β₂ : Fin n → EuclideanSpace ℝ (Fin p)) (γ₂ : Fin n → ℝ)
    (j : Fin m) (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (plProgMSProblem U β₁ γ₁ β₂ γ₂).constraint j x =
      -x (Fin.last p) + γ₁ j + ⟪β₁ j, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ := by rfl

/-- Every objective piece of `plProgMSProblem` is continuous and affine on $\mathbb{R}^{p + 1}$. -/
theorem hasConvexContinuousPieces_plProgMSProblem {p n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin p)))
    (β₁ : Fin m → EuclideanSpace ℝ (Fin p)) (γ₁ : Fin m → ℝ)
    (β₂ : Fin n → EuclideanSpace ℝ (Fin p)) (γ₂ : Fin n → ℝ) :
    HasConvexContinuousPieces (plProgMSProblem U β₁ γ₁ β₂ γ₂) := by
  rw [hasConvexContinuousPieces_iff]
  intro i
  let lastCLM : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last p)
  let L : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ :=
    lastCLM - (innerSL ℝ (β₂ i)).comp (headProjCLM p)
  have heq : (plProgMSProblem U β₁ γ₁ β₂ γ₂).piece i = fun x ↦ L x + (-γ₂ i) := by
    have hL : ∀ x, L x = x (Fin.last p) - ⟪β₂ i, WithLp.toLp 2 (fun l ↦ x l.castSucc)⟫_ℝ :=
      fun _ ↦ rfl
    ext x; rw [hL]; dsimp [plProgMSProblem]; ring
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · rw [heq]; exact (L.continuous.add continuous_const).continuousOn
  · rw [heq]; exact convexOn_univ_affine L (-γ₂ i)

/-- **Exact optimal-value equivalence for Piecewise-Linear DC programming**: when $n, m \ge 1$,
`(plProgMSProblem U β₁ γ₁ β₂ γ₂).optVal = ⨅ u ∈ U, (plDCObj β₁ γ₁ β₂ γ₂ u : EReal)`. -/
theorem plProgMSProblem_optVal_eq {p n m : ℕ} [NeZero n] [NeZero m]
    (U : Set (EuclideanSpace ℝ (Fin p)))
    (β₁ : Fin m → EuclideanSpace ℝ (Fin p)) (γ₁ : Fin m → ℝ)
    (β₂ : Fin n → EuclideanSpace ℝ (Fin p)) (γ₂ : Fin n → ℝ) :
    (plProgMSProblem U β₁ γ₁ β₂ γ₂).optVal =
      ⨅ u ∈ U, (plDCObj β₁ γ₁ β₂ γ₂ u : EReal) := by
  let P := plProgMSProblem U β₁ γ₁ β₂ γ₂
  rw [P.optVal_eq_iInf_fullFeasible]
  refine le_antisymm (le_iInf₂ fun u hu ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · let η : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪β₁ j, u⟫_ℝ + γ₁ j
    let x : EuclideanSpace ℝ (Fin (p + 1)) := snocVec u η
    have hxFeas : x ∈ P.fullFeasible := by
      rw [MSProblem.mem_fullFeasible_iff]
      refine ⟨by simpa [P, plProgMSProblem, x] using hu, fun j ↦ ?_⟩
      simp only [P, plProgMSProblem, x, headProj_snocVec, snocVec_last]
      linarith [Finset.le_sup' (fun k ↦ ⟪β₁ k, u⟫_ℝ + γ₁ k) (Finset.mem_univ j)]
    have hle : P.minPiece x ≤ plDCObj β₁ γ₁ β₂ γ₂ u := by
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ⟪β₂ i, u⟫_ℝ + γ₂ i)
      calc P.minPiece x ≤ P.piece i₀ x := P.minPiece_le_piece i₀ x
        _ = η - γ₂ i₀ - ⟪β₂ i₀, u⟫_ℝ := by simp [P, plProgMSProblem, x]
        _ = plDCObj β₁ γ₁ β₂ γ₂ u := by dsimp [plDCObj, η]; linarith
    exact (iInf₂_le x hxFeas).trans (EReal.coe_le_coe_iff.mpr hle)
  · rw [MSProblem.mem_fullFeasible_iff] at hx
    obtain ⟨hu, hc⟩ := hx
    let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun l ↦ x l.castSucc)
    have hη : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪β₁ j, u⟫_ℝ + γ₁ j) ≤
        x (Fin.last p) := Finset.sup'_le _ _ fun j _ ↦ by
      have hj : -x (Fin.last p) + γ₁ j + ⟪β₁ j, u⟫_ℝ ≤ 0 := hc j
      linarith
    have hmin : plDCObj β₁ γ₁ β₂ γ₂ u ≤ P.minPiece x := by
      rw [MSProblem.le_minPiece_iff]
      intro i
      have hi := Finset.le_sup' (fun k ↦ ⟪β₂ k, u⟫_ℝ + γ₂ k) (Finset.mem_univ i)
      dsimp [P, plProgMSProblem, plDCObj]
      linarith
    exact (iInf₂_le u hu).trans (EReal.coe_le_coe_iff.mpr hmin)

/-- **Excess-distance piecewise formula**: for $n \ge 1$,
$\min_{i \in [n]} \max\{\|u - u^{(i)}\|_2 - R, 0\}$ equals $0$ if some $u^{(i)}$ satisfies
$\|u - u^{(i)}\|_2 \le R$, and $\min_{i \in [n]} \|u - u^{(i)}\|_2 - R$ otherwise. -/
theorem rdpExcessDist_eq {p n : ℕ} [NeZero n] (uPrior : Fin n → EuclideanSpace ℝ (Fin p))
    (R : ℝ) (u : EuclideanSpace ℝ (Fin p)) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (‖u - uPrior i‖ - R) 0) =
      if (∃ i : Fin n, ‖u - uPrior i‖ ≤ R) then 0
      else (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ‖u - uPrior i‖) - R := by
  split_ifs with hex
  · obtain ⟨i₀, hi₀⟩ := hex
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ le_max_right _ _)
    calc (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (‖u - uPrior i‖ - R) 0)
        ≤ max (‖u - uPrior i₀‖ - R) 0 :=
          Finset.inf'_le (fun i ↦ max (‖u - uPrior i‖ - R) 0) (Finset.mem_univ i₀)
      _ = 0 := max_eq_right (by linarith)
  · push Not at hex
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ ‖u - uPrior i‖)
      calc (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max (‖u - uPrior i‖ - R) 0)
          ≤ max (‖u - uPrior i₀‖ - R) 0 :=
            Finset.inf'_le (fun i ↦ max (‖u - uPrior i‖ - R) 0) (Finset.mem_univ i₀)
        _ = ‖u - uPrior i₀‖ - R := max_eq_left (by linarith [hex i₀])
        _ = (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ‖u - uPrior i‖) - R := by rw [hi₀]
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      rw [max_eq_left (by linarith [hex i])]
      linarith [Finset.inf'_le (fun k ↦ ‖u - uPrior k‖) (Finset.mem_univ i)]

/-- Unlifted Relaxed Disjunctive Programming objective on $\mathbb{R}^p$:
$\max_{j \in [m]} |\langle \beta^{(j)}, u \rangle - \gamma^{(j)}| + C_{\mathrm{pen}}
\min_{i \in [n]} \max\{\|u^{(i)} - u\|_2 - R, 0\}$. -/
noncomputable def rdpProgObj {p n m : ℕ} [NeZero n] [NeZero m]
    (uPrior : Fin n → EuclideanSpace ℝ (Fin p)) (R Cpen : ℝ)
    (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |⟪β j, u⟫_ℝ - γ j|) +
    Cpen * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ max (‖uPrior i - u‖ - R) 0)

/-- Definitional unfolding of `rdpProgObj`. -/
theorem rdpProgObj_def {p n m : ℕ} [NeZero n] [NeZero m]
    (uPrior : Fin n → EuclideanSpace ℝ (Fin p)) (R Cpen : ℝ)
    (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    rdpProgObj uPrior R Cpen β γ u =
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |⟪β j, u⟫_ℝ - γ j|) +
        Cpen * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ max (‖uPrior i - u‖ - R) 0) := by
  rfl

/-- Minimum-structured `(MS)` translation of Relaxed Disjunctive Programming on
$\mathbb{R}^{p + 1}$. -/
@[expose]
noncomputable def rdpProgMSProblem {p n m : ℕ} (uPrior : Fin n → EuclideanSpace ℝ (Fin p))
    (R Cpen : ℝ) (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ) :
    MSProblem (p + 1) n m where
  baseSet := Set.univ
  piece i x := x (Fin.last p) +
    Cpen * max (‖uPrior i - WithLp.toLp 2 (fun l : Fin p ↦ x l.castSucc)‖ - R) 0
  constraint j x := -x (Fin.last p) +
    |⟪β j, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ - γ j|

/-- Base set of `rdpProgMSProblem`. -/
theorem rdpProgMSProblem_baseSet {p n m : ℕ} (uPrior : Fin n → EuclideanSpace ℝ (Fin p))
    (R Cpen : ℝ) (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ) :
    (rdpProgMSProblem uPrior R Cpen β γ).baseSet = Set.univ := by rfl

/-- Piece evaluation of `rdpProgMSProblem`. -/
theorem rdpProgMSProblem_piece {p n m : ℕ} (uPrior : Fin n → EuclideanSpace ℝ (Fin p))
    (R Cpen : ℝ) (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (rdpProgMSProblem uPrior R Cpen β γ).piece i x =
      x (Fin.last p) +
        Cpen * max (‖uPrior i - WithLp.toLp 2 (fun l : Fin p ↦ x l.castSucc)‖ - R) 0 := by rfl

/-- Constraint evaluation of `rdpProgMSProblem`. -/
theorem rdpProgMSProblem_constraint {p n m : ℕ} (uPrior : Fin n → EuclideanSpace ℝ (Fin p))
    (R Cpen : ℝ) (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ)
    (j : Fin m) (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (rdpProgMSProblem uPrior R Cpen β γ).constraint j x =
      -x (Fin.last p) +
        |⟪β j, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ - γ j| := by rfl

/-- For $C_{\mathrm{pen}} \ge 0$, `rdpProgMSProblem uPrior R Cpen β γ` satisfies
`HasConvexContinuousPieces`. -/
theorem hasConvexContinuousPieces_rdpProgMSProblem {p n m : ℕ}
    (uPrior : Fin n → EuclideanSpace ℝ (Fin p)) (R : ℝ) {Cpen : ℝ} (hC : 0 ≤ Cpen)
    (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ) :
    HasConvexContinuousPieces (rdpProgMSProblem uPrior R Cpen β γ) := by
  rw [hasConvexContinuousPieces_iff]
  let lastCLM : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last p)
  intro i
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · dsimp [rdpProgMSProblem]
    exact (lastCLM.continuous.add (continuous_const.mul
      ((((continuous_const.sub (headProjCLM p).continuous).norm.sub continuous_const).max
        continuous_const)))).continuousOn
  · have hnorm_cvx : ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin (p + 1)) ↦ ‖uPrior i - headProjCLM p x‖ - R) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hlin : uPrior i - headProjCLM p (a • x + b • y) =
          a • (uPrior i - headProjCLM p x) + b • (uPrior i - headProjCLM p y) := by
        calc uPrior i - headProjCLM p (a • x + b • y)
            = (a + b) • uPrior i - (a • headProjCLM p x + b • headProjCLM p y) := by
                rw [hab, one_smul, map_add, map_smul, map_smul]
          _ = a • (uPrior i - headProjCLM p x) + b • (uPrior i - headProjCLM p y) := by
                simp [add_smul, smul_sub]; abel
      have htri : ‖uPrior i - headProjCLM p (a • x + b • y)‖ ≤
          a * ‖uPrior i - headProjCLM p x‖ + b * ‖uPrior i - headProjCLM p y‖ := by
        rw [hlin]
        calc ‖a • (uPrior i - headProjCLM p x) + b • (uPrior i - headProjCLM p y)‖
            ≤ ‖a • (uPrior i - headProjCLM p x)‖ + ‖b • (uPrior i - headProjCLM p y)‖ :=
              norm_add_le _ _
          _ = a * ‖uPrior i - headProjCLM p x‖ + b * ‖uPrior i - headProjCLM p y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hR : R = (a + b) * R := by rw [hab, one_mul]
      change ‖uPrior i - headProjCLM p (a • x + b • y)‖ - R ≤
        a * (‖uPrior i - headProjCLM p x‖ - R) + b * (‖uPrior i - headProjCLM p y‖ - R)
      linarith
    have hmax_cvx := (hnorm_cvx.sup (convexOn_const 0 convex_univ)).smul hC
    have hlast_cvx :
        ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin (p + 1)) ↦ x (Fin.last p)) := by
      simpa [lastCLM] using convexOn_univ_affine lastCLM 0
    exact hlast_cvx.add hmax_cvx

/-- Every polyhedral constraint $c^{(j)}(u, \eta) = -\eta + |\langle \beta^{(j)}, u \rangle -
\gamma^{(j)}|$ of `rdpProgMSProblem` is convex on $\mathbb{R}^{p + 1}$. -/
theorem rdpProgMSProblem_constraint_convex {p n m : ℕ}
    (uPrior : Fin n → EuclideanSpace ℝ (Fin p)) (R Cpen : ℝ)
    (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ) (j : Fin m) :
    ConvexOn ℝ Set.univ ((rdpProgMSProblem uPrior R Cpen β γ).constraint j) := by
  let lastCLM : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last p)
  let Lj : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := (innerSL ℝ (β j)).comp (headProjCLM p)
  have h1 : ConvexOn ℝ Set.univ (fun x ↦ Lj x + (-γ j)) := convexOn_univ_affine Lj (-γ j)
  have h2 : ConvexOn ℝ Set.univ (fun x ↦ (-Lj) x + γ j) := convexOn_univ_affine (-Lj) (γ j)
  have hneg : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin (p + 1)) ↦ -x (Fin.last p)) := by
    simpa [lastCLM] using convexOn_univ_affine (-lastCLM) 0
  have heq : (rdpProgMSProblem uPrior R Cpen β γ).constraint j =
      fun x ↦ -x (Fin.last p) + max (Lj x + (-γ j)) ((-Lj) x + γ j) := by
    have hLj : ∀ x, Lj x = ⟪β j, WithLp.toLp 2 (fun l ↦ x l.castSucc)⟫_ℝ := fun _ ↦ rfl
    have hnegLj : ∀ x, (-Lj) x = -⟪β j, WithLp.toLp 2 (fun l ↦ x l.castSucc)⟫_ℝ := fun _ ↦ rfl
    ext x
    rw [hLj, hnegLj]
    dsimp [rdpProgMSProblem]
    rw [abs_eq_max_neg]
    congr 1; congr 1; ring
  rw [heq]
  exact hneg.add (h1.sup h2)

/-- **Exact optimal-value equivalence for Relaxed Disjunctive Programming**: for $n, m \ge 1$ and
$C_{\mathrm{pen}} \ge 0$, `(rdpProgMSProblem uPrior R Cpen β γ).optVal` equals
`⨅ u : EuclideanSpace ℝ (Fin p), (rdpProgObj uPrior R Cpen β γ u : EReal)`. -/
theorem rdpProgMSProblem_optVal_eq {p n m : ℕ} [NeZero n] [NeZero m]
    (uPrior : Fin n → EuclideanSpace ℝ (Fin p)) (R : ℝ) {Cpen : ℝ} (hC : 0 ≤ Cpen)
    (β : Fin m → EuclideanSpace ℝ (Fin p)) (γ : Fin m → ℝ) :
    (rdpProgMSProblem uPrior R Cpen β γ).optVal =
      ⨅ u : EuclideanSpace ℝ (Fin p), (rdpProgObj uPrior R Cpen β γ u : EReal) := by
  let P := rdpProgMSProblem uPrior R Cpen β γ
  rw [P.optVal_eq_iInf_fullFeasible]
  refine le_antisymm (le_iInf fun u ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · let η : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |⟪β j, u⟫_ℝ - γ j|
    let x : EuclideanSpace ℝ (Fin (p + 1)) := snocVec u η
    have hxFeas : x ∈ P.fullFeasible := by
      rw [MSProblem.mem_fullFeasible_iff]
      refine ⟨Set.mem_univ _, fun j ↦ ?_⟩
      simp only [P, rdpProgMSProblem, x, headProj_snocVec, snocVec_last]
      linarith [Finset.le_sup' (fun k ↦ |⟪β k, u⟫_ℝ - γ k|) (Finset.mem_univ j)]
    have hle : P.minPiece x ≤ rdpProgObj uPrior R Cpen β γ u := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i ↦ max (‖uPrior i - u‖ - R) 0)
      calc P.minPiece x ≤ P.piece i₀ x := P.minPiece_le_piece i₀ x
        _ = η + Cpen * max (‖uPrior i₀ - u‖ - R) 0 := by simp [P, rdpProgMSProblem, x]
        _ = rdpProgObj uPrior R Cpen β γ u := by dsimp [rdpProgObj, η]; rw [hi₀]
    exact (iInf₂_le x hxFeas).trans (EReal.coe_le_coe_iff.mpr hle)
  · rw [MSProblem.mem_fullFeasible_iff] at hx
    obtain ⟨_, hc⟩ := hx
    let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun l ↦ x l.castSucc)
    have hη : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |⟪β j, u⟫_ℝ - γ j|) ≤
        x (Fin.last p) := Finset.sup'_le _ _ fun j _ ↦ by
      have hj : -x (Fin.last p) + |⟪β j, u⟫_ℝ - γ j| ≤ 0 := hc j
      linarith
    have hle : rdpProgObj uPrior R Cpen β γ u ≤ P.minPiece x := by
      rw [MSProblem.le_minPiece_iff]
      intro i
      have hi := Finset.inf'_le (fun k ↦ max (‖uPrior k - u‖ - R) 0) (Finset.mem_univ i)
      have hmul := mul_le_mul_of_nonneg_left hi hC
      dsimp [P, rdpProgMSProblem, rdpProgObj]
      linarith
    exact (iInf_le _ u).trans (EReal.coe_le_coe_iff.mpr hle)

end Papers.arxiv_2412_04625
