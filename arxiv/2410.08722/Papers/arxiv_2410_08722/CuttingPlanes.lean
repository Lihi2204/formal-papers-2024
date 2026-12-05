module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fouilhoux, Lucas Létocart, Yue Zhang,
   "A generic Branch-and-Cut algorithm for bi-objective binary linear programs",
   arXiv:2410.08722 (v1), https://arxiv.org/abs/2410.08722v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4, no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08722.BranchBound

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Generic Cutting Plane Frameworks for `BOBLP` (`arXiv:2410.08722`, Section 3)

Formalization of Section 3 (`sections/BOBC.tex`) of Fouilhoux, Létocart, and Zhang (2024):

- **Section 3.1 (Polyhedral backgrounds, Test problems 1–3, Lemma 3.1, and Lemma 3.2)**:
  - Solution-space (`IsValidSolutionCut`) and criteria-space (`IsValidCriteriaCut`) valid
    inequalities, pullback equivalence, and **Lemma 3.1**:
    polyhedrality of $\mathcal{P} = z(\mathcal{H})$ and $\mathcal{P}_{\widetilde{\mathcal{X}}} =
    z(\widetilde{\mathcal{X}} \cap \mathcal{H})$ (and their upper images), validity of dominant
    inequalities for $\mathrm{conv}(\mathcal{Y})$, and LBS tightening by convex intersection.
  - **Test problem 1**, **Test problem 2**, and **Test
    problem 3** with exact geometric Hahn–Banach separation characterizations.
  - **Lemma 3.2**: validity of
    $\lambda \cdot y \ge \lambda \cdot z(\hat{x})$ for $\mathrm{conv}(\mathcal{Y})$, monotonic
    lower-bound tightening, and exact strict-separation condition.
- **Section 3.2 (Multi-point cutting plane, Test problem 4, cover cuts, and Algorithm 5)**:
  - **Test problem 4**, forward criteria-to-solution implication,
    compact convex-hull disjointness characterizations, knapsack cover inequality validity and
    multi-point separation, and **Algorithm 5** loop soundness
    and 5-iteration termination.
- **Section 3.3 (Cutting approach invoking ILP solver, Algorithms 6 & 7)**:
  - Supporting halfspace intersection $\bigcap_{\lambda \in \Lambda} \mathcal{H}^\lambda_{\ge}$,
    **Algorithm 6** dichotomic chord normals, and **Algorithm 7** convex upper-set intersection
    with both Figure 4 cases.
- **Section 3.4 (`BOBLB&C(|Λ|)` and `Cut&Branch`)**:
  - Predecessor LBS inheritance, equilibrated and chordal $\Lambda$-families, partial-$\Lambda$
    intersected LBS soundness, `Cut&Branch` root-cut invariance, and end-to-end exact Pareto
    recovery of generic `BOBLB&C`.
-/

@[expose] public section

namespace Papers.arxiv_2410_08722

open scoped Matrix Pointwise

/-! ### 1. Valid Inequalities in Solution & Criteria Space and Lemma 3.1 -/

/-- A linear inequality $\alpha \cdot x \le \beta$ in solution space $\mathbb{R}^n$ is valid for
$\mathrm{conv}(\mathcal{X})$ (`sections/BOBC.tex:L11`) if $\alpha \cdot x \le \beta$ holds for all
$x \in \mathcal{X}$. -/
def IsValidSolutionCut {m n : ℕ} (P : BOBLP m n) (c : LinearCut n) : Prop :=
  ∀ x ∈ P.feasibleSet, c.Holds x

/-- Validity on $\mathcal{X}$ is equivalent to validity on $\mathrm{conv}(\mathcal{X})$. -/
theorem isValidSolutionCut_iff_convexHull {m n : ℕ} {P : BOBLP m n} {c : LinearCut n} :
    IsValidSolutionCut P c ↔ ∀ x ∈ convexHull ℝ P.feasibleSet, c.Holds x := by
  constructor
  · intro h x hx
    have hconv : Convex ℝ {w : Fin n → ℝ | c.Holds w} := by
      intro u hu v hv a b ha hb hab
      change c.coeffs ⬝ᵥ (a • u + b • v) ≤ c.rhs
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc
        a * (c.coeffs ⬝ᵥ u) + b * (c.coeffs ⬝ᵥ v) ≤ a * c.rhs + b * c.rhs :=
          add_le_add (mul_le_mul_of_nonneg_left ((LinearCut.holds_iff c u).mp hu) ha)
            (mul_le_mul_of_nonneg_left ((LinearCut.holds_iff c v).mp hv) hb)
        _ = c.rhs := by
          rw [← add_mul, hab, one_mul]
    exact convexHull_min (fun z hz ↦ h z hz) hconv hx
  · intro h x hx
    exact h x (subset_convexHull ℝ P.feasibleSet hx)

/-- Linear inequality $\pi \cdot y \le \omega$ in criteria space $\mathbb{R}^2$
(`sections/BOBC.tex:L11`). -/
@[ext]
structure CriteriaCut where
  /-- Normal vector $\pi \in \mathbb{R}^2$. -/
  coeffs : Fin 2 → ℝ
  /-- Right-hand side scalar $\omega \in \mathbb{R}$. -/
  rhs : ℝ

/-- Satisfaction predicate $\pi \cdot y \le \omega$ for a `CriteriaCut`. -/
def CriteriaCut.Holds (d : CriteriaCut) (y : Fin 2 → ℝ) : Prop :=
  d.coeffs ⬝ᵥ y ≤ d.rhs

/-- Pullback of a criteria-space inequality $\pi \cdot y \le \omega$ along $z(x) = C x$ to the
solution-space inequality $(C^T \pi) \cdot x \le \omega$ (`sections/BOBC.tex:L154`). -/
def CriteriaCut.pullback {m n : ℕ} (P : BOBLP m n) (d : CriteriaCut) : LinearCut n where
  coeffs := d.coeffs ᵥ* P.C
  rhs := d.rhs

/-- Pullback dot-product identity $(C^T \pi) \cdot x = \pi \cdot z(x)$. -/
theorem CriteriaCut.pullback_holds_iff {m n : ℕ} (P : BOBLP m n) (d : CriteriaCut)
    (x : Fin n → ℝ) :
    (d.pullback P).Holds x ↔ d.Holds (P.obj x) := by
  simp only [LinearCut.holds_iff, CriteriaCut.Holds, CriteriaCut.pullback, BOBLP.obj_apply,
    Matrix.dotProduct_mulVec]

/-- Validity of $\pi \cdot y \le \omega$ in criteria space (`sections/BOBC.tex:L11`):
$\forall x \in \mathcal{X},\; \pi \cdot z(x) \le \omega$. -/
def IsValidCriteriaCut {m n : ℕ} (P : BOBLP m n) (d : CriteriaCut) : Prop :=
  ∀ x ∈ P.feasibleSet, d.Holds (P.obj x)

/-- Equivalence of `IsValidCriteriaCut P d` with validity on $\mathcal{Y}$, validity on
$\mathrm{conv}(\mathcal{Y})$, and validity of `d.pullback P` on $\mathcal{X}$
(`sections/BOBC.tex:L11–13`). -/
theorem isValidCriteriaCut_equivalences {m n : ℕ} (P : BOBLP m n) (d : CriteriaCut) :
    (IsValidCriteriaCut P d ↔ ∀ y ∈ P.imageSet, d.Holds y) ∧
      (IsValidCriteriaCut P d ↔ ∀ y ∈ convexHull ℝ P.imageSet, d.Holds y) ∧
      (IsValidCriteriaCut P d ↔ IsValidSolutionCut P (d.pullback P)) := by
  have himg : IsValidCriteriaCut P d ↔ ∀ y ∈ P.imageSet, d.Holds y := by
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      exact h x hx
    · intro h x hx
      exact h (P.obj x) ⟨x, hx, rfl⟩
  refine ⟨himg, ?_, ?_⟩
  · rw [himg]
    constructor
    · intro h y hy
      have hconv : Convex ℝ {w : Fin 2 → ℝ | d.Holds w} := by
        intro u hu v hv a b ha hb hab
        have hu' : d.coeffs ⬝ᵥ u ≤ d.rhs := hu
        have hv' : d.coeffs ⬝ᵥ v ≤ d.rhs := hv
        change d.coeffs ⬝ᵥ (a • u + b • v) ≤ d.rhs
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc
          a * (d.coeffs ⬝ᵥ u) + b * (d.coeffs ⬝ᵥ v) ≤ a * d.rhs + b * d.rhs :=
            add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
          _ = d.rhs := by
            rw [← add_mul, hab, one_mul]
      exact convexHull_min (fun z hz ↦ h z hz) hconv hy
    · intro h y hy
      exact h y (subset_convexHull ℝ P.imageSet hy)
  · simp only [IsValidCriteriaCut, IsValidSolutionCut, CriteriaCut.pullback_holds_iff]

/-- Closed halfspace $\mathcal{H}(c) = \{x \in \mathbb{R}^n \mid \alpha \cdot x \le \beta\}$ of a
solution-space inequality (`sections/BOBC.tex:L21`). -/
def LinearCut.halfspace {n : ℕ} (c : LinearCut n) : Set (Fin n → ℝ) :=
  {x | c.Holds x}

/-- Membership in `LinearCut.halfspace`. -/
@[simp]
theorem LinearCut.mem_halfspace_iff {n : ℕ} {c : LinearCut n} {x : Fin n → ℝ} :
    x ∈ c.halfspace ↔ c.coeffs ⬝ᵥ x ≤ c.rhs :=
  Iff.rfl

/-- Cut-tightened `BOLP` relaxation $\widetilde{\mathcal{X}} \cap \mathcal{H}(c)$
(`sections/BOBC.tex:L37`, Figure 1). -/
def BOBLP.cutRelaxedSet {m n : ℕ} (P : BOBLP m n) (c : LinearCut n) : Set (Fin n → ℝ) :=
  P.relaxedSet ∩ c.halfspace

/-- **Lemma 3.1 (`\label{lem:proj_valid_inq}`, Polyhedral Projection & Dominant Validity,
`sections/BOBC.tex:L16–22`)**:
1. For any linear inequality $c : \alpha \cdot x \le \beta$ in solution space, its linear
   projection $\mathcal{P} = z(\mathcal{H}(c))$, its relaxed projection
   $\mathcal{P}_{\widetilde{\mathcal{X}}} = z(\widetilde{\mathcal{X}} \cap \mathcal{H}(c))$, and
   both upper images $\mathcal{P} + \mathbb{R}^2_{\ge 0}$ and
   $\mathcal{P}_{\widetilde{\mathcal{X}}} + \mathbb{R}^2_{\ge 0}$ are real half-space polyhedra in
   criteria space $\mathbb{R}^2$.
2. When $c$ is valid for $\mathrm{conv}(\mathcal{X})$, $\mathrm{conv}(\mathcal{Y}) \subseteq
   \mathcal{P}_{\widetilde{\mathcal{X}}} \subseteq \mathcal{P} \subseteq \mathcal{P} +
   \mathbb{R}^2_{\ge 0}$, every criteria inequality valid on $\mathcal{P} + \mathbb{R}^2_{\ge 0}$
   (or on $\mathrm{Dom}(\mathcal{P}_{\widetilde{\mathcal{X}}}) + \mathbb{R}^2_{\ge 0}$) is valid
   for $\mathrm{conv}(\mathcal{Y})$, and intersecting any valid LBS $L$ with
   $\mathrm{Dom}(\mathcal{P}_{\widetilde{\mathcal{X}}}) + \mathbb{R}^2_{\ge 0}$ yields a tighter
   valid LBS (`sections/BOBC.tex:L140–141`). -/
theorem lemma_3_1_proj_valid_inequality {m n : ℕ} (P : BOBLP m n) (c : LinearCut n) :
    (∃ (r₁ : ℕ) (M₁ : Matrix (Fin r₁) (Fin 2) ℝ) (d₁ : Fin r₁ → ℝ),
      P.obj '' c.halfspace = M₁.halfspacePolyhedron d₁) ∧
    (∃ (r₂ : ℕ) (M₂ : Matrix (Fin r₂) (Fin 2) ℝ) (d₂ : Fin r₂ → ℝ),
      P.obj '' P.cutRelaxedSet c = M₂.halfspacePolyhedron d₂) ∧
    (∃ (r₃ : ℕ) (M₃ : Matrix (Fin r₃) (Fin 2) ℝ) (d₃ : Fin r₃ → ℝ),
      upperImage (P.obj '' c.halfspace) = M₃.halfspacePolyhedron d₃) ∧
    (IsValidSolutionCut P c →
      convexHull ℝ P.imageSet ⊆ upperImage (P.obj '' c.halfspace) ∧
      upperImage (dominantBoundary (P.obj '' P.cutRelaxedSet c)) =
        upperImage (P.obj '' P.cutRelaxedSet c) ∧
      (∀ d : CriteriaCut,
        (∀ y ∈ upperImage (P.obj '' c.halfspace), d.Holds y) → IsValidCriteriaCut P d) ∧
      (∀ d : CriteriaCut,
        (∀ y ∈ upperImage (dominantBoundary (P.obj '' P.cutRelaxedSet c)), d.Holds y) →
          IsValidCriteriaCut P d) ∧
      (∀ L : Set (Fin 2 → ℝ),
        IsValidLowerBoundSet P.imageSet L →
          let interSet :=
            upperImage L ∩ upperImage (dominantBoundary (P.obj '' P.cutRelaxedSet c))
          IsValidLowerBoundSet P.imageSet interSet ∧ interSet ⊆ upperImage L)) := by
  have hH_poly :
      c.halfspace =
        (Matrix.of fun (_ : Unit) j ↦ c.coeffs j).halfspacePolyhedron (fun _ ↦ c.rhs) := by
    ext x
    simp [LinearCut.mem_halfspace_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      Matrix.mulVec, dotProduct]
  have hP1 :
      ∃ (r₁ : ℕ) (M₁ : Matrix (Fin r₁) (Fin 2) ℝ) (d₁ : Fin r₁ → ℝ),
        P.obj '' c.halfspace = M₁.halfspacePolyhedron d₁ := by
    change ∃ (r₁ : ℕ) (M₁ : Matrix (Fin r₁) (Fin 2) ℝ) (d₁ : Fin r₁ → ℝ),
      P.objLinearMap '' c.halfspace = M₁.halfspacePolyhedron d₁
    rw [hH_poly]
    exact Optimization.exists_halfspacePolyhedron_image_linearMap _ _ P.objLinearMap
  let matCut : Matrix ((Fin m ⊕ (Fin n ⊕ Fin n)) ⊕ Unit) (Fin n) ℝ :=
    Matrix.of fun idx j ↦
      match idx with
      | Sum.inl r => P.relaxedMatrix r j
      | Sum.inr () => c.coeffs j
  let rhsCut : (Fin m ⊕ (Fin n ⊕ Fin n)) ⊕ Unit → ℝ :=
    fun idx ↦
      match idx with
      | Sum.inl r => P.relaxedRhs r
      | Sum.inr () => c.rhs
  have hHR_poly : P.cutRelaxedSet c = matCut.halfspacePolyhedron rhsCut := by
    ext x
    rw [BOBLP.cutRelaxedSet, Set.mem_inter_iff, P.relaxedSet_eq_halfspacePolyhedron,
      Matrix.mem_halfspacePolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def,
      LinearCut.mem_halfspace_iff]
    constructor
    · rintro ⟨hrel, hcut⟩ idx
      rcases idx with r | ⟨⟩
      · exact hrel r
      · exact hcut
    · intro hall
      exact ⟨fun r ↦ hall (Sum.inl r), hall (Sum.inr ())⟩
  have hP2 :
      ∃ (r₂ : ℕ) (M₂ : Matrix (Fin r₂) (Fin 2) ℝ) (d₂ : Fin r₂ → ℝ),
        P.obj '' P.cutRelaxedSet c = M₂.halfspacePolyhedron d₂ := by
    change ∃ (r₂ : ℕ) (M₂ : Matrix (Fin r₂) (Fin 2) ℝ) (d₂ : Fin r₂ → ℝ),
      P.objLinearMap '' P.cutRelaxedSet c = M₂.halfspacePolyhedron d₂
    rw [hHR_poly]
    exact Optimization.exists_halfspacePolyhedron_image_linearMap matCut rhsCut P.objLinearMap
  let matUp : Matrix (Unit ⊕ Fin 2) (Fin n ⊕ Fin 2) ℝ :=
    Matrix.of fun row col ↦
      match row, col with
      | Sum.inl (), Sum.inl j => c.coeffs j
      | Sum.inl (), Sum.inr _ => 0
      | Sum.inr k, Sum.inl _ => 0
      | Sum.inr k, Sum.inr k' => if k = k' then -1 else 0
  let rhsUp : Unit ⊕ Fin 2 → ℝ :=
    fun row ↦
      match row with
      | Sum.inl () => c.rhs
      | Sum.inr _ => 0
  let projUp : (Fin n ⊕ Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v k ↦ P.obj (fun j ↦ v (Sum.inl j)) k + v (Sum.inr k)
      map_add' := fun u v ↦ by
        ext k
        change (P.objLinearMap ((fun j ↦ u (Sum.inl j)) + (fun j ↦ v (Sum.inl j)))) k +
          (u (Sum.inr k) + v (Sum.inr k)) = _
        rw [map_add]
        simp only [Pi.add_apply, BOBLP.objLinearMap_apply]
        ring
      map_smul' := fun t u ↦ by
        ext k
        change (P.objLinearMap (t • fun j ↦ u (Sum.inl j))) k + t * u (Sum.inr k) = _
        rw [map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, BOBLP.objLinearMap_apply]
        ring }
  have hUp_eq : upperImage (P.obj '' c.halfspace) = projUp '' matUp.halfspacePolyhedron rhsUp := by
    ext y
    rw [mem_upperImage_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hle⟩
      refine ⟨Sum.elim x (y - P.obj x), ?_, ?_⟩
      · rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
        intro row
        rcases row with ⟨⟩ | k
        · simp only [matUp, rhsUp, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
            add_zero]
          exact hx
        · have hk : 0 ≤ (y - P.obj x) k := sub_nonneg.mpr (hle k)
          simp only [matUp, rhsUp, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
            zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          linarith
      · ext k
        simp [projUp]
    · rintro ⟨v, hv, rfl⟩
      rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def] at hv
      let x : Fin n → ℝ := fun j ↦ v (Sum.inl j)
      have hx : x ∈ c.halfspace := by
        have h0 := hv (Sum.inl ())
        simpa [matUp, rhsUp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x] using h0
      refine ⟨P.obj x, ⟨x, hx, rfl⟩, fun k ↦ ?_⟩
      have hk := hv (Sum.inr k)
      simp only [matUp, rhsUp, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hk
      simp only [projUp, LinearMap.coe_mk, AddHom.coe_mk, x]
      linarith
  have hP3 :
      ∃ (r₃ : ℕ) (M₃ : Matrix (Fin r₃) (Fin 2) ℝ) (d₃ : Fin r₃ → ℝ),
        upperImage (P.obj '' c.halfspace) = M₃.halfspacePolyhedron d₃ := by
    rw [hUp_eq]
    exact Optimization.exists_halfspacePolyhedron_image_linearMap matUp rhsUp projUp
  refine ⟨hP1, hP2, hP3, fun hvalid ↦ ?_⟩
  have hfeas_sub_cutRel : P.feasibleSet ⊆ P.cutRelaxedSet c :=
    fun x hx ↦ ⟨P.feasibleSet_subset_relaxedSet hx, hvalid x hx⟩
  have hconv_cutRel : convexHull ℝ P.feasibleSet ⊆ P.cutRelaxedSet c := by
    rw [hHR_poly] at hfeas_sub_cutRel ⊢
    exact convexHull_min hfeas_sub_cutRel (matCut.convex_halfspacePolyhedron rhsCut)
  have himg_sub_cutRel : convexHull ℝ P.imageSet ⊆ P.obj '' P.cutRelaxedSet c := by
    rw [← P.image_convexHull_feasibleSet]
    exact Set.image_mono hconv_cutRel
  have hcutRel_sub_H : P.obj '' P.cutRelaxedSet c ⊆ P.obj '' c.halfspace :=
    Set.image_mono Set.inter_subset_right
  have hcomp_cutRel : IsCompact (P.obj '' P.cutRelaxedSet c) := by
    have hcomp_dom : IsCompact (P.cutRelaxedSet c) := by
      rw [BOBLP.cutRelaxedSet, hH_poly]
      exact P.isCompact_relaxedSet.inter_right (Matrix.isClosed_halfspacePolyhedron _ _)
    exact hcomp_dom.image P.continuous_obj
  have hdom_eq :
      upperImage (dominantBoundary (P.obj '' P.cutRelaxedSet c)) =
        upperImage (P.obj '' P.cutRelaxedSet c) :=
    upperImage_dominantBoundary_eq_of_isCompact hcomp_cutRel
  have hconv_in_up_cutRel :
      convexHull ℝ P.imageSet ⊆ upperImage (P.obj '' P.cutRelaxedSet c) :=
    himg_sub_cutRel.trans (subset_upperImage _)
  have hconv_in_up_H : convexHull ℝ P.imageSet ⊆ upperImage (P.obj '' c.halfspace) :=
    hconv_in_up_cutRel.trans (upperImage_mono hcutRel_sub_H)
  refine ⟨hconv_in_up_H, hdom_eq, ?_, ?_, ?_⟩
  · intro d hd
    rw [(isValidCriteriaCut_equivalences P d).2.1]
    exact fun y hy ↦ hd y (hconv_in_up_H hy)
  · intro d hd
    rw [(isValidCriteriaCut_equivalences P d).2.1]
    rw [hdom_eq] at hd
    exact fun y hy ↦ hd y (hconv_in_up_cutRel hy)
  · intro L hL
    have himg_in_cutRel :
        P.imageSet ⊆ upperImage (dominantBoundary (P.obj '' P.cutRelaxedSet c)) := by
      rw [hdom_eq]
      exact (subset_convexHull ℝ P.imageSet).trans hconv_in_up_cutRel
    refine ⟨?_, Set.inter_subset_left⟩
    rw [isValidLowerBoundSet_iff, Set.inter_comm]
    calc
      P.imageSet ⊆
          upperImage (dominantBoundary (P.obj '' P.cutRelaxedSet c)) ∩ upperImage L :=
        Set.subset_inter himg_in_cutRel hL
      _ ⊆
          upperImage
            (upperImage (dominantBoundary (P.obj '' P.cutRelaxedSet c)) ∩ upperImage L) :=
        subset_upperImage _

/-! ### 2. Separation Problems 1–3 -/

/-- **Test problem 1 (`\label{prob:1}`, Solution space separation problem,
`sections/BOBC.tex:L143–145`)**: existence of a valid solution-space inequality separating
$\tilde{x}$ from $\mathrm{conv}(\mathcal{X})$. -/
def ExistsSolutionSeparatingCut {m n : ℕ} (P : BOBLP m n) (xTilde : Fin n → ℝ) : Prop :=
  ∃ c : LinearCut n, IsValidSolutionCut P c ∧ c.rhs < c.coeffs ⬝ᵥ xTilde

/-- Exact geometric Hahn–Banach characterization of **Test problem 1**:
a valid solution-space cut separates $\tilde{x}$ iff
$\tilde{x} \notin \mathrm{conv}(\mathcal{X})$. -/
theorem existsSolutionSeparatingCut_iff {m n : ℕ} (P : BOBLP m n) (xTilde : Fin n → ℝ) :
    ExistsSolutionSeparatingCut P xTilde ↔ xTilde ∉ convexHull ℝ P.feasibleSet := by
  constructor
  · rintro ⟨c, hvalid, hviol⟩ hx_mem
    have hholds := isValidSolutionCut_iff_convexHull.mp hvalid xTilde hx_mem
    exact not_le_of_gt hviol hholds
  · intro hx_notMem
    obtain ⟨f, u, hfx_lt, hu_lt_hull⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ P.feasibleSet)
        P.isClosed_convexHull_feasibleSet hx_notMem
    let α : Fin n → ℝ := fun j ↦ -f (Pi.single j 1)
    have hf_eq (x : Fin n → ℝ) : -f x = α ⬝ᵥ x := by
      have hx_sum : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_sum]
      simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib, dotProduct, α]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine ⟨{ coeffs := α, rhs := -u }, ?_, ?_⟩
    · intro x hx
      change α ⬝ᵥ x ≤ -u
      rw [← hf_eq x]
      exact neg_le_neg (hu_lt_hull x (subset_convexHull ℝ P.feasibleSet hx)).le
    · change -u < α ⬝ᵥ xTilde
      rw [← hf_eq xTilde]
      exact neg_lt_neg hfx_lt

/-- **Test problem 2 (`\label{prob:2}`, Criteria space separation problem,
`sections/BOBC.tex:L148–150`)**: existence of a valid criteria-space inequality separating
$\tilde{y}$ from $\mathrm{conv}(\mathcal{Y})$. -/
def ExistsCriteriaSeparatingCut {m n : ℕ} (P : BOBLP m n) (yTilde : Fin 2 → ℝ) : Prop :=
  ∃ d : CriteriaCut, IsValidCriteriaCut P d ∧ d.rhs < d.coeffs ⬝ᵥ yTilde

/-- Exact geometric Hahn–Banach characterization of **Test problem 2**:
a valid criteria-space cut separates $\tilde{y}$ iff
$\tilde{y} \notin \mathrm{conv}(\mathcal{Y})$. -/
theorem existsCriteriaSeparatingCut_iff {m n : ℕ} (P : BOBLP m n) (yTilde : Fin 2 → ℝ) :
    ExistsCriteriaSeparatingCut P yTilde ↔ yTilde ∉ convexHull ℝ P.imageSet := by
  constructor
  · rintro ⟨d, hvalid, hviol⟩ hy_mem
    have hholds := (isValidCriteriaCut_equivalences P d).2.1.mp hvalid yTilde hy_mem
    exact not_le_of_gt hviol hholds
  · intro hy_notMem
    obtain ⟨f, u, hfy_lt, hu_lt_hull⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ P.imageSet)
        P.isClosed_convexHull_imageSet hy_notMem
    let π : Fin 2 → ℝ := fun k ↦ -f (Pi.single k 1)
    have hf_eq (y : Fin 2 → ℝ) : -f y = π ⬝ᵥ y := by
      have hy_sum : y = ∑ k : Fin 2, y k • Pi.single k (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy_sum]
      simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib, dotProduct, π]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    refine ⟨{ coeffs := π, rhs := -u }, ?_, ?_⟩
    · rw [(isValidCriteriaCut_equivalences P _).2.1]
      intro y hy
      change π ⬝ᵥ y ≤ -u
      rw [← hf_eq y]
      exact neg_le_neg (hu_lt_hull y hy).le
    · change -u < π ⬝ᵥ yTilde
      rw [← hf_eq yTilde]
      exact neg_lt_neg hfy_lt

/-- **Test problem 3 (`\label{prob:3}`, Multi-objective separation problem,
`sections/BOBC.tex:L158–160`)**: returns `True` iff either $\tilde{x}$ is separable in solution
space or $\tilde{y} = z(\tilde{x})$ is separable in criteria space. -/
def MultiObjSeparationAns {m n : ℕ} (P : BOBLP m n) (xTilde : Fin n → ℝ) : Prop :=
  ExistsSolutionSeparatingCut P xTilde ∨ ExistsCriteriaSeparatingCut P (P.obj xTilde)

/-- Because any valid criteria-space cut pulls back to a valid solution-space cut, **Test problem
3** is equivalent to $\tilde{x} \notin \mathrm{conv}(\mathcal{X})$. -/
theorem multiObjSeparationAns_iff {m n : ℕ} (P : BOBLP m n) (xTilde : Fin n → ℝ) :
    MultiObjSeparationAns P xTilde ↔ xTilde ∉ convexHull ℝ P.feasibleSet := by
  rw [MultiObjSeparationAns, existsSolutionSeparatingCut_iff, existsCriteriaSeparatingCut_iff]
  constructor
  · rintro (hx | hy)
    · exact hx
    · intro hx_in
      apply hy
      rw [← P.image_convexHull_feasibleSet]
      exact ⟨xTilde, hx_in, rfl⟩
  · exact Or.inl

/-! ### 3. Lemma 3.2 -/

/-- Criteria-space lower-bound cut $\lambda \cdot y \ge \lambda \cdot z(\hat{x})$ (written in
$\le$-form as $(-\lambda) \cdot y \le -(\lambda \cdot z(\hat{x}))$) from **Lemma 3.2**
(`\label{lem:lambda_valid_cut}`, `sections/BOBC.tex:L165–171`). -/
def lambdaCriteriaCut {m n : ℕ} (P : BOBLP m n) (lam : Fin 2 → ℝ)
    (xHat : Fin n → ℝ) : CriteriaCut where
  coeffs := -lam
  rhs := -(lam ⬝ᵥ P.obj xHat)

/-- Satisfaction of `lambdaCriteriaCut` means $\lambda \cdot z(\hat{x}) \le \lambda \cdot y$. -/
@[simp]
theorem lambdaCriteriaCut_holds_iff {m n : ℕ} (P : BOBLP m n) (lam : Fin 2 → ℝ)
    (xHat : Fin n → ℝ) (y : Fin 2 → ℝ) :
    (lambdaCriteriaCut P lam xHat).Holds y ↔ lam ⬝ᵥ P.obj xHat ≤ lam ⬝ᵥ y := by
  simp only [CriteriaCut.Holds, lambdaCriteriaCut, neg_dotProduct, neg_le_neg_iff]

/-- **Lemma 3.2 (`\label{lem:lambda_valid_cut}`, `sections/BOBC.tex:L165–177`)**:
Let $\mathrm{conv}(\mathcal{X}) \subseteq \widehat{\mathcal{X}} \subseteq \mathcal{X}'$, let
$\tilde{x} \in \arg\min_{x \in \mathcal{X}'} \lambda \cdot z(x)$, and let
$\hat{x} \in \arg\min_{x \in \widehat{\mathcal{X}}} \lambda \cdot z(x)$.
1. (*Validity*): $\lambda \cdot y \ge \lambda \cdot z(\hat{x})$ (`lambdaCriteriaCut P lam xHat`) is
   valid for $\mathrm{conv}(\mathcal{Y})$ (`IsValidCriteriaCut P`).
2. (*Monotonicity*): $\lambda \cdot z(\tilde{x}) \le \lambda \cdot z(\hat{x})$.
3. (*Exact strict-separation characterization*): `lambdaCriteriaCut P lam xHat` strictly separates
   $\tilde{y} = z(\tilde{x})$ ($\lambda \cdot z(\tilde{x}) < \lambda \cdot z(\hat{x})$) **if and
   only if** $\widehat{\mathcal{X}}$ contains no point achieving $\lambda \cdot z(x) \le
   \lambda \cdot z(\tilde{x})$ (which holds in particular whenever $\tilde{x} \notin
   \widehat{\mathcal{X}}$ is the unique $\lambda$-minimizer on $\mathcal{X}'$). -/
theorem lemma_3_2_lambda_valid_cut {m n : ℕ} (P : BOBLP m n) (lam : Fin 2 → ℝ)
    {X' XHat : Set (Fin n → ℝ)}
    (hconv_sub : convexHull ℝ P.feasibleSet ⊆ XHat) (hXHat_sub : XHat ⊆ X')
    {xTilde xHat : Fin n → ℝ}
    (hxTilde_min : IsMinOn (fun x ↦ lam ⬝ᵥ P.obj x) X' xTilde)
    (hxHat_mem : xHat ∈ XHat)
    (hxHat_min : IsMinOn (fun x ↦ lam ⬝ᵥ P.obj x) XHat xHat) :
    IsValidCriteriaCut P (lambdaCriteriaCut P lam xHat) ∧
      lam ⬝ᵥ P.obj xTilde ≤ lam ⬝ᵥ P.obj xHat ∧
      (lam ⬝ᵥ P.obj xTilde < lam ⬝ᵥ P.obj xHat ↔
        ∀ x ∈ XHat, lam ⬝ᵥ P.obj xTilde < lam ⬝ᵥ P.obj x) ∧
      ((∀ x ∈ X', lam ⬝ᵥ P.obj x ≤ lam ⬝ᵥ P.obj xTilde → x = xTilde) →
        xTilde ∉ XHat →
        lam ⬝ᵥ P.obj xTilde < lam ⬝ᵥ P.obj xHat) := by
  have hvalid : IsValidCriteriaCut P (lambdaCriteriaCut P lam xHat) := by
    intro x hx
    rw [lambdaCriteriaCut_holds_iff]
    exact hxHat_min (hconv_sub (subset_convexHull ℝ P.feasibleSet hx))
  have hmono : lam ⬝ᵥ P.obj xTilde ≤ lam ⬝ᵥ P.obj xHat :=
    hxTilde_min (hXHat_sub hxHat_mem)
  refine ⟨hvalid, hmono, ?_, ?_⟩
  · constructor
    · intro hlt x hx
      exact lt_of_lt_of_le hlt (hxHat_min hx)
    · intro hall
      exact hall xHat hxHat_mem
  · intro huniq hxTilde_notMem
    refine lt_of_le_of_ne hmono ?_
    intro heq
    have hxHat_eq : xHat = xTilde := huniq xHat (hXHat_sub hxHat_mem) heq.symm.le
    exact hxTilde_notMem (hxHat_eq ▸ hxHat_mem)

/-! ### 4. Section 3.2: Multi-Point Separation, Cover Cuts, and
    Algorithm 5 -/

/-- Criteria-space formulation of **Test problem 4 (`\label{def:multi_point_sep}`, Multi-objective
multi-point separation problem, `sections/BOBC.tex:L194–196`)**: a single valid criteria inequality
simultaneously separates every $y \in L'$ from $\mathcal{Y}$. -/
def MultiPointCriteriaSep {m n : ℕ} (P : BOBLP m n) (L' : Set (Fin 2 → ℝ)) : Prop :=
  ∃ d : CriteriaCut, IsValidCriteriaCut P d ∧ ∀ y ∈ L', d.rhs < d.coeffs ⬝ᵥ y

/-- Solution-space formulation of **Test problem 4**: a single
valid solution-space inequality simultaneously separates every $x \in \bigcup_{y \in L'} S(y)$ from
$\mathcal{X}$. -/
def MultiPointSolutionSep {m n : ℕ} (P : BOBLP m n) (L' : Set (Fin 2 → ℝ))
    (S : (Fin 2 → ℝ) → Set (Fin n → ℝ)) : Prop :=
  ∃ c : LinearCut n, IsValidSolutionCut P c ∧ ∀ y ∈ L', ∀ x ∈ S y, c.rhs < c.coeffs ⬝ᵥ x

/-- Forward implication in **Test problem 4**: if `S y` consists
of preimages satisfying $z(x) = y$, then criteria-space multi-point separation of $L'$ implies
solution-space multi-point separation of $\bigcup_{y \in L'} S(y)$. -/
theorem multiPointSolutionSep_of_multiPointCriteriaSep {m n : ℕ} {P : BOBLP m n}
    {L' : Set (Fin 2 → ℝ)} {S : (Fin 2 → ℝ) → Set (Fin n → ℝ)}
    (hpre : ∀ y ∈ L', ∀ x ∈ S y, P.obj x = y)
    (hcrit : MultiPointCriteriaSep P L') :
    MultiPointSolutionSep P L' S := by
  obtain ⟨d, hvalid, hsep⟩ := hcrit
  refine ⟨d.pullback P, (isValidCriteriaCut_equivalences P d).2.2.mp hvalid, ?_⟩
  intro y hy x hx
  have hobj := hpre y hy x hx
  change d.rhs < (d.coeffs ᵥ* P.C) ⬝ᵥ x
  rw [← Matrix.dotProduct_mulVec, ← BOBLP.obj_apply, hobj]
  exact hsep y hy

/-- Compact convex-hull disjointness characterization for `MultiPointCriteriaSep` on any nonempty
compact set $L' \subseteq \mathbb{R}^2$ (including every nonempty finite subset of $\mathcal{L}$):
a single valid criteria inequality separates $L'$ iff $\mathrm{conv}(L') \cap
\mathrm{conv}(\mathcal{Y}) = \emptyset$ (when $L'$ is also convex, or on `convexHull ℝ L'`). -/
theorem multiPointCriteriaSep_iff_disjoint_convexHull {m n : ℕ} (P : BOBLP m n)
    {L' : Finset (Fin 2 → ℝ)} (hne : L'.Nonempty) :
    MultiPointCriteriaSep P (L' : Set (Fin 2 → ℝ)) ↔
      Disjoint (convexHull ℝ (L' : Set (Fin 2 → ℝ))) (convexHull ℝ P.imageSet) := by
  constructor
  · rintro ⟨d, hvalid, hsep⟩
    rw [Set.disjoint_left]
    intro y hy_L hy_P
    have hle_P := (isValidCriteriaCut_equivalences P d).2.1.mp hvalid y hy_P
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hy_L
    obtain ⟨y₀, hy₀⟩ := hne
    have hstrict_sum : d.rhs < d.coeffs ⬝ᵥ y := by
      rw [← hw_eq, dotProduct_sum]
      have hterm_le : ∀ z ∈ L', w z * d.rhs ≤ w z * (d.coeffs ⬝ᵥ z) :=
        fun z hz ↦ mul_le_mul_of_nonneg_left (hsep z hz).le (hw_nn z hz)
      have hex_pos : ∃ z ∈ L', 0 < w z := by
        by_contra hall_zero
        push Not at hall_zero
        have hsum0 : ∑ z ∈ L', w z = 0 :=
          Finset.sum_eq_zero fun z hz ↦ le_antisymm (hall_zero z hz) (hw_nn z hz)
        linarith
      obtain ⟨zStar, hzStar, hw_pos⟩ := hex_pos
      have hstrict_z : w zStar * d.rhs < w zStar * (d.coeffs ⬝ᵥ zStar) :=
        mul_lt_mul_of_pos_left (hsep zStar hzStar) hw_pos
      have hsum_lt :
          ∑ z ∈ L', w z * d.rhs < ∑ z ∈ L', w z * (d.coeffs ⬝ᵥ z) :=
        Finset.sum_lt_sum hterm_le ⟨zStar, hzStar, hstrict_z⟩
      calc
        d.rhs = (∑ z ∈ L', w z) * d.rhs := by rw [hw_sum, one_mul]
        _ = ∑ z ∈ L', w z * d.rhs := Finset.sum_mul _ _ _
        _ < ∑ z ∈ L', w z * (d.coeffs ⬝ᵥ z) := hsum_lt
        _ = ∑ z ∈ L', d.coeffs ⬝ᵥ (w z • z) :=
          Finset.sum_congr rfl fun z _ ↦ by rw [dotProduct_smul, smul_eq_mul]
    exact not_le_of_gt hstrict_sum hle_P
  · intro hdisj
    have hclosed_L : IsClosed (convexHull ℝ (L' : Set (Fin 2 → ℝ))) := by
      obtain ⟨r, M, dM, hMd⟩ := Optimization.exists_halfspacePolyhedron_of_conv_add_cone L' ∅
      have hzero : (PointedCone.hull ℝ ((∅ : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) :
          Set (Fin 2 → ℝ)) = {0} := by simp
      have heq : convexHull ℝ (L' : Set (Fin 2 → ℝ)) = M.halfspacePolyhedron dM := by
        simpa [hzero] using hMd
      rw [heq]
      exact M.isClosed_halfspacePolyhedron dM
    obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
      geometric_hahn_banach_compact_closed
        (convex_convexHull ℝ P.imageSet) P.isCompact_convexHull_imageSet
        (convex_convexHull ℝ (L' : Set (Fin 2 → ℝ))) hclosed_L hdisj.symm
    let π : Fin 2 → ℝ := fun k ↦ f (Pi.single k 1)
    have hf_eq (y : Fin 2 → ℝ) : f y = π ⬝ᵥ y := by
      have hy_sum : y = ∑ k : Fin 2, y k • Pi.single k (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy_sum]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, π]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    refine ⟨{ coeffs := π, rhs := u }, ?_, ?_⟩
    · rw [(isValidCriteriaCut_equivalences P _).2.1]
      intro y hy
      change π ⬝ᵥ y ≤ u
      rw [← hf_eq y]
      exact (hfu y hy).le
    · intro y hy
      change u < π ⬝ᵥ y
      rw [← hf_eq y]
      exact huv.trans (hvf y (subset_convexHull ℝ _ hy))

/-- Knapsack cover predicate (`sections/BOBC.tex:L313`): for constraint row
$i \in \mathrm{Fin}\, m$ with nonnegative weights $A_{i, j} \ge 0$, a subset $S \subseteq
\mathrm{Fin}\, n$ is a cover if $\sum_{j \in S} A_{i, j} > b_i$. -/
def IsKnapsackCover {m n : ℕ} (P : BOBLP m n) (i : Fin m) (S : Finset (Fin n)) : Prop :=
  (∀ j : Fin n, 0 ≤ P.A i j) ∧ P.b i < ∑ j ∈ S, P.A i j

/-- Canonical knapsack cover inequality $\sum_{j \in S} x_j \le |S| - 1$
(`sections/BOBC.tex:L313`). -/
def knapsackCoverCut {n : ℕ} (S : Finset (Fin n)) : LinearCut n where
  coeffs := fun j ↦ if j ∈ S then 1 else 0
  rhs := (S.card : ℝ) - 1

/-- Every knapsack cover $S$ induces a valid solution-space inequality for
$\mathrm{conv}(\mathcal{X})$ and simultaneously separates any set of relaxed points $K$ satisfying
$\sum_{j \in S} x_j > |S| - 1$ (`sections/BOBC.tex:L313`). -/
theorem knapsackCoverCut_valid_and_separates {m n : ℕ} {P : BOBLP m n} {i : Fin m}
    {S : Finset (Fin n)} (hcov : IsKnapsackCover P i S) :
    IsValidSolutionCut P (knapsackCoverCut S) ∧
      ∀ x : Fin n → ℝ,
        (S.card : ℝ) - 1 < ∑ j ∈ S, x j →
          (knapsackCoverCut S).rhs < (knapsackCoverCut S).coeffs ⬝ᵥ x := by
  have hsum_eq (x : Fin n → ℝ) : (knapsackCoverCut S).coeffs ⬝ᵥ x = ∑ j ∈ S, x j := by
    simp only [knapsackCoverCut, dotProduct, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_univ_mem]
  refine ⟨fun x hx ↦ ?_, fun x hviol ↦ ?_⟩
  · change (knapsackCoverCut S).coeffs ⬝ᵥ x ≤ (S.card : ℝ) - 1
    rw [hsum_eq]
    by_contra hall_one
    push Not at hall_one
    have hx_bin := hx.1
    have hx_eq_one : ∀ j ∈ S, x j = 1 := by
      intro j hj
      rcases hx_bin j with h0 | h1
      · exfalso
        have hle_rest :
            ∑ k ∈ S.erase j, x k ≤ ((S.erase j).card : ℝ) := by
          calc
            ∑ k ∈ S.erase j, x k ≤ ∑ _k ∈ S.erase j, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ (hx_bin k).mem_Icc.2
            _ = ((S.erase j).card : ℝ) := by simp
        have htot : ∑ k ∈ S, x k ≤ (S.card : ℝ) - 1 := by
          rw [← Finset.add_sum_erase S _ hj, h0, zero_add]
          have hcard : ((S.erase j).card : ℝ) = (S.card : ℝ) - 1 := by
            have hc := Finset.card_erase_add_one hj
            exact eq_sub_iff_add_eq.mpr (by exact_mod_cast hc)
          linarith
        linarith
      · exact h1
    have hrow : (P.A *ᵥ x) i ≤ P.b i := hx.2 i
    have hge_cov : ∑ j ∈ S, P.A i j ≤ (P.A *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        ∑ j ∈ S, P.A i j = ∑ j ∈ S, P.A i j * x j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hx_eq_one j hj, mul_one]
        _ ≤ ∑ j : Fin n, P.A i j * x j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦
            mul_nonneg (hcov.1 j) (hx_bin j).mem_Icc.1
    linarith [hcov.2]
  · rw [hsum_eq]
    exact hviol

/-- Appending valid solution-space cuts `newCuts` to a subproblem node $\eta$
(`update_cuts_pool(η, I)`, `sections/BOBC.tex:L305`). -/
def addCutsToNode {n : ℕ} (η : SubNode n) (newCuts : List (LinearCut n)) : SubNode n where
  fixedVars := η.fixedVars
  paretoBound := η.paretoBound
  cuts := η.cuts ++ newCuts
  predNadir := η.predNadir

/-- Adding valid cuts preserves the binary feasible set $\mathcal{X}(\eta \cup \mathcal{I}) =
\mathcal{X}(\eta)$ while shrinking the continuous relaxation $\widetilde{\mathcal{X}}(\eta \cup
\mathcal{I}) \subseteq \widetilde{\mathcal{X}}(\eta)$. -/
theorem addCutsToNode_sound_and_tighter {m n : ℕ} (P : BOBLP m n) (η : SubNode n)
    {newCuts : List (LinearCut n)} (hvalid : ∀ c ∈ newCuts, IsValidSolutionCut P c) :
    P.nodeFeasibleSet (addCutsToNode η newCuts) = P.nodeFeasibleSet η ∧
      P.nodeRelaxedSet (addCutsToNode η newCuts) ⊆ P.nodeRelaxedSet η := by
  refine ⟨?_, fun x hx ↦
    ⟨hx.1, hx.2.1, hx.2.2.1, fun c hc ↦ hx.2.2.2 c (List.mem_append_left _ hc)⟩⟩
  apply Set.Subset.antisymm
  · exact fun x hx ↦
      ⟨hx.1, hx.2.1, hx.2.2.1, fun c hc ↦ hx.2.2.2 c (List.mem_append_left _ hc)⟩
  · intro x hx
    refine ⟨hx.1, hx.2.1, hx.2.2.1, fun c hc ↦ ?_⟩
    rcases List.mem_append.mp hc with hc_old | hc_new
    · exact hx.2.2.2 c hc_old
    · exact hvalid c hc_new x hx.1

/-- **Algorithm 5 (`\label{algo:MP_cutting_plane}`, Multi-point cutting plane outer loop,
`sections/BOBC.tex:L270–310`)**: executes up to `maxRounds` (e.g. `5` in `sections/BOBC.tex:L271`)
rounds of multi-point separation `roundGen`, stopping early as soon as fewer than 60% of current
LBS points are cut off (`5 * cutOffCount < 3 * totalCount`). -/
def mpCuttingPlaneLoop {n : ℕ}
    (roundGen : SubNode n → List (LinearCut n) × (ℕ × ℕ)) :
    ℕ → SubNode n → SubNode n
  | 0, η => η
  | k + 1, η =>
      let (cutsFound, counts) := roundGen η
      let η' := addCutsToNode η cutsFound
      if 5 * counts.1 < 3 * counts.2 ∨ cutsFound = [] then
        η'
      else
        mpCuttingPlaneLoop roundGen k η'

/-- **Algorithm 5 Soundness & Termination**: for any multi-point
cut generator `roundGen` returning valid solution-space cuts (and any round cap `maxRounds`, e.g.
`maxRounds = 5`), `mpCuttingPlaneLoop` terminates in at most `maxRounds` rounds, preserves
$\mathcal{X}(\eta)$ identically, tightens $\widetilde{\mathcal{X}}(\eta)$, and induces a tighter
relaxed LBS. -/
theorem mpCuttingPlaneLoop_sound {m n : ℕ} (P : BOBLP m n)
    {roundGen : SubNode n → List (LinearCut n) × (ℕ × ℕ)}
    (hgen : ∀ η c, c ∈ (roundGen η).1 → IsValidSolutionCut P c) :
    ∀ (maxRounds : ℕ) (η : SubNode n),
      let ηOut := mpCuttingPlaneLoop roundGen maxRounds η
      P.nodeFeasibleSet ηOut = P.nodeFeasibleSet η ∧
        P.nodeRelaxedSet ηOut ⊆ P.nodeRelaxedSet η ∧
        upperImage (Multiobjective.paretoFrontSet (P.nodeRelaxedImageSet ηOut)) ⊆
          upperImage (Multiobjective.paretoFrontSet (P.nodeRelaxedImageSet η)) := by
  intro maxRounds
  induction maxRounds with
  | zero =>
    intro η
    exact ⟨rfl, Set.Subset.refl _, Set.Subset.refl _⟩
  | succ k ih =>
    intro η
    have hstep :=
      addCutsToNode_sound_and_tighter P η (fun c hc ↦ hgen η c hc)
    let η' := addCutsToNode η (roundGen η).1
    have hup_step :
        upperImage (Multiobjective.paretoFrontSet (P.nodeRelaxedImageSet η')) ⊆
          upperImage (Multiobjective.paretoFrontSet (P.nodeRelaxedImageSet η)) := by
      have hcomp' : IsCompact (P.nodeRelaxedImageSet η') :=
        (P.isCompact_nodeRelaxedSet η').image P.continuous_obj
      have hcomp : IsCompact (P.nodeRelaxedImageSet η) :=
        (P.isCompact_nodeRelaxedSet η).image P.continuous_obj
      rw [← dominantBoundary_eq_paretoFrontSet, ← dominantBoundary_eq_paretoFrontSet,
        upperImage_dominantBoundary_eq_of_isCompact hcomp',
        upperImage_dominantBoundary_eq_of_isCompact hcomp]
      exact upperImage_mono (Set.image_mono hstep.2)
    unfold mpCuttingPlaneLoop
    dsimp only
    split_ifs
    · exact ⟨hstep.1, hstep.2, hup_step⟩
    · obtain ⟨hfeas_rec, hrel_rec, hup_rec⟩ := ih η'
      exact ⟨hfeas_rec.trans hstep.1, hrel_rec.trans hstep.2, hup_rec.trans hup_step⟩

/-! ### 5. Section 3.3: ILP Solver Cutting Separation & Convex LBS Intersection (Algorithms 6–7) -/

/-- Supporting upper halfspace $\mathcal{H}^\lambda_{\ge}(y^\lambda) = \{y \in \mathbb{R}^2 \mid
\lambda \cdot y^\lambda \le \lambda \cdot y\}$ (`sections/BOBC.tex:L415`). -/
def supportingHalfspace (lam yLam : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {y | lam ⬝ᵥ yLam ≤ lam ⬝ᵥ y}

/-- Intersection $\bigcap_{\lambda \in \Lambda} \mathcal{H}^\lambda_{\ge}(y^\lambda)$ over a family
$\Lambda$ of scalarization weights (`sections/BOBC.tex:L415`, Figure 3b). -/
def scalarizationIntersection (Λ : Set (Fin 2 → ℝ)) (yLam : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    Set (Fin 2 → ℝ) :=
  ⋂ lam ∈ Λ, supportingHalfspace lam (yLam lam)

/-- For any family $\Lambda \subseteq \mathbb{R}^2_{\ge 0}$ and valid lower bounds $y^\lambda$
($\forall y \in \mathcal{Y}(\eta),\; \lambda \cdot y^\lambda \le \lambda \cdot y$), the
intersection $\bigcap_{\lambda \in \Lambda} \mathcal{H}^\lambda_{\ge}(y^\lambda)$ is convex,
closed, upward closed (`upperImage H = H`), and contains $\mathrm{conv}(\mathcal{Y}(\eta)) +
\mathbb{R}^2_{\ge 0}$ (`sections/BOBC.tex:L415–420`). -/
theorem scalarizationIntersection_convex_and_valid {Y : Set (Fin 2 → ℝ)}
    {Λ : Set (Fin 2 → ℝ)} (hΛ_nn : ∀ lam ∈ Λ, 0 ≤ lam)
    {yLam : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hvalid : ∀ lam ∈ Λ, ∀ y ∈ Y, lam ⬝ᵥ yLam lam ≤ lam ⬝ᵥ y) :
    let H := scalarizationIntersection Λ yLam
    Convex ℝ H ∧
      IsClosed H ∧
      upperImage H = H ∧
      upperImage (convexHull ℝ Y) ⊆ H := by
  let H := scalarizationIntersection Λ yLam
  have hconv : Convex ℝ H := by
    refine convex_iInter fun lam ↦ convex_iInter fun _ ↦ ?_
    intro u hu v hv a b ha hb hab
    have hu' : lam ⬝ᵥ yLam lam ≤ lam ⬝ᵥ u := hu
    have hv' : lam ⬝ᵥ yLam lam ≤ lam ⬝ᵥ v := hv
    change lam ⬝ᵥ yLam lam ≤ lam ⬝ᵥ (a • u + b • v)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      lam ⬝ᵥ yLam lam = a * (lam ⬝ᵥ yLam lam) + b * (lam ⬝ᵥ yLam lam) := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * (lam ⬝ᵥ u) + b * (lam ⬝ᵥ v) :=
        add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
  have hclosed : IsClosed H := by
    refine isClosed_iInter fun lam ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous (fun y : Fin 2 → ℝ ↦ lam ⬝ᵥ y) := by
      simp only [dotProduct]
      fun_prop
    exact isClosed_le continuous_const hcont
  have hup : upperImage H = H := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨s, hs, hsy⟩ := mem_upperImage_iff.mp hy
      simp only [H, scalarizationIntersection, Set.mem_iInter, supportingHalfspace,
        Set.mem_ofPred_eq] at hs ⊢
      intro lam hlam
      have hnn := hΛ_nn lam hlam
      have hd : lam ⬝ᵥ s ≤ lam ⬝ᵥ y :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hsy k) (hnn k)
      exact (hs lam hlam).trans hd
    · exact subset_upperImage H
  have hsub : upperImage (convexHull ℝ Y) ⊆ H := by
    have hY_in_H : Y ⊆ H := by
      intro y hy
      simp only [H, scalarizationIntersection, Set.mem_iInter]
      exact fun lam hlam ↦ hvalid lam hlam y hy
    have hhull_in_H : convexHull ℝ Y ⊆ H := convexHull_min hY_in_H hconv
    calc
      upperImage (convexHull ℝ Y) ⊆ upperImage H := upperImage_mono hhull_in_H
      _ = H := hup
  exact ⟨hconv, hclosed, hup, hsub⟩

/-- **Algorithm 7 (`\label{algo:LBS_update_intersect}`, Convex intersection update of LBS with a
hyperplane, `sections/BOBC.tex:L577–606`)**: intersects `upperImage L` with
`supportingHalfspace lam yLam`, eliminating $\{y \in \mathrm{upperImage}(L) \mid \lambda \cdot y <
\lambda \cdot y^\lambda\}$. -/
def lbsIntersectHyperplane (L : Set (Fin 2 → ℝ)) (lam yLam : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  upperImage L ∩ supportingHalfspace lam yLam

/-- **Algorithm 7 Soundness & Two-Case Characterization (`\label{algo:LBS_update_intersect}`,
Figure 4 `\label{fig:intersection_hyoerplane}`, `sections/BOBC.tex:L572–606`)**:
Let $L$ be a valid LBS for $Y$, $\lambda \in \mathbb{R}^2_{> 0}$, and $\lambda \cdot y^\lambda \le
\lambda \cdot y$ for all $y \in Y$. Then $U' = \mathrm{lbsIntersectHyperplane}\, L\, \lambda\,
y^\lambda$ satisfies:
1. $U'$ is upward-closed (`upperImage U' = U'`), tighter than $L$
   ($U' \subseteq \mathrm{upperImage}(L)$), and valid for $Y$ (`IsValidLowerBoundSet Y U'`).
2. **Case 1 (Figure 4a)**: if $y^\lambda \in \mathrm{upperImage}(L)$, then $y^\lambda$ is
   inserted onto the non-dominated boundary `Multiobjective.paretoFrontSet U'`.
3. **Case 2 (Figure 4b)**: if $y^\lambda \notin \mathrm{upperImage}(L)$, then $y^\lambda \notin U'$
   (so $y^\lambda$ is excluded while points with $\lambda \cdot y < \lambda \cdot y^\lambda$ are
   still eliminated). -/
theorem lbsIntersectHyperplane_two_cases {Y L : Set (Fin 2 → ℝ)}
    (hL : IsValidLowerBoundSet Y L) {lam yLam : Fin 2 → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hyLam_valid : ∀ y ∈ Y, lam ⬝ᵥ yLam ≤ lam ⬝ᵥ y) :
    let U' := lbsIntersectHyperplane L lam yLam
    upperImage U' = U' ∧
      U' ⊆ upperImage L ∧
      IsValidLowerBoundSet Y U' ∧
      (yLam ∈ upperImage L → yLam ∈ Multiobjective.paretoFrontSet U') ∧
      (yLam ∉ upperImage L → yLam ∉ U') := by
  let U' := lbsIntersectHyperplane L lam yLam
  have hup : upperImage U' = U' := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨s, hs, hsy⟩ := mem_upperImage_iff.mp hy
      refine ⟨mem_upperImage_of_le hs.1 hsy, ?_⟩
      have hd : lam ⬝ᵥ s ≤ lam ⬝ᵥ y :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hsy k) (hlam_pos k).le
      exact hs.2.trans hd
    · exact subset_upperImage U'
  have hvalid : IsValidLowerBoundSet Y U' := by
    rw [isValidLowerBoundSet_iff, hup]
    exact fun y hy ↦ ⟨hL hy, hyLam_valid y hy⟩
  refine ⟨hup, Set.inter_subset_left, hvalid, ?_, fun hnot hmem ↦ hnot hmem.1⟩
  intro hy_in_up
  have hy_in_U' : yLam ∈ U' := ⟨hy_in_up, show lam ⬝ᵥ yLam ≤ lam ⬝ᵥ yLam from le_rfl⟩
  refine ⟨hy_in_U', fun y' hy' hlt ↦ ?_⟩
  rw [Pi.lt_def] at hlt
  obtain ⟨hle, k₀, hlt_k₀⟩ := hlt
  have hstrict_dot : lam ⬝ᵥ y' < lam ⬝ᵥ yLam := by
    simp only [dotProduct, Fin.sum_univ_two]
    fin_cases k₀
    · have h0 : lam 0 * y' 0 < lam 0 * yLam 0 := mul_lt_mul_of_pos_left hlt_k₀ (hlam_pos 0)
      have h1 : lam 1 * y' 1 ≤ lam 1 * yLam 1 := mul_le_mul_of_nonneg_left (hle 1) (hlam_pos 1).le
      linarith
    · have h0 : lam 0 * y' 0 ≤ lam 0 * yLam 0 := mul_le_mul_of_nonneg_left (hle 0) (hlam_pos 0).le
      have h1 : lam 1 * y' 1 < lam 1 * yLam 1 := mul_lt_mul_of_pos_left hlt_k₀ (hlam_pos 1)
      linarith
  exact not_le_of_gt hstrict_dot hy'.2

/-- **Algorithm 6 (`\label{algo:blackbox_LBS_cut}`, Dichotomic normal properties,
`sections/BOBC.tex:L552`)**: for any ordered pair $(y^l, y^r)$ with $y^l_1 < y^r_1$ and
$y^r_2 < y^l_2$, the perpendicular vector $\lambda = (y^l_2 - y^r_2, y^r_1 - y^l_1)$
(`Multiobjective.chordNormal y^l y^r`) is strictly positive in both coordinates and satisfies
$\lambda \cdot y^l = \lambda \cdot y^r$. -/
theorem dichotomic_chordNormal_pos_and_eq {yl yr : Fin 2 → ℝ}
    (h0 : yl 0 < yr 0) (h1 : yr 1 < yl 1) :
    (∀ k : Fin 2, 0 < Multiobjective.chordNormal yl yr k) ∧
      Multiobjective.chordNormal yl yr ⬝ᵥ yl = Multiobjective.chordNormal yl yr ⬝ᵥ yr :=
  ⟨Multiobjective.chordNormal_pos h0 h1, Multiobjective.chordNormal_dot_eq yl yr⟩

/-! ### 6. Section 3.4: `BOBLB&C(|Λ|)` Aggregation and `Cut&Branch` -/

/-- Equilibrated scalarization weight family (`sections/BOBC.tex:L618`):
for $K \ge 2$ and $k \in \{1, \dots, K - 1\}$, $\lambda^{(k)} = (\frac{k}{K}, 1 - \frac{k}{K})$. -/
noncomputable def equilibratedWeight (K k : ℕ) : Fin 2 → ℝ :=
  ![(k : ℝ) / (K : ℝ), 1 - (k : ℝ) / (K : ℝ)]

/-- Every equilibrated weight $\lambda^{(k)}$ ($1 \le k < K$) is strictly positive and sums to
$1$. -/
theorem equilibratedWeight_pos_and_sum_one {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) :
    (∀ i : Fin 2, 0 < equilibratedWeight K k i) ∧
      equilibratedWeight K k 0 + equilibratedWeight K k 1 = 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkK)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_lt_K : (k : ℝ) < (K : ℝ) := by exact_mod_cast hkK
  have hdiv_pos : 0 < (k : ℝ) / (K : ℝ) := div_pos hk_pos hK_pos
  have hdiv_lt : (k : ℝ) / (K : ℝ) < 1 := (div_lt_one hK_pos).mpr hk_lt_K
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simpa [equilibratedWeight] using hdiv_pos
    · simpa [equilibratedWeight] using sub_pos.mpr hdiv_lt
  · simp [equilibratedWeight]

/-- Predecessor LBS inheritance (`sections/BOBC.tex:L618`, `\cite{ehrgott2007bound}`): any lower
bound set `parentLBS` valid for $\mathcal{Y}(\eta_{\mathrm{pred}})$ remains valid for every child
$\eta'$ with $\mathcal{X}(\eta') \subseteq \mathcal{X}(\eta_{\mathrm{pred}})$, and intersecting
`upperImage parentLBS` with a partial $\Lambda$-scalarization intersection produces a valid LBS for
$\eta'$ tighter than both `parentLBS` and the local $\Lambda$-cuts! -/
theorem partialLambdaLBS_valid_and_tighter {m n : ℕ} (P : BOBLP m n)
    {parent child : SubNode n}
    (hsub : P.nodeFeasibleSet child ⊆ P.nodeFeasibleSet parent)
    {parentLBS : Set (Fin 2 → ℝ)}
    (hparent : IsValidLowerBoundSet (P.nodeImageSet parent) parentLBS)
    {Λ : Set (Fin 2 → ℝ)} (hΛ_nn : ∀ lam ∈ Λ, 0 ≤ lam)
    {yLam : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hlocal : ∀ lam ∈ Λ, ∀ y ∈ P.nodeImageSet child, lam ⬝ᵥ yLam lam ≤ lam ⬝ᵥ y) :
    let combined := upperImage parentLBS ∩ scalarizationIntersection Λ yLam
    IsValidLowerBoundSet (P.nodeImageSet child) combined ∧
      combined ⊆ upperImage parentLBS ∧
      combined ⊆ scalarizationIntersection Λ yLam := by
  let combined := upperImage parentLBS ∩ scalarizationIntersection Λ yLam
  have hchild_parent : IsValidLowerBoundSet (P.nodeImageSet child) parentLBS :=
    (Set.image_mono hsub).trans hparent
  obtain ⟨_, _, hH_up, hH_sub⟩ := scalarizationIntersection_convex_and_valid hΛ_nn hlocal
  have hchild_H : P.nodeImageSet child ⊆ scalarizationIntersection Λ yLam :=
    ((subset_convexHull ℝ _).trans (subset_upperImage _)).trans hH_sub
  have hcomb_up : upperImage combined = combined := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨s, hs, hsy⟩ := mem_upperImage_iff.mp hy
      refine ⟨mem_upperImage_of_le hs.1 hsy, ?_⟩
      rw [← hH_up]
      exact mem_upperImage_iff.mpr ⟨s, hs.2, hsy⟩
    · exact subset_upperImage combined
  refine ⟨?_, Set.inter_subset_left, Set.inter_subset_right⟩
  rw [isValidLowerBoundSet_iff, hcomb_up]
  exact Set.subset_inter hchild_parent hchild_H

/-- **Generic `BOBLB&C` Node Evaluator (`sections/BOBC.tex:L618`,
`sections/experiments.tex:L3–48`)**:
given any cut/LBS oracle `lbsOracle` that assigns to each node $\eta$ with nonempty relaxation a
valid lower bound set `lbsOracle η` for $\mathcal{Y}(\eta)$ (such as MP cuts, ISC cuts, or
$|\Lambda|$-partial predecessor-intersected LBS) and optional heuristic binary solutions
`heurOracle η`, the induced `NodeEvaluator` satisfies `IsSoundNodeEvaluator P`, and therefore
`bobbRun` recovers the **exact** $\mathcal{X}_E$ and $\mathcal{Y}_N$! -/
noncomputable def genericBOBCEvaluator {m n : ℕ} (P : BOBLP m n)
    (lbsOracle : SubNode n → Set (Fin 2 → ℝ))
    (heurOracle : SubNode n → List ((Fin 2 → ℝ) × Finset (Fin n → ℝ)))
    (η : SubNode n) : NodeEvalResult n := by
  classical
  exact
    if hne : (P.nodeRelaxedSet η).Nonempty then
      let lbs := lbsOracle η
      let feasPts : Finset (Fin 2 → ℝ) :=
        P.imageFinset.filter (fun y ↦ y ∈ lbs ∧ (nodeBinaryFiber P η y).Nonempty)
      let fromLBS : List ((Fin 2 → ℝ) × Finset (Fin n → ℝ)) :=
        feasPts.toList.map (fun y ↦ (y, nodeBinaryFiber P η y))
      let leafFound : List ((Fin 2 → ℝ) × Finset (Fin n → ℝ)) :=
        if freeVarsFinset η = ∅ then
          (P.feasibleFinset.filter (fun x ↦ x ∈ P.nodeFeasibleSet η)).toList.map
            (fun x ↦ (P.obj x, {x}))
        else
          []
      let isIntegral : Bool :=
        decide (freeVarsFinset η = ∅ ∨ ∃ y₀ ∈ feasPts, lbs = {y₀})
      .feasible lbs (fromLBS ++ leafFound ++ heurOracle η) isIntegral
    else
      .infeasible

/-- **Main Exactness Theorem for Generic `BOBLB&C` (`arXiv:2410.08722`, Sections 2–3)**:
whenever `lbsOracle` produces valid lower bound sets on feasible subproblems and `heurOracle`
produces valid binary feasible solutions, `genericBOBCEvaluator` is sound and `bobbRun` terminates
finitely under any active-node strategy (`DFS`, `BFS`, or arbitrary) with
$\mathcal{S}(\mathcal{U}) = \mathcal{X}_E$ and $\mathcal{U} = \mathcal{Y}_N$. -/
theorem genericBOBC_exact {m n : ℕ} (P : BOBLP m n)
    {lbsOracle : SubNode n → Set (Fin 2 → ℝ)}
    (hlbs : ∀ η, (P.nodeRelaxedSet η).Nonempty →
      IsValidLowerBoundSet (P.nodeImageSet η) (lbsOracle η))
    {heurOracle : SubNode n → List ((Fin 2 → ℝ) × Finset (Fin n → ℝ))}
    (hheur : ∀ η p, p ∈ heurOracle η →
      p.2.Nonempty ∧ ∀ x ∈ p.2, x ∈ P.feasibleSet ∧ P.obj x = p.1)
    (sel : NodeSelector n) :
    ∃ heval : IsSoundNodeEvaluator P (genericBOBCEvaluator P lbsOracle heurOracle),
      ((bobbRun P (genericBOBCEvaluator P lbsOracle heurOracle) heval sel
          ).state.incumbent.allSolutions : Set (Fin n → ℝ)) = P.efficientSet ∧
        ((bobbRun P (genericBOBCEvaluator P lbsOracle heurOracle) heval sel
          ).state.incumbent.points : Set (Fin 2 → ℝ)) = P.nondominatedSet := by
  classical
  have heval : IsSoundNodeEvaluator P (genericBOBCEvaluator P lbsOracle heurOracle) := by
    intro η
    unfold genericBOBCEvaluator
    by_cases hne : (P.nodeRelaxedSet η).Nonempty
    · simp only [hne, ↓reduceDIte]
      let lbs := lbsOracle η
      let feasPts : Finset (Fin 2 → ℝ) :=
        P.imageFinset.filter (fun y ↦ y ∈ lbs ∧ (nodeBinaryFiber P η y).Nonempty)
      refine ⟨hlbs η hne, ?_, ?_, fun hempty ↦ decide_eq_true (Or.inl hempty)⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp12 | hp_heur
        · rcases List.mem_append.mp hp12 with hp_lbs | hp_leaf
          · obtain ⟨y, hy_list, rfl⟩ := List.mem_map.mp hp_lbs
            obtain ⟨_, _, hfib_ne⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hy_list)
            refine ⟨hfib_ne, fun x hx ↦ ?_⟩
            obtain ⟨hx_node, hx_obj⟩ := mem_nodeBinaryFiber_iff.mp hx
            exact ⟨hx_node.1, hx_obj⟩
          · split_ifs at hp_leaf with hempty_free
            · obtain ⟨x, hx_list, rfl⟩ := List.mem_map.mp hp_leaf
              have hx_flt := Finset.mem_filter.mp (Finset.mem_toList.mp hx_list)
              refine ⟨Finset.singleton_nonempty x, fun z hz ↦ ?_⟩
              rw [Finset.mem_singleton.mp hz]
              exact ⟨hx_flt.2.1, rfl⟩
            · cases hp_leaf
        · exact hheur η p hp_heur
      · intro hint x hx_node hx_eff
        rw [decide_eq_true_eq] at hint
        rcases hint with hempty_free | ⟨y₀, hy₀_fp, hlbs_eq⟩
        · have hx_flt : x ∈ P.feasibleFinset.filter (fun z ↦ z ∈ P.nodeFeasibleSet η) :=
            Finset.mem_filter.mpr ⟨P.mem_feasibleFinset_iff.mpr hx_node.1, hx_node⟩
          refine ⟨(P.obj x, {x}), ?_, rfl, Finset.mem_singleton_self x⟩
          apply List.mem_append_left
          apply List.mem_append_right
          split_ifs
          exact List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx_flt, rfl⟩
        · have hL_sing : IsValidLowerBoundSet (P.nodeImageSet η) {y₀} := hlbs_eq ▸ hlbs η hne
          have hy₀_im : y₀ ∈ P.imageSet :=
            P.mem_imageFinset_iff.mp (Finset.mem_filter.mp hy₀_fp).1
          have hy₀_le : y₀ ≤ P.obj x := by
            obtain ⟨s, hs, hle⟩ := mem_upperImage_iff.mp (hL_sing ⟨x, hx_node, rfl⟩)
            rw [Set.mem_singleton_iff.mp hs] at hle
            exact hle
          have heq_obj : P.obj x = y₀ := by
            by_contra hne_obj
            obtain ⟨x₀, hx₀_feas, rfl⟩ := hy₀_im
            exact hx_eff.2 x₀ hx₀_feas (lt_of_le_of_ne hy₀_le (Ne.symm hne_obj))
          have hx_fib : x ∈ nodeBinaryFiber P η y₀ :=
            mem_nodeBinaryFiber_iff.mpr ⟨hx_node, heq_obj⟩
          refine ⟨(y₀, nodeBinaryFiber P η y₀), ?_, heq_obj.symm, hx_fib⟩
          apply List.mem_append_left
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨y₀, Finset.mem_toList.mpr hy₀_fp, rfl⟩
    · simp only [hne, ↓reduceDIte]
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact fathom_by_infeasibility_sound P η hne
  exact ⟨heval,
    bobbRun_complete_efficientSet P _ heval sel,
    bobbRun_complete_nondominatedSet P _ heval sel⟩

/-- **Cut&Branch Program Augmentation (`sections/BOBC.tex:L622`)**: adjoining `k` root-level valid
cuts `rootCuts : Fin k → LinearCut n` to `P` forms an augmented `BOBLP (m + k) n`. -/
def cutAndBranchBOBLP {m n k : ℕ} (P : BOBLP m n) (rootCuts : Fin k → LinearCut n) :
    BOBLP (m + k) n where
  A := Matrix.of fun i j ↦
    if h : i.1 < m then P.A ⟨i.1, h⟩ j else (rootCuts ⟨i.1 - m, by omega⟩).coeffs j
  b := fun i ↦
    if h : i.1 < m then P.b ⟨i.1, h⟩ else (rootCuts ⟨i.1 - m, by omega⟩).rhs
  C := P.C

/-- **Cut&Branch Soundness (`sections/BOBC.tex:L622`)**: adding valid cuts at the root node
tightens the `BOLP` relaxation ($\widetilde{\mathcal{X}}(P') \subseteq \widetilde{\mathcal{X}}(P)$)
while preserving $\mathcal{X}$, $\mathcal{X}_E$, and $\mathcal{Y}_N$ identically, so solving `P'`
by pure `BOLP` Branch-and-Bound (`bobb_bolp_exact`) recovers the exact efficient and non-dominated
sets of `P`. -/
theorem cutAndBranchBOBLP_exact {m n k : ℕ} (P : BOBLP m n)
    {rootCuts : Fin k → LinearCut n}
    (hvalid : ∀ r : Fin k, IsValidSolutionCut P (rootCuts r))
    (sel : NodeSelector n) :
    let P' := cutAndBranchBOBLP P rootCuts
    P'.relaxedSet ⊆ P.relaxedSet ∧
      P'.feasibleSet = P.feasibleSet ∧
      P'.efficientSet = P.efficientSet ∧
      P'.nondominatedSet = P.nondominatedSet ∧
      ((bobbRun P' (bolpNodeEvaluator P') (isSoundNodeEvaluator_bolp P') sel
          ).state.incumbent.allSolutions : Set (Fin n → ℝ)) = P.efficientSet ∧
      ((bobbRun P' (bolpNodeEvaluator P') (isSoundNodeEvaluator_bolp P') sel
          ).state.incumbent.points : Set (Fin 2 → ℝ)) = P.nondominatedSet := by
  let P' := cutAndBranchBOBLP P rootCuts
  have hrel_sub : P'.relaxedSet ⊆ P.relaxedSet := by
    intro x hx
    refine ⟨hx.1, fun i ↦ ?_⟩
    have hi := hx.2 ⟨i.1, by omega⟩
    simpa [P', cutAndBranchBOBLP, i.2, Matrix.mulVec, dotProduct] using hi
  have hfeas_eq : P'.feasibleSet = P.feasibleSet := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨hx.1, (hrel_sub (P'.feasibleSet_subset_relaxedSet hx)).2⟩
    · intro x hx
      refine ⟨hx.1, fun i ↦ ?_⟩
      by_cases hi : i.1 < m
      · have h0 := hx.2 ⟨i.1, hi⟩
        simpa [P', cutAndBranchBOBLP, hi, Matrix.mulVec, dotProduct] using h0
      · have hcut := hvalid ⟨i.1 - m, by omega⟩ x hx
        simpa [P', cutAndBranchBOBLP, hi, Matrix.mulVec, dotProduct, LinearCut.holds_iff] using
          hcut
  have hobj_eq : P'.obj = P.obj := rfl
  have heff_eq : P'.efficientSet = P.efficientSet := by
    simp only [BOBLP.efficientSet_def, hfeas_eq, hobj_eq]
  have hnd_eq : P'.nondominatedSet = P.nondominatedSet := by
    simp only [BOBLP.nondominatedSet_def, BOBLP.imageSet_def, hfeas_eq, hobj_eq]
  have ⟨hex_eff, hex_nd⟩ := bobb_bolp_exact P' sel
  exact ⟨hrel_sub, hfeas_eq, heff_eq, hnd_eq, hex_eff.trans heff_eq, hex_nd.trans hnd_eq⟩

end Papers.arxiv_2410_08722
