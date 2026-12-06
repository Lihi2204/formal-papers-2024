module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Yang, Trevor Hastie, "A Fast
   Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified
   Sparse Regression Framework", arXiv:2410.03014 (v1), https://arxiv.org/abs/2410.03014.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03014.Defs
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares

import Papers.arxiv_2410_03014.BoxReduction
import PaperLib.Optimization.Convex.PolyhedralRegression.Sparsity

/-!
# Sparsity of Polyhedral Regression Applications (arXiv:2410.03014v1)

Formalization of the polyhedral sparse regression applications in Section 3.3 ("Applications on
sparse regression models") of James Yang and Trevor Hastie, *A Fast Coordinate Descent Method for
High-Dimensional Non-Negative Least Squares using a Unified Sparse Regression Framework*
(`arXiv:2410.03014v1`), together with canonical bridges to `NNLS.IsPrimalOptimal`:

- **Non-negative least squares (NNLS)**: `nnls_sparse` proves that every NNLS problem admits a
  solution with at most `X.rank` strictly positive entries; `isNNLSSol_iff_nnls_isPrimalOptimal`
  and `nnls_isPrimalOptimal_sparse` lift this to `NNLS.IsPrimalOptimal` on `EuclideanSpace`.
- **Bounded-variable least squares (BVLS)**: `bvls_sparse` proves that every feasible BVLS
  problem on finite `[ℓ, u]` admits a solution with at most `X.rank` strictly interior entries,
  and `extBvls_sparse` extends this to extended-real boxes `ℓ, u : p → EReal` with at least one
  finite endpoint per coordinate.
- **Simplex and inequality-simplex least squares (ISLS / SLS)**: `isls_sparse` proves that every
  ISLS problem (`0 ≤ β`, `∑ j, β j ≤ C`) admits a solution with at most `X.rank` strictly positive
  entries, and `sls_sparse` proves that every nonempty SLS problem (`0 ≤ β`, `∑ j, β j = C`)
  admits a solution with at most `X.rank + 1` strictly positive entries.

## Main declarations

- `Papers.arxiv_2410_03014.nnls_sparse`
- `Papers.arxiv_2410_03014.leastSquaresLoss_eq_nnls_primalObj`
- `Papers.arxiv_2410_03014.isNNLSSol_iff_nnls_isPrimalOptimal`
- `Papers.arxiv_2410_03014.nnls_isPrimalOptimal_sparse`
- `Papers.arxiv_2410_03014.bvls_sparse`
- `Papers.arxiv_2410_03014.extBvls_sparse`
- `Papers.arxiv_2410_03014.isls_sparse`
- `Papers.arxiv_2410_03014.sls_sparse`

## Source correspondence

- `theoretical.tex`, Corollary 3.9: `nnls_sparse`, `nnls_isPrimalOptimal_sparse`.
- `theoretical.tex`, Corollary 3.10 and `algorithm.tex`, Section 4:
  `bvls_sparse`, `extBvls_sparse`.
- `theoretical.tex`, Corollary 3.11: `isls_sparse`, `sls_sparse`.

## Formalization Notes

None. (See `Papers/arxiv_2410_03014/LassoModels.lean` and `Papers/arxiv_2410_03014/Errata.lean` for
the box-constrained lasso reparametrization erratum.)
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_03014

/-! ### Non-negative least squares (NNLS) -/

section NNLSApplications

/-- Existence of a sparse non-negative least squares (NNLS) solution: for any `X : Matrix n p ℝ`
and `y : n → ℝ`, there exists `βhat : p → ℝ` minimizing `leastSquaresLoss X y` over `0 ≤ β` with
at most `X.rank` strictly positive coordinates. -/
theorem nnls_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) :
    ∃ βhat : p → ℝ, IsNNLSSol X y βhat ∧ (posSupport βhat).card ≤ X.rank := by
  classical
  let A : Matrix p p ℝ := -1
  let b : p → ℝ := 0
  have hrow (β : p → ℝ) (j : p) : (A *ᵥ β) j = -β j := by
    simp [A, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hmem_iff (β : p → ℝ) : β ∈ A.halfspacePolyhedron b ↔ 0 ≤ β := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def]
    exact forall_congr' fun j ↦ by simp [hrow, b]
  have hne : (A.halfspacePolyhedron b).Nonempty := ⟨0, (hmem_iff 0).mpr le_rfl⟩
  have hS : A.polyhedronMaxAffineSet b = ∅ := by
    ext j
    simp only [Matrix.mem_polyhedronMaxAffineSet_iff, Set.mem_empty_iff_false, iff_false,
      not_forall]
    refine ⟨Pi.single j (1 : ℝ), (hmem_iff _).mpr fun k ↦ ?_, ?_⟩
    · by_cases hjk : k = j <;> simp [hjk]
    · rw [hrow]; simp [b]
  have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    ext j
    have hj := congrFun hu j
    rwa [hrow, Pi.zero_apply, neg_eq_zero] at hj
  obtain ⟨βhat, T, hβhat, hmin, hT, hcard⟩ :=
    polyhedral_reg_sparse_fullDim X A b hne hS hkerA y
  let T₀ : Finset p := T.image Subtype.val
  have hT₀_card : T₀.card = Fintype.card p - X.rank := by
    rw [Finset.card_image_of_injective T Subtype.val_injective, hcard]
  have hdisj : Disjoint (posSupport βhat) T₀ := by
    rw [Finset.disjoint_left]
    intro j hj_pos hj_T₀
    rw [mem_posSupport_iff] at hj_pos
    obtain ⟨⟨j', hj'⟩, hj'T, rfl⟩ := Finset.mem_image.mp hj_T₀
    have hbind := hT ⟨j', hj'⟩ hj'T
    rw [hrow] at hbind
    simp only [b, Pi.zero_apply, neg_eq_zero] at hbind
    linarith
  have hsum_le : (posSupport βhat).card + T₀.card ≤ Fintype.card p := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hrank_le : X.rank ≤ Fintype.card p := rank_le_card_cols X
  refine ⟨βhat, (isNNLSSol_iff).mpr ⟨(hmem_iff βhat).mp hβhat, fun β hβ ↦ ?_⟩, ?_⟩
  · exact hmin β ((hmem_iff β).mpr hβ)
  · omega

/-- Objective equality linking `leastSquaresLoss` to `NNLS.primalObj` on `EuclideanSpace`. -/
lemma leastSquaresLoss_eq_nnls_primalObj {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) :
    leastSquaresLoss X y β = NNLS.primalObj X (WithLp.toLp 2 y) (WithLp.toLp 2 β) := by
  rw [leastSquaresLoss_eq_withLp, NNLS.primalObj_def]
  have h : WithLp.toLp 2 (X *ᵥ (WithLp.toLp 2 β).ofLp) - WithLp.toLp 2 y =
      -WithLp.toLp 2 (y - X *ᵥ β) := by
    ext i
    simp
  rw [h, norm_neg]

/-- Equivalence between `IsNNLSSol` and `NNLS.IsPrimalOptimal` on `WithLp 2`. -/
theorem isNNLSSol_iff_nnls_isPrimalOptimal {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (βhat : p → ℝ) :
    IsNNLSSol X y βhat ↔
      NNLS.IsPrimalOptimal X (WithLp.toLp 2 y) (WithLp.toLp 2 βhat) := by
  rw [isNNLSSol_iff, NNLS.isPrimalOptimal_iff, ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun ⟨h0, hmin⟩ ↦ ⟨h0, fun β hβ ↦ ?_⟩, fun ⟨h0, hmin⟩ ↦ ⟨h0, fun β hβ ↦ ?_⟩⟩
  · rw [← leastSquaresLoss_eq_nnls_primalObj, show β = WithLp.toLp 2 β.ofLp from rfl,
      ← leastSquaresLoss_eq_nnls_primalObj]
    exact hmin β.ofLp fun j ↦ (ProperCone.mem_nonnegOrthant_iff.mp hβ) j
  · rw [leastSquaresLoss_eq_nnls_primalObj, leastSquaresLoss_eq_nnls_primalObj]
    exact hmin (WithLp.toLp 2 β) (ProperCone.mem_nonnegOrthant_iff.mpr hβ)

/-- Sparse `NNLS.IsPrimalOptimal` attainment on canonical `EuclideanSpace` carriers: for any
`X : Matrix n p ℝ` and `y : EuclideanSpace ℝ n`, there exists `xhat : EuclideanSpace ℝ p`
satisfying `NNLS.IsPrimalOptimal X y xhat` with at most `X.rank` strictly positive entries. -/
theorem nnls_isPrimalOptimal_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : EuclideanSpace ℝ n) :
    ∃ xhat : EuclideanSpace ℝ p,
      NNLS.IsPrimalOptimal X y xhat ∧ (posSupport xhat.ofLp).card ≤ X.rank := by
  obtain ⟨βhat, hsol, hcard⟩ := nnls_sparse X y.ofLp
  exact ⟨WithLp.toLp 2 βhat,
    (isNNLSSol_iff_nnls_isPrimalOptimal X y.ofLp βhat).mp hsol, hcard⟩

end NNLSApplications

/-! ### Bounded-variable and simplex least squares (BVLS, ISLS, SLS) -/

section BVLSAndSimplex

/-- Existence of a sparse bounded-variable least squares (BVLS) solution: for any
`X : Matrix n p ℝ`, `y : n → ℝ`, and `ℓ ≤ u`, there exists `βhat : p → ℝ` minimizing
`leastSquaresLoss X y` over `ℓ ≤ β ≤ u` with at most `X.rank` strictly interior coordinates
`ℓ j < βhat j < u j`. -/
theorem bvls_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → ℝ} (hℓu : ℓ ≤ u) :
    ∃ βhat : p → ℝ, IsBVLSSol X y ℓ u βhat ∧
      (bvlsInteriorSupport ℓ u βhat).card ≤ X.rank := by
  have hsum : ∑ j : p, ℓ j ≤ ∑ j : p, u j := Finset.sum_le_sum fun j _ ↦ hℓu j
  obtain ⟨βhat, ⟨h1, h2, _⟩, hmin, hcard⟩ := box_isls_sparse X y ℓ u hℓu hsum
  refine ⟨βhat, (isBVLSSol_iff).mpr ⟨⟨h1, h2⟩, fun β g1 g2 ↦ ?_⟩, hcard⟩
  exact hmin β g1 g2 (Finset.sum_le_sum fun j _ ↦ g2 j)

private lemma extBvls_sparse_strict {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal}
    (hℓ : ∀ i, ℓ i < ⊤) (hu : ∀ i, ⊥ < u i) (hstrict : ∀ i, ℓ i < u i)
    (hbd : ∀ i, ℓ i ≠ ⊥ ∨ u i ≠ ⊤) :
    ∃ βhat : p → ℝ, IsExtBVLSSol X y ℓ u βhat ∧
      (extBvlsInteriorSupport ℓ u βhat).card ≤ X.rank := by
  classical
  let m := {s : Bool × p // if s.1 then u s.2 ≠ ⊤ else ℓ s.2 ≠ ⊥}
  let A : Matrix m p ℝ :=
    Matrix.of fun i k ↦
      match i.1.1 with
      | true => if i.1.2 = k then 1 else 0
      | false => if i.1.2 = k then -1 else 0
  let b : m → ℝ := fun i ↦
    match i.1.1 with
    | true => (u i.1.2).toReal
    | false => -(ℓ i.1.2).toReal
  have hrow_true (β : p → ℝ) (j : p) (hj : u j ≠ ⊤) :
      (A *ᵥ β) ⟨(true, j), hj⟩ = β j := by
    simp [A, Matrix.mulVec, dotProduct]
  have hrow_false (β : p → ℝ) (j : p) (hj : ℓ j ≠ ⊥) :
      (A *ᵥ β) ⟨(false, j), hj⟩ = -β j := by
    simp [A, Matrix.mulVec, dotProduct]
  have hmem_iff (β : p → ℝ) :
      β ∈ A.halfspacePolyhedron b ↔ ∀ j : p, ℓ j ≤ (β j : EReal) ∧ (β j : EReal) ≤ u j := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    constructor
    · intro hβ j
      constructor
      · by_cases hbot : ℓ j = ⊥
        · rw [hbot]; exact bot_le
        · have hj := hβ ⟨(false, j), hbot⟩
          rw [hrow_false] at hj
          dsimp only [b] at hj
          have hle : (ℓ j).toReal ≤ β j := by linarith
          rwa [← EReal.coe_toReal (hℓ j).ne hbot, EReal.coe_le_coe_iff]
      · by_cases htop : u j = ⊤
        · rw [htop]; exact le_top
        · have hj := hβ ⟨(true, j), htop⟩
          rw [hrow_true] at hj
          dsimp only [b] at hj
          have hle : β j ≤ (u j).toReal := hj
          rwa [← EReal.coe_toReal htop (hu j).ne', EReal.coe_le_coe_iff]
    · rintro hβ ⟨⟨bflag, j⟩, hj⟩
      cases bflag
      · rw [hrow_false]
        dsimp only [b]
        have hj' : ℓ j ≠ ⊥ := hj
        have hle := (hβ j).1
        rw [← EReal.coe_toReal (hℓ j).ne hj', EReal.coe_le_coe_iff] at hle
        linarith
      · rw [hrow_true]
        dsimp only [b]
        have hj' : u j ≠ ⊤ := hj
        have hle := (hβ j).2
        rw [← EReal.coe_toReal hj' (hu j).ne', EReal.coe_le_coe_iff] at hle
        exact hle
  let w₀ : p → ℝ := fun j ↦ if ℓ j = ⊥ then (u j).toReal else (ℓ j).toReal
  have hw₀ : w₀ ∈ A.halfspacePolyhedron b := by
    rw [hmem_iff]
    intro j
    dsimp only [w₀]
    split_ifs with hbot
    · have hutop : u j ≠ ⊤ := (hbd j).resolve_left (not_not.mpr hbot)
      rw [hbot, EReal.coe_toReal hutop (hu j).ne']
      exact ⟨bot_le, le_rfl⟩
    · rw [EReal.coe_toReal (hℓ j).ne hbot]
      exact ⟨le_rfl, (hstrict j).le⟩
  have hne : (A.halfspacePolyhedron b).Nonempty := ⟨w₀, hw₀⟩
  have hS : A.polyhedronMaxAffineSet b = ∅ := by
    ext ⟨⟨bflag, j⟩, hj⟩
    simp only [Matrix.mem_polyhedronMaxAffineSet_iff, Set.mem_empty_iff_false, iff_false,
      not_forall]
    cases bflag
    · have hj' : ℓ j ≠ ⊥ := hj
      let t : ℝ := if u j = ⊤ then (ℓ j).toReal + 1 else ((ℓ j).toReal + (u j).toReal) / 2
      have hlt_t : (ℓ j).toReal < t := by
        dsimp only [t]
        split_ifs with htop
        · linarith
        · have hlt_real : (ℓ j).toReal < (u j).toReal := by
            rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hℓ j).ne hj',
              EReal.coe_toReal htop (hu j).ne']
            exact hstrict j
          linarith
      have ht_mem : Function.update w₀ j t ∈ A.halfspacePolyhedron b := by
        rw [hmem_iff]
        intro k
        rw [Function.update_apply]
        split_ifs with hkj
        · subst hkj
          constructor
          · rw [← EReal.coe_toReal (hℓ k).ne hj', EReal.coe_le_coe_iff]
            exact hlt_t.le
          · by_cases htop : u k = ⊤
            · rw [htop]; exact le_top
            · rw [← EReal.coe_toReal htop (hu k).ne', EReal.coe_le_coe_iff]
              have hlt_real : (ℓ k).toReal < (u k).toReal := by
                rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hℓ k).ne hj',
                  EReal.coe_toReal htop (hu k).ne']
                exact hstrict k
              dsimp only [t]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop]
              linarith
        · exact (hmem_iff w₀).mp hw₀ k
      refine ⟨Function.update w₀ j t, ht_mem, ?_⟩
      rw [hrow_false, Function.update_self]
      dsimp only [b]
      linarith
    · have hj' : u j ≠ ⊤ := hj
      let t : ℝ := if ℓ j = ⊥ then (u j).toReal - 1 else ((ℓ j).toReal + (u j).toReal) / 2
      have ht_lt : t < (u j).toReal := by
        dsimp only [t]
        split_ifs with hbot
        · linarith
        · have hlt_real : (ℓ j).toReal < (u j).toReal := by
            rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hℓ j).ne hbot,
              EReal.coe_toReal hj' (hu j).ne']
            exact hstrict j
          linarith
      have ht_mem : Function.update w₀ j t ∈ A.halfspacePolyhedron b := by
        rw [hmem_iff]
        intro k
        rw [Function.update_apply]
        split_ifs with hkj
        · subst hkj
          constructor
          · by_cases hbot : ℓ k = ⊥
            · rw [hbot]; exact bot_le
            · rw [← EReal.coe_toReal (hℓ k).ne hbot, EReal.coe_le_coe_iff]
              have hlt_real : (ℓ k).toReal < (u k).toReal := by
                rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hℓ k).ne hbot,
                  EReal.coe_toReal hj' (hu k).ne']
                exact hstrict k
              dsimp only [t]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbot]
              linarith
          · rw [← EReal.coe_toReal hj' (hu k).ne', EReal.coe_le_coe_iff]
            exact ht_lt.le
        · exact (hmem_iff w₀).mp hw₀ k
      refine ⟨Function.update w₀ j t, ht_mem, ?_⟩
      rw [hrow_true, Function.update_self]
      dsimp only [b]
      exact ht_lt.ne
  have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    ext j
    rcases hbd j with hj | hj
    · have hrow := congrFun hv ⟨(false, j), hj⟩
      rwa [hrow_false, Pi.zero_apply, neg_eq_zero] at hrow
    · have hrow := congrFun hv ⟨(true, j), hj⟩
      rwa [hrow_true, Pi.zero_apply] at hrow
  obtain ⟨βhat, T, hβhat, hmin, hT, hcard⟩ :=
    polyhedral_reg_sparse_fullDim X A b hne hS hkerA y
  let proj : {i // i ∉ A.polyhedronMaxAffineSet b} → p := fun i ↦ i.1.1.2
  have hproj_inj : Set.InjOn proj (T : Set {i // i ∉ A.polyhedronMaxAffineSet b}) := by
    rintro ⟨⟨⟨b₁, j₁⟩, hj₁⟩, hi₁⟩ hmem₁ ⟨⟨⟨b₂, j₂⟩, hj₂⟩, hi₂⟩ hmem₂ heq
    dsimp only [proj] at heq
    subst heq
    have hb₁ := hT _ hmem₁
    have hb₂ := hT _ hmem₂
    cases b₁ <;> cases b₂
    · rfl
    · rw [hrow_false] at hb₁
      rw [hrow_true] at hb₂
      dsimp only [b] at hb₁ hb₂
      have heq_real : (ℓ j₁).toReal = (u j₁).toReal := by linarith
      have h1 : (ℓ j₁) = ((ℓ j₁).toReal : EReal) := (EReal.coe_toReal (hℓ j₁).ne hj₁).symm
      have h2 : (u j₁) = ((u j₁).toReal : EReal) := (EReal.coe_toReal hj₂ (hu j₁).ne').symm
      have hlt := hstrict j₁
      rw [h1, h2, heq_real] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · rw [hrow_true] at hb₁
      rw [hrow_false] at hb₂
      dsimp only [b] at hb₁ hb₂
      have heq_real : (ℓ j₁).toReal = (u j₁).toReal := by linarith
      have h1 : (ℓ j₁) = ((ℓ j₁).toReal : EReal) := (EReal.coe_toReal (hℓ j₁).ne hj₂).symm
      have h2 : (u j₁) = ((u j₁).toReal : EReal) := (EReal.coe_toReal hj₁ (hu j₁).ne').symm
      have hlt := hstrict j₁
      rw [h1, h2, heq_real] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · rfl
  let T₀ : Finset p := T.image proj
  have hT₀_card : T₀.card = Fintype.card p - X.rank := by
    rw [Finset.card_image_of_injOn hproj_inj, hcard]
  have hdisj : Disjoint (extBvlsInteriorSupport ℓ u βhat) T₀ := by
    rw [Finset.disjoint_left]
    intro j hj_int hj_T₀
    rw [mem_extBvlsInteriorSupport_iff] at hj_int
    obtain ⟨⟨⟨⟨bflag, j'⟩, hj'⟩, hi'⟩, hiT, hpi⟩ := Finset.mem_image.mp hj_T₀
    dsimp only [proj] at hpi
    subst hpi
    have hbind := hT _ hiT
    cases bflag
    · rw [hrow_false] at hbind
      dsimp only [b] at hbind
      have hβeq : (βhat j' : EReal) = ℓ j' := by
        have : βhat j' = (ℓ j').toReal := by linarith
        rw [this, EReal.coe_toReal (hℓ j').ne hj']
      exact (lt_irrefl (ℓ j')) (hj_int.1.trans_eq hβeq)
    · rw [hrow_true] at hbind
      dsimp only [b] at hbind
      have hβeq : (βhat j' : EReal) = u j' := by
        rw [hbind, EReal.coe_toReal hj' (hu j').ne']
      exact (lt_irrefl (u j')) (hβeq ▸ hj_int.2)
  have hsum_le : (extBvlsInteriorSupport ℓ u βhat).card + T₀.card ≤ Fintype.card p := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hrank_le : X.rank ≤ Fintype.card p := rank_le_card_cols X
  refine ⟨βhat, (isExtBVLSSol_iff).mpr ⟨(hmem_iff βhat).mp hβhat, fun β hβ ↦ ?_⟩, ?_⟩
  · exact hmin β ((hmem_iff β).mpr hβ)
  · omega

/-- Existence of a sparse extended-real bounded-variable least squares (BVLS) solution: for any
`X : Matrix n p ℝ`, `y : n → ℝ`, and nonempty extended-real box `ℓ ≤ u` with `ℓ i < ⊤`,
`⊥ < u i`, and at least one finite endpoint (`ℓ i ≠ ⊥ ∨ u i ≠ ⊤`) on each coordinate, there
exists `βhat : p → ℝ` minimizing `leastSquaresLoss X y` over `ℓ ≤ β ≤ u` with at most `X.rank`
strictly interior coordinates `ℓ j < (βhat j : EReal) < u j`. -/
theorem extBvls_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → EReal}
    (hℓ : ∀ i, ℓ i < ⊤) (hu : ∀ i, ⊥ < u i) (hℓu : ℓ ≤ u)
    (hbd : ∀ i, ℓ i ≠ ⊥ ∨ u i ≠ ⊤) :
    ∃ βhat : p → ℝ, IsExtBVLSSol X y ℓ u βhat ∧
      (extBvlsInteriorSupport ℓ u βhat).card ≤ X.rank := by
  classical
  let p' := {j : p // ℓ j < u j}
  let lift : (p' → ℝ) → (p → ℝ) := fun β' j ↦
    if h : ℓ j < u j then β' ⟨j, h⟩ else (ℓ j).toReal
  let restrict : (p → ℝ) → (p' → ℝ) := fun β j ↦ β j.1
  let X' : Matrix n p' ℝ := X.submatrix id Subtype.val
  let y' : n → ℝ := fun i ↦ y i - ∑ j : p, if ℓ j < u j then 0 else X i j * (ℓ j).toReal
  let ℓ' : p' → EReal := fun j ↦ ℓ j.1
  let u' : p' → EReal := fun j ↦ u j.1
  have hloss_lift : ∀ β' : p' → ℝ,
      leastSquaresLoss X y (lift β') = leastSquaresLoss X' y' β' := by
    intro β'
    simp only [leastSquaresLoss_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : (X *ᵥ lift β') i =
        (X' *ᵥ β') i + ∑ j : p, if ℓ j < u j then 0 else X i j * (ℓ j).toReal := by
      have hsplit_sum : ∀ j : p, X i j * lift β' j =
          (if h : ℓ j < u j then X i j * β' ⟨j, h⟩ else 0) +
          (if ℓ j < u j then 0 else X i j * (ℓ j).toReal) := by
        intro j
        by_cases h : ℓ j < u j <;> simp [lift, h]
      rw [Matrix.mulVec, dotProduct]
      simp_rw [hsplit_sum, Finset.sum_add_distrib]
      congr 1
      have hsub : (∑ j : p, if h : ℓ j < u j then X i j * β' ⟨j, h⟩ else 0) =
          ∑ j : p', X i j.1 * β' j := by
        have h1 : (∑ j : p, if h : ℓ j < u j then X i j * β' ⟨j, h⟩ else 0) =
            ∑ j ∈ Finset.univ.filter (fun j ↦ ℓ j < u j),
              if h : ℓ j < u j then X i j * β' ⟨j, h⟩ else 0 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
        rw [h1, ← Finset.sum_coe_sort (Finset.univ.filter (fun j ↦ ℓ j < u j))]
        let e : p' ≃ ↥(Finset.univ.filter (fun j ↦ ℓ j < u j)) :=
          { toFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩⟩
            invFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact (Fintype.sum_equiv e _ _ fun j ↦ by simp [e, j.2]).symm
      rw [hsub]
      rfl
    rw [hsplit]
    dsimp only [y']
    ring
  have hfixed : ∀ {j : p}, ¬ ℓ j < u j → ℓ j = u j ∧ ℓ j ≠ ⊥ := by
    intro j hnot
    have heq : ℓ j = u j := le_antisymm (hℓu j) (le_of_not_gt hnot)
    have hne : ℓ j ≠ ⊥ := by rw [heq]; exact (hu j).ne'
    exact ⟨heq, hne⟩
  have hlift_mem : ∀ {β' : p' → ℝ},
      (∀ j : p', ℓ' j ≤ (β' j : EReal) ∧ (β' j : EReal) ≤ u' j) →
      ∀ j : p, ℓ j ≤ (lift β' j : EReal) ∧ (lift β' j : EReal) ≤ u j := by
    intro β' hβ' j
    by_cases h : ℓ j < u j
    · simp only [lift, h, ↓reduceDIte]
      exact hβ' ⟨j, h⟩
    · obtain ⟨heq, hne⟩ := hfixed h
      simp only [lift, h, ↓reduceDIte]
      rw [EReal.coe_toReal (hℓ j).ne hne]
      exact ⟨le_rfl, heq.le⟩
  have hlift_restrict : ∀ {β : p → ℝ},
      (∀ j : p, ℓ j ≤ (β j : EReal) ∧ (β j : EReal) ≤ u j) →
      lift (restrict β) = β := by
    intro β hβ
    ext j
    by_cases h : ℓ j < u j
    · simp [lift, restrict, h]
    · obtain ⟨heq, hne⟩ := hfixed h
      simp only [lift, h, ↓reduceDIte]
      have h1 := (hβ j).1
      have h2 := (hβ j).2
      rw [← heq] at h2
      exact EReal.coe_injective
        ((EReal.coe_toReal (hℓ j).ne hne).trans (le_antisymm h1 h2))
  obtain ⟨βhat', hsol', hcard'⟩ := extBvls_sparse_strict X' y'
    (fun j ↦ hℓ j.1) (fun j ↦ hu j.1) (fun j ↦ j.2) (fun j ↦ hbd j.1)
  rw [isExtBVLSSol_iff] at hsol'
  refine ⟨lift βhat', (isExtBVLSSol_iff).mpr ⟨hlift_mem hsol'.1, fun β hβ ↦ ?_⟩, ?_⟩
  · rw [hloss_lift, ← hlift_restrict hβ, hloss_lift]
    exact hsol'.2 (restrict β) fun j ↦ hβ j.1
  · have hsub : extBvlsInteriorSupport ℓ u (lift βhat') ⊆
        (extBvlsInteriorSupport ℓ' u' βhat').image Subtype.val := by
      intro j hj
      rw [mem_extBvlsInteriorSupport_iff] at hj
      have hlt : ℓ j < u j := hj.1.trans hj.2
      rw [Finset.mem_image]
      refine ⟨⟨j, hlt⟩, ?_, rfl⟩
      rw [mem_extBvlsInteriorSupport_iff]
      simpa [lift, hlt, ℓ', u'] using hj
    calc (extBvlsInteriorSupport ℓ u (lift βhat')).card
        ≤ ((extBvlsInteriorSupport ℓ' u' βhat').image Subtype.val).card :=
          Finset.card_le_card hsub
      _ ≤ (extBvlsInteriorSupport ℓ' u' βhat').card := Finset.card_image_le
      _ ≤ X'.rank := hcard'
      _ ≤ X.rank := rank_submatrix_cols_le X Subtype.val

/-- Existence of a sparse inequality-simplex constrained least squares (ISLS) solution: for any
`X : Matrix n p ℝ`, `y : n → ℝ`, and `0 ≤ C`, there exists `βhat : p → ℝ` minimizing
`leastSquaresLoss X y` over `0 ≤ β` and `∑ j, β j ≤ C` with at most `X.rank` strictly positive
coordinates. -/
theorem isls_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ βhat : p → ℝ, IsISLSSol X y C βhat ∧ (posSupport βhat).card ≤ X.rank := by
  classical
  rcases Nat.eq_zero_or_pos X.rank with hrank0 | hrank_pos
  · have hrange0 : LinearMap.range X.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hrank0
    have hX0 : ∀ β : p → ℝ, X *ᵥ β = 0 := fun β ↦ by
      rw [← @Submodule.mem_bot ℝ (n → ℝ), ← hrange0]
      exact LinearMap.mem_range_self X.mulVecLin β
    refine ⟨0, (isISLSSol_iff).mpr ⟨⟨le_rfl, by simp [hC]⟩, fun β _ _ ↦ ?_⟩, ?_⟩
    · simp only [leastSquaresLoss_apply, hX0, Pi.zero_apply, sub_zero, le_rfl]
    · have hempty : posSupport (0 : p → ℝ) = ∅ := by ext j; simp
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · let ℓ : p → ℝ := 0
    let u : p → ℝ := fun _ ↦ C
    have hℓu : ℓ ≤ u := fun _ ↦ hC
    have hsumℓ : ∑ j : p, ℓ j ≤ C := by simp [ℓ, hC]
    obtain ⟨βhat, ⟨h1, _, h3⟩, hmin, hcard⟩ := box_isls_sparse X y ℓ u hℓu hsumℓ
    have hsol : IsISLSSol X y C βhat := by
      rw [isISLSSol_iff]
      refine ⟨⟨h1, h3⟩, fun β g1 g3 ↦ ?_⟩
      exact hmin β g1
        (fun j ↦ (Finset.single_le_sum (fun k _ ↦ g1 k) (Finset.mem_univ j)).trans g3) g3
    refine ⟨βhat, hsol, ?_⟩
    by_cases hex : ∃ j₀ : p, 0 < βhat j₀ ∧ βhat j₀ = C
    · obtain ⟨j₀, hj₀_pos, hj₀_eq⟩ := hex
      have hsub : posSupport βhat ⊆ {j₀} := by
        intro j hj
        rw [mem_posSupport_iff] at hj
        rw [Finset.mem_singleton]
        by_contra hj_ne
        have hle2 := Finset.add_le_sum (fun k _ ↦ h1 k) (Finset.mem_univ j₀)
          (Finset.mem_univ j) (Ne.symm hj_ne)
        linarith
      exact (Finset.card_le_card hsub).trans (by simp; omega)
    · push Not at hex
      have hsub : posSupport βhat ⊆ bvlsInteriorSupport ℓ u βhat := by
        intro j hj
        rw [mem_posSupport_iff] at hj
        rw [mem_bvlsInteriorSupport_iff]
        have hle := (Finset.single_le_sum (fun k _ ↦ h1 k) (Finset.mem_univ j)).trans h3
        exact ⟨hj, lt_of_le_of_ne hle (hex j hj)⟩
      exact (Finset.card_le_card hsub).trans hcard

private lemma sls_subspace_props {p : Type*} [Fintype p] [DecidableEq p] (j₀ : p) :
    let d := {j : p // j ≠ j₀}
    let V : Matrix p d ℝ := Matrix.of fun i j ↦ if i = j.1 then 1 else if i = j₀ then -1 else 0
    Fintype.card d = Fintype.card p - 1 ∧
    LinearMap.ker V.mulVecLin = ⊥ ∧
    (∀ u : d → ℝ, ∑ i : p, (V *ᵥ u) i = 0) ∧
    (∀ (u : d → ℝ) {i : p} (hi : i ≠ j₀), (V *ᵥ u) i = u ⟨i, hi⟩) := by
  classical
  intro d V
  let e : d ≃ ↥(Finset.univ.erase j₀) :=
    { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
      invFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card d = Fintype.card p - 1 := by
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ]
  have hV_j₀ (u : d → ℝ) : (V *ᵥ u) j₀ = -∑ j : d, u j := by
    simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j₀ ≠ j.1 := j.2.symm
    simp [hj]
  have hV_ne (u : d → ℝ) {i : p} (hi : i ≠ j₀) : (V *ᵥ u) i = u ⟨i, hi⟩ := by
    simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have h1 : (∑ j : d, (if i = j.1 then (1 : ℝ) else if i = j₀ then -1 else 0) * u j) =
        ∑ j : d, if (⟨i, hi⟩ : d) = j then u j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j.1
      · simp [hij]
      · have hne' : (⟨i, hi⟩ : d) ≠ j := fun h ↦ hij (congrArg Subtype.val h)
        simp [hij, hi, hne']
    rw [h1, Finset.sum_ite_eq]
    simp
  have hVker : LinearMap.ker V.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    ext j
    have hj := congrFun hu j.1
    rwa [hV_ne u j.2, Pi.zero_apply] at hj
  have hVsum (u : d → ℝ) : ∑ i : p, (V *ᵥ u) i = 0 := by
    have hsum_erase : (∑ i ∈ Finset.univ.erase j₀, (V *ᵥ u) i) = ∑ j : d, u j := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase j₀)]
      exact Fintype.sum_equiv e.symm _ _ fun i ↦ hV_ne u (Finset.mem_erase.mp i.2).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hV_j₀, hsum_erase]
    ring
  exact ⟨hcard, hVker, hVsum, hV_ne⟩

/-- Existence of a sparse simplex constrained least squares (SLS) solution: for any nonempty
`p`, `X : Matrix n p ℝ`, `y : n → ℝ`, and `0 ≤ C`, there exists `βhat : p → ℝ` minimizing
`leastSquaresLoss X y` over `0 ≤ β` and `∑ j, β j = C` with at most `X.rank + 1` strictly positive
coordinates (where `[Nonempty p]` ensures feasibility when `0 < C`). -/
theorem sls_sparse {n p : Type*} [Fintype n] [Fintype p] [Nonempty p]
    (X : Matrix n p ℝ) (y : n → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ βhat : p → ℝ, IsSLSSol X y C βhat ∧ (posSupport βhat).card ≤ X.rank + 1 := by
  classical
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · refine ⟨0, (isSLSSol_iff).mpr ⟨⟨le_rfl, by simp⟩, fun β g1 g2 ↦ ?_⟩, ?_⟩
    · have hβ0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ g1 j).mp g2
      have hβeq : β = 0 := funext fun j ↦ hβ0 j (Finset.mem_univ j)
      rw [hβeq]
    · have hempty : posSupport (0 : p → ℝ) = ∅ := by ext j; simp
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · let m := p ⊕ Unit ⊕ Unit
    let A : Matrix m p ℝ :=
      Matrix.of fun i k ↦ match i with
        | Sum.inl j => if j = k then -1 else 0
        | Sum.inr (Sum.inl ()) => 1
        | Sum.inr (Sum.inr ()) => -1
    let b : m → ℝ := Sum.elim 0 (Sum.elim (fun _ ↦ C) (fun _ ↦ -C))
    have hrow_inl (β : p → ℝ) (j : p) : (A *ᵥ β) (Sum.inl j) = -β j := by
      simp [A, Matrix.mulVec, dotProduct]
    have hrow_inr1 (β : p → ℝ) : (A *ᵥ β) (Sum.inr (Sum.inl ())) = ∑ j : p, β j := by
      simp [A, Matrix.mulVec, dotProduct]
    have hrow_inr2 (β : p → ℝ) : (A *ᵥ β) (Sum.inr (Sum.inr ())) = -∑ j : p, β j := by
      simp [A, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    have hmem_iff (β : p → ℝ) :
        β ∈ A.halfspacePolyhedron b ↔ 0 ≤ β ∧ ∑ j : p, β j = C := by
      rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
      constructor
      · intro hβ
        have h1 : 0 ≤ β := fun j ↦ by
          have hj := hβ (Sum.inl j); rw [hrow_inl] at hj; simpa [b] using hj
        have h2 : ∑ j : p, β j ≤ C := by
          have hj := hβ (Sum.inr (Sum.inl ())); rw [hrow_inr1] at hj; simpa [b] using hj
        have h3 : C ≤ ∑ j : p, β j := by
          have hj := hβ (Sum.inr (Sum.inr ())); rw [hrow_inr2] at hj; simpa [b] using hj
        exact ⟨h1, le_antisymm h2 h3⟩
      · rintro ⟨h1, h2⟩ (j | ⟨⟩ | ⟨⟩)
        · rw [hrow_inl]; simpa [b] using h1 j
        · rw [hrow_inr1]; simpa [b] using h2.le
        · rw [hrow_inr2]; simpa [b] using h2.ge
    let j₀ : p := Classical.arbitrary p
    have hsingle_mem (j : p) : Pi.single j C ∈ A.halfspacePolyhedron b :=
      (hmem_iff _).mpr ⟨fun k ↦ by by_cases hkj : k = j <;> simp [hkj, hC], by simp⟩
    have hne : (A.halfspacePolyhedron b).Nonempty := ⟨Pi.single j₀ C, hsingle_mem j₀⟩
    let S := A.polyhedronMaxAffineSet b
    have hS_inr1 : Sum.inr (Sum.inl ()) ∈ S :=
      (Matrix.mem_polyhedronMaxAffineSet_iff).mpr fun β hβ ↦ by
        rw [hrow_inr1]; exact ((hmem_iff β).mp hβ).2
    have hS_inr2 : Sum.inr (Sum.inr ()) ∈ S :=
      (Matrix.mem_polyhedronMaxAffineSet_iff).mpr fun β hβ ↦ by
        rw [hrow_inr2]; simp [b, ((hmem_iff β).mp hβ).2]
    have hS_inl (j : p) : Sum.inl j ∉ S := fun h ↦ by
      have hbind := (Matrix.mem_polyhedronMaxAffineSet_iff).mp h (Pi.single j C) (hsingle_mem j)
      rw [hrow_inl] at hbind
      simp only [b, Sum.elim_inl, Pi.zero_apply, Pi.single_eq_same, neg_eq_zero] at hbind
      linarith
    let d := {j : p // j ≠ j₀}
    let V : Matrix p d ℝ :=
      Matrix.of fun i j ↦ if i = j.1 then 1 else if i = j₀ then -1 else 0
    obtain ⟨hd_card, hVker, hVsum, hV_ne⟩ := sls_subspace_props j₀
    let A_S := A.submatrix (Subtype.val : S → m) id
    have hVA : A_S * V = 0 := by
      ext ⟨i, hi⟩ j
      have hcol : (A_S * V) ⟨i, hi⟩ j = (A_S *ᵥ (V *ᵥ Pi.single j 1)) ⟨i, hi⟩ := by
        rw [Matrix.mulVec_single, Matrix.mul_apply]; simp [Matrix.mulVec, dotProduct]
      rw [hcol]
      rcases i with k | ⟨⟩ | ⟨⟩
      · exact False.elim (hS_inl k hi)
      · change (A *ᵥ (V *ᵥ Pi.single j 1)) (Sum.inr (Sum.inl ())) = 0; rw [hrow_inr1, hVsum]
      · change (A *ᵥ (V *ᵥ Pi.single j 1)) (Sum.inr (Sum.inr ())) = 0
        rw [hrow_inr2, hVsum, neg_zero]
    have hAS_rank : A_S.rank = 1 := by
      let w₀ : p → ℝ := Pi.single j₀ 1
      have hrange : LinearMap.range A_S.mulVecLin = Submodule.span ℝ {A_S *ᵥ w₀} := by
        apply le_antisymm
        · rintro _ ⟨u, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨∑ k : p, u k, ?_⟩
          ext ⟨i, hi⟩
          rcases i with k | ⟨⟩ | ⟨⟩
          · exact False.elim (hS_inl k hi)
          · change (∑ k : p, u k) * (A *ᵥ w₀) (Sum.inr (Sum.inl ())) =
              (A *ᵥ u) (Sum.inr (Sum.inl ()))
            rw [hrow_inr1, hrow_inr1]; simp [w₀]
          · change (∑ k : p, u k) * (A *ᵥ w₀) (Sum.inr (Sum.inr ())) =
              (A *ᵥ u) (Sum.inr (Sum.inr ()))
            rw [hrow_inr2, hrow_inr2]; simp [w₀]
        · rw [Submodule.span_singleton_le_iff_mem]
          exact LinearMap.mem_range_self A_S.mulVecLin w₀
      have hne0 : A_S *ᵥ w₀ ≠ 0 := fun h0 ↦ by
        have h1 := congrFun h0 ⟨Sum.inr (Sum.inl ()), hS_inr1⟩
        change (A *ᵥ w₀) (Sum.inr (Sum.inl ())) = 0 at h1
        rw [hrow_inr1] at h1; simp [w₀] at h1
      rw [Matrix.rank, hrange, finrank_span_singleton hne0]
    have hd : Fintype.card d = A.polyhedronDim b := by
      rw [hd_card, Matrix.polyhedronDim_def, hAS_rank]
    have hker_compl : LinearMap.ker
        (A.submatrix (Subtype.val : {i // i ∉ S} → m) id * V).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hu
      ext j
      have hj := congrFun hu ⟨Sum.inl j.1, hS_inl j.1⟩
      change (A *ᵥ (V *ᵥ u)) (Sum.inl j.1) = 0 at hj
      rwa [hrow_inl, hV_ne u j.2, neg_eq_zero] at hj
    have hker : LinearMap.ker (X * V).mulVecLin ⊓
        LinearMap.ker (A.submatrix (Subtype.val : {i // i ∉ S} → m) id * V).mulVecLin = ⊥ := by
      rw [hker_compl, inf_bot_eq]
    obtain ⟨βhat, T, hβhat, hmin, hT, _, _, hcard, _⟩ :=
      PaperLib.Matrix.exists_sparse_polyhedral_least_squares X A b hne V hd hVker hVA hker y
    let proj : {i // i ∉ S} → p := fun i ↦ Sum.elim id (fun _ ↦ j₀) i.1
    have hproj_inj : Function.Injective proj := by
      rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
      rcases i₁ with j₁ | ⟨⟩ | ⟨⟩
      · rcases i₂ with j₂ | ⟨⟩ | ⟨⟩
        · simp only [proj, Sum.elim_inl, id_eq] at heq; subst heq; rfl
        · exact False.elim (hi₂ hS_inr1)
        · exact False.elim (hi₂ hS_inr2)
      · exact False.elim (hi₁ hS_inr1)
      · exact False.elim (hi₁ hS_inr2)
    let T₀ : Finset p := T.image proj
    have hT₀_card : T₀.card = (Fintype.card p - 1) - (X * V).rank := by
      rw [Finset.card_image_of_injective T hproj_inj, hcard, ← hd, hd_card]
    have hdisj : Disjoint (posSupport βhat) T₀ := by
      rw [Finset.disjoint_left]
      intro j hj_pos hj_T₀
      rw [mem_posSupport_iff] at hj_pos
      obtain ⟨⟨i, hi⟩, hiT, hpi⟩ := Finset.mem_image.mp hj_T₀
      have hbind := (Matrix.mem_polyhedronBindingSet_iff).mp (hT ⟨i, hi⟩ hiT)
      rcases i with k | ⟨⟩ | ⟨⟩
      · simp only [proj, Sum.elim_inl, id_eq] at hpi; subst hpi
        rw [hrow_inl] at hbind
        simp only [b, Sum.elim_inl, Pi.zero_apply, neg_eq_zero] at hbind
        linarith
      · exact False.elim (hi hS_inr1)
      · exact False.elim (hi hS_inr2)
    have hsum_le : (posSupport βhat).card + T₀.card ≤ Fintype.card p := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hXV_le_d : (X * V).rank ≤ Fintype.card p - 1 := by
      have h := rank_le_card_cols (X * V)
      rwa [hd_card] at h
    have hXV_le_X : (X * V).rank ≤ X.rank := by
      have hrange : LinearMap.range (X * V).mulVecLin ≤ LinearMap.range X.mulVecLin := by
        rintro _ ⟨u, rfl⟩
        exact ⟨V *ᵥ u, by simp [Matrix.mulVec_mulVec]⟩
      exact Submodule.finrank_mono hrange
    have hp_pos : 0 < Fintype.card p := Fintype.card_pos
    refine ⟨βhat, (isSLSSol_iff).mpr ⟨(hmem_iff βhat).mp hβhat, fun β g1 g2 ↦ ?_⟩, ?_⟩
    · rw [leastSquaresLoss_eq_withLp, leastSquaresLoss_eq_withLp]
      exact hmin β ((hmem_iff β).mpr ⟨g1, g2⟩)
    · omega

end BVLSAndSimplex

end Papers.arxiv_2410_03014
