module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22683.ProblemSetup

/-!
# Applications: Max-Cut SDP, Linear SVM, Lasso, and ALM Subproblem Reformulation

This module formalizes Section 5 (`sec:numerical-experimetns`) and Appendix F
(`appendix:sec:numerical-experiment`) of Liao–Ding–Zheng (`arXiv:2410.22683v1`):

1. **SDP relaxation of Max-Cut (`main-SDP.tex:583-590`, `1693-1702`)**: diagonal extraction
   `maxCutDiagOp`, right-hand side `maxCutOnes`, surjectivity `maxCutDiagOp_surjective`, primal
   feasibility `mem_primalFeasible_maxCut_iff`, unconditional primal and dual Slater conditions
   `hasPrimalSlater_maxCut` and `hasDualSlater_maxCut`, strong duality, and nonempty compact
   primal and dual solution sets for every symmetric cost matrix `C`.
2. **Linear SVM conic equivalence (`main-SDP.tex:591-600`, `1703-1717`)**: exact epigraph
   reformulation equating `svmHingeObj` to the pointwise infimum of `svmConicObj` over
   `svmConicFeasible`, equality of global infima for `0 ≤ lam`, and bijection `svmOptimalEquiv`
   for `0 < lam`.
3. **Lasso conic equivalence (`main-SDP.tex:1718-1730`)**: exact epigraph reformulation equating
   `lassoUnconstrainedObj` to the pointwise infimum of `lassoConicObj` over `lassoConicFeasible`,
   equality of global infima for `0 ≤ lam`, and bijection `lassoOptimalEquiv` for `0 < lam`.
4. **Augmented Lagrangian subproblem reformulation (`main-SDP.tex:436`, `1748-1754`)**: Moreau
   polar-projection identities on `ProperCone.psdCone n` and exact equivalence of the argmin sets
   of `sdpAugLagObj`, the `-S^n_+`-projection form `yalmipPolarObj`, and the joint projection-free
   quadratic SDP form `yalmipSlackObj`.

## Main declarations

- `maxCutDiagOp`, `maxCutOnes`, `maxCutDiagOp_surjective`, `mem_primalFeasible_maxCut_iff`,
  `hasPrimalSlater_maxCut`, `hasDualSlater_maxCut`, `sdpStrongDuality_maxCut`,
  `nonempty_primalSolSet_maxCut`, `isCompact_primalSolSet_maxCut`,
  `nonempty_dualSolSet_maxCut`, `isCompact_dualSolSet_maxCut`.
- `svmHingeObj`, `svmConicObj`, `svmConicFeasible`, `svmOptSlack`,
  `svmHingeObj_eq_iInf_svmConicObj`, `sInf_svmHingeObj_eq_sInf_svmConicObj`, `svmOptimalEquiv`.
- `lassoUnconstrainedObj`, `lassoConicObj`, `lassoConicFeasible`, `lassoOptSlack`,
  `lassoUnconstrainedObj_eq_iInf_lassoConicObj`,
  `sInf_lassoUnconstrainedObj_eq_sInf_lassoConicObj`, `lassoOptimalEquiv`.
- `sdpAugLagObj`, `yalmipPolarObj`, `yalmipSlackObj`, `norm_psdCone_proj_eq_norm_polar_proj_neg`,
  `iInf_norm_sub_sq_psdCone_eq_norm_polar_proj_sq`, `yalmipPolarObj_eq_iInf_yalmipSlackObj`,
  `argmin_sdpAugLagObj_eq_yalmipReformulations`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22683

open Matrix Set

/-! ### SDP Relaxation of Max-Cut -/

section MaxCut

/-- Linear diagonal extraction operator `Diag(X) = (X_{ii})_{i ∈ n}` for the Max-Cut SDP
relaxation. -/
noncomputable def maxCutDiagOp (n : Type*) [Fintype n] :
    Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ n :=
  symmCoordOp (fun i ↦ Matrix.SymmFrobenius.symmSingle i i)

/-- All-ones right-hand side vector `1 ∈ ℝ^n` for the Max-Cut SDP relaxation. -/
def maxCutOnes (n : Type*) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun _ ↦ 1

lemma maxCutDiagOp_def (n : Type*) [Fintype n] :
    maxCutDiagOp n = symmCoordOp (fun i ↦ Matrix.SymmFrobenius.symmSingle i i) := rfl

lemma maxCutOnes_def (n : Type*) :
    maxCutOnes n = WithLp.toLp 2 fun _ ↦ 1 := rfl

/-- Coordinate evaluation `(maxCutDiagOp n X).ofLp i = X.toMatrix i i`. -/
@[simp, grind =] theorem maxCutDiagOp_apply {n : Type*} [Fintype n]
    (X : Matrix.SymmFrobenius n) (i : n) :
    (maxCutDiagOp n X).ofLp i = X.toMatrix i i := by
  rw [maxCutDiagOp_def, symmCoordOp_apply, Matrix.SymmFrobenius.inner_symmSingle_self_left]

/-- Coordinate evaluation `(maxCutOnes n).ofLp i = 1`. -/
@[simp, grind =] lemma maxCutOnes_ofLp (n : Type*) (i : n) :
    (maxCutOnes n).ofLp i = 1 := rfl

/-- The diagonal extraction map `maxCutDiagOp n` is surjective for every finite index type `n`. -/
theorem maxCutDiagOp_surjective (n : Type*) [Fintype n] :
    Function.Surjective (maxCutDiagOp n) := by
  classical
  intro y
  refine ⟨∑ i : n, y.ofLp i • Matrix.SymmFrobenius.symmSingle i i, ?_⟩
  ext j
  rw [maxCutDiagOp_apply, map_sum]
  simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ ?_)).trans ?_
  · rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl hij.symm) (.inl hij.symm),
      mul_zero]
  · exact False.elim (hj (Finset.mem_univ j))
  · rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left, mul_one]

/-- Underlying matrix of the Hilbert adjoint `(maxCutDiagOp n).adjoint y` is `diagonal y.ofLp`. -/
@[simp] theorem toMatrix_adjoint_maxCutDiagOp {n : Type*} [Fintype n] [DecidableEq n]
    (y : EuclideanSpace ℝ n) :
    ((maxCutDiagOp n).adjoint y).toMatrix = Matrix.diagonal y.ofLp := by
  rw [maxCutDiagOp_def, adjoint_symmCoordOp_apply]
  ext k l
  simp only [map_sum, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply, Matrix.diagonal_apply]
  by_cases hkl : k = l
  · subst hkl
    refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ ?_)).trans (by simp)
    · simp [hik]
    · exact False.elim (hk (Finset.mem_univ k))
  · simp only [hkl, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hki : i = k
      · subst hki; simp [hkl]
      · simp [hki]

/-- Primal feasibility for the Max-Cut SDP coincides with `X ∈ S^n_+` and unit diagonal entries. -/
theorem mem_primalFeasible_maxCut_iff {n : Type*} [Fintype n] {X : Matrix.SymmFrobenius n} :
    X ∈ (ProperCone.psdCone n).primalFeasible (maxCutDiagOp n) (maxCutOnes n) ↔
      X ∈ ProperCone.psdCone n ∧ ∀ i : n, X.toMatrix i i = 1 := by
  rw [ProperCone.mem_primalFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h ↦ by ext i; simp [h i]⟩
  simpa [maxCutDiagOp_apply, maxCutOnes_ofLp] using
    congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) h

/-- Primal Slater strict feasibility holds unconditionally for the Max-Cut SDP (`I ≻ 0`,
`Diag(I) = 1`). -/
theorem hasPrimalSlater_maxCut (n : Type*) [Fintype n] :
    (ProperCone.psdCone n).HasPrimalSlater (maxCutDiagOp n) (maxCutOnes n) := by
  classical
  rw [ProperCone.hasPrimalSlater_psdCone_iff]
  refine ⟨Matrix.SymmFrobenius.ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one, ?_, ?_⟩
  · rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosDef.one
  · ext i; simp

/-- Dual Slater strict feasibility holds unconditionally for the Max-Cut SDP for every symmetric
cost matrix `C : Matrix.SymmFrobenius n` via `y = -(‖C‖ + 1) • 1`. -/
theorem hasDualSlater_maxCut {n : Type*} [Fintype n] (C : Matrix.SymmFrobenius n) :
    (ProperCone.psdCone n).HasDualSlater (maxCutDiagOp n) C := by
  classical
  rw [ProperCone.hasDualSlater_psdCone_iff]
  refine ⟨(-(‖C‖ + 1)) • maxCutOnes n, ?_⟩
  have hmat :
      (C - (maxCutDiagOp n).adjoint ((-(‖C‖ + 1)) • maxCutOnes n)).toMatrix =
        C.toMatrix + (‖C‖ + 1) • (1 : Matrix n n ℝ) := by
    rw [map_sub, toMatrix_adjoint_maxCutDiagOp]
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, WithLp.ofLp_smul, Pi.smul_apply,
      maxCutOnes_ofLp, smul_eq_mul, mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> ring
  have hHerm : (C.toMatrix + (‖C‖ + 1) • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [← hmat]
    exact (C - (maxCutDiagOp n).adjoint ((-(‖C‖ + 1)) • maxCutOnes n)).isHermitian_toMatrix
  rw [hmat]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hu_pos : 0 < ‖u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0))
  have hdot : v ⬝ᵥ v = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u, dotProduct, Real.norm_eq_abs, sq]
  have hcs : |v ⬝ᵥ (C.toMatrix *ᵥ v)| ≤ ‖C‖ * ‖u‖ ^ 2 := by
    have hinner : v ⬝ᵥ (C.toMatrix *ᵥ v) = inner ℝ C (Matrix.SymmFrobenius.outerSelf u) :=
      (Matrix.SymmFrobenius.inner_outerSelf_right C u).symm
    rw [hinner, ← Matrix.SymmFrobenius.norm_outerSelf u]
    exact abs_real_inner_le_norm C (Matrix.SymmFrobenius.outerSelf u)
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hdot]
  linarith [(abs_le.mp hcs).1]

/-- Unconditional strong duality (`p⋆ = d⋆`) for the Max-Cut SDP relaxation. -/
theorem sdpStrongDuality_maxCut {n : Type*} [Fintype n] (C : Matrix.SymmFrobenius n) :
    sdpStrongDuality (maxCutDiagOp n) (maxCutOnes n) C :=
  (hasPrimalSlater_maxCut n).dualOptVal_eq_primalOptVal.symm

/-- Nonemptiness of the primal optimal solution set of the Max-Cut SDP for every `C`. -/
theorem nonempty_primalSolSet_maxCut {n : Type*} [Fintype n] (C : Matrix.SymmFrobenius n) :
    (primalSolSet (maxCutDiagOp n) (maxCutOnes n) C).Nonempty :=
  nonempty_primalSolSet_of_hasDualSlater_of_hasPrimalSlater
    (hasPrimalSlater_maxCut n) (hasDualSlater_maxCut C)

/-- Compactness of the primal optimal solution set of the Max-Cut SDP for every `C`. -/
theorem isCompact_primalSolSet_maxCut {n : Type*} [Fintype n] (C : Matrix.SymmFrobenius n) :
    IsCompact (primalSolSet (maxCutDiagOp n) (maxCutOnes n) C) :=
  isCompact_primalSolSet_of_hasDualSlater (hasDualSlater_maxCut C)

/-- Nonemptiness of the dual optimal solution set of the Max-Cut SDP for every `C`. -/
theorem nonempty_dualSolSet_maxCut {n : Type*} [Fintype n] (C : Matrix.SymmFrobenius n) :
    (dualSolSet (maxCutDiagOp n) (maxCutOnes n) C).Nonempty :=
  nonempty_dualSolSet_of_hasPrimalSlater_of_hasDualSlater
    (hasPrimalSlater_maxCut n) (hasDualSlater_maxCut C)

/-- Compactness of the dual optimal solution set of the Max-Cut SDP for every `C`. -/
theorem isCompact_dualSolSet_maxCut {n : Type*} [Fintype n] (C : Matrix.SymmFrobenius n) :
    IsCompact (dualSolSet (maxCutDiagOp n) (maxCutOnes n) C) :=
  isCompact_dualSolSet_of_hasPrimalSlater_of_surjective
    (hasPrimalSlater_maxCut n) (maxCutDiagOp_surjective n)

end MaxCut

private lemma epigraph_eq_iInf {α β : Type*} {f : α → ℝ} {g : α → β → ℝ}
    {S : Set (α × β)} (lift : α → β) (hfeas : ∀ x, (x, lift x) ∈ S)
    (heq : ∀ x, g x (lift x) = f x) (hle : ∀ x y, (x, y) ∈ S → f x ≤ g x y) (x : α) :
    f x = ⨅ y : {y : β // (x, y) ∈ S}, g x y.1 := by
  let y0 : {y : β // (x, y) ∈ S} := ⟨lift x, hfeas x⟩
  have : Nonempty {y : β // (x, y) ∈ S} := ⟨y0⟩
  have hbdd : BddBelow (Set.range fun y : {y : β // (x, y) ∈ S} ↦ g x y.1) :=
    ⟨f x, fun _ ⟨y, hy⟩ ↦ hy ▸ hle x y.1 y.2⟩
  exact le_antisymm (le_ciInf fun y ↦ hle x y.1 y.2) ((ciInf_le hbdd y0).trans_eq (heq x))

private lemma sInf_epigraph_eq {α β : Type*} [Nonempty α] {f : α → ℝ} {g : α × β → ℝ}
    {S : Set (α × β)} (lift : α → β) (hfeas : ∀ x, (x, lift x) ∈ S)
    (heq : ∀ x, g (x, lift x) = f x) (hle : ∀ p ∈ S, f p.1 ≤ g p) (hf : ∀ x, 0 ≤ f x) :
    sInf (f '' Set.univ) = sInf (g '' S) := by
  obtain ⟨x0⟩ := ‹Nonempty α›
  have hne₁ : (f '' Set.univ).Nonempty := ⟨f x0, x0, Set.mem_univ x0, rfl⟩
  have hne₂ : (g '' S).Nonempty := ⟨g (x0, lift x0), (x0, lift x0), hfeas x0, rfl⟩
  have hbdd₁ : BddBelow (f '' Set.univ) := ⟨0, fun _ ⟨x, _, hx⟩ ↦ hx ▸ hf x⟩
  have hbdd₂ : BddBelow (g '' S) := ⟨0, fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (hf p.1).trans (hle p hp)⟩
  refine le_antisymm (le_csInf hne₂ ?_) (le_csInf hne₁ ?_)
  · rintro _ ⟨p, hp, rfl⟩; exact (csInf_le hbdd₁ ⟨p.1, Set.mem_univ p.1, rfl⟩).trans (hle p hp)
  · rintro _ ⟨x, _, rfl⟩; rw [← heq x]; exact csInf_le hbdd₂ ⟨(x, lift x), hfeas x, rfl⟩

private lemma isMinOn_epigraph_iff {α β : Type*} {f : α → ℝ} {g : α × β → ℝ}
    {S : Set (α × β)} (lift : α → β) (hfeas : ∀ x, (x, lift x) ∈ S)
    (heq : ∀ x, g (x, lift x) = f x) (hle : ∀ p ∈ S, f p.1 ≤ g p) (x : α) :
    IsMinOn f Set.univ x ↔ IsMinOn g S (x, lift x) := by
  rw [isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun hx p hp ↦ ?_, fun hp x' ↦ ?_⟩
  · rw [heq x]; exact (hx p.1).trans (hle p hp)
  · rw [← heq x, ← heq x']; exact hp (x', lift x') (hfeas x')

/-! ### Linear SVM Conic Equivalence -/

section LinearSVM

/-- Unconstrained regularized hinge-loss objective for linear SVM (`main-SDP.tex:1705`). -/
noncomputable def svmHingeObj {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * ∑ i : Fin m, max 0 (1 + b i * (A x).ofLp i) + (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Conic epigraph objective for linear SVM (`main-SDP.tex:594`, `1710`). -/
noncomputable def svmConicObj {d m : ℕ} (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + lam * ∑ i : Fin m, t.ofLp i

/-- Feasible set for the conic epigraph formulation of linear SVM (`main-SDP.tex:595-596`,
`1711-1712`). -/
def svmConicFeasible {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
  {p | (∀ i : Fin m, 0 ≤ p.2.ofLp i) ∧ ∀ i : Fin m, b i * (A p.1).ofLp i + 1 ≤ p.2.ofLp i}

/-- Canonical hinge-loss slack vector `t★(x)_i = max 0 (1 + b_i (A x)_i)`. -/
noncomputable def svmOptSlack {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ max 0 (1 + b i * (A x).ofLp i)

lemma svmHingeObj_def {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    svmHingeObj A b lam x =
      lam * ∑ i : Fin m, max 0 (1 + b i * (A x).ofLp i) + (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

lemma svmConicObj_def {d m : ℕ} (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin m)) :
    svmConicObj lam x t = (1 / 2 : ℝ) * ‖x‖ ^ 2 + lam * ∑ i : Fin m, t.ofLp i := rfl

@[simp, grind =] lemma mem_svmConicFeasible_iff {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : Fin m → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)} :
    p ∈ svmConicFeasible A b ↔
      (∀ i : Fin m, 0 ≤ p.2.ofLp i) ∧ ∀ i : Fin m, b i * (A p.1).ofLp i + 1 ≤ p.2.ofLp i :=
  .rfl

@[simp, grind =] lemma svmOptSlack_ofLp {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (svmOptSlack A b x).ofLp i = max 0 (1 + b i * (A x).ofLp i) := rfl

/-- The canonical slack lift `(x, svmOptSlack A b x)` is always conic-feasible. -/
lemma svmOptSlack_mem_svmConicFeasible {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (x, svmOptSlack A b x) ∈ svmConicFeasible A b :=
  ⟨fun _ ↦ le_max_left _ _, fun i ↦ by
    rw [svmOptSlack_ofLp, add_comm (b i * (A x).ofLp i) 1]; exact le_max_right _ _⟩

/-- At `(x, svmOptSlack A b x)`, the conic objective agrees with `svmHingeObj`. -/
@[simp] lemma svmConicObj_svmOptSlack {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    svmConicObj lam x (svmOptSlack A b x) = svmHingeObj A b lam x := by
  rw [svmConicObj_def, svmHingeObj_def]; simp only [svmOptSlack_ofLp, add_comm]

private lemma svmHingeObj_le_svmConicObj {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ (Fin d)} {t : EuclideanSpace ℝ (Fin m)}
    (ht : (x, t) ∈ svmConicFeasible A b) :
    svmHingeObj A b lam x ≤ svmConicObj lam x t := by
  rw [svmHingeObj_def, svmConicObj_def]
  have hsum : ∑ i : Fin m, max 0 (1 + b i * (A x).ofLp i) ≤ ∑ i : Fin m, t.ofLp i :=
    Finset.sum_le_sum fun i _ ↦ max_le (ht.1 i) (by rw [add_comm 1]; exact ht.2 i)
  linarith [mul_le_mul_of_nonneg_left hsum hlam]

/-- Pointwise epigraph reduction: for `0 ≤ lam`, `svmHingeObj A b lam x` equals the infimum of
`svmConicObj lam x t` over all conic-feasible slacks `t`. -/
theorem svmHingeObj_eq_iInf_svmConicObj {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin d)) :
    svmHingeObj A b lam x =
      ⨅ t : {t : EuclideanSpace ℝ (Fin m) // (x, t) ∈ svmConicFeasible A b},
        svmConicObj lam x t.1 :=
  epigraph_eq_iInf (svmOptSlack A b) (svmOptSlack_mem_svmConicFeasible A b)
    (svmConicObj_svmOptSlack A b lam) (fun _ _ ht ↦ svmHingeObj_le_svmConicObj hlam ht) x

private lemma svmHingeObj_nonneg {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ svmHingeObj A b lam x := by
  rw [svmHingeObj_def]
  have hsum : 0 ≤ ∑ i : Fin m, max 0 (1 + b i * (A x).ofLp i) :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  positivity

/-- Equality of global infimal values between unconstrained linear SVM and its conic epigraph
formulation for `0 ≤ lam`. -/
theorem sInf_svmHingeObj_eq_sInf_svmConicObj {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf (svmHingeObj A b lam '' Set.univ) =
      sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        svmConicObj lam p.1 p.2) '' svmConicFeasible A b) :=
  sInf_epigraph_eq (svmOptSlack A b) (svmOptSlack_mem_svmConicFeasible A b)
    (svmConicObj_svmOptSlack A b lam) (fun _ hp ↦ svmHingeObj_le_svmConicObj hlam hp)
    (svmHingeObj_nonneg A b hlam)

/-- Optimal-lift equivalence: `x` minimizes `svmHingeObj` iff `(x, svmOptSlack A b x)` minimizes
`svmConicObj` over `svmConicFeasible A b` (for `0 ≤ lam`). -/
theorem isMinOn_svmHingeObj_iff_isMinOn_svmConicObj {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ (Fin d)} :
    IsMinOn (svmHingeObj A b lam) Set.univ x ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        svmConicObj lam p.1 p.2) (svmConicFeasible A b) (x, svmOptSlack A b x) :=
  isMinOn_epigraph_iff (svmOptSlack A b) (svmOptSlack_mem_svmConicFeasible A b)
    (svmConicObj_svmOptSlack A b lam) (fun _ hp ↦ svmHingeObj_le_svmConicObj hlam hp) x

/-- Full characterization of conic-SVM optimal pairs for `0 < lam`: `(x, t)` is conic-optimal iff
`x` minimizes `svmHingeObj` and `t = svmOptSlack A b x`. -/
theorem mem_svmConicFeasible_and_isMinOn_iff {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)} :
    (p ∈ svmConicFeasible A b ∧
      IsMinOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        svmConicObj lam q.1 q.2) (svmConicFeasible A b) p) ↔
      IsMinOn (svmHingeObj A b lam) Set.univ p.1 ∧ p.2 = svmOptSlack A b p.1 := by
  refine ⟨fun ⟨hp_feas, hp_min⟩ ↦ ?_, fun ⟨hx_min, hp2⟩ ↦ ?_⟩
  · have hle : svmConicObj lam p.1 p.2 ≤ svmConicObj lam p.1 (svmOptSlack A b p.1) :=
      (isMinOn_iff.mp hp_min) (p.1, svmOptSlack A b p.1)
        (svmOptSlack_mem_svmConicFeasible A b p.1)
    rw [svmConicObj_def, svmConicObj_def, add_le_add_iff_left] at hle
    have hcomp_le : ∀ i : Fin m, (svmOptSlack A b p.1).ofLp i ≤ p.2.ofLp i := fun i ↦ by
      rw [svmOptSlack_ofLp]
      exact max_le (hp_feas.1 i) (by rw [add_comm 1]; exact hp_feas.2 i)
    have hp2 : p.2 = svmOptSlack A b p.1 := by
      ext i
      exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hcomp_le j)).mp
        (le_antisymm (Finset.sum_le_sum fun j _ ↦ hcomp_le j)
          ((mul_le_mul_iff_right₀ hlam).mp hle)) i (Finset.mem_univ i)).symm
    have hp_eq : p = (p.1, svmOptSlack A b p.1) := Prod.ext rfl hp2
    rw [hp_eq] at hp_min
    exact ⟨(isMinOn_svmHingeObj_iff_isMinOn_svmConicObj hlam.le).mpr hp_min, hp2⟩
  · have hp_eq : p = (p.1, svmOptSlack A b p.1) := Prod.ext rfl hp2
    rw [hp_eq]
    exact ⟨svmOptSlack_mem_svmConicFeasible A b p.1,
      (isMinOn_svmHingeObj_iff_isMinOn_svmConicObj hlam.le).mp hx_min⟩

/-- Explicit bijection between optimal solutions of unconstrained linear SVM and its conic
epigraph formulation for `0 < lam`. -/
noncomputable def svmOptimalEquiv {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    {x : EuclideanSpace ℝ (Fin d) // IsMinOn (svmHingeObj A b lam) Set.univ x} ≃
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) //
        p ∈ svmConicFeasible A b ∧
          IsMinOn (fun q ↦ svmConicObj lam q.1 q.2) (svmConicFeasible A b) p} where
  toFun x := ⟨(x.1, svmOptSlack A b x.1),
    (mem_svmConicFeasible_and_isMinOn_iff hlam).mpr ⟨x.2, rfl⟩⟩
  invFun p := ⟨p.1.1, ((mem_svmConicFeasible_and_isMinOn_iff hlam).mp p.2).1⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext rfl
    ((mem_svmConicFeasible_and_isMinOn_iff hlam).mp p.2).2.symm

@[simp] lemma svmOptimalEquiv_apply {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : {x : EuclideanSpace ℝ (Fin d) // IsMinOn (svmHingeObj A b lam) Set.univ x}) :
    (svmOptimalEquiv A b hlam x).1 = (x.1, svmOptSlack A b x.1) := rfl

@[simp] lemma svmOptimalEquiv_symm_apply {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ p, ((svmOptimalEquiv A b hlam).symm p).1 = p.1.1 := fun _ ↦ rfl

end LinearSVM

/-! ### Lasso Conic Equivalence -/

section Lasso

/-- Unconstrained `ℓ₁`-regularized least-squares Lasso objective (`main-SDP.tex:1721`). -/
noncomputable def lassoUnconstrainedObj {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - b‖ ^ 2 + lam * ∑ i : Fin n, |x.ofLp i|

/-- Conic epigraph objective for Lasso (`main-SDP.tex:1726`). -/
noncomputable def lassoConicObj {m n : ℕ} (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖y‖ ^ 2 + lam * ∑ i : Fin n, t.ofLp i

/-- Feasible set for the conic epigraph formulation of Lasso (`main-SDP.tex:1727-1728`). -/
def lassoConicFeasible {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  {p | A p.1 - b = p.2.1 ∧ ∀ i : Fin n, -p.2.2.ofLp i ≤ p.1.ofLp i ∧ p.1.ofLp i ≤ p.2.2.ofLp i}

/-- Canonical absolute-value slack vector `t★(x)_i = |x_i|` for Lasso. -/
def lassoOptSlack {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ |x.ofLp i|

lemma lassoUnconstrainedObj_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lassoUnconstrainedObj A b lam x =
      (1 / 2 : ℝ) * ‖A x - b‖ ^ 2 + lam * ∑ i : Fin n, |x.ofLp i| := rfl

lemma lassoConicObj_def {m n : ℕ} (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin n)) :
    lassoConicObj lam y t = (1 / 2 : ℝ) * ‖y‖ ^ 2 + lam * ∑ i : Fin n, t.ofLp i := rfl

@[simp, grind =] lemma mem_lassoConicFeasible_iff {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} :
    p ∈ lassoConicFeasible A b ↔
      A p.1 - b = p.2.1 ∧ ∀ i : Fin n, -p.2.2.ofLp i ≤ p.1.ofLp i ∧ p.1.ofLp i ≤ p.2.2.ofLp i :=
  .rfl

@[simp, grind =] lemma lassoOptSlack_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (lassoOptSlack x).ofLp i = |x.ofLp i| := rfl

/-- The canonical lift `(x, A x - b, lassoOptSlack x)` belongs to `lassoConicFeasible A b`. -/
lemma lassoOptLift_mem_lassoConicFeasible {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (x, A x - b, lassoOptSlack x) ∈ lassoConicFeasible A b :=
  ⟨rfl, fun i ↦ ⟨neg_abs_le (x.ofLp i), le_abs_self (x.ofLp i)⟩⟩

/-- At `(A x - b, lassoOptSlack x)`, `lassoConicObj` coincides with `lassoUnconstrainedObj`. -/
@[simp] lemma lassoConicObj_optLift {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lassoConicObj lam (A x - b) (lassoOptSlack x) = lassoUnconstrainedObj A b lam x := rfl

private lemma lassoUnconstrainedObj_le_lassoConicObj {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {t : EuclideanSpace ℝ (Fin n)}
    (hp : (x, y, t) ∈ lassoConicFeasible A b) :
    lassoUnconstrainedObj A b lam x ≤ lassoConicObj lam y t := by
  rw [lassoUnconstrainedObj_def, lassoConicObj_def, hp.1]
  have hsum : ∑ i : Fin n, |x.ofLp i| ≤ ∑ i : Fin n, t.ofLp i :=
    Finset.sum_le_sum fun i _ ↦ abs_le.mpr (hp.2 i)
  linarith [mul_le_mul_of_nonneg_left hsum hlam]

/-- Pointwise epigraph reduction: for `0 ≤ lam`, `lassoUnconstrainedObj A b lam x` equals the
infimum of `lassoConicObj lam q.1 q.2` over conic-feasible `(q.1, q.2)`. -/
theorem lassoUnconstrainedObj_eq_iInf_lassoConicObj {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    lassoUnconstrainedObj A b lam x =
      ⨅ q : {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) //
          (x, q) ∈ lassoConicFeasible A b},
        lassoConicObj lam q.1.1 q.1.2 :=
  epigraph_eq_iInf (fun z ↦ (A z - b, lassoOptSlack z)) (lassoOptLift_mem_lassoConicFeasible A b)
    (lassoConicObj_optLift A b lam) (fun _ _ hp ↦ lassoUnconstrainedObj_le_lassoConicObj hlam hp) x

private lemma lassoUnconstrainedObj_nonneg {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lassoUnconstrainedObj A b lam x := by
  rw [lassoUnconstrainedObj_def]
  have hsum : 0 ≤ ∑ i : Fin n, |x.ofLp i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- Equality of global infimal values between unconstrained Lasso and its conic epigraph
formulation for `0 ≤ lam`. -/
theorem sInf_lassoUnconstrainedObj_eq_sInf_lassoConicObj {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf (lassoUnconstrainedObj A b lam '' Set.univ) =
      sInf ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin n) ↦ lassoConicObj lam p.2.1 p.2.2) '' lassoConicFeasible A b) :=
  sInf_epigraph_eq (fun z ↦ (A z - b, lassoOptSlack z)) (lassoOptLift_mem_lassoConicFeasible A b)
    (lassoConicObj_optLift A b lam) (fun _ hp ↦ lassoUnconstrainedObj_le_lassoConicObj hlam hp)
    (lassoUnconstrainedObj_nonneg A b hlam)

/-- Optimal-lift equivalence: `x` minimizes `lassoUnconstrainedObj` iff
`(x, A x - b, lassoOptSlack x)` minimizes `lassoConicObj` over `lassoConicFeasible A b`
(for `0 ≤ lam`). -/
theorem isMinOn_lassoUnconstrainedObj_iff_isMinOn_lassoConicObj {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ (Fin n)} :
    IsMinOn (lassoUnconstrainedObj A b lam) Set.univ x ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin n) ↦ lassoConicObj lam p.2.1 p.2.2)
        (lassoConicFeasible A b) (x, A x - b, lassoOptSlack x) :=
  isMinOn_epigraph_iff (fun z ↦ (A z - b, lassoOptSlack z))
    (lassoOptLift_mem_lassoConicFeasible A b) (lassoConicObj_optLift A b lam)
    (fun _ hp ↦ lassoUnconstrainedObj_le_lassoConicObj hlam hp) x

/-- Full characterization of conic-Lasso optimal triples for `0 < lam`: `(x, y, t)` is
conic-optimal iff `x` minimizes `lassoUnconstrainedObj`, `y = A x - b`, and `t = lassoOptSlack x`.
-/
theorem mem_lassoConicFeasible_and_isMinOn_iff {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m)}
    {lam : ℝ} (hlam : 0 < lam)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} :
    (p ∈ lassoConicFeasible A b ∧
      IsMinOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin n) ↦ lassoConicObj lam q.2.1 q.2.2)
        (lassoConicFeasible A b) p) ↔
      IsMinOn (lassoUnconstrainedObj A b lam) Set.univ p.1 ∧
        p.2.1 = A p.1 - b ∧ p.2.2 = lassoOptSlack p.1 := by
  refine ⟨fun ⟨hp_feas, hp_min⟩ ↦ ?_, fun ⟨hx_min, hp21, hp22⟩ ↦ ?_⟩
  · have hy : p.2.1 = A p.1 - b := hp_feas.1.symm
    have hle : lassoConicObj lam p.2.1 p.2.2 ≤
        lassoConicObj lam (A p.1 - b) (lassoOptSlack p.1) :=
      (isMinOn_iff.mp hp_min) (p.1, A p.1 - b, lassoOptSlack p.1)
        (lassoOptLift_mem_lassoConicFeasible A b p.1)
    rw [lassoConicObj_def, lassoConicObj_def, hy, add_le_add_iff_left] at hle
    have hcomp_le : ∀ i : Fin n, (lassoOptSlack p.1).ofLp i ≤ p.2.2.ofLp i := fun i ↦ by
      rw [lassoOptSlack_ofLp]; exact abs_le.mpr (hp_feas.2 i)
    have ht : p.2.2 = lassoOptSlack p.1 := by
      ext i
      exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hcomp_le j)).mp
        (le_antisymm (Finset.sum_le_sum fun j _ ↦ hcomp_le j)
          ((mul_le_mul_iff_right₀ hlam).mp hle)) i (Finset.mem_univ i)).symm
    have hp_eq : p = (p.1, A p.1 - b, lassoOptSlack p.1) := Prod.ext rfl (Prod.ext hy ht)
    rw [hp_eq] at hp_min
    exact ⟨(isMinOn_lassoUnconstrainedObj_iff_isMinOn_lassoConicObj hlam.le).mpr hp_min, hy, ht⟩
  · have hp_eq : p = (p.1, A p.1 - b, lassoOptSlack p.1) := Prod.ext rfl (Prod.ext hp21 hp22)
    rw [hp_eq]
    exact ⟨lassoOptLift_mem_lassoConicFeasible A b p.1,
      (isMinOn_lassoUnconstrainedObj_iff_isMinOn_lassoConicObj hlam.le).mp hx_min⟩

/-- Explicit bijection between optimal solutions of unconstrained Lasso and its conic epigraph
formulation for `0 < lam`. -/
noncomputable def lassoOptimalEquiv {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    {x : EuclideanSpace ℝ (Fin n) // IsMinOn (lassoUnconstrainedObj A b lam) Set.univ x} ≃
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) //
        p ∈ lassoConicFeasible A b ∧
          IsMinOn (fun q ↦ lassoConicObj lam q.2.1 q.2.2) (lassoConicFeasible A b) p} where
  toFun x := ⟨(x.1, A x.1 - b, lassoOptSlack x.1),
    (mem_lassoConicFeasible_and_isMinOn_iff hlam).mpr ⟨x.2, rfl, rfl⟩⟩
  invFun p := ⟨p.1.1, ((mem_lassoConicFeasible_and_isMinOn_iff hlam).mp p.2).1⟩
  left_inv _ := rfl
  right_inv p :=
    Subtype.ext (Prod.ext rfl (Prod.ext
      ((mem_lassoConicFeasible_and_isMinOn_iff hlam).mp p.2).2.1.symm
      ((mem_lassoConicFeasible_and_isMinOn_iff hlam).mp p.2).2.2.symm))

@[simp] lemma lassoOptimalEquiv_apply {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam)
    (x : {x : EuclideanSpace ℝ (Fin n) // IsMinOn (lassoUnconstrainedObj A b lam) Set.univ x}) :
    (lassoOptimalEquiv A b hlam x).1 = (x.1, A x.1 - b, lassoOptSlack x.1) := rfl

@[simp] lemma lassoOptimalEquiv_symm_apply {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    ∀ p, ((lassoOptimalEquiv A b hlam).symm p).1 = p.1.1 := fun _ ↦ rfl

end Lasso

/-! ### Yalmip Augmented Lagrangian Subproblem Reformulation -/

section YalmipALM

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Primal SDP augmented Lagrangian objective `L_r(X, y, Z)` (`eq:aug-function-review`,
`main-SDP.tex:436`, `1750`). -/
noncomputable def sdpAugLagObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ) (y : F) (Z X : Matrix.SymmFrobenius n) : ℝ :=
  inner ℝ C X + (1 / (2 * r)) *
    (‖y + r • (b - A X)‖ ^ 2 + ‖(ProperCone.psdCone n).proj (Z - r • X)‖ ^ 2 -
      ‖y‖ ^ 2 - ‖Z‖ ^ 2)

/-- Polar-cone projection reformulation of the primal ALM subproblem (`main-SDP.tex:1751`). -/
noncomputable def yalmipPolarObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ) (y : F) (Z X : Matrix.SymmFrobenius n) : ℝ :=
  inner ℝ C X + (1 / (2 * r)) *
    (‖y + r • (b - A X)‖ ^ 2 + ‖(ProperCone.psdCone n).polar.proj (r • X - Z)‖ ^ 2)

/-- Projection-free quadratic SDP objective with slack `U ∈ S^n_+` (`main-SDP.tex:1752`). -/
noncomputable def yalmipSlackObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ) (y : F) (Z X U : Matrix.SymmFrobenius n) : ℝ :=
  inner ℝ C X + (1 / (2 * r)) * (‖y + r • (b - A X)‖ ^ 2 + ‖r • X - Z - U‖ ^ 2)

lemma sdpAugLagObj_def (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ) (y : F) (Z X : Matrix.SymmFrobenius n) :
    sdpAugLagObj A b C r y Z X =
      inner ℝ C X + (1 / (2 * r)) *
        (‖y + r • (b - A X)‖ ^ 2 + ‖(ProperCone.psdCone n).proj (Z - r • X)‖ ^ 2 -
          ‖y‖ ^ 2 - ‖Z‖ ^ 2) := rfl

lemma yalmipPolarObj_def (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ) (y : F) (Z X : Matrix.SymmFrobenius n) :
    yalmipPolarObj A b C r y Z X =
      inner ℝ C X + (1 / (2 * r)) *
        (‖y + r • (b - A X)‖ ^ 2 + ‖(ProperCone.psdCone n).polar.proj (r • X - Z)‖ ^ 2) := rfl

lemma yalmipSlackObj_def (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ) (y : F) (Z X U : Matrix.SymmFrobenius n) :
    yalmipSlackObj A b C r y Z X U =
      inner ℝ C X + (1 / (2 * r)) * (‖y + r • (b - A X)‖ ^ 2 + ‖r • X - Z - U‖ ^ 2) := rfl

/-- By Fejér self-duality of `ProperCone.psdCone n`, `Π_{(S^n_+)°}(-Y) = -Π_{S^n_+}(Y)`. -/
theorem polar_proj_neg_psdCone (Y : Matrix.SymmFrobenius n) :
    (ProperCone.psdCone n).polar.proj (-Y) = -((ProperCone.psdCone n).proj Y) := by
  rw [ProperCone.polar_proj_eq_neg_innerDual_proj_neg, neg_neg,
    (ProperCone.isSelfDual_psdCone n).innerDual_eq]

/-- Norm identity `‖Π_{S^n_+}(Y)‖ = ‖Π_{(S^n_+)°}(-Y)‖` (`main-SDP.tex:1754`). -/
theorem norm_psdCone_proj_eq_norm_polar_proj_neg (Y : Matrix.SymmFrobenius n) :
    ‖(ProperCone.psdCone n).proj Y‖ = ‖(ProperCone.psdCone n).polar.proj (-Y)‖ := by
  rw [polar_proj_neg_psdCone, norm_neg]

private lemma norm_polar_proj_sq_le {Y U : Matrix.SymmFrobenius n}
    (hU : U ∈ ProperCone.psdCone n) :
    ‖(ProperCone.psdCone n).polar.proj Y‖ ^ 2 ≤ ‖Y - U‖ ^ 2 := by
  have hbdd : BddBelow (Set.range fun w :
      ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ↦ ‖Y - w.1‖) :=
    ⟨0, fun _ ⟨_, hw⟩ ↦ hw ▸ norm_nonneg _⟩
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← sub_eq_of_eq_add' ((ProperCone.psdCone n).add_polar_proj_eq_self Y).symm,
    (ProperCone.psdCone n).norm_sub_proj_eq_iInf Y]
  exact ciInf_le hbdd ⟨U, hU⟩

/-- Squared distance to `ProperCone.psdCone n` equals `‖Π_{(S^n_+)°}(Y)‖^2`, attained at
`U = (ProperCone.psdCone n).proj Y` (`main-SDP.tex:1754`). -/
theorem iInf_norm_sub_sq_psdCone_eq_norm_polar_proj_sq (Y : Matrix.SymmFrobenius n) :
    ⨅ U : ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)), ‖Y - U.1‖ ^ 2 =
      ‖(ProperCone.psdCone n).polar.proj Y‖ ^ 2 := by
  let U0 : ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    ⟨(ProperCone.psdCone n).proj Y, (ProperCone.psdCone n).proj_mem Y⟩
  have : Nonempty ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := ⟨U0⟩
  have hbdd : BddBelow (Set.range fun U :
      ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ↦ ‖Y - U.1‖ ^ 2) :=
    ⟨‖(ProperCone.psdCone n).polar.proj Y‖ ^ 2, fun _ ⟨U, hU⟩ ↦ hU ▸ norm_polar_proj_sq_le U.2⟩
  exact le_antisymm ((ciInf_le hbdd U0).trans_eq (by
    rw [sub_eq_of_eq_add' ((ProperCone.psdCone n).add_polar_proj_eq_self Y).symm]))
    (le_ciInf fun U ↦ norm_polar_proj_sq_le U.2)

/-- Uniqueness of the PSD slack minimizer `U = (ProperCone.psdCone n).proj Y`. -/
theorem norm_sub_sq_eq_norm_polar_proj_sq_iff {Y U : Matrix.SymmFrobenius n}
    (hU : U ∈ ProperCone.psdCone n) :
    ‖Y - U‖ ^ 2 = ‖(ProperCone.psdCone n).polar.proj Y‖ ^ 2 ↔
      U = (ProperCone.psdCone n).proj Y := by
  have hpol : Y - (ProperCone.psdCone n).proj Y = (ProperCone.psdCone n).polar.proj Y :=
    sub_eq_of_eq_add' ((ProperCone.psdCone n).add_polar_proj_eq_self Y).symm
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hpol]⟩
  set p : Matrix.SymmFrobenius n := (ProperCone.psdCone n).proj Y
  have hinner : inner ℝ (Y - p) (U - p) ≤ 0 := (ProperCone.psdCone n).inner_sub_proj_le_zero hU
  have hsq : ‖Y - U‖ ^ 2 = ‖Y - p‖ ^ 2 - 2 * inner ℝ (Y - p) (U - p) + ‖U - p‖ ^ 2 := by
    rw [show Y - U = (Y - p) - (U - p) by abel, norm_sub_sq_real]
  rw [h, ← hpol] at hsq
  have hUp : ‖U - p‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hUp (sq_nonneg _))))

/-- `yalmipPolarObj` and `sdpAugLagObj` differ solely by the `X`-independent constant
`(1 / (2 * r)) * (‖y‖ ^ 2 + ‖Z‖ ^ 2)`. -/
theorem yalmipPolarObj_eq_sdpAugLagObj_add (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (r : ℝ) (y : F) (Z X : Matrix.SymmFrobenius n) :
    yalmipPolarObj A b C r y Z X =
      sdpAugLagObj A b C r y Z X + (1 / (2 * r)) * (‖y‖ ^ 2 + ‖Z‖ ^ 2) := by
  rw [yalmipPolarObj_def, sdpAugLagObj_def]
  have hproj : ‖(ProperCone.psdCone n).proj (Z - r • X)‖ =
      ‖(ProperCone.psdCone n).polar.proj (r • X - Z)‖ := by
    simpa [neg_sub] using norm_psdCone_proj_eq_norm_polar_proj_neg (Z - r • X)
  rw [hproj]; ring

private lemma yalmipPolarObj_le_yalmipSlackObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) {r : ℝ} (hr : 0 < r) (y : F) (Z X : Matrix.SymmFrobenius n)
    {U : Matrix.SymmFrobenius n} (hU : U ∈ ProperCone.psdCone n) :
    yalmipPolarObj A b C r y Z X ≤ yalmipSlackObj A b C r y Z X U := by
  rw [yalmipPolarObj_def, yalmipSlackObj_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (norm_polar_proj_sq_le hU) _) (by positivity)) (inner ℝ C X)

/-- Exact projection-free slack infimum identity (`main-SDP.tex:1751-1752`). -/
theorem yalmipPolarObj_eq_iInf_yalmipSlackObj (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) {r : ℝ} (hr : 0 < r) (y : F) (Z X : Matrix.SymmFrobenius n) :
    inner ℝ C X + (1 / (2 * r)) *
        (‖y + r • (b - A X)‖ ^ 2 + ‖(ProperCone.psdCone n).proj (Z - r • X)‖ ^ 2) =
      ⨅ U : ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)),
        yalmipSlackObj A b C r y Z X U.1 := by
  let U0 : ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
    ⟨(ProperCone.psdCone n).proj (r • X - Z), (ProperCone.psdCone n).proj_mem (r • X - Z)⟩
  have : Nonempty ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := ⟨U0⟩
  have hproj : ‖(ProperCone.psdCone n).proj (Z - r • X)‖ =
      ‖(ProperCone.psdCone n).polar.proj (r • X - Z)‖ := by
    simpa [neg_sub] using norm_psdCone_proj_eq_norm_polar_proj_neg (Z - r • X)
  have hbdd : BddBelow (Set.range fun U :
      ↥(ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ↦
        yalmipSlackObj A b C r y Z X U.1) :=
    ⟨yalmipPolarObj A b C r y Z X,
      fun _ ⟨U, hU⟩ ↦ hU ▸ yalmipPolarObj_le_yalmipSlackObj A b C hr y Z X U.2⟩
  rw [hproj]
  change yalmipPolarObj A b C r y Z X = _
  exact le_antisymm (le_ciInf fun U ↦ yalmipPolarObj_le_yalmipSlackObj A b C hr y Z X U.2)
    ((ciInf_le hbdd U0).trans_eq (by
      rw [yalmipSlackObj_def, yalmipPolarObj_def,
        sub_eq_of_eq_add' ((ProperCone.psdCone n).add_polar_proj_eq_self (r • X - Z)).symm]))

/-- Dropping `- ‖y‖ ^ 2 - ‖Z‖ ^ 2` and switching `proj` to `polar.proj` preserves the ALM
subproblem argmin set. -/
theorem isMinOn_sdpAugLagObj_iff_isMinOn_yalmipPolarObj
    (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F) (C : Matrix.SymmFrobenius n)
    (r : ℝ) (y : F) (Z X : Matrix.SymmFrobenius n) :
    IsMinOn (sdpAugLagObj A b C r y Z) Set.univ X ↔
      IsMinOn (yalmipPolarObj A b C r y Z) Set.univ X := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  refine ⟨fun h X' ↦ ?_, fun h X' ↦ ?_⟩
  · rw [yalmipPolarObj_eq_sdpAugLagObj_add, yalmipPolarObj_eq_sdpAugLagObj_add]
    exact add_le_add_left (h X') _
  · have hle := h X'
    rw [yalmipPolarObj_eq_sdpAugLagObj_add, yalmipPolarObj_eq_sdpAugLagObj_add] at hle
    exact (add_le_add_iff_right _).mp hle

/-- Exact equivalence between minimizers of `yalmipPolarObj` and the `X`-projection of joint
minimizers `(X, U)` of `yalmipSlackObj` over `Set.univ ×ˢ ProperCone.psdCone n`. -/
theorem isMinOn_yalmipPolarObj_iff_exists_isMinOn_yalmipSlackObj
    (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F) (C : Matrix.SymmFrobenius n)
    {r : ℝ} (hr : 0 < r) (y : F) (Z X : Matrix.SymmFrobenius n) :
    IsMinOn (yalmipPolarObj A b C r y Z) Set.univ X ↔
      ∃ U ∈ ProperCone.psdCone n,
        IsMinOn (fun p : Matrix.SymmFrobenius n × Matrix.SymmFrobenius n ↦
          yalmipSlackObj A b C r y Z p.1 p.2)
          (Set.univ ×ˢ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))) (X, U) := by
  have hproj_eq : ∀ X' : Matrix.SymmFrobenius n,
      yalmipSlackObj A b C r y Z X' ((ProperCone.psdCone n).proj (r • X' - Z)) =
        yalmipPolarObj A b C r y Z X' := fun X' ↦ by
    rw [yalmipSlackObj_def, yalmipPolarObj_def,
      sub_eq_of_eq_add' ((ProperCone.psdCone n).add_polar_proj_eq_self (r • X' - Z)).symm]
  refine ⟨fun hX ↦ ?_, fun ⟨U, hU, hXU⟩ ↦ ?_⟩
  · refine ⟨(ProperCone.psdCone n).proj (r • X - Z), (ProperCone.psdCone n).proj_mem _, ?_⟩
    rw [isMinOn_iff]; rintro ⟨X', U'⟩ ⟨_, hU'⟩
    rw [isMinOn_univ_iff] at hX
    dsimp only; rw [hproj_eq X]
    exact (hX X').trans (yalmipPolarObj_le_yalmipSlackObj A b C hr y Z X' hU')
  · rw [isMinOn_univ_iff]; intro X'
    rw [isMinOn_iff] at hXU
    calc yalmipPolarObj A b C r y Z X
      _ ≤ yalmipSlackObj A b C r y Z X U := yalmipPolarObj_le_yalmipSlackObj A b C hr y Z X hU
      _ ≤ yalmipSlackObj A b C r y Z X' ((ProperCone.psdCone n).proj (r • X' - Z)) :=
          hXU (X', (ProperCone.psdCone n).proj (r • X' - Z))
            ⟨Set.mem_univ X', (ProperCone.psdCone n).proj_mem _⟩
      _ = yalmipPolarObj A b C r y Z X' := hproj_eq X'

/-- Coincidence of the three ALM subproblem argmin sets (`main-SDP.tex:1750-1752`): the original
`sdpAugLagObj` subproblem, the `-S^n_+`-projection form `yalmipPolarObj`, and the joint
projection-free quadratic SDP form `yalmipSlackObj`. -/
theorem argmin_sdpAugLagObj_eq_yalmipReformulations
    (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F) (C : Matrix.SymmFrobenius n)
    {r : ℝ} (hr : 0 < r) (y : F) (Z : Matrix.SymmFrobenius n) :
    {X : Matrix.SymmFrobenius n | IsMinOn (sdpAugLagObj A b C r y Z) Set.univ X} =
        {X : Matrix.SymmFrobenius n | IsMinOn (yalmipPolarObj A b C r y Z) Set.univ X} ∧
      {X : Matrix.SymmFrobenius n | IsMinOn (yalmipPolarObj A b C r y Z) Set.univ X} =
        {X : Matrix.SymmFrobenius n | ∃ U ∈ ProperCone.psdCone n,
          IsMinOn (fun p : Matrix.SymmFrobenius n × Matrix.SymmFrobenius n ↦
            yalmipSlackObj A b C r y Z p.1 p.2)
            (Set.univ ×ˢ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))) (X, U)} :=
  ⟨Set.ext fun X ↦ isMinOn_sdpAugLagObj_iff_isMinOn_yalmipPolarObj A b C r y Z X,
    Set.ext fun X ↦ isMinOn_yalmipPolarObj_iff_exists_isMinOn_yalmipSlackObj A b C hr y Z X⟩

/-- Joint minimizer characterization for the projection-free Yalmip SDP reformulation: `(X, U)`
is jointly optimal over `S^n × S^n_+` iff `X` minimizes `sdpAugLagObj` and
`U = Π_{S^n_+}(r X - Z)`. -/
theorem mem_psdCone_and_isMinOn_yalmipSlackObj_iff
    (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F) (C : Matrix.SymmFrobenius n)
    {r : ℝ} (hr : 0 < r) (y : F) (Z X U : Matrix.SymmFrobenius n) :
    (U ∈ ProperCone.psdCone n ∧
      IsMinOn (fun p : Matrix.SymmFrobenius n × Matrix.SymmFrobenius n ↦
        yalmipSlackObj A b C r y Z p.1 p.2)
        (Set.univ ×ˢ (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))) (X, U)) ↔
      IsMinOn (sdpAugLagObj A b C r y Z) Set.univ X ∧
        U = (ProperCone.psdCone n).proj (r • X - Z) := by
  refine ⟨fun ⟨hU, hXU⟩ ↦ ?_, fun ⟨hX, hU⟩ ↦ ?_⟩
  · have hX' : IsMinOn (sdpAugLagObj A b C r y Z) Set.univ X := by
      rw [isMinOn_sdpAugLagObj_iff_isMinOn_yalmipPolarObj,
        isMinOn_yalmipPolarObj_iff_exists_isMinOn_yalmipSlackObj A b C hr]
      exact ⟨U, hU, hXU⟩
    rw [isMinOn_iff] at hXU
    have hle := hXU (X, (ProperCone.psdCone n).proj (r • X - Z))
      ⟨Set.mem_univ X, (ProperCone.psdCone n).proj_mem (r • X - Z)⟩
    dsimp only at hle
    rw [yalmipSlackObj_def, yalmipSlackObj_def, add_le_add_iff_left,
      mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 1 / (2 * r)), add_le_add_iff_left,
      sub_eq_of_eq_add' ((ProperCone.psdCone n).add_polar_proj_eq_self (r • X - Z)).symm] at hle
    exact ⟨hX', (norm_sub_sq_eq_norm_polar_proj_sq_iff hU).mp
      (le_antisymm hle (norm_polar_proj_sq_le hU))⟩
  · subst hU
    refine ⟨(ProperCone.psdCone n).proj_mem _, ?_⟩
    rw [isMinOn_iff]; rintro ⟨X', U'⟩ ⟨_, hU'⟩
    have hX' := (isMinOn_sdpAugLagObj_iff_isMinOn_yalmipPolarObj A b C r y Z X).mp hX
    rw [isMinOn_univ_iff] at hX'
    dsimp only
    calc yalmipSlackObj A b C r y Z X ((ProperCone.psdCone n).proj (r • X - Z))
      _ = yalmipPolarObj A b C r y Z X := by
          rw [yalmipSlackObj_def, yalmipPolarObj_def,
            sub_eq_of_eq_add' ((ProperCone.psdCone n).add_polar_proj_eq_self (r • X - Z)).symm]
      _ ≤ yalmipPolarObj A b C r y Z X' := hX' X'
      _ ≤ yalmipSlackObj A b C r y Z X' U' := yalmipPolarObj_le_yalmipSlackObj A b C hr y Z X' hU'

end YalmipALM

end Papers.arxiv_2410_22683
