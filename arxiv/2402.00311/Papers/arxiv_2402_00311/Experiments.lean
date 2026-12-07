module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yinjun Wang, Haixiang Lan, and Yinyu Ye, "A Tuning-Free Primal-Dual Splitting Algorithm for
Large-Scale Semidefinite Programming", arXiv:2402.00311, https://arxiv.org/abs/2402.00311.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2402_00311.Defs

/-!
# Benchmark SDP Formulations and Rank-$r$ Truncated PSD Rounding (Section 3)

Formalization of the benchmark SDP problem classes and low-rank projection rounding from
Section 3 of Wang, Lan, and Ye,
*A Tuning-Free Primal-Dual Splitting Algorithm for Large-Scale Semidefinite Programming*
(`arXiv:2402.00311`):

1. **Maximum Cut (MC) SDP relaxation (`Experiments.tex`, Section 3)**:
   - `maxCutLaplacian G` equals both $\sum_{\{i,j\} \in E} (e_i - e_j)(e_i - e_j)^T$ and the
     graph Laplacian `G.lapMatrix ℝ`.
   - Diagonal constraints `maxCutConstraints n` (`diag(X) = 1`) and `maxCutPrimalSet n`.
   - Relaxation soundness: every vertex cut `S : Finset (Fin n)` yields a rank-one feasible matrix
     `outerSelf (maxCutSignVec S) ∈ maxCutPrimalSet n` whose SDP objective equals
     `4 * (maxCutEdges G S).card`.
2. **Sensor Network Localization (SNL) SDP relaxation (`Experiments.tex`, Section 3)**:
   - Block-matrix constraints `snlPrimalSet a Nx dx Na da` encoding $Z_{1:p,1:p} = I_p$,
     sensor–sensor distances $(e_i - e_j)(e_i - e_j)^T \bullet Y = d_{ij}^2$, and anchor–sensor
     distances $[a_k; -e_j][a_k; -e_j]^T \bullet Z = \hat{d}_{kj}^2$ on
     `Matrix.SymmFrobenius (Fin (p + n))`.
   - Exact realization theorem: any exact Euclidean sensor embedding `x` constructs
     `snlExactMatrix a x ∈ snlPrimalSet a Nx dx Na da` as a sum of `p` rank-one outer products.
3. **Rank-$r$ truncated PSD rounding (`A-Proj^r`, Section 3.1)**:
   - `truncPsdProj r X`: top-$r$ non-negative spectral truncation
     $\sum_{i < \min(r, n)} \max(0, \lambda_i) u_i u_i^T$.
   - Proved properties: PSDness (`truncPsdProj_mem_psdCone`), vanishing at `r = 0`, exact agreement
     with `(ProperCone.psdCone (Fin n)).proj X` when `n ≤ r`, Loewner monotonicity in `r`,
     matrix rank bound `(truncPsdProj r X).toMatrix.rank ≤ r`, and exact Frobenius approximation
     residual `‖X - truncPsdProj r X‖ ^ 2`.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `Papers.arxiv_2402_00311`:

- `maxCutEdgeLaplacian`, `maxCutLaplacian`, `maxCutLaplacian_eq_lapMatrix`, `maxCutConstraints`,
  `maxCutRhs`, `maxCutPrimalSet`, `maxCutSignVec`, `outerSelf_maxCutSignVec_mem_maxCutPrimalSet`,
  `maxCut_sdpObj_eq_four_mul_cutCard`, `sdpOpNormSq_maxCutConstraints`.
- `snlAnchorBlockMat`, `snlSensorVec`, `snlAnchorVec`, `snlExactVec`, `snlExactMatrix`,
  `snlConstraint`, `snlPrimalSet`, `snlExactMatrix_mem_psdCone`, `snlExactMatrix_mem_snlPrimalSet`.
- `truncPsdProj`, `truncPsdProj_zero`, `truncPsdProj_mem_psdCone`, `truncPsdProj_of_le`,
  `truncPsdProj_mono`, `rank_toMatrix_truncPsdProj_le`, `norm_sub_truncPsdProj_sq`,
  `norm_sub_truncPsdProj_antitone`.

## Source correspondence

- `Experiments.tex`: Problem 2 (Maximum cut, lines 6–13), Problem 3
  (Sensor network localization, lines 14–40), and Section 3.1 low-rank rounding heuristic
  $\mathrm{A\text{-}Proj}^r_{\mathbb{S}_+^{n\times n}}$ (lines 44–48).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_00311

private lemma inner_outerSelf_outerSelf {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Matrix.SymmFrobenius.outerSelf u) (Matrix.SymmFrobenius.outerSelf v) =
      (inner ℝ u v) ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, PiLp.inner_apply, sq]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_euclideanSpace_single_left {n : ℕ} (i : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) v = v.ofLp i := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply]

private lemma sum_ite_eq_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (M : Matrix ι ι ℝ) :
    (∑ x : ι, ∑ y : ι, (if a = x ∧ b = y then (1 : ℝ) else 0) * M x y) = M a b := by
  have hrow : ∀ x : ι, (∑ y : ι, (if a = x ∧ b = y then (1 : ℝ) else 0) * M x y) =
      if x = a then M a b else 0 := fun x ↦ by
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x]
  simp

private lemma inner_symmSingle_self {n : ℕ} (i : Fin n) (X : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ (Matrix.SymmFrobenius.symmSingle i i) X = X.toMatrix i i := by
  classical
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply]
  exact sum_ite_eq_entry i i X.toMatrix

/-! ### 1. Maximum Cut (MC) SDP Relaxation -/

section MaxCut

/-- Edge rank-one Laplacian matrix $(e_i - e_j)(e_i - e_j)^T$ for an undirected edge
`e : Sym2 (Fin n)`. -/
noncomputable def maxCutEdgeLaplacian {n : ℕ} : Sym2 (Fin n) → Matrix.SymmFrobenius (Fin n) :=
  Sym2.lift
    ⟨fun i j ↦ Matrix.SymmFrobenius.outerSelf
        (EuclideanSpace.single i 1 - EuclideanSpace.single j 1),
      fun i j ↦ by
        dsimp only
        rw [show EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single i 1 =
          -(EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1) by abel,
          Matrix.SymmFrobenius.outerSelf_neg]⟩

/-- Evaluation of `maxCutEdgeLaplacian` on `s(i, j)`. -/
@[simp, grind =]
theorem maxCutEdgeLaplacian_mk {n : ℕ} (i j : Fin n) :
    maxCutEdgeLaplacian s(i, j) =
      Matrix.SymmFrobenius.outerSelf
        (EuclideanSpace.single i 1 - EuclideanSpace.single j 1) := by rfl

/-- Graph Laplacian cost matrix $L = \sum_{\{i,j\} \in E} (e_i - e_j)(e_i - e_j)^T$ for a simple
graph `G` on `Fin n`. -/
noncomputable def maxCutLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix.SymmFrobenius (Fin n) :=
  ∑ e ∈ G.edgeFinset, maxCutEdgeLaplacian e

/-- Definitional formula for `maxCutLaplacian`. -/
theorem maxCutLaplacian_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    maxCutLaplacian G = ∑ e ∈ G.edgeFinset, maxCutEdgeLaplacian e := by rfl

private lemma toMatrix_maxCutEdgeLaplacian_diag {n : ℕ} {e : Sym2 (Fin n)} (he : ¬e.IsDiag)
    (a : Fin n) :
    (maxCutEdgeLaplacian e).toMatrix a a = if a ∈ e then (1 : ℝ) else 0 := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp he
    rw [maxCutEdgeLaplacian_mk, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.ofLp_single, Pi.single_apply, Sym2.mem_iff]
    by_cases hai : a = i
    · subst hai; simp [hij]
    · by_cases haj : a = j
      · subst haj; simp [hai]
      · simp [hai, haj]

private lemma toMatrix_maxCutEdgeLaplacian_of_ne {n : ℕ} (e : Sym2 (Fin n)) {a b : Fin n}
    (hab : a ≠ b) :
    (maxCutEdgeLaplacian e).toMatrix a b = if e = s(a, b) then (-1 : ℝ) else 0 := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [maxCutEdgeLaplacian_mk, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.ofLp_single, Pi.single_apply]
    by_cases he : s(i, j) = s(a, b)
    · simp only [he, ↓reduceIte]
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab, hab.symm]
    · simp only [he, ↓reduceIte]
      rw [Sym2.eq_iff] at he
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all

/-- The sum $\sum_{\{i,j\} \in E} (e_i - e_j)(e_i - e_j)^T$ agrees entrywise with Mathlib's
graph Laplacian `G.lapMatrix ℝ`. -/
theorem maxCutLaplacian_eq_lapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (maxCutLaplacian G).toMatrix = G.lapMatrix ℝ := by
  ext a b
  rw [maxCutLaplacian_def, map_sum, Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    have hdiag : ∀ e ∈ G.edgeFinset, (maxCutEdgeLaplacian e).toMatrix a a =
        if a ∈ e then (1 : ℝ) else 0 := fun e he ↦
      toMatrix_maxCutEdgeLaplacian_diag (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)) a
    rw [Finset.sum_congr rfl hdiag, ← Finset.sum_filter]
    have hfilt : G.edgeFinset.filter (fun e ↦ a ∈ e) = G.incidenceFinset a := by
      ext e
      rw [Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_incidenceFinset]
      change (e ∈ G.edgeSet ∧ a ∈ e) ↔ (e ∈ G.edgeSet ∧ a ∈ e)
      exact Iff.rfl
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_incidenceFinset_eq_degree]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · have hoff : ∀ e ∈ G.edgeFinset, (maxCutEdgeLaplacian e).toMatrix a b =
        if e = s(a, b) then (-1 : ℝ) else 0 := fun e _ ↦
      toMatrix_maxCutEdgeLaplacian_of_ne e hab
    rw [Finset.sum_congr rfl hoff, Finset.sum_ite_eq']
    simp only [G.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hab, Matrix.of_apply, zero_sub]
    by_cases hadj : G.Adj a b <;> simp [hadj]

/-- `maxCutLaplacian G` is positive semidefinite. -/
theorem maxCutLaplacian_mem_psdCone {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    maxCutLaplacian G ∈ ProperCone.psdCone (Fin n) := by
  rw [ProperCone.mem_psdCone_iff, maxCutLaplacian_eq_lapMatrix]
  exact G.posSemidef_lapMatrix ℝ

/-- Diagonal constraint matrices $E_{ii}$ (`diag(X) = 1`) for the Max-Cut SDP relaxation. -/
noncomputable def maxCutConstraints (n : ℕ) : Fin n → Matrix.SymmFrobenius (Fin n) :=
  fun i ↦ Matrix.SymmFrobenius.symmSingle i i

/-- Right-hand side vector $\mathbf{1} \in \mathbb{R}^n$ for `diag(X) = 1`. -/
noncomputable def maxCutRhs (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ 1)

/-- Feasible set $\{X \in \mathbb{S}_+^n \mid \mathrm{diag}(X) = \mathbf{1}\}$ for the Max-Cut SDP
relaxation. -/
noncomputable def maxCutPrimalSet (n : ℕ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  sdpPrimalSet (maxCutConstraints n) (maxCutRhs n)

/-- Entrywise characterization of `maxCutPrimalSet n`. -/
@[simp, grind =]
theorem mem_maxCutPrimalSet_iff {n : ℕ} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ maxCutPrimalSet n ↔ X ∈ ProperCone.psdCone (Fin n) ∧ ∀ i : Fin n, X.toMatrix i i = 1 := by
  rw [maxCutPrimalSet, mem_sdpPrimalSet_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [PiLp.ext_iff, sdpForwardOp_apply, maxCutConstraints, inner_symmSingle_self,
    maxCutRhs]

/-- `maxCutPrimalSet n` is always nonempty (the identity matrix belongs to it). -/
theorem maxCutPrimalSet_nonempty (n : ℕ) : (maxCutPrimalSet n).Nonempty := by
  refine ⟨Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one, ?_⟩
  rw [mem_maxCutPrimalSet_iff, ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  exact ⟨Matrix.PosSemidef.one, fun _ ↦ Matrix.one_apply_eq _⟩

/-- For `n ≥ 1`, `sdpOpNormSq (maxCutConstraints n) = 1`. -/
theorem sdpOpNormSq_maxCutConstraints (n : ℕ) [NeZero n] :
    sdpOpNormSq (maxCutConstraints n) = 1 := by
  have hle : sdpOpNormSq (maxCutConstraints n) ≤ 1 := by
    have hnorm : ‖sdpForwardOp (maxCutConstraints n)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
      rw [one_mul]
      have hsq : ‖sdpForwardOp (maxCutConstraints n) X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiag : (sdpForwardOp (maxCutConstraints n) X).ofLp i = X.toMatrix i i := by
          rw [sdpForwardOp_apply, maxCutConstraints, inner_symmSingle_self]
        rw [hdiag, Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (X.toMatrix i j)) (Finset.mem_univ i)
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg X) hsq
    rw [sdpOpNormSq_def]
    have hsq := pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hnorm 2
    simpa only [one_pow] using hsq
  have hge : 1 ≤ sdpOpNormSq (maxCutConstraints n) := by
    let E₀ := Matrix.SymmFrobenius.symmSingle (0 : Fin n) 0
    have hE₀_norm : ‖E₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_symmSingle_self]
      exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left 0 0
    have hF_norm : ‖sdpForwardOp (maxCutConstraints n) E₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (0 : Fin n)]
      · have h0 : (sdpForwardOp (maxCutConstraints n) E₀).ofLp 0 = 1 := by
          rw [sdpForwardOp_apply, maxCutConstraints, inner_symmSingle_self]
          exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left 0 0
        rw [h0, norm_one, one_pow]
      · intro i _ hi
        have hi0 : (sdpForwardOp (maxCutConstraints n) E₀).ofLp i = 0 := by
          rw [sdpForwardOp_apply, maxCutConstraints, inner_symmSingle_self]
          exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl hi) (.inl hi)
        rw [hi0, norm_zero, zero_pow two_ne_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hbd := norm_sdpForwardOp_sq_le (maxCutConstraints n) E₀
    rw [hF_norm, hE₀_norm, mul_one] at hbd
    exact hbd
  exact le_antisymm hle hge

/-- Cut sign vector in $\{\pm 1\}^n$ associated with a vertex subset `S : Finset (Fin n)`. -/
noncomputable def maxCutSignVec {n : ℕ} (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i ∈ S then (1 : ℝ) else -1

/-- Coordinate of `maxCutSignVec S` at vertex `i`. -/
@[simp, grind =]
theorem maxCutSignVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (maxCutSignVec S).ofLp i = if i ∈ S then (1 : ℝ) else -1 := by rfl

/-- The rank-one lifted cut matrix `outerSelf (maxCutSignVec S)` is feasible for the Max-Cut SDP
relaxation. -/
theorem outerSelf_maxCutSignVec_mem_maxCutPrimalSet {n : ℕ} (S : Finset (Fin n)) :
    Matrix.SymmFrobenius.outerSelf (maxCutSignVec S) ∈ maxCutPrimalSet n := by
  rw [mem_maxCutPrimalSet_iff]
  refine ⟨ProperCone.outerSelf_mem_psdCone _, fun i ↦ ?_⟩
  rw [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, maxCutSignVec_apply]
  split_ifs <;> norm_num

/-- Set of edges of `G` crossing the cut `(S, Sᶜ)`. -/
def maxCutEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun i j ↦ (i ∈ S) != (j ∈ S),
    by intro i j; simp [Bool.bne_eq_xor, Bool.xor_comm]⟩ e)

/-- Membership in `maxCutEdges G S` for `s(i, j)`. -/
@[simp]
theorem mk_mem_maxCutEdges_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {i j : Fin n} :
    s(i, j) ∈ maxCutEdges G S ↔ G.Adj i j ∧ (i ∈ S) ≠ (j ∈ S) := by
  simp only [maxCutEdges, Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, bne_iff_ne, ne_eq, decide_eq_decide]
  exact and_congr_right fun _ ↦ ⟨fun h hpq ↦ h (iff_of_eq hpq), fun h hpq ↦ h (propext hpq)⟩

/-- Exact cut-value identity: `sdpObj (maxCutLaplacian G) (outerSelf (maxCutSignVec S))` equals
`4 * (maxCutEdges G S).card`. -/
theorem maxCut_sdpObj_eq_four_mul_cutCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    sdpObj (maxCutLaplacian G) (Matrix.SymmFrobenius.outerSelf (maxCutSignVec S)) =
      4 * ((maxCutEdges G S).card : ℝ) := by
  rw [sdpObj_def, maxCutLaplacian_def, sum_inner]
  have hterm : ∀ e ∈ G.edgeFinset,
      inner ℝ (maxCutEdgeLaplacian e) (Matrix.SymmFrobenius.outerSelf (maxCutSignVec S)) =
        if e ∈ maxCutEdges G S then (4 : ℝ) else 0 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hadj : G.Adj i j := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      rw [maxCutEdgeLaplacian_mk, inner_outerSelf_outerSelf, inner_sub_left,
        inner_euclideanSpace_single_left, inner_euclideanSpace_single_left,
        maxCutSignVec_apply, maxCutSignVec_apply]
      by_cases hcut : s(i, j) ∈ maxCutEdges G S
      · simp only [hcut, ↓reduceIte]
        rw [mk_mem_maxCutEdges_iff] at hcut
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all <;> norm_num
      · simp only [hcut, ↓reduceIte]
        rw [mk_mem_maxCutEdges_iff] at hcut
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all
  have hinter : G.edgeFinset ∩ maxCutEdges G S = maxCutEdges G S :=
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, hinter, Finset.sum_const, nsmul_eq_mul,
    mul_comm]

end MaxCut

/-! ### 2. Sensor Network Localization (SNL) SDP Relaxation -/

section SensorNetworkLocalization

/-- Lifts a vector `v : EuclideanSpace ℝ (Fin p)` into the top `Fin p` coordinates of
`EuclideanSpace ℝ (Fin (p + n))`. -/
noncomputable def snlAnchorLift {p n : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin (p + n)) :=
  WithLp.toLp 2 (fun idx ↦ match finSumFinEquiv.symm idx with
    | .inl u => v.ofLp u
    | .inr _ => 0)

/-- Evaluation of `snlAnchorLift v` on the top block `Fin.castAdd n u`. -/
@[simp, grind =]
theorem snlAnchorLift_castAdd {p n : ℕ} (v : EuclideanSpace ℝ (Fin p)) (u : Fin p) :
    (snlAnchorLift (n := n) v).ofLp (Fin.castAdd n u) = v.ofLp u := by
  rw [← finSumFinEquiv_apply_left]
  simp [snlAnchorLift]

/-- Evaluation of `snlAnchorLift v` on the bottom block `Fin.natAdd p j`. -/
@[simp, grind =]
theorem snlAnchorLift_natAdd {p n : ℕ} (v : EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    (snlAnchorLift (n := n) v).ofLp (Fin.natAdd p j) = 0 := by
  rw [← finSumFinEquiv_apply_right]
  simp [snlAnchorLift]

/-- Evaluation of `snlAnchorLift v` on the top block `finSumFinEquiv (.inl u)`. -/
theorem snlAnchorLift_inl {p n : ℕ} (v : EuclideanSpace ℝ (Fin p)) (u : Fin p) :
    (snlAnchorLift (n := n) v).ofLp (finSumFinEquiv (.inl u)) = v.ofLp u := by
  simp [snlAnchorLift]

/-- Evaluation of `snlAnchorLift v` on the bottom block `finSumFinEquiv (.inr j)`. -/
theorem snlAnchorLift_inr {p n : ℕ} (v : EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    (snlAnchorLift (n := n) v).ofLp (finSumFinEquiv (.inr j)) = 0 := by
  simp [snlAnchorLift]

/-- Rank-one sensor–sensor difference vector $e_{p+i} - e_{p+j} \in \mathbb{R}^{p+n}$. -/
noncomputable def snlSensorVec (p : ℕ) {n : ℕ} (i j : Fin n) :
    EuclideanSpace ℝ (Fin (p + n)) :=
  EuclideanSpace.single (finSumFinEquiv (.inr i)) 1 -
    EuclideanSpace.single (finSumFinEquiv (.inr j)) 1

/-- Rank-one anchor–sensor difference vector $[a_k; -e_j] \in \mathbb{R}^{p+n}$. -/
noncomputable def snlAnchorVec {p n : ℕ} (a_k : EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    EuclideanSpace ℝ (Fin (p + n)) :=
  snlAnchorLift a_k - EuclideanSpace.single (finSumFinEquiv (.inr j)) 1

/-- Rank-one block constraint matrix for fixed `(u, v)` forcing the `(1:p, 1:p)` block entry of `Z`
to equal `(I_p)_{uv}` (`1` on diagonal, `0` off-diagonal). -/
noncomputable def snlAnchorBlockMat (p n : ℕ) (u v : Fin p) : Matrix.SymmFrobenius (Fin (p + n)) :=
  Matrix.SymmFrobenius.symmSingle (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v))

/-- Column-`u` rank-one factor `[e_u; x_1^{(u)}; ...; x_n^{(u)}]` of the exact SNL realization
matrix $Z = [I_p, X; X^T, X^T X]$. -/
noncomputable def snlExactVec {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (u : Fin p) :
    EuclideanSpace ℝ (Fin (p + n)) :=
  WithLp.toLp 2 (fun idx ↦ match finSumFinEquiv.symm idx with
    | .inl u' => if u' = u then (1 : ℝ) else 0
    | .inr j => (x j).ofLp u)

/-- Top-block coordinate of `snlExactVec x u` at `Fin.castAdd n u'`. -/
@[simp, grind =]
theorem snlExactVec_castAdd {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (u u' : Fin p) :
    (snlExactVec x u).ofLp (Fin.castAdd n u') = if u' = u then (1 : ℝ) else 0 := by
  rw [← finSumFinEquiv_apply_left]
  simp [snlExactVec]

/-- Bottom-block coordinate of `snlExactVec x u` at `Fin.natAdd p j`. -/
@[simp, grind =]
theorem snlExactVec_natAdd {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (u : Fin p)
    (j : Fin n) :
    (snlExactVec x u).ofLp (Fin.natAdd p j) = (x j).ofLp u := by
  rw [← finSumFinEquiv_apply_right]
  simp [snlExactVec]

/-- Top-block coordinate of `snlExactVec x u`. -/
theorem snlExactVec_inl {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (u u' : Fin p) :
    (snlExactVec x u).ofLp (finSumFinEquiv (.inl u')) = if u' = u then (1 : ℝ) else 0 := by
  simp [snlExactVec]

/-- Bottom-block coordinate of `snlExactVec x u`. -/
theorem snlExactVec_inr {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (u : Fin p) (j : Fin n) :
    (snlExactVec x u).ofLp (finSumFinEquiv (.inr j)) = (x j).ofLp u := by
  simp [snlExactVec]

/-- Exact block PSD realization matrix
$$Z = \begin{pmatrix} I_p & X \\ X^T & X^T X \end{pmatrix}
  = \sum_{u=1}^p w_u w_u^T \in \mathbb{S}_+^{p+n}$$
associated with sensor coordinates `x : Fin n → EuclideanSpace ℝ (Fin p)`. -/
noncomputable def snlExactMatrix {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix.SymmFrobenius (Fin (p + n)) :=
  ∑ u : Fin p, Matrix.SymmFrobenius.outerSelf (snlExactVec x u)

/-- `snlExactMatrix x` is always positive semidefinite. -/
theorem snlExactMatrix_mem_psdCone {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    snlExactMatrix x ∈ ProperCone.psdCone (Fin (p + n)) :=
  (ProperCone.psdCone (Fin (p + n))).sum_mem fun u _ ↦
    ProperCone.outerSelf_mem_psdCone (snlExactVec x u)

/-- Top-left $p \times p$ block of `(snlExactMatrix x).toMatrix` equals the identity matrix
`I_p`. -/
theorem snlExactMatrix_inl_inl {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (u₁ u₂ : Fin p) :
    (snlExactMatrix x).toMatrix (finSumFinEquiv (.inl u₁)) (finSumFinEquiv (.inl u₂)) =
      if u₁ = u₂ then (1 : ℝ) else 0 := by
  rw [snlExactMatrix, map_sum, Matrix.sum_apply]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, snlExactVec_inl]
  by_cases h : u₁ = u₂
  · subst h
    simp
  · have h0 : ∀ u : Fin p, (if u₁ = u then (1 : ℝ) else 0) * (if u₂ = u then 1 else 0) = 0 :=
      fun u ↦ by by_cases h1 : u₁ = u <;> by_cases h2 : u₂ = u <;> simp_all
    simp only [Finset.sum_congr rfl fun u _ ↦ h0 u, Finset.sum_const_zero, h, ↓reduceIte]

/-- Top-right $(u, j)$ block entry of `(snlExactMatrix x).toMatrix` equals `(x j).ofLp u`. -/
theorem snlExactMatrix_inl_inr {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (u : Fin p)
    (j : Fin n) :
    (snlExactMatrix x).toMatrix (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inr j)) =
      (x j).ofLp u := by
  rw [snlExactMatrix, map_sum, Matrix.sum_apply]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, snlExactVec_inl, snlExactVec_inr]
  rw [Finset.sum_eq_single u]
  · simp
  · intro c _ hc; simp [hc.symm]
  · intro h; exact False.elim (h (Finset.mem_univ u))

/-- Bottom-right $(i, j)$ block entry of `(snlExactMatrix x).toMatrix` equals `inner ℝ (x i) (x j)`.
-/
theorem snlExactMatrix_inr_inr {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (i j : Fin n) :
    (snlExactMatrix x).toMatrix (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) =
      inner ℝ (x i) (x j) := by
  rw [snlExactMatrix, map_sum, Matrix.sum_apply, PiLp.inner_apply]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, snlExactVec_inr, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Canonical SNL SDP feasible set on `Matrix.SymmFrobenius (Fin (p + n))`:
1. $Z \succeq 0$,
2. top-left block $Z_{1:p, 1:p} = I_p$,
3. sensor–sensor edge constraints $(e_{p+i} - e_{p+j})(e_{p+i} - e_{p+j})^T \bullet Z = d_{ij}^2$
   for all `(i, j) ∈ Nx`,
4. anchor–sensor edge constraints $[a_k; -e_j][a_k; -e_j]^T \bullet Z = \hat{d}_{kj}^2$
   for all `(k, j) ∈ Na`. -/
def snlPrimalSet {p n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin p))
    (Nx : Finset (Fin n × Fin n)) (dx : Fin n × Fin n → ℝ)
    (Na : Finset (Fin m × Fin n)) (da : Fin m × Fin n → ℝ) :
    Set (Matrix.SymmFrobenius (Fin (p + n))) :=
  {Z | Z ∈ ProperCone.psdCone (Fin (p + n)) ∧
    (∀ u v : Fin p,
      Z.toMatrix (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) =
        if u = v then 1 else 0) ∧
    (∀ e ∈ Nx,
      inner ℝ (Matrix.SymmFrobenius.outerSelf (snlSensorVec p e.1 e.2)) Z = dx e) ∧
    (∀ e ∈ Na,
      inner ℝ (Matrix.SymmFrobenius.outerSelf (snlAnchorVec (a e.1) e.2)) Z = da e)}

/-- Every exact Euclidean sensor realization `x` produces a matrix `snlExactMatrix x` belonging to
`snlPrimalSet a Nx dx Na da`. -/
theorem snlExactMatrix_mem_snlPrimalSet {p n m : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin p)}
    {Nx : Finset (Fin n × Fin n)} {dx : Fin n × Fin n → ℝ}
    {Na : Finset (Fin m × Fin n)} {da : Fin m × Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    (hx : ∀ e ∈ Nx, ‖x e.1 - x e.2‖ ^ 2 = dx e)
    (ha : ∀ e ∈ Na, ‖a e.1 - x e.2‖ ^ 2 = da e) :
    snlExactMatrix x ∈ snlPrimalSet a Nx dx Na da := by
  refine ⟨snlExactMatrix_mem_psdCone x, fun u v ↦ snlExactMatrix_inl_inl x u v, ?_, ?_⟩
  · intro e he
    rw [snlExactMatrix, inner_sum]
    have hterm : ∀ u : Fin p,
        inner ℝ (Matrix.SymmFrobenius.outerSelf (snlSensorVec p e.1 e.2))
          (Matrix.SymmFrobenius.outerSelf (snlExactVec x u)) =
          ((x e.1).ofLp u - (x e.2).ofLp u) ^ 2 := fun u ↦ by
      rw [inner_outerSelf_outerSelf, snlSensorVec, inner_sub_left,
        inner_euclideanSpace_single_left, inner_euclideanSpace_single_left, snlExactVec_inr,
        snlExactVec_inr]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← hx e he, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  · intro e he
    rw [snlExactMatrix, inner_sum]
    have hterm : ∀ u : Fin p,
        inner ℝ (Matrix.SymmFrobenius.outerSelf (snlAnchorVec (a e.1) e.2))
          (Matrix.SymmFrobenius.outerSelf (snlExactVec x u)) =
          ((a e.1).ofLp u - (x e.2).ofLp u) ^ 2 := fun u ↦ by
      rw [inner_outerSelf_outerSelf, snlAnchorVec, inner_sub_left,
        inner_euclideanSpace_single_left, snlExactVec_inr]
      have hlift : inner ℝ (snlAnchorLift (n := n) (a e.1)) (snlExactVec x u) =
          (a e.1).ofLp u := by
        rw [PiLp.inner_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [RCLike.inner_apply, conj_trivial, snlAnchorLift_inl, snlExactVec_inl,
          snlAnchorLift_inr, Finset.sum_const_zero, add_zero, mul_zero]
        rw [Finset.sum_eq_single u]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact False.elim (h (Finset.mem_univ u))
      rw [hlift]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← ha e he, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]

/-- Indexed SNL SDP constraint family `snlConstraintAt a Nx Na` on
`(Fin p × Fin p) ⊕ Nx ⊕ Na`, bridging `snlPrimalSet` to `sdpPrimalSet` once flattened
via `Fintype.equivFin`. -/
noncomputable def snlConstraintAt {p n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin p))
    (Nx : Finset (Fin n × Fin n)) (Na : Finset (Fin m × Fin n)) :
    (Fin p × Fin p) ⊕ Nx ⊕ Na → Matrix.SymmFrobenius (Fin (p + n))
  | .inl (u, v) => snlAnchorBlockMat p n u v
  | .inr (.inl e) => Matrix.SymmFrobenius.outerSelf (snlSensorVec p e.1.1 e.1.2)
  | .inr (.inr e) => Matrix.SymmFrobenius.outerSelf (snlAnchorVec (a e.1.1) e.1.2)

/-- Right-hand side value associated with each constraint in `snlConstraintAt`. -/
noncomputable def snlRhsAt {p n m : ℕ} (Nx : Finset (Fin n × Fin n)) (dx : Fin n × Fin n → ℝ)
    (Na : Finset (Fin m × Fin n)) (da : Fin m × Fin n → ℝ) :
    (Fin p × Fin p) ⊕ Nx ⊕ Na → ℝ
  | .inl (u, v) => if u = v then (1 : ℝ) else 0
  | .inr (.inl e) => dx e.1
  | .inr (.inr e) => da e.1

/-- Equivalence between `snlPrimalSet` and `sdpPrimalSet` under flattening of the
constraint index type via `Fintype.equivFin`. -/
theorem mem_snlPrimalSet_iff_mem_sdpPrimalSet {p n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin p))
    (Nx : Finset (Fin n × Fin n)) (dx : Fin n × Fin n → ℝ)
    (Na : Finset (Fin m × Fin n)) (da : Fin m × Fin n → ℝ)
    (Z : Matrix.SymmFrobenius (Fin (p + n))) :
    let e := Fintype.equivFin ((Fin p × Fin p) ⊕ Nx ⊕ Na)
    Z ∈ snlPrimalSet a Nx dx Na da ↔
      Z ∈ sdpPrimalSet (fun i ↦ snlConstraintAt a Nx Na (e.symm i))
        (WithLp.toLp 2 fun i ↦ snlRhsAt Nx dx Na da (e.symm i)) := by
  intro e
  rw [snlPrimalSet, mem_sdpPrimalSet_iff]
  refine and_congr_right fun _ ↦ ?_
  have hall_equiv :
      (∀ i : Fin (Fintype.card ((Fin p × Fin p) ⊕ Nx ⊕ Na)),
        inner ℝ (snlConstraintAt a Nx Na (e.symm i)) Z = snlRhsAt Nx dx Na da (e.symm i)) ↔
      (∀ k : (Fin p × Fin p) ⊕ Nx ⊕ Na,
        inner ℝ (snlConstraintAt a Nx Na k) Z = snlRhsAt Nx dx Na da k) :=
    ⟨fun h k ↦ by simpa only [Equiv.symm_apply_apply] using h (e k), fun h i ↦ h (e.symm i)⟩
  have hanchor : ∀ u v : Fin p, inner ℝ (snlAnchorBlockMat p n u v) Z =
      if u = v then Z.toMatrix (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v))
      else 2 * Z.toMatrix (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) := by
    intro u v
    classical
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      exact inner_symmSingle_self (finSumFinEquiv (.inl u)) Z
    · rw [snlAnchorBlockMat, Matrix.SymmFrobenius.inner_eq_sum]
      have hne : finSumFinEquiv (.inl u : Fin p ⊕ Fin n) ≠ finSumFinEquiv (.inl v) := by
        simp [huv]
      simp only [Matrix.SymmFrobenius.toMatrix_symmSingle_of_ne hne, Matrix.add_apply,
        Matrix.single_apply, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ x : Fin (p + n), ∑ y : Fin (p + n),
          (if finSumFinEquiv (.inl u) = x ∧ finSumFinEquiv (.inl v) = y then 1 else 0) *
            Z.toMatrix x y) =
          Z.toMatrix (finSumFinEquiv (.inl u)) (finSumFinEquiv (.inl v)) :=
        sum_ite_eq_entry _ _ Z.toMatrix
      have h2 : (∑ x : Fin (p + n), ∑ y : Fin (p + n),
          (if finSumFinEquiv (.inl v) = x ∧ finSumFinEquiv (.inl u) = y then 1 else 0) *
            Z.toMatrix x y) =
          Z.toMatrix (finSumFinEquiv (.inl v)) (finSumFinEquiv (.inl u)) :=
        sum_ite_eq_entry _ _ Z.toMatrix
      simp only [h1, h2, Z.toMatrix_apply_comm (finSumFinEquiv (.inl v))
        (finSumFinEquiv (.inl u)), two_mul, huv, ↓reduceIte]
  simp only [PiLp.ext_iff, sdpForwardOp_apply]
  rw [hall_equiv]
  constructor
  · rintro ⟨hb, hx, ha⟩ k
    rcases k with ⟨u, v⟩ | ⟨e1, he1⟩ | ⟨e2, he2⟩
    · simp only [snlConstraintAt, snlRhsAt, hanchor u v, hb u v]
      by_cases huv : u = v <;> simp [huv]
    · exact hx e1 he1
    · exact ha e2 he2
  · intro hall
    refine ⟨fun u v ↦ ?_, fun e1 he1 ↦ ?_, fun e2 he2 ↦ ?_⟩
    · have h := hall (.inl (u, v))
      simp only [snlConstraintAt, snlRhsAt, hanchor u v] at h
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte] at h ⊢; exact h
      · simp only [huv, ↓reduceIte] at h ⊢; linarith
    · exact hall (.inr (.inl ⟨e1, he1⟩))
    · exact hall (.inr (.inr ⟨e2, he2⟩))

end SensorNetworkLocalization

/-! ### 3. Rank-$r$ Truncated PSD Rounding (`A-Proj^r`, Section 3.1) -/

section TruncatedPsdProjection

/-- Rank-$r$ truncated PSD rounding operator $\mathrm{A\text{-}Proj}^r_{\mathbb{S}_+^{n \times n}}$
from Section 3.1 (`Experiments.tex:44–48`), summing the largest `min r n` non-negative
eigencomponents $\sum_{i < r} \max(0, \lambda_i) u_i u_i^T$ where $\lambda_0 \ge \dots \ge
\lambda_{n-1}$ are the sorted eigenvalues of `X`. -/
noncomputable def truncPsdProj {n : ℕ} (r : ℕ) (X : Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) :=
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hT.eigenvalues finrank_euclideanSpace_fin
  ∑ i : Fin n, if (i : ℕ) < r then
    max 0 (lam i) • Matrix.SymmFrobenius.outerSelf (b i)
  else 0

/-- Definitional formula for `truncPsdProj`. -/
theorem truncPsdProj_def {n : ℕ} (r : ℕ) (X : Matrix.SymmFrobenius (Fin n)) :
    truncPsdProj r X =
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix
      let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
      let lam := hT.eigenvalues finrank_euclideanSpace_fin
      ∑ i : Fin n, if (i : ℕ) < r then
        max 0 (lam i) • Matrix.SymmFrobenius.outerSelf (b i)
      else 0 := by rfl

/-- At `r = 0`, `truncPsdProj 0 X` vanishes. -/
@[simp]
theorem truncPsdProj_zero {n : ℕ} (X : Matrix.SymmFrobenius (Fin n)) :
    truncPsdProj 0 X = 0 := by
  simp [truncPsdProj_def]

/-- For every `r : ℕ`, `truncPsdProj r X` lies in `ProperCone.psdCone (Fin n)`. -/
theorem truncPsdProj_mem_psdCone {n : ℕ} (r : ℕ) (X : Matrix.SymmFrobenius (Fin n)) :
    truncPsdProj r X ∈ ProperCone.psdCone (Fin n) := by
  rw [truncPsdProj_def]
  refine (ProperCone.psdCone (Fin n)).sum_mem fun i _ ↦ ?_
  split_ifs
  · exact (ProperCone.psdCone (Fin n)).smul_mem
      (ProperCone.outerSelf_mem_psdCone _) (le_max_left _ _)
  · exact (ProperCone.psdCone (Fin n)).zero_mem

private lemma spectral_sum_outerSelf_eq {n : ℕ} (X : Matrix.SymmFrobenius (Fin n)) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix
    let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
    let lam := hT.eigenvalues finrank_euclideanSpace_fin
    ∑ i : Fin n, lam i • Matrix.SymmFrobenius.outerSelf (b i) = X := by
  intro hT b lam
  apply Matrix.SymmFrobenius.toMatrix_injective
  apply Matrix.toEuclideanLin.injective
  refine b.toBasis.ext fun j ↦ ?_
  have hL : (∑ i : Fin n, lam i • Matrix.SymmFrobenius.outerSelf (b i)).toMatrix.toEuclideanLin
      (b j) = lam j • b j := by
    rw [map_sum, map_sum, LinearMap.sum_apply]
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin n,
        ((lam i • Matrix.SymmFrobenius.outerSelf (b i)).toMatrix.toEuclideanLin (b j)).ofLp k =
          if i = j then lam j * (b j).ofLp k else 0 := fun i ↦ by
      simp only [map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
      have hdot : ∑ x : Fin n, (b i).ofLp x * (b j).ofLp x = inner ℝ (b i) (b j) := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, mul_comm]
      have hmul : ∑ x : Fin n, (b i).ofLp k * (b i).ofLp x * (b j).ofLp x =
          (b i).ofLp k * ∑ x : Fin n, (b i).ofLp x * (b j).ofLp x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hmul, hdot, orthonormal_iff_ite.mp b.orthonormal i j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
    simp [PiLp.smul_apply, smul_eq_mul]
  have hR : X.toMatrix.toEuclideanLin (b j) = lam j • b j :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace_fin j
  exact hL.trans hR.symm

/-- When `n ≤ r`, `truncPsdProj r X` coincides with the exact Frobenius projection
`(ProperCone.psdCone (Fin n)).proj X`. -/
theorem truncPsdProj_of_le {n r : ℕ} (hr : n ≤ r) (X : Matrix.SymmFrobenius (Fin n)) :
    truncPsdProj r X = (ProperCone.psdCone (Fin n)).proj X := by
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix
  set b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  set lam := hT.eigenvalues finrank_euclideanSpace_fin
  let P : Matrix.SymmFrobenius (Fin n) :=
    ∑ i : Fin n, max 0 (lam i) • Matrix.SymmFrobenius.outerSelf (b i)
  let N : Matrix.SymmFrobenius (Fin n) :=
    ∑ i : Fin n, min 0 (lam i) • Matrix.SymmFrobenius.outerSelf (b i)
  have htrunc : truncPsdProj r X = P := by
    rw [truncPsdProj_def]
    dsimp only [P, b, lam]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [lt_of_lt_of_le i.isLt hr, ↓reduceIte]
  have hP_psd : P ∈ ProperCone.psdCone (Fin n) :=
    (ProperCone.psdCone (Fin n)).sum_mem fun i _ ↦
      (ProperCone.psdCone (Fin n)).smul_mem (ProperCone.outerSelf_mem_psdCone _) (le_max_left _ _)
  have hN_pol : N ∈ (ProperCone.psdCone (Fin n)).polar := by
    rw [ProperCone.mem_polar_psdCone_iff]
    have hneg : -N = ∑ i : Fin n, (-min 0 (lam i)) • Matrix.SymmFrobenius.outerSelf (b i) := by
      simp only [N, ← Finset.sum_neg_distrib, neg_smul]
    rw [hneg]
    exact (ProperCone.psdCone (Fin n)).sum_mem fun i _ ↦
      (ProperCone.psdCone (Fin n)).smul_mem (ProperCone.outerSelf_mem_psdCone _)
        (neg_nonneg.mpr (min_le_left _ _))
  have hPN : P + N = X := by
    have hsum : P + N = ∑ i : Fin n, lam i • Matrix.SymmFrobenius.outerSelf (b i) := by
      simp only [P, N, ← Finset.sum_add_distrib, ← add_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [max_add_min, zero_add]
    exact hsum.trans (spectral_sum_outerSelf_eq X)
  have hinner : inner ℝ P N = 0 := by
    rw [real_inner_comm]
    simp only [N, P, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_outerSelf_outerSelf, orthonormal_iff_ite.mp b.orthonormal]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_pow, mul_one]
      rcases le_total 0 (lam i) with h | h
      · simp [min_eq_left h]
      · simp [max_eq_left h]
    · simp [Ne.symm hij]
  rw [htrunc]
  exact ((ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone (Fin n)) (z := X)
    (x := P) (y := N)).mpr ⟨hP_psd, hN_pol, hinner, hPN.symm⟩).1

/-- Loewner monotonicity of `truncPsdProj r X` in `r`: if `r₁ ≤ r₂`, then
`truncPsdProj r₂ X - truncPsdProj r₁ X ∈ ProperCone.psdCone (Fin n)`. -/
theorem truncPsdProj_mono {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (X : Matrix.SymmFrobenius (Fin n)) :
    truncPsdProj r₂ X - truncPsdProj r₁ X ∈ ProperCone.psdCone (Fin n) := by
  rw [truncPsdProj_def, truncPsdProj_def, ← Finset.sum_sub_distrib]
  refine (ProperCone.psdCone (Fin n)).sum_mem fun i _ ↦ ?_
  by_cases h1 : (i : ℕ) < r₁
  · have h2 : (i : ℕ) < r₂ := lt_of_lt_of_le h1 hr
    simp [h1, h2, (ProperCone.psdCone (Fin n)).zero_mem]
  · by_cases h2 : (i : ℕ) < r₂
    · simp only [h1, ↓reduceIte, h2, sub_zero]
      exact (ProperCone.psdCone (Fin n)).smul_mem (ProperCone.outerSelf_mem_psdCone _)
        (le_max_left _ _)
    · simp [h1, h2, (ProperCone.psdCone (Fin n)).zero_mem]

/-- Rank bound: `(truncPsdProj r X).toMatrix.rank ≤ r`. -/
theorem rank_toMatrix_truncPsdProj_le {n : ℕ} (r : ℕ) (X : Matrix.SymmFrobenius (Fin n)) :
    (truncPsdProj r X).toMatrix.rank ≤ r := by
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix
  set b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  set lam := hT.eigenvalues finrank_euclideanSpace_fin
  let S : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (Set.range (fun i : {i : Fin n // (i : ℕ) < r} ↦ (b i.1).ofLp))
  have hle_span : (truncPsdProj r X).toMatrix.mulVecLin.range ≤ S := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, truncPsdProj_def, map_sum, Matrix.sum_mulVec]
    refine S.sum_mem fun i _ ↦ ?_
    split_ifs with hi
    · rw [map_smul, Matrix.smul_mulVec]
      change ((max 0 (lam i)) • ((Matrix.SymmFrobenius.outerSelf (b i)).toMatrix *ᵥ v)) ∈ S
      have hmv : (Matrix.SymmFrobenius.outerSelf (b i)).toMatrix *ᵥ v =
          (dotProduct (b i).ofLp v) • (b i).ofLp := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
          Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmv]
      exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
    · simp [S.zero_mem]
  have hfin : Module.finrank ℝ S ≤ Fintype.card {i : Fin n // (i : ℕ) < r} :=
    (finrank_span_le_card _).trans <| by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
  have hcard : Fintype.card {i : Fin n // (i : ℕ) < r} ≤ r := by
    have hinj : Function.Injective (fun i : {i : Fin n // (i : ℕ) < r} ↦ (⟨i.1.1, i.2⟩ : Fin r)) :=
      fun a b h ↦ Subtype.ext (Fin.ext (by exact congrArg (Fin.val : Fin r → ℕ) h))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  calc (truncPsdProj r X).toMatrix.rank
      = Module.finrank ℝ (truncPsdProj r X).toMatrix.mulVecLin.range := rfl
    _ ≤ Module.finrank ℝ S := Submodule.finrank_mono hle_span
    _ ≤ Fintype.card {i : Fin n // (i : ℕ) < r} := hfin
    _ ≤ r := hcard

/-- Exact squared Frobenius residual identity for rank-`r` truncated PSD rounding:
`‖X - truncPsdProj r X‖ ^ 2 =
  ∑ i : Fin n, (if (i : ℕ) < r then min 0 (λ_i) else λ_i) ^ 2`. -/
theorem norm_sub_truncPsdProj_sq {n : ℕ} (r : ℕ) (X : Matrix.SymmFrobenius (Fin n)) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix
    let lam := hT.eigenvalues finrank_euclideanSpace_fin
    ‖X - truncPsdProj r X‖ ^ 2 =
      ∑ i : Fin n, (if (i : ℕ) < r then min 0 (lam i) else lam i) ^ 2 := by
  intro hT lam
  set b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  let coeff : Fin n → ℝ := fun i ↦ if (i : ℕ) < r then min 0 (lam i) else lam i
  have hdiff : X - truncPsdProj r X =
      ∑ i : Fin n, coeff i • Matrix.SymmFrobenius.outerSelf (b i) := by
    have hX := spectral_sum_outerSelf_eq X
    rw [truncPsdProj_def]
    nth_rw 1 [← hX]
    dsimp only [b, lam]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < r
    · simp only [coeff, hi, ↓reduceIte, lam]
      rw [← sub_smul]
      congr 1
      linarith [max_add_min 0 (lam i)]
    · simp only [coeff, hi, ↓reduceIte, lam, sub_zero]
  rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
  have hrow : ∀ i : Fin n,
      inner ℝ (coeff i • Matrix.SymmFrobenius.outerSelf (b i))
        (∑ j : Fin n, coeff j • Matrix.SymmFrobenius.outerSelf (b j)) = coeff i ^ 2 := fun i ↦ by
    rw [inner_sum]
    have hterm : ∀ j : Fin n,
        inner ℝ (coeff i • Matrix.SymmFrobenius.outerSelf (b i))
          (coeff j • Matrix.SymmFrobenius.outerSelf (b j)) =
          if i = j then coeff i ^ 2 else 0 := fun j ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, inner_outerSelf_outerSelf,
        orthonormal_iff_ite.mp b.orthonormal i j]
      by_cases hij : i = j
      · subst hij; simp [sq]
      · simp [hij]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq]
    simp
  exact Finset.sum_congr rfl fun i _ ↦ hrow i

/-- Truncation error `‖X - truncPsdProj r X‖` is antitone (non-increasing) in the rank `r`. -/
theorem norm_sub_truncPsdProj_antitone {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (X : Matrix.SymmFrobenius (Fin n)) :
    ‖X - truncPsdProj r₂ X‖ ≤ ‖X - truncPsdProj r₁ X‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_sub_truncPsdProj_sq, norm_sub_truncPsdProj_sq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set lam := (Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix).eigenvalues
    finrank_euclideanSpace_fin
  by_cases h1 : (i : ℕ) < r₁
  · simp [h1, lt_of_lt_of_le h1 hr]
  · by_cases h2 : (i : ℕ) < r₂
    · simp only [h1, ↓reduceIte, h2, sq_le_sq]
      rcases le_total 0 (lam i) with h | h
      · rw [min_eq_left h, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right h]
    · simp [h1, h2]

end TruncatedPsdProjection

end Papers.arxiv_2402_00311

