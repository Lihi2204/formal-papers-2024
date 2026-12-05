module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor W. Magoon, Fengyu Yang, Noam
   Aigerman, Shahar Z. Kovalsky, "Differentiation Through Black-Box Quadratic Programming
   Solvers", arXiv:2410.06324 (v1), https://arxiv.org/abs/2410.06324. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06324.Sensitivity
public import Mathlib.Analysis.Convex.StdSimplex

import Mathlib.Algebra.Order.Star.Real

/-!
# Worked Examples, Experimental Formulations, and Source Discrepancy Witnesses

Worked examples, experimental QP formulations (`eqn:proj_simplex`, `eqn:proj_chain`, `eqn:geo`),
source-discrepancy counterexamples with sharp repairs (`sections/preliminaries.tex:41`,
`sections/appendix.tex:204`), and a weakly-active non-differentiability witness
(`sections/preliminaries.tex:69`) for `arXiv:2410.06324v1`.
-/

public section

open Filter Matrix Set
open scoped Topology BigOperators

namespace Papers.arxiv_2410_06324

/-! ### 1. Nondegenerate Coupled Mixed QP Sensitivity Witness -/
section CoupledWitness

/-- Coupled positive definite Hessian `!![2, 1; 1, 2]` on `Fin 2`. -/
def coupledWitnessP : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
lemma coupledWitnessP_def : coupledWitnessP = !![2, 1; 1, 2] := by rfl
@[simp, grind =] lemma coupledWitnessP_apply (i j : Fin 2) :
    coupledWitnessP i j = ![![(2 : ℝ), 1], ![1, 2]] i j := by rfl
/-- Linear cost `![-6, -4]` for the coupled mixed QP witness. -/
def coupledWitnessq : Fin 2 → ℝ := ![-6, -4]
lemma coupledWitnessq_def : coupledWitnessq = ![-6, -4] := by rfl
@[simp, grind =] lemma coupledWitnessq_apply (i : Fin 2) :
    coupledWitnessq i = ![(-6 : ℝ), -4] i := by rfl
/-- Equality constraint matrix `!![1, 1]` (`z₀ + z₁ = 2 + θ`) for the coupled witness. -/
def coupledWitnessA : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
lemma coupledWitnessA_def : coupledWitnessA = !![1, 1] := by rfl
@[simp, grind =] lemma coupledWitnessA_apply (i : Fin 1) (j : Fin 2) :
    coupledWitnessA i j = ![![(1 : ℝ), 1]] i j := by rfl
/-- Parameterized equality right-hand side `![2 + θ]` for the coupled witness. -/
def coupledWitnessb (θ : ℝ) : Fin 1 → ℝ := ![2 + θ]
lemma coupledWitnessb_def (θ : ℝ) : coupledWitnessb θ = ![2 + θ] := by rfl
@[simp, grind =] lemma coupledWitnessb_apply (θ : ℝ) (i : Fin 1) :
    coupledWitnessb θ i = ![2 + θ] i := by rfl
/-- Inequality constraint matrix `!![1, 0; 0, 1]` (`z₀ ≤ 1`, `z₁ ≤ 5`) for the coupled witness. -/
def coupledWitnessC : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
lemma coupledWitnessC_def : coupledWitnessC = !![1, 0; 0, 1] := by rfl
@[simp, grind =] lemma coupledWitnessC_apply (i j : Fin 2) :
    coupledWitnessC i j = ![![(1 : ℝ), 0], ![0, 1]] i j := by rfl
/-- Inequality right-hand side `![1, 5]` for the coupled witness. -/
def coupledWitnessd : Fin 2 → ℝ := ![1, 5]
lemma coupledWitnessd_def : coupledWitnessd = ![1, 5] := by rfl
@[simp, grind =] lemma coupledWitnessd_apply (i : Fin 2) :
    coupledWitnessd i = ![(1 : ℝ), 5] i := by rfl
/-- Derivative `θ ↦ ![θ]` of `coupledWitnessb` as a continuous linear map. -/
noncomputable def coupledWitnessDb : ℝ →L[ℝ] (Fin 1 → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun v _ ↦ v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
lemma coupledWitnessDb_def : coupledWitnessDb = LinearMap.toContinuousLinearMap
    { toFun := fun v _ ↦ v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl
@[simp, grind =] lemma coupledWitnessDb_apply (v : ℝ) (i : Fin 1) :
    coupledWitnessDb v i = v := by rfl

/-- `coupledWitnessP = !![2, 1; 1, 2]` is positive definite. -/
theorem coupledWitnessP_posDef : coupledWitnessP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]) fun x hx ↦ ?_
  rw [show star x ⬝ᵥ (coupledWitnessP *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring]
  rcases (by by_contra h; push Not at h; exact hx (funext fun i ↦ by
    fin_cases i <;> simp [h.1, h.2]) : x 0 ≠ 0 ∨ x 1 ≠ 0) with h | h <;> positivity

/-- At `θ = 0`, `(![1, 1], ![1], ![2, 0])` is a nondegenerate KKT point. -/
theorem isNondegenerateMixedQPKKT_coupledWitness :
    IsNondegenerateMixedQPKKT coupledWitnessP coupledWitnessq coupledWitnessA
      (coupledWitnessb 0) coupledWitnessC coupledWitnessd ![1, 1] ![1] ![2, 0] := by
  refine isNondegenerateMixedQPKKT_iff.mpr ⟨coupledWitnessP_posDef, ?_, ?_, ?_⟩
  · rw [isMixedQPKKT_iff, isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
    refine ⟨⟨by ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num,
      fun j ↦ by fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two]⟩,
      fun j ↦ by fin_cases j <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two],
      by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
  · rw [hasMixedQPActiveLICQ_iff_forall_transpose_mulVec]; intro lam mu hzero hstat
    have hmu1 : mu 1 = 0 := hzero 1 (by simp [mulVec, dotProduct, Fin.sum_univ_two])
    have hs (k : Fin 2) := congr_fun hstat k
    have h1 : lam 0 = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two, hmu1] using hs 1
    have h0 : lam 0 + mu 0 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two, hmu1] using hs 0
    exact ⟨funext fun i ↦ by fin_cases i; exact h1,
      funext (Fin.cases (by change mu 0 = 0; linarith) fun i ↦ by fin_cases i; exact hmu1)⟩
  · rw [hasMixedQPStrictComplementarity_iff]; intro j hj; fin_cases j
    exacts [by norm_num, absurd hj (by simp [mulVec, dotProduct, Fin.sum_univ_two])]

/-- At `θ = 0`, the active inequality finset of the coupled witness is `{0}`. -/
theorem mixedQPActiveFinset_coupledWitness :
    mixedQPActiveFinset coupledWitnessC coupledWitnessd ![1, 1] = {0} := by
  ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- At `θ = 0`, the coupled witness saturates the sharp dimension bound `p + |J| = n`. -/
theorem card_coupledWitness_active_eq : Fintype.card (Fin 1) +
    (mixedQPActiveFinset coupledWitnessC coupledWitnessd ![1, 1]).card =
    Fintype.card (Fin 2) := by rw [mixedQPActiveFinset_coupledWitness]; simp

/-- Explicit evaluation of `mixedQPPrimalFDeriv` for the coupled witness at direction `1`. -/
theorem mixedQPPrimalFDeriv_coupledWitness_one :
    let J₀ := mixedQPActiveFinset coupledWitnessC coupledWitnessd ![1, 1]
    mixedQPPrimalFDeriv coupledWitnessP coupledWitnessA coupledWitnessC J₀
        ![1, 1] ![1] (restrictActiveDual J₀ ![2, 0]) 0 0 0 coupledWitnessDb 0 0 1 =
      ![0, 1] := by
  intro J₀; have hJ₀ : J₀ = {0} := mixedQPActiveFinset_coupledWitness
  let K := reducedKKTMatrix coupledWitnessP coupledWitnessA coupledWitnessC J₀
  have hdet : IsUnit K.det := isUnit_det_reducedKKTMatrix coupledWitnessP_posDef coupledWitnessA
    coupledWitnessC J₀ (by simpa [J₀, coe_mixedQPActiveFinset] using
      isNondegenerateMixedQPKKT_coupledWitness.hasLICQ)
  have hsol : K *ᵥ Sum.elim ![0, 1] (Sum.elim ![-2] (fun _ : ↥J₀ ↦ 1)) =
      reducedKKTRhs (0 : Fin 2 → ℝ) (coupledWitnessDb 1) 0 J₀ := by
    ext (i | i | j)
    · have hact : (activeSubmatrix coupledWitnessC J₀)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = ![1, 0] := by
        ext k; fin_cases k <;> simp [mulVec, dotProduct, Finset.sum_attach, hJ₀]
      rw [mulVec_reducedKKTMatrix_inl, hact]; fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · rw [mulVec_reducedKKTMatrix_inr_inl]; fin_cases i
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · rw [mulVec_reducedKKTMatrix_inr_inr, mulVec, dotProduct]
      simp [show j.1 = 0 by simpa [hJ₀] using j.2, Fin.sum_univ_two]
  ext i; simp only [mixedQPPrimalFDeriv_apply, mixedQPReducedFDeriv_apply, zero_apply]
  rw [show reducedKKTMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) J₀ = 0 by ext (r | r | r) (c | c | c) <;> simp,
    zero_mulVec, sub_zero, ← hsol, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]; rfl

/-- By `hasFDerivAt_mixedQPMinimizer`, `θ ↦ mixedQPMinimizer ... (b θ) ...` has derivative
`![0, 1]` at `θ = 0`. -/
theorem hasDerivAt_coupledWitness :
    HasDerivAt (fun θ : ℝ ↦ mixedQPMinimizer coupledWitnessP coupledWitnessq coupledWitnessA
        (coupledWitnessb θ) coupledWitnessC coupledWitnessd) ![0, 1] 0 := by
  have hb : HasStrictFDerivAt coupledWitnessb coupledWitnessDb 0 := by
    simpa [show (fun θ ↦ (fun _ : Fin 1 ↦ (2 : ℝ)) + coupledWitnessDb θ) = coupledWitnessb from
      by ext θ i; fin_cases i; simp [add_comm]] using
      (hasStrictFDerivAt_const (fun _ : Fin 1 ↦ (2 : ℝ)) (0 : ℝ)).add
        coupledWitnessDb.hasStrictFDerivAt
  simpa [mixedQPPrimalFDeriv_coupledWitness_one] using (hasFDerivAt_mixedQPMinimizer
    isNondegenerateMixedQPKKT_coupledWitness (Eventually.of_forall fun _ ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp) (hasStrictFDerivAt_const _ _)
    (hasStrictFDerivAt_const _ _) (hasStrictFDerivAt_const _ _) hb
    (hasStrictFDerivAt_const _ _) (hasStrictFDerivAt_const _ _)).hasDerivAt
end CoupledWitness

/-! ### 2. Probability Simplex Projection `P₁` (`eqn:proj_simplex`) -/
section SimplexProjection

/-- Standard probability simplex in `ι → ℝ`, realized via `Convexity.StdSimplex ℝ ι`. -/
def stdSimplexSet (ι : Type*) : Set (ι → ℝ) :=
  Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))
lemma stdSimplexSet_def (ι : Type*) : stdSimplexSet ι =
    Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) := by rfl
@[simp, grind =] lemma mem_stdSimplexSet_iff {ι : Type*} [Fintype ι] {z : ι → ℝ} :
    z ∈ stdSimplexSet ι ↔ (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 := by
  rw [stdSimplexSet_def, Convexity.StdSimplex.range_toFun_comp_weights]; simp
/-- Every coordinate of a point in `stdSimplexSet ι` is at most `1`. -/
lemma le_one_of_mem_stdSimplexSet {ι : Type*} {z : ι → ℝ} (hz : z ∈ stdSimplexSet ι) (i : ι) :
    z i ≤ 1 := by rcases hz with ⟨s, rfl⟩; exact s.weights_apply_le_one i
/-- Equality matrix `∑ i, z i = 1` for the probability simplex QP `P₁`. -/
def simplexProjectionA (ι : Type*) : Matrix Unit ι ℝ := Matrix.of fun _ _ ↦ 1
lemma simplexProjectionA_def (ι : Type*) : simplexProjectionA ι = Matrix.of fun _ _ ↦ 1 := by rfl
@[simp, grind =] lemma simplexProjectionA_apply (ι : Type*) (u : Unit) (i : ι) :
    simplexProjectionA ι u i = 1 := by rfl
/-- Equality right-hand side `1` for the probability simplex QP `P₁`. -/
def simplexProjectionb : Unit → ℝ := fun _ ↦ 1
lemma simplexProjectionb_def : simplexProjectionb = fun _ ↦ 1 := by rfl
@[simp, grind =] lemma simplexProjectionb_apply (u : Unit) : simplexProjectionb u = 1 := by rfl
/-- Stacked inequality matrix `[-I; I]` encoding `0 ≤ z` and `z ≤ 1` in `P₁`. -/
noncomputable def simplexProjectionC (ι : Type*) : Matrix (ι ⊕ ι) ι ℝ :=
  Matrix.of (Sum.elim (fun j i ↦ @ite _ (j = i) (Classical.propDecidable _) (-1) 0)
    (fun j i ↦ @ite _ (j = i) (Classical.propDecidable _) 1 0))
lemma simplexProjectionC_def (ι : Type*) : simplexProjectionC ι =
    Matrix.of (Sum.elim (fun j i ↦ @ite _ (j = i) (Classical.propDecidable _) (-1) 0)
      (fun j i ↦ @ite _ (j = i) (Classical.propDecidable _) 1 0)) := by rfl
@[simp, grind =] lemma simplexProjectionC_inl {ι : Type*} (j i : ι) : simplexProjectionC ι
    (Sum.inl j) i = @ite _ (j = i) (Classical.propDecidable _) (-1) 0 := by rfl
@[simp, grind =] lemma simplexProjectionC_inr {ι : Type*} (j i : ι) : simplexProjectionC ι
    (Sum.inr j) i = @ite _ (j = i) (Classical.propDecidable _) 1 0 := by rfl
/-- Inequality right-hand side `[0; 1]` matching `simplexProjectionC ι`. -/
def simplexProjectiond (ι : Type*) : ι ⊕ ι → ℝ := Sum.elim (0 : ι → ℝ) (1 : ι → ℝ)
lemma simplexProjectiond_def (ι : Type*) :
    simplexProjectiond ι = Sum.elim (0 : ι → ℝ) 1 := by rfl
@[simp, grind =] lemma simplexProjectiond_inl (ι : Type*) (j : ι) :
    simplexProjectiond ι (Sum.inl j) = 0 := by rfl
@[simp, grind =] lemma simplexProjectiond_inr (ι : Type*) (j : ι) :
    simplexProjectiond ι (Sum.inr j) = 1 := by rfl

/-- Feasibility of the mixed QP formulation `P₁` equals `z ∈ stdSimplexSet ι ∧ ∀ i, z i ≤ 1`. -/
theorem isMixedQPFeasible_simplex_iff {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    IsMixedQPFeasible (simplexProjectionA ι) simplexProjectionb (simplexProjectionC ι)
        (simplexProjectiond ι) z ↔ z ∈ stdSimplexSet ι ∧ ∀ i, z i ≤ 1 := by
  classical
  rw [isMixedQPFeasible_iff, Optimization.isQPFeasible_iff, mem_stdSimplexSet_iff]
  have hinl (i) : (simplexProjectionC ι *ᵥ z) (Sum.inl i) = -z i := by simp [mulVec, dotProduct]
  have hinr (i) : (simplexProjectionC ι *ᵥ z) (Sum.inr i) = z i := by simp [mulVec, dotProduct]
  exact ⟨fun ⟨hA, hC⟩ ↦ ⟨⟨fun i ↦ by simpa [hinl] using hC (Sum.inl i),
      by simpa [mulVec, dotProduct] using congr_fun hA ()⟩,
      fun i ↦ by simpa [hinr] using hC (Sum.inr i)⟩,
    fun ⟨⟨h0, hsum⟩, h1⟩ ↦ ⟨funext fun _ ↦ by simpa [mulVec, dotProduct] using hsum,
      Sum.rec (fun k ↦ by simpa [hinl] using h0 k) (fun k ↦ by simpa [hinr] using h1 k)⟩⟩

/-- Mixed QP feasibility of `P₁` characterizes `stdSimplexSet ι` (`eqn:proj_simplex`). -/
theorem isMixedQPFeasible_simplex_iff_mem {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    IsMixedQPFeasible (simplexProjectionA ι) simplexProjectionb (simplexProjectionC ι)
        (simplexProjectiond ι) z ↔ z ∈ stdSimplexSet ι :=
  (isMixedQPFeasible_simplex_iff z).trans
    ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, le_one_of_mem_stdSimplexSet hz⟩⟩

/-- Exact squared-Euclidean objective identity for `P = 2 • 1` and `q = -2 • x`. -/
theorem qpObj_two_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x z : ι → ℝ) :
    Optimization.qpObj (2 • (1 : Matrix ι ι ℝ)) (-2 • x) z + x ⬝ᵥ x = ∑ i, (z i - x i) ^ 2 := by
  rw [Optimization.qpObj_def, two_smul ℕ (1 : Matrix ι ι ℝ), add_mulVec, one_mulVec]
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The scaled identity Hessian `2 • (1 : Matrix ι ι ℝ)` is positive definite. -/
theorem posDef_two_smul_one (ι : Type*) [DecidableEq ι] : (2 • (1 : Matrix ι ι ℝ)).PosDef :=
  two_smul ℕ (1 : Matrix ι ι ℝ) ▸ Matrix.PosDef.one.add Matrix.PosDef.one

/-- `mixedQPMinimizer` of `P₁` equals the unique Euclidean projection onto `stdSimplexSet ι`. -/
theorem simplexProjection_eq_mixedQPMinimizer {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ι → ℝ) :
    let z := mixedQPMinimizer (2 • (1 : Matrix ι ι ℝ)) (-2 • x) (simplexProjectionA ι)
      simplexProjectionb (simplexProjectionC ι) (simplexProjectiond ι)
    z ∈ stdSimplexSet ι ∧
      ∀ w ∈ stdSimplexSet ι, ∑ i, (z i - x i) ^ 2 ≤ ∑ i, (w i - x i) ^ 2 := by
  intro z
  have hopt := isMixedQPPrimalOpt_mixedQPMinimizer (posDef_two_smul_one ι) (-2 • x)
    ⟨_, (isMixedQPFeasible_simplex_iff_mem _).mpr
      ⟨Convexity.StdSimplex.single (Classical.arbitrary ι), rfl⟩⟩
  refine ⟨(isMixedQPFeasible_simplex_iff_mem _).mp hopt.feasible, fun w hw ↦ ?_⟩
  linarith [hopt.le_of_feasible ((isMixedQPFeasible_simplex_iff_mem w).mpr hw),
    qpObj_two_smul_one x z, qpObj_two_smul_one x w]

/-- Existence and uniqueness of the Euclidean projection onto `stdSimplexSet ι` (`P₁`). -/
theorem existsUnique_simplexProjection {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∃! z : ι → ℝ, z ∈ stdSimplexSet ι ∧
      ∀ w ∈ stdSimplexSet ι, ∑ i, (z i - x i) ^ 2 ≤ ∑ i, (w i - x i) ^ 2 := by
  classical
  refine ⟨_, simplexProjection_eq_mixedQPMinimizer x, fun y hy ↦
    eq_mixedQPMinimizer_of_isMixedQPPrimalOpt (posDef_two_smul_one ι) ?_⟩
  rw [isMixedQPPrimalOpt_iff, isMixedQPFeasible_simplex_iff_mem]
  exact ⟨hy.1, fun w hw ↦ by
    linarith [hy.2 w ((isMixedQPFeasible_simplex_iff_mem w).mp hw),
      qpObj_two_smul_one x y, qpObj_two_smul_one x w]⟩

/-- Unconditional active LICQ for the non-redundant simplex formulation (`C = -I`, `d = 0`). -/
theorem hasMixedQPActiveLICQ_nonredundantSimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℝ} (hz : z ∈ stdSimplexSet ι) :
    HasMixedQPActiveLICQ (simplexProjectionA ι) (-(1 : Matrix ι ι ℝ)) 0 z := by
  rw [hasMixedQPActiveLICQ_iff_forall_transpose_mulVec]; intro lam mu hzero hstat
  have hmu (i : ι) : mu i = lam () := by
    linarith [show lam () + -mu i = 0 from by
      simpa [transpose_neg, transpose_one, neg_mulVec, one_mulVec, mulVec, dotProduct,
        Fintype.sum_unique] using congr_fun hstat i]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, z i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact (zero_ne_one (α := ℝ)) (by simpa [h] using (mem_stdSimplexSet_iff.mp hz).2)
  have hlam0 : lam () = 0 := hmu i₀ ▸ hzero i₀ (by simp [neg_mulVec, one_mulVec, hi₀])
  exact ⟨funext fun _ ↦ hlam0, funext fun i ↦ (hmu i).trans hlam0⟩
end SimplexProjection

/-! ### 3. Bounded-Link Chain Projection `P₂` (`eqn:proj_chain`) -/
section ChainProjection

/-- Inequality matrix encoding `z_j - z_{j+1} ≤ 1` and `z_{j+1} - z_j ≤ 1` (`eqn:proj_chain`). -/
def chainConstraintMatrix (m d : ℕ) :
    Matrix ((Fin m × Fin d) ⊕ (Fin m × Fin d)) (Fin (m + 1) × Fin d) ℝ :=
  Matrix.of (Sum.elim (fun (j, k) (j', k') ↦ if k' = k then
      (if j' = j.castSucc then 1 else if j' = j.succ then -1 else 0) else 0)
    (fun (j, k) (j', k') ↦ if k' = k then
      (if j' = j.succ then 1 else if j' = j.castSucc then -1 else 0) else 0))
lemma chainConstraintMatrix_def (m d : ℕ) :
    chainConstraintMatrix m d = Matrix.of (Sum.elim (fun (j, k) (j', k') ↦ if k' = k then
        (if j' = j.castSucc then 1 else if j' = j.succ then -1 else 0) else 0)
      (fun (j, k) (j', k') ↦ if k' = k then
        (if j' = j.succ then 1 else if j' = j.castSucc then -1 else 0) else 0)) := by rfl
@[simp, grind =] lemma chainConstraintMatrix_inl (m d : ℕ) (j : Fin m) (k : Fin d)
    (j' : Fin (m + 1)) (k' : Fin d) : chainConstraintMatrix m d (Sum.inl (j, k)) (j', k') =
      if k' = k then (if j' = j.castSucc then 1 else if j' = j.succ then -1 else 0) else 0 := by
  rfl
@[simp, grind =] lemma chainConstraintMatrix_inr (m d : ℕ) (j : Fin m) (k : Fin d)
    (j' : Fin (m + 1)) (k' : Fin d) : chainConstraintMatrix m d (Sum.inr (j, k)) (j', k') =
      if k' = k then (if j' = j.succ then 1 else if j' = j.castSucc then -1 else 0) else 0 := by
  rfl
/-- Unit link-length right-hand side `1` for `chainConstraintMatrix m d`. -/
def chainConstraintRhs (m d : ℕ) : (Fin m × Fin d) ⊕ (Fin m × Fin d) → ℝ := fun _ ↦ 1
lemma chainConstraintRhs_def (m d : ℕ) : chainConstraintRhs m d = fun _ ↦ 1 := by rfl
@[simp, grind =] lemma chainConstraintRhs_apply (m d : ℕ)
    (r : (Fin m × Fin d) ⊕ (Fin m × Fin d)) : chainConstraintRhs m d r = 1 := by rfl

private lemma chain_pair_sum {m d : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) (k : Fin d)
    (z : Fin (m + 1) × Fin d → ℝ) :
    (∑ j' : Fin (m + 1), ∑ k' : Fin d, (if k' = k then
      (if j' = a then 1 else if j' = b then -1 else 0) else 0) * z (j', k')) =
      z (a, k) - z (b, k) := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, neg_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]]
  simp [hab.symm, sub_eq_add_neg]

/-- Mixed QP feasibility for `P₂` characterizes `|z (j.castSucc, k) - z (j.succ, k)| ≤ 1`. -/
theorem isMixedQPFeasible_chain_iff (m d : ℕ) (z : Fin (m + 1) × Fin d → ℝ) :
    IsMixedQPFeasible (0 : Matrix Empty (Fin (m + 1) × Fin d) ℝ) Empty.elim
        (chainConstraintMatrix m d) (chainConstraintRhs m d) z ↔
      ∀ (j : Fin m) (k : Fin d), |z (j.castSucc, k) - z (j.succ, k)| ≤ 1 := by
  rw [isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
  have hinl (j : Fin m) (k : Fin d) : (chainConstraintMatrix m d *ᵥ z) (Sum.inl (j, k)) =
      z (j.castSucc, k) - z (j.succ, k) := by
    simpa [mulVec, dotProduct, Fintype.sum_prod_type] using
      chain_pair_sum j.castSucc j.succ (Fin.castSucc_lt_succ (n := m) (i := j)).ne k z
  have hinr (j : Fin m) (k : Fin d) : (chainConstraintMatrix m d *ᵥ z) (Sum.inr (j, k)) =
      z (j.succ, k) - z (j.castSucc, k) := by
    simpa [mulVec, dotProduct, Fintype.sum_prod_type] using
      chain_pair_sum j.succ j.castSucc (Fin.castSucc_lt_succ (n := m) (i := j)).ne' k z
  have hr := chainConstraintRhs_apply m d
  refine ⟨fun ⟨_, h⟩ j k ↦ abs_le.mpr
    ⟨by linarith [h (Sum.inr (j, k)), hinr j k, hr (Sum.inr (j, k))],
     by linarith [h (Sum.inl (j, k)), hinl j k, hr (Sum.inl (j, k))]⟩,
    fun h ↦ ⟨funext fun e ↦ Empty.elim e, Sum.rec
      (fun ⟨j, k⟩ ↦ by linarith [(abs_le.mp (h j k)).2, hinl j k, hr (Sum.inl (j, k))])
      (fun ⟨j, k⟩ ↦ by linarith [(abs_le.mp (h j k)).1, hinr j k, hr (Sum.inr (j, k))])⟩⟩

/-- The quadratic Hessian `2 • 1` of the chain projection `P₂` is positive definite. -/
theorem chain_posDef (m d : ℕ) :
    (2 • (1 : Matrix (Fin (m + 1) × Fin d) (Fin (m + 1) × Fin d) ℝ)).PosDef :=
  posDef_two_smul_one (Fin (m + 1) × Fin d)

/-- `0` is always feasible for the bounded-link chain projection `P₂`. -/
theorem chain_feasible_zero (m d : ℕ) :
    IsMixedQPFeasible (0 : Matrix Empty (Fin (m + 1) × Fin d) ℝ) Empty.elim
      (chainConstraintMatrix m d) (chainConstraintRhs m d) 0 :=
  (isMixedQPFeasible_chain_iff m d 0).mpr fun _ _ ↦ by norm_num

/-- Existence and uniqueness of the bounded-link chain projection `P₂` (`eqn:proj_chain`). -/
theorem existsUnique_and_eq_mixedQPMinimizer_chain (m d : ℕ) (x : Fin (m + 1) × Fin d → ℝ) :
    let P := 2 • (1 : Matrix (Fin (m + 1) × Fin d) (Fin (m + 1) × Fin d) ℝ)
    let A : Matrix Empty (Fin (m + 1) × Fin d) ℝ := 0
    let zStar := mixedQPMinimizer P (-2 • x) A Empty.elim
      (chainConstraintMatrix m d) (chainConstraintRhs m d)
    (∃! z : Fin (m + 1) × Fin d → ℝ,
      (∀ (j : Fin m) (k : Fin d), |z (j.castSucc, k) - z (j.succ, k)| ≤ 1) ∧
      ∀ w : Fin (m + 1) × Fin d → ℝ,
        (∀ (j : Fin m) (k : Fin d), |w (j.castSucc, k) - w (j.succ, k)| ≤ 1) →
        ∑ j : Fin (m + 1), ∑ k : Fin d, (z (j, k) - x (j, k)) ^ 2 ≤
          ∑ j : Fin (m + 1), ∑ k : Fin d, (w (j, k) - x (j, k)) ^ 2) ∧
    (∀ (j : Fin m) (k : Fin d), |zStar (j.castSucc, k) - zStar (j.succ, k)| ≤ 1) ∧
    ∀ w : Fin (m + 1) × Fin d → ℝ,
      (∀ (j : Fin m) (k : Fin d), |w (j.castSucc, k) - w (j.succ, k)| ≤ 1) →
      ∑ j : Fin (m + 1), ∑ k : Fin d, (zStar (j, k) - x (j, k)) ^ 2 ≤
        ∑ j : Fin (m + 1), ∑ k : Fin d, (w (j, k) - x (j, k)) ^ 2 := by
  intro P A zStar
  have hequiv (y) : IsMixedQPPrimalOpt P (-2 • x) A Empty.elim (chainConstraintMatrix m d)
      (chainConstraintRhs m d) y ↔ (∀ (j : Fin m) (k : Fin d), |y (j.castSucc, k) -
        y (j.succ, k)| ≤ 1) ∧ ∀ w : Fin (m + 1) × Fin d → ℝ, (∀ (j : Fin m) (k : Fin d),
        |w (j.castSucc, k) - w (j.succ, k)| ≤ 1) → ∑ j : Fin (m + 1), ∑ k : Fin d,
          (y (j, k) - x (j, k)) ^ 2 ≤
            ∑ j : Fin (m + 1), ∑ k : Fin d, (w (j, k) - x (j, k)) ^ 2 := by
    rw [isMixedQPPrimalOpt_iff, isMixedQPFeasible_chain_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun w ↦
      imp_congr (isMixedQPFeasible_chain_iff m d w) ?_
    have hy := qpObj_two_smul_one x y; have hw := qpObj_two_smul_one x w
    simp only [Fintype.sum_prod_type] at hy hw; constructor <;> intro <;> linarith
  have hopt := (hequiv zStar).mp (isMixedQPPrimalOpt_mixedQPMinimizer (chain_posDef m d)
    (-2 • x) ⟨0, chain_feasible_zero m d⟩)
  exact ⟨⟨zStar, hopt, fun w hw ↦
    eq_mixedQPMinimizer_of_isMixedQPPrimalOpt (chain_posDef m d) ((hequiv w).mpr hw)⟩, hopt⟩
end ChainProjection

/-! ### 4. Bi-Level Geometry Optimization Formulation (`eqn:geo`) -/
section BiLevelGeometry

/-- Block-diagonal Hessian `blockDiagonal (fun _ : Fin 2 ↦ M)` on `Fin n × Fin 2 → ℝ`. -/
def biLevelHessian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ := Matrix.blockDiagonal (fun _ : Fin 2 ↦ M)
lemma biLevelHessian_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    biLevelHessian M = Matrix.blockDiagonal (fun _ : Fin 2 ↦ M) := by rfl
@[simp, grind =] lemma biLevelHessian_apply_same {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (c : Fin 2) : biLevelHessian M (i, c) (j, c) = M i j :=
  Matrix.blockDiagonal_apply_eq _ i j c
@[simp, grind =] lemma biLevelHessian_apply_ne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) {c₁ c₂ : Fin 2} (hc : c₁ ≠ c₂) : biLevelHessian M (i, c₁) (j, c₂) = 0 :=
  Matrix.blockDiagonal_apply_ne _ i j hc
/-- Boundary equality matrix `blockDiagonal (fun _ : Fin 2 ↦ B)` on planar coordinates. -/
def biLevelEqMatrix {n : ℕ} {ιB : Type*} (B : Matrix ιB (Fin n) ℝ) :
    Matrix (ιB × Fin 2) (Fin n × Fin 2) ℝ := Matrix.blockDiagonal (fun _ : Fin 2 ↦ B)
lemma biLevelEqMatrix_def {n : ℕ} {ιB : Type*} (B : Matrix ιB (Fin n) ℝ) :
    biLevelEqMatrix B = Matrix.blockDiagonal (fun _ : Fin 2 ↦ B) := by rfl
@[simp, grind =] lemma biLevelEqMatrix_apply_same {n : ℕ} {ιB : Type*} (B : Matrix ιB (Fin n) ℝ)
    (r : ιB) (j : Fin n) (c : Fin 2) : biLevelEqMatrix B (r, c) (j, c) = B r j :=
  Matrix.blockDiagonal_apply_eq _ r j c
@[simp, grind =] lemma biLevelEqMatrix_apply_ne {n : ℕ} {ιB : Type*} (B : Matrix ιB (Fin n) ℝ)
    (r : ιB) (j : Fin n) {c₁ c₂ : Fin 2} (hc : c₁ ≠ c₂) : biLevelEqMatrix B (r, c₁) (j, c₂) = 0 :=
  Matrix.blockDiagonal_apply_ne _ r j hc
/-- Cone inequality matrix `-(C * biLevelHessian M)` encoding `C * (M * v) ≥ 0` in `eqn:geo`. -/
def biLevelIneqMatrix {n : ℕ} {ιC : Type*} (C : Matrix ιC (Fin n × Fin 2) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix ιC (Fin n × Fin 2) ℝ := -(C * biLevelHessian M)
lemma biLevelIneqMatrix_def {n : ℕ} {ιC : Type*} (C : Matrix ιC (Fin n × Fin 2) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : biLevelIneqMatrix C M = -(C * biLevelHessian M) := by rfl
/-- Tikhonov-regularized Laplacian `M + ε I` (`sections/appendix.tex:543`). -/
def biLevelRegMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := M + eps • (1 : Matrix (Fin n) (Fin n) ℝ)
lemma biLevelRegMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) :
    biLevelRegMatrix M eps = M + eps • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl
@[simp, grind =] lemma biLevelRegMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ)
    (i j : Fin n) : biLevelRegMatrix M eps i j = M i j + if i = j then eps else 0 := by
  simp [biLevelRegMatrix_def, Matrix.one_apply]

private lemma blockDiag2_mulVec {ιR ιC : Type*} [Fintype ιC] (B : Matrix ιR ιC ℝ)
    (v : ιC × Fin 2 → ℝ) (r : ιR) (c : Fin 2) :
    (Matrix.blockDiagonal (fun _ : Fin 2 ↦ B) *ᵥ v) (r, c) = (B *ᵥ (fun j ↦ v (j, c))) r := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  fin_cases c <;> simp [Matrix.blockDiagonal_apply]

private lemma biLevelHessian_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n × Fin 2 → ℝ) : v ⬝ᵥ (biLevelHessian M *ᵥ v) =
      ∑ c : Fin 2, (fun i ↦ v (i, c)) ⬝ᵥ (M *ᵥ (fun i ↦ v (i, c))) := by
  simp [dotProduct, Fintype.sum_prod_type_right, biLevelHessian_def, blockDiag2_mulVec]

/-- Exact trace objective identity `qpObj (2 • biLevelHessian M) 0 v = tr(Vᵀ * M * V)`. -/
theorem qpObj_two_smul_biLevelHessian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n × Fin 2 → ℝ) : Optimization.qpObj (2 • biLevelHessian M) 0 v =
      ((Matrix.of fun i c ↦ v (i, c))ᵀ * M * Matrix.of fun i c ↦ v (i, c)).trace := by
  rw [Optimization.qpObj_zero_grad, two_smul, add_mulVec, dotProduct_add,
    show (1 / 2 : ℝ) * (v ⬝ᵥ (biLevelHessian M *ᵥ v) + v ⬝ᵥ (biLevelHessian M *ᵥ v)) =
      v ⬝ᵥ (biLevelHessian M *ᵥ v) by ring, biLevelHessian_quad]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Lower-level feasibility equivalence for `eqn:geo`. -/
theorem isMixedQPFeasible_biLevel_iff {n : ℕ} {ιB ιC : Type*} (B : Matrix ιB (Fin n) ℝ)
    (u : ιB × Fin 2 → ℝ) (C : Matrix ιC (Fin n × Fin 2) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n × Fin 2 → ℝ) :
    IsMixedQPFeasible (biLevelEqMatrix B) u (biLevelIneqMatrix C M) 0 v ↔
      (∀ c : Fin 2, B *ᵥ (fun i ↦ v (i, c)) = fun i ↦ u (i, c)) ∧
      ∀ j : ιC, 0 ≤ (C *ᵥ (biLevelHessian M *ᵥ v)) j := by
  simp only [isMixedQPFeasible_iff, Optimization.isQPFeasible_iff, Pi.zero_apply,
    biLevelIneqMatrix_def, neg_mulVec, mulVec_mulVec, Pi.neg_apply, neg_nonpos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun c ↦ funext fun r ↦ (blockDiag2_mulVec B v r c).symm.trans
      (congr_fun h1 (r, c)), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨funext fun (r, c) ↦
      (blockDiag2_mulVec B v r c).trans (congr_fun (h1 c) r), h2⟩⟩

/-- `biLevelHessian M` is positive definite whenever `M` is positive definite. -/
theorem posDef_biLevelHessian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (biLevelHessian M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.isHermitian_blockDiagonal_iff).2 fun _ ↦ hM.isHermitian) fun v hv ↦ ?_
  rw [star_trivial, biLevelHessian_quad]; obtain ⟨⟨i₀, c₀⟩, hic₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun c _ ↦ by simpa using hM.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨c₀, Finset.mem_univ c₀,
      by simpa using hM.dotProduct_mulVec_pos (fun h0 ↦ hic₀ (congr_fun h0 i₀))⟩

/-- Tikhonov regularization `M + eps • 1` is positive definite (`sections/appendix.tex:543`). -/
theorem posDef_biLevelRegMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {eps : ℝ} (heps : 0 < eps) : (biLevelRegMatrix M eps).PosDef :=
  Matrix.PosDef.posSemidef_add hM (Matrix.PosDef.one.smul heps)

/-- `2 • biLevelHessian (biLevelRegMatrix M eps)` is `PosDef` for `M.PosSemidef`, `0 < eps`. -/
theorem posDef_two_smul_biLevelRegHessian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {eps : ℝ} (heps : 0 < eps) :
    (2 • biLevelHessian (biLevelRegMatrix M eps)).PosDef :=
  have h := posDef_biLevelHessian (posDef_biLevelRegMatrix hM heps)
  two_smul ℕ (biLevelHessian (biLevelRegMatrix M eps)) ▸ h.add h

/-- Upper-level bi-level loss `‖μ‖₂² = ∑ j, (μ j)²` from `eqn:geo`. -/
def biLevelDualLoss {ιIneq : Type*} [Fintype ιIneq] (mu : ιIneq → ℝ) : ℝ := ∑ j, (mu j) ^ 2
lemma biLevelDualLoss_def {ιIneq : Type*} [Fintype ιIneq] (mu : ιIneq → ℝ) :
    biLevelDualLoss mu = ∑ j, (mu j) ^ 2 := by rfl
@[simp, grind =] theorem biLevelDualLoss_eq_zero_iff {ιIneq : Type*} [Fintype ιIneq]
    (mu : ιIneq → ℝ) : biLevelDualLoss mu = 0 ↔ mu = 0 := by
  rw [biLevelDualLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (mu j)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

/-- When a nondegenerate KKT point of `eqn:geo` achieves `biLevelDualLoss mu = 0`, all cone
multipliers vanish, all cone constraints hold strictly, and `(v, lam)` solves the harmonic
equality KKT system (`experiments.tex:167`). -/
theorem biLevel_harmonic_of_dualLoss_eq_zero {n : ℕ} {ιB ιC : Type*} [Fintype ιB] [Fintype ιC]
    {M : Matrix (Fin n) (Fin n) ℝ} (B : Matrix ιB (Fin n) ℝ) (u : ιB × Fin 2 → ℝ)
    (C : Matrix ιC (Fin n × Fin 2) ℝ) {v : Fin n × Fin 2 → ℝ} {lam : ιB × Fin 2 → ℝ}
    {mu : ιC → ℝ}
    (hnd : IsNondegenerateMixedQPKKT (2 • biLevelHessian M) 0 (biLevelEqMatrix B) u
      (biLevelIneqMatrix C M) 0 v lam mu) (hloss : biLevelDualLoss mu = 0) :
    mu = 0 ∧ (∀ j : ιC, 0 < (C *ᵥ (biLevelHessian M *ᵥ v)) j) ∧
      (2 • biLevelHessian M) *ᵥ v + (biLevelEqMatrix B)ᵀ *ᵥ lam = 0 ∧
      biLevelEqMatrix B *ᵥ v = u := by
  have hmu0 : mu = 0 := (biLevelDualLoss_eq_zero_iff mu).mp hloss
  have hstat := hnd.isMixedQPKKT.stationarity; rw [hmu0, mulVec_zero, add_zero, add_zero] at hstat
  refine ⟨hmu0, fun j ↦ ?_, hstat, hnd.isMixedQPKKT.feasible.eq_feasible⟩
  have hj : j ∉ mixedQPActiveSet (biLevelIneqMatrix C M) 0 v := fun hmem ↦ lt_irrefl 0 (by
    simpa [hmu0] using hasMixedQPStrictComplementarity_iff.mp hnd.hasStrictComplementarity j hmem)
  simpa [biLevelIneqMatrix_def, neg_mulVec, mulVec_mulVec] using
    lt_of_isMixedQPFeasible_of_notMem_active hnd.isMixedQPKKT.feasible hj
end BiLevelGeometry

/-! ### 5. Source Discrepancy Counterexamples and Weakly-Active Non-Differentiability -/
section ErrataAndWeaklyActive

private lemma posDef_singleton_one : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosDef :=
  (show (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 1 by
    ext i j; fin_cases i; fin_cases j; simp) ▸ Matrix.PosDef.one

private lemma erratum1_kkt {mu : Fin 2 → ℝ} (h0 : 0 ≤ mu 0) (h1 : 0 ≤ mu 1)
    (hsum : mu 0 + mu 1 = 1) : IsMixedQPKKT !![(1 : ℝ)] ![-1]
      (0 : Matrix Empty (Fin 1) ℝ) Empty.elim !![(1 : ℝ); 1] ![0, 0] ![0] Empty.elim mu := by
  rw [isMixedQPKKT_iff, isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
  refine ⟨⟨funext fun e ↦ Empty.elim e, fun j ↦ by fin_cases j <;> simp [mulVec, dotProduct]⟩,
    fun j ↦ by fin_cases j <;> assumption, fun j ↦ by fin_cases j <;> simp [mulVec, dotProduct],
    by ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]; linarith⟩

/-- **Erratum 1 (`sections/preliminaries.tex:41`)**: strict convexity (`P.PosDef`), feasibility,
and strict complementarity do NOT guarantee uniqueness of dual multipliers without LICQ. -/
theorem erratum_preliminaries_nonunique_multipliers :
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![1]; let q : Fin 1 → ℝ := ![-1]
    let A : Matrix Empty (Fin 1) ℝ := 0; let b : Empty → ℝ := Empty.elim
    let C : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]; let d : Fin 2 → ℝ := ![0, 0]
    let z : Fin 1 → ℝ := ![0]; let mu₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let mu₂ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    P.PosDef ∧ IsMixedQPKKT P q A b C d z Empty.elim mu₁ ∧
      IsMixedQPKKT P q A b C d z Empty.elim mu₂ ∧
      HasMixedQPStrictComplementarity C d z mu₁ ∧
      HasMixedQPStrictComplementarity C d z mu₂ ∧
      mu₁ ≠ mu₂ ∧ ¬ HasMixedQPActiveLICQ A C d z := by
  intro P q A b C d z mu₁ mu₂
  have hk₁ := erratum1_kkt (mu := mu₁) (by norm_num [mu₁]) (by norm_num [mu₁]) (by norm_num [mu₁])
  have hk₂ := erratum1_kkt (mu := mu₂) (by norm_num [mu₂]) (by norm_num [mu₂]) (by norm_num [mu₂])
  have hne : mu₁ ≠ mu₂ := fun h ↦ by have h0 := congr_fun h 0; norm_num [mu₁, mu₂] at h0
  exact ⟨posDef_singleton_one, hk₁, hk₂,
    hasMixedQPStrictComplementarity_iff.mpr fun j _ ↦ by fin_cases j <;> norm_num [mu₁],
    hasMixedQPStrictComplementarity_iff.mpr fun j _ ↦ by fin_cases j <;> norm_num [mu₂],
    hne, fun hlicq ↦ hne (hk₁.unique_multipliers_of_hasMixedQPActiveLICQ hk₂ hlicq).2⟩

/-- Sharp repair for Erratum 1 (`sections/preliminaries.tex:41`): adding `HasMixedQPActiveLICQ`
restores uniqueness of `(lam, mu)`. -/
theorem erratum_preliminaries_sharp_repair {ι ιEq ιIneq : Type*}
    [Fintype ι] [Fintype ιEq] [Fintype ιIneq] {P : Matrix ι ι ℝ} {q : ι → ℝ}
    {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ}
    {lam₁ lam₂ : ιEq → ℝ} {mu₁ mu₂ : ιIneq → ℝ} (hkkt₁ : IsMixedQPKKT P q A b C d z lam₁ mu₁)
    (hkkt₂ : IsMixedQPKKT P q A b C d z lam₂ mu₂) (hlicq : HasMixedQPActiveLICQ A C d z) :
    lam₁ = lam₂ ∧ mu₁ = mu₂ := hkkt₁.unique_multipliers_of_hasMixedQPActiveLICQ hkkt₂ hlicq

/-- **Erratum 2 (`sections/appendix.tex:204`)**: both `(n = 1, p = 0, |J| = 1)` and
`(n = 2, p = 1, |J| = 1)` yield invertible `reducedKKTMatrix P A C J` with `p + |J| = n`. -/
theorem erratum_appendix_reducedKKT_isUnit_card_eq :
    (let P₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]; let A₁ : Matrix Empty (Fin 1) ℝ := 0
     let C₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]; let J₁ : Finset (Fin 1) := Finset.univ
     Fintype.card Empty + J₁.card = Fintype.card (Fin 1) ∧
       ¬ (Fintype.card Empty + J₁.card < Fintype.card (Fin 1)) ∧
       IsUnit (reducedKKTMatrix P₁ A₁ C₁ J₁)) ∧
    (let P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
     let A₂ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
     let C₂ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]; let J₂ : Finset (Fin 1) := Finset.univ
     Fintype.card (Fin 1) + J₂.card = Fintype.card (Fin 2) ∧
       ¬ (Fintype.card (Fin 1) + J₂.card < Fintype.card (Fin 2)) ∧
       IsUnit (reducedKKTMatrix P₂ A₂ C₂ J₂)) := by
  refine ⟨?_, ?_⟩
  · intro P₁ A₁ C₁ J₁
    refine ⟨by simp [J₁], by simp [J₁], isUnit_reducedKKTMatrix posDef_singleton_one A₁ C₁ J₁ ?_⟩
    rw [hasMixedQPSubsetLICQ_iff_forall_transpose_mulVec]; intro lam muJ hstat
    exact ⟨funext fun e ↦ Empty.elim e, funext fun ⟨j, _⟩ ↦ by
      fin_cases j; simpa [A₁, C₁, J₁, mulVec, dotProduct] using congr_fun hstat 0⟩
  · intro P₂ A₂ C₂ J₂
    refine ⟨by simp [J₂], by simp [J₂],
      isUnit_reducedKKTMatrix coupledWitnessP_posDef A₂ C₂ J₂ ?_⟩
    rw [hasMixedQPSubsetLICQ_iff_forall_transpose_mulVec]; intro lam muJ hstat
    have h1 : lam 0 = 0 := by simpa [A₂, C₂, J₂, mulVec, dotProduct] using congr_fun hstat 1
    have h0 : lam 0 + muJ ⟨0, Finset.mem_univ 0⟩ = 0 := by
      simpa [A₂, C₂, J₂, mulVec, dotProduct] using congr_fun hstat 0
    exact ⟨funext fun i ↦ by fin_cases i; exact h1, funext fun j ↦ by
      rw [Subsingleton.elim j ⟨0, Finset.mem_univ 0⟩]
      change muJ ⟨0, Finset.mem_univ 0⟩ = 0; linarith⟩

/-- Sharp repair for Erratum 2 (`sections/appendix.tex:204`): invertibility of `K_J` forces
`Fintype.card ιEq + J.card ≤ Fintype.card ι`. -/
theorem erratum_appendix_sharp_repair {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq]
    [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq] (P : Matrix ι ι ℝ)
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq)
    (hu : IsUnit (reducedKKTMatrix P A C J)) : Fintype.card ιEq + J.card ≤ Fintype.card ι :=
  card_add_card_le_of_isUnit_reducedKKTMatrix P A C J hu

/-- Closed-form minimizer `min θ 0` for `min (1/2) z² - θ z` subject to `z ≤ 0`. -/
theorem weaklyActive_mixedQPMinimizer_eq (θ : ℝ) :
    mixedQPMinimizer !![(1 : ℝ)] ![-θ] (Empty.elim : Matrix Empty (Fin 1) ℝ) Empty.elim
      !![(1 : ℝ)] ![0] 0 = min θ 0 := by
  have hkkt : IsMixedQPKKT !![(1 : ℝ)] ![-θ] (0 : Matrix Empty (Fin 1) ℝ) Empty.elim
      !![(1 : ℝ)] ![0] ![min θ 0] Empty.elim ![max θ 0] := by
    rw [isMixedQPKKT_iff, isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
    refine ⟨⟨funext fun e ↦ Empty.elim e, fun j ↦ by fin_cases j; simp [mulVec, dotProduct]⟩,
      fun j ↦ by fin_cases j; simp, fun j ↦ by
        fin_cases j; simp only [mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_fin_one, sub_zero]
        rcases le_total θ 0 with hθ | hθ <;> simp [hθ], by
        ext i; fin_cases i
        simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
          Matrix.cons_val_fin_one, one_mul, Fintype.sum_empty, add_zero]
        linarith [min_add_max θ 0]⟩
  rw [show (Empty.elim : Matrix Empty (Fin 1) ℝ) = 0 from funext fun e ↦ Empty.elim e]
  exact (congr_fun (eq_mixedQPMinimizer_of_isMixedQPKKT posDef_singleton_one hkkt) 0).symm

/-- At `θ = 0`, the `Fin 1` problem satisfies `IsMixedQPKKT` and `HasMixedQPActiveLICQ` while
failing `HasMixedQPStrictComplementarity` (`μ₀ = 0`). -/
theorem weaklyActive_isMixedQPKKT_zero :
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let A : Matrix Empty (Fin 1) ℝ := 0; let C : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    IsMixedQPKKT P ![-(0 : ℝ)] A Empty.elim C ![0] ![0] Empty.elim ![0] ∧
      HasMixedQPActiveLICQ A C ![0] ![0] ∧
      ¬ HasMixedQPStrictComplementarity C ![0] ![0] ![0] := by
  intro P A C
  refine ⟨?_, ?_, fun hsc ↦ lt_irrefl (0 : ℝ)
    (hasMixedQPStrictComplementarity_iff.mp hsc 0 (by simp [C, mulVec, dotProduct]))⟩
  · rw [isMixedQPKKT_iff, isMixedQPFeasible_iff, Optimization.isQPFeasible_iff]
    refine ⟨⟨funext fun e ↦ Empty.elim e, fun j ↦ by fin_cases j; simp [C, mulVec, dotProduct]⟩,
      fun _ ↦ by simp, fun j ↦ by fin_cases j; simp,
      by ext i; fin_cases i; simp [P, A, C]⟩
  · rw [hasMixedQPActiveLICQ_iff_forall_transpose_mulVec]; intro lam mu _ hstat
    exact ⟨funext fun e ↦ Empty.elim e, funext fun j ↦ by
      fin_cases j; simpa [C, mulVec, dotProduct] using congr_fun hstat 0⟩

/-- **Sharpness of strict complementarity (`sections/preliminaries.tex:69`)**: in the presence of
the weakly active constraint at `θ = 0`, `θ ↦ mixedQPMinimizer ... 0 = min θ 0` is not
differentiable at `θ = 0`. -/
theorem not_differentiableAt_weaklyActive_mixedQPMinimizer :
    ¬ DifferentiableAt ℝ (fun θ : ℝ ↦ mixedQPMinimizer !![(1 : ℝ)] ![-θ]
      (Empty.elim : Matrix Empty (Fin 1) ℝ) Empty.elim !![(1 : ℝ)] ![0] 0) 0 := by
  simp only [weaklyActive_mixedQPMinimizer_eq]; intro hd
  have h0 : HasDerivWithinAt (fun θ : ℝ ↦ min θ 0) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) (0 : ℝ)).congr (fun θ hθ ↦ min_eq_right hθ) (by simp)
  have h1 : HasDerivWithinAt (fun θ : ℝ ↦ min θ 0) 1 (Set.Iic 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).congr (fun θ hθ ↦ min_eq_left hθ) (by simp)
  have hc := congrArg (· (1 : ℝ))
    (((uniqueDiffWithinAt_Ici (0 : ℝ)).eq h0.hasFDerivWithinAt
      hd.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt).trans
    ((uniqueDiffWithinAt_Iic (0 : ℝ)).eq h1.hasFDerivWithinAt
      hd.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt).symm)
  simp at hc

/-- At `θ = 0`, the weakly active constraint makes `fullKKTMatrix` singular
(`sections/preliminaries.tex:69`). -/
theorem not_isUnit_fullKKTMatrix_weaklyActive :
    ¬ IsUnit (fullKKTMatrix !![(1 : ℝ)] (0 : Matrix Empty (Fin 1) ℝ) !![(1 : ℝ)] ![0]
      ![0] ![0]) := by
  have ⟨hkkt, hlicq, hsc⟩ := weaklyActive_isMixedQPKKT_zero
  rw [isUnit_fullKKTMatrix_iff_strictComplementarity posDef_singleton_one hkkt hlicq]
  exact hsc

end ErrataAndWeaklyActive

end Papers.arxiv_2410_06324
