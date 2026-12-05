module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07496.Defs
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.VariationalAnalysis.OrderStatisticSubdiff
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Motivating Applications and Proximal Operators for `arXiv:2411.07496`

Top-`k` magnitude `ℓ₁` norm (`‖x‖_{[k]}`), motivating structured fractional programs (Sparse Fisher
Discriminant Analysis, Robust Sharpe Ratio Maximization, and Robust Sparse Recovery), and Appendix G
proximal operators in Ganzhao Yuan, *ADMM for Structured Fractional Minimization*
(`arXiv:2411.07496`, `main.tex:177-182, 796, 1113-1130, 2045-2104`).
-/

public section
noncomputable section
namespace Papers.arxiv_2411_07496
open Filter Set Topology Matrix
open scoped InnerProductSpace

private lemma sum_abs_le_sqrt_mul_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, |x i| ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  have h : Real.sqrt (∑ i : ι, x i ^ 2) = ‖x‖ := by
    rw [EuclideanSpace.norm_eq]; exact congrArg Real.sqrt
      (Finset.sum_congr rfl fun i _ ↦ (sq_abs (x i)).symm.trans (by simp [Real.norm_eq_abs]))
  rw [← h]; simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ (1 : ℝ)) (|x ·|)

/-- Top-`k` magnitude `ℓ₁` norm `‖x‖_{[k]}` on `EuclideanSpace ℝ (Fin n)` (`main.tex:181, 796`). -/
def topKL1Norm {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun S : Finset (Fin n) ↦ ∑ i ∈ S, |x i|) '' {S : Finset (Fin n) | S.card ≤ k})
theorem topKL1Norm_def {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : topKL1Norm k x =
    sSup ((fun S : Finset (Fin n) ↦ ∑ i ∈ S, |x i|) '' {S : Finset (Fin n) | S.card ≤ k}) := by rfl

theorem sum_abs_le_topKL1Norm {n : ℕ} {k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) : ∑ i ∈ S, |x i| ≤ topKL1Norm k x :=
  le_csSup (((Set.toFinite _).image _).bddAbove) ⟨S, hS, rfl⟩

theorem topKL1Norm_le_iff {n : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    topKL1Norm k x ≤ c ↔ ∀ S : Finset (Fin n), S.card ≤ k → ∑ i ∈ S, |x i| ≤ c := by
  rw [topKL1Norm_def, csSup_le_iff (((Set.toFinite _).image _).bddAbove) ⟨0, ∅, by simp, by simp⟩]
  exact ⟨fun h S hS ↦ h _ ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, hEq⟩ ↦ hEq ▸ h S hS⟩

theorem topKL1Norm_nonneg {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ topKL1Norm k x := by
  simpa using sum_abs_le_topKL1Norm (S := (∅ : Finset (Fin n))) (Nat.zero_le k) x

@[simp] theorem topKL1Norm_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : topKL1Norm 0 x = 0 :=
  le_antisymm (topKL1Norm_le_iff.2 fun S hS ↦ by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)])
    (topKL1Norm_nonneg 0 x)

/-- When `n ≤ k`, `topKL1Norm k` coincides with the full `ℓ₁` norm `∑ i, |x i|`. -/
theorem topKL1Norm_eq_sum_abs_of_le {n : ℕ} {k : ℕ} (hk : n ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    topKL1Norm k x = ∑ i : Fin n, |x i| :=
  le_antisymm (topKL1Norm_le_iff.2 fun _ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
    (sum_abs_le_topKL1Norm (S := Finset.univ) (by simpa using hk) x)

/-- Convexity of `topKL1Norm k` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_topKL1Norm {n : ℕ} (k : ℕ) : ConvexOn ℝ Set.univ (topKL1Norm (n := n) k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ topKL1Norm_le_iff.2 fun S hS ↦ ?_⟩
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (sum_abs_le_topKL1Norm hS x) ha)
    (mul_le_mul_of_nonneg_left (sum_abs_le_topKL1Norm hS y) hb))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- `0`-weak convexity of `topKL1Norm k` (`main.tex:1130`). -/
theorem isWeaklyConvex_zero_topKL1Norm {n : ℕ} (k : ℕ) :
    NonsmoothOptimization.IsWeaklyConvex 0 (topKL1Norm (n := n) k) :=
  (convexOn_topKL1Norm k).isWeaklyConvexOn le_rfl

/-- `√n`-Lipschitz continuity of `topKL1Norm k`. -/
theorem abs_topKL1Norm_sub_le {n : ℕ} (k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    |topKL1Norm k x - topKL1Norm k y| ≤ Real.sqrt n * ‖x - y‖ := by
  have hsub (u v : EuclideanSpace ℝ (Fin n)) :
      topKL1Norm k u - topKL1Norm k v ≤ Real.sqrt n * ‖u - v‖ := by
    refine sub_le_iff_le_add.2 (topKL1Norm_le_iff.2 fun S hS ↦ ?_)
    have h1 : ∑ i ∈ S, |u i| ≤ ∑ i ∈ S, |v i| + ∑ i ∈ S, |(u - v) i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by simpa [PiLp.sub_apply] using abs_add_le (v i) (u i - v i)
    have h2 : ∑ i ∈ S, |(u - v) i| ≤ Real.sqrt n * ‖u - v‖ :=
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg ((u - v) i)).trans
        (by simpa only [Fintype.card_fin] using sum_abs_le_sqrt_mul_norm (u - v))
    linarith [sum_abs_le_topKL1Norm hS v]
  have hyx := hsub y x; rw [norm_sub_rev] at hyx; exact abs_le.2 ⟨by linarith, hsub x y⟩

/-- Equivalence of `topKL1Norm k x` with summing over a `k`-element subset of largest magnitudes. -/
theorem exists_card_subset_topKL1Norm_eq {n : ℕ} {k : ℕ} (hk : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : ∃ S : Finset (Fin n), S.card = k ∧
      topKL1Norm k x = ∑ i ∈ S, |x i| ∧ ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i| := by
  let a : Fin n → ℝ := (|x ·|); let σ : Equiv.Perm (Fin n) := Tuple.sortDesc a
  let S : Finset (Fin n) := (Finset.univ.filter fun r : Fin n ↦ r.val < k).map σ.toEmbedding
  have hScard : S.card = k := by
    simpa [S] using (Finset.card_bij (fun r hr ↦ (⟨r.val, (Finset.mem_filter.1 hr).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun r _ ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hk⟩, by simp, rfl⟩) :
        (Finset.univ.filter fun r : Fin n ↦ r.val < k).card = (Finset.univ : Finset (Fin k)).card)
  have hsumS : ∑ i ∈ S, |x i| = TauCeti.prefixSum k (TauCeti.decSort a) := by
    rw [Finset.sum_map, TauCeti.prefixSum_def]; exact Finset.sum_congr rfl fun r _ ↦ by
      change a (σ r) = TauCeti.decSort a r; rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
  refine ⟨S, hScard, le_antisymm (topKL1Norm_le_iff.2 fun T hT ↦ (TauCeti.sum_le_prefixSum_decSort
      a T).trans (le_trans (by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega)
      (fun r _ _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _)) hsumS.symm.le))
    (sum_abs_le_topKL1Norm hScard.le x), fun i hi j hj ↦ ?_⟩
  rcases Finset.mem_map.1 hi with ⟨r₁, hr₁, rfl⟩
  have hr₂ : ¬ (σ.symm j).val < k := fun hlt ↦
    hj (Finset.mem_map.2 ⟨σ.symm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, by simp⟩)
  have hant := TauCeti.decSort_antitone a
    (Fin.le_def.2 (by have := (Finset.mem_filter.1 hr₁).2; omega : r₁.val ≤ (σ.symm j).val))
  rw [TauCeti.decSort_eq_comp_sortDesc] at hant; simpa [a, σ] using hant

private lemma convexOn_norm_lin {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖L x‖) := (convexOn_norm convex_univ).comp_linearMap L

private lemma convexOn_norm_sq_lin {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖L x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    ((convexOn_norm_lin L).2 (x := x) trivial (y := y) trivial ha hb hab) 2
  have hid : a * ‖L x‖ ^ 2 + b * ‖L y‖ ^ 2 - (a * ‖L x‖ + b * ‖L y‖) ^ 2 =
      a * b * (‖L x‖ - ‖L y‖) ^ 2 := by rw [show a = 1 - b by linarith]; ring
  simpa [smul_eq_mul] using hsq.trans (show (a * ‖L x‖ + b * ‖L y‖) ^ 2 ≤ _ by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖L x‖ - ‖L y‖))])

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Conversion of `EuclideanSpace ℝ (Fin n × Fin r)` to `Matrix (Fin n) (Fin r) ℝ`. -/
def toMatrix {n r : ℕ} (X : EuclideanSpace ℝ (Fin n × Fin r)) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ X (i, j)
theorem toMatrix_def {n r : ℕ} (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    toMatrix X = Matrix.of fun i j ↦ X (i, j) := by rfl
@[simp] theorem toMatrix_apply {n r : ℕ} (X : EuclideanSpace ℝ (Fin n × Fin r))
    (i : Fin n) (j : Fin r) : toMatrix X i j = X (i, j) := by rfl

/-- Conversion of `Matrix (Fin n) (Fin r) ℝ` to `EuclideanSpace ℝ (Fin n × Fin r)`. -/
def ofMatrix {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) : EuclideanSpace ℝ (Fin n × Fin r) :=
  WithLp.toLp 2 fun p : Fin n × Fin r ↦ M p.1 p.2
theorem ofMatrix_def {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    ofMatrix M = WithLp.toLp 2 fun p : Fin n × Fin r ↦ M p.1 p.2 := by rfl
@[simp] theorem ofMatrix_apply {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (p : Fin n × Fin r) :
    ofMatrix M p = M p.1 p.2 := by rfl
@[simp] theorem toMatrix_ofMatrix {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    toMatrix (ofMatrix M) = M := by ext i j; rfl
@[simp] theorem ofMatrix_toMatrix {n r : ℕ} (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    ofMatrix (toMatrix X) = X := by ext ⟨i, j⟩; rfl

theorem inner_toMatrix_eq_trace {n r : ℕ} (X Y : EuclideanSpace ℝ (Fin n × Fin r)) :
    ⟪X, Y⟫_ℝ = ((toMatrix X)ᵀ * toMatrix Y).trace := by
  rw [PiLp.inner_apply, Matrix.trace]; simp only [RCLike.inner_apply, conj_trivial,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, toMatrix_apply,
    Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem norm_sq_eq_trace_transpose_mul {n r : ℕ} (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    ‖X‖ ^ 2 = ((toMatrix X)ᵀ * toMatrix X).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_toMatrix_eq_trace]

/-- Stiefel manifold `Ω = {X ∈ ℝ^{n × r} | Xᵀ X = I_r}` (`main.tex:177, 2059`). -/
def stiefelSet (n r : ℕ) : Set (EuclideanSpace ℝ (Fin n × Fin r)) :=
  {X | (toMatrix X)ᵀ * toMatrix X = 1}
theorem stiefelSet_def (n r : ℕ) : stiefelSet n r = {X | (toMatrix X)ᵀ * toMatrix X = 1} := by rfl
@[simp] theorem mem_stiefelSet_iff {n r : ℕ} {X : EuclideanSpace ℝ (Fin n × Fin r)} :
    X ∈ stiefelSet n r ↔ (toMatrix X)ᵀ * toMatrix X = 1 := by rfl

/-- Compactness of `stiefelSet n r` (closed and contained in the closed ball of radius `√r`). -/
theorem isCompact_stiefelSet (n r : ℕ) : IsCompact (stiefelSet n r) := by
  have hclosed : IsClosed (stiefelSet n r) := by
    rw [show stiefelSet n r = ⋂ (i : Fin r) (j : Fin r), {X : EuclideanSpace ℝ (Fin n × Fin r) |
        ∑ k : Fin n, X (k, i) * X (k, j) = (1 : Matrix (Fin r) (Fin r) ℝ) i j} by
      ext X; simp [stiefelSet_def, ← Matrix.ext_iff, Matrix.mul_apply]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finset_sum_real Finset.univ fun k _ ↦
        (PiLp.continuous_apply 2 _ (k, i)).mul (PiLp.continuous_apply 2 _ (k, j))) continuous_const
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n × Fin r))
    (Real.sqrt r)).of_isClosed_subset hclosed fun X hX ↦ ?_
  have hsq : ‖X‖ ^ 2 = (r : ℝ) := by
    rw [norm_sq_eq_trace_transpose_mul, mem_stiefelSet_iff.1 hX]; simp [Matrix.trace_one]
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg X), hsq]

/-- Sparse FDA denominator `d(X) = tr(Xᵀ ((μ₁ - μ₂)(μ₁ - μ₂)ᵀ) X)`. -/
def sparseFDADenom {n r : ℕ} (μ₁ μ₂ : Fin n → ℝ) (X : EuclideanSpace ℝ (Fin n × Fin r)) : ℝ :=
  ((toMatrix X)ᵀ * Matrix.vecMulVec (μ₁ - μ₂) (μ₁ - μ₂) * toMatrix X).trace
theorem sparseFDADenom_def {n r : ℕ} (μ₁ μ₂ : Fin n → ℝ) (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    sparseFDADenom μ₁ μ₂ X =
      ((toMatrix X)ᵀ * Matrix.vecMulVec (μ₁ - μ₂) (μ₁ - μ₂) * toMatrix X).trace := by rfl

private def fdaColLin {n r : ℕ} (v : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n × Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun X := WithLp.toLp 2 ((toMatrix X)ᵀ *ᵥ v)
  map_add' X Y := by ext j; simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_mul]
  map_smul' c X := by ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma sparseFDADenom_eq_norm_sq_lin {n r : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    sparseFDADenom μ₁ μ₂ X = ‖fdaColLin (r := r) (μ₁ - μ₂) X‖ ^ 2 := by
  rw [sparseFDADenom_def, EuclideanSpace.norm_sq_eq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    toMatrix_apply, fdaColLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem sparseFDADenom_eq_norm_sq {n r : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (X : EuclideanSpace ℝ (Fin n × Fin r)) :
    sparseFDADenom μ₁ μ₂ X = ‖WithLp.toLp 2 ((toMatrix X)ᵀ *ᵥ (μ₁ - μ₂))‖ ^ 2 :=
  sparseFDADenom_eq_norm_sq_lin μ₁ μ₂ X

/-- `0`-weak convexity of `d` in Sparse FDA (`main.tex:181`). -/
theorem isWeaklyConvex_zero_sparseFDADenom {n r : ℕ} (μ₁ μ₂ : Fin n → ℝ) :
    NonsmoothOptimization.IsWeaklyConvex 0 (sparseFDADenom (r := r) μ₁ μ₂) := by
  rw [show sparseFDADenom (r := r) μ₁ μ₂ = fun X ↦ ‖fdaColLin (r := r) (μ₁ - μ₂) X‖ ^ 2 from
    funext (sparseFDADenom_eq_norm_sq_lin μ₁ μ₂)]
  exact (convexOn_norm_sq_lin (fdaColLin (r := r) (μ₁ - μ₂))).isWeaklyConvexOn le_rfl

/-- `0`-weak convexity of `√d` in Sparse FDA (`main.tex:181`). -/
theorem isWeaklyConvex_zero_sqrt_sparseFDADenom {n r : ℕ} (μ₁ μ₂ : Fin n → ℝ) :
    NonsmoothOptimization.IsWeaklyConvex 0
      (fun X : EuclideanSpace ℝ (Fin n × Fin r) ↦ Real.sqrt (sparseFDADenom μ₁ μ₂ X)) := by
  rw [show (fun X : EuclideanSpace ℝ (Fin n × Fin r) ↦ Real.sqrt (sparseFDADenom μ₁ μ₂ X)) =
      fun X ↦ ‖fdaColLin (r := r) (μ₁ - μ₂) X‖ from
    funext fun X ↦ by rw [sparseFDADenom_eq_norm_sq_lin, Real.sqrt_sq (norm_nonneg _)]]
  exact (convexOn_norm_lin (fdaColLin (r := r) (μ₁ - μ₂))).isWeaklyConvexOn le_rfl

/-- Sparse FDA objective. -/
def sparseFDAObj {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (μ₁ μ₂ : Fin n → ℝ)
    (ρ : ℝ) (k : ℕ) (X : EuclideanSpace ℝ (Fin n × Fin r)) : EReal :=
  extQuotient (fun Z ↦ VariationalAnalysis.charIndicator (stiefelSet n r) Z +
    ((((toMatrix Z)ᵀ * C * toMatrix Z).trace + ρ * ((∑ p, |Z p|) - topKL1Norm k
      (WithLp.toLp 2 (Z.ofLp ∘ (finProdFinEquiv (m := n) (n := r)).symm))) : ℝ) : EReal))
    (sparseFDADenom μ₁ μ₂) X
theorem sparseFDAObj_def {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (μ₁ μ₂ : Fin n → ℝ)
    (ρ : ℝ) (k : ℕ) (X : EuclideanSpace ℝ (Fin n × Fin r)) : sparseFDAObj C μ₁ μ₂ ρ k X =
      extQuotient (fun Z ↦ VariationalAnalysis.charIndicator (stiefelSet n r) Z +
        ((((toMatrix Z)ᵀ * C * toMatrix Z).trace + ρ * ((∑ p, |Z p|) - topKL1Norm k
          (WithLp.toLp 2 (Z.ofLp ∘ (finProdFinEquiv (m := n) (n := r)).symm))) : ℝ) : EReal))
      (sparseFDADenom μ₁ μ₂) X := by rfl

/-- Exact correspondence between `\label{eq:FDA}` and `fractionalObj` (`main.tex:181`). -/
theorem sparseFDAObj_eq_fractionalObj {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (μ₁ μ₂ : Fin n → ℝ) (ρ : ℝ) (k : ℕ) :
    sparseFDAObj (r := r) C μ₁ μ₂ ρ k = fractionalObj
      (fun X ↦ ((toMatrix X)ᵀ * C * toMatrix X).trace)
      (VariationalAnalysis.charIndicator (stiefelSet n r)) (fun X ↦ ρ * topKL1Norm k
        (WithLp.toLp 2 (X.ofLp ∘ (finProdFinEquiv (m := n) (n := r)).symm)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n × Fin r)))
      (fun Y ↦ ρ * ∑ p, |Y p|) (sparseFDADenom μ₁ μ₂) := by
  funext X; rw [sparseFDAObj_def, fractionalObj_def]; congr 1; funext Z; rw [numerator_def]; congr 1
  simp only [ContinuousLinearMap.id_apply]; congr 1; ring

/-- Generalized maximum function `h(y) = max(0, max_i (y_i + b_i))`. -/
def genMaxFun {m : ℕ} (b y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    max 0 (Finset.univ.sup' h fun i ↦ y i + b i) else 0
theorem genMaxFun_def {m : ℕ} (b y : EuclideanSpace ℝ (Fin m)) : genMaxFun b y =
    if h : (Finset.univ : Finset (Fin m)).Nonempty then
      max 0 (Finset.univ.sup' h fun i ↦ y i + b i) else 0 := by rfl
theorem genMaxFun_nonneg {m : ℕ} (b y : EuclideanSpace ℝ (Fin m)) : 0 ≤ genMaxFun b y := by
  rw [genMaxFun_def]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]

/-- Maximum quadratic form `d(x) = max_{i ∈ Fin p} xᵀ (B_iᵀ B_i) x`. -/
def maxQuadDenom {p q n : ℕ} (B : Fin p → Matrix (Fin q) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (Finset.univ : Finset (Fin p)).Nonempty then
    Finset.univ.sup' h fun i ↦ x.ofLp ⬝ᵥ (((B i)ᵀ * B i) *ᵥ x.ofLp) else 0
theorem maxQuadDenom_def {p q n : ℕ} (B : Fin p → Matrix (Fin q) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : maxQuadDenom B x =
      if h : (Finset.univ : Finset (Fin p)).Nonempty then
        Finset.univ.sup' h fun i ↦ x.ofLp ⬝ᵥ (((B i)ᵀ * B i) *ᵥ x.ofLp) else 0 := by rfl

private def matVecLin {q n : ℕ} (M : Matrix (Fin q) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) where
  toFun x := WithLp.toLp 2 (M *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

private lemma dot_transpose_mul_self_eq_norm_sq {q n : ℕ} (M : Matrix (Fin q) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : x.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ x.ofLp) = ‖matVecLin M x‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    EuclideanSpace.norm_sq_eq]; simp [matVecLin, dotProduct, sq, Real.norm_eq_abs]

private lemma convexOn_finset_sup' {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    (h : (Finset.univ : Finset ι).Nonempty) (f : ι → E → ℝ) (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ Finset.univ.sup' h fun i ↦ f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; rw [Finset.sup'_le_iff]; intro i _
  have hi := (hf i).2 (x := x) trivial (y := y) trivial ha hb hab
  have hx := Finset.le_sup' (fun j ↦ f j x) (Finset.mem_univ i)
  have hy := Finset.le_sup' (fun j ↦ f j y) (Finset.mem_univ i)
  simp only [smul_eq_mul] at hi ⊢; nlinarith

/-- `0`-weak convexity of `d` in Robust SRM (`main.tex:1117`). -/
theorem isWeaklyConvex_zero_maxQuadDenom {p q n : ℕ} (B : Fin p → Matrix (Fin q) (Fin n) ℝ) :
    NonsmoothOptimization.IsWeaklyConvex 0 (maxQuadDenom B) := by
  by_cases h : (Finset.univ : Finset (Fin p)).Nonempty
  · rw [show maxQuadDenom B = fun x ↦ Finset.univ.sup' h fun i ↦ ‖matVecLin (B i) x‖ ^ 2 from
      funext fun x ↦ by rw [maxQuadDenom_def]; split_ifs; exact Finset.sup'_congr h rfl fun i _ ↦
        dot_transpose_mul_self_eq_norm_sq (B i) x]
    exact (convexOn_finset_sup' h _ fun i ↦ convexOn_norm_sq_lin (matVecLin (B i))).isWeaklyConvexOn
      le_rfl
  · rw [show maxQuadDenom B = fun _ ↦ 0 from
      funext fun x ↦ by rw [maxQuadDenom_def]; split_ifs; rfl]
    exact (convexOn_const 0 convex_univ).isWeaklyConvexOn le_rfl

/-- `0`-weak convexity of `√d` in Robust SRM (`main.tex:1117`). -/
theorem isWeaklyConvex_zero_sqrt_maxQuadDenom {p q n : ℕ} (B : Fin p → Matrix (Fin q) (Fin n) ℝ) :
    NonsmoothOptimization.IsWeaklyConvex 0 (fun x ↦ Real.sqrt (maxQuadDenom B x)) := by
  by_cases h : (Finset.univ : Finset (Fin p)).Nonempty
  · rw [show (fun x ↦ Real.sqrt (maxQuadDenom B x)) =
        fun x ↦ Finset.univ.sup' h fun i ↦ ‖matVecLin (B i) x‖ from funext fun x ↦ by
      rw [maxQuadDenom_def]; split_ifs; refine le_antisymm (Real.sqrt_le_iff.2 ⟨(norm_nonneg
          _).trans (Finset.le_sup' (fun i ↦ ‖matVecLin (B i) x‖) h.choose_spec),
        (Finset.sup'_le_iff _ _).2 fun i _ ↦ (dot_transpose_mul_self_eq_norm_sq (B i) x).trans_le
          (pow_le_pow_left₀ (norm_nonneg _) (Finset.le_sup' (fun j ↦ ‖matVecLin (B j) x‖)
            (Finset.mem_univ i)) 2)⟩) ((Finset.sup'_le_iff _ _).2 fun i _ ↦ ?_)
      rw [← Real.sqrt_sq (norm_nonneg _), ← dot_transpose_mul_self_eq_norm_sq]
      exact Real.sqrt_le_sqrt (Finset.le_sup' (fun j ↦ x.ofLp ⬝ᵥ (((B j)ᵀ * B j) *ᵥ x.ofLp))
        (Finset.mem_univ i))]
    exact (convexOn_finset_sup' h _ fun i ↦ convexOn_norm_lin (matVecLin (B i))).isWeaklyConvexOn
      le_rfl
  · rw [show (fun x ↦ Real.sqrt (maxQuadDenom B x)) = fun _ ↦ 0 from
      funext fun x ↦ by rw [maxQuadDenom_def]; split_ifs; exact Real.sqrt_zero]
    exact (convexOn_const 0 convex_univ).isWeaklyConvexOn le_rfl

/-- Robust Sharpe Ratio Maximization objective. -/
def robustSRMObj {p q m n : ℕ} (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (B : Fin p → Matrix (Fin q) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  extQuotient (fun x ↦ VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin n)) x +
    ((genMaxFun b (-(D x)) : ℝ) : EReal)) (maxQuadDenom B)
theorem robustSRMObj_def {p q m n : ℕ} (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (B : Fin p → Matrix (Fin q) (Fin n) ℝ) : robustSRMObj D b B =
      extQuotient (fun x ↦ VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin n)) x +
        ((genMaxFun b (-(D x)) : ℝ) : EReal)) (maxQuadDenom B) := by rfl

/-- Exact correspondence between `\label{eq:app:sharp}` and `fractionalObj` (`main.tex:1117`). -/
theorem robustSRMObj_eq_fractionalObj {p q m n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (B : Fin p → Matrix (Fin q) (Fin n) ℝ) :
    robustSRMObj D b B = fractionalObj (fun _ ↦ 0)
      (VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin n)))
      (fun _ ↦ 0) (-D) (genMaxFun b) (maxQuadDenom B) := by
  funext x; rw [robustSRMObj_def, fractionalObj_def]; congr 1; funext z; rw [numerator_def]; simp

/-- `ℓ_∞` box `{x ∈ ℝ^n | ∀ i, |x_i| ≤ ρ₀}` (`main.tex:1130, 2065`). -/
def linfBox (n : ℕ) (ρ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, |x i| ≤ ρ₀}
theorem linfBox_def (n : ℕ) (ρ₀ : ℝ) : linfBox n ρ₀ = {x | ∀ i : Fin n, |x i| ≤ ρ₀} := by rfl
@[simp] theorem mem_linfBox_iff {n : ℕ} {ρ₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ linfBox n ρ₀ ↔ ∀ i : Fin n, |x i| ≤ ρ₀ := by rfl

/-- Robust Sparse Recovery objective. -/
def robustSparseRecoveryObj {m n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (ρ₀ ρ₁ ρ₂ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) → EReal :=
  extQuotient (fun x ↦ VariationalAnalysis.charIndicator (linfBox n ρ₀) x +
    ((ρ₁ * (∑ j : Fin m, |(A x - b) j|) + ρ₂ * (∑ i : Fin n, |x i|) : ℝ) : EReal)) (topKL1Norm k)
theorem robustSparseRecoveryObj_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (ρ₀ ρ₁ ρ₂ : ℝ) (k : ℕ) : robustSparseRecoveryObj A b ρ₀ ρ₁ ρ₂ k =
      extQuotient (fun x ↦ VariationalAnalysis.charIndicator (linfBox n ρ₀) x +
        ((ρ₁ * (∑ j : Fin m, |(A x - b) j|) + ρ₂ * (∑ i : Fin n, |x i|) : ℝ) : EReal))
      (topKL1Norm k) := by rfl

/-- Exact correspondence between `\label{eq:app:L11}` and `fractionalObj` (`main.tex:1130`). -/
theorem robustSparseRecoveryObj_eq_fractionalObj {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (ρ₀ ρ₁ ρ₂ : ℝ) (k : ℕ) :
    robustSparseRecoveryObj A b ρ₀ ρ₁ ρ₂ k = fractionalObj (fun _ ↦ 0)
      (fun x ↦ VariationalAnalysis.charIndicator (linfBox n ρ₀) x +
        ((ρ₂ * ∑ i : Fin n, |x i| : ℝ) : EReal))
      (fun _ ↦ 0) A (fun y ↦ ρ₁ * ∑ j : Fin m, |(y - b) j|) (topKL1Norm k) := by
  funext x; rw [robustSparseRecoveryObj_def, fractionalObj_def]; congr 1; funext z
  rw [numerator_def]; simp only [zero_sub, neg_zero, zero_add, add_assoc]
  congr 1; rw [← EReal.coe_add]; congr 1; ring

private lemma isMinOn_univ_add_charIndicator_iff {α : Type*} {φ : α → ℝ} {S : Set α} {x₀ : α}
    (hx₀ : x₀ ∈ S) :
    IsMinOn (fun x ↦ ((φ x : ℝ) : EReal) + VariationalAnalysis.charIndicator S x) Set.univ x₀ ↔
      IsMinOn φ S x₀ := by
  refine ⟨fun h x hx ↦ ?_, fun h x _ ↦ ?_⟩
  · have hxle := h (Set.mem_univ x); dsimp at hxle
    rwa [VariationalAnalysis.charIndicator_of_mem hx₀, VariationalAnalysis.charIndicator_of_mem hx,
      add_zero, add_zero, EReal.coe_le_coe_iff] at hxle
  · dsimp; by_cases hx : x ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hx₀, VariationalAnalysis.charIndicator_of_mem hx,
        add_zero, add_zero, EReal.coe_le_coe_iff]; exact h hx
    · rw [VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

private lemma trace_mul_le_sum_diag_of_orth {n r : ℕ} {U X : Matrix (Fin n) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin r) ℝ} {s : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hX : Xᵀ * X = 1) (hV : Vᵀ * V = 1) (hs : ∀ j, 0 ≤ s j) :
    (Xᵀ * (U * Matrix.diagonal s * Vᵀ)).trace ≤ ∑ j : Fin r, s j := by
  set W : Matrix (Fin r) (Fin r) ℝ := Vᵀ * (Xᵀ * U)
  rw [show (Xᵀ * (U * Matrix.diagonal s * Vᵀ)).trace = (W * Matrix.diagonal s).trace by
    rw [show Xᵀ * (U * Matrix.diagonal s * Vᵀ) = (Xᵀ * U * Matrix.diagonal s) * Vᵀ by
      simp [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp [W, Matrix.mul_assoc], Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol (M : Matrix (Fin n) (Fin r) ℝ) (hM : Mᵀ * M = 1) :
      ‖WithLp.toLp 2 (fun i ↦ M i j)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ M i j)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Matrix.mul_apply, Matrix.transpose_apply,
        Real.norm_eq_abs, sq] using congrFun (congrFun hM j) j
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ M i j))]
  have hXV : (X * V)ᵀ * (X * V) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hX, Matrix.one_mul, hV]
  have hcs := real_inner_le_norm (WithLp.toLp 2 (fun i ↦ (X * V) i j))
    (WithLp.toLp 2 (fun i ↦ U i j))
  rw [hcol U hU, hcol (X * V) hXV, mul_one, show ⟪(WithLp.toLp 2 (fun i ↦ (X * V) i j) :
      EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 (fun i ↦ U i j)⟫_ℝ = W j j by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, W, Matrix.mul_apply,
      Matrix.transpose_apply]
    calc ∑ i : Fin n, U i j * ∑ k : Fin r, X i k * V k j
        = ∑ i : Fin n, ∑ k : Fin r, V k j * (X i k * U i j) := Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ k : Fin r, V k j * ∑ i : Fin n, X i k * U i j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]] at hcs
  nlinarith [hs j]

/-- Appendix G.1 (`main.tex:2054-2061`): given a thin SVD `toMatrix X' = U * diagonal s * Vᵀ` with
`Uᵀ U = I_r`, `Vᵀ V = I_r`, and `s ≥ 0`, `ofMatrix (U * Vᵀ)` globally minimizes the Stiefel
proximal subproblem. -/
theorem isMinOn_prox_stiefel_of_svd {n r : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {X' : EuclideanSpace ℝ (Fin n × Fin r)} {U : Matrix (Fin n) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin r) ℝ} {s : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ j, 0 ≤ s j)
    (hsvd : toMatrix X' = U * Matrix.diagonal s * Vᵀ) :
    ofMatrix (U * Vᵀ) ∈ stiefelSet n r ∧
      IsMinOn (fun X ↦ (((1 / (2 * μ)) * ‖X - X'‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (stiefelSet n r) X) Set.univ (ofMatrix (U * Vᵀ)) := by
  have hbar : ofMatrix (U * Vᵀ) ∈ stiefelSet n r := by
    rw [mem_stiefelSet_iff, toMatrix_ofMatrix, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, mul_eq_one_comm.1 hV]
  refine ⟨hbar, (isMinOn_univ_add_charIndicator_iff hbar).2 fun X hX ↦ mul_le_mul_of_nonneg_left ?_
    (by positivity : (0 : ℝ) ≤ 1 / (2 * μ))⟩
  have hnorm_eq (Z : EuclideanSpace ℝ (Fin n × Fin r)) (hZ : Z ∈ stiefelSet n r) :
      ‖Z - X'‖ ^ 2 = (r : ℝ) + ‖X'‖ ^ 2 - 2 * ((toMatrix Z)ᵀ * toMatrix X').trace := by
    rw [norm_sub_sq_real, norm_sq_eq_trace_transpose_mul, mem_stiefelSet_iff.1 hZ,
      inner_toMatrix_eq_trace]; simp [Matrix.trace_one]; ring
  rw [hnorm_eq _ hbar, hnorm_eq _ hX, toMatrix_ofMatrix, hsvd, show (U * Vᵀ)ᵀ *
      (U * Matrix.diagonal s * Vᵀ) = (V * ((Uᵀ * U) * Matrix.diagonal s)) * Vᵀ by
    simp [Matrix.transpose_mul, Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]
  linarith [trace_mul_le_sum_diag_of_orth hU (mem_stiefelSet_iff.1 hX) hV hs]

/-- Scalar clamping operator `P_{[l, u]}(x) = max l (min u x)` (`main.tex:2073`). -/
def clampIcc (l u x : ℝ) : ℝ := max l (min u x)
theorem clampIcc_def (l u x : ℝ) : clampIcc l u x = max l (min u x) := by rfl

/-- Five critical-point candidates for the 1D boxed `ℓ₁` subproblem. -/
def boxedL1Candidates (ρ₀ ρ₂ μ x' : ℝ) : Finset ℝ :=
  {0, -ρ₀, ρ₀, clampIcc 0 ρ₀ (x' - μ * ρ₂), clampIcc (-ρ₀) 0 (x' + μ * ρ₂)}
theorem boxedL1Candidates_def (ρ₀ ρ₂ μ x' : ℝ) : boxedL1Candidates ρ₀ ρ₂ μ x' =
    {0, -ρ₀, ρ₀, clampIcc 0 ρ₀ (x' - μ * ρ₂), clampIcc (-ρ₀) 0 (x' + μ * ρ₂)} := by rfl

private lemma clampIcc_mem_Icc {l u x : ℝ} (hlu : l ≤ u) : clampIcc l u x ∈ Set.Icc l u :=
  ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩

/-- Explicit global minimizer of the 1D boxed `ℓ₁` subproblem. -/
theorem exists_mem_boxedL1Candidates_isMinOn {ρ₀ ρ₂ μ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₂ : 0 ≤ ρ₂) (hμ : 0 < μ) (x' : ℝ) :
    ∃ x_bar ∈ boxedL1Candidates ρ₀ ρ₂ μ x', x_bar ∈ Set.Icc (-ρ₀) ρ₀ ∧
      IsMinOn (fun x ↦ (1 / (2 * μ)) * (x - x') ^ 2 + ρ₂ * |x|) (Set.Icc (-ρ₀) ρ₀) x_bar ∧
      ∀ y ∈ Set.Icc (-ρ₀) ρ₀, (1 / (2 * μ)) * (y - x') ^ 2 + ρ₂ * |y| =
        (1 / (2 * μ)) * (x_bar - x') ^ 2 + ρ₂ * |x_bar| → y = x_bar := by
  let x_bar : ℝ := if μ * ρ₂ < x' then clampIcc 0 ρ₀ (x' - μ * ρ₂)
    else if x' < -(μ * ρ₂) then clampIcc (-ρ₀) 0 (x' + μ * ρ₂) else 0
  have hcand : x_bar ∈ boxedL1Candidates ρ₀ ρ₂ μ x' := by
    dsimp [x_bar]; split_ifs <;> simp [boxedL1Candidates_def]
  have hIcc : x_bar ∈ Set.Icc (-ρ₀) ρ₀ := by
    dsimp [x_bar]; split_ifs
    · have h := clampIcc_mem_Icc (x := x' - μ * ρ₂) hρ₀; exact ⟨by linarith [h.1], h.2⟩
    · have h := clampIcc_mem_Icc (x := x' + μ * ρ₂) (by linarith : -ρ₀ ≤ 0)
      exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith, hρ₀⟩
  have hgap (y : ℝ) (hy : y ∈ Set.Icc (-ρ₀) ρ₀) : (1 / (2 * μ)) * (y - x_bar) ^ 2 ≤
      ((1 / (2 * μ)) * (y - x') ^ 2 + ρ₂ * |y|) -
      ((1 / (2 * μ)) * (x_bar - x') ^ 2 + ρ₂ * |x_bar|) := by
    have hpos_br {z : ℝ} (hz : μ * ρ₂ < z) {u : ℝ} (hu : u ∈ Set.Icc (-ρ₀) ρ₀) :
        let xb := clampIcc 0 ρ₀ (z - μ * ρ₂)
        (1 / (2 * μ)) * (u - xb) ^ 2 ≤ ((1 / (2 * μ)) * (u - z) ^ 2 + ρ₂ * |u|) -
          ((1 / (2 * μ)) * (xb - z) ^ 2 + ρ₂ * |xb|) := by
      intro xb; have hm := clampIcc_mem_Icc (x := z - μ * ρ₂) hρ₀; rw [abs_of_nonneg hm.1]
      have heq : xb = min ρ₀ (z - μ * ρ₂) := max_eq_right (le_min hρ₀ (by linarith))
      have hq : (1 / (2 * μ)) * (u - z) ^ 2 - (1 / (2 * μ)) * (xb - z) ^ 2 -
          (1 / (2 * μ)) * (u - xb) ^ 2 + ρ₂ * (u - xb) =
          (1 / μ) * (u - xb) * (xb - (z - μ * ρ₂)) := by field_simp [hμ.ne']; ring
      have ht : 0 ≤ (1 / μ) * (u - xb) * (xb - (z - μ * ρ₂)) := by
        rcases le_total ρ₀ (z - μ * ρ₂) with hc | hc
        · rw [heq, min_eq_left hc]; exact mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hu.2])) (by linarith)
        · rw [heq, min_eq_right hc, sub_self, mul_zero]
      nlinarith [le_abs_self u]
    dsimp [x_bar]; split_ifs with hp hn
    · exact hpos_br hp hy
    · have hneg_eq : -clampIcc 0 ρ₀ (-x' - μ * ρ₂) = clampIcc (-ρ₀) 0 (x' + μ * ρ₂) := by
        rw [clampIcc_def, clampIcc_def, max_eq_right (le_min hρ₀ (by linarith)),
          min_eq_right (by linarith : x' + μ * ρ₂ ≤ 0)]
        rcases le_total ρ₀ (-x' - μ * ρ₂) with hc | hc <;>
          [rw [min_eq_left hc, max_eq_left (by linarith)];
           (rw [min_eq_right hc, max_eq_right (by linarith)]; ring)]
      have hg := hpos_br (z := -x') (by linarith) (u := -y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [abs_neg] at hg; rw [← hneg_eq, abs_neg]
      linarith [show (-y - clampIcc 0 ρ₀ (-x' - μ * ρ₂)) ^ 2 =
          (y - -clampIcc 0 ρ₀ (-x' - μ * ρ₂)) ^ 2 by ring,
        show (-y - -x') ^ 2 = (y - x') ^ 2 by ring,
        show (clampIcc 0 ρ₀ (-x' - μ * ρ₂) - -x') ^ 2 =
          (-clampIcc 0 ρ₀ (-x' - μ * ρ₂) - x') ^ 2 by ring]
    · have h1 : (1 / (2 * μ)) * (y - x') ^ 2 - (1 / (2 * μ)) * (0 - x') ^ 2 =
          (1 / (2 * μ)) * y ^ 2 - (1 / μ) * y * x' := by field_simp [hμ.ne']; ring
      have hxy : y * x' ≤ |y| * (μ * ρ₂) := (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)))
      have h2 := mul_le_mul_of_nonneg_left hxy (by positivity : (0 : ℝ) ≤ 1 / μ)
      have hr : (1 / μ) * (|y| * (μ * ρ₂)) = ρ₂ * |y| := by field_simp [hμ.ne']
      simp only [sub_zero, abs_zero, mul_zero, add_zero]; linarith
  exact ⟨x_bar, hcand, hIcc, fun y hy ↦ show (1 / (2 * μ)) * (x_bar - x') ^ 2 + ρ₂ * |x_bar| ≤ _ by
      linarith [hgap y hy, mul_nonneg (by positivity : 0 ≤ 1 / (2 * μ)) (sq_nonneg (y - x_bar))],
    fun y hy heq ↦ sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith [hgap y hy]) (by positivity : (0 : ℝ) < 1 / (2 * μ))) (sq_nonneg _)))⟩

/-- Appendix G.2 (`\label{eq:one:dim:q_i}`, `main.tex:2075`): any minimizer over the 5-element
candidate set `boxedL1Candidates ρ₀ ρ₂ μ x'` is the unique global minimizer on `[-ρ₀, ρ₀]`. -/
theorem isMinOn_boxedL1_oneDim_of_min_candidates {ρ₀ ρ₂ μ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₂ : 0 ≤ ρ₂) (hμ : 0 < μ) (x' x_bar : ℝ)
    (hx_mem : x_bar ∈ boxedL1Candidates ρ₀ ρ₂ μ x') (hmin : ∀ c ∈ boxedL1Candidates ρ₀ ρ₂ μ x',
      (1 / (2 * μ)) * (x_bar - x') ^ 2 + ρ₂ * |x_bar| ≤ (1 / (2 * μ)) * (c - x') ^ 2 + ρ₂ * |c|) :
    x_bar ∈ Set.Icc (-ρ₀) ρ₀ ∧
      IsMinOn (fun x ↦ (1 / (2 * μ)) * (x - x') ^ 2 + ρ₂ * |x|) (Set.Icc (-ρ₀) ρ₀) x_bar := by
  obtain ⟨x_star, hstar_cand, hstar_Icc, hstar_min, hstar_uniq⟩ :=
    exists_mem_boxedL1Candidates_isMinOn hρ₀ hρ₂ hμ x'
  have hx_Icc : x_bar ∈ Set.Icc (-ρ₀) ρ₀ := by
    simp only [boxedL1Candidates_def, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith, hρ₀⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · have h := clampIcc_mem_Icc (x := x' - μ * ρ₂) hρ₀; exact ⟨by linarith [h.1], h.2⟩
    · have h := clampIcc_mem_Icc (x := x' + μ * ρ₂) (by linarith : -ρ₀ ≤ 0)
      exact ⟨h.1, by linarith [h.2]⟩
  exact (hstar_uniq x_bar hx_Icc (le_antisymm (hmin x_star hstar_cand) (hstar_min hx_Icc))) ▸
    ⟨hstar_Icc, hstar_min⟩

/-- Coordinatewise lift of Appendix G.2 to `EuclideanSpace ℝ (Fin r)`. -/
theorem isMinOn_prox_boxedL1_of_coord_min {r : ℕ} {ρ₀ ρ₂ μ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₂ : 0 ≤ ρ₂) (hμ : 0 < μ) (x' x_bar : EuclideanSpace ℝ (Fin r))
    (hcoord : ∀ i : Fin r, x_bar i ∈ boxedL1Candidates ρ₀ ρ₂ μ (x' i) ∧
      ∀ c ∈ boxedL1Candidates ρ₀ ρ₂ μ (x' i),
        (1 / (2 * μ)) * (x_bar i - x' i) ^ 2 + ρ₂ * |x_bar i| ≤
          (1 / (2 * μ)) * (c - x' i) ^ 2 + ρ₂ * |c|) :
    x_bar ∈ linfBox r ρ₀ ∧
      IsMinOn (fun x : EuclideanSpace ℝ (Fin r) ↦ (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) +
        (VariationalAnalysis.charIndicator (linfBox r ρ₀) x +
          ((ρ₂ * ∑ i : Fin r, |x i| : ℝ) : EReal))) Set.univ x_bar := by
  have h1d (i : Fin r) := isMinOn_boxedL1_oneDim_of_min_candidates hρ₀ hρ₂ hμ (x' i) (x_bar i)
    (hcoord i).1 (hcoord i).2
  have hbar : x_bar ∈ linfBox r ρ₀ := fun i ↦ abs_le.2 (h1d i).1
  rw [show (fun x : EuclideanSpace ℝ (Fin r) ↦ (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) +
      (VariationalAnalysis.charIndicator (linfBox r ρ₀) x +
        ((ρ₂ * ∑ i : Fin r, |x i| : ℝ) : EReal))) =
    fun x ↦ (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 + ρ₂ * ∑ i : Fin r, |x i| : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (linfBox r ρ₀) x from funext fun x ↦ by
    rw [EReal.coe_add, add_assoc, add_comm (VariationalAnalysis.charIndicator _ x)]]
  refine ⟨hbar, (isMinOn_univ_add_charIndicator_iff hbar).2 fun x hx ↦ ?_⟩
  change (1 / (2 * μ)) * ‖x_bar - x'‖ ^ 2 + ρ₂ * ∑ i : Fin r, |x_bar i| ≤ _
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; exact (h1d i).2 (abs_le.1 (hx i))

/-- Appendix G.3 (`main.tex:2079-2085`): for `[Nonempty (Fin r)]` and `μ > 0`,
`Optimization.projSimplex x'` uniquely minimizes the simplex proximal subproblem. -/
theorem isMinOn_prox_simplex {r : ℕ} [Nonempty (Fin r)] {μ : ℝ} (hμ : 0 < μ)
    (x' : EuclideanSpace ℝ (Fin r)) :
    IsMinOn (fun x ↦ (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin r)) x)
      Set.univ (Optimization.projSimplex x') ∧
    ∀ y : EuclideanSpace ℝ (Fin r),
      IsMinOn (fun x ↦ (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin r)) x)
        Set.univ y → y = Optimization.projSimplex x' := by
  have hp_mem := Optimization.projSimplex_mem x'
  have hsq_le (y : EuclideanSpace ℝ (Fin r)) (hy : y ∈ Optimization.stdSimplex (Fin r)) :
      ‖Optimization.projSimplex x' - x'‖ ^ 2 + ‖y - Optimization.projSimplex x'‖ ^ 2 ≤
        ‖y - x'‖ ^ 2 := by
    have hvi := Optimization.inner_sub_projSimplex_nonpos x' hy
    have hnorm : ‖y - x'‖ ^ 2 = ‖y - Optimization.projSimplex x'‖ ^ 2 -
        2 * ⟪y - Optimization.projSimplex x', x' - Optimization.projSimplex x'⟫_ℝ +
        ‖x' - Optimization.projSimplex x'‖ ^ 2 := by
      rw [show y - x' = (y - Optimization.projSimplex x') - (x' - Optimization.projSimplex x') by
        abel, norm_sub_sq_real]
    rw [real_inner_comm] at hnorm; rw [norm_sub_rev (Optimization.projSimplex x') x']; linarith
  refine ⟨(isMinOn_univ_add_charIndicator_iff hp_mem).2 fun y hy ↦ mul_le_mul_of_nonneg_left
    (by linarith [hsq_le y hy, sq_nonneg ‖y - Optimization.projSimplex x'‖]) (by positivity),
    fun y hy_min ↦ ?_⟩
  have hy_mem : y ∈ Optimization.stdSimplex (Fin r) := by
    by_contra hnot
    have h0 : (((1 / (2 * μ)) * ‖y - x'‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin r)) y ≤
      (((1 / (2 * μ)) * ‖Optimization.projSimplex x' - x'‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin r))
          (Optimization.projSimplex x') := hy_min (Set.mem_univ _)
    rw [VariationalAnalysis.charIndicator_of_mem hp_mem,
      VariationalAnalysis.charIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), add_zero] at h0
    exact not_le_of_gt (EReal.coe_lt_top _) h0
  have hdist := le_of_mul_le_mul_left
    (((isMinOn_univ_add_charIndicator_iff hy_mem).1 hy_min) hp_mem)
    (by positivity : (0 : ℝ) < 1 / (2 * μ))
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
    (le_antisymm (by linarith [hsq_le y hy_mem]) (sq_nonneg _))))

/-- Unit `ℓ₁`-simplex ball `{z ∈ ℝ^r | (∀ i, 0 ≤ z_i) ∧ ∑_i z_i ≤ 1}`, the exact Fenchel dual
domain of `v ↦ max(0, max_i v_i)`. -/
def unitSimplexBall (r : ℕ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {z | (∀ i : Fin r, 0 ≤ z i) ∧ ∑ i : Fin r, z i ≤ 1}
theorem unitSimplexBall_def (r : ℕ) :
    unitSimplexBall r = {z | (∀ i : Fin r, 0 ≤ z i) ∧ ∑ i : Fin r, z i ≤ 1} := by rfl
@[simp] theorem mem_unitSimplexBall_iff {r : ℕ} {z : EuclideanSpace ℝ (Fin r)} :
    z ∈ unitSimplexBall r ↔ (∀ i : Fin r, 0 ≤ z i) ∧ ∑ i : Fin r, z i ≤ 1 := by rfl
theorem unitSimplexBall_nonempty (r : ℕ) : (unitSimplexBall r).Nonempty :=
  ⟨0, fun _ ↦ le_rfl, by simp⟩

theorem convex_unitSimplexBall (r : ℕ) : Convex ℝ (unitSimplexBall r) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]; nlinarith

theorem isClosed_unitSimplexBall (r : ℕ) : IsClosed (unitSimplexBall r) := by
  rw [show unitSimplexBall r = (⋂ i : Fin r, {z : EuclideanSpace ℝ (Fin r) | 0 ≤ z i}) ∩
      {z : EuclideanSpace ℝ (Fin r) | ∑ i : Fin r, z i ≤ 1} by ext; simp [unitSimplexBall_def]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le (continuous_finset_sum_real Finset.univ fun i _ ↦ PiLp.continuous_apply 2 _ i)
      continuous_const)

private lemma single_apply_eq {r : ℕ} (i j : Fin r) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin r)) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma single_mem_unitSimplexBall {r : ℕ} (i : Fin r) :
    EuclideanSpace.single i (1 : ℝ) ∈ unitSimplexBall r :=
  ⟨fun j ↦ by rw [single_apply_eq]; split_ifs <;> norm_num, by simp [EuclideanSpace.single]⟩

private lemma min_and_unique_vec_of_quad_gap {r : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {f : EuclideanSpace ℝ (Fin r) → ℝ} {v_bar : EuclideanSpace ℝ (Fin r)}
    (hgap : ∀ v : EuclideanSpace ℝ (Fin r), (1 / (2 * μ)) * ‖v - v_bar‖ ^ 2 ≤ f v - f v_bar) :
    IsMinOn f Set.univ v_bar ∧ ∀ v : EuclideanSpace ℝ (Fin r), IsMinOn f Set.univ v → v = v_bar :=
  ⟨fun v _ ↦ show f v_bar ≤ f v by
      linarith [hgap v, mul_nonneg (by positivity : 0 ≤ 1 / (2 * μ)) (sq_nonneg ‖v - v_bar‖)],
    fun v hv ↦ by
      have h0 : ‖v - v_bar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
        (by linarith [hgap v, show f v ≤ f v_bar from hv (Set.mem_univ v_bar)])
        (by positivity : (0 : ℝ) < 1 / (2 * μ))
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _))))⟩

private lemma dual_quad_ident {r : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (v' z z_bar : EuclideanSpace ℝ (Fin r)) :
    (-(μ / 2) * ‖z_bar‖ ^ 2 + ⟪z_bar, v'⟫_ℝ) - (-(μ / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ) =
      (μ / 2) * ‖z - z_bar‖ ^ 2 - μ * ⟪μ⁻¹ • v' - z_bar, z - z_bar⟫_ℝ := by
  have hns : ‖z‖ ^ 2 - ‖z_bar‖ ^ 2 = ‖z - z_bar‖ ^ 2 + 2 * ⟪z_bar, z - z_bar⟫_ℝ := by
    have h := norm_add_sq_real z_bar (z - z_bar); rw [add_sub_cancel] at h; linarith
  have hin : μ * ⟪μ⁻¹ • v' - z_bar, z - z_bar⟫_ℝ =
      ⟪z - z_bar, v'⟫_ℝ - μ * ⟪z_bar, z - z_bar⟫_ℝ := by
    rw [inner_sub_left, inner_smul_left, real_inner_comm v' (z - z_bar)]
    simp only [conj_trivial]; field_simp [hμ.ne']
  have hin2 : ⟪z - z_bar, v'⟫_ℝ = ⟪z, v'⟫_ℝ - ⟪z_bar, v'⟫_ℝ := inner_sub_left _ _ _
  nlinarith

private lemma isMaxOn_genMax_dual_iff_proj {r : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {v' z_bar : EuclideanSpace ℝ (Fin r)} :
    (z_bar ∈ unitSimplexBall r ∧
      IsMaxOn (fun z : EuclideanSpace ℝ (Fin r) ↦ -(μ / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ)
        (unitSimplexBall r) z_bar) ↔
    z_bar = GameTheory.hilbertProjection (unitSimplexBall r) (unitSimplexBall_nonempty r)
      (isClosed_unitSimplexBall r).isComplete (convex_unitSimplexBall r) (μ⁻¹ • v') := by
  let p := GameTheory.hilbertProjection (unitSimplexBall r) (unitSimplexBall_nonempty r)
    (isClosed_unitSimplexBall r).isComplete (convex_unitSimplexBall r) (μ⁻¹ • v')
  have hp_mem : p ∈ unitSimplexBall r := GameTheory.hilbertProjection_mem _ _ _ _ _
  have hp_vi {z : EuclideanSpace ℝ (Fin r)} (hz : z ∈ unitSimplexBall r) :
      ⟪μ⁻¹ • v' - p, z - p⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero (unitSimplexBall_nonempty r)
      (isClosed_unitSimplexBall r).isComplete (convex_unitSimplexBall r) (μ⁻¹ • v') hz
  refine ⟨fun ⟨hz_mem, hz_max⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨hp_mem, fun z hz ↦ ?_⟩⟩
  · have hle : -(μ / 2) * ‖p‖ ^ 2 + ⟪p, v'⟫_ℝ ≤ -(μ / 2) * ‖z_bar‖ ^ 2 + ⟪z_bar, v'⟫_ℝ :=
      hz_max hp_mem
    have hvi := mul_nonpos_of_nonneg_of_nonpos hμ.le (hp_vi hz_mem)
    have hsq : (μ / 2) * ‖z_bar - p‖ ^ 2 ≤ 0 := by linarith [dual_quad_ident hμ v' z_bar p]
    have h0 := nonpos_of_mul_nonpos_right hsq (by positivity : (0 : ℝ) < μ / 2)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _))))
  · change -(μ / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ ≤ -(μ / 2) * ‖p‖ ^ 2 + ⟪p, v'⟫_ℝ
    linarith [dual_quad_ident hμ v' z p, mul_nonpos_of_nonneg_of_nonpos hμ.le (hp_vi hz),
      mul_nonneg (by positivity : 0 ≤ μ / 2) (sq_nonneg ‖z - p‖)]

/-- Appendix G.4 exact dual problem over `unitSimplexBall r`: existence and uniqueness of the
maximizer `z_bar ∈ unitSimplexBall r` of `z ↦ -(μ / 2) ‖z‖² + ⟪z, v'⟫`. -/
theorem existsUnique_genMax_dual {r : ℕ} {μ : ℝ} (hμ : 0 < μ) (v' : EuclideanSpace ℝ (Fin r)) :
    ∃! z_bar : EuclideanSpace ℝ (Fin r), z_bar ∈ unitSimplexBall r ∧
      IsMaxOn (fun z : EuclideanSpace ℝ (Fin r) ↦ -(μ / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ)
        (unitSimplexBall r) z_bar := by
  simp_rw [isMaxOn_genMax_dual_iff_proj hμ]; exact ⟨_, rfl, fun _ h ↦ h⟩

private lemma vi_of_isMaxOn_genMax_dual {r : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {v' z_bar : EuclideanSpace ℝ (Fin r)} (hz_mem : z_bar ∈ unitSimplexBall r)
    (hz_max : IsMaxOn (fun z : EuclideanSpace ℝ (Fin r) ↦ -(μ / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ)
      (unitSimplexBall r) z_bar)
    {z : EuclideanSpace ℝ (Fin r)} (hz : z ∈ unitSimplexBall r) :
    ⟪v' - μ • z_bar, z - z_bar⟫_ℝ ≤ 0 := by
  have heq := (isMaxOn_genMax_dual_iff_proj hμ).1 ⟨hz_mem, hz_max⟩
  have hvi := ((GameTheory.eq_hilbertProjection_iff (unitSimplexBall_nonempty r)
    (isClosed_unitSimplexBall r).isComplete (convex_unitSimplexBall r)).1 heq).2 z hz
  rw [show v' - μ • z_bar = μ • (μ⁻¹ • v' - z_bar) by rw [smul_sub, smul_inv_smul₀ hμ.ne'],
    inner_smul_left]; simp only [conj_trivial]; exact mul_nonpos_of_nonneg_of_nonpos hμ.le hvi

private lemma prox_min_and_unique_of_fenchel {r : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (v' z_bar : EuclideanSpace ℝ (Fin r)) (ψ : EuclideanSpace ℝ (Fin r) → ℝ)
    (hle : ∀ u, ⟪z_bar, u⟫_ℝ ≤ ψ u) (htight : ⟪z_bar, v' - μ • z_bar⟫_ℝ = ψ (v' - μ • z_bar)) :
    IsMinOn (fun v ↦ (1 / (2 * μ)) * ‖v - v'‖ ^ 2 + ψ v) Set.univ (v' - μ • z_bar) ∧
      ∀ v, IsMinOn (fun u ↦ (1 / (2 * μ)) * ‖u - v'‖ ^ 2 + ψ u) Set.univ v →
        v = v' - μ • z_bar := by
  refine min_and_unique_vec_of_quad_gap hμ fun v ↦ ?_
  let v_bar := v' - μ • z_bar
  have h1 : ‖v - v'‖ ^ 2 =
      ‖v - v_bar‖ ^ 2 + 2 * ⟪v - v_bar, -(μ • z_bar)⟫_ℝ + ‖-(μ • z_bar)‖ ^ 2 := by
    rw [show v - v' = (v - v_bar) + (-(μ • z_bar)) by dsimp [v_bar]; abel, norm_add_sq_real]
  rw [inner_neg_right, inner_smul_right, real_inner_comm z_bar (v - v_bar), inner_sub_right] at h1
  have h2 : (1 / (2 * μ)) * (‖v - v'‖ ^ 2 - ‖v_bar - v'‖ ^ 2) =
      (1 / (2 * μ)) * ‖v - v_bar‖ ^ 2 - (⟪z_bar, v⟫_ℝ - ⟪z_bar, v_bar⟫_ℝ) := by
    rw [show v_bar - v' = -(μ • z_bar) by dsimp [v_bar]; abel,
      show ‖v - v'‖ ^ 2 - ‖-(μ • z_bar)‖ ^ 2 =
        ‖v - v_bar‖ ^ 2 - 2 * μ * (⟪z_bar, v⟫_ℝ - ⟪z_bar, v_bar⟫_ℝ) by linarith]
    field_simp [hμ.ne']
  change (1 / (2 * μ)) * ‖v - v_bar‖ ^ 2 ≤
    ((1 / (2 * μ)) * ‖v - v'‖ ^ 2 + ψ v) - ((1 / (2 * μ)) * ‖v_bar - v'‖ ^ 2 + ψ v_bar)
  rw [htight] at h2; linarith [hle v]

/-- Appendix G.4 Case (i) (`main.tex:2095`): if `∀ i, v' i ≤ 0`, then `v'` uniquely minimizes
`v ↦ (1 / (2 μ)) ‖v - v'‖² + max(0, max_i v_i)` with optimal value `0`. -/
theorem genMax_prox_case_nonpos {r : ℕ} (hne : (Finset.univ : Finset (Fin r)).Nonempty)
    {μ : ℝ} (hμ : 0 < μ) {v' : EuclideanSpace ℝ (Fin r)} (hv' : ∀ i : Fin r, v' i ≤ 0) :
    (1 / (2 * μ)) * ‖v' - v'‖ ^ 2 + max 0 (Finset.univ.sup' hne fun i ↦ v' i) = 0 ∧
    IsMinOn (fun v : EuclideanSpace ℝ (Fin r) ↦
      (1 / (2 * μ)) * ‖v - v'‖ ^ 2 + max 0 (Finset.univ.sup' hne fun i ↦ v i)) Set.univ v' ∧
    ∀ v : EuclideanSpace ℝ (Fin r), IsMinOn (fun u : EuclideanSpace ℝ (Fin r) ↦
      (1 / (2 * μ)) * ‖u - v'‖ ^ 2 + max 0 (Finset.univ.sup' hne fun i ↦ u i)) Set.univ v →
        v = v' := by
  have hval : (1 / (2 * μ)) * ‖v' - v'‖ ^ 2 + max 0 (Finset.univ.sup' hne fun i ↦ v' i) = 0 := by
    simp [max_eq_left ((Finset.sup'_le_iff hne _).2 fun i _ ↦ hv' i)]
  exact ⟨hval, min_and_unique_vec_of_quad_gap hμ fun v ↦ by
    rw [hval, sub_zero]; linarith [le_max_left (0 : ℝ) (Finset.univ.sup' hne fun i ↦ v i)]⟩

/-- Appendix G.4 exact primal-dual recovery: if `z_bar` maximizes the
dual over `unitSimplexBall r`, then `v_bar = v' - μ • z_bar` uniquely minimizes `q(v)`. -/
theorem isMinOn_genMax_prox {r : ℕ} (hne : (Finset.univ : Finset (Fin r)).Nonempty)
    {μ : ℝ} (hμ : 0 < μ) (v' z_bar : EuclideanSpace ℝ (Fin r)) (hz_mem : z_bar ∈ unitSimplexBall r)
    (hz_max : IsMaxOn (fun z : EuclideanSpace ℝ (Fin r) ↦ -(μ / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ)
      (unitSimplexBall r) z_bar) :
    IsMinOn (fun v : EuclideanSpace ℝ (Fin r) ↦
      (1 / (2 * μ)) * ‖v - v'‖ ^ 2 + max 0 (Finset.univ.sup' hne fun i ↦ v i))
      Set.univ (v' - μ • z_bar) ∧
    ∀ v : EuclideanSpace ℝ (Fin r), IsMinOn (fun u : EuclideanSpace ℝ (Fin r) ↦
      (1 / (2 * μ)) * ‖u - v'‖ ^ 2 + max 0 (Finset.univ.sup' hne fun i ↦ u i)) Set.univ v →
        v = v' - μ • z_bar := by
  have hin_le (v : EuclideanSpace ℝ (Fin r)) :
      ⟪z_bar, v⟫_ℝ ≤ max 0 (Finset.univ.sup' hne fun i ↦ v i) := by
    set M : ℝ := max 0 (Finset.univ.sup' hne fun i ↦ v i)
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    calc ∑ i : Fin r, v i * z_bar i
        ≤ ∑ i : Fin r, M * z_bar i := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          ((Finset.le_sup' (fun j ↦ v j) (Finset.mem_univ i)).trans (le_max_right _ _)) (hz_mem.1 i)
      _ ≤ M := by rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hz_mem.2
          (le_max_left _ _)).trans_eq (mul_one M)
  refine prox_min_and_unique_of_fenchel hμ v' z_bar _ hin_le (le_antisymm (hin_le _) (max_le ?_ ?_))
  · have h0 := vi_of_isMaxOn_genMax_dual hμ hz_mem hz_max (z := 0) ⟨fun _ ↦ le_rfl, by simp⟩
    rw [zero_sub, inner_neg_right, real_inner_comm] at h0; linarith
  · rw [Finset.sup'_le_iff]; intro i _
    have hei := vi_of_isMaxOn_genMax_dual hμ hz_mem hz_max (single_mem_unitSimplexBall i)
    rw [inner_sub_right, EuclideanSpace.inner_single_right, one_mul, real_inner_comm] at hei
    simp only [conj_trivial] at hei; linarith

/-- Sharp regime for Appendix G.4: when `μ ≤ ∑ i, max 0 (v' i)`, `z_bar` lies on
`Optimization.stdSimplex (Fin r)` and `v' - μ • z_bar` minimizes `(1/(2μ)) ‖v - v'‖² + max_i v_i`.
-/
theorem genMax_dual_mem_stdSimplex_of_le_sum_pos {r : ℕ}
    (hne : (Finset.univ : Finset (Fin r)).Nonempty) {μ : ℝ} (hμ : 0 < μ)
    {v' z_bar : EuclideanSpace ℝ (Fin r)} (hregime : μ ≤ ∑ i : Fin r, max 0 (v' i))
    (hz_mem : z_bar ∈ unitSimplexBall r)
    (hz_max : IsMaxOn (fun z : EuclideanSpace ℝ (Fin r) ↦ -(μ / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ)
      (unitSimplexBall r) z_bar) :
    z_bar ∈ Optimization.stdSimplex (Fin r) ∧
      IsMinOn (fun v : EuclideanSpace ℝ (Fin r) ↦
        (1 / (2 * μ)) * ‖v - v'‖ ^ 2 + Finset.univ.sup' hne fun i ↦ v i)
        Set.univ (v' - μ • z_bar) := by
  have hsum : ∑ i : Fin r, z_bar i = 1 := by
    by_contra hne1
    have hlt : ∑ i : Fin r, z_bar i < 1 := lt_of_le_of_ne hz_mem.2 hne1
    have hstep (i : Fin r) (t : ℝ) (ht0 : 0 ≤ z_bar i + t) (ht1 : (∑ j, z_bar j) + t ≤ 1) :
        t * (v' i - μ * z_bar i) ≤ 0 := by
      let w : EuclideanSpace ℝ (Fin r) := z_bar + t • EuclideanSpace.single i (1 : ℝ)
      have hw : w ∈ unitSimplexBall r :=
        ⟨fun j ↦ by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_apply_eq]
          split_ifs with hji <;> [(subst hji; linarith); linarith [hz_mem.1 j]], by
          simpa [w, Finset.sum_add_distrib, ← Finset.mul_sum, single_apply_eq] using ht1⟩
      have hvi := vi_of_isMaxOn_genMax_dual hμ hz_mem hz_max hw
      rw [show w - z_bar = t • EuclideanSpace.single i (1 : ℝ) by dsimp [w]; abel,
        inner_smul_right, EuclideanSpace.inner_single_right, one_mul] at hvi
      simpa [conj_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hvi
    have hcoord (i : Fin r) : z_bar i = max 0 (v' i / μ) := by
      have hge : v' i / μ ≤ z_bar i := (div_le_iff₀ hμ).2 (by
        have hle := hstep i (1 - ∑ j, z_bar j) (by linarith [hz_mem.1 i]) (by linarith)
        linarith [nonpos_of_mul_nonpos_right hle (by linarith)])
      refine le_antisymm ?_ (max_le (hz_mem.1 i) hge)
      by_contra hgt; push Not at hgt
      have hpos_zi : 0 < z_bar i := lt_of_le_of_lt (le_max_left _ _) hgt
      nlinarith [hstep i (-z_bar i) (by linarith) (by linarith),
        (div_lt_iff₀ hμ).1 (lt_of_le_of_lt (le_max_right _ _) hgt)]
    have h1 : ∑ i : Fin r, z_bar i = (∑ i : Fin r, max 0 (v' i)) / μ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcoord i]
      rcases le_total (v' i) 0 with hv | hv
      · rw [max_eq_left hv, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg hv hμ.le)]
      · rw [max_eq_right hv, max_eq_right (div_nonneg hv hμ.le)]
    linarith [(one_le_div hμ).2 hregime]
  have hinner_le (u : EuclideanSpace ℝ (Fin r)) :
      ⟪z_bar, u⟫_ℝ ≤ Finset.univ.sup' hne (fun i ↦ u i) := by
    set M : ℝ := Finset.univ.sup' hne (fun j ↦ u j)
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (show u i ≤ M from Finset.le_sup' (fun j ↦ u j) (Finset.mem_univ i)) (hz_mem.1 i)).trans_eq ?_
    rw [← Finset.mul_sum, hsum, mul_one]
  refine ⟨⟨hz_mem.1, hsum⟩, (prox_min_and_unique_of_fenchel hμ v' z_bar _ hinner_le
    (le_antisymm (hinner_le _) ((Finset.sup'_le_iff hne _).2 fun i _ ↦ ?_))).1⟩
  have hei := vi_of_isMaxOn_genMax_dual hμ hz_mem hz_max (single_mem_unitSimplexBall i)
  rw [inner_sub_right, EuclideanSpace.inner_single_right, one_mul, real_inner_comm] at hei
  simp only [conj_trivial] at hei; linarith

/-- Counterexample for Appendix G.4 (`\label{eq:gen:max:prob:reduce}`, `main.tex:2097-2103`):
for `r = 1`, `μ = 1`, and
`v' = single 0 (1 / 2)`, `0` uniquely minimizes `\label{eq:gen:max:prob}` whereas
`single 0 (-1 / 2) ≠ 0` minimizes `\label{eq:gen:max:prob:reduce}` and simplex recovery. -/
theorem gen_max_prob_reduce_counterexample :
    let hne : (Finset.univ : Finset (Fin 1)).Nonempty := Finset.univ_nonempty
    let v' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let v_red : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 2 : ℝ)
    0 < Finset.univ.sup' hne (fun i ↦ v' i) ∧
      IsMinOn (fun v : EuclideanSpace ℝ (Fin 1) ↦
        (1 / (2 * (1 : ℝ))) * ‖v - v'‖ ^ 2 + max 0 (Finset.univ.sup' hne fun i ↦ v i))
        Set.univ (0 : EuclideanSpace ℝ (Fin 1)) ∧
      (∀ v : EuclideanSpace ℝ (Fin 1), IsMinOn (fun u : EuclideanSpace ℝ (Fin 1) ↦
        (1 / (2 * (1 : ℝ))) * ‖u - v'‖ ^ 2 + max 0 (Finset.univ.sup' hne fun i ↦ u i))
        Set.univ v → v = 0) ∧
      IsMinOn (fun v : EuclideanSpace ℝ (Fin 1) ↦
        (1 / (2 * (1 : ℝ))) * ‖v - v'‖ ^ 2 + Finset.univ.sup' hne fun i ↦ v i) Set.univ v_red ∧
      (∀ z_bar ∈ Optimization.stdSimplex (Fin 1), v' - (1 : ℝ) • z_bar = v_red) ∧ v_red ≠ 0 := by
  intro hne v' v_red
  have hsup1 (u : EuclideanSpace ℝ (Fin 1)) : Finset.univ.sup' hne (fun i ↦ u i) = u 0 :=
    le_antisymm ((Finset.sup'_le_iff hne _).2 fun i _ ↦ by fin_cases i; exact le_rfl)
      (Finset.le_sup' (fun i ↦ u i) (Finset.mem_univ 0))
  have hnorm1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hz_mem : (EuclideanSpace.single 0 (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 1)) ∈
      unitSimplexBall 1 := ⟨fun i ↦ by fin_cases i; simp, by simp; norm_num⟩
  have hz_max : IsMaxOn (fun z : EuclideanSpace ℝ (Fin 1) ↦ -((1 : ℝ) / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ)
      (unitSimplexBall 1) v' := fun z _ ↦ by
    change -((1 : ℝ) / 2) * ‖z‖ ^ 2 + ⟪z, v'⟫_ℝ ≤ -((1 : ℝ) / 2) * ‖v'‖ ^ 2 + ⟪v', v'⟫_ℝ
    simp only [hnorm1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one]
    have hv0 : v' 0 = 1 / 2 := by simp [v']
    simp only [hv0]; nlinarith [sq_nonneg (z 0 - 1 / 2)]
  obtain ⟨hmin0, huniq0⟩ := isMinOn_genMax_prox hne zero_lt_one v' v' hz_mem hz_max
  rw [show v' - (1 : ℝ) • v' = 0 by simp] at hmin0 huniq0
  refine ⟨by rw [hsup1]; simp [v'], hmin0, huniq0, fun v _ ↦ ?_, fun z_bar hz ↦ ?_, fun h0 ↦ ?_⟩
  · change (1 / (2 * (1 : ℝ))) * ‖v_red - v'‖ ^ 2 + Finset.univ.sup' hne (fun i ↦ v_red i) ≤
      (1 / (2 * (1 : ℝ))) * ‖v - v'‖ ^ 2 + Finset.univ.sup' hne (fun i ↦ v i)
    rw [hsup1 v_red, hsup1 v, hnorm1, hnorm1]
    have hv0 : v' 0 = 1 / 2 := by simp [v']
    have hvr0 : v_red 0 = -1 / 2 := by simp [v_red]
    simp only [PiLp.sub_apply, hv0, hvr0]; nlinarith [sq_nonneg (v 0 + 1 / 2)]
  · have hz0 : z_bar 0 = 1 := by simpa using hz.2
    ext i; fin_cases i; simp [v', v_red, hz0]; norm_num
  · have := congrFun (congrArg WithLp.ofLp h0) 0; simp [v_red] at this

end Papers.arxiv_2411_07496
