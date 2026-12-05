module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijie Yuan, Ganzhao Yuan, Lei Sun, "Block
   Coordinate Descent Methods for Structured Nonconvex Optimization with Nonseparable
   Constraints: Optimality Conditions and Global Convergence", arXiv:2412.05918,
   https://arxiv.org/abs/2412.05918. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Differentiability

import Mathlib.Analysis.Convex.Deriv

/-!
# Core Definitions for Structured Nonconvex Block Coordinate Descent (`arXiv:2412.05918v1`)

This module establishes the foundational mathematical definitions for Problem (1), Algorithms 1–3,
the four motivating applications (SIT, NNSPCA, DCPB1, DCPB2), and the optimality and nonconvexity
predicates from Yuan–Yuan–Sun (`arXiv:2412.05918v1`, Sections 1–6, 9–10).

## Main declarations

* Vector and matrix helpers: `quadForm`, `euclOpNorm`, `hadamardMul`, `onesVec`, `basisVec`,
  `topSNorm`.
* Block-coordinate infrastructure: `workingSets`, `blockIdx`, `blockLift`, `blockSubmatrix`,
  `blockProjMatrix`, `blockLiftVec`, `blockRestrVec`.
* Optimization model and surrogates: `sepFun`, `feasibleSet`, `objectiveFun`, `HasBlockLipGrad`,
  `HasGlobalLipGrad`, `IsStructuredProblem`, `surrogateS`, `surrogateM`, `surrogateG`,
  `surrogateN`.
* Optimality and bounded nonconvexity: `concaveSuperdiff`, `sepSubdiff`, `IsCriticalPoint`,
  `IsCWSPoint`, `IsLocallyRhoBounded`, `IsGloballyRhoEpsBounded`.
* Application setups: `nonnegIndicatorCoord`, `boxIndicatorCoord`, `sitFeasible`, `sitHCoord`,
  `nnspcaHCoord`, `linearSumConstraint`.

## Source correspondence

* Section 1 (`eq:problem original`): `sepFun`, `feasibleSet`, `objectiveFun`, `HasBlockLipGrad`,
  `IsStructuredProblem`.
* Section 2.1–2.3 (`plb:app:topk`, `plb:app:nnspca2`, `plb:app:bin2`, `plb:app:bin3`):
  `topSNorm`, `nonnegIndicatorCoord`, `boxIndicatorCoord`, `sitFeasible`, `sitHCoord`,
  `nnspcaHCoord`, `linearSumConstraint`.
* Section 4 (`alg1`, `plb:subproblem`, `plb:subproblemlocal`): `workingSets`, `blockLift`,
  `blockSubmatrix`, `blockLiftVec`, `blockRestrVec`, `surrogateS`, `surrogateM`, `surrogateG`,
  `surrogateN`.
* Section 5 (`defition:cws`, `defition:rho`): `IsCriticalPoint`, `IsCWSPoint`,
  `IsLocallyRhoBounded`.
* Section 6 (`lemma:iequality`, globally $\rho$-$\epsilon$ bounded nonconvexity):
  `blockProjMatrix`, `euclOpNorm`, `IsGloballyRhoEpsBounded`.

## Formalization notes

None in this definitions module. See `Papers/arxiv_2412_05918/README.md` (`## Formalization Notes`)
for compiled false claims disproved in companion modules.
-/

public section

open Finset Function
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2412_05918

section VectorAndMatrix

variable {m n : ℕ}

/-- Matrix quadratic form `‖x‖_Q^2 = xᵀ Q x = ∑ i, ∑ j, x_i Q_{ij} x_j`. -/
def quadForm (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x.ofLp ⬝ᵥ Q *ᵥ x.ofLp

theorem quadForm_def (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm Q x = x.ofLp ⬝ᵥ Q *ᵥ x.ofLp := by rw [quadForm]

theorem quadForm_eq_sum (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm Q x = ∑ i : Fin n, ∑ j : Fin n, x.ofLp i * Q i j * x.ofLp j := by
  simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem quadForm_eq_inner (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm Q x = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) Q x⟫_ℝ := by
  rw [quadForm_def, Matrix.inner_toEuclideanCLM]

@[simp]
theorem quadForm_zero_matrix (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  simp [quadForm]

@[simp]
theorem quadForm_zero_vec (Q : Matrix (Fin n) (Fin n) ℝ) : quadForm Q 0 = 0 := by
  simp [quadForm]

@[simp]
theorem quadForm_one (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by
  rw [quadForm_def, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

@[simp]
theorem quadForm_add_matrix (P Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (P + Q) x = quadForm P x + quadForm Q x := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

@[simp]
theorem quadForm_smul_matrix (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (c • Q) x = c * quadForm Q x := by
  simp [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Spectral / Euclidean operator norm `‖M‖_2` of a square real matrix. -/
noncomputable def euclOpNorm (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖

theorem euclOpNorm_def (M : Matrix (Fin m) (Fin m) ℝ) :
    euclOpNorm M = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by rw [euclOpNorm]

theorem euclOpNorm_nonneg (M : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ euclOpNorm M := by
  rw [euclOpNorm_def]; exact norm_nonneg _

theorem abs_quadForm_le_euclOpNorm (M : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    |quadForm M x| ≤ euclOpNorm M * ‖x‖ ^ 2 := by
  rw [quadForm_eq_inner, euclOpNorm_def]
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x
  have hle : |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M x⟫_ℝ| ≤
      ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  nlinarith [norm_nonneg x]

@[simp]
theorem euclOpNorm_diagonal (v : Fin m → ℝ) :
    euclOpNorm (Matrix.diagonal v) = ‖v‖ := by
  rw [euclOpNorm_def]
  exact Matrix.l2_opNorm_diagonal v

/-- Elementwise (Hadamard) product `x ⊙ y` in `EuclideanSpace ℝ (Fin n)`. -/
def hadamardMul (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp i * y.ofLp i)

theorem hadamardMul_def (x y : EuclideanSpace ℝ (Fin n)) :
    hadamardMul x y = WithLp.toLp 2 (fun i ↦ x.ofLp i * y.ofLp i) := by rw [hadamardMul]

@[simp]
theorem hadamardMul_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hadamardMul x y).ofLp i = x.ofLp i * y.ofLp i := by
  rw [hadamardMul_def, WithLp.ofLp_toLp]

/-- All-ones vector `1_n` in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
  rw [onesVec]

@[simp]
theorem onesVec_apply (i : Fin n) : (onesVec n).ofLp i = 1 := by
  rw [onesVec_def, WithLp.ofLp_toLp]

/-- Standard unit basis vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def basisVec (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

theorem basisVec_def (i : Fin n) : basisVec i = EuclideanSpace.single i (1 : ℝ) := by
  rw [basisVec]

@[simp]
theorem basisVec_apply (i j : Fin n) :
    (basisVec i).ofLp j = if j = i then 1 else 0 := by
  rw [basisVec_def, PiLp.ofLp_single]
  by_cases h : j = i <;> simp [h]

@[simp]
theorem inner_basisVec (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, basisVec i⟫_ℝ = x.ofLp i := by
  rw [basisVec_def, EuclideanSpace.inner_single_right]
  simp

@[simp]
theorem basisVec_inner (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪basisVec i, x⟫_ℝ = x.ofLp i := by
  rw [real_inner_comm, inner_basisVec]

end VectorAndMatrix

section TopSNorm

variable {n : ℕ}

/-- Top-`s` norm `‖x‖_{[s]} = ∑_{j=1}^s |x_{[j]}|`, the sum of the `s` largest absolute
coordinates of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def topSNorm (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.prefixSum s (TauCeti.decSort (fun i ↦ |x.ofLp i|))

theorem topSNorm_def (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    topSNorm s x = TauCeti.prefixSum s (TauCeti.decSort (fun i ↦ |x.ofLp i|)) := by
  rw [topSNorm]

@[simp]
theorem topSNorm_zero_left (x : EuclideanSpace ℝ (Fin n)) : topSNorm 0 x = 0 := by
  simp [topSNorm]

@[simp]
theorem topSNorm_zero_right (s : ℕ) : topSNorm s (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  have hzero : (fun i : Fin n ↦ |(0 : EuclideanSpace ℝ (Fin n)).ofLp i|) = 0 := by
    ext i; simp
  have hsort : TauCeti.decSort (fun i : Fin n ↦ |(0 : EuclideanSpace ℝ (Fin n)).ofLp i|) = 0 := by
    rw [hzero]
    exact TauCeti.decSort_eq_self_of_antitone (fun _ _ _ ↦ le_rfl)
  rw [topSNorm_def, hsort, TauCeti.prefixSum_def]
  simp

theorem topSNorm_nonneg (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ topSNorm s x := by
  rw [topSNorm_def, TauCeti.prefixSum_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [TauCeti.decSort_eq_comp_sortDesc]
  exact abs_nonneg _

theorem sum_abs_le_topSNorm (s : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {S : Finset (Fin n)} (hS : S.card ≤ s) :
    ∑ i ∈ S, |x.ofLp i| ≤ topSNorm s x := by
  rw [topSNorm_def]
  refine (TauCeti.sum_le_prefixSum_decSort (fun i ↦ |x.ofLp i|) S).trans ?_
  exact TauCeti.monotone_prefixSum
    (fun i ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _) hS

theorem exists_finset_sum_abs_eq_topSNorm {s : ℕ} (hs : s ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ S : Finset (Fin n), S.card = s ∧ ∑ i ∈ S, |x.ofLp i| = topSNorm s x := by
  set y : Fin n → ℝ := fun i ↦ |x.ofLp i|
  set σ := Tuple.sortDesc y
  refine ⟨(Finset.univ.filter fun i : Fin n ↦ i.val < s).map σ.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map]
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < s) =
        Finset.univ.map (Fin.castLEEmb hs) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  · rw [Finset.sum_map, topSNorm_def, TauCeti.prefixSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.decSort_eq_comp_sortDesc]
    rfl

theorem topSNorm_le_l1 (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    topSNorm s x ≤ ∑ i : Fin n, |x.ofLp i| := by
  rw [topSNorm_def]
  have h1 : TauCeti.prefixSum s (TauCeti.decSort (fun i ↦ |x.ofLp i|)) ≤
      TauCeti.prefixSum n (TauCeti.decSort (fun i ↦ |x.ofLp i|)) := by
    by_cases hs : s ≤ n
    · exact TauCeti.monotone_prefixSum (fun i ↦ by
        rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _) hs
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le le_rfl]
  exact h1.trans_eq (by rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.sum_decSort])

theorem topSNorm_of_le {s : ℕ} (hs : n ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    topSNorm s x = ∑ i : Fin n, |x.ofLp i| := by
  rw [topSNorm_def, TauCeti.prefixSum_of_le hs, TauCeti.sum_decSort]

theorem topSNorm_triangle (s : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    topSNorm s (x + y) ≤ topSNorm s x + topSNorm s y := by
  set m := min s n
  have hmn : m ≤ n := min_le_right s n
  have hms : m ≤ s := min_le_left s n
  have heq : ∀ z : EuclideanSpace ℝ (Fin n), topSNorm s z = topSNorm m z := by
    intro z
    by_cases hsn : s ≤ n
    · simp [m, min_eq_left hsn]
    · simp only [m, min_eq_right (by omega : n ≤ s)]
      rw [topSNorm_of_le (by omega), topSNorm_of_le le_rfl]
  rw [heq (x + y), heq x, heq y]
  obtain ⟨S, hScard, hSsum⟩ := exists_finset_sum_abs_eq_topSNorm hmn (x + y)
  rw [← hSsum]
  calc ∑ i ∈ S, |(x + y).ofLp i|
      ≤ ∑ i ∈ S, (|x.ofLp i| + |y.ofLp i|) :=
        Finset.sum_le_sum fun i _ ↦ abs_add_le (x.ofLp i) (y.ofLp i)
    _ = ∑ i ∈ S, |x.ofLp i| + ∑ i ∈ S, |y.ofLp i| := Finset.sum_add_distrib
    _ ≤ topSNorm m x + topSNorm m y :=
        add_le_add (sum_abs_le_topSNorm m x hScard.le) (sum_abs_le_topSNorm m y hScard.le)

theorem topSNorm_smul (s : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    topSNorm s (c • x) = |c| * topSNorm s x := by
  rw [topSNorm_def, topSNorm_def]
  have hfun : (fun i : Fin n ↦ |(c • x).ofLp i|) = fun i ↦ |c| * |x.ofLp i| := by
    ext i; simp [abs_mul]
  rw [hfun, TauCeti.decSort_const_mul (abs_nonneg c), TauCeti.prefixSum_def, TauCeti.prefixSum_def,
    ← Finset.mul_sum]

theorem convexOn_topSNorm (s : ℕ) :
    ConvexOn ℝ Set.univ (topSNorm (n := n) s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc topSNorm s (a • x + b • y)
      ≤ topSNorm s (a • x) + topSNorm s (b • y) := topSNorm_triangle s _ _
    _ = |a| * topSNorm s x + |b| * topSNorm s y := by rw [topSNorm_smul, topSNorm_smul]
    _ = a * topSNorm s x + b * topSNorm s y := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]

theorem lipschitzWith_topSNorm (s : ℕ) :
    LipschitzWith (Real.toNNReal (Real.sqrt n)) (topSNorm (n := n) s) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg n)]
  have hdiff : ∀ u v : EuclideanSpace ℝ (Fin n),
      topSNorm s u - topSNorm s v ≤ Real.sqrt n * ‖u - v‖ := by
    intro u v
    have htri : topSNorm s u ≤ topSNorm s (u - v) + topSNorm s v := by
      simpa [sub_add_cancel] using topSNorm_triangle s (u - v) v
    have hl1 : ∑ i : Fin n, |(u - v).ofLp i| ≤ Real.sqrt n * ‖u - v‖ := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun i ↦ |(u - v).ofLp i|) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sq_abs] at hcs
      rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _), mul_comm] at hcs
      exact hcs
    linarith [topSNorm_le_l1 s (u - v)]
  rw [abs_sub_le_iff]
  exact ⟨hdiff x y, by simpa [norm_sub_rev] using hdiff y x⟩

end TopSNorm

section Blocks

variable {n k : ℕ}

/-- Working-set family `Π_n^k` of all `k`-element index subsets of `Fin n`. -/
def workingSets (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard k (Finset.univ : Finset (Fin n))

theorem workingSets_def (n k : ℕ) :
    workingSets n k = Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
  rw [workingSets]

@[simp]
theorem mem_workingSets_iff {B : Finset (Fin n)} :
    B ∈ workingSets n k ↔ B.card = k := by
  simp [workingSets]

@[simp]
theorem card_workingSets (n k : ℕ) :
    (workingSets n k).card = Nat.choose n k := by
  simp [workingSets]

/-- Canonical sorted enumeration `Fin k ↪ Fin n` of a working set `B ∈ Π_n^k`. -/
def blockIdx (B : Finset (Fin n)) (hB : B.card = k) : Fin k ↪ Fin n :=
  (B.orderEmbOfFin hB).toEmbedding

theorem blockIdx_def (B : Finset (Fin n)) (hB : B.card = k) :
    blockIdx B hB = (B.orderEmbOfFin hB).toEmbedding := by
  rw [blockIdx]

@[simp]
theorem blockIdx_mem (B : Finset (Fin n)) (hB : B.card = k) (i : Fin k) :
    blockIdx B hB i ∈ B := by
  rw [blockIdx_def]
  exact B.orderEmbOfFin_mem hB i

theorem blockIdx_injective (B : Finset (Fin n)) (hB : B.card = k) :
    Function.Injective (blockIdx B hB) :=
  (blockIdx B hB).injective

theorem exists_blockIdx_eq_of_mem {B : Finset (Fin n)} (hB : B.card = k)
    {j : Fin n} (hj : j ∈ B) : ∃ i : Fin k, blockIdx B hB i = j := by
  rw [blockIdx_def]
  have hmem : j ∈ Set.range (B.orderEmbOfFin hB) := by
    rw [Finset.range_orderEmbOfFin]
    exact hj
  exact hmem

/-- Lifting matrix `U_B ∈ ℝ^{n × k}` with `[U_B]_{ji} = 1` if `B_i = j` and `0` otherwise. -/
def blockLift (B : Finset (Fin n)) (hB : B.card = k) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun j i ↦ if blockIdx B hB i = j then 1 else 0

theorem blockLift_apply (B : Finset (Fin n)) (hB : B.card = k) (j : Fin n) (i : Fin k) :
    blockLift B hB j i = if blockIdx B hB i = j then 1 else 0 := by
  rw [blockLift, Matrix.of_apply]

/-- Principal submatrix `Q_{BB} = U_Bᵀ Q U_B ∈ ℝ^{k × k}`. -/
def blockSubmatrix (Q : Matrix (Fin n) (Fin n) ℝ) (B : Finset (Fin n)) (hB : B.card = k) :
    Matrix (Fin k) (Fin k) ℝ :=
  (blockLift B hB)ᵀ * Q * blockLift B hB

theorem blockSubmatrix_def (Q : Matrix (Fin n) (Fin n) ℝ) (B : Finset (Fin n))
    (hB : B.card = k) :
    blockSubmatrix Q B hB = (blockLift B hB)ᵀ * Q * blockLift B hB := by
  rw [blockSubmatrix]

theorem blockSubmatrix_apply (Q : Matrix (Fin n) (Fin n) ℝ) (B : Finset (Fin n))
    (hB : B.card = k) (a b : Fin k) :
    blockSubmatrix Q B hB a b = Q (blockIdx B hB a) (blockIdx B hB b) := by
  simp only [blockSubmatrix_def, Matrix.mul_apply, Matrix.transpose_apply, blockLift_apply]
  have h1 : ∀ c : Fin n, (∑ x : Fin n,
      (if blockIdx B hB a = x then (1 : ℝ) else 0) * Q x c) = Q (blockIdx B hB a) c := fun c ↦ by
    rw [Finset.sum_eq_single (blockIdx B hB a)]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single (blockIdx B hB b)]
  · simp
  · intro x _ hx; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lifted block Hessian matrix `H_+ = U_B U_Bᵀ Q U_B U_Bᵀ + θ I_n`. -/
def blockProjMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (B : Finset (Fin n))
    (hB : B.card = k) : Matrix (Fin n) (Fin n) ℝ :=
  blockLift B hB * (blockLift B hB)ᵀ * Q * (blockLift B hB * (blockLift B hB)ᵀ) +
    θ • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem blockProjMatrix_def (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (B : Finset (Fin n))
    (hB : B.card = k) :
    blockProjMatrix Q θ B hB =
      blockLift B hB * (blockLift B hB)ᵀ * Q * (blockLift B hB * (blockLift B hB)ᵀ) +
        θ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [blockProjMatrix]

/-- Lifting map `U_B : ℝ^k → ℝ^n` sending `d_B` to `U_B d_B` supported on `B`. -/
def blockLiftVec (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (blockLift B hB *ᵥ d.ofLp)

theorem blockLiftVec_def (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) :
    blockLiftVec B hB d = WithLp.toLp 2 (blockLift B hB *ᵥ d.ofLp) := by
  rw [blockLiftVec]

@[simp]
theorem blockLiftVec_apply_blockIdx (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (blockLiftVec B hB d).ofLp (blockIdx B hB i) = d.ofLp i := by
  simp only [blockLiftVec_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, blockLift_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [(blockIdx_injective B hB).ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp]
theorem blockLiftVec_apply_of_notMem (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) {j : Fin n} (hj : j ∉ B) :
    (blockLiftVec B hB d).ofLp j = 0 := by
  simp only [blockLiftVec_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, blockLift_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : blockIdx B hB i ≠ j := fun h ↦ hj (h ▸ blockIdx_mem B hB i)
  simp [hne]

@[simp]
theorem blockLiftVec_zero (B : Finset (Fin n)) (hB : B.card = k) :
    blockLiftVec B hB (0 : EuclideanSpace ℝ (Fin k)) = 0 := by
  ext j; simp [blockLiftVec_def]

theorem blockLiftVec_add (B : Finset (Fin n)) (hB : B.card = k)
    (d₁ d₂ : EuclideanSpace ℝ (Fin k)) :
    blockLiftVec B hB (d₁ + d₂) = blockLiftVec B hB d₁ + blockLiftVec B hB d₂ := by
  ext j; simp [blockLiftVec_def, Matrix.mulVec_add]

theorem blockLiftVec_smul (B : Finset (Fin n)) (hB : B.card = k)
    (c : ℝ) (d : EuclideanSpace ℝ (Fin k)) :
    blockLiftVec B hB (c • d) = c • blockLiftVec B hB d := by
  ext j; simp [blockLiftVec_def, Matrix.mulVec_smul]

/-- Restriction map `U_Bᵀ : ℝ^n → ℝ^k` sending `x` to `x_B = U_Bᵀ x`. -/
def blockRestrVec (B : Finset (Fin n)) (hB : B.card = k)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((blockLift B hB)ᵀ *ᵥ x.ofLp)

theorem blockRestrVec_def (B : Finset (Fin n)) (hB : B.card = k)
    (x : EuclideanSpace ℝ (Fin n)) :
    blockRestrVec B hB x = WithLp.toLp 2 ((blockLift B hB)ᵀ *ᵥ x.ofLp) := by
  rw [blockRestrVec]

@[simp]
theorem blockRestrVec_apply (B : Finset (Fin n)) (hB : B.card = k)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    (blockRestrVec B hB x).ofLp i = x.ofLp (blockIdx B hB i) := by
  simp only [blockRestrVec_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, blockLift_apply]
  rw [Finset.sum_eq_single (blockIdx B hB i)]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem blockRestrVec_blockLiftVec (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) :
    blockRestrVec B hB (blockLiftVec B hB d) = d := by
  ext i; simp

@[simp]
theorem blockLiftVec_blockRestrVec_apply (B : Finset (Fin n)) (hB : B.card = k)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (blockLiftVec B hB (blockRestrVec B hB x)).ofLp j = if j ∈ B then x.ofLp j else 0 := by
  by_cases hj : j ∈ B
  · obtain ⟨i, rfl⟩ := exists_blockIdx_eq_of_mem hB hj
    simp [hj]
  · simp [hj]

@[simp]
theorem inner_blockLiftVec_left (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪blockLiftVec B hB d, y⟫_ℝ = ⟪d, blockRestrVec B hB y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockRestrVec_apply]
  calc ∑ j : Fin n, y.ofLp j * (blockLiftVec B hB d).ofLp j
      = ∑ j ∈ B, y.ofLp j * (blockLiftVec B hB d).ofLp j := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        intro j _ hj; simp [hj]
    _ = ∑ i : Fin k, y.ofLp (blockIdx B hB i) *
          (blockLiftVec B hB d).ofLp (blockIdx B hB i) := by
        refine (Finset.sum_bij (fun i _ ↦ blockIdx B hB i)
          (fun i _ ↦ blockIdx_mem B hB i)
          (fun _ _ _ _ h ↦ blockIdx_injective B hB h)
          (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
        obtain ⟨i, rfl⟩ := exists_blockIdx_eq_of_mem hB hj
        exact ⟨i, Finset.mem_univ i, rfl⟩
    _ = ∑ i : Fin k, y.ofLp (blockIdx B hB i) * d.ofLp i := by simp

@[simp]
theorem inner_blockLiftVec_right (B : Finset (Fin n)) (hB : B.card = k)
    (y : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ (Fin k)) :
    ⟪y, blockLiftVec B hB d⟫_ℝ = ⟪blockRestrVec B hB y, d⟫_ℝ := by
  rw [real_inner_comm, inner_blockLiftVec_left, real_inner_comm]

theorem inner_blockLiftVec_blockLiftVec (B : Finset (Fin n)) (hB : B.card = k)
    (d₁ d₂ : EuclideanSpace ℝ (Fin k)) :
    ⟪blockLiftVec B hB d₁, blockLiftVec B hB d₂⟫_ℝ = ⟪d₁, d₂⟫_ℝ := by
  simp

@[simp]
theorem norm_sq_blockLiftVec (B : Finset (Fin n)) (hB : B.card = k)
    (d : EuclideanSpace ℝ (Fin k)) :
    ‖blockLiftVec B hB d‖ ^ 2 = ‖d‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_blockLiftVec_blockLiftVec]

@[simp]
theorem quadForm_blockSubmatrix (Q : Matrix (Fin n) (Fin n) ℝ) (B : Finset (Fin n))
    (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) :
    quadForm (blockSubmatrix Q B hB) d = quadForm Q (blockLiftVec B hB d) := by
  simp only [quadForm_eq_sum, blockSubmatrix_apply]
  have hrow : ∀ a : Fin n,
      (∑ b : Fin n, (blockLiftVec B hB d).ofLp a * Q a b * (blockLiftVec B hB d).ofLp b) =
        ∑ b ∈ B, (blockLiftVec B hB d).ofLp a * Q a b * (blockLiftVec B hB d).ofLp b := by
    intro a
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    intro b _ hb; simp [hb]
  simp_rw [hrow]
  rw [← Finset.sum_subset (Finset.subset_univ B)
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])]
  refine Finset.sum_bij (fun i _ ↦ blockIdx B hB i)
    (fun i _ ↦ blockIdx_mem B hB i)
    (fun _ _ _ _ h ↦ blockIdx_injective B hB h)
    (fun a ha ↦ let ⟨i, hi⟩ := exists_blockIdx_eq_of_mem hB ha; ⟨i, Finset.mem_univ i, hi⟩)
    fun i _ ↦ ?_
  refine Finset.sum_bij (fun j _ ↦ blockIdx B hB j)
    (fun j _ ↦ blockIdx_mem B hB j)
    (fun _ _ _ _ h ↦ blockIdx_injective B hB h)
    (fun b hb ↦ let ⟨j, hj⟩ := exists_blockIdx_eq_of_mem hB hb; ⟨j, Finset.mem_univ j, hj⟩)
    fun j _ ↦ by simp

theorem quadForm_blockProjMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (B : Finset (Fin n)) (hB : B.card = k) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (blockProjMatrix Q θ B hB) x =
      quadForm (blockSubmatrix Q B hB) (blockRestrVec B hB x) + θ * ‖x‖ ^ 2 := by
  rw [blockProjMatrix_def, quadForm_add_matrix, quadForm_smul_matrix, quadForm_one]
  congr 1
  have hmul : blockLift B hB * (blockLift B hB)ᵀ * Q * (blockLift B hB * (blockLift B hB)ᵀ) =
      blockLift B hB * blockSubmatrix Q B hB * (blockLift B hB)ᵀ := by
    simp only [blockSubmatrix_def, Matrix.mul_assoc]
  rw [hmul, quadForm_def]
  have h1 : (blockLift B hB * blockSubmatrix Q B hB * (blockLift B hB)ᵀ) *ᵥ x.ofLp =
      blockLift B hB *ᵥ (blockSubmatrix Q B hB *ᵥ (blockRestrVec B hB x).ofLp) := by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, blockRestrVec_def, WithLp.ofLp_toLp]
  rw [h1]
  have h2 : ∀ y : EuclideanSpace ℝ (Fin k),
      x.ofLp ⬝ᵥ (blockLift B hB *ᵥ y.ofLp) = (blockRestrVec B hB x).ofLp ⬝ᵥ y.ofLp := by
    intro y
    have hinner := inner_blockLiftVec_right B hB x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, blockLiftVec_def,
      dotProduct] at hinner ⊢
    simpa [mul_comm] using hinner
  exact h2 (WithLp.toLp 2 (blockSubmatrix Q B hB *ᵥ (blockRestrVec B hB x).ofLp))

end Blocks

section ProblemAndOptimality

variable {n k : ℕ}

/-- Coordinate-wise separable regularizer `h(x) = ∑_{i=1}^n h_i(x_i)`. -/
noncomputable def sepFun (hCoord : Fin n → ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ∑ i : Fin n, hCoord i (x.ofLp i)

theorem sepFun_def (hCoord : Fin n → ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    sepFun hCoord x = ∑ i : Fin n, hCoord i (x.ofLp i) := by rw [sepFun]

theorem sepFun_ne_bot {hCoord : Fin n → ℝ → EReal}
    (hbot : ∀ i t, hCoord i t ≠ ⊥) (x : EuclideanSpace ℝ (Fin n)) :
    sepFun hCoord x ≠ ⊥ := by
  classical
  rw [sepFun_def]
  exact Finset.sum_induction (fun i ↦ hCoord i (x.ofLp i)) (· ≠ ⊥)
    (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (by simp) fun i _ ↦ hbot i (x.ofLp i)

theorem sepFun_ne_top_iff {hCoord : Fin n → ℝ → EReal}
    (hbot : ∀ i t, hCoord i t ≠ ⊥) {x : EuclideanSpace ℝ (Fin n)} :
    sepFun hCoord x ≠ ⊤ ↔ ∀ i : Fin n, hCoord i (x.ofLp i) ≠ ⊤ := by
  classical
  rw [sepFun_def]
  refine ⟨fun htop i hi ↦ htop ?_, fun hne ↦ Finset.sum_induction
    (fun i ↦ hCoord i (x.ofLp i)) (· ≠ ⊤)
    (fun _ _ ha hb ↦ EReal.add_ne_top ha hb) (by simp) fun i _ ↦ hne i⟩
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ hCoord j (x.ofLp j)) (Finset.mem_univ i), hi]
  exact EReal.top_add_of_ne_bot (Finset.sum_induction (fun j ↦ hCoord j (x.ofLp j)) (· ≠ ⊥)
    (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (by simp) fun j _ ↦ hbot j (x.ofLp j))

theorem sepFun_eq_top_iff {hCoord : Fin n → ℝ → EReal}
    (hbot : ∀ i t, hCoord i t ≠ ⊥) {x : EuclideanSpace ℝ (Fin n)} :
    sepFun hCoord x = ⊤ ↔ ∃ i : Fin n, hCoord i (x.ofLp i) = ⊤ := by
  simpa only [ne_eq, not_forall, not_not] using (sepFun_ne_top_iff hbot (x := x)).not

/-- Feasible set `Ω = {x | u(x) = 0}` defined by the constraint function `u`. -/
def feasibleSet (u : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | u x = 0}

theorem feasibleSet_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    feasibleSet u = {x | u x = 0} := by rw [feasibleSet]

@[simp]
theorem mem_feasibleSet_iff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet u ↔ u x = 0 := by
  rw [feasibleSet_def]; rfl

/-- Total objective `F(x) = f(x) + h(x) + g(x)` in Problem (1). -/
noncomputable def objectiveFun (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (f x : EReal) + sepFun hCoord x + (g x : EReal)

theorem objectiveFun_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    objectiveFun f hCoord g x = (f x : EReal) + sepFun hCoord x + (g x : EReal) := by
  rw [objectiveFun]

/-- Coordinate-wise `Q`-Lipschitz gradient upper bound on `Ω`. -/
def HasBlockLipGrad (f : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2 : ℝ) * quadForm Q (y - x)

theorem hasBlockLipGrad_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    HasBlockLipGrad f Q Ω ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2 : ℝ) * quadForm Q (y - x) := by
  rw [HasBlockLipGrad]

/-- Global `Q`-Lipschitz gradient upper bound on all of `ℝ^n` (used in block surrogate bounds). -/
def HasGlobalLipGrad (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n),
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2 : ℝ) * quadForm Q (y - x)

theorem hasGlobalLipGrad_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    HasGlobalLipGrad f Q ↔
      ∀ x y : EuclideanSpace ℝ (Fin n),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2 : ℝ) * quadForm Q (y - x) := by
  rw [HasGlobalLipGrad]

theorem HasGlobalLipGrad.hasBlockLipGrad {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hf : HasGlobalLipGrad f Q)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    HasBlockLipGrad f Q Ω :=
  fun x _ y _ ↦ hf x y

/-- Standing assumptions (i)–(v) of Problem (1) (`eq:problem original`, Section 1). -/
structure IsStructuredProblem (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Prop where
  h_ne_bot : ∀ i t, hCoord i t ≠ ⊥
  f_convex : ConvexOn ℝ Set.univ f
  f_c1 : ContDiff ℝ 1 f
  f_lip : HasBlockLipGrad f Q (feasibleSet u)
  h_convex : ∀ i : Fin n, Convex ℝ {p : ℝ × ℝ | hCoord i p.1 ≤ (p.2 : EReal)}
  g_concave : ConcaveOn ℝ Set.univ g

/-- Concave superdifferential `∂g(x) = -∂(-g)(x)` via `TauCeti.subdifferential`. -/
noncomputable def concaveSuperdiff (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {sg | -sg ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ ((-g z : ℝ) : EReal)) x}

theorem concaveSuperdiff_def (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    concaveSuperdiff g x = {sg | -sg ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ ((-g z : ℝ) : EReal)) x} := by
  rw [concaveSuperdiff]

@[simp]
theorem mem_concaveSuperdiff_iff {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x sg : EuclideanSpace ℝ (Fin n)} :
    sg ∈ concaveSuperdiff g x ↔ ∀ y : EuclideanSpace ℝ (Fin n),
      g y ≤ g x + ⟪sg, y - x⟫_ℝ := by
  simp only [concaveSuperdiff_def, Set.mem_ofPred_eq, TauCeti.mem_subdifferential_coe_iff,
    innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  constructor <;> intro h y <;> linarith [h y]

/-- Convex subdifferential `∂h(x)` of `sepFun hCoord` at `x`. -/
noncomputable def sepSubdiff (hCoord : Fin n → ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (sepFun hCoord) x

theorem sepSubdiff_def (hCoord : Fin n → ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    sepSubdiff hCoord x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (sepFun hCoord) x := by
  rw [sepSubdiff]

/-- Critical point condition `0 ∈ ∇f(x) + ∂h(x) + ∂g(x) + ∂I_Ω(x)` (Section 5, L537–540),
using `VariationalAnalysis.innerLimitingNormalCone` for `∂I_Ω(x)`. -/
def IsCriticalPoint (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
    (g u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ feasibleSet u ∧ sepFun hCoord x ≠ ⊤ ∧ (∀ i t, hCoord i t ≠ ⊥) ∧
    ∃ sh ∈ sepSubdiff hCoord x, ∃ sg ∈ concaveSuperdiff g x,
      ∃ v ∈ VariationalAnalysis.innerLimitingNormalCone (feasibleSet u) x,
        gradient f x + sh + sg + v = 0

theorem isCriticalPoint_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
    (g u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint f hCoord g u x ↔
      x ∈ feasibleSet u ∧ sepFun hCoord x ≠ ⊤ ∧ (∀ i t, hCoord i t ≠ ⊥) ∧
        ∃ sh ∈ sepSubdiff hCoord x, ∃ sg ∈ concaveSuperdiff g x,
          ∃ v ∈ VariationalAnalysis.innerLimitingNormalCone (feasibleSet u) x,
            gradient f x + sh + sg + v = 0 := by
  rw [IsCriticalPoint]

/-- Smooth Lipschitz quadratic surrogate `S_B(x, d_B)`. -/
noncomputable def surrogateS (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) : ℝ :=
  f x + ⟪blockLiftVec B hB d, gradient f x⟫_ℝ +
    (1 / 2 : ℝ) * quadForm (blockSubmatrix Q B hB) d

theorem surrogateS_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) :
    surrogateS f Q x B hB d =
      f x + ⟪blockLiftVec B hB d, gradient f x⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (blockSubmatrix Q B hB) d := by
  rw [surrogateS]

@[simp]
theorem surrogateS_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) :
    surrogateS f Q x B hB 0 = f x := by
  simp [surrogateS_def]

/-- BCD-g block subproblem surrogate `M_B(x, d_B)` (`eq:plb:subproblem`). -/
noncomputable def surrogateM (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) : EReal :=
  (surrogateS f Q x B hB d : EReal) + sepFun hCoord (x + blockLiftVec B hB d) +
    (g (x + blockLiftVec B hB d) : EReal) + (((θ / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal)

theorem surrogateM_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) :
    surrogateM f hCoord g Q θ x B hB d =
      (surrogateS f Q x B hB d : EReal) + sepFun hCoord (x + blockLiftVec B hB d) +
        (g (x + blockLiftVec B hB d) : EReal) + (((θ / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal) := by
  rw [surrogateM]

@[simp]
theorem surrogateM_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) :
    surrogateM f hCoord g Q θ x B hB 0 = objectiveFun f hCoord g x := by
  simp [surrogateM_def, objectiveFun_def]

/-- Concave linearization surrogate `G_B(x, d_B)` for `g` (`eq:plb:subproblemlocal`). -/
noncomputable def surrogateG (g : EuclideanSpace ℝ (Fin n) → ℝ) (x sg : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) : ℝ :=
  g x + ⟪blockLiftVec B hB d, sg⟫_ℝ

theorem surrogateG_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (x sg : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) :
    surrogateG g x sg B hB d = g x + ⟪blockLiftVec B hB d, sg⟫_ℝ := by
  rw [surrogateG]

@[simp]
theorem surrogateG_zero (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x sg : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n)) (hB : B.card = k) :
    surrogateG g x sg B hB 0 = g x := by
  simp [surrogateG_def]

/-- BCD-l-`k` convexified block subproblem surrogate `N_B(x, d_B)`. -/
noncomputable def surrogateN (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (x sg : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) : EReal :=
  (surrogateS f Q x B hB d : EReal) + sepFun hCoord (x + blockLiftVec B hB d) +
    (surrogateG g x sg B hB d : EReal) + (((θ / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal)

theorem surrogateN_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (x sg : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)) :
    surrogateN f hCoord g Q θ x sg B hB d =
      (surrogateS f Q x B hB d : EReal) + sepFun hCoord (x + blockLiftVec B hB d) +
        (surrogateG g x sg B hB d : EReal) + (((θ / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal) := by
  rw [surrogateN]

@[simp]
theorem surrogateN_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (x sg : EuclideanSpace ℝ (Fin n))
    (B : Finset (Fin n)) (hB : B.card = k) :
    surrogateN f hCoord g Q θ x sg B hB 0 = objectiveFun f hCoord g x := by
  simp [surrogateN_def, objectiveFun_def]

/-- Coordinate-wise stationary (CWS) point for block size `k` (`defition:cws`, L545–548). -/
def IsCWSPoint (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
    (g u : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (θ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ feasibleSet u ∧ sepFun hCoord x ≠ ⊤ ∧
    ∀ (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)),
      x + blockLiftVec B hB d ∈ feasibleSet u →
        surrogateM f hCoord g Q θ x B hB 0 ≤ surrogateM f hCoord g Q θ x B hB d

theorem isCWSPoint_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
    (g u : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (θ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCWSPoint f hCoord g u Q θ k x ↔
      x ∈ feasibleSet u ∧ sepFun hCoord x ≠ ⊤ ∧
        ∀ (B : Finset (Fin n)) (hB : B.card = k) (d : EuclideanSpace ℝ (Fin k)),
          x + blockLiftVec B hB d ∈ feasibleSet u →
            surrogateM f hCoord g Q θ x B hB 0 ≤ surrogateM f hCoord g Q θ x B hB d := by
  rw [IsCWSPoint]

/-- Locally `ρ`-bounded nonconvexity (`defition:rho`, L553–555). -/
def IsLocallyRhoBounded (z : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), ∀ sg : EuclideanSpace ℝ (Fin n),
    innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff z x →
      ∀ y : EuclideanSpace ℝ (Fin n),
        z x ≤ z y + ⟪sg, x - y⟫_ℝ + (ρ / 2 : ℝ) * ‖x - y‖ ^ 2

theorem isLocallyRhoBounded_iff {z : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} :
    IsLocallyRhoBounded z ρ ↔
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ sg : EuclideanSpace ℝ (Fin n),
        innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff z x →
          ∀ y : EuclideanSpace ℝ (Fin n),
            z x ≤ z y + ⟪sg, x - y⟫_ℝ + (ρ / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [IsLocallyRhoBounded]

/-- Globally `(ρ, ε)`-bounded nonconvexity (Section 6, L607–609). -/
def IsGloballyRhoEpsBounded (z : EuclideanSpace ℝ (Fin n) → ℝ) (ρ ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ x : EuclideanSpace ℝ (Fin n),
    ∀ sg : EuclideanSpace ℝ (Fin n),
      innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff z x →
        ∀ y : EuclideanSpace ℝ (Fin n),
          z x ≤ z y + ⟪sg, x - y⟫_ℝ + (ρ / 2 : ℝ) * ‖x - y‖ ^ 2 + ε

theorem isGloballyRhoEpsBounded_def (z : EuclideanSpace ℝ (Fin n) → ℝ) (ρ ε : ℝ) :
    IsGloballyRhoEpsBounded z ρ ε ↔
      0 ≤ ε ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        ∀ sg : EuclideanSpace ℝ (Fin n),
          innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff z x →
            ∀ y : EuclideanSpace ℝ (Fin n),
              z x ≤ z y + ⟪sg, x - y⟫_ℝ + (ρ / 2 : ℝ) * ‖x - y‖ ^ 2 + ε := by
  rw [IsGloballyRhoEpsBounded]

end ProblemAndOptimality

section Applications

variable {m n : ℕ}

/-- Coordinate indicator `I_{≥ 0}(t)` (Section 2.1–2.2). -/
noncomputable def nonnegIndicatorCoord (t : ℝ) : EReal :=
  @ite EReal (0 ≤ t) (Classical.propDecidable _) 0 ⊤

theorem nonnegIndicatorCoord_def (t : ℝ) :
    nonnegIndicatorCoord t = @ite EReal (0 ≤ t) (Classical.propDecidable _) 0 ⊤ := by
  rw [nonnegIndicatorCoord]

@[simp]
theorem nonnegIndicatorCoord_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    nonnegIndicatorCoord t = 0 := by
  rw [nonnegIndicatorCoord_def, ite_eq_left_iff]
  exact fun h ↦ absurd ht h

@[simp]
theorem nonnegIndicatorCoord_of_neg {t : ℝ} (ht : t < 0) :
    nonnegIndicatorCoord t = ⊤ := by
  rw [nonnegIndicatorCoord_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le.2 ht)

theorem nonnegIndicatorCoord_ne_bot (t : ℝ) : nonnegIndicatorCoord t ≠ ⊥ := by
  by_cases ht : 0 ≤ t
  · simp [ht]
  · simp [not_le.1 ht]

/-- Coordinate indicator `I_{[-1, 1]}(t)` (Section 2.3). -/
noncomputable def boxIndicatorCoord (t : ℝ) : EReal :=
  @ite EReal (-1 ≤ t ∧ t ≤ 1) (Classical.propDecidable _) 0 ⊤

theorem boxIndicatorCoord_def (t : ℝ) :
    boxIndicatorCoord t = @ite EReal (-1 ≤ t ∧ t ≤ 1) (Classical.propDecidable _) 0 ⊤ := by
  rw [boxIndicatorCoord]

@[simp]
theorem boxIndicatorCoord_of_mem {t : ℝ} (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) :
    boxIndicatorCoord t = 0 := by
  rw [boxIndicatorCoord_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨ht₁, ht₂⟩ h

@[simp]
theorem boxIndicatorCoord_of_notMem {t : ℝ} (ht : ¬(-1 ≤ t ∧ t ≤ 1)) :
    boxIndicatorCoord t = ⊤ := by
  rw [boxIndicatorCoord_def]
  split_ifs
  rfl

theorem boxIndicatorCoord_ne_bot (t : ℝ) : boxIndicatorCoord t ≠ ⊥ := by
  by_cases ht : -1 ≤ t ∧ t ≤ 1
  · simp [ht.1, ht.2]
  · simp [ht]

/-- Feasible constraint function `u(x) = ∑ |x_i| - 1` for Sparse Index Tracking (Section 2.1). -/
def sitConstraint (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, |x.ofLp i|) - 1

theorem sitConstraint_def (x : EuclideanSpace ℝ (Fin n)) :
    sitConstraint x = (∑ i : Fin n, |x.ofLp i|) - 1 := by rw [sitConstraint]

/-- SIT feasible set `{x | x ≥ 0 ∧ ∑ x_i = 1}` (Section 2.1, 9.1). -/
def sitFeasible (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, 0 ≤ x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = 1}

theorem sitFeasible_def (n : ℕ) :
    sitFeasible n = {x | (∀ i : Fin n, 0 ≤ x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = 1} := by
  rw [sitFeasible]

@[simp]
theorem mem_sitFeasible_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sitFeasible n ↔ (∀ i : Fin n, 0 ≤ x.ofLp i) ∧ ∑ i : Fin n, x.ofLp i = 1 := by
  rw [sitFeasible_def]; rfl

theorem sitFeasible_subset_feasibleSet {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sitFeasible n) : x ∈ feasibleSet sitConstraint := by
  rw [mem_feasibleSet_iff, sitConstraint_def, sub_eq_zero]
  calc ∑ i : Fin n, |x.ofLp i| = ∑ i : Fin n, x.ofLp i :=
        Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx.1 i)
    _ = 1 := hx.2

/-- Separable `hCoord` for SIT (`plb:app:topk`, L330). -/
noncomputable def sitHCoord (_ : Fin n) (t : ℝ) : EReal :=
  nonnegIndicatorCoord t

theorem sitHCoord_def (i : Fin n) (t : ℝ) :
    sitHCoord i t = nonnegIndicatorCoord t := by rw [sitHCoord]

@[simp]
theorem sepFun_sitHCoord_ne_top_iff {x : EuclideanSpace ℝ (Fin n)} :
    sepFun (sitHCoord (n := n)) x ≠ ⊤ ↔ ∀ i, 0 ≤ x.ofLp i := by
  rw [sepFun_ne_top_iff (fun i t ↦ by rw [sitHCoord_def]; exact nonnegIndicatorCoord_ne_bot t)]
  refine ⟨fun h i ↦ ?_, fun h i ↦ by rw [sitHCoord_def, nonnegIndicatorCoord_of_nonneg (h i)]; simp⟩
  by_contra hlt
  have h1 := h i
  rw [sitHCoord_def, nonnegIndicatorCoord_of_neg (not_le.1 hlt)] at h1
  exact h1 rfl

@[simp]
theorem sepFun_sitHCoord_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    sepFun (sitHCoord (n := n)) x = 0 ↔ ∀ i, 0 ≤ x.ofLp i := by
  refine ⟨fun h ↦ sepFun_sitHCoord_ne_top_iff.1 (by simp [h]), fun h ↦ ?_⟩
  rw [sepFun_def]
  simp [sitHCoord_def, h]

/-- Separable `hCoord` for NNSPCA (`plb:app:nnspca2`, L338 / `pbl:greedy:nnpca`, L954). -/
noncomputable def nnspcaHCoord (lam : ℝ) (_ : Fin n) (t : ℝ) : EReal :=
  nonnegIndicatorCoord t + ((lam * t : ℝ) : EReal)

theorem nnspcaHCoord_def (lam : ℝ) (i : Fin n) (t : ℝ) :
    nnspcaHCoord lam i t = nonnegIndicatorCoord t + ((lam * t : ℝ) : EReal) := by
  rw [nnspcaHCoord]

@[simp]
theorem sepFun_nnspcaHCoord_ne_top_iff {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    sepFun (nnspcaHCoord (n := n) lam) x ≠ ⊤ ↔ ∀ i, 0 ≤ x.ofLp i := by
  have hbot : ∀ i : Fin n, ∀ t : ℝ, nnspcaHCoord lam i t ≠ ⊥ := fun i t ↦ by
    rw [nnspcaHCoord_def]
    exact EReal.add_ne_bot_iff.2 ⟨nonnegIndicatorCoord_ne_bot t, EReal.coe_ne_bot _⟩
  rw [sepFun_ne_top_iff hbot]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · by_contra hlt
    have h1 := h i
    rw [nnspcaHCoord_def, nonnegIndicatorCoord_of_neg (not_le.1 hlt), EReal.top_add_coe] at h1
    exact h1 rfl
  · rw [nnspcaHCoord_def, nonnegIndicatorCoord_of_nonneg (h i), zero_add]
    exact EReal.coe_ne_top _

/-- Separable `hCoord` for DCPB1 and DCPB2 (`plb:app:bin2`, `plb:app:bin3`). -/
noncomputable def dcpbHCoord (_ : Fin n) (t : ℝ) : EReal :=
  boxIndicatorCoord t

theorem dcpbHCoord_def (i : Fin n) (t : ℝ) :
    dcpbHCoord i t = boxIndicatorCoord t := by rw [dcpbHCoord]

@[simp]
theorem sepFun_dcpbHCoord_ne_top_iff {x : EuclideanSpace ℝ (Fin n)} :
    sepFun (dcpbHCoord (n := n)) x ≠ ⊤ ↔ ∀ i, -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := by
  have hbot : ∀ i : Fin n, ∀ t : ℝ, dcpbHCoord i t ≠ ⊥ := fun i t ↦ by
    rw [dcpbHCoord_def]; exact boxIndicatorCoord_ne_bot t
  rw [sepFun_ne_top_iff hbot]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · by_contra hnot
    have h1 := h i
    rw [dcpbHCoord_def, boxIndicatorCoord_of_notMem hnot] at h1
    exact h1 rfl
  · rw [dcpbHCoord_def, boxIndicatorCoord_of_mem (h i).1 (h i).2]
    simp

/-- Linear equality constraint `u(x) = xᵀ 1_n - c` for DCPB1 and DCPB2. -/
noncomputable def linearSumConstraint (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, onesVec n⟫_ℝ - c

theorem linearSumConstraint_def (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearSumConstraint c x = ⟪x, onesVec n⟫_ℝ - c := by rw [linearSumConstraint]

@[simp]
theorem linearSumConstraint_eq_zero_iff {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    linearSumConstraint c x = 0 ↔ ∑ i : Fin n, x.ofLp i = c := by
  simp only [linearSumConstraint_def, sub_eq_zero, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, onesVec_apply, one_mul]

theorem mem_feasibleSet_linearSumConstraint_iff {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet (linearSumConstraint c) ↔ ∑ i : Fin n, x.ofLp i = c := by
  simp [mem_feasibleSet_iff]

/-- Least-squares objective `f(x) = 1/2 ‖A x - y‖_2^2`. -/
noncomputable def leastSquaresObj (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - y‖ ^ 2

theorem leastSquaresObj_def (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresObj A y x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - y‖ ^ 2 := by
  rw [leastSquaresObj]

end Applications

end Papers.arxiv_2412_05918
