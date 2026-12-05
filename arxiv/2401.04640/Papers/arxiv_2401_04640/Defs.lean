module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Preliminaries, Block Coordinate Framework, and Standing Assumptions

This module formalizes Section 1.1 (`sec:pre`), Assumption 1 (`ass1`), Assumption 2
(`ass:qgrowth`), and Assumption 3 (`ass2`) of Chorobura and Necoara, *Coordinate descent
methods beyond smoothness and separability* (`arXiv:2401.04640`).

## Main declarations

- `BlockPartition`: block coordinate decomposition `U = [U_1, ..., U_N]` of `ℝ^n` as a column
  permutation of the identity matrix, with isometric block embeddings `embed` (`U_i`) and
  projections `proj` (`U_i^T`).
- `BlockPartition.weightedNormSq`, `BlockPartition.weightedNorm`,
  `BlockPartition.dualWeightedNormSq`, `BlockPartition.dualWeightedNorm`: weighted block norms
  `‖·‖_α` and dual weighted norms `‖·‖_α^*`.
- `weightSum`, `coordProb`: block sampling normalization `S_α` and probabilities `p_α^{(i)}`.
- `BlockPartition.IsConvexAlongCoord`, `BlockPartition.IsStrictConvexAlongCoord`: convexity
  along coordinates (`def:concor`).
- `BlockPartition.HasBlockLipschitzGradOn`, `BlockPartition.HasBlockQuadUpperOn`: block
  coordinate-wise Lipschitz gradient (`def:lip`) and quadratic descent upper bound (`lip2`).
- `lemma1_of_step_mem`, `lemma1_univ`, `lemma1_scalar`: repaired forms of Lemma 1 (`lem:1`).
- `IsSmoothApprox`, `HasFunctionalQGrowthOn`, `HasSmoothQGrowthOn`, `HasWeightedSmoothQGrowthOn`:
  Assumptions 1 (`ass1`), 2 (`ass:qgrowth`), and 3 (`ass2`).

## Source correspondence

- `Revision1-COAP.tex`, Section 1.1 (`sec:pre`, lines 244–313),
  Assumption 1 (`ass1`, lines 323–336), Assumption 2 (`ass:qgrowth`, lines 557–565),
  Assumption 3 (`ass2`, lines 828–835), Appendix (`secA1`, lines 2100–2140).

## Formalization Notes

- Lemma 1 (`lem:1`, lines 288–307) states block cocoercivity and coordinate-wise Lipschitz
  continuity on an arbitrary closed convex set `X ⊆ ℝ^n`; when block dimension `n_i ≥ 2`, the
  proof's gradient step `x - L_i⁻¹ U_i ∇r(0)` may exit `X`, and both conclusions can fail (see
  `Papers/arxiv_2401_04640/Errata.lean`). We prove the sharp repaired statements for `X = univ`,
  for scalar coordinates `n_i = 1` on arbitrary closed convex `X`, and for general `X` under
  step containment.
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace BigOperators

/-- Canonical ambient Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A decomposition `U = [U_1, ..., U_N]` of a column permutation of the `n × n` identity matrix
into `N` blocks of sizes `blockDim i` summing to `n`. -/
structure BlockPartition (n N : ℕ) where
  /-- Dimension `n_i` of the `i`-th coordinate block. -/
  blockDim : Fin N → ℕ
  /-- Column-permutation bijection identifying the disjoint union of block indices with `Fin n`. -/
  equiv : (Σ i : Fin N, Fin (blockDim i)) ≃ Fin n

namespace BlockPartition

variable {n N : ℕ} (P : BlockPartition n N)

/-- The scalar coordinate partition of `ℝ^n` into `n` blocks of dimension `1` (`U_i = e_i`). -/
def scalar (n : ℕ) : BlockPartition n n where
  blockDim := fun _ ↦ 1
  equiv :=
    { toFun := fun p ↦ p.1
      invFun := fun i ↦ ⟨i, 0⟩
      left_inv := fun ⟨i, j⟩ ↦ by
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj; rfl
      right_inv := fun _ ↦ rfl }

/-- The single-block full-space partition of `ℝ^n` (`N = 1`, `U_1 = I_n`). -/
def single (n : ℕ) : BlockPartition n 1 where
  blockDim := fun _ ↦ n
  equiv :=
    { toFun := fun p ↦ p.2
      invFun := fun k ↦ ⟨0, k⟩
      left_inv := fun ⟨i, j⟩ ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl
      right_inv := fun _ ↦ rfl }

/-- Raw block embedding `U_i : ℝ^{n_i} → ℝ^n` placing block coordinates at `P.equiv ⟨i, j⟩`. -/
noncomputable def embedFun (i : Fin N) (d : Euc (P.blockDim i)) : Euc n :=
  WithLp.toLp 2 fun k : Fin n ↦
    if h : (P.equiv.symm k).1 = i then d (h ▸ (P.equiv.symm k).2) else 0

/-- Raw block projection `U_i^T : ℝ^n → ℝ^{n_i}` extracting block `i`. -/
noncomputable def projFun (i : Fin N) (x : Euc n) : Euc (P.blockDim i) :=
  WithLp.toLp 2 fun j : Fin (P.blockDim i) ↦ x (P.equiv ⟨i, j⟩)

lemma embedFun_apply (i : Fin N) (d : Euc (P.blockDim i)) (k : Fin n) :
    P.embedFun i d k =
      if h : (P.equiv.symm k).1 = i then d (h ▸ (P.equiv.symm k).2) else 0 := rfl

lemma embedFun_apply_equiv (i : Fin N) (d : Euc (P.blockDim i)) (j : Fin (P.blockDim i)) :
    P.embedFun i d (P.equiv ⟨i, j⟩) = d j := by
  rw [embedFun_apply]
  generalize h : P.equiv.symm (P.equiv ⟨i, j⟩) = p
  have hp : p = ⟨i, j⟩ := h ▸ P.equiv.symm_apply_apply ⟨i, j⟩
  subst hp
  simp

lemma embedFun_apply_equiv_ne {i i' : Fin N} (h : i' ≠ i) (d : Euc (P.blockDim i))
    (j : Fin (P.blockDim i')) : P.embedFun i d (P.equiv ⟨i', j⟩) = 0 := by
  rw [embedFun_apply]
  have hs : P.equiv.symm (P.equiv ⟨i', j⟩) = ⟨i', j⟩ := P.equiv.symm_apply_apply ⟨i', j⟩
  simp [hs, h]

lemma projFun_apply (i : Fin N) (x : Euc n) (j : Fin (P.blockDim i)) :
    P.projFun i x j = x (P.equiv ⟨i, j⟩) := rfl

lemma inner_embedFun_left (i : Fin N) (d : Euc (P.blockDim i)) (x : Euc n) :
    ⟪P.embedFun i d, x⟫ = ⟪d, P.projFun i x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  rw [← P.equiv.sum_comp]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [embedFun_apply_equiv, projFun_apply]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [P.embedFun_apply_equiv_ne hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma norm_embedFun (i : Fin N) (d : Euc (P.blockDim i)) :
    ‖P.embedFun i d‖ = ‖d‖ := by
  have hsq : ‖P.embedFun i d‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_embedFun_left]
    congr 1
    ext j
    simp [projFun_apply, embedFun_apply_equiv]
  nlinarith [norm_nonneg (P.embedFun i d), norm_nonneg d]

/-- The isometric linear embedding `U_i : ℝ^{n_i} →ₗᵢ[ℝ] ℝ^n`. -/
noncomputable def embed (i : Fin N) : Euc (P.blockDim i) →ₗᵢ[ℝ] Euc n where
  toFun := P.embedFun i
  map_add' d₁ d₂ := by
    ext k
    simp only [embedFun_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c d := by
    ext k
    simp only [embedFun_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' := P.norm_embedFun i

/-- The continuous linear projection `U_i^T : ℝ^n →L[ℝ] ℝ^{n_i}`. -/
noncomputable def proj (i : Fin N) : Euc n →L[ℝ] Euc (P.blockDim i) :=
  LinearMap.toContinuousLinearMap
    { toFun := P.projFun i
      map_add' := fun x y ↦ by ext j; simp [projFun_apply]
      map_smul' := fun c x ↦ by ext j; simp [projFun_apply] }

@[simp]
lemma embed_apply_equiv (i : Fin N) (d : Euc (P.blockDim i)) (j : Fin (P.blockDim i)) :
    P.embed i d (P.equiv ⟨i, j⟩) = d j :=
  P.embedFun_apply_equiv i d j

lemma embed_apply_equiv_ne {i i' : Fin N} (h : i' ≠ i) (d : Euc (P.blockDim i))
    (j : Fin (P.blockDim i')) : P.embed i d (P.equiv ⟨i', j⟩) = 0 :=
  P.embedFun_apply_equiv_ne h d j

@[simp]
lemma proj_apply (i : Fin N) (x : Euc n) (j : Fin (P.blockDim i)) :
    P.proj i x j = x (P.equiv ⟨i, j⟩) := rfl

@[simp]
lemma proj_embed_self (i : Fin N) (d : Euc (P.blockDim i)) :
    P.proj i (P.embed i d) = d := by
  ext j
  simp

@[simp]
lemma proj_embed_of_ne {i j : Fin N} (h : i ≠ j) (d : Euc (P.blockDim j)) :
    P.proj i (P.embed j d) = 0 := by
  ext k
  simpa using P.embed_apply_equiv_ne h d k

lemma norm_embed (i : Fin N) (d : Euc (P.blockDim i)) :
    ‖P.embed i d‖ = ‖d‖ :=
  (P.embed i).norm_map d

lemma inner_embed_left (i : Fin N) (d : Euc (P.blockDim i)) (x : Euc n) :
    ⟪P.embed i d, x⟫ = ⟪d, P.proj i x⟫ :=
  P.inner_embedFun_left i d x

lemma inner_embed_right (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)) :
    ⟪x, P.embed i d⟫ = ⟪P.proj i x, d⟫ := by
  rw [real_inner_comm, inner_embed_left, real_inner_comm]

lemma sum_embed_proj (x : Euc n) : ∑ i : Fin N, P.embed i (P.proj i x) = x := by
  ext k
  have hk : k = P.equiv (P.equiv.symm k) := (P.equiv.apply_symm_apply k).symm
  rw [hk]
  rcases P.equiv.symm k with ⟨i₀, j₀⟩
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    exact P.embed_apply_equiv_ne hi.symm _ _
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

lemma inner_eq_sum_proj (x y : Euc n) :
    ⟪x, y⟫ = ∑ i : Fin N, ⟪P.proj i x, P.proj i y⟫ := by
  conv_lhs => rw [← P.sum_embed_proj x]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [P.inner_embed_left]

lemma norm_sq_eq_sum_proj (x : Euc n) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ‖P.proj i x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, P.inner_eq_sum_proj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

lemma norm_proj_le (i : Fin N) (x : Euc n) : ‖P.proj i x‖ ≤ ‖x‖ := by
  have hsq : ‖P.proj i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [P.norm_sq_eq_sum_proj]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖P.proj j x‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (P.proj i x), norm_nonneg x]

lemma norm_proj_op_le (i : Fin N) : ‖P.proj i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa using P.norm_proj_le i x

/-- Squared weighted block norm `‖x‖_α^2 = ∑_{i=1}^N L_i^α ‖x^{(i)}‖^2`. -/
noncomputable def weightedNormSq (L : Fin N → ℝ) (α : ℝ) (x : Euc n) : ℝ :=
  ∑ i : Fin N, (L i) ^ α * ‖P.proj i x‖ ^ 2

/-- Weighted block norm `‖x‖_α = (∑_{i=1}^N L_i^α ‖x^{(i)}‖^2)^{1/2}`. -/
noncomputable def weightedNorm (L : Fin N → ℝ) (α : ℝ) (x : Euc n) : ℝ :=
  Real.sqrt (P.weightedNormSq L α x)

/-- Squared dual weighted block norm `(‖g‖_α^*)^2 = ∑_{i=1}^N L_i^{-α} ‖g^{(i)}‖^2`. -/
noncomputable def dualWeightedNormSq (L : Fin N → ℝ) (α : ℝ) (g : Euc n) : ℝ :=
  ∑ i : Fin N, (L i) ^ (-α) * ‖P.proj i g‖ ^ 2

/-- Dual weighted block norm `‖g‖_α^* = (∑_{i=1}^N L_i^{-α} ‖g^{(i)}‖^2)^{1/2}`. -/
noncomputable def dualWeightedNorm (L : Fin N → ℝ) (α : ℝ) (g : Euc n) : ℝ :=
  Real.sqrt (P.dualWeightedNormSq L α g)

lemma weightedNormSq_def (L : Fin N → ℝ) (α : ℝ) (x : Euc n) :
    P.weightedNormSq L α x = ∑ i : Fin N, (L i) ^ α * ‖P.proj i x‖ ^ 2 := rfl

lemma dualWeightedNormSq_eq_weightedNormSq_neg (L : Fin N → ℝ) (α : ℝ) (g : Euc n) :
    P.dualWeightedNormSq L α g = P.weightedNormSq L (-α) g := rfl

lemma weightedNormSq_nonneg {L : Fin N → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) (x : Euc n) :
    0 ≤ P.weightedNormSq L α x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hL i).le α) (sq_nonneg _)

lemma dualWeightedNormSq_nonneg {L : Fin N → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) (g : Euc n) :
    0 ≤ P.dualWeightedNormSq L α g :=
  P.weightedNormSq_nonneg hL (-α) g

lemma weightedNorm_sq {L : Fin N → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) (x : Euc n) :
    P.weightedNorm L α x ^ 2 = P.weightedNormSq L α x :=
  Real.sq_sqrt (P.weightedNormSq_nonneg hL α x)

lemma dualWeightedNorm_sq {L : Fin N → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) (g : Euc n) :
    P.dualWeightedNorm L α g ^ 2 = P.dualWeightedNormSq L α g :=
  Real.sq_sqrt (P.dualWeightedNormSq_nonneg hL α g)

lemma weightedNorm_nonneg (L : Fin N → ℝ) (α : ℝ) (x : Euc n) :
    0 ≤ P.weightedNorm L α x :=
  Real.sqrt_nonneg _

lemma dualWeightedNorm_nonneg (L : Fin N → ℝ) (α : ℝ) (g : Euc n) :
    0 ≤ P.dualWeightedNorm L α g :=
  Real.sqrt_nonneg _

lemma weightedNormSq_zero (L : Fin N → ℝ) (α : ℝ) :
    P.weightedNormSq L α 0 = 0 := by
  simp [weightedNormSq]

lemma weightedNormSq_neg (L : Fin N → ℝ) (α : ℝ) (x : Euc n) :
    P.weightedNormSq L α (-x) = P.weightedNormSq L α x := by
  simp [weightedNormSq]

lemma weightedNormSq_sub_comm (L : Fin N → ℝ) (α : ℝ) (x y : Euc n) :
    P.weightedNormSq L α (x - y) = P.weightedNormSq L α (y - x) := by
  rw [← neg_sub y x, weightedNormSq_neg]

lemma weightedNormSq_one (L : Fin N → ℝ) (x : Euc n) :
    P.weightedNormSq L 1 x = ∑ i : Fin N, L i * ‖P.proj i x‖ ^ 2 := by
  simp [weightedNormSq]

lemma weightedNormSq_one_le_mul_norm_sq {L : Fin N → ℝ} {Lmax : ℝ}
    (hLmax : ∀ i, L i ≤ Lmax) (x : Euc n) :
    P.weightedNormSq L 1 x ≤ Lmax * ‖x‖ ^ 2 := by
  rw [P.weightedNormSq_one, P.norm_sq_eq_sum_proj, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hLmax i) (sq_nonneg _)

lemma weightedNormSq_add_embed (L : Fin N → ℝ) (α : ℝ) (x : Euc n) (i : Fin N)
    (h : Euc (P.blockDim i)) :
    P.weightedNormSq L α (x + P.embed i h) =
      P.weightedNormSq L α x + 2 * (L i) ^ α * ⟪P.proj i x, h⟫ +
        (L i) ^ α * ‖h‖ ^ 2 := by
  unfold weightedNormSq
  have hterm : ∀ j : Fin N,
      (L j) ^ α * ‖P.proj j (x + P.embed i h)‖ ^ 2 =
        (L j) ^ α * ‖P.proj j x‖ ^ 2 +
          if j = i then 2 * (L i) ^ α * ⟪P.proj i x, h⟫ + (L i) ^ α * ‖h‖ ^ 2 else 0 := by
    intro j
    rw [map_add]
    by_cases hji : j = i
    · subst hji
      simp [P.proj_embed_self, norm_add_sq_real]
      ring
    · simp [P.proj_embed_of_ne hji, hji]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Cauchy-Schwarz inequality `⟪g, v⟫ ≤ ‖g‖_α^* ‖v‖_α` for dual weighted block norms. -/
theorem inner_le_dualWeightedNorm_mul_weightedNorm {L : Fin N → ℝ} (hL : ∀ i, 0 < L i)
    (α : ℝ) (g v : Euc n) :
    ⟪g, v⟫ ≤ P.dualWeightedNorm L α g * P.weightedNorm L α v := by
  have h1 : ⟪g, v⟫ ≤
      ∑ i : Fin N, ((L i) ^ (-α / 2) * ‖P.proj i g‖) * ((L i) ^ (α / 2) * ‖P.proj i v‖) := by
    rw [P.inner_eq_sum_proj]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpow : (L i) ^ (-α / 2) * (L i) ^ (α / 2) = 1 := by
      rw [← Real.rpow_add (hL i)]
      have hzero : -α / 2 + α / 2 = 0 := by ring
      rw [hzero, Real.rpow_zero]
    calc ⟪P.proj i g, P.proj i v⟫
        ≤ ‖P.proj i g‖ * ‖P.proj i v‖ := real_inner_le_norm _ _
      _ = ((L i) ^ (-α / 2) * (L i) ^ (α / 2)) * (‖P.proj i g‖ * ‖P.proj i v‖) := by
          rw [hpow, one_mul]
      _ = ((L i) ^ (-α / 2) * ‖P.proj i g‖) * ((L i) ^ (α / 2) * ‖P.proj i v‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ (L i) ^ (-α / 2) * ‖P.proj i g‖) (fun i ↦ (L i) ^ (α / 2) * ‖P.proj i v‖)
  have hA : ∑ i : Fin N, ((L i) ^ (-α / 2) * ‖P.proj i g‖) ^ 2 =
      P.dualWeightedNormSq L α g := by
    unfold dualWeightedNormSq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast ((L i) ^ (-α / 2)) 2, ← Real.rpow_mul (hL i).le]
    norm_num
  have hB : ∑ i : Fin N, ((L i) ^ (α / 2) * ‖P.proj i v‖) ^ 2 =
      P.weightedNormSq L α v := by
    unfold weightedNormSq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast ((L i) ^ (α / 2)) 2, ← Real.rpow_mul (hL i).le]
    norm_num
  rw [hA, hB] at hcs
  have hsqrt : ∑ i : Fin N, ((L i) ^ (-α / 2) * ‖P.proj i g‖) * ((L i) ^ (α / 2) * ‖P.proj i v‖) ≤
      P.dualWeightedNorm L α g * P.weightedNorm L α v := by
    have hnn := mul_nonneg (P.dualWeightedNorm_nonneg L α g) (P.weightedNorm_nonneg L α v)
    have hsq : (P.dualWeightedNorm L α g * P.weightedNorm L α v) ^ 2 =
        P.dualWeightedNormSq L α g * P.weightedNormSq L α v := by
      rw [mul_pow, P.dualWeightedNorm_sq hL, P.weightedNorm_sq hL]
    nlinarith [hcs, hsq, hnn]
  exact h1.trans hsqrt

/-- Convexity of the squared weighted norm `‖x - x*‖_α^2`. -/
theorem weightedNormSq_convex_comb_le {L : Fin N → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u v : Euc n) :
    P.weightedNormSq L α ((1 - t) • u + t • v) ≤
      (1 - t) * P.weightedNormSq L α u + t * P.weightedNormSq L α v := by
  unfold weightedNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hLi : 0 ≤ (L i) ^ α := Real.rpow_nonneg (hL i).le α
  have hnorm : ‖P.proj i ((1 - t) • u + t • v)‖ ^ 2 ≤
      (1 - t) * ‖P.proj i u‖ ^ 2 + t * ‖P.proj i v‖ ^ 2 := by
    rw [map_add, map_smul, map_smul]
    have h1 : ‖(1 - t) • P.proj i u + t • P.proj i v‖ ≤
        (1 - t) * ‖P.proj i u‖ + t * ‖P.proj i v‖ := by
      calc ‖(1 - t) • P.proj i u + t • P.proj i v‖
          ≤ ‖(1 - t) • P.proj i u‖ + ‖t • P.proj i v‖ := norm_add_le _ _
        _ = (1 - t) * ‖P.proj i u‖ + t * ‖P.proj i v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    have h2 : ((1 - t) * ‖P.proj i u‖ + t * ‖P.proj i v‖) ^ 2 ≤
        (1 - t) * ‖P.proj i u‖ ^ 2 + t * ‖P.proj i v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖P.proj i u‖ - ‖P.proj i v‖), mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    nlinarith [norm_nonneg ((1 - t) • P.proj i u + t • P.proj i v), h1, h2]
  nlinarith

/-- Partial function `ϕ_i^x(d) = f(x + U_i d)` along coordinate block `i` (`eq:phi`). -/
noncomputable def partialFun (f : Euc n → ℝ) (x : Euc n) (i : Fin N)
    (d : Euc (P.blockDim i)) : ℝ :=
  f (x + P.embed i d)

/-- Definition 1 (`def:concor`): `f` is convex along coordinates if every block slice `ϕ_i^x`
is convex on `ℝ^{n_i}`. -/
def IsConvexAlongCoord (f : Euc n → ℝ) : Prop :=
  ∀ (x : Euc n) (i : Fin N), ConvexOn ℝ Set.univ (P.partialFun f x i)

/-- Definition 1 (`def:concor`): `f` is strictly convex along coordinates if every block slice
`ϕ_i^x` is strictly convex on `ℝ^{n_i}`. -/
def IsStrictConvexAlongCoord (f : Euc n → ℝ) : Prop :=
  ∀ (x : Euc n) (i : Fin N), StrictConvexOn ℝ Set.univ (P.partialFun f x i)

lemma isConvexAlongCoord_of_convexOn {f : Euc n → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    P.IsConvexAlongCoord f := by
  intro x i
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab ↦ ?_⟩
  simp only [partialFun, smul_eq_mul]
  have hlin : x + P.embed i (a • d₁ + b • d₂) =
      a • (x + P.embed i d₁) + b • (x + P.embed i d₂) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    calc x + (a • P.embed i d₁ + b • P.embed i d₂)
        = (a • x + b • x) + (a • P.embed i d₁ + b • P.embed i d₂) := by rw [hx]
      _ = a • x + a • P.embed i d₁ + (b • x + b • P.embed i d₂) := by abel
  rw [hlin]
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Chain rule for the gradient of the block partial function `ϕ_i^x(d) = f(x + U_i d)`. -/
theorem hasGradientAt_partialFun {f : Euc n → ℝ} {x : Euc n} {i : Fin N}
    {d : Euc (P.blockDim i)} (hf : DifferentiableAt ℝ f (x + P.embed i d)) :
    HasGradientAt (P.partialFun f x i) (P.proj i (gradient f (x + P.embed i d))) d := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ (Euc n)
      (gradient f (x + P.embed i d))) (x + P.embed i d) :=
    hf.hasGradientAt.hasFDerivAt
  have haff : HasFDerivAt (fun h ↦ x + P.embed i h) (P.embed i).toContinuousLinearMap d := by
    have h0 := (hasFDerivAt_const x d).add (P.embed i).toContinuousLinearMap.hasFDerivAt
    rw [zero_add] at h0
    exact h0
  have hcomp := hf'.comp d haff
  have hfun : P.partialFun f x i = f ∘ (fun h ↦ x + P.embed i h) := rfl
  rw [hfun]
  convert hcomp using 1
  ext h
  change ⟪P.proj i (gradient f (x + P.embed i d)), h⟫ =
    ⟪gradient f (x + P.embed i d), P.embed i h⟫
  exact (P.inner_embed_right i _ h).symm

/-- Definition 2 (`def:lip`): the gradient of `f` is block coordinate-wise Lipschitz continuous
on `X` with constants `L_i > 0`. -/
def HasBlockLipschitzGradOn (X : Set (Euc n)) (f : Euc n → ℝ) (L : Fin N → ℝ) : Prop :=
  (∀ i, 0 < L i) ∧ Differentiable ℝ f ∧
    ∀ (i : Fin N) (x : Euc n) (h : Euc (P.blockDim i)),
      x ∈ X → x + P.embed i h ∈ X →
        ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ ≤ L i * ‖h‖

/-- Quadratic block descent upper bound (`lip:3`) on `X` with constants `L_i > 0`. -/
def HasBlockQuadUpperOn (X : Set (Euc n)) (f : Euc n → ℝ) (L : Fin N → ℝ) : Prop :=
  (∀ i, 0 < L i) ∧ Differentiable ℝ f ∧
    ∀ (i : Fin N) (x : Euc n) (h : Euc (P.blockDim i)),
      x ∈ X → x + P.embed i h ∈ X →
        f (x + P.embed i h) - f x - ⟪P.proj i (gradient f x), h⟫ ≤ (L i / 2) * ‖h‖ ^ 2

/-- Block descent inequality (`lip2`): block coordinate-wise Lipschitz gradient on a convex set
`X` implies `|f(x + U_i h) - f(x) - ⟪U_i^T ∇f(x), h⟫| ≤ (L_i / 2) ‖h‖^2`. -/
theorem abs_sub_sub_inner_le_of_hasBlockLipschitzGradOn {X : Set (Euc n)} (hX : Convex ℝ X)
    {f : Euc n → ℝ} {L : Fin N → ℝ} (hLip : P.HasBlockLipschitzGradOn X f L)
    {i : Fin N} {x : Euc n} {h : Euc (P.blockDim i)}
    (hx : x ∈ X) (hxh : x + P.embed i h ∈ X) :
    |f (x + P.embed i h) - f x - ⟪P.proj i (gradient f x), h⟫| ≤ (L i / 2) * ‖h‖ ^ 2 := by
  have hline : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + P.embed i (t • h) ∈ X := by
    intro t ⟨ht0, ht1⟩
    have hcomb : x + P.embed i (t • h) = (1 - t) • x + t • (x + P.embed i h) := by
      rw [map_smul, smul_add, sub_smul, one_smul]
      abel
    rw [hcomb]
    exact hX hx hxh (by linarith) ht0 (by linarith)
  let φ : ℝ → ℝ := fun t ↦
    f (x + P.embed i (t • h)) - f x - t * ⟪P.proj i (gradient f x), h⟫
  let φ' : ℝ → ℝ := fun t ↦
    ⟪P.proj i (gradient f (x + P.embed i (t • h)) - gradient f x), h⟫
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s • h) h t := by
      simpa using (hasDerivAt_id t).smul_const h
    have h2 : HasFDerivAt (P.partialFun f x i)
        (InnerProductSpace.toDual ℝ (Euc (P.blockDim i))
          (P.proj i (gradient f (x + P.embed i (t • h))))) (t • h) :=
      (P.hasGradientAt_partialFun (hLip.2.1 _)).hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ ↦ f (x + P.embed i (s • h)))
        ⟪P.proj i (gradient f (x + P.embed i (t • h))), h⟫ t := by
      simpa [Function.comp_def, partialFun, InnerProductSpace.toDual_apply_apply] using
        h2.comp_hasDerivAt t h1
    have h4 : HasDerivAt (fun s : ℝ ↦ s * ⟪P.proj i (gradient f x), h⟫)
        ⟪P.proj i (gradient f x), h⟫ t := by
      simpa using (hasDerivAt_id t).mul_const (⟪P.proj i (gradient f x), h⟫)
    have h5 := (h3.sub (hasDerivAt_const t (f x))).sub h4
    convert h5 using 1
    simp only [φ', map_sub, inner_sub_left, sub_zero]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t| ≤ L i * t * ‖h‖ ^ 2 := by
    intro t ht
    have hxt := hline t ht
    have hlip_t := hLip.2.2 i x (t • h) hx hxt
    calc |φ' t|
        ≤ ‖P.proj i (gradient f (x + P.embed i (t • h)) - gradient f x)‖ * ‖h‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (L i * ‖t • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg h)
      _ = L i * t * ‖h‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]; ring
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = f (x + P.embed i h) - f x - ⟪P.proj i (gradient f x), h⟫ := by simp [φ]
  have hupper : φ 1 ≤ (L i / 2) * ‖h‖ ^ 2 := by
    let ψ : ℝ → ℝ := fun t ↦ φ t - (L i / 2) * t ^ 2 * ‖h‖ ^ 2
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ (φ' t - L i * t * ‖h‖ ^ 2) t := by
      intro t _
      have hsq : HasDerivAt (fun s : ℝ ↦ (L i / 2) * s ^ 2 * ‖h‖ ^ 2)
          (L i * t * ‖h‖ ^ 2) t := by
        have h := ((hasDerivAt_pow 2 t).const_mul (L i / 2)).mul_const (‖h‖ ^ 2)
        convert h using 1; ring
      exact (hderiv t).sub hsq
    have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hψ_deriv t (interior_subset ht)).deriv]
      linarith [(abs_le.mp (hbound t (interior_subset ht))).2]
    have h10 := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    simp only [ψ, hφ0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, one_pow, mul_one] at h10
    linarith
  have hlower : -((L i / 2) * ‖h‖ ^ 2) ≤ φ 1 := by
    let ψ : ℝ → ℝ := fun t ↦ φ t + (L i / 2) * t ^ 2 * ‖h‖ ^ 2
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ (φ' t + L i * t * ‖h‖ ^ 2) t := by
      intro t _
      have hsq : HasDerivAt (fun s : ℝ ↦ (L i / 2) * s ^ 2 * ‖h‖ ^ 2)
          (L i * t * ‖h‖ ^ 2) t := by
        have h := ((hasDerivAt_pow 2 t).const_mul (L i / 2)).mul_const (‖h‖ ^ 2)
        convert h using 1; ring
      exact (hderiv t).add hsq
    have hmono : MonotoneOn ψ (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hψ_deriv t (interior_subset ht)).deriv]
      linarith [(abs_le.mp (hbound t (interior_subset ht))).1]
    have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    simp only [ψ, hφ0, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, one_pow, mul_one] at h01
    linarith
  rw [← hφ1, abs_le]
  exact ⟨hlower, hupper⟩

lemma hasBlockQuadUpperOn_of_hasBlockLipschitzGradOn {X : Set (Euc n)} (hX : Convex ℝ X)
    {f : Euc n → ℝ} {L : Fin N → ℝ} (hLip : P.HasBlockLipschitzGradOn X f L) :
    P.HasBlockQuadUpperOn X f L :=
  ⟨hLip.1, hLip.2.1, fun _ _ _ hx hxh ↦
    (le_abs_self _).trans (P.abs_sub_sub_inner_le_of_hasBlockLipschitzGradOn hX hLip hx hxh)⟩

/-- Repaired Lemma 1 (`lem:1`), Step-Containment Form: for a coordinate-wise convex function
satisfying the block quadratic upper bound (`lip:3`) on `X`, block cocoercivity holds whenever
the auxiliary gradient step `x - L_i⁻¹ U_i U_i^T (∇f(x) - ∇f(x + U_i h))` lies in `X`. -/
theorem lemma1_of_step_mem {X : Set (Euc n)} {f : Euc n → ℝ} {L : Fin N → ℝ}
    (hconv : P.IsConvexAlongCoord f) (hquad : P.HasBlockQuadUpperOn X f L)
    {i : Fin N} {x : Euc n} {h : Euc (P.blockDim i)}
    (hx : x ∈ X)
    (hstep : x - (L i)⁻¹ • P.embed i (P.proj i (gradient f x - gradient f (x + P.embed i h))) ∈ X) :
    f (x + P.embed i h) - ⟪P.proj i (gradient f (x + P.embed i h)), h⟫ +
        (1 / (2 * L i)) * ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ ^ 2 ≤
      f x := by
  have hLi : 0 < L i := hquad.1 i
  let g₀ : Euc (P.blockDim i) := P.proj i (gradient f (x + P.embed i h))
  let r : Euc (P.blockDim i) → ℝ := fun d ↦ P.partialFun f x i d - ⟪g₀, d⟫
  have hr_conv : ConvexOn ℝ Set.univ r := by
    have hlin : ConvexOn ℝ Set.univ (fun d ↦ -⟪g₀, d⟫) :=
      (-(InnerProductSpace.toDual ℝ (Euc (P.blockDim i)) g₀).toLinearMap).convexOn convex_univ
    convert (hconv x i).add hlin using 1
  have hr_grad : ∀ d, HasGradientAt r (P.proj i (gradient f (x + P.embed i d)) - g₀) d := by
    intro d
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (P.hasGradientAt_partialFun (hquad.2.1 (x + P.embed i d))).hasFDerivAt.sub
      (InnerProductSpace.toDual ℝ (Euc (P.blockDim i)) g₀).hasFDerivAt
  have hmin : IsMinOn r Set.univ h := by
    rw [isMinOn_iff_gradient_eq_zero_of_convexOn hr_conv hr_grad]
    simp [g₀]
  let gdiff : Euc (P.blockDim i) := P.proj i (gradient f x - gradient f (x + P.embed i h))
  let dstep : Euc (P.blockDim i) := -((L i)⁻¹ • gdiff)
  have hstep' : x + P.embed i dstep ∈ X := by
    have heq : x + P.embed i dstep =
        x - (L i)⁻¹ • P.embed i (P.proj i (gradient f x - gradient f (x + P.embed i h))) := by
      simp only [dstep, gdiff, map_neg, map_smul, sub_eq_add_neg]
    rw [heq]; exact hstep
  have h1 : r h ≤ r dstep := hmin (Set.mem_univ dstep)
  have h2 := hquad.2.2 i x dstep hx hstep'
  have hnorm_dstep : ‖dstep‖ = (L i)⁻¹ * ‖gdiff‖ := by
    simp only [dstep, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLi.le)]
  have hinner_diff : ⟪P.proj i (gradient f x) - g₀, dstep⟫ = -(L i)⁻¹ * ‖gdiff‖ ^ 2 := by
    have hgd : P.proj i (gradient f x) - g₀ = gdiff := by simp [gdiff, g₀, map_sub]
    rw [hgd, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm_symm : ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ = ‖gdiff‖ := by
    have hneg : P.proj i (gradient f (x + P.embed i h) - gradient f x) = -gdiff := by
      simp [gdiff, map_sub]
    rw [hneg, norm_neg]
  have hr_dstep : r dstep ≤ f x - (1 / (2 * L i)) * ‖gdiff‖ ^ 2 := by
    have hr_exp : r dstep = f (x + P.embed i dstep) - ⟪g₀, dstep⟫ := rfl
    have h2' : f (x + P.embed i dstep) - ⟪g₀, dstep⟫ ≤
        f x + ⟪P.proj i (gradient f x) - g₀, dstep⟫ + (L i / 2) * ‖dstep‖ ^ 2 := by
      rw [inner_sub_left]; linarith
    rw [hr_exp]
    calc f (x + P.embed i dstep) - ⟪g₀, dstep⟫
        ≤ f x + ⟪P.proj i (gradient f x) - g₀, dstep⟫ + (L i / 2) * ‖dstep‖ ^ 2 := h2'
      _ = f x - (L i)⁻¹ * ‖gdiff‖ ^ 2 + (L i / 2) * ((L i)⁻¹ * ‖gdiff‖) ^ 2 := by
          rw [hinner_diff, hnorm_dstep]; ring
      _ = f x - (1 / (2 * L i)) * ‖gdiff‖ ^ 2 := by
          have hne : L i ≠ 0 := hLi.ne'
          field_simp [hne]; ring
  rw [hnorm_symm]
  have h1' : f (x + P.embed i h) - ⟪g₀, h⟫ ≤ r dstep := h1
  linarith

/-- Repaired Lemma 1 (`lem:1`), Full-Space Form (`X = ℝ^n`): both block cocoercivity and block
coordinate-wise Lipschitz continuity hold for all block sizes `n_i ≥ 1`. -/
theorem lemma1_univ {f : Euc n → ℝ} {L : Fin N → ℝ}
    (hconv : P.IsConvexAlongCoord f) (hquad : P.HasBlockQuadUpperOn Set.univ f L) :
    (∀ (i : Fin N) (x : Euc n) (h : Euc (P.blockDim i)),
      f (x + P.embed i h) - ⟪P.proj i (gradient f (x + P.embed i h)), h⟫ +
          (1 / (2 * L i)) * ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ ^ 2 ≤
        f x) ∧
    P.HasBlockLipschitzGradOn Set.univ f L := by
  have hcoerc : ∀ (i : Fin N) (x : Euc n) (h : Euc (P.blockDim i)),
      f (x + P.embed i h) - ⟪P.proj i (gradient f (x + P.embed i h)), h⟫ +
          (1 / (2 * L i)) * ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ ^ 2 ≤
        f x := fun i x h ↦
    P.lemma1_of_step_mem hconv hquad (Set.mem_univ _) (Set.mem_univ _)
  refine ⟨hcoerc, hquad.1, hquad.2.1, fun i x h _ _ ↦ ?_⟩
  have h1 := hcoerc i x h
  have h2 := hcoerc i (x + P.embed i h) (-h)
  have hxback : x + P.embed i h + P.embed i (-h) = x := by simp [map_neg]
  rw [hxback] at h2
  have hnorm_eq : ‖P.proj i (gradient f x - gradient f (x + P.embed i h))‖ =
      ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ := by
    rw [← neg_sub (gradient f (x + P.embed i h)), map_neg, norm_neg]
  rw [hnorm_eq, inner_neg_right] at h2
  have hLi : 0 < L i := hquad.1 i
  have hsum : (1 / L i) * ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ ^ 2 ≤
      ⟪P.proj i (gradient f (x + P.embed i h) - gradient f x), h⟫ := by
    have hinner_sub : ⟪P.proj i (gradient f (x + P.embed i h) - gradient f x), h⟫ =
        ⟪P.proj i (gradient f (x + P.embed i h)), h⟫ - ⟪P.proj i (gradient f x), h⟫ := by
      rw [map_sub, inner_sub_left]
    have hhalf : 1 / (2 * L i) + 1 / (2 * L i) = 1 / L i := by
      have hne : L i ≠ 0 := hLi.ne'; field_simp [hne]; ring
    nlinarith
  have hcs : ⟪P.proj i (gradient f (x + P.embed i h) - gradient f x), h⟫ ≤
      ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ * ‖h‖ :=
    real_inner_le_norm _ _
  set gnorm := ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖
  have hmul : gnorm ^ 2 ≤ L i * (gnorm * ‖h‖) := by
    have hle : (1 / L i) * gnorm ^ 2 ≤ gnorm * ‖h‖ := hsum.trans hcs
    have := mul_le_mul_of_nonneg_left hle hLi.le
    have hne : L i ≠ 0 := hLi.ne'
    have hcancel : L i * ((1 / L i) * gnorm ^ 2) = gnorm ^ 2 := by field_simp [hne]
    linarith
  by_cases hg : gnorm = 0
  · rw [hg]; exact mul_nonneg hLi.le (norm_nonneg h)
  · have hgpos : 0 < gnorm := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
    nlinarith

/-- Repaired Lemma 1 (`lem:1`), Scalar-Coordinate Form (`n_i = 1`): when block `i` is
one-dimensional, both block cocoercivity and block Lipschitz continuity hold on every convex
set `X ⊆ ℝ^n`. -/
theorem lemma1_scalar {X : Set (Euc n)} (hX : Convex ℝ X) {f : Euc n → ℝ} {L : Fin N → ℝ}
    (hconv : P.IsConvexAlongCoord f) (hquad : P.HasBlockQuadUpperOn X f L)
    {i : Fin N} (hdim : P.blockDim i = 1) {x : Euc n} {h : Euc (P.blockDim i)}
    (hx : x ∈ X) (hxh : x + P.embed i h ∈ X) :
    (f (x + P.embed i h) - ⟪P.proj i (gradient f (x + P.embed i h)), h⟫ +
        (1 / (2 * L i)) * ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ ^ 2 ≤
      f x) ∧
    ‖P.proj i (gradient f (x + P.embed i h) - gradient f x)‖ ≤ L i * ‖h‖ := by
  have hLi : 0 < L i := hquad.1 i
  have hq1 := hquad.2.2 i x h hx hxh
  have hq2 := hquad.2.2 i (x + P.embed i h) (-h) hxh (by simpa [map_neg] using hx)
  simp only [map_neg, add_neg_cancel_right, inner_neg_right, norm_neg] at hq2
  have hmon_upper : ⟪P.proj i (gradient f (x + P.embed i h) - gradient f x), h⟫ ≤
      L i * ‖h‖ ^ 2 := by
    rw [map_sub, inner_sub_left]; linarith
  have hmon_lower : 0 ≤ ⟪P.proj i (gradient f (x + P.embed i h) - gradient f x), h⟫ := by
    have hcg := (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun d _ ↦ P.hasGradientAt_partialFun (hquad.2.1 (x + P.embed i d)))).mp (hconv x i)
    have h0h := hcg 0 (Set.mem_univ 0) h (Set.mem_univ h)
    simpa [map_sub, sub_zero] using h0h
  let j0 : Fin (P.blockDim i) := ⟨0, by omega⟩
  have huniq : ∀ j : Fin (P.blockDim i), j = j0 := fun j ↦ Fin.ext (by omega)
  have hinner_1d : ∀ u v : Euc (P.blockDim i), ⟪u, v⟫ = u j0 * v j0 := by
    intro u v
    rw [PiLp.inner_apply, Finset.sum_eq_single j0]
    · simp [mul_comm]
    · intro j _ hj; exact absurd (huniq j) hj
    · intro hj; exact absurd (Finset.mem_univ j0) hj
  have hnorm_1d : ∀ u : Euc (P.blockDim i), ‖u‖ = |u j0| := by
    intro u
    have hsq : ‖u‖ ^ 2 = |u j0| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner_1d, sq_abs, sq]
    nlinarith [norm_nonneg u, abs_nonneg (u j0)]
  set gdiff := P.proj i (gradient f (x + P.embed i h) - gradient f x)
  have hlip : ‖gdiff‖ ≤ L i * ‖h‖ := by
    rw [hnorm_1d, hnorm_1d]
    rw [hinner_1d, hnorm_1d, sq_abs] at hmon_upper
    rw [hinner_1d] at hmon_lower
    by_cases hh : h j0 = 0
    · have hzero : h = 0 := by ext j; rw [huniq j]; exact hh
      subst hzero
      simp [gdiff]
    · have hprod : |gdiff j0| * |h j0| = gdiff j0 * h j0 := by
        rw [← abs_mul, abs_of_nonneg hmon_lower]
      have habs_pos : 0 < |h j0| := abs_pos.mpr hh
      nlinarith [sq_abs (h j0)]
  have hstep : x - (L i)⁻¹ • P.embed i (P.proj i (gradient f x - gradient f (x + P.embed i h))) ∈
      X := by
    by_cases hh : h j0 = 0
    · have hzero : h = 0 := by ext j; rw [huniq j]; exact hh
      subst hzero; simpa using hx
    · let t : ℝ := gdiff j0 / (L i * h j0)
      have ht0 : 0 ≤ t := by
        rw [hinner_1d] at hmon_lower
        have hden : 0 < L i * (h j0) ^ 2 := mul_pos hLi (sq_pos_of_ne_zero hh)
        have ht_eq : t = (gdiff j0 * h j0) / (L i * (h j0) ^ 2) := by
          dsimp only [t]; field_simp [hLi.ne', hh]
        rw [ht_eq]; exact div_nonneg hmon_lower hden.le
      have ht1 : t ≤ 1 := by
        rw [hinner_1d, hnorm_1d, sq_abs] at hmon_upper
        have hden : 0 < L i * (h j0) ^ 2 := mul_pos hLi (sq_pos_of_ne_zero hh)
        have ht_eq : t = (gdiff j0 * h j0) / (L i * (h j0) ^ 2) := by
          dsimp only [t]; field_simp [hLi.ne', hh]
        rw [ht_eq, div_le_one hden]
        exact hmon_upper
      have hvec : -((L i)⁻¹ • P.proj i (gradient f x - gradient f (x + P.embed i h))) = t • h := by
        ext j
        rw [huniq j]
        have hneg : P.proj i (gradient f x - gradient f (x + P.embed i h)) = -gdiff := by
          simp [gdiff, map_sub]
        rw [hneg, smul_neg, neg_neg]
        simp only [PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hLi.ne', hh]
      have hcomb : x - (L i)⁻¹ • P.embed i
          (P.proj i (gradient f x - gradient f (x + P.embed i h))) =
          (1 - t) • x + t • (x + P.embed i h) := by
        calc x - (L i)⁻¹ • P.embed i (P.proj i (gradient f x - gradient f (x + P.embed i h)))
            = x + P.embed i (-((L i)⁻¹ •
                P.proj i (gradient f x - gradient f (x + P.embed i h)))) := by
              simp [map_neg, map_smul, sub_eq_add_neg]
          _ = x + P.embed i (t • h) := by rw [hvec]
          _ = (1 - t) • x + t • (x + P.embed i h) := by
              rw [map_smul, smul_add, sub_smul, one_smul]; abel
      rw [hcomb]
      exact hX hx hxh (by linarith) ht0 (by linarith)
  exact ⟨P.lemma1_of_step_mem hconv hquad hx hstep, hlip⟩

end BlockPartition

/-- Normalization constant `S_α = ∑_{i=1}^N L_i^α` (`eq:probability`). -/
noncomputable def weightSum {N : ℕ} (L : Fin N → ℝ) (α : ℝ) : ℝ :=
  ∑ i : Fin N, (L i) ^ α

/-- Coordinate sampling probabilities `p_α^{(i)} = L_i^α / S_α` (`eq:probability`). -/
noncomputable def coordProb {N : ℕ} (L : Fin N → ℝ) (α : ℝ) (i : Fin N) : ℝ :=
  (L i) ^ α / weightSum L α

lemma weightSum_pos {N : ℕ} [NeZero N] {L : Fin N → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) :
    0 < weightSum L α :=
  Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hL i) α) Finset.univ_nonempty

lemma weightSum_zero {N : ℕ} (L : Fin N → ℝ) :
    weightSum L 0 = (N : ℝ) := by
  simp [weightSum]

lemma coordProb_nonneg {N : ℕ} [NeZero N] {L : Fin N → ℝ} (hL : ∀ i, 0 < L i)
    (α : ℝ) (i : Fin N) : 0 ≤ coordProb L α i :=
  div_nonneg (Real.rpow_nonneg (hL i).le α) (weightSum_pos hL α).le

lemma coordProb_pos {N : ℕ} [NeZero N] {L : Fin N → ℝ} (hL : ∀ i, 0 < L i)
    (α : ℝ) (i : Fin N) : 0 < coordProb L α i :=
  div_pos (Real.rpow_pos_of_pos (hL i) α) (weightSum_pos hL α)

lemma sum_coordProb {N : ℕ} [NeZero N] {L : Fin N → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) :
    ∑ i : Fin N, coordProb L α i = 1 := by
  unfold coordProb
  rw [← Finset.sum_div, ← weightSum, div_self (weightSum_pos hL α).ne']

lemma coordProb_zero {N : ℕ} (L : Fin N → ℝ) (i : Fin N) :
    coordProb L 0 i = 1 / (N : ℝ) := by
  simp [coordProb, weightSum]

/-- Effective domain `{x | F x ≠ ⊤ ∧ F x ≠ ⊥}` of an extended-real function. -/
def effDom {n : ℕ} (F : Euc n → EReal) : Set (Euc n) :=
  {x | F x ≠ ⊤ ∧ F x ≠ ⊥}

/-- Sublevel set `ℒ_F(y) = {x ∈ dom F | F(x) ≤ F(y)}` for an extended-real function. -/
def erealLevelSet {n : ℕ} (F : Euc n → EReal) (y : Euc n) : Set (Euc n) :=
  {x | x ∈ effDom F ∧ F x ≤ F y}

/-- Sublevel set `ℒ_f(y) = {x | f(x) ≤ f(y)}` for a real-valued function. -/
def levelSet {n : ℕ} (f : Euc n → ℝ) (y : Euc n) : Set (Euc n) :=
  {x | f x ≤ f y}

/-- Global minimizer set `X^* = arg min F` of an extended-real function. -/
def erealMinimizers {n : ℕ} (F : Euc n → EReal) : Set (Euc n) :=
  {x | ∀ z, F x ≤ F z}

/-- Global minimizer set `arg min f` of a real-valued function. -/
def minimizers {n : ℕ} (f : Euc n → ℝ) : Set (Euc n) :=
  {x | IsMinOn f Set.univ x}

/-- Characterization of Euclidean projection `xBar = [x]_C` onto a set `C ⊆ ℝ^n`. -/
def IsEuclProj {n : ℕ} (C : Set (Euc n)) (x xBar : Euc n) : Prop :=
  xBar ∈ C ∧ ∀ y ∈ C, ‖x - xBar‖ ≤ ‖x - y‖

/-- Characterization of `‖·‖_1`-weighted projection onto `C ⊆ ℝ^n`. -/
def IsWeightedProj {n N : ℕ} (P : BlockPartition n N) (L : Fin N → ℝ)
    (C : Set (Euc n)) (x xBar : Euc n) : Prop :=
  xBar ∈ C ∧ ∀ y ∈ C, P.weightedNormSq L 1 (x - xBar) ≤ P.weightedNormSq L 1 (x - y)

lemma isEuclProj_of_isConvexProj {n : ℕ} {C : Set (Euc n)} {proj : Euc n → Euc n}
    (hP : TauCeti.IsConvexProj C proj) (x : Euc n) :
    IsEuclProj C x (proj x) := by
  refine ⟨hP.mem x, fun y hy ↦ ?_⟩
  have hinner := hP.inner_nonpos x hy
  have hsq : ‖x - proj x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hsplit : x - y = (x - proj x) - (y - proj x) := by abel
    conv_rhs => rw [hsplit, norm_sub_sq_real]
    nlinarith [sq_nonneg ‖y - proj x‖]
  nlinarith [norm_nonneg (x - proj x), norm_nonneg (x - y)]

/-- Existence of a Euclidean projection onto any nonempty closed convex subset of `ℝ^n`. -/
theorem exists_isEuclProj {n : ℕ} {C : Set (Euc n)}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) (x : Euc n) :
    ∃ xBar, IsEuclProj C x xBar := by
  rcases TauCeti.exists_isConvexProj hC_ne hC_cl hC_conv with ⟨proj, hP⟩
  exact ⟨proj x, isEuclProj_of_isConvexProj hP x⟩

/-- Existence of a `‖·‖_1`-weighted projection onto any nonempty closed convex subset of `ℝ^n`. -/
theorem exists_isWeightedProj {n N : ℕ} (P : BlockPartition n N) {L : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) {C : Set (Euc n)}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) (x : Euc n) :
    ∃ xBar, IsWeightedProj P L C x xBar := by
  let scaleFun : Euc n → Euc n := fun z ↦
    ∑ i : Fin N, P.embed i ((Real.sqrt (L i)) • P.proj i z)
  let invScaleFun : Euc n → Euc n := fun z ↦
    ∑ i : Fin N, P.embed i (((Real.sqrt (L i))⁻¹) • P.proj i z)
  have hproj_scale : ∀ (i : Fin N) (z : Euc n),
      P.proj i (scaleFun z) = (Real.sqrt (L i)) • P.proj i z := by
    intro i z
    simp only [scaleFun, map_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [P.proj_embed_of_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hproj_inv : ∀ (i : Fin N) (z : Euc n),
      P.proj i (invScaleFun z) = ((Real.sqrt (L i))⁻¹) • P.proj i z := by
    intro i z
    simp only [invScaleFun, map_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [P.proj_embed_of_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let Slin : Euc n ≃ₗ[ℝ] Euc n :=
    { toFun := scaleFun
      invFun := invScaleFun
      map_add' := fun u v ↦ by
        simp only [scaleFun, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [scaleFun, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, map_smul, smul_comm, map_smul]
      left_inv := fun z ↦ by
        simp only [invScaleFun, hproj_scale, smul_smul]
        have h1 : ∀ i : Fin N, (Real.sqrt (L i))⁻¹ * Real.sqrt (L i) = 1 := fun i ↦
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (hL i)).ne'
        simp_rw [h1, one_smul]
        exact P.sum_embed_proj z
      right_inv := fun z ↦ by
        simp only [scaleFun, hproj_inv, smul_smul]
        have h1 : ∀ i : Fin N, Real.sqrt (L i) * (Real.sqrt (L i))⁻¹ = 1 := fun i ↦
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (hL i)).ne'
        simp_rw [h1, one_smul]
        exact P.sum_embed_proj z }
  let S : Euc n ≃L[ℝ] Euc n := Slin.toContinuousLinearEquiv
  have hS_norm : ∀ z : Euc n, ‖S z‖ ^ 2 = P.weightedNormSq L 1 z := by
    intro z
    rw [P.norm_sq_eq_sum_proj, P.weightedNormSq_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : P.proj i (S z) = (Real.sqrt (L i)) • P.proj i z := hproj_scale i z
    rw [hpi, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hL i).le]
  have hSC_ne : (S '' C).Nonempty := hC_ne.image S
  have hSC_cl : IsClosed (S '' C) := S.toHomeomorph.isClosed_image.mpr hC_cl
  have hSC_conv : Convex ℝ (S '' C) := hC_conv.linear_image S.toLinearMap
  rcases exists_isEuclProj hSC_ne hSC_cl hSC_conv (S x) with ⟨w, ⟨xBar, hxBarC, rfl⟩, hw⟩
  refine ⟨xBar, hxBarC, fun y hy ↦ ?_⟩
  rw [← hS_norm, ← hS_norm, map_sub, map_sub]
  have hle := hw (S y) (Set.mem_image_of_mem S hy)
  nlinarith [norm_nonneg (S x - S xBar), norm_nonneg (S x - S y)]

/-- Assumption 1 (`ass1`): general smooth approximation framework for a convex objective `F`. -/
structure IsSmoothApprox {n N : ℕ} (P : BlockPartition n N)
    (F : Euc n → EReal) (FStar : ℝ) (Fγ : Euc n → ℝ) (FγStar : ℝ)
    (γ : ℝ) (B C : Euc n → Euc n) (D : ℝ) (L : Fin N → ℝ) : Prop where
  /-- Smoothing parameter `γ > 0`. -/
  gamma_pos : 0 < γ
  /-- `F` never takes the value `-∞`. -/
  ne_bot : ∀ x, F x ≠ ⊥
  /-- `FStar` is a lower bound of `F` on `ℝ^n`. -/
  FStar_le : ∀ x, (FStar : EReal) ≤ F x
  /-- `FγStar` is a lower bound of `Fγ` on `ℝ^n`. -/
  FγStar_le : ∀ x, FγStar ≤ Fγ x
  /-- A.1: `F_γ^* ≤ F^*`. -/
  opt_le : FγStar ≤ FStar
  /-- Approximation error constant `D ≥ 0`. -/
  D_nonneg : 0 ≤ D
  /-- A.2 (lower bound): `F(B(x)) - γ D ≤ F_γ(x)` for all `x ∈ ℝ^n`. -/
  lower_bound : ∀ x, F (B x) ≤ ((Fγ x + γ * D : ℝ) : EReal)
  /-- A.2 (upper bound): `F_γ(x) ≤ F(C(x))` for all `x ∈ ℝ^n`. -/
  upper_bound : ∀ x, ((Fγ x : ℝ) : EReal) ≤ F (C x)
  /-- A.3: `∇F_γ` is block coordinate-wise Lipschitz on `ℝ^n` with constants `L_i > 0`. -/
  block_lip : P.HasBlockLipschitzGradOn Set.univ Fγ L
  /-- A.4: `F_γ` is convex on `ℝ^n`. -/
  convex : ConvexOn ℝ Set.univ Fγ

lemma IsSmoothApprox.toReal_apply_B_le {n N : ℕ} {P : BlockPartition n N}
    {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ} {FγStar γ : ℝ}
    {B C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    (h : IsSmoothApprox P F FStar Fγ FγStar γ B C D L) (x : Euc n) :
    (F (B x)).toReal ≤ Fγ x + γ * D := by
  have hle := h.lower_bound x
  have hne_top : F (B x) ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle; exact absurd hle (not_le.mpr (EReal.coe_lt_top _))
  have hcoe : (((F (B x)).toReal : ℝ) : EReal) = F (B x) :=
    EReal.coe_toReal hne_top (h.ne_bot (B x))
  rw [← hcoe] at hle
  exact EReal.coe_le_coe_iff.mp hle

lemma IsSmoothApprox.FStar_le_toReal_apply_B {n N : ℕ} {P : BlockPartition n N}
    {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ} {FγStar γ : ℝ}
    {B C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    (h : IsSmoothApprox P F FStar Fγ FγStar γ B C D L) (x : Euc n) :
    FStar ≤ (F (B x)).toReal := by
  have hle := h.lower_bound x
  have hne_top : F (B x) ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle; exact absurd hle (not_le.mpr (EReal.coe_lt_top _))
  have hcoe : (((F (B x)).toReal : ℝ) : EReal) = F (B x) :=
    EReal.coe_toReal hne_top (h.ne_bot (B x))
  have hopt := h.FStar_le (B x)
  rw [← hcoe] at hopt
  exact EReal.coe_le_coe_iff.mp hopt

/-- Assumption 2 (`ass:qgrowth`): functional `q`-growth condition on `X ⊆ dom F` with `κ > 0`
and `q ∈ [1, 2]`. -/
def HasFunctionalQGrowthOn {n : ℕ} (F : Euc n → EReal) (FStar : ℝ)
    (X : Set (Euc n)) (κ q : ℝ) : Prop :=
  0 < κ ∧ q ∈ Set.Icc (1 : ℝ) 2 ∧ (∀ x, (FStar : EReal) ≤ F x) ∧
    ∀ x ∈ X, ∀ xBar, IsEuclProj (erealMinimizers F) x xBar →
      ((FStar + (κ / q) * ‖x - xBar‖ ^ q : ℝ) : EReal) ≤ F x

/-- Assumption 3 (`ass2`): inherited `q`-growth condition for the smooth approximation `F_γ`
on `XBar` with respect to the weighted block norm `‖·‖_1` and Euclidean projection `xBar`. -/
def HasSmoothQGrowthOn {n N : ℕ} (P : BlockPartition n N) (L : Fin N → ℝ)
    (F : Euc n → EReal) (FStar : ℝ) (Fγ : Euc n → ℝ)
    (XBar : Set (Euc n)) (κBar qBar : ℝ) : Prop :=
  0 < κBar ∧ qBar ∈ Set.Icc (1 : ℝ) 2 ∧
    ∀ x ∈ XBar, ∀ xBar, IsEuclProj (erealMinimizers F) x xBar →
      (κBar / (2 : ℝ) ^ (qBar / 2)) * (P.weightedNorm L 1 (x - xBar)) ^ qBar ≤ Fγ x - FStar

/-- Weighted-projection variant of Assumption 3 (`ass2`), where `xBar` minimizes `‖x - y‖_1`
over `y ∈ X^*`. Automatically implied by `HasSmoothQGrowthOn` whenever `X^*` has Euclidean
projections. -/
def HasWeightedSmoothQGrowthOn {n N : ℕ} (P : BlockPartition n N) (L : Fin N → ℝ)
    (F : Euc n → EReal) (FStar : ℝ) (Fγ : Euc n → ℝ)
    (XBar : Set (Euc n)) (κBar qBar : ℝ) : Prop :=
  0 < κBar ∧ qBar ∈ Set.Icc (1 : ℝ) 2 ∧
    ∀ x ∈ XBar, ∀ xBar, IsWeightedProj P L (erealMinimizers F) x xBar →
      (κBar / (2 : ℝ) ^ (qBar / 2)) * (P.weightedNorm L 1 (x - xBar)) ^ qBar ≤ Fγ x - FStar

/-- `HasSmoothQGrowthOn` (with Euclidean projection) automatically implies
`HasWeightedSmoothQGrowthOn` (with `‖·‖_1`-projection) with the exact same constants. -/
theorem HasSmoothQGrowthOn.toWeighted {n N : ℕ} {P : BlockPartition n N} {L : Fin N → ℝ}
    {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {XBar : Set (Euc n)} {κBar qBar : ℝ}
    (h : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hproj : ∀ x ∈ XBar, ∃ xE, IsEuclProj (erealMinimizers F) x xE) :
    HasWeightedSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar := by
  refine ⟨h.1, h.2.1, fun x hx xW hxW ↦ ?_⟩
  rcases hproj x hx with ⟨xE, hxE⟩
  have hle_sq : P.weightedNormSq L 1 (x - xW) ≤ P.weightedNormSq L 1 (x - xE) :=
    hxW.2 xE hxE.1
  have hle_norm : P.weightedNorm L 1 (x - xW) ≤ P.weightedNorm L 1 (x - xE) :=
    Real.sqrt_le_sqrt hle_sq
  have hq0 : 0 ≤ qBar := by linarith [h.2.1.1]
  have hpow : (P.weightedNorm L 1 (x - xW)) ^ qBar ≤ (P.weightedNorm L 1 (x - xE)) ^ qBar :=
    Real.rpow_le_rpow (P.weightedNorm_nonneg L 1 _) hle_norm hq0
  have hcoeff : 0 ≤ κBar / (2 : ℝ) ^ (qBar / 2) :=
    div_nonneg h.1.le (Real.rpow_nonneg zero_le_two _)
  exact (mul_le_mul_of_nonneg_left hpow hcoeff).trans (h.2.2 x hx xE hxE)

end Papers.arxiv_2401_04640
