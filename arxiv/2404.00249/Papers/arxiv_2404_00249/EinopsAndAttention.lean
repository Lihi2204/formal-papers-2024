module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Abbott, Gioele Zardini, "Functor
   String Diagrams: A Novel Approach to Flexible Diagrams for Applied Category Theory",
   arXiv:2404.00249, https://arxiv.org/abs/2404.00249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2404_00249.NeuralCircuitDiagrams

/-!
# Einops Tensor Contractions, Scaled Dot-Product Attention, and Multi-Head Attention

This module formalizes Sections 5.5–5.6 (Einstein operations, scaled dot-product attention, and
multi-head attention) of Vincent Abbott and Gioele Zardini (`arXiv:2404.00249`) in Lean with
standard axioms.

Tensors over finite index axes are modeled as real-valued maps `(A → ℝ)`, and broadcasting along an
independent axis `H` is represented by `axisBroadcast H`. Linear tensor operations—index reindexing
(`reindexLinear`), axis contraction (`contractLinear`), and outer products (`outerProdBilinear`)—
compose to yield Einstein tensor contraction (`einopsContract`), matching the index-testing rule
and continuous-wire broadcasting of neural circuit diagrams. On top of `einopsContract`,
`axisBroadcast`, and `softmax`, we define scaled dot-product attention (`sdpa`) and multi-head
attention (`multiHeadAttention`), prove their structural invariants and value bounds, and verify
these properties on a concrete non-degenerate 2-head, 2-query, 2-key benchmark.

## Main declarations

* `Papers.arxiv_2404_00249.axisBroadcast`: broadcasting a function along an independent axis `H`.
* `Papers.arxiv_2404_00249.reindexLinear`, `Papers.arxiv_2404_00249.contractLinear`,
  `Papers.arxiv_2404_00249.outerProdBilinear`, `Papers.arxiv_2404_00249.einopsContract`:
  linear reindexing, finite-axis summation contraction, bilinear outer product, and Einstein
  tensor contraction, together with `einopsContract_apply`, `einopsContract_assoc`, and
  `axisBroadcast_einopsContract`.
* `Papers.arxiv_2404_00249.softmax`, `Papers.arxiv_2404_00249.sdpaScores`,
  `Papers.arxiv_2404_00249.sdpaWeights`, `Papers.arxiv_2404_00249.sdpa`: softmax
  normalization on nonempty finite types, scaled query-key scores, broadcasted attention weights,
  and scaled dot-product attention, with `sdpa_apply`, `sdpa_value_bounds`, `sdpa_value_smul`,
  `sdpa_key_perm_invariant`, and `sdpa_query_shift_invariant`.
* `Papers.arxiv_2404_00249.multiHeadAttention`: multi-head attention projecting inputs per head,
  broadcasting `sdpa` across heads, and contracting the concatenated heads with output weights,
  with `multiHeadAttention_apply`, `multiHeadAttention_head_perm_invariant`, and
  `multiHeadAttention_unit_head`.
* `Papers.arxiv_2404_00249.benchWQ`, `Papers.arxiv_2404_00249.bench_sdpa_value_bounds`,
  `Papers.arxiv_2404_00249.bench_softmax_sum_eq_one`,
  `Papers.arxiv_2404_00249.bench_mha_head_perm_invariant`: concrete 2-head, 2-query, 2-key
  (`Fin 2`) attention benchmark.

## Source correspondence

* Section 5 ("Neural Circuit Diagrams"), Paragraph "Einops" (Figure `fig:DL-einops`): Einstein
  tensor contractions via outer products, reindexing, and axis summation; index evaluation;
  associativity; and continuous-wire broadcasting.
* Section 5 ("Neural Circuit Diagrams"), Paragraph "Scaled dot-product attention" (Figure
  `fig:SDPA`): softmax normalization, scaled query-key scores, scaled dot-product attention,
  convex value bounds, value scaling linearity, key permutation invariance, and query score shift
  invariance.
* Section 5 ("Neural Circuit Diagrams"), Paragraph "Scaled dot-product attention" (Figure
  `fig:MHA`): multi-head attention by broadcasting SDPA across heads and aggregating via output
  weights, explicit double-sum formula, head permutation invariance, and single-head reduction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00249

/-! ### 1. Broadcasting and Einstein Tensor Operations -/

section Einops

/-- Broadcasts a map `f : X → Y` pointwise across an independent axis `H`. -/
def axisBroadcast (H : Type*) {X Y : Type*} (f : X → Y) : (H → X) → (H → Y) :=
  fun g h ↦ f (g h)

/-- Unfolds `axisBroadcast` to pointwise composition. -/
theorem axisBroadcast_def (H : Type*) {X Y : Type*} (f : X → Y) :
    axisBroadcast H f = fun g h ↦ f (g h) := by
  rfl

@[simp, grind =]
theorem axisBroadcast_apply (H : Type*) {X Y : Type*} (f : X → Y) (g : H → X) (h : H) :
    axisBroadcast H f g h = f (g h) := by
  rfl

@[simp]
theorem axisBroadcast_id (H X : Type*) :
    axisBroadcast H (id : X → X) = id := by
  rfl

/-- `axisBroadcast H` preserves function composition. -/
theorem axisBroadcast_comp (H : Type*) {X Y Z : Type*} (g : Y → Z) (f : X → Y) :
    axisBroadcast H (g ∘ f) = axisBroadcast H g ∘ axisBroadcast H f := by
  rfl

/-- `axisBroadcast H f` agrees with the covariant hom-functor `broadcast H (↾f)` from
`NeuralCircuitDiagrams`. -/
theorem axisBroadcast_eq_broadcast (H : Type) {X Y : Type} (f : X → Y) (g : H → X) :
    axisBroadcast H f g = broadcast H (TypeCat.ofHom f) (TypeCat.ofHom g) := by
  ext h
  exact (broadcast_eval H (TypeCat.ofHom f) (TypeCat.ofHom g) h).symm

/-- Reindexes a real-valued tensor `B → ℝ` along an index map `r : A → B`. -/
def reindexLinear {A B : Type*} (r : A → B) : (B → ℝ) →ₗ[ℝ] (A → ℝ) where
  toFun t a := t (r a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolds `reindexLinear` on a tensor `t : B → ℝ`. -/
theorem reindexLinear_def {A B : Type*} (r : A → B) (t : B → ℝ) :
    reindexLinear r t = fun a ↦ t (r a) := by
  rfl

@[simp, grind =]
theorem reindexLinear_apply {A B : Type*} (r : A → B) (t : B → ℝ) (a : A) :
    reindexLinear r t a = t (r a) := by
  rfl

@[simp]
theorem reindexLinear_id (A : Type*) :
    reindexLinear (id : A → A) = LinearMap.id := by
  rfl

/-- `reindexLinear` reverses composition contravariantly along index maps. -/
theorem reindexLinear_comp {A B C : Type*} (s : B → C) (r : A → B) :
    reindexLinear (s ∘ r) = (reindexLinear r).comp (reindexLinear s) := by
  rfl

/-- Contracts (sums) a real-valued tensor `((I × K) → ℝ)` over a finite index axis `K`. -/
def contractLinear (I K : Type*) [Fintype K] : ((I × K) → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun t i := ∑ k : K, t (i, k)
  map_add' t₁ t₂ := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' c t := by
    ext i
    simp [Finset.mul_sum]

/-- Unfolds `contractLinear` on a tensor `t : (I × K) → ℝ`. -/
theorem contractLinear_def (I K : Type*) [Fintype K] (t : (I × K) → ℝ) :
    contractLinear I K t = fun i ↦ ∑ k : K, t (i, k) := by
  rfl

@[simp, grind =]
theorem contractLinear_apply (I K : Type*) [Fintype K] (t : (I × K) → ℝ) (i : I) :
    contractLinear I K t i = ∑ k : K, t (i, k) := by
  rfl

/-- Axis summation in `contractLinear` is invariant under reindexing the summed axis along an
equivalence `e : K' ≃ K`. -/
theorem contractLinear_equiv (I : Type*) {K K' : Type*} [Fintype K] [Fintype K']
    (e : K' ≃ K) (t : (I × K) → ℝ) :
    contractLinear I K' (reindexLinear (Prod.map id e) t) = contractLinear I K t := by
  ext i
  simp [Fintype.sum_equiv e (fun k' ↦ t (i, e k')) (fun k ↦ t (i, k)) (fun _ ↦ rfl)]

/-- Bilinear outer product pairing `x : A → ℝ` and `y : B → ℝ` to `(a, b) ↦ x a * y b`. -/
def outerProdBilinear (A B : Type*) :
    (A → ℝ) →ₗ[ℝ] (B → ℝ) →ₗ[ℝ] ((A × B) → ℝ) where
  toFun x :=
    { toFun := fun y p ↦ x p.1 * y p.2
      map_add' := fun y₁ y₂ ↦ by
        ext p
        simp [mul_add]
      map_smul' := fun c y ↦ by
        ext p
        simp [mul_left_comm] }
  map_add' x₁ x₂ := by
    ext y p
    simp [add_mul]
  map_smul' c x := by
    ext y p
    simp [mul_assoc]

/-- Unfolds `outerProdBilinear` on two tensors `x : A → ℝ` and `y : B → ℝ`. -/
theorem outerProdBilinear_def (A B : Type*) (x : A → ℝ) (y : B → ℝ) :
    outerProdBilinear A B x y = fun p ↦ x p.1 * y p.2 := by
  rfl

@[simp, grind =]
theorem outerProdBilinear_apply (A B : Type*) (x : A → ℝ) (y : B → ℝ) (a : A) (b : B) :
    outerProdBilinear A B x y (a, b) = x a * y b := by
  rfl

/-- Einstein tensor contraction of `((I × K) → ℝ)` and `((K × J) → ℝ)` over `K`, constructed by
taking the bilinear outer product, reindexing `(i, j, k) ↦ ((i, k), (k, j))`, and contracting
over `K`. -/
def einopsContract {I K J : Type*} [Fintype K] :
    ((I × K) → ℝ) →ₗ[ℝ] ((K × J) → ℝ) →ₗ[ℝ] ((I × J) → ℝ) :=
  let gather : ((I × J) × K) → ((I × K) × (K × J)) :=
    fun ((i, j), k) ↦ ((i, k), (k, j))
  let step : (((I × K) × (K × J)) → ℝ) →ₗ[ℝ] ((I × J) → ℝ) :=
    (contractLinear (I × J) K).comp (reindexLinear gather)
  { toFun := fun x ↦ step.comp (outerProdBilinear (I × K) (K × J) x)
    map_add' := fun x₁ x₂ ↦ by
      ext y p
      simp [step, gather, Finset.sum_add_distrib]
    map_smul' := fun c x ↦ by
      ext y p
      simp [step, gather, Finset.mul_sum] }

/-- Unfolds `einopsContract` to outer product followed by index gathering and contraction. -/
theorem einopsContract_def {I K J : Type*} [Fintype K]
    (x : (I × K) → ℝ) (y : (K × J) → ℝ) :
    einopsContract x y =
      contractLinear (I × J) K
        (reindexLinear (fun ((i, j), k) ↦ ((i, k), (k, j)))
          (outerProdBilinear (I × K) (K × J) x y)) := by
  rfl

/-- Evaluating `einopsContract x y` at output indices `(i, j)` yields the contraction sum over
`K`. -/
@[simp, grind =]
theorem einopsContract_apply {I K J : Type*} [Fintype K]
    (x : (I × K) → ℝ) (y : (K × J) → ℝ) (i : I) (j : J) :
    einopsContract x y (i, j) = ∑ k : K, x (i, k) * y (k, j) := by
  rfl

/-- Expresses `einopsContract x y (i, j)` as the Mathlib dot product of slice `(i, ·)` and
slice `(·, j)`. -/
theorem einopsContract_apply_eq_dotProduct {I K J : Type*} [Fintype K]
    (x : (I × K) → ℝ) (y : (K × J) → ℝ) (i : I) (j : J) :
    einopsContract x y (i, j) = (fun k ↦ x (i, k)) ⬝ᵥ (fun k ↦ y (k, j)) := by
  rfl

/-- Invariance of `einopsContract` under reindexing the contracted axis along any equivalence
`e : K' ≃ K`. -/
theorem einopsContract_equiv {I K K' J : Type*} [Fintype K] [Fintype K']
    (e : K' ≃ K) (x : (I × K) → ℝ) (y : (K × J) → ℝ) :
    einopsContract (reindexLinear (Prod.map id e) x) (reindexLinear (Prod.map e id) y) =
      einopsContract x y := by
  ext ⟨i, j⟩
  simp [Fintype.sum_equiv e (fun k' ↦ x (i, e k') * y (e k', j))
    (fun k ↦ x (i, k) * y (k, j)) (fun _ ↦ rfl)]

/-- Associativity of Einstein tensor contraction across finite axes `K₁` and `K₂`. -/
theorem einopsContract_assoc {I K₁ K₂ J : Type*} [Fintype K₁] [Fintype K₂]
    (x : (I × K₁) → ℝ) (y : (K₁ × K₂) → ℝ) (z : (K₂ × J) → ℝ) :
    einopsContract (einopsContract x y) z = einopsContract x (einopsContract y z) := by
  ext ⟨i, j⟩
  simp only [einopsContract_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Broadcasting `reindexLinear r` along an independent axis `H` matches reindexing `(h, a)`. -/
theorem axisBroadcast_reindexLinear (H : Type*) {A B : Type*} (r : A → B)
    (t : (H × B) → ℝ) :
    axisBroadcast H (reindexLinear r) (Function.curry t) =
      Function.curry (reindexLinear (Prod.map id r) t) := by
  rfl

/-- Broadcasting `contractLinear I K` along an independent axis `H` matches contracting
`(H × I) × K` over `K`. -/
theorem axisBroadcast_contractLinear (H I K : Type*) [Fintype K]
    (t : ((H × I) × K) → ℝ) (h : H) (i : I) :
    axisBroadcast H (contractLinear I K) (fun h' (i', k) ↦ t ((h', i'), k)) h i =
      contractLinear (H × I) K t (h, i) := by
  rfl

/-- Continuous-wire broadcasting of the left operand of `einopsContract` along `H`. -/
theorem axisBroadcast_einopsContract_left (H : Type*) {I K J : Type*} [Fintype K]
    (x : ((H × I) × K) → ℝ) (y : (K × J) → ℝ) (h : H) (i : I) (j : J) :
    axisBroadcast H (fun x₀ ↦ einopsContract x₀ y) (fun h' (i', k) ↦ x ((h', i'), k)) h (i, j) =
      einopsContract x y ((h, i), j) := by
  rfl

/-- Continuous-wire broadcasting of the right operand of `einopsContract` along `H`. -/
theorem axisBroadcast_einopsContract_right (H : Type*) {I K J : Type*} [Fintype K]
    (x : (I × K) → ℝ) (y : (K × (H × J)) → ℝ) (h : H) (i : I) (j : J) :
    axisBroadcast H (einopsContract x) (fun h' (k, j') ↦ y (k, (h', j'))) h (i, j) =
      einopsContract x y (i, (h, j)) := by
  rfl

/-- Broadcasting `einopsContract` across an independent batch/head axis `H` computes the
per-slice contraction on each index `h : H`. -/
theorem axisBroadcast_einopsContract (H : Type*) {I K J : Type*} [Fintype K]
    (x : H → (I × K) → ℝ) (y : H → (K × J) → ℝ) (h : H) (i : I) (j : J) :
    axisBroadcast H (fun p : ((I × K) → ℝ) × ((K × J) → ℝ) ↦ einopsContract p.1 p.2)
        (fun h' ↦ (x h', y h')) h (i, j) =
      ∑ k : K, x h (i, k) * y h (k, j) := by
  rfl

end Einops

/-! ### 2. Softmax and Scaled Dot-Product Attention -/

section ScaledDotProductAttention

/-- Softmax probability distribution over a finite axis `K`. -/
noncomputable def softmax {K : Type*} [Fintype K] (v : K → ℝ) : K → ℝ :=
  fun j ↦ Real.exp (v j) / ∑ k : K, Real.exp (v k)

/-- Unfolds `softmax` to normalized exponentials. -/
theorem softmax_def {K : Type*} [Fintype K] (v : K → ℝ) :
    softmax v = fun j ↦ Real.exp (v j) / ∑ k : K, Real.exp (v k) := by
  rfl

@[simp, grind =]
theorem softmax_apply {K : Type*} [Fintype K] (v : K → ℝ) (j : K) :
    softmax v j = Real.exp (v j) / ∑ k : K, Real.exp (v k) := by
  rfl

/-- The softmax denominator `∑ k, Real.exp (v k)` is strictly positive when `K` is nonempty. -/
theorem softmax_denom_pos {K : Type*} [Fintype K] [Nonempty K] (v : K → ℝ) :
    0 < ∑ k : K, Real.exp (v k) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hle : Real.exp (v k₀) ≤ ∑ k : K, Real.exp (v k) :=
    Finset.single_le_sum (fun k _ ↦ (Real.exp_pos (v k)).le) (Finset.mem_univ k₀)
  exact lt_of_lt_of_le (Real.exp_pos (v k₀)) hle

/-- Every entry of `softmax v` is strictly positive. -/
theorem softmax_pos {K : Type*} [Fintype K] (v : K → ℝ) (j : K) :
    0 < softmax v j :=
  let _ : Nonempty K := ⟨j⟩
  div_pos (Real.exp_pos (v j)) (softmax_denom_pos v)

/-- Every entry of `softmax v` is nonnegative. -/
theorem softmax_nonneg {K : Type*} [Fintype K] (v : K → ℝ) (j : K) :
    0 ≤ softmax v j :=
  (softmax_pos v j).le

/-- Every entry of `softmax v` is at most `1`. -/
theorem softmax_le_one {K : Type*} [Fintype K] (v : K → ℝ) (j : K) :
    softmax v j ≤ 1 := by
  let _ : Nonempty K := ⟨j⟩
  rw [softmax_apply]
  refine div_le_one_of_le₀ ?_ (softmax_denom_pos v).le
  exact Finset.single_le_sum (fun k _ ↦ (Real.exp_pos (v k)).le) (Finset.mem_univ j)

/-- The entries of `softmax v` sum to `1` when `K` is nonempty. -/
theorem softmax_sum_eq_one {K : Type*} [Fintype K] [Nonempty K] (v : K → ℝ) :
    ∑ j : K, softmax v j = 1 := by
  simp only [softmax_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (softmax_denom_pos v).ne'

/-- Adding a constant `c` to every logit leaves `softmax` invariant. -/
theorem softmax_shift_invariant {K : Type*} [Fintype K] (v : K → ℝ) (c : ℝ) :
    softmax (fun j ↦ v j + c) = softmax v := by
  ext j
  simp only [softmax_apply, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right (Real.exp (v j)) (∑ k : K, Real.exp (v k)) (Real.exp_pos c).ne'

/-- Reindexing `softmax` along an equivalence `e : K' ≃ K`. -/
theorem softmax_reindex {K K' : Type*} [Fintype K] [Fintype K']
    (e : K' ≃ K) (v : K → ℝ) (j' : K') :
    softmax (v ∘ e) j' = softmax v (e j') := by
  simp only [softmax_apply, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv e (fun k' ↦ Real.exp (v (e k'))) (fun k ↦ Real.exp (v k))
    (fun _ ↦ rfl)

/-- Permutation equivariance of `softmax` under any bijection `e : K ≃ K'`. -/
theorem softmax_perm_equivariant {K K' : Type*} [Fintype K] [Fintype K']
    (e : K ≃ K') (v : K → ℝ) (j : K) :
    softmax (v ∘ e.symm) (e j) = softmax v j := by
  simpa using softmax_reindex e.symm v (e j)

/-- Scaled query-key attention scores `(q · kᵀ) / √|Dk|`. -/
noncomputable def sdpaScores {Q K Dk : Type*} [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) : (Q × K) → ℝ :=
  (Real.sqrt (Fintype.card Dk))⁻¹ • einopsContract q (reindexLinear Prod.swap k)

/-- Unfolds `sdpaScores` to scaled contraction of queries with transposed keys. -/
theorem sdpaScores_def {Q K Dk : Type*} [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) :
    sdpaScores q k =
      (Real.sqrt (Fintype.card Dk))⁻¹ • einopsContract q (reindexLinear Prod.swap k) := by
  rfl

@[simp, grind =]
theorem sdpaScores_apply {Q K Dk : Type*} [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (i : Q) (j : K) :
    sdpaScores q k (i, j) =
      (Real.sqrt (Fintype.card Dk))⁻¹ * ∑ d : Dk, q (i, d) * k (j, d) := by
  rfl

/-- Expresses `sdpaScores q k (i, j)` as a division by `Real.sqrt (Fintype.card Dk)`. -/
theorem sdpaScores_apply_div {Q K Dk : Type*} [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (i : Q) (j : K) :
    sdpaScores q k (i, j) =
      (∑ d : Dk, q (i, d) * k (j, d)) / Real.sqrt (Fintype.card Dk) := by
  rw [sdpaScores_apply, div_eq_inv_mul]

/-- Attention weight matrix obtained by broadcasting `softmax` over queries `Q` on
`sdpaScores q k`. -/
noncomputable def sdpaWeights {Q K Dk : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) : (Q × K) → ℝ :=
  Function.uncurry (axisBroadcast Q (softmax (K := K)) (Function.curry (sdpaScores q k)))

/-- Unfolds `sdpaWeights` to query-wise broadcasted `softmax` of `sdpaScores`. -/
theorem sdpaWeights_def {Q K Dk : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) :
    sdpaWeights q k =
      Function.uncurry (axisBroadcast Q (softmax (K := K)) (Function.curry (sdpaScores q k))) := by
  rfl

@[simp, grind =]
theorem sdpaWeights_apply {Q K Dk : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (i : Q) (j : K) :
    sdpaWeights q k (i, j) = softmax (fun j' ↦ sdpaScores q k (i, j')) j := by
  rfl

/-- Attention weights `sdpaWeights q k (i, j)` are non-negative. -/
theorem sdpaWeights_nonneg {Q K Dk : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (i : Q) (j : K) :
    0 ≤ sdpaWeights q k (i, j) :=
  softmax_nonneg _ j

/-- Attention weights `sdpaWeights q k (i, j)` are at most `1`. -/
theorem sdpaWeights_le_one {Q K Dk : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (i : Q) (j : K) :
    sdpaWeights q k (i, j) ≤ 1 :=
  softmax_le_one _ j

/-- For each query `i` and nonempty finite key axis `K`, the attention weights sum to `1`. -/
theorem sdpaWeights_sum_eq_one {Q K Dk : Type*} [Fintype K] [Nonempty K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (i : Q) :
    ∑ j : K, sdpaWeights q k (i, j) = 1 :=
  softmax_sum_eq_one _

/-- Scaled dot-product attention (SDPA): broadcasts `softmax` along queries `Q` on `sdpaScores q k`
and contracts the resulting attention weights with `v` over keys `K`. -/
noncomputable def sdpa {Q K Dk Dv : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v : (K × Dv) → ℝ) : (Q × Dv) → ℝ :=
  einopsContract (sdpaWeights q k) v

/-- Unfolds `sdpa` to `einopsContract` of broadcasted `softmax` scores with `v`. -/
theorem sdpa_def {Q K Dk Dv : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v : (K × Dv) → ℝ) :
    sdpa q k v =
      einopsContract
        (Function.uncurry
          (axisBroadcast Q (softmax (K := K)) (Function.curry (sdpaScores q k)))) v := by
  rfl

/-- Explicit index evaluation of `sdpa` at query `i` and value coordinate `m`. -/
@[simp, grind =]
theorem sdpa_apply {Q K Dk Dv : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v : (K × Dv) → ℝ) (i : Q) (m : Dv) :
    sdpa q k v (i, m) = ∑ j : K, softmax (fun j' ↦ sdpaScores q k (i, j')) j * v (j, m) := by
  rfl

/-- Convexity value bounds for scaled dot-product attention when `K` is nonempty: each output
coordinate lies between any lower and upper bounds satisfied across keys by the corresponding value
coordinate. -/
theorem sdpa_value_bounds {Q K Dk Dv : Type*} [Fintype K] [Nonempty K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v : (K × Dv) → ℝ)
    (i : Q) (m : Dv) (a b : ℝ)
    (hlo : ∀ j : K, a ≤ v (j, m)) (hhi : ∀ j : K, v (j, m) ≤ b) :
    a ≤ sdpa q k v (i, m) ∧ sdpa q k v (i, m) ≤ b := by
  have hsum : ∑ j : K, sdpaWeights q k (i, j) = 1 := sdpaWeights_sum_eq_one q k i
  have hlow : ∑ j : K, sdpaWeights q k (i, j) * a ≤ ∑ j : K, sdpaWeights q k (i, j) * v (j, m) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hlo j) (sdpaWeights_nonneg q k i j)
  have hupp : ∑ j : K, sdpaWeights q k (i, j) * v (j, m) ≤ ∑ j : K, sdpaWeights q k (i, j) * b :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hhi j) (sdpaWeights_nonneg q k i j)
  rw [← Finset.sum_mul, hsum, one_mul] at hlow
  rw [← Finset.sum_mul, hsum, one_mul] at hupp
  exact ⟨hlow, hupp⟩

/-- Scaling the value tensor scales the SDPA output linearly. -/
theorem sdpa_value_smul {Q K Dk Dv : Type*} [Fintype K] [Fintype Dk]
    (c : ℝ) (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v : (K × Dv) → ℝ) :
    sdpa q k (c • v) = c • sdpa q k v :=
  (einopsContract (sdpaWeights q k)).map_smul c v

/-- Adding value tensors distributes over SDPA output. -/
theorem sdpa_value_add {Q K Dk Dv : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v₁ v₂ : (K × Dv) → ℝ) :
    sdpa q k (v₁ + v₂) = sdpa q k v₁ + sdpa q k v₂ :=
  (einopsContract (sdpaWeights q k)).map_add v₁ v₂

/-- Reindexing the key axis `K` of both keys and values along any bijection `e : K' ≃ K` leaves
scaled dot-product attention invariant. -/
theorem sdpa_key_perm_invariant {Q K K' Dk Dv : Type*}
    [Fintype K] [Fintype K'] [Fintype Dk]
    (e : K' ≃ K) (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v : (K × Dv) → ℝ) :
    sdpa q (reindexLinear (Prod.map e id) k) (reindexLinear (Prod.map e id) v) = sdpa q k v := by
  ext ⟨i, m⟩
  simp only [sdpa_apply, reindexLinear_apply, Prod.map_apply, id_eq]
  have hscore :
      (fun j' : K' ↦ sdpaScores q (reindexLinear (Prod.map e id) k) (i, j')) =
        (fun j' : K' ↦ sdpaScores q k (i, e j')) := by
    ext j'
    rfl
  rw [hscore]
  have hsoft : ∀ j' : K',
      softmax (fun j'' : K' ↦ sdpaScores q k (i, e j'')) j' =
        softmax (fun j : K ↦ sdpaScores q k (i, j)) (e j') :=
    fun j' ↦ softmax_reindex e (fun j ↦ sdpaScores q k (i, j)) j'
  simp_rw [hsoft]
  exact Fintype.sum_equiv e
    (fun j' ↦ softmax (fun j ↦ sdpaScores q k (i, j)) (e j') * v (e j', m))
    (fun j ↦ softmax (fun j ↦ sdpaScores q k (i, j)) j * v (j, m))
    (fun _ ↦ rfl)

/-- Adding a per-query constant `c : Q → ℝ` across all keys to the attention scores leaves both
attention weights and SDPA output invariant. -/
theorem sdpa_query_shift_invariant {Q K Dk Dv : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v : (K × Dv) → ℝ) (c : Q → ℝ) :
    Function.uncurry
        (axisBroadcast Q (softmax (K := K))
          (fun i j ↦ sdpaScores q k (i, j) + c i)) = sdpaWeights q k ∧
      einopsContract
        (Function.uncurry
          (axisBroadcast Q (softmax (K := K))
            (fun i j ↦ sdpaScores q k (i, j) + c i))) v = sdpa q k v := by
  have hw :
      Function.uncurry
          (axisBroadcast Q (softmax (K := K))
            (fun i j ↦ sdpaScores q k (i, j) + c i)) = sdpaWeights q k := by
    ext ⟨i, j⟩
    simp only [Function.uncurry_apply_pair, axisBroadcast_apply, sdpaWeights_apply]
    exact congrFun (softmax_shift_invariant (fun j' ↦ sdpaScores q k (i, j')) (c i)) j
  exact ⟨hw, congrArg (fun w ↦ einopsContract w v) hw⟩

/-- Shifting every key by the same vector `δ : Dk → ℝ` leaves SDPA invariant. -/
theorem sdpa_key_constant_shift_invariant {Q K Dk Dv : Type*} [Fintype K] [Fintype Dk]
    (q : (Q × Dk) → ℝ) (k : (K × Dk) → ℝ) (v : (K × Dv) → ℝ) (δ : Dk → ℝ) :
    sdpa q (fun p ↦ k p + δ p.2) v = sdpa q k v := by
  let c : Q → ℝ := fun i ↦ (Real.sqrt (Fintype.card Dk))⁻¹ * ∑ d : Dk, q (i, d) * δ d
  have hscore :
      (fun (i : Q) (j : K) ↦ sdpaScores q (fun p ↦ k p + δ p.2) (i, j)) =
        fun (i : Q) (j : K) ↦ sdpaScores q k (i, j) + c i := by
    ext i j
    simp only [sdpaScores_apply, c, mul_add, Finset.sum_add_distrib]
  have hmain := (sdpa_query_shift_invariant q k v c).2
  ext ⟨i, m⟩
  have hw :
      sdpaWeights q (fun p ↦ k p + δ p.2) =
        Function.uncurry
          (axisBroadcast Q (softmax (K := K)) (fun i j ↦ sdpaScores q k (i, j) + c i)) := by
    ext ⟨i', j'⟩
    simp only [sdpaWeights_apply, Function.uncurry_apply_pair, axisBroadcast_apply]
    have hs := congrFun (congrFun hscore i')
    simp only [hs]
  rw [sdpa_def]
  change einopsContract (sdpaWeights q (fun p ↦ k p + δ p.2)) v (i, m) = sdpa q k v (i, m)
  rw [hw, hmain]

end ScaledDotProductAttention

/-! ### 3. Multi-Head Attention -/

section MultiHeadAttention

/-- Multi-head attention: projects `xQ`, `xK`, `xV` per head `h : H` via `einopsContract`,
broadcasts `sdpa` across `H`, and aggregates the `(H × Dv)` outputs via `einopsContract` with
`wO`. -/
noncomputable def multiHeadAttention {H Q K Dm Dk Dv : Type*}
    [Fintype H] [Fintype K] [Fintype Dm] [Fintype Dk] [Fintype Dv]
    (wQ : (H × Dm × Dk) → ℝ) (wK : (H × Dm × Dk) → ℝ)
    (wV : (H × Dm × Dv) → ℝ) (wO : (H × Dv × Dm) → ℝ)
    (xQ : (Q × Dm) → ℝ) (xK : (K × Dm) → ℝ) (xV : (K × Dm) → ℝ) : (Q × Dm) → ℝ :=
  let qH : H → (Q × Dk) → ℝ := fun h ↦ einopsContract xQ (Function.curry wQ h)
  let kH : H → (K × Dk) → ℝ := fun h ↦ einopsContract xK (Function.curry wK h)
  let vH : H → (K × Dv) → ℝ := fun h ↦ einopsContract xV (Function.curry wV h)
  let headOut : H → (Q × Dv) → ℝ :=
    axisBroadcast H
      (fun p : ((Q × Dk) → ℝ) × ((K × Dk) → ℝ) × ((K × Dv) → ℝ) ↦ sdpa p.1 p.2.1 p.2.2)
      (fun h ↦ (qH h, kH h, vH h))
  let headCat : (Q × (H × Dv)) → ℝ :=
    reindexLinear (fun (q, (h, m)) ↦ (h, (q, m))) (Function.uncurry headOut)
  let wOFlat : ((H × Dv) × Dm) → ℝ :=
    reindexLinear (fun ((h, m), d) ↦ (h, (m, d))) wO
  einopsContract headCat wOFlat

/-- Unfolds `multiHeadAttention` into per-head contractions, broadcasted SDPA, and output
aggregation. -/
theorem multiHeadAttention_def {H Q K Dm Dk Dv : Type*}
    [Fintype H] [Fintype K] [Fintype Dm] [Fintype Dk] [Fintype Dv]
    (wQ : (H × Dm × Dk) → ℝ) (wK : (H × Dm × Dk) → ℝ)
    (wV : (H × Dm × Dv) → ℝ) (wO : (H × Dv × Dm) → ℝ)
    (xQ : (Q × Dm) → ℝ) (xK : (K × Dm) → ℝ) (xV : (K × Dm) → ℝ) :
    multiHeadAttention wQ wK wV wO xQ xK xV =
      einopsContract
        (reindexLinear (fun (q, (h, m)) ↦ (h, (q, m)))
          (Function.uncurry
            (axisBroadcast H
              (fun p : ((Q × Dk) → ℝ) × ((K × Dk) → ℝ) × ((K × Dv) → ℝ) ↦
                sdpa p.1 p.2.1 p.2.2)
              (fun h ↦
                (einopsContract xQ (Function.curry wQ h),
                  einopsContract xK (Function.curry wK h),
                  einopsContract xV (Function.curry wV h))))))
        (reindexLinear (fun ((h, m), d) ↦ (h, (m, d))) wO) := by
  rfl

/-- Explicit index evaluation of `multiHeadAttention` as a double sum over heads `H` and head
value dimension `Dv`. -/
@[simp, grind =]
theorem multiHeadAttention_apply {H Q K Dm Dk Dv : Type*}
    [Fintype H] [Fintype K] [Fintype Dm] [Fintype Dk] [Fintype Dv]
    (wQ : (H × Dm × Dk) → ℝ) (wK : (H × Dm × Dk) → ℝ)
    (wV : (H × Dm × Dv) → ℝ) (wO : (H × Dv × Dm) → ℝ)
    (xQ : (Q × Dm) → ℝ) (xK : (K × Dm) → ℝ) (xV : (K × Dm) → ℝ)
    (q : Q) (d : Dm) :
    multiHeadAttention wQ wK wV wO xQ xK xV (q, d) =
      ∑ h : H, ∑ m : Dv,
        sdpa (einopsContract xQ (Function.curry wQ h))
          (einopsContract xK (Function.curry wK h))
          (einopsContract xV (Function.curry wV h)) (q, m) * wO (h, m, d) := by
  simp only [multiHeadAttention_def, einopsContract_apply, reindexLinear_apply,
    Function.uncurry_apply_pair, axisBroadcast_apply]
  exact Fintype.sum_prod_type _

/-- Scaling the output projection weights `wO` scales `multiHeadAttention` linearly. -/
theorem multiHeadAttention_smul_wO {H Q K Dm Dk Dv : Type*}
    [Fintype H] [Fintype K] [Fintype Dm] [Fintype Dk] [Fintype Dv]
    (c : ℝ) (wQ : (H × Dm × Dk) → ℝ) (wK : (H × Dm × Dk) → ℝ)
    (wV : (H × Dm × Dv) → ℝ) (wO : (H × Dv × Dm) → ℝ)
    (xQ : (Q × Dm) → ℝ) (xK : (K × Dm) → ℝ) (xV : (K × Dm) → ℝ) :
    multiHeadAttention wQ wK wV (c • wO) xQ xK xV =
      c • multiHeadAttention wQ wK wV wO xQ xK xV := by
  ext ⟨q, d⟩
  simp only [Pi.smul_apply, smul_eq_mul, multiHeadAttention_apply, mul_left_comm,
    ← Finset.mul_sum]

/-- Permuting the head axis `H` across all four head weight tensors leaves `multiHeadAttention`
invariant. -/
theorem multiHeadAttention_head_perm_invariant {H Q K Dm Dk Dv : Type*}
    [Fintype H] [Fintype K] [Fintype Dm] [Fintype Dk] [Fintype Dv]
    (e : Equiv.Perm H)
    (wQ : (H × Dm × Dk) → ℝ) (wK : (H × Dm × Dk) → ℝ)
    (wV : (H × Dm × Dv) → ℝ) (wO : (H × Dv × Dm) → ℝ)
    (xQ : (Q × Dm) → ℝ) (xK : (K × Dm) → ℝ) (xV : (K × Dm) → ℝ) :
    multiHeadAttention
        (reindexLinear (Prod.map e id) wQ)
        (reindexLinear (Prod.map e id) wK)
        (reindexLinear (Prod.map e id) wV)
        (reindexLinear (Prod.map e id) wO)
        xQ xK xV =
      multiHeadAttention wQ wK wV wO xQ xK xV := by
  ext ⟨q, d⟩
  have hcurQ : ∀ h : H, Function.curry (reindexLinear (Prod.map e id) wQ) h =
      Function.curry wQ (e h) := fun _ ↦ by ext ⟨_, _⟩; rfl
  have hcurK : ∀ h : H, Function.curry (reindexLinear (Prod.map e id) wK) h =
      Function.curry wK (e h) := fun _ ↦ by ext ⟨_, _⟩; rfl
  have hcurV : ∀ h : H, Function.curry (reindexLinear (Prod.map e id) wV) h =
      Function.curry wV (e h) := fun _ ↦ by ext ⟨_, _⟩; rfl
  simp only [multiHeadAttention_apply, hcurQ, hcurK, hcurV, reindexLinear_apply, Prod.map_apply,
    id_eq]
  exact Fintype.sum_equiv e
    (fun h ↦ ∑ m : Dv,
      sdpa (einopsContract xQ (Function.curry wQ (e h)))
        (einopsContract xK (Function.curry wK (e h)))
        (einopsContract xV (Function.curry wV (e h))) (q, m) * wO (e h, m, d))
    (fun h ↦ ∑ m : Dv,
      sdpa (einopsContract xQ (Function.curry wQ h))
        (einopsContract xK (Function.curry wK h))
        (einopsContract xV (Function.curry wV h)) (q, m) * wO (h, m, d))
    (fun _ ↦ rfl)

/-- When the head axis has a unique element, multi-head attention reduces to single-head `sdpa`
followed by `einopsContract` with the single-head output projection matrix. -/
theorem multiHeadAttention_unique_head {H Q K Dm Dk Dv : Type*}
    [Unique H] [Fintype K] [Fintype Dm] [Fintype Dk] [Fintype Dv]
    (wQ : (H × Dm × Dk) → ℝ) (wK : (H × Dm × Dk) → ℝ)
    (wV : (H × Dm × Dv) → ℝ) (wO : (H × Dv × Dm) → ℝ)
    (xQ : (Q × Dm) → ℝ) (xK : (K × Dm) → ℝ) (xV : (K × Dm) → ℝ) :
    multiHeadAttention wQ wK wV wO xQ xK xV =
      einopsContract
        (sdpa
          (einopsContract xQ (Function.curry wQ default))
          (einopsContract xK (Function.curry wK default))
          (einopsContract xV (Function.curry wV default)))
        (Function.curry wO default) := by
  ext ⟨q, d⟩
  simp only [multiHeadAttention_apply, Fintype.sum_unique, einopsContract_apply,
    Function.curry_apply]

/-- When `H = Unit`, multi-head attention reduces to single-head `sdpa` followed by
`einopsContract` with the single-head output projection matrix. -/
theorem multiHeadAttention_unit_head {Q K Dm Dk Dv : Type*}
    [Fintype K] [Fintype Dm] [Fintype Dk] [Fintype Dv]
    (wQ : (Unit × Dm × Dk) → ℝ) (wK : (Unit × Dm × Dk) → ℝ)
    (wV : (Unit × Dm × Dv) → ℝ) (wO : (Unit × Dv × Dm) → ℝ)
    (xQ : (Q × Dm) → ℝ) (xK : (K × Dm) → ℝ) (xV : (K × Dm) → ℝ) :
    multiHeadAttention wQ wK wV wO xQ xK xV =
      einopsContract
        (sdpa
          (einopsContract xQ (Function.curry wQ ()))
          (einopsContract xK (Function.curry wK ()))
          (einopsContract xV (Function.curry wV ())))
        (Function.curry wO ()) :=
  multiHeadAttention_unique_head wQ wK wV wO xQ xK xV

end MultiHeadAttention

/-! ### 4. Concrete Non-Degenerate `Fin 2` Attention Benchmark -/

section Benchmark

private def mat2 (a b c d : ℝ) : (Fin 2 × Fin 2) → ℝ :=
  fun (i, j) ↦ if i.1 = 0 then (if j.1 = 0 then a else b) else (if j.1 = 0 then c else d)

private def tensor2 (a0 b0 c0 d0 a1 b1 c1 d1 : ℝ) : (Fin 2 × Fin 2 × Fin 2) → ℝ :=
  fun (h, p) ↦ if h.1 = 0 then mat2 a0 b0 c0 d0 p else mat2 a1 b1 c1 d1 p

/-- Concrete 2-query × 2-model-dim input query matrix. -/
def benchXQ : (Fin 2 × Fin 2) → ℝ := mat2 1 2 (-1) 3

/-- Concrete 2-key × 2-model-dim input key matrix. -/
def benchXK : (Fin 2 × Fin 2) → ℝ := mat2 2 (-1) 1 1

/-- Concrete 2-key × 2-model-dim input value matrix. -/
def benchXV : (Fin 2 × Fin 2) → ℝ := mat2 1 4 2 (-2)

/-- Concrete 2-head query projection tensor `(Fin 2 × Fin 2 × Fin 2) → ℝ`. -/
def benchWQ : (Fin 2 × Fin 2 × Fin 2) → ℝ := tensor2 1 0 1 2 0 1 (-1) 1

/-- Concrete 2-head key projection tensor `(Fin 2 × Fin 2 × Fin 2) → ℝ`. -/
def benchWK : (Fin 2 × Fin 2 × Fin 2) → ℝ := tensor2 1 1 0 1 2 0 1 (-1)

/-- Concrete 2-head value projection tensor `(Fin 2 × Fin 2 × Fin 2) → ℝ`. -/
def benchWV : (Fin 2 × Fin 2 × Fin 2) → ℝ := tensor2 1 (-1) 2 1 0 2 1 1

/-- Concrete 2-head output projection tensor `(Fin 2 × Fin 2 × Fin 2) → ℝ`. -/
def benchWO : (Fin 2 × Fin 2 × Fin 2) → ℝ := tensor2 1 2 (-1) 1 2 (-1) 1 3

/-- The two heads of the concrete benchmark carry distinct projections. -/
theorem bench_heads_distinct :
    Function.curry benchWQ 0 ≠ Function.curry benchWQ 1 := by
  intro h
  have h00 := congrFun h (0, 0)
  simp only [Function.curry_apply, benchWQ, tensor2, mat2] at h00
  norm_num at h00

/-- Explicit contraction verification on head `0` value projection `benchXV` with `benchWV`. -/
theorem bench_contract_eval :
    einopsContract benchXV (Function.curry benchWV 0) (0, 0) = 9 ∧
      einopsContract benchXV (Function.curry benchWV 0) (1, 0) = -2 := by
  constructor <;>
  · simp only [einopsContract_apply, Fin.sum_univ_two, benchXV, benchWV, tensor2, mat2,
      Function.curry_apply]
    norm_num

/-- Softmax weights for head `0` query `0` are non-uniform and sum to `1`. -/
theorem bench_softmax_sum_eq_one :
    let q0 := einopsContract benchXQ (Function.curry benchWQ 0)
    let k0 := einopsContract benchXK (Function.curry benchWK 0)
    sdpaScores q0 k0 (0, 0) ≠ sdpaScores q0 k0 (0, 1) ∧
      ∑ j : Fin 2, softmax (fun j' ↦ sdpaScores q0 k0 (0, j')) j = 1 := by
  dsimp
  refine ⟨?_, softmax_sum_eq_one _⟩
  intro h
  simp only [sdpaScores_apply, einopsContract_apply, Fin.sum_univ_two,
    benchXQ, benchXK, benchWQ, benchWK, tensor2, mat2, Function.curry_apply] at h
  have hsqrt : (Real.sqrt (Fintype.card (Fin 2)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hmul := mul_left_cancel₀ hsqrt h
  norm_num at hmul

/-- Concrete verification of `sdpa_value_bounds` on head `0`, query `0`, coordinate `0`:
the attention output lies in the value range `[-2, 9]`. -/
theorem bench_sdpa_value_bounds :
    let q0 := einopsContract benchXQ (Function.curry benchWQ 0)
    let k0 := einopsContract benchXK (Function.curry benchWK 0)
    let v0 := einopsContract benchXV (Function.curry benchWV 0)
    (-2 : ℝ) ≤ sdpa q0 k0 v0 (0, 0) ∧ sdpa q0 k0 v0 (0, 0) ≤ 9 := by
  dsimp
  refine sdpa_value_bounds _ _ _ 0 0 (-2) 9 ?_ ?_ <;>
  · intro j
    fin_cases j <;>
    · simp only [einopsContract_apply, Fin.sum_univ_two, benchXV, benchWV, tensor2, mat2,
        Function.curry_apply]
      norm_num

/-- Concrete verification of `multiHeadAttention_head_perm_invariant` under swapping the two heads
of the benchmark model. -/
theorem bench_mha_head_perm_invariant :
    multiHeadAttention
        (reindexLinear (Prod.map (Equiv.swap (0 : Fin 2) 1) id) benchWQ)
        (reindexLinear (Prod.map (Equiv.swap (0 : Fin 2) 1) id) benchWK)
        (reindexLinear (Prod.map (Equiv.swap (0 : Fin 2) 1) id) benchWV)
        (reindexLinear (Prod.map (Equiv.swap (0 : Fin 2) 1) id) benchWO)
        benchXQ benchXK benchXV =
      multiHeadAttention benchWQ benchWK benchWV benchWO benchXQ benchXK benchXV :=
  multiHeadAttention_head_perm_invariant (Equiv.swap (0 : Fin 2) 1)
    benchWQ benchWK benchWV benchWO benchXQ benchXK benchXV

end Benchmark

end Papers.arxiv_2404_00249
