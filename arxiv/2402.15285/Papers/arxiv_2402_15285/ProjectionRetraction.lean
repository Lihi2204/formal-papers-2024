module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Sommer, Robert Gruhlke, Max Kirstein,
   Martin Eigel, Claudia Schillings, "Generative Modelling with Tensor Train approximations of
   Hamilton--Jacobi--Bellman equations", arXiv:2402.15285 (v1),
   https://arxiv.org/abs/2402.15285v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15285.Defs
public import Papers.arxiv_2402_15285.LinearOperators
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.Analysis.Matrix.LowRankTangent

/-!
# Polynomial Projection, Parseval Error, and TT-HOSVD Retraction

Continuous and discrete polynomial truncation projections, exact Parseval $L^2(K)$ truncation
error identities, and constructive sequential-SVD Tensor Train rounding (`arXiv:2402.15285v1`,
`03_TTs.tex`, lines 500–524, `\eqref{eq:projection}`–`\eqref{eq:retraction_op}`) under standard Lean
axioms:

1. **Continuous and discrete polynomial projections** (`\eqref{eq:projection}`,
   `\eqref{eq:discrete_projection}`): $L^2(K)$ orthogonal Legendre
   projection `polyProjOp`, degree-truncation linear map `discreteProjOp`, zero-padding right
   inverse `discreteZeroExtend`, intertwining identity `polyProjOp_polyEval_eq`, idempotence on
   `polySpace`, and Tensor Train bond-rank preservation `admitsTTWithRanks_discreteProjOp`.
2. **Parseval truncation error and multivariate index-set discrepancy** (`03_TTs.tex`,
   lines 515–518): exact Parseval formula `integral_polyProjOp_sub_sq_eq` over the complement
   $\{\bm{\alpha} \in [\bm{m}] : \neg (\forall i,\, \alpha_i \le n_i)\}$ with Frobenius norm
   bridges, univariate agreement for $d = 1$, and bivariate counterexample
   `not_parseval_strict_corner_sum_two` showing that the strict-corner sum over
   $\{\bm{\alpha} : \forall i,\, \alpha_i \ge n_i + 1\}$ omits mixed-degree hyperbolic modes.
3. **Constructive sequential-SVD Tensor Train rounding / retraction** (`03_TTs.tex`,
   lines 519–524, `\eqref{eq:retraction_op}`): left-to-right truncated-SVD sweep `ttHosvdDecomp`
   and `ttHosvdRound` built from `Matrix.bestRankApprox` and orthonormal column-space bases,
   establishing bounded TT rank (`admitsTTWithRanks_ttHosvdRound`), exact reproduction on
   `AdmitsTTWithRanks r` (`ttHosvdRound_eq_self_of_admitsTTWithRanks`), zero preservation
   (`ttHosvdRound_zero`), fixed-rank manifold retraction
   (`ttHosvdRound_mem_lowRankTTManifold_of_hasTTRank`), and a strict rank-reduction witness on
   $2 \times 2$ tensors.
-/

public section

namespace Papers.arxiv_2402_15285

open Finset Matrix MeasureTheory TensorTrain
open scoped InnerProductSpace

/-! ### 1. Continuous and Discrete Polynomial Projections and Parseval Identity
(`03_TTs.tex`, lines 500–518, `\eqref{eq:projection}`–`\eqref{eq:discrete_projection}`) -/

section PolynomialProjection

/-- Continuous $L^2(K)$ orthonormal Legendre polynomial projection onto
$\mathrm{span}\,\Pi_{\bm{n}}$ mapping $f$ to
$\sum_{\bm{\alpha} \le \bm{n}} \langle p_{\bm{\alpha}}, f \rangle_{L^2(K)} p_{\bm{\alpha}}$. -/
@[expose]
noncomputable def polyProjOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  polyEval a b n (l2LegendreCoeff a b n f)

theorem polyProjOp_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    polyProjOp a b n f = polyEval a b n (l2LegendreCoeff a b n f) := rfl

theorem polyProjOp_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    polyProjOp a b n f x = polyEval a b n (l2LegendreCoeff a b n f) x := rfl

/-- Explicit $L^2(K)$ inner-product sum expansion of `polyProjOp`. -/
theorem polyProjOp_eq_sum_integral {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    polyProjOp a b n f x =
      ∑ α : (i : Fin d) → Fin (n i + 1),
        (∫ y in hypercube a b, f y * tensorLegendre a b (fun i ↦ (α i).1) y) *
          tensorLegendre a b (fun i ↦ (α i).1) x := rfl

/-- Every projected function `polyProjOp a b n f` belongs to `polySpace a b n`. -/
theorem polyProjOp_mem_polySpace {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) : polyProjOp a b n f ∈ polySpace a b n :=
  ⟨l2LegendreCoeff a b n f, rfl⟩

/-- Discrete coefficient truncation linear map $\bm{P}_{\bm{m},\bm{n}} :
\mathbb{R}^{\bm{m}+1} \to \mathbb{R}^{\bm{n}+1}$ for $\bm{n} \le \bm{m}$. -/
@[expose]
def discreteProjOp {d : ℕ} {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i) :
    (((i : Fin d) → Fin (m i + 1)) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin (n i + 1)) → ℝ) where
  toFun A α := A fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (α i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem discreteProjOp_apply {d : ℕ} {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i)
    (A : ((i : Fin d) → Fin (m i + 1)) → ℝ) (α : (i : Fin d) → Fin (n i + 1)) :
    discreteProjOp hnm A α = A fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (α i) := rfl

private lemma castLE_pi_injective {d : ℕ} {n m : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i) :
    Function.Injective (fun (β : (i : Fin d) → Fin (n i + 1)) i ↦
      Fin.castLE (Nat.succ_le_succ (hnm i)) (β i)) :=
  fun _ _ h ↦ funext fun i ↦ Fin.castLE_injective _ (congr_fun h i)

/-- Zero-extension linear embedding $\mathbb{R}^{\bm{n}+1} \to \mathbb{R}^{\bm{m}+1}$ for
$\bm{n} \le \bm{m}$, padding entries outside $\{\bm{\alpha} : \forall i,\, \alpha_i \le n_i\}$ by
zero. -/
@[expose]
def discreteZeroExtend {d : ℕ} {n m : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i) :
    (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin (m i + 1)) → ℝ) where
  toFun B α :=
    ∑ β : (i : Fin d) → Fin (n i + 1),
      if (fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (β i)) = α then B β else 0
  map_add' B₁ B₂ := by
    ext α; dsimp; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' c B := by
    ext α; dsimp; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

theorem discreteZeroExtend_apply {d : ℕ} {n m : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i)
    (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) (α : (i : Fin d) → Fin (m i + 1)) :
    discreteZeroExtend hnm B α =
      if h : ∀ i, (α i).1 ≤ n i then B fun i ↦ ⟨(α i).1, Nat.lt_succ_of_le (h i)⟩ else 0 := by
  change (∑ β : (i : Fin d) → Fin (n i + 1),
    if (fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (β i)) = α then B β else 0) = _
  split_ifs with h
  · let β₀ : (i : Fin d) → Fin (n i + 1) := fun i ↦ ⟨(α i).1, Nat.lt_succ_of_le (h i)⟩
    have hβ₀ : (fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (β₀ i)) = α :=
      funext fun i ↦ Fin.ext rfl
    rw [Finset.sum_eq_single β₀
      (fun β _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (castLE_pi_injective hnm (heq.trans hβ₀.symm)) hne)
      (fun hnot ↦ absurd (Finset.mem_univ β₀) hnot), ite_eq_left_iff.mpr fun hne ↦ absurd hβ₀ hne]
  · refine Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr ?_
    rintro rfl
    exact absurd (fun i ↦ Nat.le_of_lt_succ (β i).2) h

@[simp]
theorem discreteZeroExtend_castLE {d : ℕ} {n m : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i)
    (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) (β : (i : Fin d) → Fin (n i + 1)) :
    discreteZeroExtend hnm B (fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (β i)) = B β := by
  have hle : ∀ i, (Fin.castLE (Nat.succ_le_succ (hnm i)) (β i)).1 ≤ n i :=
    fun i ↦ Nat.le_of_lt_succ (β i).2
  rw [discreteZeroExtend_apply]; split_ifs with h
  · congr 1
  · exact absurd hle h

/-- `discreteZeroExtend hnm` is a right inverse to `discreteProjOp hnm`. -/
@[simp]
theorem discreteProjOp_discreteZeroExtend {d : ℕ} {n m : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i)
    (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteProjOp hnm (discreteZeroExtend hnm B) = B := by ext β; simp

/-- Zero-extending a degree-$\bm{n}$ coefficient tensor to degree $\bm{m} \ge \bm{n}$ preserves
its Legendre polynomial evaluation `polyEval`. -/
theorem polyEval_discreteZeroExtend {d : ℕ} {a b : Fin d → ℝ} {n m : Fin d → ℕ}
    (hnm : ∀ i, n i ≤ m i) (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    polyEval a b m (discreteZeroExtend hnm B) = polyEval a b n B := by
  ext x
  let emb : ((i : Fin d) → Fin (n i + 1)) → ((i : Fin d) → Fin (m i + 1)) :=
    fun β i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (β i)
  rw [polyEval_def, polyEval_def,
    ← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _) fun α _ hnot ↦ ?_,
    Finset.sum_image fun _ _ _ _ h ↦ castLE_pi_injective hnm h]
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    change discreteZeroExtend hnm B (emb β) * _ = _
    rw [discreteZeroExtend_castLE]; rfl
  · have hα : ¬ ∀ i, (α i).1 ≤ n i := fun hle ↦ hnot <| Finset.mem_image.mpr
      ⟨fun i ↦ ⟨(α i).1, Nat.lt_succ_of_le (hle i)⟩, Finset.mem_univ _,
        funext fun i ↦ Fin.ext rfl⟩
    rw [discreteZeroExtend_apply]; simp only [hα, ↓reduceDIte, zero_mul]

/-- Truncated $L^2(K)$ Legendre coefficients of `polyEval a b m A` for $\bm{n} \le \bm{m}$ coincide
with `discreteProjOp hnm A`. -/
theorem l2LegendreCoeff_polyEval_of_le {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i) (A : ((i : Fin d) → Fin (m i + 1)) → ℝ) :
    l2LegendreCoeff a b n (polyEval a b m A) = discreteProjOp hnm A := by
  ext β; simpa [l2LegendreCoeff_def, discreteProjOp_apply] using
    integral_polyEval_mul_tensorLegendre hab m A
      (fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (β i))

/-- Continuous polynomial projection onto $\mathrm{span}\,\Pi_{\bm{n}}$ of $v_{\bm{A}}$ with
$\bm{n} \le \bm{m}$ equals $v_{\bm{P}_{\bm{m},\bm{n}} \bm{A}}$. -/
theorem polyProjOp_polyEval_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i) (A : ((i : Fin d) → Fin (m i + 1)) → ℝ) :
    polyProjOp a b n (polyEval a b m A) = polyEval a b n (discreteProjOp hnm A) := by
  rw [polyProjOp_def, l2LegendreCoeff_polyEval_of_le hab hnm]

/-- `polyProjOp a b n` acts as the identity on polynomials `polyEval a b n A` of degree at most
$\bm{n}$. -/
@[simp]
theorem polyProjOp_polyEval_self {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    polyProjOp a b n (polyEval a b n A) = polyEval a b n A := by
  rw [polyProjOp_def, l2LegendreCoeff_polyEval hab]

/-- `polyProjOp a b n` fixes every element of `polySpace a b n`. -/
theorem polyProjOp_eq_self_of_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) {f : (Fin d → ℝ) → ℝ} (hf : f ∈ polySpace a b n) :
    polyProjOp a b n f = f :=
  polyEval_l2LegendreCoeff_of_mem_polySpace hab n hf

/-- Idempotence of `polyProjOp a b n` on arbitrary functions `f : (Fin d → ℝ) → ℝ`. -/
theorem polyProjOp_idem {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    polyProjOp a b n (polyProjOp a b n f) = polyProjOp a b n f :=
  polyProjOp_eq_self_of_mem_polySpace hab n (polyProjOp_mem_polySpace a b n f)

/-- Discrete degree truncation `discreteProjOp hnm` preserves `TensorTrain.AdmitsTTWithRanks r`
by restricting each Tensor Train core along mode indices. -/
theorem admitsTTWithRanks_discreteProjOp {d : ℕ} {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i)
    {r : Fin (d + 1) → ℕ} {A : ((i : Fin d) → Fin (m i + 1)) → ℝ}
    (hA : TensorTrain.AdmitsTTWithRanks r A) :
    TensorTrain.AdmitsTTWithRanks r (discreteProjOp hnm A) := by
  obtain ⟨hr0, hrd, T, hT⟩ := (TensorTrain.admitsTTWithRanks_def r A).mp hA
  let T' : TensorTrain.TTDecomposition d (fun i ↦ n i + 1) r ℝ :=
    { cores := fun p a s b ↦ T.cores p a (Fin.castLE (Nat.succ_le_succ (hnm p)) s) b }
  have hpref : ∀ (k : ℕ) (hk : k ≤ d) (α : (i : Fin d) → Fin (n i + 1)),
      T'.prefixMat k hk α =
        T.prefixMat k hk (fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (α i)) := by
    intro k hk α; induction k with
    | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
    | succ k ih =>
      rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
        ih (Nat.le_of_succ_le hk)]
      congr 1; ext a b; rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply]
  refine (TensorTrain.admitsTTWithRanks_def r _).mpr ⟨hr0, hrd, T', fun α ↦ ?_⟩
  rw [hpref d le_rfl α, hT, discreteProjOp_apply]

/-- Parseval $L^2(K)$ norm identity for `polyEval`: $\int_K v_{\bm{C}}(x)^2\,\mathrm{d}x =
\sum_{\bm{\alpha}} \bm{C}[\bm{\alpha}]^2$. -/
theorem integral_polyEval_sq_eq_sum_sq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (m : Fin d → ℕ) (C : ((i : Fin d) → Fin (m i + 1)) → ℝ) :
    (∫ x in hypercube a b, (polyEval a b m C x) ^ 2) =
      ∑ α : (i : Fin d) → Fin (m i + 1), (C α) ^ 2 := by
  have hcpt : IsCompact (hypercube a b) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_eval : Continuous (polyEval a b m C) := by
    rw [show polyEval a b m C = ∑ α : (i : Fin d) → Fin (m i + 1),
        fun x ↦ C α * tensorLegendre a b (fun i ↦ (α i).1) x by ext x; simp [polyEval_def]]
    exact Finset.sum_induction _ (fun g : (Fin d → ℝ) → ℝ ↦ Continuous g)
      (fun _ _ hf hg ↦ hf.add hg) continuous_const fun α _ ↦
        continuous_const.mul (continuous_tensorLegendre a b _)
  have hexp : (fun x : Fin d → ℝ ↦ (polyEval a b m C x) ^ 2) =
      fun x ↦ ∑ α : (i : Fin d) → Fin (m i + 1),
        C α * (polyEval a b m C x * tensorLegendre a b (fun i ↦ (α i).1) x) := by
    ext x; rw [sq, polyEval_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun α _ ↦ ?_]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul, integral_polyEval_mul_tensorLegendre hab m C α, sq]
  · exact (continuous_const.mul
      (hcont_eval.mul (continuous_tensorLegendre a b _))).continuousOn.integrableOn_compact hcpt

private lemma sum_sq_zeroExtend_proj_sub {d : ℕ} {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i)
    (A : ((i : Fin d) → Fin (m i + 1)) → ℝ) :
    (∑ α : (i : Fin d) → Fin (m i + 1),
      ((discreteZeroExtend hnm (discreteProjOp hnm A) - A) α) ^ 2) =
      ∑ α ∈ Finset.univ.filter (fun α : (i : Fin d) → Fin (m i + 1) ↦ ¬ ∀ i, (α i).1 ≤ n i),
        (A α) ^ 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun α : (i : Fin d) → Fin (m i + 1) ↦ ∀ i, (α i).1 ≤ n i)]
  have h1 : (∑ α ∈ Finset.univ.filter (fun α : (i : Fin d) → Fin (m i + 1) ↦ ∀ i, (α i).1 ≤ n i),
      ((discreteZeroExtend hnm (discreteProjOp hnm A) - A) α) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hle : ∀ i, (α i).1 ≤ n i := (Finset.mem_filter.mp hα).2
    have heq : (fun i ↦ Fin.castLE (Nat.succ_le_succ (hnm i))
        ⟨(α i).1, Nat.lt_succ_of_le (hle i)⟩) = α := funext fun i ↦ Fin.ext rfl
    rw [Pi.sub_apply, discreteZeroExtend_apply]; split_ifs
    simp only [discreteProjOp_apply, heq, sub_self, sq, mul_zero]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hnle : ¬ ∀ i, (α i).1 ≤ n i := (Finset.mem_filter.mp hα).2
  rw [Pi.sub_apply, discreteZeroExtend_apply]; split_ifs
  rw [zero_sub, neg_sq]

/-- Exact Parseval $L^2(K)$ polynomial truncation error over the eliminated index set
$\{\bm{\alpha} \in [\bm{m}] : \neg (\forall i,\, \alpha_i \le n_i)\}$. -/
theorem integral_polyProjOp_sub_sq_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i) (A : ((i : Fin d) → Fin (m i + 1)) → ℝ) :
    (∫ x in hypercube a b, (polyProjOp a b n (polyEval a b m A) x - polyEval a b m A x) ^ 2) =
      ∑ α ∈ Finset.univ.filter (fun α : (i : Fin d) → Fin (m i + 1) ↦ ¬ ∀ i, (α i).1 ≤ n i),
        (A α) ^ 2 := by
  have hsub : (fun x ↦ (polyProjOp a b n (polyEval a b m A) x - polyEval a b m A x) ^ 2) =
      fun x ↦ (polyEval a b m (discreteZeroExtend hnm (discreteProjOp hnm A) - A) x) ^ 2 := by
    ext x
    rw [polyProjOp_polyEval_eq hab hnm A, ← polyEval_discreteZeroExtend hnm (discreteProjOp hnm A),
      polyEval_sub]
  rw [hsub, integral_polyEval_sq_eq_sum_sq hab m, sum_sq_zeroExtend_proj_sub hnm A]

/-- Frobenius-norm form of the $L^2(K)$ polynomial truncation error:
$\|\mathcal{P}_{\bm{m},\bm{n}} v_{\bm{A}} - v_{\bm{A}}\|_{L^2(K)}^2 =
\|\mathrm{ext}(\bm{P}_{\bm{m},\bm{n}}\bm{A}) - \bm{A}\|_F^2$. -/
theorem integral_polyProjOp_sub_sq_eq_frobeniusNorm_sub_sq {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i)
    (A : ((i : Fin d) → Fin (m i + 1)) → ℝ) :
    (∫ x in hypercube a b, (polyProjOp a b n (polyEval a b m A) x - polyEval a b m A x) ^ 2) =
      (Matrix.frobeniusNorm (discreteZeroExtend hnm (discreteProjOp hnm A) - A)) ^ 2 := by
  rw [integral_polyProjOp_sub_sq_eq hab hnm A, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
    ← sum_sq_zeroExtend_proj_sub hnm A]
  exact Finset.sum_congr rfl fun _ _ ↦ sq _

/-- Pythagorean Frobenius-norm difference form of the $L^2(K)$ polynomial truncation error:
$\|\mathcal{P}_{\bm{m},\bm{n}} v_{\bm{A}} - v_{\bm{A}}\|_{L^2(K)}^2 =
\|\bm{A}\|_F^2 - \|\bm{P}_{\bm{m},\bm{n}}\bm{A}\|_F^2$. -/
theorem integral_polyProjOp_sub_sq_eq_frobeniusNorm_sq_sub {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {m n : Fin d → ℕ} (hnm : ∀ i, n i ≤ m i)
    (A : ((i : Fin d) → Fin (m i + 1)) → ℝ) :
    (∫ x in hypercube a b, (polyProjOp a b n (polyEval a b m A) x - polyEval a b m A x) ^ 2) =
      (Matrix.frobeniusNorm A) ^ 2 - (Matrix.frobeniusNorm (discreteProjOp hnm A)) ^ 2 := by
  rw [integral_polyProjOp_sub_sq_eq hab hnm A, Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm,
    Matrix.frobeniusInner_def, Matrix.frobeniusInner_def]
  simp_rw [← sq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun α : (i : Fin d) → Fin (m i + 1) ↦ ∀ i, (α i).1 ≤ n i) (fun α ↦ (A α) ^ 2)]
  have hkept : (∑ α ∈ Finset.univ.filter
        (fun α : (i : Fin d) → Fin (m i + 1) ↦ ∀ i, (α i).1 ≤ n i), (A α) ^ 2) =
      ∑ β : (i : Fin d) → Fin (n i + 1), (discreteProjOp hnm A β) ^ 2 := by
    let emb : ((i : Fin d) → Fin (n i + 1)) → ((i : Fin d) → Fin (m i + 1)) :=
      fun β i ↦ Fin.castLE (Nat.succ_le_succ (hnm i)) (β i)
    have himg : Finset.univ.filter
        (fun α : (i : Fin d) → Fin (m i + 1) ↦ ∀ i, (α i).1 ≤ n i) = Finset.univ.image emb := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hle ↦ ⟨fun i ↦ ⟨(α i).1, Nat.lt_succ_of_le (hle i)⟩,
        funext fun i ↦ Fin.ext rfl⟩, ?_⟩
      rintro ⟨β, rfl⟩ i
      exact Nat.le_of_lt_succ (β i).2
    rw [himg, Finset.sum_image fun _ _ _ _ h ↦ castLE_pi_injective hnm h]
    rfl
  rw [hkept, add_sub_cancel_left]

/-- In dimension $d = 1$, the complement condition $\neg (\forall i,\, \alpha_i \le n_i)$ coincides
with the lower-bound condition $\forall i,\, n_i + 1 \le \alpha_i$. -/
theorem not_forall_le_iff_forall_succ_le_fin_one {n m : Fin 1 → ℕ}
    (α : (i : Fin 1) → Fin (m i + 1)) :
    (¬ ∀ i : Fin 1, (α i).1 ≤ n i) ↔ ∀ i : Fin 1, n i + 1 ≤ (α i).1 := by
  constructor
  · intro h i
    rw [Subsingleton.elim i 0]
    have h0 : ¬ (α 0).1 ≤ n 0 := fun hle ↦ h fun j ↦ by rw [Subsingleton.elim j 0]; exact hle
    omega
  · intro h hall
    have h1 := h 0
    have h2 := hall 0
    omega

/-- Univariate ($d = 1$) agreement of the Parseval truncation error with the lower-bounded sum
$\sum_{\alpha_1 = n_1 + 1}^{m_1} \bm{A}[\alpha_1]^2$. -/
theorem integral_polyProjOp_sub_sq_eq_fin_one {a b : Fin 1 → ℝ} (hab : ∀ i, a i < b i)
    {m n : Fin 1 → ℕ} (hnm : ∀ i, n i ≤ m i) (A : ((i : Fin 1) → Fin (m i + 1)) → ℝ) :
    (∫ x in hypercube a b, (polyProjOp a b n (polyEval a b m A) x - polyEval a b m A x) ^ 2) =
      ∑ α ∈ Finset.univ.filter (fun α : (i : Fin 1) → Fin (m i + 1) ↦ ∀ i, n i + 1 ≤ (α i).1),
        (A α) ^ 2 := by
  rw [integral_polyProjOp_sub_sq_eq hab hnm A]
  congr 1; ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_forall_le_iff_forall_succ_le_fin_one α

/-- Bivariate counterexample ($d = 2$, $K = [-1, 1]^2$, $\bm{n} = (0, 0)$, $\bm{m} = (1, 1)$,
$\bm{A} = e_{(1, 0)}$) showing that the true $L^2(K)$ squared projection error equals $1$, whereas
the strict-corner sum $\sum_{\alpha_1 = n_1 + 1}^{m_1} \sum_{\alpha_2 = n_2 + 1}^{m_2}
\bm{A}[\alpha_1, \alpha_2]^2$ equals $0$. -/
theorem not_parseval_strict_corner_sum_two :
    let a : Fin 2 → ℝ := fun _ ↦ -1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let n : Fin 2 → ℕ := fun _ ↦ 0
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let A : ((i : Fin 2) → Fin (m i + 1)) → ℝ := Pi.single (![1, 0] : Fin 2 → Fin 2) 1
    (∫ x in hypercube a b, (polyProjOp a b n (polyEval a b m A) x - polyEval a b m A x) ^ 2) = 1 ∧
      (∑ α ∈ Finset.univ.filter
          (fun α : (i : Fin 2) → Fin (m i + 1) ↦ ∀ i, n i + 1 ≤ (α i).1), (A α) ^ 2) = 0 ∧
      (∫ x in hypercube a b,
          (polyProjOp a b n (polyEval a b m A) x - polyEval a b m A x) ^ 2) ≠
        ∑ α ∈ Finset.univ.filter
          (fun α : (i : Fin 2) → Fin (m i + 1) ↦ ∀ i, n i + 1 ≤ (α i).1), (A α) ^ 2 := by
  intro a b n m A
  have hab : ∀ i : Fin 2, a i < b i := fun _ ↦ by norm_num [a, b]
  have hnm : ∀ i : Fin 2, n i ≤ m i := fun _ ↦ by simp [n, m]
  let idx₀ : Fin 2 → Fin 2 := ![1, 0]
  have herr : (∫ x in hypercube a b,
      (polyProjOp a b n (polyEval a b m A) x - polyEval a b m A x) ^ 2) = 1 := by
    rw [integral_polyProjOp_sub_sq_eq hab hnm A]
    have hmem : idx₀ ∈ Finset.univ.filter
        (fun α : (i : Fin 2) → Fin (m i + 1) ↦ ¬ ∀ i, (α i).1 ≤ n i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hall
      have h0 := hall 0
      simp [idx₀, n] at h0
    rw [Finset.sum_eq_single idx₀
      (fun α _ hne ↦ by simp [A, idx₀, Pi.single_eq_of_ne hne])
      (fun hnot ↦ absurd hmem hnot)]
    simp [A, idx₀]
  have hcorner : (∑ α ∈ Finset.univ.filter
      (fun α : (i : Fin 2) → Fin (m i + 1) ↦ ∀ i, n i + 1 ≤ (α i).1), (A α) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hne : α ≠ idx₀ := by
      rintro rfl
      have h1 := (Finset.mem_filter.mp hα).2 1
      simp [idx₀, n] at h1
    simp [A, idx₀, Pi.single_eq_of_ne hne]
  exact ⟨herr, hcorner, by rw [herr, hcorner]; exact one_ne_zero⟩

end PolynomialProjection

/-! ### 2. Constructive Sequential-SVD Tensor Train Rounding / Retraction Operator $\bm{R}_{\bm{r}}$
(`03_TTs.tex`, lines 519–524, `\eqref{eq:retraction_op}`) -/

section TTHosvdRetraction

/-- Orthonormal-column left factor $U \in \mathbb{R}^{I \times r_k}$ of `M.toEuclideanLin`. -/
private noncomputable def colSpaceLeftFactor {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq J] (rk : ℕ) (M : Matrix I J ℝ) : Matrix I (Fin rk) ℝ :=
  let W := LinearMap.range M.toEuclideanLin
  let e := stdOrthonormalBasis ℝ W
  Matrix.of fun i γ ↦
    if hγ : γ.1 < Module.finrank ℝ W then ((e ⟨γ.1, hγ⟩ : W) : EuclideanSpace ℝ I).ofLp i else 0

/-- Right factor $V = U^{\mathsf{T}} M \in \mathbb{R}^{r_k \times J}$ paired with
`colSpaceLeftFactor`. -/
private noncomputable def colSpaceRightFactor {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq J] (rk : ℕ) (M : Matrix I J ℝ) : Matrix (Fin rk) J ℝ :=
  (colSpaceLeftFactor rk M).transpose * M

private lemma colSpaceLeftFactor_mul_rightFactor {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq J] {rk : ℕ} {M : Matrix I J ℝ} (hM : M.rank ≤ rk) :
    colSpaceLeftFactor rk M * colSpaceRightFactor rk M = M := by
  let W := LinearMap.range M.toEuclideanLin
  let e := stdOrthonormalBasis ℝ W
  have hfin : Module.finrank ℝ W ≤ rk := by rwa [← M.rank_eq_finrank_range_toEuclideanLin]
  ext i j
  let xj : EuclideanSpace ℝ J := WithLp.toLp 2 (Pi.single j 1)
  have hcol : ∀ i' : I, (M.toEuclideanLin xj).ofLp i' = M i' j := fun i' ↦ by
    change (M *ᵥ Pi.single j 1) i' = M i' j; simp [Matrix.mulVec_single]
  let wj : W := ⟨M.toEuclideanLin xj, LinearMap.mem_range_self M.toEuclideanLin xj⟩
  let φ : W →ₗ[ℝ] (I → ℝ) := (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap.comp W.subtype
  have hrepr := congr_fun (congr_arg φ (e.sum_repr' wj)) i
  rw [map_sum, Finset.sum_apply] at hrepr
  have hrepr' : (∑ t : Fin (Module.finrank ℝ W),
      ⟪e t, wj⟫_ℝ * ((e t : W) : EuclideanSpace ℝ I).ofLp i) = M i j := by
    rw [← hcol i]; change _ = φ wj i; rw [← hrepr]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl
  rw [← hrepr', Matrix.mul_apply,
    ← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hfin)) (Finset.subset_univ _)
      (fun γ _ hnot ↦ by
        have hγ : ¬ γ.1 < Module.finrank ℝ W := fun hlt ↦
          hnot (Finset.mem_image.mpr ⟨⟨γ.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [colSpaceLeftFactor, W, hγ]),
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hfin h]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hleft : colSpaceLeftFactor rk M i (Fin.castLE hfin t) =
      ((e t : W) : EuclideanSpace ℝ I).ofLp i := by simp [colSpaceLeftFactor, W, e]
  have hright : colSpaceRightFactor rk M (Fin.castLE hfin t) j = ⟪e t, wj⟫_ℝ := by
    rw [colSpaceRightFactor, Matrix.mul_apply, Submodule.coe_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    simp [Matrix.transpose_apply, colSpaceLeftFactor, W, e, wj, hcol i', mul_comm]
  rw [hleft, hright, mul_comm]

private abbrev PrefixIdx {d : ℕ} (m : Fin d → ℕ) (k : ℕ) : Type :=
  (q : {q : Fin d // q.1 < k}) → Fin (m q.1)
private abbrev SuffixIdx {d : ℕ} (m : Fin d → ℕ) (k : ℕ) : Type :=
  (q : {q : Fin d // k ≤ q.1}) → Fin (m q.1)
private def tailSuffixIdx {d : ℕ} {m : Fin d → ℕ} (k : ℕ)
    (idx : (i : Fin d) → Fin (m i)) : SuffixIdx m k := fun q ↦ idx q.1

private def consSuffixIdx {d : ℕ} {m : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (s : Fin (m ⟨k, hk⟩)) (v : SuffixIdx m (k + 1)) : SuffixIdx m k := fun q ↦
  if hqk : q.1.1 = k then Fin.cast (congr_arg m (Fin.ext (by dsimp; exact hqk.symm))) s
  else v ⟨q.1, by have := q.2; omega⟩

private lemma consSuffixIdx_tailSuffixIdx {d : ℕ} {m : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (idx : (i : Fin d) → Fin (m i)) :
    consSuffixIdx hk (idx ⟨k, hk⟩) (tailSuffixIdx (k + 1) idx) = tailSuffixIdx k idx := by
  ext ⟨q, hq⟩; simp only [consSuffixIdx, tailSuffixIdx]; split_ifs with hqk
  · obtain rfl : q = ⟨k, hk⟩ := Fin.ext hqk; rfl
  · rfl

private def reshapeResidual {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {k : ℕ} (hk : k < d)
    (R : Matrix (Fin (r ⟨k, Nat.lt_succ_of_lt hk⟩)) (SuffixIdx m k) ℝ) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_lt hk⟩) × Fin (m ⟨k, hk⟩)) (SuffixIdx m (k + 1)) ℝ :=
  Matrix.of fun p v ↦ R p.1 (consSuffixIdx hk p.2 v)

/-- Left-to-right TT-HOSVD residual matrix $R_k \in \mathbb{R}^{r_k \times (m_k \cdots m_{d-1})}$
at step $k \le d$. -/
private noncomputable def ttHosvdResidual {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (X : ((i : Fin d) → Fin (m i)) → ℝ) :
    (k : ℕ) → (hk : k ≤ d) → Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (SuffixIdx m k) ℝ
  | 0, _ => Matrix.of fun α w ↦
      if α = ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ then X (fun q ↦ w ⟨q, Nat.zero_le q.1⟩) else 0
  | k + 1, hk =>
    colSpaceRightFactor (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      (Matrix.bestRankApprox (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (reshapeResidual hk (ttHosvdResidual r hr0 X k (Nat.le_of_succ_le hk))))

private lemma ttHosvdResidual_zero_step {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (X : ((i : Fin d) → Fin (m i)) → ℝ) (h0 : 0 ≤ d) :
    ttHosvdResidual r hr0 X 0 h0 = Matrix.of fun α w ↦
      if α = ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ then X (fun q ↦ w ⟨q, Nat.zero_le q.1⟩) else 0 := rfl

private lemma ttHosvdResidual_succ_step {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (X : ((i : Fin d) → Fin (m i)) → ℝ) (k : ℕ) (hk : k + 1 ≤ d) :
    ttHosvdResidual r hr0 X (k + 1) hk =
      colSpaceRightFactor (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (Matrix.bestRankApprox (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)
          (reshapeResidual hk (ttHosvdResidual r hr0 X k (Nat.le_of_succ_le hk)))) := rfl

/-- Constructive left-to-right sequential truncated-SVD Tensor Train decomposition (`TT-SVD` /
`TT-HOSVD` rounding) of a real tensor `X` to target bond-rank profile `r`. -/
noncomputable def ttHosvdDecomp {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (X : ((i : Fin d) → Fin (m i)) → ℝ) :
    TensorTrain.TTDecomposition d m r ℝ where
  cores p α s β :=
    if hp : p.1 + 1 < d then
      colSpaceLeftFactor (r p.succ)
        (Matrix.bestRankApprox (r p.succ)
          (reshapeResidual p.2 (ttHosvdResidual r hr0 X p.1 p.2.le))) (α, s) β
    else
      if β = Fin.cast
          (congr_arg r (Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))).symm
          ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ then
        ttHosvdResidual r hr0 X p.1 p.2.le α
          (consSuffixIdx p.2 s (fun ⟨q, hq⟩ ↦ absurd q.2 (by omega)))
      else 0

/-- Constructive sequential-SVD Tensor Train rounding / retraction operator $\bm{R}_{\bm{r}}(X)$
evaluating `ttHosvdDecomp r hr0 hrd X`. -/
noncomputable def ttHosvdRound {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (X : ((i : Fin d) → Fin (m i)) → ℝ) : ((i : Fin d) → Fin (m i)) → ℝ :=
  @TTDecomposition.eval d m r ℝ _ ⟨hr0.symm ▸ one_ne_zero⟩ ⟨hrd.symm ▸ one_ne_zero⟩
    (ttHosvdDecomp r hr0 hrd X)

theorem ttHosvdRound_def {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (X : ((i : Fin d) → Fin (m i)) → ℝ) :
    ttHosvdRound r hr0 hrd X =
      @TTDecomposition.eval d m r ℝ _ ⟨hr0.symm ▸ one_ne_zero⟩ ⟨hrd.symm ▸ one_ne_zero⟩
        (ttHosvdDecomp r hr0 hrd X) := by
  rfl

theorem ttHosvdRound_apply {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (X : ((i : Fin d) → Fin (m i)) → ℝ) (idx : (i : Fin d) → Fin (m i)) :
    ttHosvdRound r hr0 hrd X idx =
      (ttHosvdDecomp r hr0 hrd X).prefixMat d le_rfl idx
        ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ :=
  @TTDecomposition.eval_def d m r ℝ _ ⟨hr0.symm ▸ one_ne_zero⟩ ⟨hrd.symm ▸ one_ne_zero⟩
    (ttHosvdDecomp r hr0 hrd X) idx

/-- Every rounded tensor `ttHosvdRound r hr0 hrd X` admits a Tensor Train decomposition of bond
rank `r`. -/
theorem admitsTTWithRanks_ttHosvdRound {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (X : ((i : Fin d) → Fin (m i)) → ℝ) :
    TensorTrain.AdmitsTTWithRanks r (ttHosvdRound r hr0 hrd X) :=
  (TensorTrain.admitsTTWithRanks_def r _).mpr
    ⟨hr0, hrd, ttHosvdDecomp r hr0 hrd X, fun idx ↦ (ttHosvdRound_apply r hr0 hrd X idx).symm⟩

private lemma ttHosvdResidual_zero {d : ℕ} {m : Fin d → ℕ} (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) : ∀ (k : ℕ) (hk : k ≤ d),
      ttHosvdResidual r hr0 (0 : ((i : Fin d) → Fin (m i)) → ℝ) k hk = 0
  | 0, h0 => by
    ext α w; rw [ttHosvdResidual_zero_step, Matrix.of_apply]; split_ifs <;> rfl
  | k + 1, hk => by
    have ih := ttHosvdResidual_zero (m := m) r hr0 k (Nat.le_of_succ_le hk)
    have hres : reshapeResidual hk (ttHosvdResidual r hr0
        (0 : ((i : Fin d) → Fin (m i)) → ℝ) k (Nat.le_of_succ_le hk)) = 0 := by
      ext p v; simp [reshapeResidual, ih]
    rw [ttHosvdResidual_succ_step, hres, Matrix.bestRankApprox_zero_right, colSpaceRightFactor,
      Matrix.mul_zero]

/-- `ttHosvdRound` maps the zero tensor `0` to `0` for positive dimension $d > 0$. -/
@[simp]
theorem ttHosvdRound_zero {d : ℕ} {m : Fin d → ℕ} (hd : 0 < d) (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    ttHosvdRound r hr0 hrd (0 : ((i : Fin d) → Fin (m i)) → ℝ) = 0 := by
  rcases d with _ | d₀
  · exact absurd hd (Nat.lt_irrefl 0)
  · ext idx; rw [ttHosvdRound_apply, Pi.zero_apply]
    let T := ttHosvdDecomp r hr0 hrd (0 : ((i : Fin (d₀ + 1)) → Fin (m i)) → ℝ)
    have hd' : d₀ < d₀ + 1 := Nat.lt_succ_self d₀
    have hslice0 : T.slice ⟨d₀, hd'⟩ (idx ⟨d₀, hd'⟩) = 0 := by
      ext α β; rw [TTDecomposition.slice_apply]
      simp [T, ttHosvdDecomp, ttHosvdResidual_zero r hr0 d₀ hd'.le]
    change T.prefixMat (d₀ + 1) le_rfl idx _ _ = 0
    rw [TTDecomposition.prefixMat_succ, hslice0, Matrix.mul_zero, Matrix.zero_apply]

private def snocPrefixIdx {d : ℕ} {m : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (u : PrefixIdx m k) (s : Fin (m ⟨k, hk⟩)) : PrefixIdx m (k + 1) := fun q ↦
  if hqk : q.1.1 < k then u ⟨q.1, hqk⟩
  else Fin.cast (congr_arg m (Fin.ext (by dsimp; have := q.2; omega))) s

private lemma spliceIdx_snocPrefixIdx {d : ℕ} {m : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (u : PrefixIdx m k) (s : Fin (m ⟨k, hk⟩)) (v : SuffixIdx m (k + 1)) :
    spliceIdx (k + 1) (snocPrefixIdx hk u s) v = spliceIdx k u (consSuffixIdx hk s v) := by
  ext q; by_cases hlt : q.1 < k
  · rw [spliceIdx_of_lt _ _ (Nat.lt_succ_of_lt hlt), spliceIdx_of_lt _ _ hlt]
    simp [snocPrefixIdx, hlt]
  · by_cases heq : q.1 = k
    · rw [spliceIdx_of_lt _ _ (by omega), spliceIdx_of_ge _ _ (by omega)]
      simp [snocPrefixIdx, consSuffixIdx, heq]
    · rw [spliceIdx_of_ge _ _ (by omega), spliceIdx_of_ge _ _ (by omega)]
      simp [consSuffixIdx, heq]

private def prefixSplitEquiv {d : ℕ} (m : Fin d → ℕ) {k : ℕ} (hk : k < d) :
    (PrefixIdx m k × Fin (m ⟨k, hk⟩)) ≃ PrefixIdx m (k + 1) where
  toFun p := snocPrefixIdx hk p.1 p.2
  invFun u' := (fun q ↦ u' ⟨q.1, Nat.lt_succ_of_lt q.2⟩, u' ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  left_inv := fun ⟨u, s⟩ ↦ Prod.ext
    (funext fun ⟨q, hq⟩ ↦ by simp [snocPrefixIdx, hq]) (by simp [snocPrefixIdx])
  right_inv u' := funext fun ⟨q, hq⟩ ↦ by
    simp only [snocPrefixIdx]; split_ifs with hlt
    · rfl
    · obtain rfl : q = ⟨k, hk⟩ := Fin.ext (by dsimp; omega); rfl

private lemma reshapeResidual_eq_mul_prefixUnfolding {d : ℕ} {m : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {X : ((i : Fin d) → Fin (m i)) → ℝ} {k : ℕ} (hk : k < d)
    {A : Matrix (Fin (r ⟨k, Nat.lt_succ_of_lt hk⟩)) (PrefixIdx m k) ℝ}
    {R : Matrix (Fin (r ⟨k, Nat.lt_succ_of_lt hk⟩)) (SuffixIdx m k) ℝ}
    (hR : R = A * prefixUnfolding X k) :
    ∃ B : Matrix (Fin (r ⟨k, Nat.lt_succ_of_lt hk⟩) × Fin (m ⟨k, hk⟩))
        (PrefixIdx m (k + 1)) ℝ,
      reshapeResidual hk R = B * prefixUnfolding X (k + 1) := by
  refine ⟨Matrix.of fun p u' ↦
    if ((prefixSplitEquiv m hk).symm u').2 = p.2 then
      A p.1 ((prefixSplitEquiv m hk).symm u').1
    else 0, ?_⟩
  ext ⟨α, s⟩ v
  rw [reshapeResidual, Matrix.of_apply, hR, Matrix.mul_apply, Matrix.mul_apply,
    ← (prefixSplitEquiv m hk).sum_comp]
  simp only [Equiv.symm_apply_apply, Matrix.of_apply, Fintype.sum_prod_type]
  symm; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs'])
    (fun hnot ↦ absurd (Finset.mem_univ s) hnot)]
  simp [prefixSplitEquiv, prefixUnfolding_apply, spliceIdx_snocPrefixIdx]

/-- If every prefix unfolding `prefixUnfolding X k` has rank at most `r k` and `0 < d`,
`ttHosvdRound r hr0 hrd X` reproduces `X` exactly. -/
theorem ttHosvdRound_eq_self_of_rank_prefixUnfolding_le {d : ℕ} {m : Fin d → ℕ} (hd : 0 < d)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {X : ((i : Fin d) → Fin (m i)) → ℝ}
    (hrank : ∀ k : Fin (d + 1), (TensorTrain.prefixUnfolding X k.1).rank ≤ r k) :
    ttHosvdRound r hr0 hrd X = X := by
  let T := ttHosvdDecomp r hr0 hrd X
  let z0 : Fin (r ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩
  let zd : Fin (r ⟨d, Nat.lt_succ_self d⟩) := ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩
  have hinv : ∀ (k : ℕ) (hk : k < d),
      (∃ A : Matrix (Fin (r ⟨k, Nat.lt_succ_of_lt hk⟩)) (PrefixIdx m k) ℝ,
        ttHosvdResidual r hr0 X k hk.le = A * prefixUnfolding X k) ∧
      ∀ idx : (i : Fin d) → Fin (m i),
        (T.prefixMat k hk.le idx * ttHosvdResidual r hr0 X k hk.le) z0 (tailSuffixIdx k idx) =
          X idx := by
    intro k hk; induction k with
    | zero =>
      refine ⟨⟨Matrix.of fun α _ ↦ if α = z0 then 1 else 0, ?_⟩, fun idx ↦ ?_⟩
      · ext α w
        let u₀ : PrefixIdx m 0 := fun ⟨_, h⟩ ↦ absurd h (Nat.not_lt_zero _)
        rw [ttHosvdResidual_zero_step, Matrix.of_apply, Matrix.mul_apply,
          Finset.sum_eq_single u₀
            (fun u _ hne ↦ absurd (funext fun ⟨_, h⟩ ↦ absurd h (Nat.not_lt_zero _)) hne)
            (fun hnot ↦ absurd (Finset.mem_univ u₀) hnot)]
        have hsp : spliceIdx 0 u₀ w = fun q ↦ w ⟨q, Nat.zero_le q.1⟩ :=
          funext fun q ↦ spliceIdx_of_ge u₀ w (Nat.zero_le q.1)
        rw [Matrix.of_apply, prefixUnfolding_apply, hsp]
        split_ifs <;> simp at *
      · rw [TTDecomposition.prefixMat_zero, Matrix.one_mul, ttHosvdResidual_zero_step,
          Matrix.of_apply]
        simp [z0, tailSuffixIdx]
    | succ k ih =>
      have hk0 : k < d := Nat.lt_of_succ_lt hk
      obtain ⟨⟨A_k, hA_k⟩, hrec_k⟩ := ih hk0
      obtain ⟨B_k, hB_k⟩ := reshapeResidual_eq_mul_prefixUnfolding hk0 hA_k
      let M_k := reshapeResidual hk0 (ttHosvdResidual r hr0 X k hk0.le)
      have hMk_eq : M_k = B_k * prefixUnfolding X (k + 1) := hB_k
      have hMk_rk : M_k.rank ≤ r ⟨k + 1, Nat.lt_succ_of_lt hk⟩ :=
        (congr_arg Matrix.rank hMk_eq).le.trans
          ((Matrix.rank_mul_le_right _ _).trans (hrank ⟨k + 1, Nat.lt_succ_of_lt hk⟩))
      have hbest : Matrix.bestRankApprox (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) M_k = M_k :=
        Matrix.bestRankApprox_eq_self_of_rank_le hMk_rk
      have hres_eq : ttHosvdResidual r hr0 X (k + 1) hk.le =
          colSpaceRightFactor (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) M_k := by
        rw [ttHosvdResidual_succ_step,
          show reshapeResidual (hk.le : k + 1 ≤ d) (ttHosvdResidual r hr0 X k hk0.le) = M_k
            from rfl, hbest]
      refine ⟨⟨(colSpaceLeftFactor (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) M_k).transpose * B_k, ?_⟩,
        fun idx ↦ ?_⟩
      · rw [hres_eq, colSpaceRightFactor, hMk_eq, Matrix.mul_assoc]
      · have hfac : colSpaceLeftFactor (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) M_k *
            ttHosvdResidual r hr0 X (k + 1) hk.le = M_k :=
          hres_eq ▸ colSpaceLeftFactor_mul_rightFactor hMk_rk
        have hsl : T.slice ⟨k, hk0⟩ (idx ⟨k, hk0⟩) = Matrix.of fun α β ↦
            colSpaceLeftFactor (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) M_k (α, idx ⟨k, hk0⟩) β := by
          ext α β; rw [TTDecomposition.slice_apply, Matrix.of_apply]
          dsimp [T, ttHosvdDecomp]; simp only [hk, ↓reduceDIte]
          change colSpaceLeftFactor (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)
            (Matrix.bestRankApprox (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) M_k) (α, idx ⟨k, hk0⟩) β = _
          rw [hbest]
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_assoc, Matrix.mul_apply]
        have hstep : ∀ α : Fin (r ⟨k, Nat.lt_succ_of_lt hk0⟩),
            (T.slice ⟨k, hk0⟩ (idx ⟨k, hk0⟩) * ttHosvdResidual r hr0 X (k + 1) hk.le)
              α (tailSuffixIdx (k + 1) idx) =
              ttHosvdResidual r hr0 X k hk0.le α (tailSuffixIdx k idx) := fun α ↦ by
          rw [hsl, show (Matrix.of (fun α β ↦ colSpaceLeftFactor (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩)
              M_k (α, idx ⟨k, hk0⟩) β) * ttHosvdResidual r hr0 X (k + 1) hk.le) α
              (tailSuffixIdx (k + 1) idx) =
            (colSpaceLeftFactor (r ⟨k + 1, Nat.lt_succ_of_lt hk⟩) M_k *
              ttHosvdResidual r hr0 X (k + 1) hk.le) (α, idx ⟨k, hk0⟩)
              (tailSuffixIdx (k + 1) idx) by simp [Matrix.mul_apply], hfac]
          simp [M_k, reshapeResidual, consSuffixIdx_tailSuffixIdx]
        simp_rw [hstep]; rw [← Matrix.mul_apply]; exact hrec_k idx
  rcases d with _ | d₀
  · exact absurd hd (Nat.lt_irrefl 0)
  · ext idx; rw [ttHosvdRound_apply]
    have hd' : d₀ < d₀ + 1 := Nat.lt_succ_self d₀
    have hrec := (hinv d₀ hd').2 idx
    change T.prefixMat (d₀ + 1) le_rfl idx z0 zd = X idx
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    rw [Matrix.mul_apply] at hrec
    refine (Finset.sum_congr rfl fun α _ ↦ congr_arg (T.prefixMat d₀ hd'.le idx z0 α * ·) ?_).trans
      hrec
    rw [TTDecomposition.slice_apply]
    have hemp : consSuffixIdx hd' (idx ⟨d₀, hd'⟩) (fun ⟨q, hq⟩ ↦ absurd q.2 (by omega)) =
        tailSuffixIdx d₀ idx := by
      rw [← consSuffixIdx_tailSuffixIdx hd' idx]
      congr 1; ext ⟨q, hq⟩; exact absurd q.2 (Nat.not_lt_of_ge hq)
    dsimp only [T, ttHosvdDecomp, zd]
    split_ifs with hlt hβ
    · exact absurd hlt (Nat.lt_irrefl _)
    · exact congr_arg (ttHosvdResidual r hr0 X d₀ hd'.le α) hemp
    · exact absurd (Fin.ext (by simp)) hβ

/-- Exact reproduction of `ttHosvdRound`: if `X` already admits a Tensor Train decomposition with
bond-rank profile `r`, then `ttHosvdRound r hr0 hrd X = X`. -/
theorem ttHosvdRound_eq_self_of_admitsTTWithRanks {d : ℕ} {m : Fin d → ℕ}
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {X : ((i : Fin d) → Fin (m i)) → ℝ} (hX : TensorTrain.AdmitsTTWithRanks r X) :
    ttHosvdRound r hr0 hrd X = X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨_, _, T, hT⟩ := (TensorTrain.admitsTTWithRanks_def r X).mp hX
    ext idx
    have hX1 : X idx = 1 := by
      have h := (hT idx).symm
      rwa [TTDecomposition.prefixMat_zero, Matrix.one_apply_eq] at h
    rw [ttHosvdRound_apply, TTDecomposition.prefixMat_zero, Matrix.one_apply_eq, hX1]
  · exact ttHosvdRound_eq_self_of_rank_prefixUnfolding_le hd r hr0 hrd
      (TensorTrain.rank_prefixUnfolding_le_of_admitsTTWithRanks hX)

/-- Every real tensor `X` of exact TT rank `r` (with $d > 0$) admits an explicit TT decomposition
of bond rank `r` given by `ttHosvdDecomp`. -/
theorem admitsTTWithRanks_of_hasTTRank {d : ℕ} {m : Fin d → ℕ} (hd : 0 < d)
    {r : Fin (d + 1) → ℕ} {X : ((i : Fin d) → Fin (m i)) → ℝ}
    (hX : TensorTrain.HasTTRank r X) : TensorTrain.AdmitsTTWithRanks r X := by
  obtain ⟨hr0, hrd, hrank⟩ := (TensorTrain.hasTTRank_def r X).mp hX
  have heq := ttHosvdRound_eq_self_of_rank_prefixUnfolding_le hd r hr0 hrd fun k ↦ (hrank k).le
  exact heq ▸ admitsTTWithRanks_ttHosvdRound r hr0 hrd X

/-- Any rounded tensor `ttHosvdRound r hr0 hrd Y` of exact TT rank `r` lies in the fixed-rank TT
manifold `TensorTrain.lowRankTTManifold d m r ℝ`. -/
theorem ttHosvdRound_mem_lowRankTTManifold {d : ℕ} {m : Fin d → ℕ}
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {Y : ((i : Fin d) → Fin (m i)) → ℝ}
    (hY : TensorTrain.HasTTRank r (ttHosvdRound r hr0 hrd Y)) :
    ttHosvdRound r hr0 hrd Y ∈ TensorTrain.lowRankTTManifold d m r ℝ :=
  TensorTrain.mem_lowRankTTManifold_iff.mpr hY

/-- Retraction consistency on `lowRankTTManifold`: if `X` has exact TT rank `r` ($d > 0$), then
`ttHosvdRound r hr0 hrd X = X` and `ttHosvdRound r hr0 hrd X ∈ lowRankTTManifold d m r ℝ`. -/
theorem ttHosvdRound_mem_lowRankTTManifold_of_hasTTRank {d : ℕ} {m : Fin d → ℕ} (hd : 0 < d)
    (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {X : ((i : Fin d) → Fin (m i)) → ℝ} (hX : TensorTrain.HasTTRank r X) :
    ttHosvdRound r hr0 hrd X = X ∧
      ttHosvdRound r hr0 hrd X ∈ TensorTrain.lowRankTTManifold d m r ℝ := by
  have heq : ttHosvdRound r hr0 hrd X = X :=
    ttHosvdRound_eq_self_of_admitsTTWithRanks r hr0 hrd (admitsTTWithRanks_of_hasTTRank hd hX)
  exact ⟨heq, heq.symm ▸ TensorTrain.mem_lowRankTTManifold_iff.mpr hX⟩

/-- Non-degenerate rank-truncation witness on $2 \times 2$ tensors: rounding the rank-$2$ identity
tensor $I_2 \in \mathcal{M}_{(1, 2, 1)}$ to bond rank $(1, 1, 1)$ strictly reduces the rank and
produces a nonzero element of $\mathcal{M}_{(1, 1, 1)}$. -/
theorem exists_ttHosvdRound_strict_rank_reduction_fin_two :
    ∃ X : (Fin 2 → Fin 2) → ℝ,
      X ∈ TensorTrain.lowRankTTManifold 2 (fun _ ↦ 2) ![1, 2, 1] ℝ ∧
      ttHosvdRound (fun _ ↦ 1) rfl rfl X ≠ X ∧
      ttHosvdRound (fun _ ↦ 1) rfl rfl X ∈
        TensorTrain.lowRankTTManifold 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ := by
  let X : (Fin 2 → Fin 2) → ℝ := fun i ↦ if i 0 = i 1 then 1 else 0
  have hX2 : X ∈ TensorTrain.lowRankTTManifold 2 (fun _ ↦ 2) ![1, 2, 1] ℝ :=
    TensorTrain.mem_lowRankTTManifold_identity_fin_two
  let Y := ttHosvdRound (fun _ : Fin 3 ↦ 1) rfl rfl X
  have hadmY : TensorTrain.AdmitsTTWithRanks (fun _ : Fin 3 ↦ 1) Y :=
    admitsTTWithRanks_ttHosvdRound (fun _ : Fin 3 ↦ 1) rfl rfl X
  have hneX : Y ≠ X := fun heq ↦ by
    have hle := TensorTrain.le_of_hasTTRank_of_admitsTTWithRanks
      (TensorTrain.mem_lowRankTTManifold_iff.mp hX2) (heq ▸ hadmY) 1
    simp at hle
  have hYne0 : Y ≠ 0 := by
    let M₀ : Matrix (Fin 1 × Fin 2) (SuffixIdx (fun _ : Fin 2 ↦ 2) 1) ℝ :=
      reshapeResidual (r := fun _ : Fin 3 ↦ 1) (show 0 < 2 by decide)
        (ttHosvdResidual (fun _ : Fin 3 ↦ 1) rfl X 0 (Nat.zero_le 2))
    let eR : (Fin 1 × Fin 2) ≃ Fin 2 := Equiv.uniqueProd (Fin 2) (Fin 1)
    let eC : SuffixIdx (fun _ : Fin 2 ↦ 2) 1 ≃ Fin 2 :=
      { toFun := fun v ↦ v ⟨1, by decide⟩, invFun := fun j _ ↦ j
        left_inv := fun v ↦ funext fun ⟨q, hq⟩ ↦ by
          obtain rfl : q = 1 := Fin.ext (by dsimp at hq ⊢; have := q.2; omega); rfl
        right_inv := fun _ ↦ rfl }
    have hentry : ∀ a b : Fin 2, M₀ (eR.symm a) (eC.symm b) = if a = b then 1 else 0 := by
      intro a b
      simp only [M₀, reshapeResidual, ttHosvdResidual_zero_step, Matrix.of_apply, eR,
        Equiv.uniqueProd_symm_apply, default, Fin.zero_eta, ↓reduceIte, X]
      have h0 : consSuffixIdx (show 0 < 2 by decide) a (eC.symm b) ⟨0, by decide⟩ = a := by
        simp [consSuffixIdx]
      have h1 : consSuffixIdx (show 0 < 2 by decide) a (eC.symm b) ⟨1, by decide⟩ = b := by
        simp [consSuffixIdx, eC]
      simp only [h0, h1]
    have hfrob_eq : ∀ N : Matrix (Fin 1 × Fin 2) (SuffixIdx (fun _ : Fin 2 ↦ 2) 1) ℝ,
        Matrix.matrixFrobNorm N ^ 2 =
          ∑ a : Fin 2, ∑ b : Fin 2, ‖N (eR.symm a) (eC.symm b)‖ ^ 2 := fun N ↦ by
      rw [Matrix.matrixFrobNorm_sq, ← eR.symm.sum_comp]
      exact Finset.sum_congr rfl fun a _ ↦ (eC.symm.sum_comp fun b ↦ ‖N (eR.symm a) b‖ ^ 2).symm
    have hbest_ne0 : Matrix.bestRankApprox 1 M₀ ≠ 0 := fun h0 ↦ by
      let uL : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ := Matrix.of fun p _ ↦ if p.2 = 0 then 1 else 0
      let vR : Matrix (Fin 1) (SuffixIdx (fun _ : Fin 2 ↦ 2) 1) ℝ :=
        Matrix.of fun _ v ↦ if eC v = 0 then 1 else 0
      have hPrk : (uL * vR).rank ≤ 1 := (Matrix.rank_mul_le_left uL vR).trans
        ((Matrix.rank_le_card_width uL).trans_eq (Fintype.card_fin 1))
      have hF := Matrix.matrixFrobNorm_bestRankApprox_sub_le (r := 1) M₀ hPrk
      rw [h0, zero_sub, Matrix.matrixFrobNorm_neg] at hF
      have hsq := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hF 2
      have hMsq : Matrix.matrixFrobNorm M₀ ^ 2 = 2 := by
        rw [hfrob_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [hentry]
      have hPMsq : Matrix.matrixFrobNorm (uL * vR - M₀) ^ 2 = 1 := by
        rw [hfrob_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, uL, vR, Matrix.of_apply,
          Equiv.apply_symm_apply, hentry]
        norm_num [eR]
      linarith
    intro hY0; apply hbest_ne0
    have hfac : colSpaceLeftFactor 1 (Matrix.bestRankApprox 1 M₀) *
        ttHosvdResidual (fun _ : Fin 3 ↦ 1) rfl X 1 (by decide) = Matrix.bestRankApprox 1 M₀ :=
      colSpaceLeftFactor_mul_rightFactor (Matrix.rank_bestRankApprox_le 1 M₀)
    ext ⟨α, s⟩ v; obtain rfl : α = 0 := Subsingleton.elim α 0
    let idx : Fin 2 → Fin 2 := ![s, eC v]
    have hYidx : Y idx = 0 := congr_fun hY0 idx
    rw [show Y idx = ttHosvdRound (fun _ : Fin 3 ↦ 1) rfl rfl X idx from rfl,
      ttHosvdRound_apply, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply, Fintype.sum_unique] at hYidx
    rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply] at hYidx
    change colSpaceLeftFactor 1 (Matrix.bestRankApprox 1 M₀) (0, idx 0) 0 *
        ttHosvdResidual (fun _ : Fin 3 ↦ 1) rfl X 1 (by decide) 0
          (consSuffixIdx (show 1 < 2 by decide) (idx 1) (fun ⟨q, hq⟩ ↦ absurd q.2 (by omega))) =
      0 at hYidx
    have hv : consSuffixIdx (show 1 < 2 by decide) (idx 1)
        (fun ⟨q, hq⟩ ↦ absurd q.2 (by omega)) = v :=
      eC.injective (by simp [eC, consSuffixIdx, idx])
    rw [show idx 0 = s from rfl, hv] at hYidx
    rw [← hfac, Matrix.mul_apply, Fintype.sum_unique, Matrix.zero_apply]; exact hYidx
  have hYrk : TensorTrain.HasTTRank (fun _ : Fin 3 ↦ 1) Y :=
    (TensorTrain.hasTTRank_def _ _).mpr ⟨rfl, rfl, fun k ↦ le_antisymm
      (TensorTrain.rank_prefixUnfolding_le_of_admitsTTWithRanks hadmY k)
      (TensorTrain.one_le_rank_prefixUnfolding_of_ne_zero hYne0 k.1)⟩
  exact ⟨X, hX2, hneX, TensorTrain.mem_lowRankTTManifold_iff.mpr hYrk⟩

end TTHosvdRetraction

end Papers.arxiv_2402_15285
