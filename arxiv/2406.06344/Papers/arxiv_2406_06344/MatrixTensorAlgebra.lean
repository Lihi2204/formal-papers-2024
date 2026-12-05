module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Arvind K. Saibaba,
   "Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition",
   arXiv:2406.06344, https://arxiv.org/abs/2406.06344, DOI: https://doi.org/10.1137/24m1663879.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06344.Defs

/-!
# Matrix Operations, Tensor-Train Unfoldings, and PTTK Algebraic Correctness

Formalizes Sections 2.1, 2.3, 3.1, and 3.2 of Abraham Khan and Arvind K. Saibaba,
*Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition* (`arXiv:2406.06344`):

1. Mixed-product identities for Kronecker, Khatri–Rao, and face-splitting products
   (`kronecker_mul_khatriRao`, `kronecker_transpose_mul_khatriRao`), and expansion
   of iterated face-splitting products.
2. Left and right Kronecker-chain unfoldings of a tensor train and the mode-`j` unfolding
   factorization formula.
3. Exact factorization of the parameter-contracted tensor `M_F^{{d}}(θ) = L H(θ) Rᵀ`, the
   `(2d + 1)`-core parametric tensor train, Phase 3 recursive correctness for `S` and `T`,
   and the exact kernel matrix expansion of `pttkApprox`.
4. Phase 4 `(dθ + 2)`-core TT representation `[T^{(1)}(S), G_{d+1}, ..., G_{d+dθ}, T^{(3)}(Tᵀ)]`,
   its contraction back to `pttkApprox`, and its exact storage cost.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_06344

open scoped BigOperators Matrix Kronecker

/-! ### 1. Section 2.1 Mixed-Product Identities -/

section MixedProduct

/-- Mixed-product property `(G ⊗ₖ H) * (A ⋊ B) = (G * A) ⋊ (H * B)`. -/
theorem kronecker_mul_khatriRao {l m n p k R : Type*} [CommSemiring R] [Fintype m] [Fintype p]
    (G : Matrix l m R) (H : Matrix n p R) (A : Matrix m k R) (B : Matrix p k R) :
    (G ⊗ₖ H) * (A.khatriRao B) = (G * A).khatriRao (H * B) :=
  Matrix.kronecker_mul_khatriRao G H A B

/-- Transposed mixed-product property `(Gᵀ ⊗ₖ Hᵀ) * (A ⋊ B) = (Gᵀ * A) ⋊ (Hᵀ * B)`. -/
theorem kronecker_transpose_mul_khatriRao {s m p k q R : Type*} [CommSemiring R] [Fintype s]
    [Fintype p] (G : Matrix s m R) (H : Matrix p k R) (A : Matrix s q R) (B : Matrix p q R) :
    (Gᵀ ⊗ₖ Hᵀ) * (A.khatriRao B) = (Gᵀ * A).khatriRao (Hᵀ * B) :=
  Matrix.kronecker_mul_khatriRao Gᵀ Hᵀ A B

/-- Mixed-product property for face-splitting and Kronecker products:
`(X ⋉ Y) * (G ⊗ₖ H) = (X * G) ⋉ (Y * H)`. -/
theorem faceSplitting_mul_kronecker {q s p m k R : Type*} [CommSemiring R] [Fintype s] [Fintype p]
    (X : Matrix q s R) (Y : Matrix q p R) (G : Matrix s m R) (H : Matrix p k R) :
    faceSplitting X Y * (G ⊗ₖ H) = faceSplitting (X * G) (Y * H) := by
  ext r ⟨i, j⟩
  simp only [Matrix.mul_apply, faceSplitting_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  calc ∑ a : s, ∑ b : p, X r a * Y r b * (G a i * H b j)
      = ∑ a : s, ∑ b : p, (X r a * G a i) * (Y r b * H b j) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
    _ = (∑ a : s, X r a * G a i) * (∑ b : p, Y r b * H b j) := by rw [Finset.sum_mul_sum]

/-- Transposed face-splitting mixed-product property:
`(Aᵀ ⋉ Bᵀ) * (G ⊗ₖ H) = (Aᵀ * G) ⋉ (Bᵀ * H)`. -/
theorem faceSplitting_transpose_mul_kronecker {s q p m k R : Type*} [CommSemiring R] [Fintype s]
    [Fintype p] (A : Matrix s q R) (B : Matrix p q R) (G : Matrix s m R) (H : Matrix p k R) :
    faceSplitting Aᵀ Bᵀ * (G ⊗ₖ H) = faceSplitting (Aᵀ * G) (Bᵀ * H) :=
  faceSplitting_mul_kronecker Aᵀ Bᵀ G H

/-- Entrywise expansion of the iterated face-splitting product `U_d ⋉ ... ⋉ U_1`. -/
theorem iteratedFaceSplitting_eq_prod {N n d : ℕ} (U : Fin d → Matrix (Fin N) (Fin n) ℝ)
    (a : Fin N) (α : Fin d → Fin n) :
    iteratedFaceSplitting U a α = ∏ i : Fin d, U i a (α i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iteratedFaceSplitting_succ_apply, ih (fun i ↦ U i.castSucc) (fun i ↦ α i.castSucc),
      Fin.prod_univ_castSucc, mul_comm]

/-- Iterated face-splitting of coordinate factor matrices equals `sourceTargetMatrix`. -/
theorem iteratedFaceSplitting_factorMatrix {d N n : ℕ} (B : NumericalAnalysis.AxisBox d)
    (hn : 1 ≤ n) (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    iteratedFaceSplitting (factorMatrix B n hn pts) = sourceTargetMatrix B n hn pts := by
  ext a α
  rw [iteratedFaceSplitting_eq_prod, sourceTargetMatrix_apply]

end MixedProduct

/-! ### 2. Section 2.3 Tensor-Train Unfolding Formula -/

section TTUnfolding

private lemma suffix_ind {N : ℕ} (P : (j : ℕ) → j ≤ N → Prop) (hN : P N le_rfl)
    (hstep : ∀ j (hj : j < N), P (j + 1) hj → P j hj.le) (j : ℕ) (hj : j ≤ N) : P j hj := by
  generalize hm : N - j = m
  induction m generalizing j with
  | zero =>
    have hEq : j = N := by omega
    subst hEq; exact hN
  | succ m ih =>
    have hlt : j < N := by omega
    exact hstep j hlt (ih (j + 1) hlt (by omega))

private lemma fin_cast_apply {N : ℕ} {n : Fin N → ℕ} (f : (p : Fin N) → Fin (n p))
    {p q : Fin N} (h : p = q) : Fin.cast (congrArg n h) (f p) = f q := by
  subst h; rfl

/-- Core `j` of a tensor train with bond dimensions typed directly via `⟨j, _⟩` and `⟨j + 1, _⟩`.
-/
def ttCoreAt {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hj : j < N) :
    Fin (r ⟨j, Nat.lt_succ_of_le hj.le⟩) → Fin (n ⟨j, hj⟩) →
      Fin (r ⟨j + 1, Nat.succ_lt_succ hj⟩) → R :=
  fun α s β ↦ T.cores ⟨j, hj⟩ α s β

theorem ttCoreAt_def {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hj : j < N) :
    ttCoreAt T j hj = fun α s β ↦ T.cores ⟨j, hj⟩ α s β := by rfl

@[simp] theorem ttCoreAt_apply {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hj : j < N)
    (α : Fin (r ⟨j, Nat.lt_succ_of_le hj.le⟩)) (s : Fin (n ⟨j, hj⟩))
    (β : Fin (r ⟨j + 1, Nat.succ_lt_succ hj⟩)) :
    ttCoreAt T j hj α s β = T.cores ⟨j, hj⟩ α s β := by rfl

/-- Left Kronecker-chain unfolding matrix `L_j` of a tensor train `T` across the first `j` modes,
defined recursively via `(I_{n_j} ⊗ₖ L_j) * G_j^{{2}}`. -/
def ttLeftUnfolding {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TensorTrain.TTDecomposition N n r R) :
    (j : ℕ) → (hj : j ≤ N) →
      Matrix ((p : Fin j) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
        (Fin (r ⟨j, Nat.lt_succ_of_le hj⟩)) R
  | 0, _ => Matrix.of fun _ α ↦ if α.1 = 0 then 1 else 0
  | j + 1, hj =>
    (((1 : Matrix (Fin (n ⟨j, hj⟩)) (Fin (n ⟨j, hj⟩)) R) ⊗ₖ
        ttLeftUnfolding T j (Nat.le_of_succ_le hj)) *
      coreUnfold2 (ttCoreAt T j hj)).submatrix
      (fun α ↦ (α (Fin.last j), fun p : Fin j ↦ α p.castSucc)) id

theorem ttLeftUnfolding_zero {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TensorTrain.TTDecomposition N n r R) :
    ttLeftUnfolding T 0 (Nat.zero_le N) = Matrix.of fun _ α ↦ if α.1 = 0 then 1 else 0 := by rfl

theorem ttLeftUnfolding_succ {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hj : j + 1 ≤ N) :
    ttLeftUnfolding T (j + 1) hj =
      (((1 : Matrix (Fin (n ⟨j, hj⟩)) (Fin (n ⟨j, hj⟩)) R) ⊗ₖ
          ttLeftUnfolding T j (Nat.le_of_succ_le hj)) *
        coreUnfold2 (ttCoreAt T j hj)).submatrix
        (fun α ↦ (α (Fin.last j), fun p : Fin j ↦ α p.castSucc)) id := by rfl

theorem ttLeftUnfolding_succ_apply {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    [Semiring R] (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hj : j + 1 ≤ N)
    (α : (p : Fin (j + 1)) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
    (β : Fin (r ⟨j + 1, Nat.lt_succ_of_le hj⟩)) :
    ttLeftUnfolding T (j + 1) hj α β =
      ∑ γ : Fin (r ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩),
        ttLeftUnfolding T j (Nat.le_of_succ_le hj) (fun p ↦ α p.castSucc) γ *
          T.cores ⟨j, hj⟩ γ (α (Fin.last j)) β := by
  rw [ttLeftUnfolding_succ]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    coreUnfold2_apply, ttCoreAt_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Entrywise characterization of `ttLeftUnfolding` in terms of `T.prefixMat`. -/
theorem ttLeftUnfolding_apply_eq_prefixMat {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    {R : Type*} [Semiring R] [NeZero (r 0)] (T : TensorTrain.TTDecomposition N n r R)
    (j : ℕ) (hj : j ≤ N) (idx : (p : Fin N) → Fin (n p))
    (β : Fin (r ⟨j, Nat.lt_succ_of_le hj⟩)) :
    ttLeftUnfolding T j hj (fun p ↦ idx ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩) β =
      T.prefixMat j hj idx ⟨0, NeZero.pos (r 0)⟩ β := by
  induction j with
  | zero =>
    rw [ttLeftUnfolding_zero, T.prefixMat_zero]
    simp only [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
    by_cases h : β.1 = 0 <;> simp [h, eq_comm]
  | succ j ih =>
    rw [ttLeftUnfolding_succ_apply, T.prefixMat_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hprev := ih (Nat.le_of_succ_le hj) γ
    rw [T.slice_apply]
    exact congrArg (· * T.cores ⟨j, hj⟩ γ (idx ⟨j, hj⟩) β) hprev

/-- Split a suffix multi-index on modes `j .. N - 1` into its tail on `j + 1 .. N - 1` and head
on mode `j`. -/
def tailUnfoldIdx {N : ℕ} {n : Fin N → ℕ} {j : ℕ} (hlt : j < N)
    (β : (q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) :
    ((q : Fin (N - (j + 1))) → Fin (n ⟨j + 1 + q.1, by omega⟩)) × Fin (n ⟨j, hlt⟩) :=
  (fun q ↦ Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) (β ⟨q.1 + 1, by omega⟩),
   Fin.cast (congrArg n (Fin.ext (by dsimp))) (β ⟨0, by omega⟩))

theorem tailUnfoldIdx_def {N : ℕ} {n : Fin N → ℕ} {j : ℕ} (hlt : j < N)
    (β : (q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) :
    tailUnfoldIdx hlt β =
      (fun q ↦ Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) (β ⟨q.1 + 1, by omega⟩),
       Fin.cast (congrArg n (Fin.ext (by dsimp))) (β ⟨0, by omega⟩)) := by rfl

/-- Right Kronecker-chain unfolding matrix `R_jᵀ` of a tensor train `T` across modes `j .. N - 1`,
defined recursively via `G_j^{{1}} * (R_{j+1}ᵀ ⊗ₖ I_{n_j})`. -/
def ttRightUnfolding {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hj : j ≤ N) :
    Matrix (Fin (r ⟨j, Nat.lt_succ_of_le hj⟩))
      ((q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) R :=
  if hlt : j < N then
    (coreUnfold1 (ttCoreAt T j hlt) *
      (ttRightUnfolding T (j + 1) hlt ⊗ₖ
        (1 : Matrix (Fin (n ⟨j, hlt⟩)) (Fin (n ⟨j, hlt⟩)) R))).submatrix
      id (tailUnfoldIdx hlt)
  else
    Matrix.of fun α _ ↦ if α.1 = 0 then 1 else 0
termination_by N - j
decreasing_by omega

theorem ttRightUnfolding_last {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    [Semiring R] (T : TensorTrain.TTDecomposition N n r R) :
    ttRightUnfolding T N le_rfl = Matrix.of fun α _ ↦ if α.1 = 0 then 1 else 0 := by
  rw [ttRightUnfolding]; simp

theorem ttRightUnfolding_step {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    [Semiring R] (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hlt : j < N) :
    ttRightUnfolding T j hlt.le =
      (coreUnfold1 (ttCoreAt T j hlt) *
        (ttRightUnfolding T (j + 1) hlt ⊗ₖ
          (1 : Matrix (Fin (n ⟨j, hlt⟩)) (Fin (n ⟨j, hlt⟩)) R))).submatrix
        id (tailUnfoldIdx hlt) := by
  rw [ttRightUnfolding]; simp [hlt]

theorem ttRightUnfolding_step_apply {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    [Semiring R] (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hlt : j < N)
    (α : Fin (r ⟨j, Nat.lt_succ_of_le hlt.le⟩))
    (β : (q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) :
    ttRightUnfolding T j hlt.le α β =
      ∑ γ : Fin (r ⟨j + 1, Nat.lt_succ_of_le hlt⟩),
        T.cores ⟨j, hlt⟩ α (Fin.cast (congrArg n (Fin.ext (by dsimp))) (β ⟨0, by omega⟩)) γ *
          ttRightUnfolding T (j + 1) hlt γ
            (fun q ↦ Fin.cast (congrArg n (Fin.ext (by dsimp; omega)))
              (β ⟨q.1 + 1, by omega⟩)) := by
  rw [ttRightUnfolding_step T j hlt]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, coreUnfold1_apply, ttCoreAt_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, tailUnfoldIdx_def]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Entrywise characterization of `ttRightUnfolding` in terms of `T.suffixMat`. -/
theorem ttRightUnfolding_apply_eq_suffixMat {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ}
    {R : Type*} [Semiring R] [NeZero (r (Fin.last N))] (T : TensorTrain.TTDecomposition N n r R)
    (j : ℕ) (hj : j ≤ N) (idx : (p : Fin N) → Fin (n p))
    (α : Fin (r ⟨j, Nat.lt_succ_of_le hj⟩)) :
    ttRightUnfolding T j hj α (fun q ↦ idx ⟨j + q.1, by omega⟩) =
      T.suffixMat j hj idx α ⟨0, NeZero.pos (r (Fin.last N))⟩ := by
  refine suffix_ind (fun j hj ↦ ∀ α : Fin (r ⟨j, Nat.lt_succ_of_le hj⟩),
      ttRightUnfolding T j hj α (fun q ↦ idx ⟨j + q.1, by omega⟩) =
        T.suffixMat j hj idx α ⟨0, NeZero.pos (r (Fin.last N))⟩)
    (fun α ↦ by
      rw [ttRightUnfolding_last, T.suffixMat_last]
      simp only [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff])
    (fun j hlt ih α ↦ ?_) j hj α
  rw [ttRightUnfolding_step_apply T j hlt, T.suffixMat_eq_slice_mul j hlt idx, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have h0 : Fin.cast (congrArg n (Fin.ext (by dsimp))) (idx ⟨j + 0, by omega⟩) =
      idx ⟨j, hlt⟩ := fin_cast_apply idx (Fin.ext (by dsimp))
  have h1 : (fun q : Fin (N - (j + 1)) ↦
      Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) (idx ⟨j + (q.1 + 1), by omega⟩)) =
      (fun q : Fin (N - (j + 1)) ↦ idx ⟨j + 1 + q.1, by omega⟩) :=
    funext fun q ↦ fin_cast_apply idx (Fin.ext (by dsimp; omega))
  rw [h0, h1, ih γ, T.slice_apply]

private lemma joinUnfoldIdx_right {N : ℕ} {n : Fin N → ℕ} (j : ℕ) (hj : j ≤ N)
    (α : (p : Fin j) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
    (γ : (q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) (q : Fin (N - j)) :
    joinUnfoldIdx j hj α γ ⟨j + q.1, by omega⟩ = γ q := by
  rw [joinUnfoldIdx_def]
  have hnot : ¬ j + q.1 < j := by omega
  simp only [hnot, ↓reduceDIte]
  exact fin_cast_apply (n := fun r : Fin (N - j) ↦ n ⟨j + r.1, by omega⟩) γ
    (Fin.ext (by dsimp; omega))

/-- Mode-`j` unfolding factorization of a tensor train (Shi–Ruth–Townsend eq. (3.8)):
`X^{{j}} = L_j * R_jᵀ`. -/
theorem tensorUnfolding_tt_eval {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last N))]
    (T : TensorTrain.TTDecomposition N n r R) (j : ℕ) (hj : j ≤ N) :
    tensorUnfolding j hj T.eval = ttLeftUnfolding T j hj * ttRightUnfolding T j hj := by
  ext α γ
  rw [tensorUnfolding_apply, Matrix.mul_apply, T.eval_eq_prefixMat_mul_suffixMat j hj,
    Matrix.mul_apply]
  have hL : (fun p : Fin j ↦ joinUnfoldIdx j hj α γ ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩) = α :=
    funext fun p ↦ by simp [joinUnfoldIdx_def, p.2]
  have hR : (fun q : Fin (N - j) ↦ joinUnfoldIdx j hj α γ ⟨j + q.1, by omega⟩) = γ :=
    funext fun q ↦ joinUnfoldIdx_right j hj α γ q
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h1 := ttLeftUnfolding_apply_eq_prefixMat T j hj (joinUnfoldIdx j hj α γ) β
  have h2 := ttRightUnfolding_apply_eq_suffixMat T j hj (joinUnfoldIdx j hj α γ) β
  rw [hL] at h1
  rw [hR] at h2
  rw [h1, h2]

end TTUnfolding

/-! ### 3. Section 3.1 Parametric TT Contraction and Phase 3 Correctness -/

section Phase3

variable {d dθ Ns Nt n : ℕ} {r : Fin (d + dθ + d + 1) → ℕ}

/-- Left factor unfolding `L ∈ ℝ^{n^d × r_d}` formed from the first `d` cores of `T`. -/
def leftFactorUnfolding (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    Matrix (Fin d → Fin n) (Fin (r ⟨d, by omega⟩)) ℝ :=
  ttLeftUnfolding T d (by omega)

theorem leftFactorUnfolding_def (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    leftFactorUnfolding T = ttLeftUnfolding T d (by omega) := by rfl

/-- Transposed right factor unfolding `Rᵀ ∈ ℝ^{r_{d + dθ} × n^d}` formed from the last `d` cores
of `T`. -/
def rightFactorUnfoldingT (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    Matrix (Fin (r ⟨d + dθ, by omega⟩)) (Fin d → Fin n) ℝ :=
  (ttRightUnfolding T (d + dθ) (by omega)).submatrix id (fun β q ↦ β ⟨q.1, by omega⟩)

theorem rightFactorUnfoldingT_def (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    rightFactorUnfoldingT T =
      (ttRightUnfolding T (d + dθ) (by omega)).submatrix id (fun β q ↦ β ⟨q.1, by omega⟩) := by rfl

private lemma ttRightUnfolding_congr {N : ℕ} {n : ℕ} {r : Fin (N + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TensorTrain.TTDecomposition N (fun _ ↦ n) r R) {a b : ℕ} (h : a = b)
    (ha : a ≤ N) (hb : b ≤ N)
    {x : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)} {y : Fin (r ⟨b, Nat.lt_succ_of_le hb⟩)}
    (hxy : x.1 = y.1) {f : Fin (N - a) → Fin n} {g : Fin (N - b) → Fin n}
    (hfg : ∀ (q₁ : Fin (N - a)) (q₂ : Fin (N - b)), q₁.1 = q₂.1 → f q₁ = g q₂) :
    ttRightUnfolding T a ha x f = ttRightUnfolding T b hb y g := by
  subst h; rw [Fin.ext hxy]; congr 1; funext q; exact hfg q q rfl

private lemma suffixMat_congr {N : ℕ} {n : Fin N → ℕ} {r : Fin (N + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TensorTrain.TTDecomposition N n r R) {a b : ℕ} (h : a = b) (ha : a ≤ N) (hb : b ≤ N)
    (idx : (p : Fin N) → Fin (n p))
    {x : Fin (r ⟨a, Nat.lt_succ_of_le ha⟩)} {y : Fin (r ⟨b, Nat.lt_succ_of_le hb⟩)}
    (hxy : x.1 = y.1) (z : Fin (r ⟨N, Nat.lt_succ_self N⟩)) :
    T.suffixMat a ha idx x z = T.suffixMat b hb idx y z := by
  subst h; rw [Fin.ext hxy]

private def midChain (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    (k : ℕ) → (hk : k ≤ dθ) → (Fin k → Fin n) →
      Matrix (Fin (r ⟨d, by omega⟩)) (Fin (r ⟨d + k, by omega⟩)) ℝ
  | 0, _, _ => 1
  | k + 1, hk, γ =>
    midChain T k (Nat.le_of_succ_le hk) (fun j ↦ γ j.castSucc) *
      T.slice ⟨d + k, by omega⟩ (γ (Fin.last k))

private lemma prefixMat_add_eq_mul_midChain
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (k : ℕ) (hk : k ≤ dθ) (idx : Fin (d + dθ + d) → Fin n) :
    T.prefixMat (d + k) (by omega) idx =
      T.prefixMat d (by omega) idx * midChain T k hk (fun j ↦ idx ⟨d + j.1, by omega⟩) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, midChain]
    exact (Matrix.mul_one _).symm
  | succ k ih =>
    change T.prefixMat ((d + k) + 1) (by omega) idx = _
    rw [T.prefixMat_succ, ih (Nat.le_of_succ_le hk), midChain, Matrix.mul_assoc]
    rfl

private lemma onlineCoreStep_apply_eq_sum (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (k : ℕ) (hk : k ≤ dθ)
    (α : Fin (r ⟨d, by omega⟩)) (β : Fin (r ⟨d + k, by omega⟩)) :
    onlineCoreStep Bp hn T θ k hk α β =
      ∑ γ : Fin k → Fin n,
        midChain T k hk γ α β *
          ∏ j : Fin k, chebBasisPoly (Bp.lower ⟨j.1, by omega⟩) (Bp.upper ⟨j.1, by omega⟩)
            n hn (γ j) (θ ⟨j.1, by omega⟩) := by
  induction k with
  | zero =>
    rw [onlineCoreStep_zero]
    simp [midChain]
  | succ k ih =>
    rw [onlineCoreStep_succ, Matrix.mul_apply]
    have hsplit : ∀ δ : Fin (r ⟨d + k, by omega⟩),
        onlineCoreStep Bp hn T θ k (Nat.le_of_succ_le hk) α δ *
          onlineCoreSlice Bp hn T θ ⟨k, hk⟩ δ β =
        ∑ γ' : Fin k → Fin n, ∑ s : Fin n,
          (midChain T k (Nat.le_of_succ_le hk) γ' α δ * T.cores ⟨d + k, by omega⟩ δ s β) *
            ((∏ j : Fin k, chebBasisPoly (Bp.lower ⟨j.1, by omega⟩) (Bp.upper ⟨j.1, by omega⟩)
              n hn (γ' j) (θ ⟨j.1, by omega⟩)) *
              chebBasisPoly (Bp.lower ⟨k, hk⟩) (Bp.upper ⟨k, hk⟩) n hn s (θ ⟨k, hk⟩)) := by
      intro δ
      rw [ih (Nat.le_of_succ_le hk) α δ, onlineCoreSlice_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hsw : ∀ γ' : Fin k → Fin n,
        (∑ δ : Fin (r ⟨d + k, by omega⟩), ∑ s : Fin n,
          (midChain T k (Nat.le_of_succ_le hk) γ' α δ * T.cores ⟨d + k, by omega⟩ δ s β) *
            ((∏ j : Fin k, chebBasisPoly (Bp.lower ⟨j.1, by omega⟩) (Bp.upper ⟨j.1, by omega⟩)
              n hn (γ' j) (θ ⟨j.1, by omega⟩)) *
              chebBasisPoly (Bp.lower ⟨k, hk⟩) (Bp.upper ⟨k, hk⟩) n hn s (θ ⟨k, hk⟩))) =
        ∑ s : Fin n,
          (∑ δ : Fin (r ⟨d + k, by omega⟩),
            midChain T k (Nat.le_of_succ_le hk) γ' α δ * T.cores ⟨d + k, by omega⟩ δ s β) *
            ((∏ j : Fin k, chebBasisPoly (Bp.lower ⟨j.1, by omega⟩) (Bp.upper ⟨j.1, by omega⟩)
              n hn (γ' j) (θ ⟨j.1, by omega⟩)) *
              chebBasisPoly (Bp.lower ⟨k, hk⟩) (Bp.upper ⟨k, hk⟩) n hn s (θ ⟨k, hk⟩)) := by
      intro γ'; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_mul]
    simp_rw [hsw]
    let e : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
      { toFun := fun ⟨γ', s⟩ j ↦ Fin.lastCases s γ' j
        invFun := fun γ ↦ (fun j ↦ γ j.castSucc, γ (Fin.last k))
        left_inv := fun ⟨γ', s⟩ ↦ by ext <;> simp
        right_inv := fun γ ↦ by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨γ', s⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, midChain, Matrix.mul_apply, T.slice_apply,
      Fin.prod_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
    rfl

/-- Exact factorization `M_F^{{d}}(θ) = L H(θ) Rᵀ` of the parameter-contracted TT unfolding. -/
theorem paramTensor_tt_eval_eq_L_H_Rt [NeZero (r 0)] [NeZero (r (Fin.last (d + dθ + d)))]
    (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    paramTensor Bp hn T.eval θ =
      leftFactorUnfolding T * onlineCoreMatrix Bp hn T θ * rightFactorUnfoldingT T := by
  ext α β
  rw [paramTensor_apply, Matrix.mul_apply]
  have hLHS :
      (∑ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
        (leftFactorUnfolding T * onlineCoreMatrix Bp hn T θ) α δ₂ *
          rightFactorUnfoldingT T δ₂ β) =
      ∑ γ : Fin dθ → Fin n,
        ((∑ δ₁ : Fin (r ⟨d, by omega⟩), ∑ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
          leftFactorUnfolding T α δ₁ * midChain T dθ le_rfl γ δ₁ δ₂ *
            rightFactorUnfoldingT T δ₂ β) *
          ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j)) := by
    have step1 : ∀ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
        (leftFactorUnfolding T * onlineCoreMatrix Bp hn T θ) α δ₂ * rightFactorUnfoldingT T δ₂ β =
        ∑ γ : Fin dθ → Fin n, ∑ δ₁ : Fin (r ⟨d, by omega⟩),
          (leftFactorUnfolding T α δ₁ * midChain T dθ le_rfl γ δ₁ δ₂ *
            rightFactorUnfoldingT T δ₂ β) *
            ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j) := by
      intro δ₂
      rw [Matrix.mul_apply, Finset.sum_mul]
      have hH : ∀ δ₁ : Fin (r ⟨d, by omega⟩),
          leftFactorUnfolding T α δ₁ * onlineCoreMatrix Bp hn T θ δ₁ δ₂ *
            rightFactorUnfoldingT T δ₂ β =
          ∑ γ : Fin dθ → Fin n,
            (leftFactorUnfolding T α δ₁ * midChain T dθ le_rfl γ δ₁ δ₂ *
              rightFactorUnfoldingT T δ₂ β) *
              ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j) := by
        intro δ₁
        rw [onlineCoreMatrix_def, onlineCoreStep_apply_eq_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring
      simp_rw [hH]; rw [Finset.sum_comm]
    simp_rw [step1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hLHS]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  congr 1
  have hL : ∀ δ₁ : Fin (r ⟨d, by omega⟩),
      leftFactorUnfolding T α δ₁ =
        T.prefixMat d (by omega) (joinIdx α γ β) ⟨0, NeZero.pos (r 0)⟩ δ₁ := by
    intro δ₁
    have hidx : (fun p : Fin d ↦ joinIdx α γ β ⟨p.1, by omega⟩) = α := funext fun p ↦ by simp
    have h := ttLeftUnfolding_apply_eq_prefixMat T d (by omega) (joinIdx α γ β) δ₁
    rw [hidx] at h
    exact h
  have hR : ∀ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
      rightFactorUnfoldingT T δ₂ β =
        T.suffixMat (d + dθ) (by omega) (joinIdx α γ β) δ₂ ⟨0, NeZero.pos (r (Fin.last _))⟩ := by
    intro δ₂
    have hidx : (fun q : Fin (d + dθ + d - (d + dθ)) ↦ joinIdx α γ β ⟨d + dθ + q.1, by omega⟩) =
        fun q ↦ β ⟨q.1, by omega⟩ :=
      funext fun q ↦ by simpa using joinIdx_apply_right α γ β ⟨q.1, by omega⟩
    have h := ttRightUnfolding_apply_eq_suffixMat T (d + dθ) (by omega) (joinIdx α γ β) δ₂
    rw [hidx] at h
    exact h
  have hmid : (fun j : Fin dθ ↦ joinIdx α γ β ⟨d + j.1, by omega⟩) = γ := funext fun j ↦ by simp
  rw [T.eval_eq_prefixMat_mul_suffixMat (d + dθ) (by omega),
    prefixMat_add_eq_mul_midChain T dθ le_rfl (joinIdx α γ β), hmid]
  simp only [Matrix.mul_apply, hL, hR, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Mode dimensions `(n, ..., n, 1, n, ..., n)` of the `(2d + 1)`-core parametric tensor train. -/
def paramTTDims (d n : ℕ) : Fin (d + 1 + d) → ℕ := fun k ↦ if k.1 = d then 1 else n

theorem paramTTDims_def (d n : ℕ) : paramTTDims d n = fun k ↦ if k.1 = d then 1 else n := by rfl

/-- Bond-rank profile `(r_0, ..., r_d, r_{d+dθ}, ..., r_D)` of the `(2d + 1)`-core parametric TT.
-/
def paramTTRanks (r : Fin (d + dθ + d + 1) → ℕ) : Fin (d + 1 + d + 1) → ℕ :=
  fun k ↦ if h : k.1 ≤ d then r ⟨k.1, by omega⟩ else r ⟨k.1 + dθ - 1, by omega⟩

theorem paramTTRanks_def (r : Fin (d + dθ + d + 1) → ℕ) :
    paramTTRanks r = fun k ↦
      if h : k.1 ≤ d then r ⟨k.1, by omega⟩ else r ⟨k.1 + dθ - 1, by omega⟩ := by rfl

private lemma paramTTRanks_of_le (r : Fin (d + dθ + d + 1) → ℕ) {k : Fin (d + 1 + d + 1)}
    (hk : k.1 ≤ d) : paramTTRanks r k = r ⟨k.1, by omega⟩ := by
  simp only [paramTTRanks_def, hk, ↓reduceDIte]

private lemma paramTTRanks_of_gt (r : Fin (d + dθ + d + 1) → ℕ) {k : Fin (d + 1 + d + 1)}
    (hk : d < k.1) : paramTTRanks r k = r ⟨k.1 + dθ - 1, by omega⟩ := by
  have h : ¬ k.1 ≤ d := by omega
  simp only [paramTTRanks_def, h, ↓reduceDIte]

/-- The left boundary rank of `paramTTRanks r` is nonzero whenever `r 0` is nonzero. -/
instance instNeZeroParamTTRanksZero {r : Fin (d + dθ + d + 1) → ℕ} [NeZero (r 0)] :
    NeZero (paramTTRanks r 0) := by
  have h : paramTTRanks r 0 = r 0 :=
    (paramTTRanks_of_le r (by dsimp; omega)).trans (congrArg r (Fin.ext rfl))
  rw [h]; infer_instance

/-- The right boundary rank of `paramTTRanks r` is nonzero whenever `r (Fin.last D)` is nonzero. -/
instance instNeZeroParamTTRanksLast {r : Fin (d + dθ + d + 1) → ℕ}
    [NeZero (r (Fin.last (d + dθ + d)))] :
    NeZero (paramTTRanks r (Fin.last (d + 1 + d))) := by
  have h : paramTTRanks r (Fin.last (d + 1 + d)) = r (Fin.last (d + dθ + d)) :=
    (paramTTRanks_of_gt r (by dsimp; omega)).trans (congrArg r (Fin.ext (by dsimp; omega)))
  rw [h]; infer_instance

/-- The `(2d + 1)`-core parametric tensor train
`[G_1, ..., G_d, T^{(2)}(H(θ)), G_{d+dθ+1}, ..., G_D]` representing `M_F^{{d}}(θ)`. -/
noncomputable def paramTTDecomposition (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    TensorTrain.TTDecomposition (d + 1 + d) (paramTTDims d n) (paramTTRanks r) ℝ where
  cores p α s β :=
    if h1 : p.1 < d then
      T.cores ⟨p.1, by omega⟩
        (Fin.cast (paramTTRanks_of_le r (by dsimp; omega)) α)
        (Fin.cast (by simp [paramTTDims_def, Nat.ne_of_lt h1]) s)
        (Fin.cast (paramTTRanks_of_le r (by dsimp; omega)) β)
    else if h2 : p.1 = d then
      twist2 (onlineCoreMatrix Bp hn T θ)
        (Fin.cast ((paramTTRanks_of_le r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp; omega)))) α)
        (Fin.cast (by simp [paramTTDims_def, h2]) s)
        (Fin.cast ((paramTTRanks_of_gt r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp; omega)))) β)
    else
      have hne : p.1 ≠ d := by omega
      T.cores ⟨p.1 + dθ - 1, by omega⟩
        (Fin.cast ((paramTTRanks_of_gt r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp)))) α)
        (Fin.cast (by simp [paramTTDims_def, hne]) s)
        (Fin.cast ((paramTTRanks_of_gt r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp; omega)))) β)

/-- Multi-index `(α, 0, β)` on `paramTTDims d n` matching `(α, β)` in `M_F^{{d}}(θ)`. -/
def paramTTIdx (α β : Fin d → Fin n) (p : Fin (d + 1 + d)) : Fin (paramTTDims d n p) :=
  if h1 : p.1 < d then Fin.cast (by simp [paramTTDims_def, Nat.ne_of_lt h1]) (α ⟨p.1, h1⟩)
  else if h2 : p.1 = d then ⟨0, by simp [paramTTDims_def, h2]⟩
  else Fin.cast (by simp [paramTTDims_def, show p.1 ≠ d by omega]) (β ⟨p.1 - (d + 1), by omega⟩)

theorem paramTTIdx_def (α β : Fin d → Fin n) (p : Fin (d + 1 + d)) :
    paramTTIdx α β p =
      if h1 : p.1 < d then Fin.cast (by simp [paramTTDims_def, Nat.ne_of_lt h1]) (α ⟨p.1, h1⟩)
      else if h2 : p.1 = d then ⟨0, by simp [paramTTDims_def, h2]⟩
      else Fin.cast (by simp [paramTTDims_def, show p.1 ≠ d by omega])
        (β ⟨p.1 - (d + 1), by omega⟩) := by rfl

/-- Evaluating the `(2d + 1)`-core parametric tensor train at `(α, 0, β)` reproduces
`paramTensor Bp hn T.eval θ α β`. -/
theorem paramTTDecomposition_eval [NeZero (r 0)] [NeZero (r (Fin.last (d + dθ + d)))]
    (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (α β : Fin d → Fin n) :
    (paramTTDecomposition Bp hn T θ).eval (paramTTIdx α β) = paramTensor Bp hn T.eval θ α β := by
  let P := paramTTDecomposition Bp hn T θ
  let idx := paramTTIdx α β
  have hpre : ∀ k (hk : k ≤ d) (γ : Fin (paramTTRanks r ⟨k, by omega⟩)),
      P.prefixMat k (by omega) idx ⟨0, NeZero.pos (paramTTRanks r 0)⟩ γ =
        ttLeftUnfolding T k (by omega) (fun i ↦ α ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
          (Fin.cast (paramTTRanks_of_le r hk) γ) := by
    intro k hk
    induction k with
    | zero =>
      intro γ
      rw [P.prefixMat_zero, ttLeftUnfolding_zero]
      simp only [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
      by_cases h : γ.1 = 0 <;> simp [h, eq_comm]
    | succ k ih =>
      intro γ
      rw [P.prefixMat_succ, Matrix.mul_apply, ttLeftUnfolding_succ_apply]
      let e : Fin (paramTTRanks r ⟨k, by omega⟩) ≃ Fin (r ⟨k, by omega⟩) :=
        finCongr (paramTTRanks_of_le r (Nat.le_of_succ_le hk))
      refine Fintype.sum_equiv e _ _ fun δ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) δ, P.slice_apply]
      have hklt : k < d := hk
      have hidx : Fin.cast (by simp [paramTTDims_def, Nat.ne_of_lt hklt]) (idx ⟨k, by omega⟩) =
          α ⟨k, hklt⟩ := by simp [idx, paramTTIdx_def, hklt]
      simp only [P, paramTTDecomposition, hklt, ↓reduceDIte, hidx, e, finCongr_apply]
      rfl
  have hsuf : ∀ m (hm : m ≤ d) (γ : Fin (paramTTRanks r ⟨d + 1 + (d - m), by omega⟩)),
      P.suffixMat (d + 1 + (d - m)) (by omega) idx γ
        ⟨0, NeZero.pos (paramTTRanks r (Fin.last (d + 1 + d)))⟩ =
        ttRightUnfolding T (d + dθ + (d - m)) (by omega)
          (Fin.cast ((paramTTRanks_of_gt r (by dsimp; omega)).trans
            (congrArg r (Fin.ext (by dsimp; omega)))) γ)
          (fun q ↦ β ⟨(d - m) + q.1, by omega⟩) := by
    intro m hm
    induction m with
    | zero =>
      intro γ
      have hP : P.suffixMat (d + 1 + (d - 0)) (by omega) idx γ
          ⟨0, NeZero.pos (paramTTRanks r (Fin.last (d + 1 + d)))⟩ =
          if γ.1 = 0 then 1 else 0 := by
        rw [suffixMat_congr P (by omega) (by omega) le_rfl idx
          (y := Fin.cast (congrArg (paramTTRanks r) (Fin.ext (by dsimp))) γ) (by simp)]
        rw [P.suffixMat_last]
        simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
      have hT : ttRightUnfolding T (d + dθ + (d - 0)) (by omega)
          (Fin.cast ((paramTTRanks_of_gt r (by dsimp; omega)).trans
            (congrArg r (Fin.ext (by dsimp; omega)))) γ)
          (fun q ↦ β ⟨(d - 0) + q.1, by omega⟩) = if γ.1 = 0 then 1 else 0 := by
        rw [ttRightUnfolding_congr T (by omega) (by omega) le_rfl
          (y := Fin.cast ((paramTTRanks_of_gt r (by dsimp; omega)).trans
            (congrArg r (Fin.ext (by dsimp; omega)))) γ) (by simp)
          (g := fun q ↦ Fin.elim0 ⟨q.1, by omega⟩) (fun q₁ _ _ ↦ by omega)]
        rw [ttRightUnfolding_last]
        simp only [Matrix.of_apply, Fin.val_cast]
      rw [hP, hT]
    | succ m ih =>
      intro γ
      have hltP : d + 1 + (d - (m + 1)) < d + 1 + d := by omega
      have hltT : d + dθ + (d - (m + 1)) < d + dθ + d := by omega
      rw [P.suffixMat_eq_slice_mul _ hltP, Matrix.mul_apply,
        ttRightUnfolding_step_apply T _ hltT]
      let e : Fin (paramTTRanks r ⟨d + 1 + (d - (m + 1)) + 1, by omega⟩) ≃
          Fin (r ⟨d + dθ + (d - (m + 1)) + 1, by omega⟩) :=
        finCongr ((paramTTRanks_of_gt r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp; omega))))
      refine Fintype.sum_equiv e _ _ fun δ ↦ ?_
      have hn1 : ¬ d + 1 + (d - (m + 1)) < d := by omega
      have hn2 : d + 1 + (d - (m + 1)) ≠ d := by omega
      have hcore : P.slice ⟨d + 1 + (d - (m + 1)), hltP⟩ (idx ⟨d + 1 + (d - (m + 1)), hltP⟩) γ δ =
          T.cores ⟨d + dθ + (d - (m + 1)), hltT⟩
            (Fin.cast ((paramTTRanks_of_gt r (by dsimp; omega)).trans
              (congrArg r (Fin.ext (by dsimp; omega)))) γ)
            (β ⟨d - (m + 1) + 0, by omega⟩) (e δ) := by
        rw [P.slice_apply]
        simp only [P, paramTTDecomposition, hn1, hn2, ↓reduceDIte]
        have hcoreEq : (⟨d + 1 + (d - (m + 1)) + dθ - 1, by omega⟩ : Fin (d + dθ + d)) =
            ⟨d + dθ + (d - (m + 1)), hltT⟩ := Fin.ext (by dsimp; omega)
        have hidxVal : (Fin.cast
            (show paramTTDims d n ⟨d + 1 + (d - (m + 1)), hltP⟩ = n by
              simp [paramTTDims_def, hn2])
            (idx ⟨d + 1 + (d - (m + 1)), hltP⟩)).1 = (β ⟨d - (m + 1) + 0, by omega⟩).1 := by
          simp only [idx, paramTTIdx_def, hn1, hn2, ↓reduceDIte, Fin.val_cast]
          congr 2; ext; dsimp; omega
        have hEqC : ∀ {p₁ p₂ : Fin (d + dθ + d)} (hp : p₁ = p₂)
            {a₁ : Fin (r p₁.castSucc)} {a₂ : Fin (r p₂.castSucc)} (ha : a₁.1 = a₂.1)
            {s₁ s₂ : Fin n} (hs : s₁.1 = s₂.1)
            {b₁ : Fin (r p₁.succ)} {b₂ : Fin (r p₂.succ)} (hb : b₁.1 = b₂.1),
            T.cores p₁ a₁ s₁ b₁ = T.cores p₂ a₂ s₂ b₂ := by
          intro p₁ p₂ hp a₁ a₂ ha s₁ s₂ hs b₁ b₂ hb
          subst hp; rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]
        exact hEqC hcoreEq (by simp) hidxVal (by simp [e])
      have hsufEq : P.suffixMat (d + 1 + (d - (m + 1)) + 1) hltP idx δ
            ⟨0, NeZero.pos (paramTTRanks r (Fin.last (d + 1 + d)))⟩ =
          ttRightUnfolding T (d + dθ + (d - (m + 1)) + 1) hltT (e δ)
            (fun q ↦ β ⟨d - (m + 1) + (q.1 + 1), by omega⟩) := by
        rw [suffixMat_congr P (a := d + 1 + (d - (m + 1)) + 1) (b := d + 1 + (d - m))
          (by omega) hltP (by omega) idx
          (y := Fin.cast (congrArg (paramTTRanks r) (Fin.ext (by dsimp; omega))) δ) (by simp)]
        rw [ih (Nat.le_of_succ_le hm)]
        refine ttRightUnfolding_congr T (by omega) _ _ (by simp [e]) (fun q₁ q₂ hq ↦ ?_)
        exact congrArg β (Fin.ext (by dsimp; omega))
      simp only [Fin.cast_eq_self]
      rw [hcore, hsufEq]
  rw [paramTensor_tt_eval_eq_L_H_Rt, Matrix.mul_apply]
  change P.eval idx = _
  rw [P.eval_eq_sum_prefix_slice_suffix ⟨d, by omega⟩ idx]
  let eL : Fin (paramTTRanks r ⟨d, by omega⟩) ≃ Fin (r ⟨d, by omega⟩) :=
    finCongr (paramTTRanks_of_le r le_rfl)
  let eR : Fin (paramTTRanks r ⟨d + 1, by omega⟩) ≃ Fin (r ⟨d + dθ, by omega⟩) :=
    finCongr ((paramTTRanks_of_gt r (by dsimp; omega)).trans
      (congrArg r (Fin.ext (by dsimp; omega))))
  have hRHS :
      (∑ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
        (leftFactorUnfolding T * onlineCoreMatrix Bp hn T θ) α δ₂ *
        rightFactorUnfoldingT T δ₂ β) =
      ∑ δ₁ : Fin (r ⟨d, by omega⟩), ∑ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
        leftFactorUnfolding T α δ₁ * onlineCoreMatrix Bp hn T θ δ₁ δ₂ *
          rightFactorUnfoldingT T δ₂ β := by
    simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hRHS]
  refine Fintype.sum_equiv eL _ _ fun γ₁ ↦ Fintype.sum_equiv eR _ _ fun γ₂ ↦ ?_
  have h1 := hpre d le_rfl γ₁
  have h2 := hsuf d le_rfl (Fin.cast (congrArg (paramTTRanks r) (Fin.ext (by dsimp; omega))) γ₂)
  have hPmid : P.cores ⟨d, by omega⟩ γ₁ (idx ⟨d, by omega⟩) γ₂ =
      onlineCoreMatrix Bp hn T θ (eL γ₁) (eR γ₂) := by
    simp [P, paramTTDecomposition, twist2_apply, eL, eR]
  have hSufEq : P.suffixMat (d + 1) (by omega) idx γ₂
        ⟨0, NeZero.pos (paramTTRanks r (Fin.last (d + 1 + d)))⟩ =
      rightFactorUnfoldingT T (eR γ₂) β := by
    rw [suffixMat_congr P (a := d + 1) (b := d + 1 + (d - d)) (by omega) (by omega) (by omega) idx
      (y := Fin.cast (congrArg (paramTTRanks r) (Fin.ext (by dsimp; omega))) γ₂) (by simp)]
    rw [h2, rightFactorUnfoldingT_def, Matrix.submatrix_apply, id_eq]
    · apply ttRightUnfolding_congr T (by omega)
      · simp [eR]
      · intro q₁ q₂ hq; exact congrArg β (Fin.ext (by dsimp; omega))
    · dsimp; omega
  rw [h1, hPmid, hSufEq, leftFactorUnfolding_def]
  rfl

/-- Recursive Phase 3 correctness for the source factor: `S_k = (U_k ⋉ ... ⋉ U_1) * L_k`. -/
theorem pttkSourceStep_eq (hr0 : r 0 = 1) (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k ≤ d) :
    pttkSourceStep U T k hk =
      iteratedFaceSplitting (fun i : Fin k ↦ U ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) *
        ttLeftUnfolding T k (by omega) := by
  induction k with
  | zero =>
    ext a α
    rw [pttkSourceStep_zero_apply, Matrix.mul_apply, Fintype.sum_unique]
    rw [iteratedFaceSplitting_zero_apply, ttLeftUnfolding_zero, Matrix.of_apply]
    have hα : α.1 = 0 := by have := α.2; change α.1 < r 0 at this; omega
    simp [hα]
  | succ k ih =>
    rw [pttkSourceStep_succ, ih (Nat.le_of_succ_le hk)]
    have hU : U ⟨k, hk⟩ = U ⟨k, hk⟩ * (1 : Matrix (Fin n) (Fin n) ℝ) := (Matrix.mul_one _).symm
    have hmix :
        faceSplitting (U ⟨k, hk⟩)
          (iteratedFaceSplitting (fun i : Fin k ↦ U ⟨i.1, by omega⟩) *
            ttLeftUnfolding T k (by omega)) =
        faceSplitting (U ⟨k, hk⟩) (iteratedFaceSplitting (fun i : Fin k ↦ U ⟨i.1, by omega⟩)) *
          ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ ttLeftUnfolding T k (by omega)) := by
      conv_lhs => rw [hU]
      exact (faceSplitting_mul_kronecker (U ⟨k, hk⟩)
        (iteratedFaceSplitting (fun i : Fin k ↦ U ⟨i.1, by omega⟩))
        (1 : Matrix (Fin n) (Fin n) ℝ) (ttLeftUnfolding T k (by omega))).symm
    rw [hmix, Matrix.mul_assoc]
    ext a β
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let e : (Fin (k + 1) → Fin n) ≃ Fin n × (Fin k → Fin n) :=
      { toFun := fun α ↦ (α (Fin.last k), fun i ↦ α i.castSucc)
        invFun := fun ⟨s, α'⟩ i ↦ Fin.lastCases s α' i
        left_inv := fun α ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨s, α'⟩ ↦ by ext <;> simp }
    refine (Fintype.sum_equiv e _ _ fun α ↦ ?_).symm
    simp only [e, Equiv.coe_fn_mk, iteratedFaceSplitting_succ, ttLeftUnfolding_succ,
      Matrix.submatrix_apply, id_eq]
    rfl

/-- Exact factorization `S = (U_d ⋉ ... ⋉ U_1) * L` of the offline source factor (Algorithm 2). -/
theorem pttkSourceFactor_eq_sourceMatrix_mul_L (hr0 : r 0 = 1)
    (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    pttkSourceFactor U T = iteratedFaceSplitting U * leftFactorUnfolding T := by
  rw [pttkSourceFactor_def, leftFactorUnfolding_def, pttkSourceStep_eq hr0 U T d le_rfl]

/-- Source factor matrix equality `S = F_s L` for Chebyshev factor matrices. -/
theorem pttkSourceFactor_factorMatrix (hr0 : r 0 = 1) (Bs : NumericalAnalysis.AxisBox d)
    (hn : 1 ≤ n) (X : Fin Ns → EuclideanSpace ℝ (Fin d))
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    pttkSourceFactor (factorMatrix Bs n hn X) T =
      sourceTargetMatrix Bs n hn X * leftFactorUnfolding T := by
  rw [pttkSourceFactor_eq_sourceMatrix_mul_L hr0, iteratedFaceSplitting_factorMatrix]

/-- Recursive Phase 3 correctness for the transposed target factor:
`T_k = R_{D - k}ᵀ * (V_{d - k + 1} ⋉ ... ⋉ V_d)ᵀ`. -/
theorem pttkTargetStep_eq (hrD : r (Fin.last (d + dθ + d)) = 1)
    (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k ≤ d) :
    pttkTargetStep V T k hk =
      (ttRightUnfolding T (d + dθ + (d - k)) (by omega)).submatrix id
        (fun (β : Fin k → Fin n) q ↦ β ⟨q.1, by omega⟩) *
        (iteratedFaceSplitting (fun i : Fin k ↦ V ⟨d - k + i.1, by omega⟩))ᵀ := by
  induction k with
  | zero =>
    ext α b
    rw [pttkTargetStep_zero_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.submatrix_apply,
      id_eq, Matrix.transpose_apply, iteratedFaceSplitting_zero_apply]
    have hT : ∀ f, ttRightUnfolding T (d + dθ + (d - 0)) (by omega) α f =
        if α.1 = 0 then 1 else 0 := by
      intro f
      rw [ttRightUnfolding_congr T (by omega) (by omega) le_rfl
        (y := Fin.cast (congrArg r (Fin.ext (by dsimp))) α) (by simp)
        (g := fun q ↦ Fin.elim0 ⟨q.1, by omega⟩) (fun q₁ _ _ ↦ by omega)]
      rw [ttRightUnfolding_last]; simp
    have hα : α.1 = 0 := by
      have h1 := α.2
      have h2 : r ⟨d + dθ + (d - 0), by omega⟩ = 1 := by
        convert hrD using 2; ext; dsimp
      omega
    rw [hT]; simp [hα]
  | succ k ih =>
    rw [pttkTargetStep_succ, ih (Nat.le_of_succ_le hk)]
    set j : ℕ := d + dθ + (d - (k + 1))
    have hlt : j < d + dθ + d := by omega
    let prevR : Matrix (Fin (r ⟨j + 1, Nat.lt_succ_of_le hlt⟩)) (Fin k → Fin n) ℝ :=
      ((ttRightUnfolding T (d + dθ + (d - k)) (by omega)).submatrix id
        (fun (β : Fin k → Fin n) q ↦ β ⟨q.1, by omega⟩)).submatrix
        (Fin.cast (congrArg r (Fin.ext (by dsimp; omega)))) id
    have hprevR : prevR =
        (ttRightUnfolding T (j + 1) hlt).submatrix id
          (fun (β : Fin k → Fin n) q ↦ β ⟨q.1, by omega⟩) := by
      ext α β
      simp only [prevR, Matrix.submatrix_apply, id_eq]
      refine ttRightUnfolding_congr T (by omega) _ _ (by simp) (fun q₁ q₂ hq ↦ ?_)
      exact congrArg β (Fin.ext hq)
    have hsub :
        ((ttRightUnfolding T (d + dθ + (d - k)) (by omega)).submatrix id
          (fun (β : Fin k → Fin n) q ↦ β ⟨q.1, by omega⟩) *
            (iteratedFaceSplitting (fun i : Fin k ↦ V ⟨d - k + i.1, by omega⟩))ᵀ).submatrix
          (Fin.cast (congrArg r (Fin.ext (by dsimp; omega)))) id =
        prevR * (iteratedFaceSplitting (fun i : Fin k ↦ V ⟨d - k + i.1, by omega⟩))ᵀ := by
      ext α b; simp [prevR, Matrix.mul_apply]
    rw [hsub, hprevR]
    set Fk := iteratedFaceSplitting (fun i : Fin k ↦ V ⟨d - k + i.1, by omega⟩)
    set Rnext := (ttRightUnfolding T (j + 1) hlt).submatrix id
      (fun (β : Fin k → Fin n) q ↦ β ⟨q.1, by omega⟩)
    have hV : (V ⟨d - (k + 1), by omega⟩)ᵀ =
        (1 : Matrix (Fin n) (Fin n) ℝ) * (V ⟨d - (k + 1), by omega⟩)ᵀ := (Matrix.one_mul _).symm
    have hmix :
        (Rnext * Fkᵀ).khatriRao (V ⟨d - (k + 1), by omega⟩)ᵀ =
        (Rnext ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (Fkᵀ.khatriRao (V ⟨d - (k + 1), by omega⟩)ᵀ) := by
      conv_lhs => rw [hV]
      exact (kronecker_mul_khatriRao Rnext (1 : Matrix (Fin n) (Fin n) ℝ)
        Fkᵀ (V ⟨d - (k + 1), by omega⟩)ᵀ).symm
    rw [hmix]
    change coreUnfold1 (ttCoreAt T j hlt) *
      ((Rnext ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (Fkᵀ.khatriRao (V ⟨d - (k + 1), by omega⟩)ᵀ)) = _
    rw [← Matrix.mul_assoc]
    ext α b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let e : (Fin (k + 1) → Fin n) ≃ (Fin k → Fin n) × Fin n :=
      { toFun := fun β ↦ (fun q ↦ β ⟨q.1 + 1, by omega⟩, β ⟨0, by omega⟩)
        invFun := fun ⟨β', s⟩ i ↦ if hi : i.1 = 0 then s else β' ⟨i.1 - 1, by omega⟩
        left_inv := fun β ↦ by
          funext i; dsimp only
          split_ifs with hi
          · exact congrArg β (Fin.ext hi.symm)
          · exact congrArg β (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨β', s⟩ ↦ by ext i <;> simp }
    refine (Fintype.sum_equiv e _ _ fun β ↦ ?_).symm
    have hLterm :
        (coreUnfold1 (ttCoreAt T j hlt) * (Rnext ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) α (e β) =
        ttRightUnfolding T j hlt.le α (fun q ↦ β ⟨q.1, by omega⟩) := by
      rw [ttRightUnfolding_step_apply T j hlt, Matrix.mul_apply]
      simp only [e, Equiv.coe_fn_mk, coreUnfold1_apply, ttCoreAt_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Matrix.one_apply, Rnext, Matrix.submatrix_apply, id_eq]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Fin.cast_eq_self]
    have hRterm :
        (Fkᵀ.khatriRao (V ⟨d - (k + 1), by omega⟩)ᵀ) (e β) b =
        (iteratedFaceSplitting (fun i : Fin (k + 1) ↦ V ⟨d - (k + 1) + i.1, by omega⟩))ᵀ β b := by
      simp only [e, Equiv.coe_fn_mk, Matrix.khatriRao_apply, Matrix.transpose_apply, Fk,
        iteratedFaceSplitting_eq_prod]
      rw [Fin.prod_univ_succ, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hidx : (⟨d - k + i.1, by omega⟩ : Fin d) = ⟨d - (k + 1) + (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact congrFun (congrFun (congrArg V hidx) b) (β ⟨i.1 + 1, by omega⟩)
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hLterm, hRterm]

/-- Exact factorization `T_matᵀ = Rᵀ * (V_d ⋉ ... ⋉ V_1)ᵀ` (Algorithm 2). -/
theorem pttkTargetFactor_transpose_eq_Rt_mul_targetMatrixT (hrD : r (Fin.last (d + dθ + d)) = 1)
    (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    (pttkTargetFactor V T)ᵀ = rightFactorUnfoldingT T * (iteratedFaceSplitting V)ᵀ := by
  rw [pttkTargetFactor_def, Matrix.transpose_transpose, pttkTargetStep_eq hrD V T d le_rfl]
  ext α b
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, rightFactorUnfoldingT_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hL : ttRightUnfolding T (d + dθ + (d - d)) (by omega)
      (Fin.cast (congrArg r (Fin.ext (by dsimp; omega))) α) (fun q ↦ β ⟨q.1, by omega⟩) =
      ttRightUnfolding T (d + dθ) (by omega) α (fun q ↦ β ⟨q.1, by omega⟩) :=
    ttRightUnfolding_congr T (by omega) _ _ (by simp) (fun q₁ q₂ hq ↦ congrArg β (Fin.ext hq))
  have hR : (iteratedFaceSplitting (fun i : Fin d ↦ V ⟨d - d + i.1, by omega⟩))ᵀ β b =
      (iteratedFaceSplitting V)ᵀ β b := by
    simp only [Matrix.transpose_apply, iteratedFaceSplitting_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact congrFun (congrFun (congrArg V (Fin.ext (by dsimp; omega))) b) (β i)
  rw [hL, hR]

/-- Exact factorization `T_mat = (V_d ⋉ ... ⋉ V_1) * R` of the offline target factor. -/
theorem pttkTargetFactor_eq_targetMatrix_mul_R (hrD : r (Fin.last (d + dθ + d)) = 1)
    (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    pttkTargetFactor V T = iteratedFaceSplitting V * (rightFactorUnfoldingT T)ᵀ := by
  have h := congrArg Matrix.transpose (pttkTargetFactor_transpose_eq_Rt_mul_targetMatrixT hrD V T)
  simpa [Matrix.transpose_mul] using h

/-- PTTK kernel matrix approximation equals `F_s * M_F^{{d}}(θ) * F_tᵀ` (Sec. 3.3). -/
theorem pttkApprox_eq_source_paramTensor_target [NeZero (r 0)] [NeZero (r (Fin.last (d + dθ + d)))]
    (hr0 : r 0 = 1) (hrD : r (Fin.last (d + dθ + d)) = 1)
    (Bs : NumericalAnalysis.AxisBox d) (Bp : NumericalAnalysis.AxisBox dθ)
    (Bt : NumericalAnalysis.AxisBox d) (hn : 1 ≤ n)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (Y : Fin Nt → EuclideanSpace ℝ (Fin d))
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    pttkApprox Bp hn (factorMatrix Bs n hn X) (factorMatrix Bt n hn Y) T θ =
      sourceTargetMatrix Bs n hn X * paramTensor Bp hn T.eval θ *
        (sourceTargetMatrix Bt n hn Y)ᵀ := by
  rw [pttkApprox_def, pttkSourceFactor_factorMatrix hr0,
    pttkTargetFactor_transpose_eq_Rt_mul_targetMatrixT hrD, iteratedFaceSplitting_factorMatrix,
    paramTensor_tt_eval_eq_L_H_Rt]
  simp only [Matrix.mul_assoc]

/-- Entrywise expansion of the PTTK kernel matrix approximation as a multivariate Chebyshev sum
with coefficient tensor `T.eval`. -/
theorem pttkApprox_entry_eq_sum [NeZero (r 0)] [NeZero (r (Fin.last (d + dθ + d)))]
    (hr0 : r 0 = 1) (hrD : r (Fin.last (d + dθ + d)) = 1)
    (Bs : NumericalAnalysis.AxisBox d) (Bp : NumericalAnalysis.AxisBox dθ)
    (Bt : NumericalAnalysis.AxisBox d) (hn : 1 ≤ n)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (Y : Fin Nt → EuclideanSpace ℝ (Fin d))
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (a : Fin Ns) (b : Fin Nt) :
    pttkApprox Bp hn (factorMatrix Bs n hn X) (factorMatrix Bt n hn Y) T θ a b =
      ∑ α : Fin (d + dθ + d) → Fin n,
        T.eval α * ∏ j : Fin (d + dθ + d),
          chebBasisPoly ((concatBox Bs Bp Bt).lower j) ((concatBox Bs Bp Bt).upper j) n hn
            (α j) (joinDomain (X a) θ (Y b) j) := by
  rw [pttkApprox_eq_source_paramTensor_target hr0 hrD Bs Bp Bt hn X Y T θ]
  simp only [Matrix.mul_apply, sourceTargetMatrix_apply, factorMatrix_apply, paramTensor_apply,
    Matrix.transpose_apply]
  have hLHS :
      (∑ β : Fin d → Fin n,
        (∑ α : Fin d → Fin n,
          (∏ i : Fin d, chebBasisPoly (Bs.lower i) (Bs.upper i) n hn (α i) (X a i)) *
            ∑ γ : Fin dθ → Fin n, T.eval (joinIdx α γ β) *
              ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j)) *
        ∏ i : Fin d, chebBasisPoly (Bt.lower i) (Bt.upper i) n hn (β i) (Y b i)) =
      ∑ p : (Fin d → Fin n) × (Fin dθ → Fin n) × (Fin d → Fin n),
        T.eval (joinIdx p.1 p.2.1 p.2.2) *
          ((∏ i : Fin d, chebBasisPoly (Bs.lower i) (Bs.upper i) n hn (p.1 i) (X a i)) *
            (∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (p.2.1 j) (θ j)) *
            (∏ i : Fin d, chebBasisPoly (Bt.lower i) (Bt.upper i) n hn (p.2.2 i) (Y b i))) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hLHS]
  refine Fintype.sum_equiv (joinIdxEquiv d dθ (Fin n)) _ _ fun ⟨α, γ, β⟩ ↦ ?_
  simp only [joinIdxEquiv_apply]
  congr 1
  have hprod :
      ∏ j : Fin (d + dθ + d),
        chebBasisPoly ((concatBox Bs Bp Bt).lower j) ((concatBox Bs Bp Bt).upper j) n hn
          (joinIdx α γ β j) (joinDomain (X a) θ (Y b) j) =
      (∏ i : Fin d, chebBasisPoly (Bs.lower i) (Bs.upper i) n hn (α i) (X a i)) *
        (∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j)) *
        (∏ i : Fin d, chebBasisPoly (Bt.lower i) (Bt.upper i) n hn (β i) (Y b i)) := by
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hidx : (Fin.castAdd d (Fin.castAdd dθ i) : Fin (d + dθ + d)) = ⟨i.1, by omega⟩ :=
          Fin.ext rfl
        rw [hidx, concatBox_lower_left, concatBox_upper_left, joinIdx_apply_left,
          joinDomain_apply_left]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hidx : (Fin.castAdd d (Fin.natAdd d j) : Fin (d + dθ + d)) = ⟨d + j.1, by omega⟩ :=
          Fin.ext rfl
        rw [hidx, concatBox_lower_mid, concatBox_upper_mid, joinIdx_apply_mid, joinDomain_apply_mid]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hidx : (Fin.natAdd (d + dθ) i : Fin (d + dθ + d)) = ⟨d + dθ + i.1, by omega⟩ :=
        Fin.ext rfl
      rw [hidx, concatBox_lower_right, concatBox_upper_right, joinIdx_apply_right,
        joinDomain_apply_right]
  exact hprod.symm

end Phase3

/-! ### 4. Section 3.1 Phase 4 TT Representation and Section 3.2 Storage Cost -/

section Phase4

variable {d dθ Ns Nt n : ℕ} {r : Fin (d + dθ + d + 1) → ℕ}

/-- Mode dimensions `(N_s, n, ..., n, N_t)` of the Phase 4 `(dθ + 2)`-mode tensor train. -/
def phase4Dims (Ns Nt n dθ : ℕ) : Fin (dθ + 2) → ℕ :=
  fun k ↦ if k.1 = 0 then Ns else if k.1 = dθ + 1 then Nt else n

theorem phase4Dims_def (Ns Nt n dθ : ℕ) :
    phase4Dims Ns Nt n dθ = fun k ↦ if k.1 = 0 then Ns else if k.1 = dθ + 1 then Nt else n := by
  rfl

/-- Bond-rank profile `(1, r_d, r_{d+1}, ..., r_{d+dθ}, 1)` of the Phase 4 tensor train. -/
def phase4Ranks (r : Fin (d + dθ + d + 1) → ℕ) : Fin (dθ + 2 + 1) → ℕ :=
  fun k ↦ if h : k.1 = 0 ∨ k.1 = dθ + 2 then 1 else r ⟨d + (k.1 - 1), by omega⟩

theorem phase4Ranks_def (r : Fin (d + dθ + d + 1) → ℕ) :
    phase4Ranks r = fun k ↦
      if h : k.1 = 0 ∨ k.1 = dθ + 2 then 1 else r ⟨d + (k.1 - 1), by omega⟩ := by rfl

private lemma phase4Ranks_boundary (r : Fin (d + dθ + d + 1) → ℕ) {k : Fin (dθ + 2 + 1)}
    (hk : k.1 = 0 ∨ k.1 = dθ + 2) : phase4Ranks r k = 1 := by
  simp only [phase4Ranks_def, hk, ↓reduceDIte]

private lemma phase4Ranks_interior (r : Fin (d + dθ + d + 1) → ℕ) {k : Fin (dθ + 2 + 1)}
    (hk : ¬ (k.1 = 0 ∨ k.1 = dθ + 2)) : phase4Ranks r k = r ⟨d + (k.1 - 1), by omega⟩ := by
  simp only [phase4Ranks_def, hk, ↓reduceDIte]

/-- The left boundary rank of `phase4Ranks r` equals `1` and is therefore nonzero. -/
instance instNeZeroPhase4RanksZero {r : Fin (d + dθ + d + 1) → ℕ} :
    NeZero (phase4Ranks r 0) := by
  rw [phase4Ranks_boundary r (Or.inl rfl)]; infer_instance

/-- The right boundary rank of `phase4Ranks r` equals `1` and is therefore nonzero. -/
instance instNeZeroPhase4RanksLast {r : Fin (d + dθ + d + 1) → ℕ} :
    NeZero (phase4Ranks r (Fin.last (dθ + 2))) := by
  rw [phase4Ranks_boundary r (Or.inr (by dsimp))]; infer_instance

/-- The Phase 4 `(dθ + 2)`-mode tensor train `[T^{(1)}(S), G_{d+1}, ..., G_{d+dθ}, T^{(3)}(Tᵀ)]`
of Algorithm 2 (Phase 4). -/
def phase4TTDecomposition (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    TensorTrain.TTDecomposition (dθ + 2) (phase4Dims Ns Nt n dθ) (phase4Ranks r) ℝ where
  cores p α s β :=
    if h0 : p.1 = 0 then
      twist1 (pttkSourceFactor U T)
        (Fin.cast (phase4Ranks_boundary r (Or.inl (by dsimp; omega))) α)
        (Fin.cast (by simp [phase4Dims_def, h0]) s)
        (Fin.cast ((phase4Ranks_interior r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp; omega)))) β)
    else if hlast : p.1 = dθ + 1 then
      twist3 (pttkTargetFactor V T)ᵀ
        (Fin.cast ((phase4Ranks_interior r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp; omega)))) α)
        (Fin.cast (by simp [phase4Dims_def, hlast]) s)
        (Fin.cast (phase4Ranks_boundary r (Or.inr (by dsimp; omega))) β)
    else
      T.cores ⟨d + (p.1 - 1), by omega⟩
        (Fin.cast ((phase4Ranks_interior r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp)))) α)
        (Fin.cast (by simp [phase4Dims_def, h0, hlast]) s)
        (Fin.cast ((phase4Ranks_interior r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp; omega)))) β)

/-- Multi-index `(a, γ, b)` on `phase4Dims Ns Nt n dθ`. -/
def phase4Idx (a : Fin Ns) (γ : Fin dθ → Fin n) (b : Fin Nt) (p : Fin (dθ + 2)) :
    Fin (phase4Dims Ns Nt n dθ p) :=
  if h0 : p.1 = 0 then Fin.cast (by simp [phase4Dims_def, h0]) a
  else if hlast : p.1 = dθ + 1 then Fin.cast (by simp [phase4Dims_def, hlast]) b
  else Fin.cast (by simp [phase4Dims_def, h0, hlast]) (γ ⟨p.1 - 1, by omega⟩)

theorem phase4Idx_def (a : Fin Ns) (γ : Fin dθ → Fin n) (b : Fin Nt) (p : Fin (dθ + 2)) :
    phase4Idx a γ b p =
      if h0 : p.1 = 0 then Fin.cast (by simp [phase4Dims_def, h0]) a
      else if hlast : p.1 = dθ + 1 then Fin.cast (by simp [phase4Dims_def, hlast]) b
      else Fin.cast (by simp [phase4Dims_def, h0, hlast]) (γ ⟨p.1 - 1, by omega⟩) := by rfl

/-- Contracting modes `1, ..., dθ` of the Phase 4 tensor train against the Chebyshev parameter
basis vectors reproduces `pttkApprox`. -/
theorem phase4TTDecomposition_contract_eq_pttkApprox
    (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ) (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (a : Fin Ns) (b : Fin Nt) :
    ∑ γ : Fin dθ → Fin n,
      (phase4TTDecomposition U V T).eval (phase4Idx a γ b) *
        ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j) =
      pttkApprox Bp hn U V T θ a b := by
  let Q := phase4TTDecomposition U V T
  have hpre : ∀ (γ : Fin dθ → Fin n) (k : ℕ) (hk : k ≤ dθ)
      (β : Fin (phase4Ranks r ⟨k + 1, by omega⟩)),
      Q.prefixMat (k + 1) (by omega) (phase4Idx a γ b) ⟨0, NeZero.pos (phase4Ranks r 0)⟩ β =
        (pttkSourceFactor U T * midChain T k hk (fun j ↦ γ ⟨j.1, by omega⟩)) a
          (Fin.cast ((phase4Ranks_interior r (by dsimp; omega)).trans
            (congrArg r (Fin.ext (by dsimp)))) β) := by
    intro γ k hk
    induction k with
    | zero =>
      intro β
      rw [Q.prefixMat_succ, Q.prefixMat_zero, Matrix.one_mul, Q.slice_apply, midChain,
        Matrix.mul_one]
      simp [Q, phase4TTDecomposition, phase4Idx_def]
    | succ k ih =>
      intro β
      rw [Q.prefixMat_succ, Matrix.mul_apply, midChain, ← Matrix.mul_assoc, Matrix.mul_apply]
      let e : Fin (phase4Ranks r ⟨k + 1, by omega⟩) ≃ Fin (r ⟨d + k, by omega⟩) :=
        finCongr ((phase4Ranks_interior r (by dsimp; omega)).trans
          (congrArg r (Fin.ext (by dsimp))))
      refine Fintype.sum_equiv e _ _ fun δ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk) δ, Q.slice_apply, T.slice_apply]
      have h0 : k + 1 ≠ 0 := by omega
      have hlast : k + 1 ≠ dθ + 1 := by omega
      simp only [Q, phase4TTDecomposition, h0, hlast, ↓reduceDIte, phase4Idx_def, e,
        finCongr_apply]
      rfl
  have heval : ∀ γ : Fin dθ → Fin n,
      Q.eval (phase4Idx a γ b) =
        (pttkSourceFactor U T * midChain T dθ le_rfl γ * (pttkTargetFactor V T)ᵀ) a b := by
    intro γ
    rw [Q.eval_eq_last_core, Matrix.mul_apply]
    let e : Fin (phase4Ranks r ⟨dθ + 1, by omega⟩) ≃ Fin (r ⟨d + dθ, by omega⟩) :=
      finCongr ((phase4Ranks_interior r (by dsimp; omega)).trans
        (congrArg r (Fin.ext (by dsimp))))
    refine Fintype.sum_equiv e _ _ fun δ ↦ ?_
    rw [hpre γ dθ le_rfl δ]
    have h0 : dθ + 1 ≠ 0 := by omega
    simp only [Q, phase4TTDecomposition, Fin.val_last, h0, ↓reduceDIte, phase4Idx_def, twist3_apply,
      e, finCongr_apply]
    rfl
  change ∑ γ : Fin dθ → Fin n, Q.eval (phase4Idx a γ b) * _ = _
  simp_rw [heval]
  rw [pttkApprox_def, Matrix.mul_apply]
  have hRHS :
      (∑ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
        (pttkSourceFactor U T * onlineCoreMatrix Bp hn T θ) a δ₂ *
          (pttkTargetFactor V T)ᵀ δ₂ b) =
      ∑ γ : Fin dθ → Fin n,
        (∑ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
          (pttkSourceFactor U T * midChain T dθ le_rfl γ) a δ₂ *
            (pttkTargetFactor V T)ᵀ δ₂ b) *
          ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j) := by
    have step : ∀ δ₂ : Fin (r ⟨d + dθ, by omega⟩),
        (pttkSourceFactor U T * onlineCoreMatrix Bp hn T θ) a δ₂ * (pttkTargetFactor V T)ᵀ δ₂ b =
        ∑ γ : Fin dθ → Fin n,
          ((pttkSourceFactor U T * midChain T dθ le_rfl γ) a δ₂ *
            (pttkTargetFactor V T)ᵀ δ₂ b) *
            ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j) := by
      intro δ₂
      rw [Matrix.mul_apply, Finset.sum_mul]
      have h1 : ∀ δ₁ : Fin (r ⟨d, by omega⟩),
          pttkSourceFactor U T a δ₁ * onlineCoreMatrix Bp hn T θ δ₁ δ₂ *
            (pttkTargetFactor V T)ᵀ δ₂ b =
          ∑ γ : Fin dθ → Fin n,
            (pttkSourceFactor U T a δ₁ * midChain T dθ le_rfl γ δ₁ δ₂ *
              (pttkTargetFactor V T)ᵀ δ₂ b) *
              ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j) := by
        intro δ₁
        rw [onlineCoreMatrix_def, onlineCoreStep_apply_eq_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    simp_rw [step]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ by rw [Finset.sum_mul]
  rw [hRHS]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Matrix.mul_apply]

/-- Exact storage cost of the Phase 4 tensor train equals `pttkStorageCost` (Sec. 3.2). -/
theorem phase4TTDecomposition_storageCount_eq :
    TensorTrain.storageCount (dθ + 2) (phase4Dims Ns Nt n dθ) (phase4Ranks r) =
      pttkStorageCost Ns Nt n d dθ r := by
  rw [TensorTrain.storageCount_def, pttkStorageCost_def]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : phase4Ranks r (0 : Fin (dθ + 2)).castSucc * phase4Dims Ns Nt n dθ 0 *
      phase4Ranks r (0 : Fin (dθ + 2)).succ = Ns * r ⟨d, by omega⟩ := by
    rw [phase4Ranks_boundary r (Or.inl rfl), phase4Ranks_interior r (by simp)]
    simp only [phase4Dims_def, Fin.val_zero, ↓reduceIte, one_mul]
    exact congrArg (Ns * r ·) (Fin.ext (by simp))
  have hlast : phase4Ranks r (Fin.last dθ).succ.castSucc *
      phase4Dims Ns Nt n dθ (Fin.last dθ).succ * phase4Ranks r (Fin.last dθ).succ.succ =
      Nt * r ⟨d + dθ, by omega⟩ := by
    rw [phase4Ranks_interior r (by dsimp; omega),
      phase4Ranks_boundary r (Or.inr (by dsimp))]
    have hne0 : dθ + 1 ≠ 0 := by omega
    simp only [phase4Dims_def, Fin.val_succ, Fin.val_last, hne0, ↓reduceIte, mul_one]
    rw [mul_comm]
    exact congrArg (Nt * r ·) (Fin.ext (by dsimp))
  have hmid :
      (∑ j : Fin dθ,
        phase4Ranks r j.castSucc.succ.castSucc * phase4Dims Ns Nt n dθ j.castSucc.succ *
          phase4Ranks r j.castSucc.succ.succ) =
      ∑ j : Fin dθ, n * r ⟨d + j.1, by omega⟩ * r ⟨d + j.1 + 1, by omega⟩ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [phase4Ranks_interior r (by dsimp; omega), phase4Ranks_interior r (by dsimp; omega)]
    have h0' : j.1 + 1 ≠ 0 := by omega
    have hl' : j.1 + 1 ≠ dθ + 1 := by omega
    simp only [phase4Dims_def, Fin.val_succ, Fin.val_castSucc, h0', hl', ↓reduceIte]
    have hEq1 : (⟨d + (j.1 + 1 - 1), by omega⟩ : Fin (d + dθ + d + 1)) =
        ⟨d + j.1, by omega⟩ := Fin.ext (by dsimp)
    have hEq2 : (⟨d + (j.1 + 1 + 1 - 1), by omega⟩ : Fin (d + dθ + d + 1)) =
        ⟨d + j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hEq1, hEq2]; ring
  rw [h0, hlast, hmid]
  omega

end Phase4

end Papers.arxiv_2406_06344
