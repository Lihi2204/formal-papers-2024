module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeram Venkat, Milinda Fernando, Stefan
   Henneking, Omar Ghattas, "Fast and Scalable FFT-Based GPU-Accelerated Algorithms for
   Block-Triangular Toeplitz Matrices with Application to Linear Inverse Problems Governed by
   Autonomous Dynamical Systems", arXiv:2407.13066, https://arxiv.org/abs/2407.13066, DOI:
   https://doi.org/10.1137/24m1683172. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13066.BlockToeplitzFFT

/-!
# Distributed 2D Processor-Grid Block-Toeplitz FFT Algorithms (`arXiv:2407.13066`)

Formalization of the distributed 2D processor-grid partitioning, broadcast-compute-reduce forward
and adjoint matvecs, ceiling-block non-divisible edge padding, and multi-GPU distributed FFT
matvecs from Sections 3.2–3.5 of Sreeram Venkat, Milinda Fernando, Stefan Henneking, and Omar
Ghattas, *Fast And Scalable FFT-Based GPU-Accelerated Algorithms for Block-Triangular Toeplitz
Matrices With Application to Linear Inverse Problems Governed by Autonomous Dynamical Systems*
(`methods.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_13066`:
1. **Fiber-group processor partitioning**:
   - `fiberProcMat`, `fiberProcMat_def`, `fiberProcMat_apply`,
     `fiberwise_soti_mulVec`, `fiberwise_soti_conjTranspose_mulVec`,
     `fiberProcMat_broadcast_reduce_forward`, `fiberProcMat_broadcast_reduce_adjoint`,
     `fiberProcMat_broadcast_reduce_transpose`.
2. **Ceiling-block 2D processor-grid partitioning (`r × c`) and global entry recovery**:
   - `procLocalMat`, `procLocalMat_def`, `procLocalMat_apply`,
     `procLocalParam`, `procLocalParam_def`, `procLocalParam_apply`,
     `procLocalData`, `procLocalData_def`, `procLocalData_apply`,
     `procLocalKernel`, `procLocalKernel_def`, `procLocalKernel_apply`.
   - `procLocalMat_broadcast_reduce_forward`, `procLocalMat_broadcast_reduce_adjoint`,
     `procLocalMat_broadcast_reduce_transpose`, `procLocalMat_mulVec_global`,
     `procLocalMat_conjTranspose_mulVec_global`, `procLocalMat_apply_of_mul_eq`,
     `procLocalParam_apply_of_mul_eq`, `procLocalData_apply_of_mul_eq`,
     `procLocalMat_prodSwap_blockLowerToeplitz`, `procLocalData_blockLowerToeplitz_fft_forward`,
     `procLocalParam_blockLowerToeplitz_fft_adjoint`.
3. **Non-divisible grid and non-Toeplitz sharpness witnesses**:
   - `p2oProcGrid_nondivisible_witness`, `exists_not_blockLowerToeplitz_lowerTriangular_witness`.

## Source correspondence

- `methods.tex` (Sections 3.2–3.5):
  - Section 3.2 (`sec:ReadingBlockToeplitz`), Algorithm 3 (`alg:matvec2`):
    `fiberProcMat`, `fiberwise_soti_mulVec`, `fiberwise_soti_conjTranspose_mulVec`,
    `fiberProcMat_broadcast_reduce_forward`, `fiberProcMat_broadcast_reduce_adjoint`,
    `procLocalMat`, `procLocalParam`, `procLocalData`, `procLocalKernel`,
    `procLocalMat_broadcast_reduce_forward`, `procLocalMat_broadcast_reduce_adjoint`,
    `procLocalMat_apply_of_mul_eq`, `procLocalData_blockLowerToeplitz_fft_forward`,
    `procLocalParam_blockLowerToeplitz_fft_adjoint`.

## Formalization Notes

See `README.md#formalization-notes` for non-breaking index and wording slips in
`eq:BlockMatvec`, `eq:BlockTransMatvec`, Section 3.2 (`lines 108, 111`), and Algorithm 3
(`alg:matvec2`, `methods.tex`, lines 162 and 169).
-/

public section

namespace Papers.arxiv_2407_13066

open Matrix PaperLib.Matrix
open scoped BigOperators Matrix

/-! ### 1. 2D Processor-Grid Partitioning (Fiber-Group and Ceiling-Block Layouts) -/

section ProcessorGrid

/-- Local matrix block owned by processor `(i, j)` under general row/column fiber groupings
`rGroup : α → ι` and `cGroup : β → κ`. -/
@[expose]
def fiberProcMat {α β γ δ ι κ R : Type*} (A : Matrix (α × γ) (β × δ) R)
    (rGroup : α → ι) (cGroup : β → κ) (i : ι) (j : κ) :
    Matrix ({a : α // rGroup a = i} × γ) ({b : β // cGroup b = j} × δ) R :=
  Matrix.of fun p q ↦ A (p.1.1, p.2) (q.1.1, q.2)

/-- Definitional expansion of `fiberProcMat`. -/
theorem fiberProcMat_def {α β γ δ ι κ R : Type*} (A : Matrix (α × γ) (β × δ) R)
    (rGroup : α → ι) (cGroup : β → κ) (i : ι) (j : κ) :
    fiberProcMat A rGroup cGroup i j = Matrix.of fun p q ↦ A (p.1.1, p.2) (q.1.1, q.2) := rfl

@[simp, grind =]
theorem fiberProcMat_apply {α β γ δ ι κ R : Type*} (A : Matrix (α × γ) (β × δ) R)
    (rGroup : α → ι) (cGroup : β → κ) (i : ι) (j : κ)
    (p : {a : α // rGroup a = i} × γ) (q : {b : β // cGroup b = j} × δ) :
    fiberProcMat A rGroup cGroup i j p q = A (p.1.1, p.2) (q.1.1, q.2) := rfl

/-- General fiberwise broadcast-compute-reduce decomposition for a SOTI matvec. -/
theorem fiberwise_soti_mulVec {α β γ δ κ R : Type*} [Fintype β] [Fintype δ] [Fintype κ]
    [DecidableEq κ] [NonUnitalNonAssocSemiring R]
    (A : Matrix (α × γ) (β × δ) R) (cGroup : β → κ) (m : β × δ → R) (a : α) (t : γ) :
    (A *ᵥ m) (a, t) =
      ∑ j : κ, ∑ b : {b : β // cGroup b = j}, ∑ s : δ, A (a, t) (b.1, s) * m (b.1, s) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  exact (Fintype.sum_fiberwise cGroup fun b ↦ ∑ s : δ, A (a, t) (b, s) * m (b, s)).symm

/-- General fiberwise broadcast-compute-reduce decomposition for a SOTI adjoint matvec. -/
theorem fiberwise_soti_conjTranspose_mulVec {α β γ δ ι R : Type*} [Fintype α] [Fintype γ]
    [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    (A : Matrix (α × γ) (β × δ) R) (rGroup : α → ι) (d : α × γ → R) (b : β) (s : δ) :
    (Aᴴ *ᵥ d) (b, s) =
      ∑ i : ι, ∑ a : {a : α // rGroup a = i}, ∑ t : γ,
        star (A (a.1, t) (b, s)) * d (a.1, t) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simpa only [Matrix.conjTranspose_apply] using
    (Fintype.sum_fiberwise rGroup fun a ↦ ∑ t : γ, star (A (a, t) (b, s)) * d (a, t)).symm

/-- Broadcast-compute-reduce forward matvec in terms of `fiberProcMat`. -/
theorem fiberProcMat_broadcast_reduce_forward {α β γ δ ι κ R : Type*} [Fintype β] [Fintype δ]
    [Fintype κ] [DecidableEq κ] [NonUnitalNonAssocSemiring R]
    (A : Matrix (α × γ) (β × δ) R) (rGroup : α → ι) (cGroup : β → κ) (m : β × δ → R)
    (a : α) (t : γ) :
    ∑ j : κ, (fiberProcMat A rGroup cGroup (rGroup a) j *ᵥ fun q ↦ m (q.1.1, q.2))
        (⟨a, rfl⟩, t) = (A *ᵥ m) (a, t) := by
  rw [fiberwise_soti_mulVec A cGroup m a t]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rfl

/-- Broadcast-compute-reduce adjoint matvec in terms of `fiberProcMat`. -/
theorem fiberProcMat_broadcast_reduce_adjoint {α β γ δ ι κ R : Type*} [Fintype α] [Fintype γ]
    [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    (A : Matrix (α × γ) (β × δ) R) (rGroup : α → ι) (cGroup : β → κ) (d : α × γ → R)
    (b : β) (s : δ) :
    ∑ i : ι, ((fiberProcMat A rGroup cGroup i (cGroup b))ᴴ *ᵥ fun p ↦ d (p.1.1, p.2))
        (⟨b, rfl⟩, s) = (Aᴴ *ᵥ d) (b, s) := by
  rw [fiberwise_soti_conjTranspose_mulVec A rGroup d b s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, fiberProcMat_apply]

/-- Broadcast-compute-reduce transpose matvec in terms of `fiberProcMat`. -/
theorem fiberProcMat_broadcast_reduce_transpose {α β γ δ ι κ R : Type*} [Fintype α] [Fintype γ]
    [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix (α × γ) (β × δ) R) (rGroup : α → ι) (cGroup : β → κ) (d : α × γ → R)
    (b : β) (s : δ) :
    ∑ i : ι, ((fiberProcMat A rGroup cGroup i (cGroup b))ᵀ *ᵥ fun p ↦ d (p.1.1, p.2))
        (⟨b, rfl⟩, s) = (Aᵀ *ᵥ d) (b, s) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [← Fintype.sum_fiberwise rGroup fun a ↦ ∑ t : γ, Aᵀ (b, s) (a, t) * d (a, t)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rfl

private lemma le_mul_ceil_div {N p : ℕ} (hp : 0 < p) : N ≤ p * ((N + p - 1) / p) := by
  have hdiv := Nat.div_add_mod (N + p - 1) p
  have hmod : (N + p - 1) % p < p := Nat.mod_lt (N + p - 1) hp
  omega

private lemma sum_fin_prod_ceil_div {N p : ℕ} {M : Type*} [AddCommMonoid M] (hp : 0 < p)
    (f : Fin N → M) :
    ∑ j : Fin p, ∑ v : Fin ((N + p - 1) / p),
        (if h : j.1 * ((N + p - 1) / p) + v.1 < N then
          f ⟨j.1 * ((N + p - 1) / p) + v.1, h⟩ else 0) =
      ∑ b : Fin N, f b := by
  set b_p : ℕ := (N + p - 1) / p
  have hle : N ≤ p * b_p := le_mul_ceil_div hp
  rw [← Fintype.sum_prod_type']
  let g : Fin (p * b_p) → M := fun q ↦ if h : q.1 < N then f ⟨q.1, h⟩ else 0
  have hleft :
      ∑ q : Fin p × Fin b_p,
          (if h : q.1.1 * b_p + q.2.1 < N then f ⟨q.1.1 * b_p + q.2.1, h⟩ else 0) =
        ∑ q : Fin (p * b_p), g q := by
    refine Fintype.sum_equiv finProdFinEquiv _ g fun ⟨j, v⟩ ↦ ?_
    have hval : (finProdFinEquiv (j, v)).1 = j.1 * b_p + v.1 := by
      change v.1 + b_p * j.1 = j.1 * b_p + v.1
      ring
    dsimp only [g]
    simp_rw [hval]
  rw [hleft]
  let iEmb : Fin N ↪ Fin (p * b_p) :=
    ⟨Fin.castLE hle, fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsub := Finset.sum_subset (Finset.subset_univ (Finset.univ.map iEmb))
    (f := g) fun q _ hq ↦ by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, iEmb] at hq
      have hge : N ≤ q.1 := by
        by_contra hlt
        exact hq ⟨q.1, Nat.not_le.mp hlt⟩ (Fin.ext rfl)
      simp [g, Nat.not_lt.mpr hge]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [g, iEmb]
  split_ifs with hlt
  · rfl
  · exact absurd b.isLt hlt

/-- Local matrix block on processor `(i, j) : Fin r × Fin c` with ceiling block sizes
`(N_d + r - 1) / r` and `(N_m + c - 1) / c` and zero-padding at out-of-range edge indices. -/
@[expose]
def procLocalMat {N_d N_m N_t : ℕ} {R : Type*} [Zero R] (r c : ℕ)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (i : Fin r) (j : Fin c) :
    Matrix (Fin ((N_d + r - 1) / r) × Fin N_t) (Fin ((N_m + c - 1) / c) × Fin N_t) R :=
  Matrix.of fun p q ↦
    if ha : i.1 * ((N_d + r - 1) / r) + p.1.1 < N_d then
      if hb : j.1 * ((N_m + c - 1) / c) + q.1.1 < N_m then
        A (⟨i.1 * ((N_d + r - 1) / r) + p.1.1, ha⟩, p.2)
          (⟨j.1 * ((N_m + c - 1) / c) + q.1.1, hb⟩, q.2)
      else 0
    else 0

/-- Definitional expansion of `procLocalMat`. -/
theorem procLocalMat_def {N_d N_m N_t : ℕ} {R : Type*} [Zero R] (r c : ℕ)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (i : Fin r) (j : Fin c) :
    procLocalMat r c A i j = Matrix.of fun p q ↦
      if ha : i.1 * ((N_d + r - 1) / r) + p.1.1 < N_d then
        if hb : j.1 * ((N_m + c - 1) / c) + q.1.1 < N_m then
          A (⟨i.1 * ((N_d + r - 1) / r) + p.1.1, ha⟩, p.2)
            (⟨j.1 * ((N_m + c - 1) / c) + q.1.1, hb⟩, q.2)
        else 0
      else 0 := rfl

@[simp, grind =]
theorem procLocalMat_apply {N_d N_m N_t : ℕ} {R : Type*} [Zero R] (r c : ℕ)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (i : Fin r) (j : Fin c)
    (p : Fin ((N_d + r - 1) / r) × Fin N_t) (q : Fin ((N_m + c - 1) / c) × Fin N_t) :
    procLocalMat r c A i j p q =
      if ha : i.1 * ((N_d + r - 1) / r) + p.1.1 < N_d then
        if hb : j.1 * ((N_m + c - 1) / c) + q.1.1 < N_m then
          A (⟨i.1 * ((N_d + r - 1) / r) + p.1.1, ha⟩, p.2)
            (⟨j.1 * ((N_m + c - 1) / c) + q.1.1, hb⟩, q.2)
        else 0
      else 0 := rfl

/-- Local parameter vector slice on processor column `j : Fin c`, zero-padded at out-of-range
edge indices. -/
@[expose]
def procLocalParam {N_m N_t : ℕ} {R : Type*} [Zero R] (c : ℕ) (m : Fin N_m × Fin N_t → R)
    (j : Fin c) : Fin ((N_m + c - 1) / c) × Fin N_t → R :=
  fun q ↦
    if hb : j.1 * ((N_m + c - 1) / c) + q.1.1 < N_m then
      m (⟨j.1 * ((N_m + c - 1) / c) + q.1.1, hb⟩, q.2)
    else 0

/-- Definitional expansion of `procLocalParam`. -/
theorem procLocalParam_def {N_m N_t : ℕ} {R : Type*} [Zero R] (c : ℕ) (m : Fin N_m × Fin N_t → R)
    (j : Fin c) :
    procLocalParam c m j = fun q ↦
      if hb : j.1 * ((N_m + c - 1) / c) + q.1.1 < N_m then
        m (⟨j.1 * ((N_m + c - 1) / c) + q.1.1, hb⟩, q.2)
      else 0 := rfl

@[simp, grind =]
theorem procLocalParam_apply {N_m N_t : ℕ} {R : Type*} [Zero R] (c : ℕ) (m : Fin N_m × Fin N_t → R)
    (j : Fin c) (q : Fin ((N_m + c - 1) / c) × Fin N_t) :
    procLocalParam c m j q =
      if hb : j.1 * ((N_m + c - 1) / c) + q.1.1 < N_m then
        m (⟨j.1 * ((N_m + c - 1) / c) + q.1.1, hb⟩, q.2)
      else 0 := rfl

/-- Local data vector slice on processor row `i : Fin r`, zero-padded at out-of-range edge
indices. -/
@[expose]
def procLocalData {N_d N_t : ℕ} {R : Type*} [Zero R] (r : ℕ) (d : Fin N_d × Fin N_t → R)
    (i : Fin r) : Fin ((N_d + r - 1) / r) × Fin N_t → R :=
  fun p ↦
    if ha : i.1 * ((N_d + r - 1) / r) + p.1.1 < N_d then
      d (⟨i.1 * ((N_d + r - 1) / r) + p.1.1, ha⟩, p.2)
    else 0

/-- Definitional expansion of `procLocalData`. -/
theorem procLocalData_def {N_d N_t : ℕ} {R : Type*} [Zero R] (r : ℕ) (d : Fin N_d × Fin N_t → R)
    (i : Fin r) :
    procLocalData r d i = fun p ↦
      if ha : i.1 * ((N_d + r - 1) / r) + p.1.1 < N_d then
        d (⟨i.1 * ((N_d + r - 1) / r) + p.1.1, ha⟩, p.2)
      else 0 := rfl

@[simp, grind =]
theorem procLocalData_apply {N_d N_t : ℕ} {R : Type*} [Zero R] (r : ℕ) (d : Fin N_d × Fin N_t → R)
    (i : Fin r) (p : Fin ((N_d + r - 1) / r) × Fin N_t) :
    procLocalData r d i p =
      if ha : i.1 * ((N_d + r - 1) / r) + p.1.1 < N_d then
        d (⟨i.1 * ((N_d + r - 1) / r) + p.1.1, ha⟩, p.2)
      else 0 := rfl

/-- Local slice of the kernel family `K : Fin N_t → Matrix (Fin N_d) (Fin N_m) R` on processor
`(i, j) : Fin r × Fin c` (zero-padded at out-of-range edge indices). -/
@[expose]
def procLocalKernel {N_t : ℕ} (N_d N_m r c : ℕ) {R : Type*} [Zero R]
    (K : Fin N_t → Matrix (Fin N_d) (Fin N_m) R) (i : Fin r) (j : Fin c) (k : Fin N_t) :
    Matrix (Fin ((N_d + r - 1) / r)) (Fin ((N_m + c - 1) / c)) R :=
  Matrix.of fun u v ↦
    if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
      if hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m then
        K k ⟨i.1 * ((N_d + r - 1) / r) + u.1, ha⟩ ⟨j.1 * ((N_m + c - 1) / c) + v.1, hb⟩
      else 0
    else 0

/-- Definitional expansion of `procLocalKernel`. -/
theorem procLocalKernel_def {N_t : ℕ} (N_d N_m r c : ℕ) {R : Type*} [Zero R]
    (K : Fin N_t → Matrix (Fin N_d) (Fin N_m) R) (i : Fin r) (j : Fin c) (k : Fin N_t) :
    procLocalKernel N_d N_m r c K i j k = Matrix.of fun u v ↦
      if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
        if hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m then
          K k ⟨i.1 * ((N_d + r - 1) / r) + u.1, ha⟩ ⟨j.1 * ((N_m + c - 1) / c) + v.1, hb⟩
        else 0
      else 0 := rfl

@[simp, grind =]
theorem procLocalKernel_apply {N_t : ℕ} (N_d N_m r c : ℕ) {R : Type*} [Zero R]
    (K : Fin N_t → Matrix (Fin N_d) (Fin N_m) R) (i : Fin r) (j : Fin c) (k : Fin N_t)
    (u : Fin ((N_d + r - 1) / r)) (v : Fin ((N_m + c - 1) / c)) :
    procLocalKernel N_d N_m r c K i j k u v =
      if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
        if hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m then
          K k ⟨i.1 * ((N_d + r - 1) / r) + u.1, ha⟩ ⟨j.1 * ((N_m + c - 1) / c) + v.1, hb⟩
        else 0
      else 0 := rfl

/-- **Distributed forward broadcast-compute-reduce identity** for arbitrary dimensions
`N_d, N_m` and `0 < c`, including non-divisible edge padding. -/
theorem procLocalMat_broadcast_reduce_forward {N_d N_m N_t r c : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (hc : 0 < c)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (m : Fin N_m × Fin N_t → R)
    (i : Fin r) :
    ∑ j : Fin c, procLocalMat r c A i j *ᵥ procLocalParam c m j =
      procLocalData r (A *ᵥ m) i := by
  ext ⟨u, t⟩
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, procLocalMat_apply,
    procLocalParam_apply, procLocalData_apply]
  by_cases ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d
  · simp only [ha, ↓reduceDIte]
    let f : Fin N_m → R := fun b ↦ ∑ s : Fin N_t, A (⟨_, ha⟩, t) (b, s) * m (b, s)
    have hswap :
        (∑ j : Fin c, ∑ v : Fin ((N_m + c - 1) / c), ∑ s : Fin N_t,
          (if hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m then
            A (⟨_, ha⟩, t) (⟨_, hb⟩, s) else 0) *
          (if hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m then
            m (⟨_, hb⟩, s) else 0)) =
        ∑ j : Fin c, ∑ v : Fin ((N_m + c - 1) / c),
          if hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m then
            f ⟨j.1 * ((N_m + c - 1) / c) + v.1, hb⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hb
      · rfl
      · simp
    rw [hswap, sum_fin_prod_ceil_div hc f]
  · simp [ha]

/-- **Distributed adjoint broadcast-compute-reduce identity** for arbitrary dimensions
`N_d, N_m` and `0 < r`, including non-divisible edge padding. -/
theorem procLocalMat_broadcast_reduce_adjoint {N_d N_m N_t r c : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [StarAddMonoid R] (hr : 0 < r)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (d : Fin N_d × Fin N_t → R)
    (j : Fin c) :
    ∑ i : Fin r, (procLocalMat r c A i j)ᴴ *ᵥ procLocalData r d i =
      procLocalParam c (Aᴴ *ᵥ d) j := by
  ext ⟨v, s⟩
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    procLocalMat_apply, procLocalData_apply, procLocalParam_apply]
  by_cases hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m
  · simp only [hb, ↓reduceDIte]
    let f : Fin N_d → R := fun a ↦ ∑ t : Fin N_t, star (A (a, t) (⟨_, hb⟩, s)) * d (a, t)
    have hswap :
        (∑ i : Fin r, ∑ u : Fin ((N_d + r - 1) / r), ∑ t : Fin N_t,
          star (if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
            A (⟨_, ha⟩, t) (⟨_, hb⟩, s) else 0) *
          (if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
            d (⟨_, ha⟩, t) else 0)) =
        ∑ i : Fin r, ∑ u : Fin ((N_d + r - 1) / r),
          if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
            f ⟨i.1 * ((N_d + r - 1) / r) + u.1, ha⟩ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with ha
      · rfl
      · simp
    rw [hswap, sum_fin_prod_ceil_div hr f]
  · simp [hb]

/-- **Distributed transpose broadcast-compute-reduce identity** for arbitrary dimensions
`N_d, N_m` and `0 < r`. -/
theorem procLocalMat_broadcast_reduce_transpose {N_d N_m N_t r c : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (hr : 0 < r)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (d : Fin N_d × Fin N_t → R)
    (j : Fin c) :
    ∑ i : Fin r, (procLocalMat r c A i j)ᵀ *ᵥ procLocalData r d i =
      procLocalParam c (Aᵀ *ᵥ d) j := by
  ext ⟨v, s⟩
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
    procLocalMat_apply, procLocalData_apply, procLocalParam_apply]
  by_cases hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m
  · simp only [hb, ↓reduceDIte]
    let f : Fin N_d → R := fun a ↦ ∑ t : Fin N_t, A (a, t) (⟨_, hb⟩, s) * d (a, t)
    have hswap :
        (∑ i : Fin r, ∑ u : Fin ((N_d + r - 1) / r), ∑ t : Fin N_t,
          (if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
            A (⟨_, ha⟩, t) (⟨_, hb⟩, s) else 0) *
          (if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
            d (⟨_, ha⟩, t) else 0)) =
        ∑ i : Fin r, ∑ u : Fin ((N_d + r - 1) / r),
          if ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d then
            f ⟨i.1 * ((N_d + r - 1) / r) + u.1, ha⟩ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with ha
      · rfl
      · simp
    rw [hswap, sum_fin_prod_ceil_div hr f]
  · simp [hb]

/-- Global entry recovery from the 2D processor-grid forward reduction, valid for arbitrary
`N_d, N_m` and `0 < r, 0 < c` without divisibility assumptions. -/
theorem procLocalMat_mulVec_global {N_d N_m N_t r c : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (hr : 0 < r) (hc : 0 < c)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (m : Fin N_m × Fin N_t → R)
    (a : Fin N_d) (t : Fin N_t) :
    let b_r := (N_d + r - 1) / r
    have hle : N_d ≤ b_r * r := by
      have hdiv := Nat.div_add_mod (N_d + r - 1) r
      have hmod := Nat.mod_lt (N_d + r - 1) hr
      rw [mul_comm] at hdiv
      change b_r * r + (N_d + r - 1) % r = N_d + r - 1 at hdiv
      omega
    have hb : 0 < b_r := by
      have ha := a.isLt
      by_contra h0
      have hb0 : b_r = 0 := Nat.eq_zero_of_not_pos h0
      change N_d ≤ b_r * r at hle
      rw [hb0, zero_mul] at hle
      omega
    have hi : a.1 / b_r < r := Nat.div_lt_of_lt_mul (lt_of_lt_of_le a.isLt hle)
    (A *ᵥ m) (a, t) =
      ∑ j : Fin c, (procLocalMat r c A ⟨a.1 / b_r, hi⟩ j *ᵥ procLocalParam c m j)
        (⟨a.1 % b_r, Nat.mod_lt a.1 hb⟩, t) := by
  intro b_r hle hb hi
  have heq : (a.1 / b_r) * b_r + (a.1 % b_r) = a.1 := by
    rw [mul_comm, Nat.div_add_mod]
  have ha' : (⟨a.1 / b_r, hi⟩ : Fin r).1 * b_r + (⟨a.1 % b_r, Nat.mod_lt a.1 hb⟩ : Fin b_r).1 <
      N_d := by simp [heq]
  have h := congrFun (procLocalMat_broadcast_reduce_forward hc A m ⟨a.1 / b_r, hi⟩)
    (⟨a.1 % b_r, Nat.mod_lt a.1 hb⟩, t)
  rw [Finset.sum_apply] at h
  rw [h, procLocalData_apply, dite_eq_left ha']
  congr 1; exact Prod.ext (Fin.ext heq.symm) rfl

/-- Global entry recovery from the 2D processor-grid adjoint reduction, valid for arbitrary
`N_d, N_m` and `0 < r, 0 < c` without divisibility assumptions. -/
theorem procLocalMat_conjTranspose_mulVec_global {N_d N_m N_t r c : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] [StarAddMonoid R] (hr : 0 < r) (hc : 0 < c)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (d : Fin N_d × Fin N_t → R)
    (b : Fin N_m) (s : Fin N_t) :
    let b_c := (N_m + c - 1) / c
    have hle : N_m ≤ b_c * c := by
      have hdiv := Nat.div_add_mod (N_m + c - 1) c
      have hmod := Nat.mod_lt (N_m + c - 1) hc
      rw [mul_comm] at hdiv
      change b_c * c + (N_m + c - 1) % c = N_m + c - 1 at hdiv
      omega
    have hbpos : 0 < b_c := by
      have hblt := b.isLt
      by_contra h0
      have hb0 : b_c = 0 := Nat.eq_zero_of_not_pos h0
      change N_m ≤ b_c * c at hle
      rw [hb0, zero_mul] at hle
      omega
    have hj : b.1 / b_c < c := Nat.div_lt_of_lt_mul (lt_of_lt_of_le b.isLt hle)
    (Aᴴ *ᵥ d) (b, s) =
      ∑ i : Fin r, ((procLocalMat r c A i ⟨b.1 / b_c, hj⟩)ᴴ *ᵥ procLocalData r d i)
        (⟨b.1 % b_c, Nat.mod_lt b.1 hbpos⟩, s) := by
  intro b_c hle hbpos hj
  have heq : (b.1 / b_c) * b_c + (b.1 % b_c) = b.1 := by
    rw [mul_comm, Nat.div_add_mod]
  have hb' : (⟨b.1 / b_c, hj⟩ : Fin c).1 * b_c +
      (⟨b.1 % b_c, Nat.mod_lt b.1 hbpos⟩ : Fin b_c).1 < N_m := by simp [heq]
  have h := congrFun (procLocalMat_broadcast_reduce_adjoint hr A d ⟨b.1 / b_c, hj⟩)
    (⟨b.1 % b_c, Nat.mod_lt b.1 hbpos⟩, s)
  rw [Finset.sum_apply] at h
  rw [h, procLocalParam_apply, dite_eq_left hb']
  congr 1; exact Prod.ext (Fin.ext heq.symm) rfl

private lemma fin_mul_add_lt {r b_r N : ℕ} (h : r * b_r = N) (i : Fin r) (u : Fin b_r) :
    i.1 * b_r + u.1 < N := by
  have hi : i.1 + 1 ≤ r := i.isLt
  have hu : u.1 < b_r := u.isLt
  calc i.1 * b_r + u.1 < i.1 * b_r + b_r := Nat.add_lt_add_left hu _
    _ = (i.1 + 1) * b_r := by ring
    _ ≤ r * b_r := Nat.mul_le_mul_right b_r hi
    _ = N := h

/-- Exact indexing without padding guards for `procLocalMat` when `r * ((N_d + r - 1) / r) = N_d`
and `c * ((N_m + c - 1) / c) = N_m`. -/
theorem procLocalMat_apply_of_mul_eq {N_d N_m N_t r c : ℕ} {R : Type*} [Zero R]
    (hr : r * ((N_d + r - 1) / r) = N_d) (hc : c * ((N_m + c - 1) / c) = N_m)
    (A : Matrix (Fin N_d × Fin N_t) (Fin N_m × Fin N_t) R) (i : Fin r) (j : Fin c)
    (p : Fin ((N_d + r - 1) / r) × Fin N_t) (q : Fin ((N_m + c - 1) / c) × Fin N_t) :
    procLocalMat r c A i j p q =
      A (⟨i.1 * ((N_d + r - 1) / r) + p.1.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.1.isLt _)
          ((Nat.succ_mul i.1 _).symm.trans_le ((Nat.mul_le_mul_right _ i.isLt).trans hr.le))⟩,
        p.2)
        (⟨j.1 * ((N_m + c - 1) / c) + q.1.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left q.1.isLt _)
            ((Nat.succ_mul j.1 _).symm.trans_le ((Nat.mul_le_mul_right _ j.isLt).trans hc.le))⟩,
          q.2) := by
  rw [procLocalMat_apply, dite_eq_left (fin_mul_add_lt hr i p.1),
    dite_eq_left (fin_mul_add_lt hc j q.1)]

/-- Exact indexing without padding guards for `procLocalParam` when
`c * ((N_m + c - 1) / c) = N_m`. -/
theorem procLocalParam_apply_of_mul_eq {N_m N_t c : ℕ} {R : Type*} [Zero R]
    (hc : c * ((N_m + c - 1) / c) = N_m) (m : Fin N_m × Fin N_t → R) (j : Fin c)
    (q : Fin ((N_m + c - 1) / c) × Fin N_t) :
    procLocalParam c m j q =
      m (⟨j.1 * ((N_m + c - 1) / c) + q.1.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left q.1.isLt _)
          ((Nat.succ_mul j.1 _).symm.trans_le ((Nat.mul_le_mul_right _ j.isLt).trans hc.le))⟩,
        q.2) := by
  rw [procLocalParam_apply, dite_eq_left (fin_mul_add_lt hc j q.1)]

/-- Exact indexing without padding guards for `procLocalData` when
`r * ((N_d + r - 1) / r) = N_d`. -/
theorem procLocalData_apply_of_mul_eq {N_d N_t r : ℕ} {R : Type*} [Zero R]
    (hr : r * ((N_d + r - 1) / r) = N_d) (d : Fin N_d × Fin N_t → R) (i : Fin r)
    (p : Fin ((N_d + r - 1) / r) × Fin N_t) :
    procLocalData r d i p =
      d (⟨i.1 * ((N_d + r - 1) / r) + p.1.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.1.isLt _)
          ((Nat.succ_mul i.1 _).symm.trans_le ((Nat.mul_le_mul_right _ i.isLt).trans hr.le))⟩,
        p.2) := by
  rw [procLocalData_apply, dite_eq_left (fin_mul_add_lt hr i p.1)]

/-- On each processor `(i, j)`, partitioning `Matrix.prodSwap (Matrix.blockLowerToeplitz K)`
produces `Matrix.prodSwap (Matrix.blockLowerToeplitz (procLocalKernel N_d N_m r c K i j))`. -/
theorem procLocalMat_prodSwap_blockLowerToeplitz {N_d N_m N_t r c : ℕ} {R : Type*} [Zero R]
    (K : Fin N_t → Matrix (Fin N_d) (Fin N_m) R) (i : Fin r) (j : Fin c) :
    procLocalMat r c (prodSwap (blockLowerToeplitz K)) i j =
      prodSwap (blockLowerToeplitz (procLocalKernel N_d N_m r c K i j)) := by
  ext ⟨u, t⟩ ⟨v, s⟩
  simp only [procLocalMat_apply, prodSwap_apply, blockLowerToeplitz_apply, procLocalKernel_apply]
  by_cases ha : i.1 * ((N_d + r - 1) / r) + u.1 < N_d <;>
    by_cases hb : j.1 * ((N_m + c - 1) / c) + v.1 < N_m <;>
    by_cases hst : (s : ℕ) ≤ t <;> simp [ha, hb, hst]

/-- End-to-end distributed FFT forward matvec: reducing the local FFT forward matvecs across
each processor row `i` recovers `procLocalData r ... i`. -/
theorem procLocalData_blockLowerToeplitz_fft_forward {N_d N_m N_t r c : ℕ} (hc : 0 < c)
    (K : Fin N_t → Matrix (Fin N_d) (Fin N_m) ℂ) (m : Fin N_t × Fin N_m → ℂ) (i : Fin r) :
    ∑ j : Fin c,
        (p2oFFTForwardVec N_t (p2oBlockSpectrum (procLocalKernel N_d N_m r c K i j))
          (procLocalParam c (m ∘ Prod.swap) j ∘ Prod.swap)) ∘ Prod.swap =
      procLocalData r ((blockLowerToeplitz K *ᵥ m) ∘ Prod.swap) i := by
  have hterm : ∀ j : Fin c,
      (p2oFFTForwardVec N_t (p2oBlockSpectrum (procLocalKernel N_d N_m r c K i j))
        (procLocalParam c (m ∘ Prod.swap) j ∘ Prod.swap)) ∘ Prod.swap =
        procLocalMat r c (prodSwap (blockLowerToeplitz K)) i j *ᵥ
          procLocalParam c (m ∘ Prod.swap) j := fun j ↦ by
    rw [p2oFFTForwardVec_soti_eq_mulVec, procLocalMat_prodSwap_blockLowerToeplitz]
  simp_rw [hterm]
  rw [procLocalMat_broadcast_reduce_forward hc, prodSwap_blockLowerToeplitz_mulVec]

/-- End-to-end distributed FFT adjoint matvec: reducing the local FFT adjoint matvecs across
each processor column `j` recovers `procLocalParam c ... j`. -/
theorem procLocalParam_blockLowerToeplitz_fft_adjoint {N_d N_m N_t r c : ℕ} (hr : 0 < r)
    (K : Fin N_t → Matrix (Fin N_d) (Fin N_m) ℂ) (d : Fin N_t × Fin N_d → ℂ) (j : Fin c) :
    ∑ i : Fin r,
        (p2oFFTAdjointVec N_t (p2oBlockSpectrum (procLocalKernel N_d N_m r c K i j))
          (procLocalData r (d ∘ Prod.swap) i ∘ Prod.swap)) ∘ Prod.swap =
      procLocalParam c (((blockLowerToeplitz K)ᴴ *ᵥ d) ∘ Prod.swap) j := by
  have hterm : ∀ i : Fin r,
      (p2oFFTAdjointVec N_t (p2oBlockSpectrum (procLocalKernel N_d N_m r c K i j))
        (procLocalData r (d ∘ Prod.swap) i ∘ Prod.swap)) ∘ Prod.swap =
        (procLocalMat r c (prodSwap (blockLowerToeplitz K)) i j)ᴴ *ᵥ
          procLocalData r (d ∘ Prod.swap) i := fun i ↦ by
    rw [p2oFFTAdjointVec_soti_eq_conjTranspose_mulVec, procLocalMat_prodSwap_blockLowerToeplitz]
  simp_rw [hterm]
  rw [procLocalMat_broadcast_reduce_adjoint hr, prodSwap_conjTranspose, ← prodSwap_mulVec]

end ProcessorGrid

/-! ### 2. Non-Divisible Grid and Sharpness Witnesses -/

section ProcessorGridWitnesses

/-- Positive non-divisible `2 × 2` processor-grid witness (`N_d = 3`, `r = 2`, `N_m = 5`, `c = 2`,
so `b_r = 2`, `b_c = 3`, `2 * 2 = 4 ≠ 3`, `2 * 3 = 6 ≠ 5`) verifying exact forward and adjoint
agreement including zero-padded edge slots. -/
theorem p2oProcGrid_nondivisible_witness :
    let K : Fin 2 → Matrix (Fin 3) (Fin 5) ℂ := fun t ↦
      Matrix.of fun a b ↦ ((t.1 + a.1 + b.1 + 1 : ℕ) : ℂ)
    let m : Fin 2 × Fin 5 → ℂ := fun p ↦ ((p.1.1 + 3 * p.2.1 + 1 : ℕ) : ℂ)
    let d : Fin 2 × Fin 3 → ℂ := fun p ↦ ((2 * p.1.1 + p.2.1 + 1 : ℕ) : ℂ)
    2 * ((3 + 2 - 1) / 2) ≠ 3 ∧
      2 * ((5 + 2 - 1) / 2) ≠ 5 ∧
      (∀ i : Fin 2,
        ∑ j : Fin 2,
          (p2oFFTForwardVec 2 (p2oBlockSpectrum (procLocalKernel 3 5 2 2 K i j))
            (procLocalParam 2 (m ∘ Prod.swap) j ∘ Prod.swap)) ∘ Prod.swap =
          procLocalData 2 ((blockLowerToeplitz K *ᵥ m) ∘ Prod.swap) i) ∧
      (∀ j : Fin 2,
        ∑ i : Fin 2,
          (p2oFFTAdjointVec 2 (p2oBlockSpectrum (procLocalKernel 3 5 2 2 K i j))
            (procLocalData 2 (d ∘ Prod.swap) i ∘ Prod.swap)) ∘ Prod.swap =
          procLocalParam 2 (((blockLowerToeplitz K)ᴴ *ᵥ d) ∘ Prod.swap) j) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact procLocalData_blockLowerToeplitz_fft_forward (by omega) _ _ i
  · exact procLocalParam_blockLowerToeplitz_fft_adjoint (by omega) _ _ j

/-- Sharpness witness: a nonzero lower block-triangular matrix `A : Matrix (Fin 2 × Fin 2)
(Fin 2 × Fin 3) ℂ` that fails `Matrix.IsBlockToeplitz` and `Matrix.blockLowerToeplitz`, has a
non-Toeplitz SOTI block, and fails the naive first-block-column FFT matvec on a vector supported
at time `1`. -/
theorem exists_not_blockLowerToeplitz_lowerTriangular_witness :
    ∃ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 3) ℂ,
      A ≠ 0 ∧
      A.IsBlockLowerTriangular ∧
      A.IsLowerBlockTriangularBy Prod.fst Prod.fst ∧
      ¬ A.IsBlockToeplitz ∧
      (∀ K : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ, A ≠ blockLowerToeplitz K) ∧
      ¬ (Matrix.of fun i j : Fin 2 ↦ prodSwap A (0, i) (0, j)).IsToeplitz ∧
      ∃ m : Fin 2 × Fin 3 → ℂ,
        let K_col : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ := fun k ↦
          Matrix.of fun a b ↦ A (k, a) (0, b)
        p2oFFTForwardVec 2 (p2oBlockSpectrum K_col) m ≠ A *ᵥ m := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 3) ℂ :=
    Matrix.of fun p q ↦ if p = (0, 0) ∧ q = (0, 0) then 1 else 0
  have hA0 : A ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [A] at h
  have hBLT : A.IsBlockLowerTriangular := by
    intro i j a b hij
    simp only [A, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro hp hq
    have hi : i = 0 := congrArg Prod.fst hp
    have hj : j = 0 := congrArg Prod.fst hq
    rw [hi, hj] at hij
    exact absurd hij (lt_irrefl _)
  have hLBT : A.IsLowerBlockTriangularBy Prod.fst Prod.fst :=
    fun p q hpq ↦ hBLT p.1 q.1 p.2 q.2 hpq
  have hnotBT : ¬ A.IsBlockToeplitz := by
    intro hBT
    have h := hBT 0 0 1 1 0 0 rfl
    simp [A] at h
  have hnotToep : ∀ K : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ, A ≠ blockLowerToeplitz K :=
    fun K hK ↦ hnotBT (hK ▸ isBlockToeplitz_blockLowerToeplitz K)
  have hnotSOTI : ¬ (Matrix.of fun i j : Fin 2 ↦ prodSwap A (0, i) (0, j)).IsToeplitz := by
    intro hT
    have h := hT 0 0 1 1 rfl
    simp [A, prodSwap_apply] at h
  let m : Fin 2 × Fin 3 → ℂ := fun q ↦ if q = (1, 0) then 1 else 0
  let K_col : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ := fun k ↦
    Matrix.of fun a b ↦ A (k, a) (0, b)
  have hm_ne : p2oFFTForwardVec 2 (p2oBlockSpectrum K_col) m ≠ A *ᵥ m := by
    rw [p2oFFTForwardVec_eq_mulVec]
    intro heq
    have h10 := congrFun heq (1, 0)
    have hAm : (A *ᵥ m) (1, 0) = 0 := by
      simp [A, m, Matrix.mulVec, dotProduct]
    have hKm : (blockLowerToeplitz K_col *ᵥ m) (1, 0) = 1 := by
      simp [A, m, K_col, Matrix.mulVec, dotProduct, blockLowerToeplitz_apply]
    rw [hKm, hAm] at h10
    exact one_ne_zero h10
  exact ⟨A, hA0, hBLT, hLBT, hnotBT, hnotToep, hnotSOTI, m, hm_ne⟩

end ProcessorGridWitnesses

end Papers.arxiv_2407_13066
