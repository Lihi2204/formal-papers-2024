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

public import PaperLib.NumericalAnalysis.Approximation.TensorChebyshev
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.ZeroLebesgue
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral

/-!
# Core Definitions for Parametric Kernel Tensor Train Approximation

Core mathematical objects for the parametric tensor-train kernel (PTTK) method of Abraham Khan and
Arvind K. Saibaba, *Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition*
(`arXiv:2406.06344`):

1. Parametric kernels, concatenated domain boxes `Ξ = B_s × B_θ × B_t`, and kernel matrices.
2. Face-splitting product `A ⋉ B`.
3. Tensor and matrix Chebyshev (max-entry) norms, little-endian multi-index flattening,
   general tensor unfoldings, tensor-train core unfoldings, and twist tensors.
4. Multivariate Chebyshev interpolation on axis boxes, factor matrices, iterated face-splitting,
   and parameter-contracted interpolation tensors.
5. Offline and online stages of the PTTK algorithm and its storage cost.

All definitions and lemmas use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_06344

open scoped BigOperators Matrix

/-! ### 1. Parametric Kernel and Domain Boxes -/

section Domain
variable {d dθ : ℕ} {α : Type*}

/-- Concatenate three index tuples of lengths `d`, `dθ`, and `d` into a `(d + dθ + d)`-tuple. -/
def joinIdx (a : Fin d → α) (b : Fin dθ → α) (c : Fin d → α) : Fin (d + dθ + d) → α := fun k ↦
  if h1 : k.1 < d then a ⟨k.1, h1⟩
  else if h2 : k.1 < d + dθ then b ⟨k.1 - d, by omega⟩
  else c ⟨k.1 - (d + dθ), by omega⟩

theorem joinIdx_def (a : Fin d → α) (b : Fin dθ → α) (c : Fin d → α) :
    joinIdx a b c = fun k ↦ if h1 : k.1 < d then a ⟨k.1, h1⟩
      else if h2 : k.1 < d + dθ then b ⟨k.1 - d, by omega⟩
      else c ⟨k.1 - (d + dθ), by omega⟩ := by rfl

@[simp] theorem joinIdx_apply_left (a : Fin d → α) (b : Fin dθ → α) (c : Fin d → α) (i : Fin d) :
    joinIdx a b c ⟨i.1, by omega⟩ = a i := by simp [joinIdx_def, i.2]

@[simp] theorem joinIdx_apply_mid (a : Fin d → α) (b : Fin dθ → α) (c : Fin d → α) (j : Fin dθ) :
    joinIdx a b c ⟨d + j.1, by omega⟩ = b j := by
  have h1 : ¬ d + j.1 < d := by omega
  have h2 : d + j.1 < d + dθ := by omega
  simp [joinIdx_def, h1, h2]

@[simp] theorem joinIdx_apply_right (a : Fin d → α) (b : Fin dθ → α) (c : Fin d → α) (i : Fin d) :
    joinIdx a b c ⟨d + dθ + i.1, by omega⟩ = c i := by
  have h1 : ¬ d + dθ + i.1 < d := by omega
  have h2 : ¬ d + dθ + i.1 < d + dθ := by omega
  simp [joinIdx_def, h1, h2]

/-- Extract the first `d` coordinates of a `(d + dθ + d)`-tuple. -/
def splitIdxLeft (v : Fin (d + dθ + d) → α) : Fin d → α := fun i ↦ v ⟨i.1, by omega⟩
theorem splitIdxLeft_def (v : Fin (d + dθ + d) → α) :
    splitIdxLeft v = fun i ↦ v ⟨i.1, by omega⟩ := by rfl
@[simp] theorem splitIdxLeft_apply (v : Fin (d + dθ + d) → α) (i : Fin d) :
    splitIdxLeft v i = v ⟨i.1, by omega⟩ := by rfl

/-- Extract the middle `dθ` coordinates of a `(d + dθ + d)`-tuple. -/
def splitIdxMid (v : Fin (d + dθ + d) → α) : Fin dθ → α := fun j ↦ v ⟨d + j.1, by omega⟩
theorem splitIdxMid_def (v : Fin (d + dθ + d) → α) :
    splitIdxMid v = fun j ↦ v ⟨d + j.1, by omega⟩ := by rfl
@[simp] theorem splitIdxMid_apply (v : Fin (d + dθ + d) → α) (j : Fin dθ) :
    splitIdxMid v j = v ⟨d + j.1, by omega⟩ := by rfl

/-- Extract the last `d` coordinates of a `(d + dθ + d)`-tuple. -/
def splitIdxRight (v : Fin (d + dθ + d) → α) : Fin d → α := fun i ↦ v ⟨d + dθ + i.1, by omega⟩
theorem splitIdxRight_def (v : Fin (d + dθ + d) → α) :
    splitIdxRight v = fun i ↦ v ⟨d + dθ + i.1, by omega⟩ := by rfl
@[simp] theorem splitIdxRight_apply (v : Fin (d + dθ + d) → α) (i : Fin d) :
    splitIdxRight v i = v ⟨d + dθ + i.1, by omega⟩ := by rfl

@[simp] theorem splitIdxLeft_joinIdx (a : Fin d → α) (b : Fin dθ → α) (c : Fin d → α) :
    splitIdxLeft (joinIdx a b c) = a := by ext i; simp
@[simp] theorem splitIdxMid_joinIdx (a : Fin d → α) (b : Fin dθ → α) (c : Fin d → α) :
    splitIdxMid (joinIdx a b c) = b := by ext j; simp
@[simp] theorem splitIdxRight_joinIdx (a : Fin d → α) (b : Fin dθ → α) (c : Fin d → α) :
    splitIdxRight (joinIdx a b c) = c := by ext i; simp

@[simp] theorem joinIdx_splitIdx (v : Fin (d + dθ + d) → α) :
    joinIdx (splitIdxLeft v) (splitIdxMid v) (splitIdxRight v) = v := by
  ext k; rw [joinIdx_def]; dsimp only
  split_ifs with h1 h2
  · rfl
  · simp only [splitIdxMid_apply]; congr 1; ext; dsimp; omega
  · simp only [splitIdxRight_apply]; congr 1; ext; dsimp; omega

/-- Equivalence between `(Fin d, Fin dθ, Fin d)`-tuple triples and `(Fin (d + dθ + d))`-tuples. -/
def joinIdxEquiv (d dθ : ℕ) (α : Type*) :
    ((Fin d → α) × (Fin dθ → α) × (Fin d → α)) ≃ (Fin (d + dθ + d) → α) where
  toFun p := joinIdx p.1 p.2.1 p.2.2
  invFun v := (splitIdxLeft v, splitIdxMid v, splitIdxRight v)
  left_inv p := by ext <;> simp
  right_inv v := joinIdx_splitIdx v

theorem joinIdxEquiv_def (d dθ : ℕ) (α : Type*) :
    (joinIdxEquiv d dθ α : _ → _) = fun p ↦ joinIdx p.1 p.2.1 p.2.2 := by rfl
@[simp] theorem joinIdxEquiv_apply (d dθ : ℕ) (α : Type*) (a : Fin d → α) (b : Fin dθ → α)
    (c : Fin d → α) : joinIdxEquiv d dθ α (a, b, c) = joinIdx a b c := by rfl
@[simp] theorem joinIdxEquiv_symm_apply (d dθ : ℕ) (α : Type*) (v : Fin (d + dθ + d) → α) :
    (joinIdxEquiv d dθ α).symm v = (splitIdxLeft v, splitIdxMid v, splitIdxRight v) := by rfl

/-- Split a concatenated Euclidean point `ξ = (x, θ, y) ∈ ℝ^(d + dθ + d)` into `(x, θ, y)`. -/
def splitDomain (ξ : EuclideanSpace ℝ (Fin (d + dθ + d))) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin d) :=
  (WithLp.toLp 2 (splitIdxLeft ξ.ofLp),
   WithLp.toLp 2 (splitIdxMid ξ.ofLp),
   WithLp.toLp 2 (splitIdxRight ξ.ofLp))

theorem splitDomain_def (ξ : EuclideanSpace ℝ (Fin (d + dθ + d))) :
    splitDomain ξ = (WithLp.toLp 2 (splitIdxLeft ξ.ofLp),
      WithLp.toLp 2 (splitIdxMid ξ.ofLp), WithLp.toLp 2 (splitIdxRight ξ.ofLp)) := by rfl

/-- Concatenate source `x`, parameter `θ`, and target `y` into `ξ = (x, θ, y)`. -/
def joinDomain (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + dθ + d)) :=
  WithLp.toLp 2 (joinIdx x.ofLp θ.ofLp y.ofLp)

theorem joinDomain_def (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ))
    (y : EuclideanSpace ℝ (Fin d)) :
    joinDomain x θ y = WithLp.toLp 2 (joinIdx x.ofLp θ.ofLp y.ofLp) := by rfl

@[simp] theorem joinDomain_apply_left (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    joinDomain x θ y ⟨i.1, by omega⟩ = x i := by simp [joinDomain_def]
@[simp] theorem joinDomain_apply_mid (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) (y : EuclideanSpace ℝ (Fin d)) (j : Fin dθ) :
    joinDomain x θ y ⟨d + j.1, by omega⟩ = θ j := by simp [joinDomain_def]
@[simp] theorem joinDomain_apply_right (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    joinDomain x θ y ⟨d + dθ + i.1, by omega⟩ = y i := by simp [joinDomain_def]
@[simp] theorem splitDomain_joinDomain (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) (y : EuclideanSpace ℝ (Fin d)) :
    splitDomain (joinDomain x θ y) = (x, θ, y) := by simp [splitDomain_def, joinDomain_def]
@[simp] theorem joinDomain_splitDomain (ξ : EuclideanSpace ℝ (Fin (d + dθ + d))) :
    joinDomain (splitDomain ξ).1 (splitDomain ξ).2.1 (splitDomain ξ).2.2 = ξ := by
  simp [splitDomain_def, joinDomain_def]

/-- Concatenate source, parameter, and target axis boxes into `Ξ = B_s × B_θ × B_t`. -/
def concatBox (Bs : NumericalAnalysis.AxisBox d) (Bp : NumericalAnalysis.AxisBox dθ)
    (Bt : NumericalAnalysis.AxisBox d) : NumericalAnalysis.AxisBox (d + dθ + d) where
  lower := joinIdx Bs.lower Bp.lower Bt.lower
  upper := joinIdx Bs.upper Bp.upper Bt.upper
  lower_le k := by
    rw [joinIdx_def, joinIdx_def]; dsimp only
    split_ifs with h1 h2
    · exact Bs.lower_le ⟨k.1, h1⟩
    · exact Bp.lower_le ⟨k.1 - d, by omega⟩
    · exact Bt.lower_le ⟨k.1 - (d + dθ), by omega⟩

theorem concatBox_def (Bs : NumericalAnalysis.AxisBox d) (Bp : NumericalAnalysis.AxisBox dθ)
    (Bt : NumericalAnalysis.AxisBox d) :
    (concatBox Bs Bp Bt).lower = joinIdx Bs.lower Bp.lower Bt.lower ∧
      (concatBox Bs Bp Bt).upper = joinIdx Bs.upper Bp.upper Bt.upper := by exact ⟨rfl, rfl⟩

@[simp] theorem concatBox_lower_left (Bs : NumericalAnalysis.AxisBox d)
    (Bp : NumericalAnalysis.AxisBox dθ) (Bt : NumericalAnalysis.AxisBox d) (i : Fin d) :
    (concatBox Bs Bp Bt).lower ⟨i.1, by omega⟩ = Bs.lower i := by
  rw [(concatBox_def Bs Bp Bt).1]; exact joinIdx_apply_left Bs.lower Bp.lower Bt.lower i
@[simp] theorem concatBox_lower_mid (Bs : NumericalAnalysis.AxisBox d)
    (Bp : NumericalAnalysis.AxisBox dθ) (Bt : NumericalAnalysis.AxisBox d) (j : Fin dθ) :
    (concatBox Bs Bp Bt).lower ⟨d + j.1, by omega⟩ = Bp.lower j := by
  rw [(concatBox_def Bs Bp Bt).1]; exact joinIdx_apply_mid Bs.lower Bp.lower Bt.lower j
@[simp] theorem concatBox_lower_right (Bs : NumericalAnalysis.AxisBox d)
    (Bp : NumericalAnalysis.AxisBox dθ) (Bt : NumericalAnalysis.AxisBox d) (i : Fin d) :
    (concatBox Bs Bp Bt).lower ⟨d + dθ + i.1, by omega⟩ = Bt.lower i := by
  rw [(concatBox_def Bs Bp Bt).1]; exact joinIdx_apply_right Bs.lower Bp.lower Bt.lower i
@[simp] theorem concatBox_upper_left (Bs : NumericalAnalysis.AxisBox d)
    (Bp : NumericalAnalysis.AxisBox dθ) (Bt : NumericalAnalysis.AxisBox d) (i : Fin d) :
    (concatBox Bs Bp Bt).upper ⟨i.1, by omega⟩ = Bs.upper i := by
  rw [(concatBox_def Bs Bp Bt).2]; exact joinIdx_apply_left Bs.upper Bp.upper Bt.upper i
@[simp] theorem concatBox_upper_mid (Bs : NumericalAnalysis.AxisBox d)
    (Bp : NumericalAnalysis.AxisBox dθ) (Bt : NumericalAnalysis.AxisBox d) (j : Fin dθ) :
    (concatBox Bs Bp Bt).upper ⟨d + j.1, by omega⟩ = Bp.upper j := by
  rw [(concatBox_def Bs Bp Bt).2]; exact joinIdx_apply_mid Bs.upper Bp.upper Bt.upper j
@[simp] theorem concatBox_upper_right (Bs : NumericalAnalysis.AxisBox d)
    (Bp : NumericalAnalysis.AxisBox dθ) (Bt : NumericalAnalysis.AxisBox d) (i : Fin d) :
    (concatBox Bs Bp Bt).upper ⟨d + dθ + i.1, by omega⟩ = Bt.upper i := by
  rw [(concatBox_def Bs Bp Bt).2]; exact joinIdx_apply_right Bs.upper Bp.upper Bt.upper i

theorem joinDomain_mem_concatBox_iff {Bs : NumericalAnalysis.AxisBox d}
    {Bp : NumericalAnalysis.AxisBox dθ} {Bt : NumericalAnalysis.AxisBox d}
    {x : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin dθ)}
    {y : EuclideanSpace ℝ (Fin d)} :
    joinDomain x θ y ∈ (concatBox Bs Bp Bt).toSet ↔
      x ∈ Bs.toSet ∧ θ ∈ Bp.toSet ∧ y ∈ Bt.toSet := by
  simp only [NumericalAnalysis.AxisBox.mem_toSet_iff]
  constructor
  · intro h; refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · simpa using h ⟨i.1, by omega⟩
    · simpa using h ⟨d + j.1, by omega⟩
    · simpa using h ⟨d + dθ + i.1, by omega⟩
  · rintro ⟨hx, hθ, hy⟩ k
    rw [(concatBox_def Bs Bp Bt).1, (concatBox_def Bs Bp Bt).2, joinDomain_def]
    simp only [joinIdx_def]
    split_ifs with h1 h2
    · exact hx ⟨k.1, h1⟩
    · exact hθ ⟨k.1 - d, by omega⟩
    · exact hy ⟨k.1 - (d + dθ), by omega⟩

/-- The parametric kernel matrix `K(θ)` evaluated on source points `X` and target points `Y`. -/
def kernelMatrix {Ns Nt : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (Y : Fin Nt → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) : Matrix (Fin Ns) (Fin Nt) ℝ :=
  Matrix.of fun i j ↦ κ (X i) (Y j) θ

theorem kernelMatrix_def {Ns Nt : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (Y : Fin Nt → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    kernelMatrix κ X Y θ = Matrix.of fun i j ↦ κ (X i) (Y j) θ := by rfl

@[simp] theorem kernelMatrix_apply {Ns Nt : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (X : Fin Ns → EuclideanSpace ℝ (Fin d)) (Y : Fin Nt → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin dθ)) (i : Fin Ns) (j : Fin Nt) :
    kernelMatrix κ X Y θ i j = κ (X i) (Y j) θ := by rfl

/-- Kernel `κ` viewed as `f_κ(ξ) = κ(x, y; θ)` on `ξ = (x, θ, y) ∈ ℝ^(d + dθ + d)`. -/
def fKappa
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + dθ + d))) : ℝ :=
  let p := splitDomain ξ; κ p.1 p.2.2 p.2.1

theorem fKappa_def
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + dθ + d))) :
    fKappa κ ξ = κ (splitDomain ξ).1 (splitDomain ξ).2.2 (splitDomain ξ).2.1 := by rfl

@[simp] theorem fKappa_joinDomain
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin dθ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ))
    (y : EuclideanSpace ℝ (Fin d)) : fKappa κ (joinDomain x θ y) = κ x y θ := by
  simp [fKappa_def]

end Domain

/-! ### 2. Matrix Operations: Face-Splitting Product -/

section MatrixOps
variable {q s p R : Type*} [Mul R]

/-- Row-wise Khatri–Rao (face-splitting) product `A ⋉ B = (Aᵀ ⋊ Bᵀ)ᵀ`. -/
def faceSplitting (A : Matrix q s R) (B : Matrix q p R) : Matrix q (s × p) R :=
  (Aᵀ.khatriRao Bᵀ)ᵀ

theorem faceSplitting_def (A : Matrix q s R) (B : Matrix q p R) :
    faceSplitting A B = (Aᵀ.khatriRao Bᵀ)ᵀ := by rfl

@[simp] theorem faceSplitting_apply (A : Matrix q s R) (B : Matrix q p R) (r : q) (ij : s × p) :
    faceSplitting A B r ij = A r ij.1 * B r ij.2 := by
  simp [faceSplitting_def, Matrix.khatriRao_apply]

theorem faceSplitting_transpose (A : Matrix q s R) (B : Matrix q p R) :
    (faceSplitting A B)ᵀ = Aᵀ.khatriRao Bᵀ := by
  ext ij r; simp [Matrix.khatriRao_apply]

theorem khatriRao_transpose {m n k : Type*} (A : Matrix m k R) (B : Matrix n k R) :
    (A.khatriRao B)ᵀ = faceSplitting Aᵀ Bᵀ := by
  ext r ij; simp [Matrix.khatriRao_apply]

end MatrixOps

/-! ### 3. Tensor Basics: Chebyshev Norm, Unfoldings, and Twist Tensors -/

section TensorNorms
variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- Entrywise Chebyshev (max-entry) norm `‖X‖_C = max_i |X_i|` of a finite real tensor. -/
noncomputable def tensorChebNorm (X : ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun i ↦ ‖X i‖₊ : NNReal) : ℝ)

theorem tensorChebNorm_def (X : ι → ℝ) :
    tensorChebNorm X = ((Finset.univ.sup fun i ↦ ‖X i‖₊ : NNReal) : ℝ) := by rfl

theorem tensorChebNorm_nonneg (X : ι → ℝ) : 0 ≤ tensorChebNorm X := by
  rw [tensorChebNorm_def]; exact NNReal.coe_nonneg _

theorem abs_le_tensorChebNorm (X : ι → ℝ) (i : ι) : |X i| ≤ tensorChebNorm X := by
  rw [tensorChebNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact_mod_cast Finset.le_sup (f := fun j ↦ ‖X j‖₊) (Finset.mem_univ i)

theorem tensorChebNorm_le_iff {X : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    tensorChebNorm X ≤ c ↔ ∀ i, |X i| ≤ c := by
  refine ⟨fun h i ↦ (abs_le_tensorChebNorm X i).trans h, fun h ↦ ?_⟩
  rw [tensorChebNorm_def]; lift c to NNReal using hc
  exact_mod_cast Finset.sup_le fun i _ ↦ by
    change (‖X i‖₊ : ℝ) ≤ (c : ℝ); rw [coe_nnNorm, Real.norm_eq_abs]; exact h i

@[simp] theorem tensorChebNorm_zero : tensorChebNorm (0 : ι → ℝ) = 0 :=
  le_antisymm ((tensorChebNorm_le_iff le_rfl).mpr fun _ ↦ by simp) (tensorChebNorm_nonneg _)

theorem tensorChebNorm_sub_le (X Y Z : ι → ℝ) :
    tensorChebNorm (X - Z) ≤ tensorChebNorm (X - Y) + tensorChebNorm (Y - Z) := by
  rw [tensorChebNorm_le_iff (add_nonneg (tensorChebNorm_nonneg _) (tensorChebNorm_nonneg _))]
  intro i
  calc |X i - Z i| = |(X i - Y i) + (Y i - Z i)| := by ring_nf
    _ ≤ |X i - Y i| + |Y i - Z i| := abs_add_le _ _
    _ ≤ tensorChebNorm (X - Y) + tensorChebNorm (Y - Z) :=
      add_le_add (abs_le_tensorChebNorm (X - Y) i) (abs_le_tensorChebNorm (Y - Z) i)

theorem tensorChebNorm_sub_comm (X Y : ι → ℝ) :
    tensorChebNorm (X - Y) = tensorChebNorm (Y - X) := by
  refine le_antisymm ?_ ?_
  · rw [tensorChebNorm_le_iff (tensorChebNorm_nonneg _)]
    intro i; simpa [Pi.sub_apply, abs_sub_comm] using abs_le_tensorChebNorm (Y - X) i
  · rw [tensorChebNorm_le_iff (tensorChebNorm_nonneg _)]
    intro i; simpa [Pi.sub_apply, abs_sub_comm] using abs_le_tensorChebNorm (X - Y) i

theorem tensorChebNorm_eq_zero_iff (X : ι → ℝ) : tensorChebNorm X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ abs_nonpos_iff.mp (h ▸ abs_le_tensorChebNorm X i), ?_⟩
  rintro rfl; exact tensorChebNorm_zero

/-- Entrywise Chebyshev (max-entry) norm `‖A‖_C = max_{i,j} |A_{i,j}|` of a finite matrix. -/
noncomputable def matrixChebNorm (A : Matrix m n ℝ) : ℝ :=
  tensorChebNorm (fun p : m × n ↦ A p.1 p.2)

theorem matrixChebNorm_def (A : Matrix m n ℝ) :
    matrixChebNorm A = tensorChebNorm (fun p : m × n ↦ A p.1 p.2) := by rfl

theorem matrixChebNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ matrixChebNorm A := tensorChebNorm_nonneg _

theorem abs_le_matrixChebNorm (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ matrixChebNorm A :=
  abs_le_tensorChebNorm (fun p : m × n ↦ A p.1 p.2) (i, j)

theorem matrixChebNorm_le_iff {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    matrixChebNorm A ≤ c ↔ ∀ i j, |A i j| ≤ c := by
  rw [matrixChebNorm_def, tensorChebNorm_le_iff hc]
  exact ⟨fun h i j ↦ h (i, j), fun h p ↦ h p.1 p.2⟩

@[simp] theorem matrixChebNorm_zero : matrixChebNorm (0 : Matrix m n ℝ) = 0 := tensorChebNorm_zero

theorem matrixChebNorm_sub_le (A B C : Matrix m n ℝ) :
    matrixChebNorm (A - C) ≤ matrixChebNorm (A - B) + matrixChebNorm (B - C) :=
  tensorChebNorm_sub_le (fun p : m × n ↦ A p.1 p.2) (fun p ↦ B p.1 p.2) (fun p ↦ C p.1 p.2)

theorem matrixChebNorm_transpose (A : Matrix m n ℝ) : matrixChebNorm Aᵀ = matrixChebNorm A := by
  refine le_antisymm ?_ ?_
  · rw [matrixChebNorm_le_iff (matrixChebNorm_nonneg A)]
    intro j i; exact abs_le_matrixChebNorm A i j
  · rw [matrixChebNorm_le_iff (matrixChebNorm_nonneg Aᵀ)]
    intro i j; exact abs_le_matrixChebNorm Aᵀ j i

theorem matrixChebNorm_eq_zero_iff (A : Matrix m n ℝ) : matrixChebNorm A = 0 ↔ A = 0 := by
  rw [matrixChebNorm_def, tensorChebNorm_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun h (i, j), fun h ↦ h ▸ rfl⟩

end TensorNorms

section Unfoldings

/-- One recursive step of little-endian flattening combining the slowest last mode with the
flattened prefix. -/
def littleEndianStepEquiv (j : ℕ) (n : Fin (j + 1) → ℕ) :
    Fin (n (Fin.last j)) × Fin (∏ p : Fin j, n p.castSucc) ≃ Fin (∏ p : Fin (j + 1), n p) :=
  finProdFinEquiv.trans (finCongr (by rw [Fin.prod_univ_castSucc, mul_comm]))

theorem littleEndianStepEquiv_def (j : ℕ) (n : Fin (j + 1) → ℕ) :
    littleEndianStepEquiv j n =
      finProdFinEquiv.trans (finCongr (by rw [Fin.prod_univ_castSucc, mul_comm])) := by rfl

@[simp] theorem littleEndianStepEquiv_val (j : ℕ) (n : Fin (j + 1) → ℕ)
    (q : Fin (n (Fin.last j))) (r : Fin (∏ p : Fin j, n p.castSucc)) :
    (littleEndianStepEquiv j n (q, r)).1 = r.1 + q.1 * ∏ p : Fin j, n p.castSucc := by
  simp [littleEndianStepEquiv_def, mul_comm]

/-- Little-endian multi-index flattening equivalence where mode `0` varies fastest and mode `j - 1`
varies slowest. -/
def littleEndianEquiv :
    {j : ℕ} → (n : Fin j → ℕ) → ((p : Fin j) → Fin (n p)) ≃ Fin (∏ p : Fin j, n p)
  | 0, _ =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ p ↦ Fin.elim0 p
      left_inv := fun f ↦ by ext p; exact Fin.elim0 p
      right_inv := fun ⟨v, hv⟩ ↦ by
        simp only [Finset.univ_eq_empty, Finset.prod_empty] at hv; ext; dsimp; omega }
  | j + 1, n =>
    let split : ((p : Fin (j + 1)) → Fin (n p)) ≃
        Fin (n (Fin.last j)) × ((p : Fin j) → Fin (n p.castSucc)) :=
      { toFun := fun i ↦ (i (Fin.last j), fun p ↦ i p.castSucc)
        invFun := fun ⟨q, r⟩ p ↦ Fin.lastCases q r p
        left_inv := fun i ↦ by ext p; refine Fin.lastCases ?_ (fun k ↦ ?_) p <;> simp
        right_inv := fun ⟨q, r⟩ ↦ by ext <;> simp }
    (split.trans (Equiv.prodCongr (Equiv.refl _) (littleEndianEquiv (fun p ↦ n p.castSucc)))).trans
      (littleEndianStepEquiv j n)

theorem littleEndianEquiv_zero (n : Fin 0 → ℕ) (i : (p : Fin 0) → Fin (n p)) :
    (littleEndianEquiv n i).1 = 0 := by rfl

theorem littleEndianEquiv_succ_val {j : ℕ} (n : Fin (j + 1) → ℕ)
    (i : (p : Fin (j + 1)) → Fin (n p)) :
    (littleEndianEquiv n i).1 =
      (littleEndianEquiv (fun p : Fin j ↦ n p.castSucc) (fun p ↦ i p.castSucc)).1 +
        (i (Fin.last j)).1 * ∏ p : Fin j, n p.castSucc := by
  change (littleEndianStepEquiv j n
    (i (Fin.last j), littleEndianEquiv (fun p : Fin j ↦ n p.castSucc) (fun p ↦ i p.castSucc))).1
    = _
  rw [littleEndianStepEquiv_val]

/-- Combine a prefix multi-index on modes `0 .. j - 1` and a suffix multi-index on modes
`j .. N - 1` into a full multi-index on `Fin N`. -/
def joinUnfoldIdx {N : ℕ} {n : Fin N → ℕ} (j : ℕ) (hj : j ≤ N)
    (r : (p : Fin j) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
    (c : (q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) (k : Fin N) : Fin (n k) :=
  if hk : k.1 < j then r ⟨k.1, hk⟩
  else Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) (c ⟨k.1 - j, by omega⟩)

theorem joinUnfoldIdx_def {N : ℕ} {n : Fin N → ℕ} (j : ℕ) (hj : j ≤ N)
    (r : (p : Fin j) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
    (c : (q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) (k : Fin N) :
    joinUnfoldIdx j hj r c k = if hk : k.1 < j then r ⟨k.1, hk⟩
      else Fin.cast (congrArg n (Fin.ext (by dsimp; omega))) (c ⟨k.1 - j, by omega⟩) := by rfl

/-- Mode-`j` matricization (unfolding) of an order-`N` tensor. -/
def tensorUnfolding {N : ℕ} {n : Fin N → ℕ} {R : Type*} (j : ℕ) (hj : j ≤ N)
    (X : ((p : Fin N) → Fin (n p)) → R) :
    Matrix ((p : Fin j) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
      ((q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) R :=
  Matrix.of fun r c ↦ X (joinUnfoldIdx j hj r c)

theorem tensorUnfolding_def {N : ℕ} {n : Fin N → ℕ} {R : Type*} (j : ℕ) (hj : j ≤ N)
    (X : ((p : Fin N) → Fin (n p)) → R) :
    tensorUnfolding j hj X = Matrix.of fun r c ↦ X (joinUnfoldIdx j hj r c) := by rfl

@[simp] theorem tensorUnfolding_apply {N : ℕ} {n : Fin N → ℕ} {R : Type*} (j : ℕ) (hj : j ≤ N)
    (X : ((p : Fin N) → Fin (n p)) → R)
    (r : (p : Fin j) → Fin (n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
    (c : (q : Fin (N - j)) → Fin (n ⟨j + q.1, by omega⟩)) :
    tensorUnfolding j hj X r c = X (joinUnfoldIdx j hj r c) := by rfl

/-- Flattened mode-`j` unfolding matrix with little-endian row and column indices. -/
def tensorUnfoldingFlat {N : ℕ} {n : Fin N → ℕ} {R : Type*} (j : ℕ) (hj : j ≤ N)
    (X : ((p : Fin N) → Fin (n p)) → R) :
    Matrix (Fin (∏ p : Fin j, n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
      (Fin (∏ q : Fin (N - j), n ⟨j + q.1, by omega⟩)) R :=
  (tensorUnfolding j hj X).submatrix
    (littleEndianEquiv (fun p : Fin j ↦ n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩)).symm
    (littleEndianEquiv (fun q : Fin (N - j) ↦ n ⟨j + q.1, by omega⟩)).symm

theorem tensorUnfoldingFlat_def {N : ℕ} {n : Fin N → ℕ} {R : Type*} (j : ℕ) (hj : j ≤ N)
    (X : ((p : Fin N) → Fin (n p)) → R) :
    tensorUnfoldingFlat j hj X = (tensorUnfolding j hj X).submatrix
      (littleEndianEquiv (fun p : Fin j ↦ n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩)).symm
      (littleEndianEquiv (fun q : Fin (N - j) ↦ n ⟨j + q.1, by omega⟩)).symm := by rfl

theorem tensorUnfolding_eq_submatrix_tensorUnfoldingFlat {N : ℕ} {n : Fin N → ℕ} {R : Type*}
    (j : ℕ) (hj : j ≤ N) (X : ((p : Fin N) → Fin (n p)) → R) :
    tensorUnfolding j hj X = (tensorUnfoldingFlat j hj X).submatrix
      (littleEndianEquiv (fun p : Fin j ↦ n ⟨p.1, Nat.lt_of_lt_of_le p.2 hj⟩))
      (littleEndianEquiv (fun q : Fin (N - j) ↦ n ⟨j + q.1, by omega⟩)) := by
  ext r c; simp [tensorUnfoldingFlat_def]

variable {rL m rR k : ℕ} {R : Type*}

/-- First unfolding `G^{{1}}` of a 3-way TT core in little-endian column order `(rR × m)`. -/
def coreUnfold1 (G : Fin rL → Fin m → Fin rR → R) : Matrix (Fin rL) (Fin rR × Fin m) R :=
  Matrix.of fun α p ↦ G α p.2 p.1
theorem coreUnfold1_def (G : Fin rL → Fin m → Fin rR → R) :
    coreUnfold1 G = Matrix.of fun α p ↦ G α p.2 p.1 := by rfl
@[simp] theorem coreUnfold1_apply (G : Fin rL → Fin m → Fin rR → R) (α : Fin rL)
    (p : Fin rR × Fin m) : coreUnfold1 G α p = G α p.2 p.1 := by rfl

/-- Second unfolding `G^{{2}}` of a 3-way TT core in little-endian row order `(m × rL)`. -/
def coreUnfold2 (G : Fin rL → Fin m → Fin rR → R) : Matrix (Fin m × Fin rL) (Fin rR) R :=
  Matrix.of fun p β ↦ G p.2 p.1 β
theorem coreUnfold2_def (G : Fin rL → Fin m → Fin rR → R) :
    coreUnfold2 G = Matrix.of fun p β ↦ G p.2 p.1 β := by rfl
@[simp] theorem coreUnfold2_apply (G : Fin rL → Fin m → Fin rR → R) (p : Fin m × Fin rL)
    (β : Fin rR) : coreUnfold2 G p β = G p.2 p.1 β := by rfl

/-- Mode-1 twist tensor `T^{(1)}(A) ∈ R^{1 × m × k}` of a matrix `A ∈ R^{m × k}`. -/
def twist1 (A : Matrix (Fin m) (Fin k) R) : Fin 1 → Fin m → Fin k → R := fun _ i j ↦ A i j
theorem twist1_def (A : Matrix (Fin m) (Fin k) R) : twist1 A = fun _ i j ↦ A i j := by rfl
@[simp] theorem twist1_apply (A : Matrix (Fin m) (Fin k) R) (α : Fin 1) (i : Fin m) (j : Fin k) :
    twist1 A α i j = A i j := by rfl

/-- Mode-2 twist tensor `T^{(2)}(A) ∈ R^{m × 1 × k}` of a matrix `A ∈ R^{m × k}`. -/
def twist2 (A : Matrix (Fin m) (Fin k) R) : Fin m → Fin 1 → Fin k → R := fun i _ j ↦ A i j
theorem twist2_def (A : Matrix (Fin m) (Fin k) R) : twist2 A = fun i _ j ↦ A i j := by rfl
@[simp] theorem twist2_apply (A : Matrix (Fin m) (Fin k) R) (i : Fin m) (s : Fin 1) (j : Fin k) :
    twist2 A i s j = A i j := by rfl

/-- Mode-3 twist tensor `T^{(3)}(A) ∈ R^{m × k × 1}` of a matrix `A ∈ R^{m × k}`. -/
def twist3 (A : Matrix (Fin m) (Fin k) R) : Fin m → Fin k → Fin 1 → R := fun i j _ ↦ A i j
theorem twist3_def (A : Matrix (Fin m) (Fin k) R) : twist3 A = fun i j _ ↦ A i j := by rfl
@[simp] theorem twist3_apply (A : Matrix (Fin m) (Fin k) R) (i : Fin m) (j : Fin k) (β : Fin 1) :
    twist3 A i j β = A i j := by rfl

theorem coreUnfold1_twist2_apply (A : Matrix (Fin m) (Fin k) R) (i : Fin m)
    (p : Fin k × Fin 1) : coreUnfold1 (twist2 A) i p = A i p.1 := by rfl
theorem coreUnfold2_twist1_apply (A : Matrix (Fin m) (Fin k) R) (p : Fin m × Fin 1)
    (j : Fin k) : coreUnfold2 (twist1 A) p j = A p.1 j := by rfl
theorem coreUnfold1_twist3_apply (A : Matrix (Fin m) (Fin k) R) (i : Fin m)
    (p : Fin 1 × Fin k) : coreUnfold1 (twist3 A) i p = A i p.2 := by rfl

end Unfoldings

/-! ### 4. Multivariate Chebyshev Interpolation -/

section Chebyshev

/-- Affine map `φ_{[a,b]}(x) = ((a - b)/2) x + (a + b)/2` mapping `[-1, 1]` onto `[a, b]`. -/
noncomputable def chebAffineMap (a b x : ℝ) : ℝ := ((a - b) / 2) * x + (a + b) / 2
theorem chebAffineMap_def (a b x : ℝ) :
    chebAffineMap a b x = ((a - b) / 2) * x + (a + b) / 2 := by rfl

/-- Inverse affine map `φ_{[a,b]}^{-1}(y) = (2y - (a + b)) / (a - b)` (totalized to `0` if
`a = b`). -/
noncomputable def chebAffineInv (a b y : ℝ) : ℝ :=
  if a = b then 0 else (2 * y - (a + b)) / (a - b)
theorem chebAffineInv_def (a b y : ℝ) :
    chebAffineInv a b y = if a = b then 0 else (2 * y - (a + b)) / (a - b) := by rfl

theorem chebAffineMap_eq_boxFromRef_neg (a b x : ℝ) :
    chebAffineMap a b x = NumericalAnalysis.boxFromRef a b (-x) := by
  rw [chebAffineMap_def, NumericalAnalysis.boxFromRef_def]; ring

theorem chebAffineInv_eq_neg_boxToRef (a b y : ℝ) :
    chebAffineInv a b y = -NumericalAnalysis.boxToRef a b y := by
  rw [chebAffineInv_def, NumericalAnalysis.boxToRef_def]
  split_ifs with h
  · simp
  · have h1 : a - b ≠ 0 := sub_ne_zero.mpr h
    have h2 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp; ring

theorem chebAffineMap_chebAffineInv {a b y : ℝ} (hy : y ∈ Set.Icc a b) :
    chebAffineMap a b (chebAffineInv a b y) = y := by
  rw [chebAffineMap_eq_boxFromRef_neg, chebAffineInv_eq_neg_boxToRef, neg_neg]
  exact NumericalAnalysis.boxFromRef_boxToRef hy

theorem chebAffineInv_chebAffineMap {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    chebAffineInv a b (chebAffineMap a b x) = x := by
  rw [chebAffineInv_eq_neg_boxToRef, chebAffineMap_eq_boxFromRef_neg,
    NumericalAnalysis.boxToRef_boxFromRef hab, neg_neg]

theorem chebAffineMap_mem_Icc {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    chebAffineMap a b x ∈ Set.Icc a b := by
  rw [chebAffineMap_eq_boxFromRef_neg]
  exact NumericalAnalysis.boxFromRef_mem_Icc hab ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem chebAffineInv_mem_Icc {a b y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    chebAffineInv a b y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [chebAffineInv_eq_neg_boxToRef]
  have h := NumericalAnalysis.boxToRef_mem_Icc hab hy
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The `i`-th Chebyshev node of the first kind in `[-1, 1]` for `n ≥ 1` nodes. -/
noncomputable def chebNode (n : ℕ) (hn : 1 ≤ n) (i : Fin n) : ℝ :=
  NumericalAnalysis.chebyshevZeroNodeFin n hn i
theorem chebNode_def (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    chebNode n hn i = NumericalAnalysis.chebyshevZeroNodeFin n hn i := by rfl
theorem chebNode_mem_Icc (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    chebNode n hn i ∈ Set.Icc (-1 : ℝ) 1 := NumericalAnalysis.chebyshevZeroNodeFin_mem_Icc n hn i

/-- The `i`-th Chebyshev node mapped onto `[a, b]` via `chebAffineMap`. -/
noncomputable def mappedChebNode (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (i : Fin n) : ℝ :=
  chebAffineMap a b (chebNode n hn i)
theorem mappedChebNode_def (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    mappedChebNode a b n hn i = chebAffineMap a b (chebNode n hn i) := by rfl
theorem mappedChebNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    mappedChebNode a b n hn i ∈ Set.Icc a b :=
  chebAffineMap_mem_Icc hab (chebNode_mem_Icc n hn i)

/-- The `i`-th Chebyshev interpolation basis polynomial `φ^{[a,b]}(η_i, x)` on `[a, b]`. -/
noncomputable def chebBasisPoly (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (x : ℝ) : ℝ :=
  (1 / (n : ℝ)) + (2 / (n : ℝ)) * ∑ k ∈ Finset.Ico 1 n,
    (Polynomial.Chebyshev.T ℝ k).eval (chebNode n hn i) *
      (Polynomial.Chebyshev.T ℝ k).eval (chebAffineInv a b x)

theorem chebBasisPoly_def (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (x : ℝ) :
    chebBasisPoly a b n hn i x = (1 / (n : ℝ)) + (2 / (n : ℝ)) * ∑ k ∈ Finset.Ico 1 n,
      (Polynomial.Chebyshev.T ℝ k).eval (chebNode n hn i) *
        (Polynomial.Chebyshev.T ℝ k).eval (chebAffineInv a b x) := by rfl

/-- Univariate degree-`(n - 1)` Chebyshev interpolant on `[a, b]`. -/
noncomputable def chebInterp1D (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, g (mappedChebNode a b n hn i) * chebBasisPoly a b n hn i x
theorem chebInterp1D_def (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (g : ℝ → ℝ) (x : ℝ) :
    chebInterp1D a b n hn g x =
      ∑ i : Fin n, g (mappedChebNode a b n hn i) * chebBasisPoly a b n hn i x := by rfl

/-- The Lebesgue constant `λ_{n - 1}` for the `n` Chebyshev nodes of the first kind on `[-1, 1]`.
-/
noncomputable def lebesgueConst (n : ℕ) (_hn : 1 ≤ n) : ℝ :=
  Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (n - 1))
theorem lebesgueConst_def (n : ℕ) (hn : 1 ≤ n) :
    lebesgueConst n hn =
      Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (n - 1)) := by rfl

/-- Multivariate Chebyshev grid point on an axis box `Ξ`. -/
noncomputable def multiChebNode {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (n : ℕ) (hn : 1 ≤ n)
    (α : Fin D → Fin n) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j ↦ mappedChebNode (Ξ.lower j) (Ξ.upper j) n hn (α j)
theorem multiChebNode_def {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (n : ℕ) (hn : 1 ≤ n)
    (α : Fin D → Fin n) : multiChebNode Ξ n hn α =
      WithLp.toLp 2 fun j ↦ mappedChebNode (Ξ.lower j) (Ξ.upper j) n hn (α j) := by rfl
@[simp] theorem multiChebNode_apply {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (n : ℕ) (hn : 1 ≤ n)
    (α : Fin D → Fin n) (j : Fin D) :
    multiChebNode Ξ n hn α j = mappedChebNode (Ξ.lower j) (Ξ.upper j) n hn (α j) := by rfl
theorem multiChebNode_mem_toSet {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (n : ℕ) (hn : 1 ≤ n)
    (α : Fin D → Fin n) : multiChebNode Ξ n hn α ∈ Ξ.toSet := by
  rw [NumericalAnalysis.AxisBox.mem_toSet_iff]
  intro j; simpa using mappedChebNode_mem_Icc (Ξ.lower_le j) n hn (α j)

/-- Coefficient tensor `M` holding evaluations of `f` on the multivariate Chebyshev grid of `Ξ`. -/
noncomputable def coeffTensor {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (n : ℕ) (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (α : Fin D → Fin n) : ℝ := f (multiChebNode Ξ n hn α)
theorem coeffTensor_def {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (n : ℕ) (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (α : Fin D → Fin n) :
    coeffTensor Ξ n hn f α = f (multiChebNode Ξ n hn α) := by rfl

/-- Multivariate tensor-product Chebyshev interpolant of `f` on an axis box `Ξ`. -/
noncomputable def chebInterpMulti {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (n : ℕ) (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (ξ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ α : Fin D → Fin n, coeffTensor Ξ n hn f α *
    ∏ j : Fin D, chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn (α j) (ξ j)
theorem chebInterpMulti_def {D : ℕ} (Ξ : NumericalAnalysis.AxisBox D) (n : ℕ) (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (ξ : EuclideanSpace ℝ (Fin D)) :
    chebInterpMulti Ξ n hn f ξ = ∑ α : Fin D → Fin n, coeffTensor Ξ n hn f α *
      ∏ j : Fin D, chebBasisPoly (Ξ.lower j) (Ξ.upper j) n hn (α j) (ξ j) := by rfl

/-- Vectorized Chebyshev basis polynomials `q(x) = [φ^{[a,b]}(η_1, x), ..., φ^{[a,b]}(η_n, x)]`.
-/
noncomputable def polyVec (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) : Fin n → ℝ :=
  fun i ↦ chebBasisPoly a b n hn i x
theorem polyVec_def (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    polyVec a b n hn x = fun i ↦ chebBasisPoly a b n hn i x := by rfl
@[simp] theorem polyVec_apply (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (i : Fin n) :
    polyVec a b n hn x i = chebBasisPoly a b n hn i x := by rfl

/-- Coordinate factor matrix `U_i` (or `V_i`) evaluating the `n` Chebyshev basis polynomials along
coordinate `i` at each point of `pts`. -/
noncomputable def factorMatrix {d N : ℕ} (B : NumericalAnalysis.AxisBox d) (n : ℕ) (hn : 1 ≤ n)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin d) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun a k ↦ chebBasisPoly (B.lower i) (B.upper i) n hn k (pts a i)
theorem factorMatrix_def {d N : ℕ} (B : NumericalAnalysis.AxisBox d) (n : ℕ) (hn : 1 ≤ n)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin d) : factorMatrix B n hn pts i =
      Matrix.of fun a k ↦ chebBasisPoly (B.lower i) (B.upper i) n hn k (pts a i) := by rfl
@[simp] theorem factorMatrix_apply {d N : ℕ} (B : NumericalAnalysis.AxisBox d) (n : ℕ) (hn : 1 ≤ n)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin d) (a : Fin N) (k : Fin n) :
    factorMatrix B n hn pts i a k =
      chebBasisPoly (B.lower i) (B.upper i) n hn k (pts a i) := by rfl

/-- Full source/target interpolation matrix `F_s` (or `F_t`) with entries given by coordinatewise
products of the Chebyshev basis polynomials. -/
noncomputable def sourceTargetMatrix {d N : ℕ} (B : NumericalAnalysis.AxisBox d) (n : ℕ)
    (hn : 1 ≤ n) (pts : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin d → Fin n) ℝ :=
  Matrix.of fun a α ↦ ∏ i : Fin d, factorMatrix B n hn pts i a (α i)
theorem sourceTargetMatrix_def {d N : ℕ} (B : NumericalAnalysis.AxisBox d) (n : ℕ) (hn : 1 ≤ n)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) : sourceTargetMatrix B n hn pts =
      Matrix.of fun a α ↦ ∏ i : Fin d, factorMatrix B n hn pts i a (α i) := by rfl
@[simp] theorem sourceTargetMatrix_apply {d N : ℕ} (B : NumericalAnalysis.AxisBox d) (n : ℕ)
    (hn : 1 ≤ n) (pts : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N) (α : Fin d → Fin n) :
    sourceTargetMatrix B n hn pts a α =
      ∏ i : Fin d, factorMatrix B n hn pts i a (α i) := by rfl

/-- Iterated face-splitting product `U_d ⋉ (U_{d-1} ⋉ ... ⋉ U_1)` defined recursively via
`faceSplitting`. -/
def iteratedFaceSplitting {N n : ℕ} :
    {d : ℕ} → (Fin d → Matrix (Fin N) (Fin n) ℝ) → Matrix (Fin N) (Fin d → Fin n) ℝ
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | d + 1, U =>
    (faceSplitting (U (Fin.last d))
      (iteratedFaceSplitting (fun i : Fin d ↦ U i.castSucc))).submatrix
      id (fun α ↦ (α (Fin.last d), fun i : Fin d ↦ α i.castSucc))

theorem iteratedFaceSplitting_zero {N n : ℕ} (U : Fin 0 → Matrix (Fin N) (Fin n) ℝ) :
    iteratedFaceSplitting U = Matrix.of fun _ _ ↦ 1 := by rfl
theorem iteratedFaceSplitting_succ {N n d : ℕ} (U : Fin (d + 1) → Matrix (Fin N) (Fin n) ℝ) :
    iteratedFaceSplitting U =
      (faceSplitting (U (Fin.last d))
        (iteratedFaceSplitting (fun i : Fin d ↦ U i.castSucc))).submatrix
        id (fun α ↦ (α (Fin.last d), fun i : Fin d ↦ α i.castSucc)) := by rfl
@[simp] theorem iteratedFaceSplitting_zero_apply {N n : ℕ} (U : Fin 0 → Matrix (Fin N) (Fin n) ℝ)
    (a : Fin N) (α : Fin 0 → Fin n) : iteratedFaceSplitting U a α = 1 := by rfl
@[simp] theorem iteratedFaceSplitting_succ_apply {N n d : ℕ}
    (U : Fin (d + 1) → Matrix (Fin N) (Fin n) ℝ) (a : Fin N) (α : Fin (d + 1) → Fin n) :
    iteratedFaceSplitting U a α = U (Fin.last d) a (α (Fin.last d)) *
      iteratedFaceSplitting (fun i : Fin d ↦ U i.castSucc) a (fun i ↦ α i.castSucc) := by
  simp [iteratedFaceSplitting_succ]

/-- Parameter-contracted unfolding matrix `M_F^{{d}}(θ)` obtained by contracting the middle `dθ`
modes of `M` against the Chebyshev basis vectors at `θ`. -/
noncomputable def paramTensor {d dθ n : ℕ} (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (M : (Fin (d + dθ + d) → Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ :=
  Matrix.of fun α β ↦ ∑ γ : Fin dθ → Fin n, M (joinIdx α γ β) *
    ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j)

theorem paramTensor_def {d dθ n : ℕ} (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (M : (Fin (d + dθ + d) → Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    paramTensor Bp hn M θ = Matrix.of fun α β ↦ ∑ γ : Fin dθ → Fin n, M (joinIdx α γ β) *
      ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j) := by rfl

@[simp] theorem paramTensor_apply {d dθ n : ℕ} (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (M : (Fin (d + dθ + d) → Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin dθ))
    (α β : Fin d → Fin n) : paramTensor Bp hn M θ α β =
      ∑ γ : Fin dθ → Fin n, M (joinIdx α γ β) *
        ∏ j : Fin dθ, chebBasisPoly (Bp.lower j) (Bp.upper j) n hn (γ j) (θ j) := by rfl

end Chebyshev

/-! ### 5. PTTK Offline and Online Stages -/

section PTTK
variable {d dθ Ns Nt n : ℕ} {r : Fin (d + dθ + d + 1) → ℕ}

/-- Parameter core contraction `H_j(θ_j) = G_{d+j} ×_2 q^p_j(θ_j)` for parameter mode `j`. -/
noncomputable def onlineCoreSlice (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (j : Fin dθ) :
    Matrix (Fin (r ⟨d + j.1, by omega⟩)) (Fin (r ⟨d + j.1 + 1, by omega⟩)) ℝ :=
  Matrix.of fun α β ↦ ∑ s : Fin n,
    T.cores ⟨d + j.1, by omega⟩ α s β * chebBasisPoly (Bp.lower j) (Bp.upper j) n hn s (θ j)

theorem onlineCoreSlice_def (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (j : Fin dθ) :
    onlineCoreSlice Bp hn T θ j = Matrix.of fun α β ↦ ∑ s : Fin n,
      T.cores ⟨d + j.1, by omega⟩ α s β *
        chebBasisPoly (Bp.lower j) (Bp.upper j) n hn s (θ j) := by rfl

@[simp] theorem onlineCoreSlice_apply (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (j : Fin dθ)
    (α : Fin (r ⟨d + j.1, by omega⟩)) (β : Fin (r ⟨d + j.1 + 1, by omega⟩)) :
    onlineCoreSlice Bp hn T θ j α β = ∑ s : Fin n,
      T.cores ⟨d + j.1, by omega⟩ α s β *
        chebBasisPoly (Bp.lower j) (Bp.upper j) n hn s (θ j) := by rfl

/-- Prefix product `H_1(θ_1) ⋯ H_k(θ_k)` of the first `k ≤ dθ` parameter core contractions. -/
noncomputable def onlineCoreStep (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    (k : ℕ) → (hk : k ≤ dθ) → Matrix (Fin (r ⟨d, by omega⟩)) (Fin (r ⟨d + k, by omega⟩)) ℝ
  | 0, _ => 1
  | k + 1, hk =>
    onlineCoreStep Bp hn T θ k (Nat.le_of_succ_le hk) * onlineCoreSlice Bp hn T θ ⟨k, hk⟩

theorem onlineCoreStep_zero (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) : onlineCoreStep Bp hn T θ 0 (Nat.zero_le dθ) = 1 := by rfl

theorem onlineCoreStep_succ (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (k : ℕ) (hk : k + 1 ≤ dθ) :
    onlineCoreStep Bp hn T θ (k + 1) hk =
      onlineCoreStep Bp hn T θ k (Nat.le_of_succ_le hk) *
        onlineCoreSlice Bp hn T θ ⟨k, hk⟩ := by rfl

/-- Online core matrix `H(θ) = H_1(θ_1) ⋯ H_{dθ}(θ_{dθ})`. -/
noncomputable def onlineCoreMatrix (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    Matrix (Fin (r ⟨d, by omega⟩)) (Fin (r ⟨d + dθ, by omega⟩)) ℝ :=
  onlineCoreStep Bp hn T θ dθ le_rfl

theorem onlineCoreMatrix_def (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    onlineCoreMatrix Bp hn T θ = onlineCoreStep Bp hn T θ dθ le_rfl := by rfl

/-- Recursive construction of the offline source factor `S_k` via `S_{k+1} = (U_k ⋉ S_k) G_k^{{2}}`.
-/
def pttkSourceStep (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    (k : ℕ) → (hk : k ≤ d) → Matrix (Fin Ns) (Fin (r ⟨k, by omega⟩)) ℝ
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | k + 1, hk =>
    faceSplitting (U ⟨k, hk⟩) (pttkSourceStep U T k (Nat.le_of_succ_le hk)) *
      coreUnfold2 (fun α s β ↦ T.cores ⟨k, by omega⟩ α s β)

theorem pttkSourceStep_zero (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    pttkSourceStep U T 0 (Nat.zero_le d) = Matrix.of fun _ _ ↦ 1 := by rfl

theorem pttkSourceStep_succ (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k + 1 ≤ d) :
    pttkSourceStep U T (k + 1) hk =
      faceSplitting (U ⟨k, hk⟩) (pttkSourceStep U T k (Nat.le_of_succ_le hk)) *
        coreUnfold2 (fun α s β ↦ T.cores ⟨k, by omega⟩ α s β) := by rfl

@[simp] theorem pttkSourceStep_zero_apply (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (a : Fin Ns) (α : Fin (r ⟨0, by omega⟩)) :
    pttkSourceStep U T 0 (Nat.zero_le d) a α = 1 := by rfl

/-- Offline source factor matrix `S ∈ ℝ^{N_s × r_d}` produced by the PTTK offline stage. -/
def pttkSourceFactor (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    Matrix (Fin Ns) (Fin (r ⟨d, by omega⟩)) ℝ := pttkSourceStep U T d le_rfl

theorem pttkSourceFactor_def (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    pttkSourceFactor U T = pttkSourceStep U T d le_rfl := by rfl

/-- Recursive right-to-left construction of the transposed offline target factor via
`T_{k+1} = G_{D - k - 1}^{{1}} (T_k ⋊ V_{d - k - 1}ᵀ)`. -/
def pttkTargetStep (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    (k : ℕ) → (hk : k ≤ d) → Matrix (Fin (r ⟨d + dθ + (d - k), by omega⟩)) (Fin Nt) ℝ
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | k + 1, hk =>
    let p : Fin (d + dθ + d) := ⟨d + dθ + (d - (k + 1)), by omega⟩
    let prev := (pttkTargetStep V T k (Nat.le_of_succ_le hk)).submatrix
      (Fin.cast (congrArg r (Fin.ext (by dsimp; omega)))) id
    coreUnfold1 (T.cores p) * prev.khatriRao (V ⟨d - (k + 1), by omega⟩)ᵀ

theorem pttkTargetStep_zero (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    pttkTargetStep V T 0 (Nat.zero_le d) = Matrix.of fun _ _ ↦ 1 := by rfl

theorem pttkTargetStep_succ (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) (k : ℕ) (hk : k + 1 ≤ d) :
    pttkTargetStep V T (k + 1) hk =
      coreUnfold1 (T.cores (⟨d + dθ + (d - (k + 1)), by omega⟩ : Fin (d + dθ + d))) *
        ((pttkTargetStep V T k (Nat.le_of_succ_le hk)).submatrix
          (Fin.cast (congrArg r (Fin.ext (by dsimp; omega)))) id).khatriRao
            (V ⟨d - (k + 1), by omega⟩)ᵀ := by rfl

@[simp] theorem pttkTargetStep_zero_apply (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (β : Fin (r ⟨d + dθ + (d - 0), by omega⟩)) (b : Fin Nt) :
    pttkTargetStep V T 0 (Nat.zero_le d) β b = 1 := by rfl

/-- Offline target factor matrix `T_mat ∈ ℝ^{N_t × r_{d + dθ}}` produced by transposing the
right-to-left PTTK contraction. -/
def pttkTargetFactor (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    Matrix (Fin Nt) (Fin (r ⟨d + dθ, by omega⟩)) ℝ :=
  ((pttkTargetStep V T d le_rfl).submatrix
    (Fin.cast (congrArg r (Fin.ext (by dsimp; omega)))) id)ᵀ

theorem pttkTargetFactor_def (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ) :
    pttkTargetFactor V T = ((pttkTargetStep V T d le_rfl).submatrix
      (Fin.cast (congrArg r (Fin.ext (by dsimp; omega)))) id)ᵀ := by rfl

/-- The PTTK low-rank kernel matrix approximation `K̂(θ) = S H(θ) T_matᵀ`. -/
noncomputable def pttkApprox (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ) (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) : Matrix (Fin Ns) (Fin Nt) ℝ :=
  pttkSourceFactor U T * onlineCoreMatrix Bp hn T θ * (pttkTargetFactor V T)ᵀ

theorem pttkApprox_def (Bp : NumericalAnalysis.AxisBox dθ) (hn : 1 ≤ n)
    (U : Fin d → Matrix (Fin Ns) (Fin n) ℝ) (V : Fin d → Matrix (Fin Nt) (Fin n) ℝ)
    (T : TensorTrain.TTDecomposition (d + dθ + d) (fun _ ↦ n) r ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    pttkApprox Bp hn U V T θ =
      pttkSourceFactor U T * onlineCoreMatrix Bp hn T θ * (pttkTargetFactor V T)ᵀ := by rfl

/-- Storage cost (number of floating-point entries) of the offline PTTK representation
`{S, T_mat, G_{d+1}, ..., G_{d+dθ}}`. -/
def pttkStorageCost (Ns Nt n d dθ : ℕ) (r : Fin (d + dθ + d + 1) → ℕ) : ℕ :=
  Ns * r ⟨d, by omega⟩ + Nt * r ⟨d + dθ, by omega⟩ +
    ∑ j : Fin dθ, n * r ⟨d + j.1, by omega⟩ * r ⟨d + j.1 + 1, by omega⟩

theorem pttkStorageCost_def (Ns Nt n d dθ : ℕ) (r : Fin (d + dθ + d + 1) → ℕ) :
    pttkStorageCost Ns Nt n d dθ r = Ns * r ⟨d, by omega⟩ + Nt * r ⟨d + dθ, by omega⟩ +
      ∑ j : Fin dθ, n * r ⟨d + j.1, by omega⟩ * r ⟨d + j.1 + 1, by omega⟩ := by rfl

end PTTK

end Papers.arxiv_2406_06344
