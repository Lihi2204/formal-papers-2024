module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyes Aberaouze, Mohamed Boucetta,
   "Left-invariant Codazzi tensors and harmonic curvature on Lie groups endowed with a left
   invariant Lorentzian metric", arXiv:2402.16381, https://arxiv.org/abs/2402.16381. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Normal Form Definitions and Block Matrix Equivalences

Definitions of the four Lorentzian normal forms (`{diag}`, `{n-2, z\bar{z}}`, `{n, a2}`,
`{n, a3}`), block matrix forms, and basis-matrix equivalences.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16381

open Module


variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Type `{diag}` normal form for `f` with respect to `g`: there is a basis `B` of eigenvectors
of `f` that is `g`-orthonormal except for the last basis vector, which has `g`-square `-1`. -/
def IsDiagNormalForm (g : LinearMap.BilinForm ℝ V) (f : V →ₗ[ℝ] V) : Prop :=
  ∃ (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (α : Fin (Module.finrank ℝ V) → ℝ),
    (∀ i, f (B i) = α i • B i) ∧
    (∀ i j, g (B i) (B j) =
      if i = j then (if i.val + 1 = Module.finrank ℝ V then -1 else 1) else 0)

/-- Type `{n-2, z\bar{z}}` normal form for `f` with respect to `g`: `V` splits orthogonally into
an `(n - 2)`-dimensional `g`-orthonormal family of eigenvectors `u` of `f` and a Witt plane
spanned by null vectors `e, eb` with `g e eb = 1`, `f e = a • e - b • eb`, and
`f eb = b • e + a • eb` (`b ≠ 0`). -/
def IsZZNormalForm (g : LinearMap.BilinForm ℝ V) (f : V →ₗ[ℝ] V) : Prop :=
  2 ≤ Module.finrank ℝ V ∧
    ∃ (u : Fin (Module.finrank ℝ V - 2) → V) (e eb : V)
      (α : Fin (Module.finrank ℝ V - 2) → ℝ) (a b : ℝ),
      b ≠ 0 ∧ LinearIndependent ℝ (Sum.elim u ![e, eb]) ∧
      Submodule.span ℝ (Set.range (Sum.elim u ![e, eb])) = ⊤ ∧
      (∀ i j, g (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i, g (u i) e = 0 ∧ g (u i) eb = 0) ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧
      (∀ i, f (u i) = α i • u i) ∧ f e = a • e - b • eb ∧ f eb = b • e + a • eb

/-- Type `{n, a2}` normal form for `f` with respect to `g`: `V` splits orthogonally into an
`(n - 2)`-dimensional `g`-orthonormal family of eigenvectors `u` of `f` and a Witt plane spanned
by null vectors `e, eb` with `g e eb = 1`, `f e = a • e`, and `f eb = ε • e + a • eb` where
`ε = 1 ∨ ε = -1`. -/
def IsA2NormalForm (g : LinearMap.BilinForm ℝ V) (f : V →ₗ[ℝ] V) : Prop :=
  2 ≤ Module.finrank ℝ V ∧
    ∃ (u : Fin (Module.finrank ℝ V - 2) → V) (e eb : V)
      (α : Fin (Module.finrank ℝ V - 2) → ℝ) (a ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ LinearIndependent ℝ (Sum.elim u ![e, eb]) ∧
      Submodule.span ℝ (Set.range (Sum.elim u ![e, eb])) = ⊤ ∧
      (∀ i j, g (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i, g (u i) e = 0 ∧ g (u i) eb = 0) ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧
      (∀ i, f (u i) = α i • u i) ∧ f e = a • e ∧ f eb = ε • e + a • eb

/-- Type `{n, a3}` normal form for `f` with respect to `g`: `V` splits orthogonally into an
`(n - 3)`-dimensional `g`-orthonormal family of eigenvectors `u` of `f` and a `3`-dimensional
subspace spanned by `(e, f₀, eb)` with `g e eb = 1`, `g f₀ f₀ = 1` (all other pairings zero),
`f e = a • e`, `f f₀ = e + a • f₀`, and `f eb = f₀ + a • eb`. -/
def IsA3NormalForm (g : LinearMap.BilinForm ℝ V) (f : V →ₗ[ℝ] V) : Prop :=
  3 ≤ Module.finrank ℝ V ∧
    ∃ (u : Fin (Module.finrank ℝ V - 3) → V) (e f₀ eb : V)
      (α : Fin (Module.finrank ℝ V - 3) → ℝ) (a : ℝ),
      LinearIndependent ℝ (Sum.elim u ![e, f₀, eb]) ∧
      Submodule.span ℝ (Set.range (Sum.elim u ![e, f₀, eb])) = ⊤ ∧
      (∀ i j, g (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i, g (u i) e = 0 ∧ g (u i) f₀ = 0 ∧ g (u i) eb = 0) ∧
      g e e = 0 ∧ g eb eb = 0 ∧ g e f₀ = 0 ∧ g eb f₀ = 0 ∧ g e eb = 1 ∧ g f₀ f₀ = 1 ∧
      (∀ i, f (u i) = α i • u i) ∧
      f e = a • e ∧ f f₀ = e + a • f₀ ∧ f eb = f₀ + a • eb

section MatrixNormalForms

/-- Canonical equivalence `(Fin (n - k) ⊕ Fin k) ≃ Fin n` for `k ≤ n`. -/
def finSumEquiv {n k : ℕ} (hk : k ≤ n) : Fin (n - k) ⊕ Fin k ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hk))

/-- Diagonal Lorentzian metric matrix `diag(1, ..., 1, -1)` in dimension `n`. -/
def lorentzDiagMetricMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if i.val + 1 = n then -1 else 1

theorem lorentzDiagMetricMatrix_def (n : ℕ) :
    lorentzDiagMetricMatrix n = Matrix.diagonal fun i => if i.val + 1 = n then -1 else 1 := rfl

/-- Block Lorentzian metric matrix `I_{n-2} ⊕ !![0, 1; 1, 0]` for `2 ≤ n`. -/
def lorentzNull2MetricMatrix {n : ℕ} (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
    (Matrix.fromBlocks (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) 0 0
      (Matrix.of ![![0, 1], ![1, 0]]))

theorem lorentzNull2MetricMatrix_def {n : ℕ} (hn : 2 ≤ n) :
    lorentzNull2MetricMatrix hn =
      Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
        (Matrix.fromBlocks (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) 0 0
          (Matrix.of ![![0, 1], ![1, 0]])) := rfl

theorem lorentzNull2MetricMatrix_apply {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 2) ⊕ Fin 2) :
    lorentzNull2MetricMatrix hn (finSumEquiv hn i) (finSumEquiv hn j) =
      Matrix.fromBlocks (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) 0 0
        (Matrix.of ![![0, 1], ![1, 0]]) i j := by
  simp [lorentzNull2MetricMatrix]

/-- Block Lorentzian metric matrix `I_{n-3} ⊕ !![0, 0, 1; 0, 1, 0; 1, 0, 0]` for `3 ≤ n`. -/
def lorentzNull3MetricMatrix {n : ℕ} (hn : 3 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
    (Matrix.fromBlocks (1 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) 0 0
      (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]))

theorem lorentzNull3MetricMatrix_def {n : ℕ} (hn : 3 ≤ n) :
    lorentzNull3MetricMatrix hn =
      Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
        (Matrix.fromBlocks (1 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) 0 0
          (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]])) := rfl

theorem lorentzNull3MetricMatrix_apply {n : ℕ} (hn : 3 ≤ n) (i j : Fin (n - 3) ⊕ Fin 3) :
    lorentzNull3MetricMatrix hn (finSumEquiv hn i) (finSumEquiv hn j) =
      Matrix.fromBlocks (1 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) 0 0
        (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]) i j := by
  simp [lorentzNull3MetricMatrix]

/-- Block operator matrix `diag(α₁, ..., α_{n-2}) ⊕ !![a, b; -b, a]` for type `{n-2, z\bar{z}}`. -/
def zzOperatorMatrix {n : ℕ} (hn : 2 ≤ n) (α : Fin (n - 2) → ℝ) (a b : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
    (Matrix.fromBlocks (Matrix.diagonal α) 0 0 (Matrix.of ![![a, b], ![-b, a]]))

theorem zzOperatorMatrix_def {n : ℕ} (hn : 2 ≤ n) (α : Fin (n - 2) → ℝ) (a b : ℝ) :
    zzOperatorMatrix hn α a b =
      Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
        (Matrix.fromBlocks (Matrix.diagonal α) 0 0 (Matrix.of ![![a, b], ![-b, a]])) := rfl

theorem zzOperatorMatrix_apply {n : ℕ} (hn : 2 ≤ n) (α : Fin (n - 2) → ℝ) (a b : ℝ)
    (i j : Fin (n - 2) ⊕ Fin 2) :
    zzOperatorMatrix hn α a b (finSumEquiv hn i) (finSumEquiv hn j) =
      Matrix.fromBlocks (Matrix.diagonal α) 0 0 (Matrix.of ![![a, b], ![-b, a]]) i j := by
  simp [zzOperatorMatrix]

/-- Block operator matrix `diag(α₁, ..., α_{n-2}) ⊕ !![a, ε; 0, a]` for type `{n, a2}`. -/
def a2OperatorMatrix {n : ℕ} (hn : 2 ≤ n) (α : Fin (n - 2) → ℝ) (a ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
    (Matrix.fromBlocks (Matrix.diagonal α) 0 0 (Matrix.of ![![a, ε], ![0, a]]))

theorem a2OperatorMatrix_def {n : ℕ} (hn : 2 ≤ n) (α : Fin (n - 2) → ℝ) (a ε : ℝ) :
    a2OperatorMatrix hn α a ε =
      Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
        (Matrix.fromBlocks (Matrix.diagonal α) 0 0 (Matrix.of ![![a, ε], ![0, a]])) := rfl

theorem a2OperatorMatrix_apply {n : ℕ} (hn : 2 ≤ n) (α : Fin (n - 2) → ℝ) (a ε : ℝ)
    (i j : Fin (n - 2) ⊕ Fin 2) :
    a2OperatorMatrix hn α a ε (finSumEquiv hn i) (finSumEquiv hn j) =
      Matrix.fromBlocks (Matrix.diagonal α) 0 0 (Matrix.of ![![a, ε], ![0, a]]) i j := by
  simp [a2OperatorMatrix]

/-- Block operator matrix `diag(α₁, ..., α_{n-3}) ⊕ !![a, 1, 0; 0, a, 1; 0, 0, a]` for type
`{n, a3}`. -/
def a3OperatorMatrix {n : ℕ} (hn : 3 ≤ n) (α : Fin (n - 3) → ℝ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
    (Matrix.fromBlocks (Matrix.diagonal α) 0 0
      (Matrix.of ![![a, 1, 0], ![0, a, 1], ![0, 0, a]]))

theorem a3OperatorMatrix_def {n : ℕ} (hn : 3 ≤ n) (α : Fin (n - 3) → ℝ) (a : ℝ) :
    a3OperatorMatrix hn α a =
      Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
        (Matrix.fromBlocks (Matrix.diagonal α) 0 0
          (Matrix.of ![![a, 1, 0], ![0, a, 1], ![0, 0, a]])) := rfl

theorem a3OperatorMatrix_apply {n : ℕ} (hn : 3 ≤ n) (α : Fin (n - 3) → ℝ) (a : ℝ)
    (i j : Fin (n - 3) ⊕ Fin 3) :
    a3OperatorMatrix hn α a (finSumEquiv hn i) (finSumEquiv hn j) =
      Matrix.fromBlocks (Matrix.diagonal α) 0 0
        (Matrix.of ![![a, 1, 0], ![0, a, 1], ![0, 0, a]]) i j := by
  simp [a3OperatorMatrix]

/-- Equivalence between `IsDiagNormalForm` and diagonal matrix representations of `f` and `g`. -/
theorem isDiagNormalForm_iff_exists_basis_toMatrix (g : LinearMap.BilinForm ℝ V)
    (f : V →ₗ[ℝ] V) :
    IsDiagNormalForm g f ↔
      ∃ (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V) → ℝ),
        LinearMap.toMatrix B B f = Matrix.diagonal α ∧
        LinearMap.toMatrix₂ B B g = lorentzDiagMetricMatrix (Module.finrank ℝ V) := by
  constructor
  · rintro ⟨B, α, hfB, hgB⟩; refine ⟨B, α, ?_, ?_⟩
    · ext i j
      rw [LinearMap.toMatrix_apply, hfB j, map_smul, Finsupp.smul_apply, B.repr_self,
        Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, Ne.symm hij]
    · ext i j
      rw [LinearMap.toMatrix₂_apply, hgB i j, lorentzDiagMetricMatrix, Matrix.diagonal_apply]
  · rintro ⟨B, α, hfM, hgM⟩; refine ⟨B, α, fun i => ?_, fun i j => ?_⟩
    · apply B.repr.injective; ext k
      have h := congrFun (congrFun hfM k) i
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply] at h
      rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_apply, smul_eq_mul, h]
      rcases eq_or_ne k i with rfl | hki
      · simp
      · simp [hki, Ne.symm hki]
    · simpa [LinearMap.toMatrix₂_apply, lorentzDiagMetricMatrix, Matrix.diagonal_apply] using
        congrFun (congrFun hgM i) j

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → (α →₀ M)) (x : α) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem basis_block_iff {k : ℕ} (hk : k ≤ Module.finrank ℝ V)
    (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm) (f : V →ₗ[ℝ] V)
    (M : Matrix (Fin k) (Fin k) ℝ) (G : Matrix (Fin k) (Fin k) ℝ) :
    (∃ (u : Fin (Module.finrank ℝ V - k) → V) (w : Fin k → V)
        (α : Fin (Module.finrank ℝ V - k) → ℝ),
        LinearIndependent ℝ (Sum.elim u w) ∧ Submodule.span ℝ (Set.range (Sum.elim u w)) = ⊤ ∧
        (∀ i j, g (u i) (u j) = if i = j then 1 else 0) ∧ (∀ i j, g (u i) (w j) = 0) ∧
        (∀ i j, g (w i) (w j) = G i j) ∧
        (∀ i, f (u i) = α i • u i) ∧ (∀ j, f (w j) = ∑ i, M i j • w i)) ↔
      ∃ (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V - k) → ℝ),
        LinearMap.toMatrix B B f = Matrix.reindex (finSumEquiv hk) (finSumEquiv hk)
          (Matrix.fromBlocks (Matrix.diagonal α) 0 0 M) ∧
        LinearMap.toMatrix₂ B B g = Matrix.reindex (finSumEquiv hk) (finSumEquiv hk)
          (Matrix.fromBlocks 1 0 0 G) := by
  let e := finSumEquiv hk
  constructor
  · rintro ⟨u, w, α, hli, hsp, huu, huw, hww, hfu, hfw⟩
    obtain ⟨B₀, hB0⟩ : ∃ B₀ : Module.Basis (Fin (Module.finrank ℝ V - k) ⊕ Fin k) ℝ V,
        ∀ x, B₀ x = Sum.elim u w x := ⟨Basis.mk hli hsp.ge, Basis.mk_apply _ _⟩
    have hB0L (j) : B₀ (Sum.inl j) = u j := hB0 (Sum.inl j)
    have hB0R (i) : B₀ (Sum.inr i) = w i := hB0 (Sum.inr i)
    have hL (j) : B₀.repr (f (B₀ (Sum.inl j))) = Finsupp.single (Sum.inl j) (α j) := by
      rw [hB0L j, hfu j, map_smul, ← hB0L j, B₀.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    have hR (j) :
        B₀.repr (f (B₀ (Sum.inr j))) = ∑ i, M i j • Finsupp.single (Sum.inr i) (1 : ℝ) := by
      rw [hB0R j, hfw j, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [map_smul, ← hB0R i, B₀.repr_self]
    refine ⟨B₀.reindex e, α, ?_, ?_⟩
    · ext p' q'; obtain ⟨p, rfl⟩ := e.surjective p'; obtain ⟨q, rfl⟩ := e.surjective q'
      simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply]
      rcases p with i | i <;> rcases q with j | j
      · rw [hL]; simp only [Finsupp.single_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, Ne.symm hij]
      · rw [hR]; simp
      · rw [hL]; simp
      · rw [hR]; simp [Finsupp.single_apply, Finset.sum_ite_eq']
    · ext p' q'; obtain ⟨p, rfl⟩ := e.surjective p'; obtain ⟨q, rfl⟩ := e.surjective q'
      simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        LinearMap.toMatrix₂_apply, Basis.reindex_apply, hB0]
      rcases p with i | i <;> rcases q with j | j
      · simpa [Matrix.one_apply] using huu i j
      · exact huw i j
      · exact (hgSymm.eq (w i) (u j)).trans (huw j i)
      · exact hww i j
  · rintro ⟨B, α, hfM, hgM⟩; let B₀ := B.reindex e.symm
    have hf_entry (p q) :
        B.repr (f (B (e q))) (e p) = Matrix.fromBlocks (Matrix.diagonal α) 0 0 M p q := by
      simpa only [e, LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply] using congrFun (congrFun hfM (e p)) (e q)
    have hg_entry (p q) :
        g (B (e p)) (B (e q)) = Matrix.fromBlocks (1 : Matrix _ _ ℝ) 0 0 G p q := by
      simpa only [e, LinearMap.toMatrix₂_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply] using congrFun (congrFun hgM (e p)) (e q)
    refine ⟨fun i => B (e (Sum.inl i)), fun j => B (e (Sum.inr j)), α, ?_, ?_,
      fun i j => by simpa [Matrix.one_apply] using hg_entry (Sum.inl i) (Sum.inl j),
      fun i j => by simpa using hg_entry (Sum.inl i) (Sum.inr j),
      fun i j => by simpa using hg_entry (Sum.inr i) (Sum.inr j), fun j => ?_, fun j => ?_⟩
    · convert B₀.linearIndependent; ext x; rcases x with i | j <;> simp [B₀]
    · convert B₀.span_eq; ext x; rcases x with i | j <;> simp [B₀]
    · apply B.repr.injective; ext p'; obtain ⟨p, rfl⟩ := e.surjective p'
      rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_apply, smul_eq_mul,
        hf_entry p (Sum.inl j)]
      rcases p with i | i
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, EmbeddingLike.apply_eq_iff_eq,
          Sum.inl.injEq]
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, Ne.symm hij]
      · simp
    · apply B.repr.injective; ext p'; obtain ⟨p, rfl⟩ := e.surjective p'
      rw [map_sum, finsupp_sum_apply, hf_entry p (Sum.inr j)]
      rcases p with i | i
      · simp [B.repr_self]
      · simp [B.repr_self, Finsupp.single_apply, Finset.sum_ite_eq']

private theorem null2_block_iff (g : LinearMap.BilinForm ℝ V) (hgSymm : g.IsSymm)
    (f : V →ₗ[ℝ] V) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (2 ≤ Module.finrank ℝ V ∧
      ∃ (u : Fin (Module.finrank ℝ V - 2) → V) (e eb : V)
        (α : Fin (Module.finrank ℝ V - 2) → ℝ),
        LinearIndependent ℝ (Sum.elim u ![e, eb]) ∧
        Submodule.span ℝ (Set.range (Sum.elim u ![e, eb])) = ⊤ ∧
        (∀ i j, g (u i) (u j) = if i = j then 1 else 0) ∧
        (∀ i, g (u i) e = 0 ∧ g (u i) eb = 0) ∧
        g e e = 0 ∧ g eb eb = 0 ∧ g e eb = 1 ∧ (∀ i, f (u i) = α i • u i) ∧
        f e = M 0 0 • e + M 1 0 • eb ∧ f eb = M 0 1 • e + M 1 1 • eb) ↔
      ∃ (hn : 2 ≤ Module.finrank ℝ V) (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V - 2) → ℝ),
        LinearMap.toMatrix B B f = Matrix.reindex (finSumEquiv hn) (finSumEquiv hn)
          (Matrix.fromBlocks (Matrix.diagonal α) 0 0 M) ∧
        LinearMap.toMatrix₂ B B g = lorentzNull2MetricMatrix hn := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  constructor
  · rintro ⟨hn, u, e, eb, α, hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩
    obtain ⟨B, α', hfM, hgM⟩ := (basis_block_iff hn g hgSymm f M G).mp
      ⟨u, ![e, eb], α, hli, hsp, huu,
        fun i j => by fin_cases j; exacts [(hue i).1, (hue i).2],
        fun i j => by fin_cases i <;> fin_cases j <;>
          first | exact hee | exact heb | exact heeb | exact (hgSymm.eq e eb).symm.trans heeb,
        hfu, fun j => by fin_cases j <;> simp [Fin.sum_univ_two, hfe, hfeb]⟩
    exact ⟨hn, B, α', hfM, hgM⟩
  · rintro ⟨hn, B, α, hfM, hgM⟩
    obtain ⟨u, w, α', hli, hsp, huu, huw, hww, hfu, hfw⟩ :=
      (basis_block_iff hn g hgSymm f M G).mpr ⟨B, α, hfM, hgM⟩
    have hw_eq : w = ![w 0, w 1] := by ext j; fin_cases j <;> rfl
    refine ⟨hn, u, w 0, w 1, α', hw_eq ▸ hli, hw_eq ▸ hsp, huu,
      fun i => ⟨huw i 0, huw i 1⟩, hww 0 0, hww 1 1, hww 0 1, hfu,
      by simpa [Fin.sum_univ_two] using hfw 0, by simpa [Fin.sum_univ_two] using hfw 1⟩

/-- Equivalence between `IsZZNormalForm` and the `{n-2, z\bar{z}}` block-matrix form. -/
theorem isZZNormalForm_iff_exists_basis_toMatrix (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (f : V →ₗ[ℝ] V) :
    IsZZNormalForm g f ↔
      ∃ (hn : 2 ≤ Module.finrank ℝ V) (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V - 2) → ℝ) (a b : ℝ),
        b ≠ 0 ∧ LinearMap.toMatrix B B f = zzOperatorMatrix hn α a b ∧
        LinearMap.toMatrix₂ B B g = lorentzNull2MetricMatrix hn := by
  constructor
  · rintro ⟨hn, u, e, eb, α, a, b, hb, hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩
    obtain ⟨hn', B, α', hfM, hgM⟩ :=
      (null2_block_iff g hgSymm f (Matrix.of ![![a, b], ![-b, a]])).mp
        ⟨hn, u, e, eb, α, hli, hsp, huu, hue, hee, heb, heeb, hfu,
          by rw [hfe]; simp [sub_eq_add_neg], hfeb⟩
    exact ⟨hn', B, α', a, b, hb, hfM, hgM⟩
  · rintro ⟨hn, B, α, a, b, hb, hfM, hgM⟩
    obtain ⟨hn', u, e, eb, α', hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩ :=
      (null2_block_iff g hgSymm f (Matrix.of ![![a, b], ![-b, a]])).mpr ⟨hn, B, α, hfM, hgM⟩
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul,
      ← sub_eq_add_neg] at hfe hfeb
    exact ⟨hn', u, e, eb, α', a, b, hb, hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩

/-- Equivalence between `IsA2NormalForm` and the `{n, a2}` block-matrix form. -/
theorem isA2NormalForm_iff_exists_basis_toMatrix (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (f : V →ₗ[ℝ] V) :
    IsA2NormalForm g f ↔
      ∃ (hn : 2 ≤ Module.finrank ℝ V) (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V - 2) → ℝ) (a ε : ℝ),
        (ε = 1 ∨ ε = -1) ∧ LinearMap.toMatrix B B f = a2OperatorMatrix hn α a ε ∧
        LinearMap.toMatrix₂ B B g = lorentzNull2MetricMatrix hn := by
  constructor
  · rintro ⟨hn, u, e, eb, α, a, ε, hε, hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩
    obtain ⟨hn', B, α', hfM, hgM⟩ := (null2_block_iff g hgSymm f (Matrix.of ![![a, ε], ![0, a]])).mp
      ⟨hn, u, e, eb, α, hli, hsp, huu, hue, hee, heb, heeb, hfu, by simp [hfe], hfeb⟩
    exact ⟨hn', B, α', a, ε, hε, hfM, hgM⟩
  · rintro ⟨hn, B, α, a, ε, hε, hfM, hgM⟩
    obtain ⟨hn', u, e, eb, α', hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩ :=
      (null2_block_iff g hgSymm f (Matrix.of ![![a, ε], ![0, a]])).mpr ⟨hn, B, α, hfM, hgM⟩
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul,
      add_zero] at hfe hfeb
    exact ⟨hn', u, e, eb, α', a, ε, hε, hli, hsp, huu, hue, hee, heb, heeb, hfu, hfe, hfeb⟩

/-- Equivalence between `IsA3NormalForm` and the `{n, a3}` block-matrix form. -/
theorem isA3NormalForm_iff_exists_basis_toMatrix (g : LinearMap.BilinForm ℝ V)
    (hgSymm : g.IsSymm) (f : V →ₗ[ℝ] V) :
    IsA3NormalForm g f ↔
      ∃ (hn : 3 ≤ Module.finrank ℝ V) (B : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
        (α : Fin (Module.finrank ℝ V - 3) → ℝ) (a : ℝ),
        LinearMap.toMatrix B B f = a3OperatorMatrix hn α a ∧
        LinearMap.toMatrix₂ B B g = lorentzNull3MetricMatrix hn := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  let M (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![a, 1, 0], ![0, a, 1], ![0, 0, a]]
  constructor
  · rintro ⟨hn, u, e, f₀, eb, α, a, hli, hsp, huu, hue, hee, heb, hef₀, hebf₀, heeb, hf₀f₀,
      hfu, hfe, hff₀, hfeb⟩
    obtain ⟨B, α', hfM, hgM⟩ := (basis_block_iff hn g hgSymm f (M a) G).mp
      ⟨u, ![e, f₀, eb], α, hli, hsp, huu,
        fun i j => by fin_cases j; exacts [(hue i).1, (hue i).2.1, (hue i).2.2],
        fun i j => by fin_cases i <;> fin_cases j <;>
          first | exact hee | exact hef₀ | exact heeb | exact hf₀f₀ | exact hebf₀ | exact heb |
            exact (hgSymm.eq e f₀).symm.trans hef₀ | exact (hgSymm.eq eb f₀).symm.trans hebf₀ |
            exact (hgSymm.eq e eb).symm.trans heeb,
        hfu, fun j => by fin_cases j <;> simp [M, hfe, hff₀, hfeb, Fin.sum_univ_three, Fin.isValue]⟩
    exact ⟨hn, B, α', a, hfM, hgM⟩
  · rintro ⟨hn, B, α, a, hfM, hgM⟩
    obtain ⟨u, w, α', hli, hsp, huu, huw, hww, hfu, hfw⟩ :=
      (basis_block_iff hn g hgSymm f (M a) G).mpr ⟨B, α, hfM, hgM⟩
    have hw_eq : w = ![w 0, w 1, w 2] := by ext j; fin_cases j <;> rfl
    refine ⟨hn, u, w 0, w 1, w 2, α', a, hw_eq ▸ hli, hw_eq ▸ hsp, huu,
      fun i => ⟨huw i 0, huw i 1, huw i 2⟩,
      hww 0 0, hww 2 2, hww 0 1, hww 2 1, hww 0 2, hww 1 1, hfu,
      by simpa [M, Fin.sum_univ_three, Fin.isValue] using hfw 0,
      by simpa [M, Fin.sum_univ_three, Fin.isValue] using hfw 1,
      by simpa [M, Fin.sum_univ_three, Fin.isValue] using hfw 2⟩

end MatrixNormalForms


/-- On a Lorentzian space, the sign `ε ∈ {1, -1}` in `{n, a2}` cannot be flipped by rescaling
`(e, eb)` while keeping `g e eb = 1`, whereas negating `f` negates both `a` and `ε`. Thus an
`ε = -1` `{n, a2}` representation of `f` yields an `ε = +1` representation of `-f`. -/
theorem isA2NormalForm_neg_of_neg_sign {f : V →ₗ[ℝ] V}
    {n : ℕ} (u : Fin n → V) (e eb : V) (α : Fin n → ℝ) (a : ℝ)
    (hfu : ∀ i, f (u i) = α i • u i) (hfe : f e = a • e) (hfeb : f eb = (-1 : ℝ) • e + a • eb) :
    (∀ i, (-f) (u i) = (-α i) • u i) ∧ (-f) e = (-a) • e ∧ (-f) eb = e + (-a) • eb :=
  ⟨fun i => by simp [hfu i], by simp [hfe], by
    simp only [LinearMap.neg_apply, hfeb]; module⟩

end Papers.arxiv_2402_16381
