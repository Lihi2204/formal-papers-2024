module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Applications.GluedTrees

import PaperLib.Analysis.Matrix.SubmatrixNorms
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Regular and Periodic `d`-Dimensional Lattice Embeddings (`append:qwalk`)

Formalizes `d`-dimensional regular lattices `regLatticeGraph d N` and periodic torus lattices
`prdLatticeGraph d N` (`appendix.tex:877-999`), the Kronecker-sum graph Laplacian identities
(`eqn:d-regular-laplacian`, `eqn:d-periodic-laplacian`), iterated `IsEmbeddingWith` /
`twoLocalPauliCount` / `HasMaxPauliWeight` / hardware-model closure under `tensorSumQubit`, all
four schemes of `tab:reg_resource` and `tab:prd_resource` (including `m = 2` vs. `m ≥ 3` in
circulant embeddings and the `-2d I` global shift on periodic lattices), and the 1D `N = 15`,
`r = 5` IonQ two-qubit gate counts (`140` and `150`).

## Main declarations

- `Papers.arxiv_2401_08550.regLatticeGraph`, `prdLatticeGraph`,
  `graphNegLaplacian_regLattice_succ`, `graphNegLaplacian_prdLattice_succ`.
- `Papers.arxiv_2401_08550.tensorSumQubit`, `kronIsometryPow`, `kronQubitPow`,
  `tensorSumQubit_isEmbeddingWith_regLattice`, `tensorSumQubit_isEmbeddingWith_prdLattice_lap`,
  `tensorSumQubit_isEmbeddingWith_prdLattice_adj`.
- `Papers.arxiv_2401_08550.twoLocalPauliCount_tensorSumQubit`, `hasMaxPauliWeight_tensorSumQubit`,
  `isIonQModelOp_tensorSumQubit`, `isQuEraModelOp_tensorSumQubit`.
- `Papers.arxiv_2401_08550.regLattice_tab_resources`,
  `prdLattice_tab_resources`, `ionq_1d_lattice_r5_gate_counts`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`, `appendix.tex:873-999`:
- `appendix.tex:877-928` (`\label{append:reg_lattice}`, `\label{eqn:d-regular-laplacian}`,
  `\label{tab:reg_resource}`): regular lattice embeddings and resource counts.
- `appendix.tex:931-983` (`\label{eqn:d-periodic-laplacian}`, `\label{tab:prd_resource}`):
  periodic lattice embeddings, global `-2I` phase equivalence, and resource counts.
- `appendix.tex:985-999`: IonQ 1D chain (`140`) and cycle (`150`) gate counts at `N = 15, r = 5`.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ### 1. Regular and Periodic `d`-Dimensional Lattice Graphs -/

/-- Snoc equivalence splitting `Fin (d + 1) → α` into `(Fin d → α) × α`. -/
@[expose] def finFunSnocEquiv (d : ℕ) (α : Type*) : (Fin (d + 1) → α) ≃ (Fin d → α) × α where
  toFun f := (Fin.init f, f (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := funext (Fin.lastCases (by simp) (fun i ↦ by simp [Fin.init]))
  right_inv p := Prod.ext (funext fun i ↦ by simp [Fin.init]) (by simp)

/-- `d`-dimensional regular grid lattice graph on `Fin d → Fin N` (`appendix.tex:878-884`). -/
@[expose] def regLatticeGraph (d N : ℕ) : SimpleGraph (Fin d → Fin N) where
  Adj u v :=
    ∃ k : Fin d, (SimpleGraph.pathGraph N).Adj (u k) (v k) ∧ ∀ j : Fin d, j ≠ k → u j = v j
  symm := ⟨fun _ _ ⟨k, hk, h⟩ ↦ ⟨k, hk.symm, fun j hj ↦ (h j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hk, _⟩ ↦ (SimpleGraph.pathGraph N).loopless.irrefl _ hk⟩

/-- Decidable adjacency instance for `regLatticeGraph d N`. -/
scoped instance instDecidableRelRegLatticeAdj (d N : ℕ) :
    DecidableRel (regLatticeGraph d N).Adj := fun u v ↦ by
  unfold regLatticeGraph; dsimp only; infer_instance

/-- `d`-dimensional periodic torus lattice graph on `Fin d → Fin N` (`appendix.tex:932-939`). -/
@[expose] def prdLatticeGraph (d N : ℕ) : SimpleGraph (Fin d → Fin N) where
  Adj u v :=
    ∃ k : Fin d, (SimpleGraph.cycleGraph N).Adj (u k) (v k) ∧ ∀ j : Fin d, j ≠ k → u j = v j
  symm := ⟨fun _ _ ⟨k, hk, h⟩ ↦ ⟨k, hk.symm, fun j hj ↦ (h j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hk, _⟩ ↦ (SimpleGraph.cycleGraph N).loopless.irrefl _ hk⟩

/-- Decidable adjacency instance for `prdLatticeGraph d N`. -/
scoped instance instDecidableRelPrdLatticeAdj (d N : ℕ) :
    DecidableRel (prdLatticeGraph d N).Adj := fun u v ↦ by
  unfold prdLatticeGraph; dsimp only; infer_instance

private lemma lattice_snoc_adj_iff {d : ℕ} {α : Type*} (G : SimpleGraph α) (u v : Fin (d + 1) → α) :
    (∃ k : Fin (d + 1), G.Adj (u k) (v k) ∧ ∀ j : Fin (d + 1), j ≠ k → u j = v j) ↔
      ((∃ k : Fin d, G.Adj (u k.castSucc) (v k.castSucc) ∧
          ∀ j : Fin d, j ≠ k → u j.castSucc = v j.castSucc) ∧ u (Fin.last d) = v (Fin.last d)) ∨
      ((∀ j : Fin d, u j.castSucc = v j.castSucc) ∧ G.Adj (u (Fin.last d)) (v (Fin.last d))) := by
  constructor
  · rintro ⟨k, hk, heq⟩
    refine Fin.lastCases
      (fun hk' heq' ↦ Or.inr ⟨fun j ↦ heq' j.castSucc j.castSucc_lt_last.ne, hk'⟩)
      (fun k₀ hk' heq' ↦ Or.inl
        ⟨⟨k₀, hk', fun j hj ↦ heq' j.castSucc (Fin.castSucc_inj.ne.mpr hj)⟩,
          heq' (Fin.last d) k₀.castSucc_lt_last.ne'⟩) k hk heq
  · rintro (⟨⟨k, hk, heq⟩, hlast⟩ | ⟨heq, hk⟩)
    · refine ⟨k.castSucc, hk, Fin.lastCases (fun _ ↦ hlast) fun j hj ↦
        heq j (fun h ↦ hj (congrArg Fin.castSucc h))⟩
    · refine ⟨Fin.last d, hk, Fin.lastCases (fun h ↦ absurd rfl h) fun j _ ↦ heq j⟩

/-- Graph isomorphism `regLatticeGraph (d + 1) N ≃g regLatticeGraph d N □ pathGraph N`. -/
def regLatticeIsoBoxProd (d N : ℕ) :
    regLatticeGraph (d + 1) N ≃g (regLatticeGraph d N □ SimpleGraph.pathGraph N) where
  toEquiv := finFunSnocEquiv d (Fin N)
  map_rel_iff' := fun {u v} ↦ by
    rw [SimpleGraph.boxProd_adj]
    simpa [regLatticeGraph, finFunSnocEquiv, Fin.init, funext_iff, and_comm] using
      (lattice_snoc_adj_iff (SimpleGraph.pathGraph N) u v).symm

/-- Graph isomorphism `prdLatticeGraph (d + 1) N ≃g prdLatticeGraph d N □ cycleGraph N`. -/
def prdLatticeIsoBoxProd (d N : ℕ) :
    prdLatticeGraph (d + 1) N ≃g (prdLatticeGraph d N □ SimpleGraph.cycleGraph N) where
  toEquiv := finFunSnocEquiv d (Fin N)
  map_rel_iff' := fun {u v} ↦ by
    rw [SimpleGraph.boxProd_adj]
    simpa [prdLatticeGraph, finFunSnocEquiv, Fin.init, funext_iff, and_comm] using
      (lattice_snoc_adj_iff (SimpleGraph.cycleGraph N) u v).symm

/-- Inductive Kronecker-sum Laplacian identity (`eqn:d-regular-laplacian`, `appendix.tex:888`). -/
theorem graphNegLaplacian_regLattice_succ (d N : ℕ) :
    (graphNegLaplacian (regLatticeGraph (d + 1) N)).submatrix
        (finFunSnocEquiv d (Fin N)).symm (finFunSnocEquiv d (Fin N)).symm =
      graphNegLaplacian (regLatticeGraph d N) ⊗ₖ 1 +
        1 ⊗ₖ graphNegLaplacian (SimpleGraph.pathGraph N) := by
  rw [← graphNegLaplacian_boxProd]
  exact graphNegLaplacian_submatrix_iso (regLatticeIsoBoxProd d N).symm

/-- Inductive Kronecker-sum Laplacian identity (`eqn:d-periodic-laplacian`, `appendix.tex:943`). -/
theorem graphNegLaplacian_prdLattice_succ (d N : ℕ) :
    (graphNegLaplacian (prdLatticeGraph (d + 1) N)).submatrix
        (finFunSnocEquiv d (Fin N)).symm (finFunSnocEquiv d (Fin N)).symm =
      graphNegLaplacian (prdLatticeGraph d N) ⊗ₖ 1 +
        1 ⊗ₖ graphNegLaplacian (SimpleGraph.cycleGraph N) := by
  rw [← graphNegLaplacian_boxProd]
  exact graphNegLaplacian_submatrix_iso (prdLatticeIsoBoxProd d N).symm

/-- Inductive Kronecker-sum adjacency identity for `prdLatticeGraph`. -/
theorem adjMatrix_prdLattice_succ (d N : ℕ) :
    ((prdLatticeGraph (d + 1) N).adjMatrix ℂ).submatrix
        (finFunSnocEquiv d (Fin N)).symm (finFunSnocEquiv d (Fin N)).symm =
      (prdLatticeGraph d N).adjMatrix ℂ ⊗ₖ 1 + 1 ⊗ₖ (SimpleGraph.cycleGraph N).adjMatrix ℂ := by
  rw [← adjMatrix_boxProd]
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
  change (if (prdLatticeGraph (d + 1) N).Adj ((prdLatticeIsoBoxProd d N).symm (u₁, u₂))
      ((prdLatticeIsoBoxProd d N).symm (v₁, v₂)) then (1 : ℂ) else 0) =
    if (prdLatticeGraph d N □ SimpleGraph.cycleGraph N).Adj (u₁, u₂) (v₁, v₂) then 1 else 0
  simp only [(prdLatticeIsoBoxProd d N).symm.map_rel_iff]

/-- Every vertex of `prdLatticeGraph d N` (`N ≥ 3`) has degree `2 * d`. -/
theorem prdLatticeGraph_degree {d N : ℕ} (hN : 3 ≤ N) (v : Fin d → Fin N) :
    (prdLatticeGraph d N).degree v = 2 * d := by
  induction d with
  | zero =>
    have h0 : (prdLatticeGraph 0 N).neighborFinset v = ∅ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      rintro ⟨k, _⟩
      exact Fin.elim0 k
    rw [SimpleGraph.degree, h0, Finset.card_empty, mul_zero]
  | succ k ih =>
    have he := (prdLatticeIsoBoxProd k N).degree_eq v
    rw [← he, SimpleGraph.degree_boxProd]
    change (prdLatticeGraph k N).degree (Fin.init v) +
      (SimpleGraph.cycleGraph N).degree (v (Fin.last k)) = 2 * (k + 1)
    rw [ih]
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    rw [SimpleGraph.cycleGraph_degree_three_le]
    ring

/-- For `N ≥ 3`, `L_prd = A_prd - 2d I`, so adjacency and Laplacian generate equivalent dynamics up
to global phase (`appendix.tex:955, 998`). -/
theorem prdLattice_graphNegLaplacian_eq_adjMatrix_sub {d N : ℕ} (hN : 3 ≤ N) :
    graphNegLaplacian (prdLatticeGraph d N) =
      (prdLatticeGraph d N).adjMatrix ℂ - ((2 * d : ℝ) : ℂ) • 1 := by
  ext u v
  rw [graphNegLaplacian_apply, Matrix.sub_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp [prdLatticeGraph_degree hN u]
  · simp [huv]

theorem prdLattice_exp_negLaplacian_eq_phase_smul_exp_adjMatrix {d N : ℕ} (hN : 3 ≤ N) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • graphNegLaplacian (prdLatticeGraph d N)) =
      Complex.exp (Complex.I * ((2 * d : ℝ) * t : ℂ)) •
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • (prdLatticeGraph d N).adjMatrix ℂ) := by
  let z : ℂ := Complex.I * ((2 * d : ℝ) * t : ℂ)
  have harg : (-Complex.I * (t : ℂ)) • graphNegLaplacian (prdLatticeGraph d N) =
      (-Complex.I * (t : ℂ)) • (prdLatticeGraph d N).adjMatrix ℂ + z • (1 : TargetOp _) := by
    rw [prdLattice_graphNegLaplacian_eq_adjMatrix_sub hN, smul_sub, smul_smul, sub_eq_add_neg,
      ← neg_smul]
    congr 2; dsimp only [z]; push_cast; ring
  have hcomm : Commute ((-Complex.I * (t : ℂ)) • (prdLatticeGraph d N).adjMatrix ℂ)
      (z • (1 : TargetOp (Fin d → Fin N))) :=
    (Commute.one_right _).smul_right z
  have hz : z • (1 : TargetOp (Fin d → Fin N)) = Matrix.diagonal (fun _ ↦ z) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hexp1 : NormedSpace.exp (z • (1 : TargetOp (Fin d → Fin N))) = Complex.exp z • 1 := by
    rw [hz, Matrix.exp_diagonal]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, Complex.exp_eq_exp_ℂ]
  rw [harg, Matrix.exp_add_of_commute _ _ hcomm, hexp1, Matrix.mul_smul, Matrix.mul_one]

/-! ### 2. Tensor-Sum Operators, Embeddings, Locality, and Hardware Closure -/

/-- `d`-fold Kronecker sum `∑_{k=1}^d I ⊗ ⋯ ⊗ H ⊗ ⋯ ⊗ I` on `q * d` qubits (`appendix.tex:888`).
-/
def tensorSumQubit {q : ℕ} : (d : ℕ) → QubitOp q → QubitOp (q * d)
  | 0, _ => 0
  | d + 1, H => kronQubit (tensorSumQubit d H) 1 + kronQubit 1 H

theorem tensorSumQubit_zero {q : ℕ} (H : QubitOp q) : tensorSumQubit 0 H = 0 := by rfl

theorem tensorSumQubit_succ {q : ℕ} (d : ℕ) (H : QubitOp q) :
    tensorSumQubit (d + 1) H = kronQubit (tensorSumQubit d H) 1 + kronQubit 1 H := by rfl

/-- `d`-fold Kronecker product isometry `(Fin d → ι) → QubitBasis (q * d)`. -/
def kronIsometryPow {q : ℕ} {ι : Type*} :
    (d : ℕ) → Matrix (QubitBasis q) ι ℂ → Matrix (QubitBasis (q * d)) (Fin d → ι) ℂ
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | d + 1, V => (kronIsometry (kronIsometryPow d V) V).submatrix id (finFunSnocEquiv d ι)

theorem kronIsometryPow_zero {q : ℕ} {ι : Type*} (V : Matrix (QubitBasis q) ι ℂ) :
    kronIsometryPow 0 V = Matrix.of fun _ _ ↦ 1 := by rfl

theorem kronIsometryPow_succ {q : ℕ} {ι : Type*} (d : ℕ)
    (V : Matrix (QubitBasis q) ι ℂ) :
    kronIsometryPow (d + 1) V =
      (kronIsometry (kronIsometryPow d V) V).submatrix id (finFunSnocEquiv d ι) := by rfl

/-- `d`-fold Kronecker product unitary `QubitOp (q * d)`. -/
def kronQubitPow {q : ℕ} : (d : ℕ) → QubitOp q → QubitOp (q * d)
  | 0, _ => 1
  | d + 1, U => kronQubit (kronQubitPow d U) U

theorem kronQubitPow_zero {q : ℕ} (U : QubitOp q) : kronQubitPow 0 U = 1 := by rfl

theorem kronQubitPow_succ {q : ℕ} (d : ℕ) (U : QubitOp q) :
    kronQubitPow (d + 1) U = kronQubit (kronQubitPow d U) U := by rfl

private lemma isEmbeddingWith_submatrix_equiv {q : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {η ε : ℝ} {H : QubitOp q} {A : TargetOp ι}
    {V : Matrix (QubitBasis q) ι ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H A V U) (e : κ ≃ ι) :
    IsEmbeddingWith q η ε H (A.submatrix e e) (V.submatrix id e) U := by
  rw [isEmbeddingWith_def] at h ⊢
  obtain ⟨hV, hU, hbd, hη, hε⟩ := h
  have hV' : IsIsometry (V.submatrix id e) := by
    rw [isIsometry_def, Matrix.conjTranspose_submatrix]
    change Vᴴ.submatrix e (Equiv.refl _) * V.submatrix (Equiv.refl _) e = 1
    rw [Matrix.submatrix_mul_equiv Vᴴ V e (Equiv.refl _) e, hV.eq]
    ext i j; simp [Matrix.one_apply, e.apply_eq_iff_eq]
  have hP : (V.submatrix id e) * (V.submatrix id e)ᴴ = V * Vᴴ := by
    rw [Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv V Vᴴ (Equiv.refl _) e (Equiv.refl _)
  have hA : (V.submatrix id e)ᴴ * (Uᴴ * H * U) * (V.submatrix id e) - A.submatrix e e =
      (Vᴴ * (Uᴴ * H * U) * V - A).submatrix e e := by
    have hM : Uᴴ * H * U = (Uᴴ * H * U).submatrix (Equiv.refl _) (Equiv.refl _) := rfl
    rw [Matrix.conjTranspose_submatrix]
    change Vᴴ.submatrix e (Equiv.refl _) * (Uᴴ * H * U) * V.submatrix (Equiv.refl _) e -
      A.submatrix e e = _
    conv_lhs => lhs; lhs; rhs; rw [hM]
    rw [Matrix.submatrix_mul_equiv Vᴴ (Uᴴ * H * U) e (Equiv.refl _) (Equiv.refl _),
      Matrix.submatrix_mul_equiv (Vᴴ * (Uᴴ * H * U)) V e (Equiv.refl _) e]
    rfl
  refine ⟨hV', hU, by rwa [hP], hη, ?_⟩
  rw [hA, Matrix.l2_opNorm_submatrix_equiv]; exact hε

private lemma isEmbeddingWith_zero_base {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι] :
    IsEmbeddingWith 0 0 0 (0 : QubitOp 0) (0 : TargetOp ι)
      (Matrix.of fun (_ : QubitBasis 0) (_ : ι) ↦ 1) 1 := by
  rw [isEmbeddingWith_def, isIsometry_def, isBlockDiag_def]
  refine ⟨?_, Matrix.mem_unitaryGroup_iff.mpr (by simp), ⟨by simp, by simp⟩, by simp, by simp⟩
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma tensorSumQubit_isEmbeddingWith_lattice_aux {q N : ℕ} {η ε : ℝ}
    {H : QubitOp q} {V : Matrix (QubitBasis q) (Fin N) ℂ} {U : QubitOp q}
    {A1 : TargetOp (Fin N)} (h : IsEmbeddingWith q η ε H A1 V U)
    (F : (d : ℕ) → TargetOp (Fin d → Fin N))
    (hF0 : F 0 = 0)
    (hFsucc : ∀ k : ℕ, (F (k + 1)).submatrix
        (finFunSnocEquiv k (Fin N)).symm (finFunSnocEquiv k (Fin N)).symm =
      F k ⊗ₖ 1 + 1 ⊗ₖ A1)
    (d : ℕ) :
    IsEmbeddingWith (q * d) (d * η) (d * ε) (tensorSumQubit d H)
      (F d) (kronIsometryPow d V) (kronQubitPow d U) := by
  induction d with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_mul, hF0]
    dsimp only [tensorSumQubit, kronIsometryPow, kronQubitPow]
    exact isEmbeddingWith_zero_base (ι := Fin 0 → Fin N)
  | succ k ih =>
    have hcomp := embedding_composition_with ih h
    have hsub := isEmbeddingWith_submatrix_equiv hcomp (finFunSnocEquiv k (Fin N))
    rw [← hFsucc k] at hsub
    have hAeq : ((F (k + 1)).submatrix
        (finFunSnocEquiv k (Fin N)).symm (finFunSnocEquiv k (Fin N)).symm).submatrix
          (finFunSnocEquiv k (Fin N)) (finFunSnocEquiv k (Fin N)) = F (k + 1) := by
      ext u v; simp
    rw [hAeq, show (k : ℝ) * η + η = ((k + 1 : ℕ) : ℝ) * η by push_cast; ring,
      show (k : ℝ) * ε + ε = ((k + 1 : ℕ) : ℝ) * ε by push_cast; ring] at hsub
    exact hsub

/-- Composition-rule induction embedding `L_reg` (`appendix.tex:909`) and target lattice
matrices built by iterated `G □ G₁`. -/
theorem tensorSumQubit_isEmbeddingWith_regLattice {q N : ℕ} {η ε : ℝ}
    {H : QubitOp q} {V : Matrix (QubitBasis q) (Fin N) ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H (graphNegLaplacian (SimpleGraph.pathGraph N)) V U)
    (d : ℕ) :
    IsEmbeddingWith (q * d) (d * η) (d * ε) (tensorSumQubit d H)
      (graphNegLaplacian (regLatticeGraph d N)) (kronIsometryPow d V) (kronQubitPow d U) :=
  tensorSumQubit_isEmbeddingWith_lattice_aux h (fun k ↦ graphNegLaplacian (regLatticeGraph k N))
    (by
      ext u v; rw [graphNegLaplacian_apply, SimpleGraph.degree_eq_sum_if_adj]
      simp [regLatticeGraph, Subsingleton.elim u v])
    (fun k ↦ graphNegLaplacian_regLattice_succ k N) d

/-- Composition-rule induction embedding `graphNegLaplacian (prdLatticeGraph d N)`. -/
theorem tensorSumQubit_isEmbeddingWith_prdLattice_lap {q N : ℕ} {η ε : ℝ}
    {H : QubitOp q} {V : Matrix (QubitBasis q) (Fin N) ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H (graphNegLaplacian (SimpleGraph.cycleGraph N)) V U)
    (d : ℕ) :
    IsEmbeddingWith (q * d) (d * η) (d * ε) (tensorSumQubit d H)
      (graphNegLaplacian (prdLatticeGraph d N)) (kronIsometryPow d V) (kronQubitPow d U) :=
  tensorSumQubit_isEmbeddingWith_lattice_aux h (fun k ↦ graphNegLaplacian (prdLatticeGraph k N))
    (by
      ext u v; rw [graphNegLaplacian_apply, SimpleGraph.degree_eq_sum_if_adj]
      simp [prdLatticeGraph, Subsingleton.elim u v])
    (fun k ↦ graphNegLaplacian_prdLattice_succ k N) d

theorem tensorSumQubit_isEmbeddingWith_prdLattice_adj {q N : ℕ} {η ε : ℝ}
    {H : QubitOp q} {V : Matrix (QubitBasis q) (Fin N) ℂ} {U : QubitOp q}
    (h : IsEmbeddingWith q η ε H ((SimpleGraph.cycleGraph N).adjMatrix ℂ) V U)
    (d : ℕ) :
    IsEmbeddingWith (q * d) (d * η) (d * ε) (tensorSumQubit d H)
      ((prdLatticeGraph d N).adjMatrix ℂ) (kronIsometryPow d V) (kronQubitPow d U) :=
  tensorSumQubit_isEmbeddingWith_lattice_aux h (fun k ↦ (prdLatticeGraph k N).adjMatrix ℂ)
    (by ext u v; simp [SimpleGraph.adjMatrix_apply, prdLatticeGraph])
    (fun k ↦ adjMatrix_prdLattice_succ k N) d

private lemma pauliHermOp_kronQubit {q₁ q₂ : ℕ} (a b : QubitBasis (q₁ + q₂)) :
    Matrix.pauliHermOp a b =
      kronQubit (Matrix.pauliHermOp (finSplitEquiv q₁ q₂ a).1 (finSplitEquiv q₁ q₂ b).1)
        (Matrix.pauliHermOp (finSplitEquiv q₁ q₂ a).2 (finSplitEquiv q₁ q₂ b).2) := by
  ext σ τ
  rw [Matrix.pauliHermOp_def, Matrix.piKronecker_apply, kronQubit_apply, Matrix.pauliHermOp_def,
    Matrix.pauliHermOp_def, Matrix.piKronecker_apply, Matrix.piKronecker_apply, Fin.prod_univ_add]
  simp only [finSplitEquiv_fst, finSplitEquiv_snd]

private lemma trace_kronQubit {q₁ q₂ : ℕ} (A : QubitOp q₁) (B : QubitOp q₂) :
    (kronQubit A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_equiv (finSplitEquiv q₁ q₂) _ (fun p ↦ A p.1 p.1 * B p.2 p.2)
      (fun σ ↦ by simp [kronQubit_apply]), Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by dsimp only; exact (Finset.mul_sum _ _ _).symm

private lemma pauliCoeff_kronQubit {q₁ q₂ : ℕ} (A : QubitOp q₁) (B : QubitOp q₂)
    (a b : QubitBasis (q₁ + q₂)) :
    pauliCoeff (kronQubit A B) a b =
      pauliCoeff A (finSplitEquiv q₁ q₂ a).1 (finSplitEquiv q₁ q₂ b).1 *
        pauliCoeff B (finSplitEquiv q₁ q₂ a).2 (finSplitEquiv q₁ q₂ b).2 := by
  rw [pauliCoeff_def, pauliCoeff_def, pauliCoeff_def, pauliHermOp_kronQubit, kronQubit_mul,
    trace_kronQubit, pow_add, Nat.cast_mul, mul_inv_rev]
  ring

private lemma pauliCoeff_one {q : ℕ} (a b : QubitBasis q) :
    pauliCoeff (1 : QubitOp q) a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  rw [pauliCoeff_def, Matrix.mul_one, Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.trace_smul,
    Matrix.trace_pauliOp, smul_eq_mul]
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

private lemma pauliSymplecticWeight_split {q₁ q₂ : ℕ} (a b : QubitBasis (q₁ + q₂)) :
    QuantumCode.pauliSymplecticWeight a b =
      QuantumCode.pauliSymplecticWeight (finSplitEquiv q₁ q₂ a).1 (finSplitEquiv q₁ q₂ b).1 +
        QuantumCode.pauliSymplecticWeight (finSplitEquiv q₁ q₂ a).2 (finSplitEquiv q₁ q₂ b).2 := by
  rw [QuantumCode.pauliSymplecticWeight_def, QuantumCode.pauliSymplecticWeight_def,
    QuantumCode.pauliSymplecticWeight_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Fin.sum_univ_add]
  simp only [finSplitEquiv_fst, finSplitEquiv_snd]

private lemma pauliSymplecticWeight_eq_zero {q : ℕ} {a b : QubitBasis q}
    (ha : a = 0) (hb : b = 0) : QuantumCode.pauliSymplecticWeight a b = 0 := by
  subst ha; subst hb; simp [QuantumCode.pauliSymplecticWeight_def]

theorem twoLocalPauliCount_kronQubit_sum {q₁ q₂ : ℕ} (H₁ : QubitOp q₁) (H₂ : QubitOp q₂) :
    twoLocalPauliCount (kronQubit H₁ 1 + kronQubit 1 H₂) =
      twoLocalPauliCount H₁ + twoLocalPauliCount H₂ := by
  rw [twoLocalPauliCount_add_disjoint]
  · have h1 : twoLocalPauliCount (kronQubit H₁ (1 : QubitOp q₂)) = twoLocalPauliCount H₁ := by
      rw [twoLocalPauliCount_def, twoLocalPauliCount_def]
      refine Finset.card_bij (fun p _ ↦ ((finSplitEquiv q₁ q₂ p.1).1, (finSplitEquiv q₁ q₂ p.2).1))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun p hp ↦ ?_)
      · simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and,
          pauliCoeff_kronQubit, pauliCoeff_one] at hp ⊢
        rcases hp with ⟨hwt, hne⟩
        by_cases h0 : (finSplitEquiv q₁ q₂ p.1).2 = 0 ∧ (finSplitEquiv q₁ q₂ p.2).2 = 0
        · have hne' : pauliCoeff H₁ (finSplitEquiv q₁ q₂ p.1).1 (finSplitEquiv q₁ q₂ p.2).1 ≠ 0 :=
            by simpa [h0] using hne
          rw [pauliSymplecticWeight_split, pauliSymplecticWeight_eq_zero h0.1 h0.2, add_zero] at hwt
          exact ⟨hwt, hne'⟩
        · simp [h0] at hne
      · simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and,
          pauliCoeff_kronQubit, pauliCoeff_one] at hp₁ hp₂
        have h01 : (finSplitEquiv q₁ q₂ p₁.1).2 = 0 ∧ (finSplitEquiv q₁ q₂ p₁.2).2 = 0 := by
          by_contra h0; simp [h0] at hp₁
        have h02 : (finSplitEquiv q₁ q₂ p₂.1).2 = 0 ∧ (finSplitEquiv q₁ q₂ p₂.2).2 = 0 := by
          by_contra h0; simp [h0] at hp₂
        have hf1 := congrArg Prod.fst heq; have hf2 := congrArg Prod.snd heq
        exact Prod.ext ((finSplitEquiv q₁ q₂).injective (Prod.ext hf1 (h01.1.trans h02.1.symm)))
          ((finSplitEquiv q₁ q₂).injective (Prod.ext hf2 (h01.2.trans h02.2.symm)))
      · simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨((finSplitEquiv q₁ q₂).symm (p.1, 0), (finSplitEquiv q₁ q₂).symm (p.2, 0)), ?_,
          by simp⟩
        simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and,
          pauliSymplecticWeight_split, Equiv.apply_symm_apply,
          QuantumCode.pauliSymplecticWeight_zero_zero, add_zero, pauliCoeff_kronQubit,
          pauliCoeff_one, and_self, ↓reduceIte, mul_one]
        exact hp
    have h2 : twoLocalPauliCount (kronQubit (1 : QubitOp q₁) H₂) = twoLocalPauliCount H₂ := by
      rw [twoLocalPauliCount_def, twoLocalPauliCount_def]
      refine Finset.card_bij (fun p _ ↦ ((finSplitEquiv q₁ q₂ p.1).2, (finSplitEquiv q₁ q₂ p.2).2))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun p hp ↦ ?_)
      · simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and,
          pauliCoeff_kronQubit, pauliCoeff_one] at hp ⊢
        rcases hp with ⟨hwt, hne⟩
        by_cases h0 : (finSplitEquiv q₁ q₂ p.1).1 = 0 ∧ (finSplitEquiv q₁ q₂ p.2).1 = 0
        · have hne' : pauliCoeff H₂ (finSplitEquiv q₁ q₂ p.1).2 (finSplitEquiv q₁ q₂ p.2).2 ≠ 0 :=
            by simpa [h0] using hne
          rw [pauliSymplecticWeight_split, pauliSymplecticWeight_eq_zero h0.1 h0.2, zero_add] at hwt
          exact ⟨hwt, hne'⟩
        · simp [h0] at hne
      · simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and,
          pauliCoeff_kronQubit, pauliCoeff_one] at hp₁ hp₂
        have h01 : (finSplitEquiv q₁ q₂ p₁.1).1 = 0 ∧ (finSplitEquiv q₁ q₂ p₁.2).1 = 0 := by
          by_contra h0; simp [h0] at hp₁
        have h02 : (finSplitEquiv q₁ q₂ p₂.1).1 = 0 ∧ (finSplitEquiv q₁ q₂ p₂.2).1 = 0 := by
          by_contra h0; simp [h0] at hp₂
        have hf1 := congrArg Prod.fst heq; have hf2 := congrArg Prod.snd heq
        exact Prod.ext ((finSplitEquiv q₁ q₂).injective (Prod.ext (h01.1.trans h02.1.symm) hf1))
          ((finSplitEquiv q₁ q₂).injective (Prod.ext (h01.2.trans h02.2.symm) hf2))
      · simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨((finSplitEquiv q₁ q₂).symm (0, p.1), (finSplitEquiv q₁ q₂).symm (0, p.2)), ?_,
          by simp⟩
        simp only [twoLocalPauliSupport_def, Finset.mem_filter, Finset.mem_univ, true_and,
          pauliSymplecticWeight_split, Equiv.apply_symm_apply,
          QuantumCode.pauliSymplecticWeight_zero_zero, zero_add, pauliCoeff_kronQubit,
          pauliCoeff_one, and_self, ↓reduceIte, one_mul]
        exact hp
    rw [h1, h2]
  · intro a b hwt
    rw [pauliCoeff_kronQubit, pauliCoeff_kronQubit, pauliCoeff_one, pauliCoeff_one]
    by_cases h1 : (finSplitEquiv q₁ q₂ a).1 = 0 ∧ (finSplitEquiv q₁ q₂ b).1 = 0
    · by_cases h2 : (finSplitEquiv q₁ q₂ a).2 = 0 ∧ (finSplitEquiv q₁ q₂ b).2 = 0
      · exfalso
        rw [pauliSymplecticWeight_split, pauliSymplecticWeight_eq_zero h1.1 h1.2,
          pauliSymplecticWeight_eq_zero h2.1 h2.2] at hwt
        omega
      · left; simp [h2]
    · right; simp [h1]

/-- Exact 2-local Pauli count of `tensorSumQubit d H`: `d * twoLocalPauliCount H`. -/
theorem twoLocalPauliCount_tensorSumQubit {q : ℕ} (d : ℕ) (H : QubitOp q) :
    twoLocalPauliCount (tensorSumQubit d H) = d * twoLocalPauliCount H := by
  induction d with
  | zero =>
    rw [zero_mul, tensorSumQubit, twoLocalPauliCount_of_hasMaxPauliWeight_le_one
      (hasMaxPauliWeight_zero 1)]
  | succ k ih =>
    rw [tensorSumQubit, twoLocalPauliCount_kronQubit_sum, ih, add_mul, one_mul]

private lemma hasMaxPauliWeight_kronQubit_left {q₁ q₂ k : ℕ} {H : QubitOp q₁}
    (hH : HasMaxPauliWeight k H) : HasMaxPauliWeight k (kronQubit H (1 : QubitOp q₂)) := by
  rw [hasMaxPauliWeight_def] at hH ⊢
  let L : QubitOp q₁ →ₗ[ℝ] QubitOp (q₁ + q₂) :=
    { toFun := fun M ↦ kronQubit M 1
      map_add' := fun M₁ M₂ ↦ kronQubit_add_left M₁ M₂ 1
      map_smul' := fun r M ↦ kronQubit_smul_left (r : ℂ) M 1 }
  change L H ∈ _
  refine Submodule.span_induction (p := fun M _ ↦ L M ∈ _) ?_
    (by rw [show L 0 = 0 from by ext σ τ; simp [L]]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by simp only [L, map_add]; exact Submodule.add_mem _ hx hy)
    (fun r x _ hx ↦ by simp only [L, map_smul]; exact Submodule.smul_mem _ r hx) hH
  rintro M ⟨a, b, hwt, rfl⟩
  let a' := (finSplitEquiv q₁ q₂).symm (a, 0)
  let b' := (finSplitEquiv q₁ q₂).symm (b, 0)
  have heq : L (Matrix.pauliHermOp a b) = Matrix.pauliHermOp a' b' := by
    dsimp only [L]; rw [pauliHermOp_kronQubit a' b']; simp [a', b', Matrix.pauliHermOp_def]
  rw [heq]; refine Submodule.subset_span ⟨a', b', ?_, rfl⟩
  rw [pauliSymplecticWeight_split]; simp [a', b', hwt]

private lemma hasMaxPauliWeight_kronQubit_right {q₁ q₂ k : ℕ} {H : QubitOp q₂}
    (hH : HasMaxPauliWeight k H) : HasMaxPauliWeight k (kronQubit (1 : QubitOp q₁) H) := by
  rw [hasMaxPauliWeight_def] at hH ⊢
  let R : QubitOp q₂ →ₗ[ℝ] QubitOp (q₁ + q₂) :=
    { toFun := fun M ↦ kronQubit 1 M
      map_add' := fun M₁ M₂ ↦ kronQubit_add_right 1 M₁ M₂
      map_smul' := fun r M ↦ kronQubit_smul_right 1 (r : ℂ) M }
  change R H ∈ _
  refine Submodule.span_induction (p := fun M _ ↦ R M ∈ _) ?_
    (by rw [show R 0 = 0 from by ext σ τ; simp [R]]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by simp only [R, map_add]; exact Submodule.add_mem _ hx hy)
    (fun r x _ hx ↦ by simp only [R, map_smul]; exact Submodule.smul_mem _ r hx) hH
  rintro M ⟨a, b, hwt, rfl⟩
  let a' := (finSplitEquiv q₁ q₂).symm (0, a)
  let b' := (finSplitEquiv q₁ q₂).symm (0, b)
  have heq : R (Matrix.pauliHermOp a b) = Matrix.pauliHermOp a' b' := by
    dsimp only [R]; rw [pauliHermOp_kronQubit a' b']; simp [a', b', Matrix.pauliHermOp_def]
  rw [heq]; refine Submodule.subset_span ⟨a', b', ?_, rfl⟩
  rw [pauliSymplecticWeight_split]; simp [a', b', hwt]

/-- `HasMaxPauliWeight k` is preserved by `tensorSumQubit d`. -/
theorem hasMaxPauliWeight_tensorSumQubit {q k : ℕ} (d : ℕ) {H : QubitOp q}
    (hH : HasMaxPauliWeight k H) : HasMaxPauliWeight k (tensorSumQubit d H) := by
  induction d with
  | zero => exact hasMaxPauliWeight_zero k
  | succ m ih =>
    exact hasMaxPauliWeight_add (hasMaxPauliWeight_kronQubit_left ih)
      (hasMaxPauliWeight_kronQubit_right hH)

private lemma pauliHermOp_zero_zero (q : ℕ) : Matrix.pauliHermOp (0 : QubitBasis q) 0 = 1 := by
  rw [Matrix.pauliHermOp_eq_smul_pauliOp]; simp

private lemma finSplit_castAdd_single {q₁ q₂ : ℕ} (j : Fin q₁) :
    (finSplitEquiv q₁ q₂ (Pi.single (Fin.castAdd q₂ j) (1 : ZMod 2))).1 = Pi.single j 1 ∧
    (finSplitEquiv q₁ q₂ (Pi.single (Fin.castAdd q₂ j) (1 : ZMod 2))).2 = 0 := by
  constructor
  · ext i; simp [Pi.single_apply, Fin.ext_iff]
  · ext i; simp [Pi.single_apply, Fin.ext_iff]; omega

private lemma finSplit_natAdd_single {q₁ q₂ : ℕ} (j : Fin q₂) :
    (finSplitEquiv q₁ q₂ (Pi.single (Fin.natAdd q₁ j) (1 : ZMod 2))).1 = 0 ∧
    (finSplitEquiv q₁ q₂ (Pi.single (Fin.natAdd q₁ j) (1 : ZMod 2))).2 = Pi.single j 1 := by
  constructor
  · ext i; simp [Pi.single_apply, Fin.ext_iff]; omega
  · ext i; simp [Pi.single_apply, Fin.ext_iff]

private lemma finSplit_zero (q₁ q₂ : ℕ) :
    (finSplitEquiv q₁ q₂ 0).1 = 0 ∧ (finSplitEquiv q₁ q₂ 0).2 = 0 := by
  constructor <;> ext i <;> simp

private lemma pauliXAt_kron_one {q₁ q₂ : ℕ} (j : Fin q₁) :
    kronQubit (pauliXAt j) (1 : QubitOp q₂) = pauliXAt (Fin.castAdd q₂ j) := by
  rw [pauliXAt_def, pauliXAt_def, pauliHermOp_kronQubit, (finSplit_castAdd_single j).1,
    (finSplit_castAdd_single j).2, (finSplit_zero q₁ q₂).1, (finSplit_zero q₁ q₂).2,
    pauliHermOp_zero_zero]

private lemma pauliYAt_kron_one {q₁ q₂ : ℕ} (j : Fin q₁) :
    kronQubit (pauliYAt j) (1 : QubitOp q₂) = pauliYAt (Fin.castAdd q₂ j) := by
  rw [pauliYAt_def, pauliYAt_def, pauliHermOp_kronQubit, (finSplit_castAdd_single j).1,
    (finSplit_castAdd_single j).2, pauliHermOp_zero_zero]

private lemma pauliZAt_kron_one {q₁ q₂ : ℕ} (j : Fin q₁) :
    kronQubit (pauliZAt j) (1 : QubitOp q₂) = pauliZAt (Fin.castAdd q₂ j) := by
  rw [pauliZAt_def, pauliZAt_def, pauliHermOp_kronQubit, (finSplit_castAdd_single j).1,
    (finSplit_castAdd_single j).2, (finSplit_zero q₁ q₂).1, (finSplit_zero q₁ q₂).2,
    pauliHermOp_zero_zero]

private lemma one_kron_pauliXAt {q₁ q₂ : ℕ} (j : Fin q₂) :
    kronQubit (1 : QubitOp q₁) (pauliXAt j) = pauliXAt (Fin.natAdd q₁ j) := by
  rw [pauliXAt_def, pauliXAt_def, pauliHermOp_kronQubit, (finSplit_natAdd_single j).1,
    (finSplit_natAdd_single j).2, (finSplit_zero q₁ q₂).1, (finSplit_zero q₁ q₂).2,
    pauliHermOp_zero_zero]

private lemma one_kron_pauliYAt {q₁ q₂ : ℕ} (j : Fin q₂) :
    kronQubit (1 : QubitOp q₁) (pauliYAt j) = pauliYAt (Fin.natAdd q₁ j) := by
  rw [pauliYAt_def, pauliYAt_def, pauliHermOp_kronQubit, (finSplit_natAdd_single j).1,
    (finSplit_natAdd_single j).2, pauliHermOp_zero_zero]

private lemma one_kron_pauliZAt {q₁ q₂ : ℕ} (j : Fin q₂) :
    kronQubit (1 : QubitOp q₁) (pauliZAt j) = pauliZAt (Fin.natAdd q₁ j) := by
  rw [pauliZAt_def, pauliZAt_def, pauliHermOp_kronQubit, (finSplit_natAdd_single j).1,
    (finSplit_natAdd_single j).2, (finSplit_zero q₁ q₂).1, (finSplit_zero q₁ q₂).2,
    pauliHermOp_zero_zero]

theorem isIonQModelOp_kronQubit_left {q₁ q₂ : ℕ} {H : QubitOp q₁} (hH : IsIonQModelOp H) :
    IsIonQModelOp (kronQubit H (1 : QubitOp q₂)) := by
  rw [isIonQModelOp_def] at hH ⊢
  let L : QubitOp q₁ →ₗ[ℝ] QubitOp (q₁ + q₂) :=
    { toFun := fun M ↦ kronQubit M 1
      map_add' := fun M₁ M₂ ↦ kronQubit_add_left M₁ M₂ 1
      map_smul' := fun r M ↦ kronQubit_smul_left (r : ℂ) M 1 }
  change L H ∈ _
  refine Submodule.span_induction (p := fun M _ ↦ L M ∈ _) ?_
    (by rw [show L 0 = 0 from by ext σ τ; simp [L]]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by simp only [L, map_add]; exact Submodule.add_mem _ hx hy)
    (fun r x _ hx ↦ by simp only [L, map_smul]; exact Submodule.smul_mem _ r hx) hH
  intro M hM
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hM
  change kronQubit M (1 : QubitOp q₂) ∈ _
  rcases hM with (rfl | ⟨j, a, b, c, rfl⟩) | ⟨j, k, φ₁, φ₂, hjk, rfl⟩
  · rw [kronQubit_one_one]; exact Submodule.subset_span (Or.inl (Or.inl rfl))
  · simp only [kronQubit_add_left, kronQubit_smul_left, pauliXAt_kron_one, pauliYAt_kron_one,
      pauliZAt_kron_one]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨Fin.castAdd q₂ j, a, b, c, rfl⟩))
  · rw [← Matrix.mul_one (1 : QubitOp q₂), ← kronQubit_mul]
    simp only [kronQubit_add_left, kronQubit_smul_left, pauliXAt_kron_one, pauliYAt_kron_one]
    exact Submodule.subset_span (Or.inr ⟨Fin.castAdd q₂ j, Fin.castAdd q₂ k, φ₁, φ₂,
      fun h ↦ hjk (Fin.castAdd_injective _ _ h), rfl⟩)

theorem isIonQModelOp_kronQubit_right {q₁ q₂ : ℕ} {H : QubitOp q₂} (hH : IsIonQModelOp H) :
    IsIonQModelOp (kronQubit (1 : QubitOp q₁) H) := by
  rw [isIonQModelOp_def] at hH ⊢
  let R : QubitOp q₂ →ₗ[ℝ] QubitOp (q₁ + q₂) :=
    { toFun := fun M ↦ kronQubit 1 M
      map_add' := fun M₁ M₂ ↦ kronQubit_add_right 1 M₁ M₂
      map_smul' := fun r M ↦ kronQubit_smul_right 1 (r : ℂ) M }
  change R H ∈ _
  refine Submodule.span_induction (p := fun M _ ↦ R M ∈ _) ?_
    (by rw [show R 0 = 0 from by ext σ τ; simp [R]]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by simp only [R, map_add]; exact Submodule.add_mem _ hx hy)
    (fun r x _ hx ↦ by simp only [R, map_smul]; exact Submodule.smul_mem _ r hx) hH
  intro M hM
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hM
  change kronQubit (1 : QubitOp q₁) M ∈ _
  rcases hM with (rfl | ⟨j, a, b, c, rfl⟩) | ⟨j, k, φ₁, φ₂, hjk, rfl⟩
  · rw [kronQubit_one_one]; exact Submodule.subset_span (Or.inl (Or.inl rfl))
  · simp only [kronQubit_add_right, kronQubit_smul_right, one_kron_pauliXAt, one_kron_pauliYAt,
      one_kron_pauliZAt]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨Fin.natAdd q₁ j, a, b, c, rfl⟩))
  · rw [← Matrix.mul_one (1 : QubitOp q₁), ← kronQubit_mul]
    simp only [kronQubit_add_right, kronQubit_smul_right, one_kron_pauliXAt, one_kron_pauliYAt]
    exact Submodule.subset_span (Or.inr ⟨Fin.natAdd q₁ j, Fin.natAdd q₁ k, φ₁, φ₂,
      fun h ↦ hjk (Fin.natAdd_injective _ _ h), rfl⟩)

theorem isIonQModelOp_tensorSumQubit {q : ℕ} (d : ℕ) {H : QubitOp q} (hH : IsIonQModelOp H) :
    IsIonQModelOp (tensorSumQubit d H) := by
  induction d with
  | zero => exact isIonQModelOp_zero
  | succ k ih =>
    exact isIonQModelOp_add (isIonQModelOp_kronQubit_left ih) (isIonQModelOp_kronQubit_right hH)

theorem isQuEraModelOp_kronQubit_left {q₁ q₂ : ℕ} {H : QubitOp q₁} (hH : IsQuEraModelOp H) :
    IsQuEraModelOp (kronQubit H (1 : QubitOp q₂)) := by
  rw [isQuEraModelOp_def] at hH
  refine AddSubmonoid.closure_induction (motive := fun M _ ↦ IsQuEraModelOp (kronQubit M 1))
    ?_ (by rw [show kronQubit (0 : QubitOp q₁) (1 : QubitOp q₂) = 0 from by ext σ τ; simp]
           exact isQuEraModelOp_zero) ?_ hH
  · intro M hM
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hM
    rcases hM with (⟨c, rfl⟩ | ⟨j, a, b, c, rfl⟩) | ⟨j, k, α, hjk, hα, rfl⟩
    · rw [kronQubit_smul_left, kronQubit_one_one]; exact isQuEraModelOp_smul_one c
    · simp only [kronQubit_add_left, kronQubit_smul_left, pauliXAt_kron_one, pauliYAt_kron_one,
        pauliZAt_kron_one, isQuEraModelOp_def]
      exact AddSubmonoid.subset_closure (Or.inl (Or.inr ⟨Fin.castAdd q₂ j, a, b, c, rfl⟩))
    · rw [kronQubit_smul_left, ← Matrix.mul_one (1 : QubitOp q₂), ← kronQubit_mul,
        pauliZAt_kron_one, pauliZAt_kron_one]
      exact isQuEraModelOp_smul_pauliZAt_mul (fun h ↦ hjk (Fin.castAdd_injective _ _ h)) hα
  · intro x y _ _ hx hy; rw [kronQubit_add_left]; exact isQuEraModelOp_add hx hy

theorem isQuEraModelOp_kronQubit_right {q₁ q₂ : ℕ} {H : QubitOp q₂} (hH : IsQuEraModelOp H) :
    IsQuEraModelOp (kronQubit (1 : QubitOp q₁) H) := by
  rw [isQuEraModelOp_def] at hH
  refine AddSubmonoid.closure_induction (motive := fun M _ ↦ IsQuEraModelOp (kronQubit 1 M))
    ?_ (by rw [show kronQubit (1 : QubitOp q₁) (0 : QubitOp q₂) = 0 from by ext σ τ; simp]
           exact isQuEraModelOp_zero) ?_ hH
  · intro M hM
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hM
    rcases hM with (⟨c, rfl⟩ | ⟨j, a, b, c, rfl⟩) | ⟨j, k, α, hjk, hα, rfl⟩
    · rw [kronQubit_smul_right, kronQubit_one_one]; exact isQuEraModelOp_smul_one c
    · simp only [kronQubit_add_right, kronQubit_smul_right, one_kron_pauliXAt, one_kron_pauliYAt,
        one_kron_pauliZAt, isQuEraModelOp_def]
      exact AddSubmonoid.subset_closure (Or.inl (Or.inr ⟨Fin.natAdd q₁ j, a, b, c, rfl⟩))
    · rw [kronQubit_smul_right, ← Matrix.mul_one (1 : QubitOp q₁), ← kronQubit_mul,
        one_kron_pauliZAt, one_kron_pauliZAt]
      exact isQuEraModelOp_smul_pauliZAt_mul (fun h ↦ hjk (Fin.natAdd_injective _ _ h)) hα
  · intro x y _ _ hx hy; rw [kronQubit_add_right]; exact isQuEraModelOp_add hx hy

theorem isQuEraModelOp_tensorSumQubit {q : ℕ} (d : ℕ) {H : QubitOp q} (hH : IsQuEraModelOp H) :
    IsQuEraModelOp (tensorSumQubit d H) := by
  induction d with
  | zero => exact isQuEraModelOp_zero
  | succ k ih =>
    exact isQuEraModelOp_add (isQuEraModelOp_kronQubit_left ih) (isQuEraModelOp_kronQubit_right hH)

/-! ### 3. `tab:reg_resource`, `tab:prd_resource`, and IonQ 1D Gate Counts -/

private lemma circ_cycle_twoLocalCount {m : ℕ} (hm : 3 ≤ m) {g : ℝ} (s₀ c₀ : ℝ) (hg : g ≠ 0)
    (hs₀ : s₀ ≠ 0) (hc₀ : c₀ ≠ 0) (W Q H : QubitOp m) (hQ : HasMaxPauliWeight 1 Q)
    (hW : HasMaxPauliWeight 1 W)
    (hH : H = W + (s₀ : ℂ) • ∑ j : Fin (m - 1),
      pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩ +
      (c₀ : ℂ) • (pauliZAt ⟨m - 1, by omega⟩ * pauliZAt ⟨0, by omega⟩)) :
    twoLocalPauliCount ((g : ℂ) • H + Q) = m := by
  let f : Fin (m - 1) → Fin m × Fin m := fun j ↦ (⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩)
  let p₀ : Fin m × Fin m := (⟨0, by omega⟩, ⟨m - 1, by omega⟩)
  let S : Finset (Fin m × Fin m) := insert p₀ (Finset.univ.image f)
  have hinj : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (fun p ↦ p.1.1) h)
  have hnotmem : p₀ ∉ Finset.univ.image f := by
    rintro h; rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
    have hj1 := congrArg (fun p ↦ p.1.1) hj
    have hj2 := congrArg (fun p ↦ p.2.1) hj
    dsimp [f, p₀] at hj1 hj2; omega
  let c : Fin m × Fin m → ℂ :=
    fun p ↦ if p = p₀ then (g : ℂ) * (c₀ : ℂ) else (g : ℂ) * (s₀ : ℂ)
  have hZZ : (∑ p ∈ S, c p • (pauliZAt p.2 * pauliZAt p.1)) =
      (g : ℂ) • ((s₀ : ℂ) • ∑ j : Fin (m - 1),
        pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩ +
        (c₀ : ℂ) • (pauliZAt ⟨m - 1, by omega⟩ * pauliZAt ⟨0, by omega⟩)) := by
    dsimp only [S]
    rw [Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), smul_add,
      smul_smul, smul_smul, add_comm]
    congr 1
    · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : f j ≠ p₀ := fun h ↦ hnotmem (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
      simp [c, hne, f]
    · simp [c, p₀]
  have heq : (g : ℂ) • H + Q =
      (Q + (g : ℂ) • W) + ∑ p ∈ S, c p • (pauliZAt p.2 * pauliZAt p.1) := by
    rw [hH, add_assoc, smul_add, hZZ]; abel
  rw [heq, twoLocalPauliCount_ZZ _ _ (hasMaxPauliWeight_add hQ (hasMaxPauliWeight_smul g hW)) c
    (fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine ⟨by simp [p₀]; omega, ?_⟩
        dsimp only [c]; simp only [↓reduceIte]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hg) (Complex.ofReal_ne_zero.mpr hc₀)
      · rcases Finset.mem_image.mp hp' with ⟨j, _, rfl⟩
        have hne : f j ≠ p₀ := fun h ↦ hnotmem (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
        refine ⟨by simp [f], ?_⟩
        dsimp only [c]; simp only [hne, ↓reduceIte]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hg) (Complex.ofReal_ne_zero.mpr hs₀)),
    Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn (hinj.injOn), Finset.card_fin]
  omega

private lemma cycleGraph_edgeFinset_card {N : ℕ} (hN : 3 ≤ N) :
    (SimpleGraph.cycleGraph N).edgeFinset.card = N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have h2e := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.cycleGraph (m + 3))
  have hsum : ∑ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [SimpleGraph.cycleGraph_degree_three_le, mul_comm]
  omega

private lemma twoLocalPauliCount_oneHot_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {g : ℝ} (hg : g ≠ 0) :
    twoLocalPauliCount ((g : ℂ) • oneHotHpenGround n + oneHotQ (G.adjMatrix ℂ)) =
      n * (n - 1) / 2 + G.edgeFinset.card := by
  let W : QubitOp n := ∑ j : Fin n, ((G.degree j : ℝ) : ℂ) • numberOpAt j
  have hW : HasMaxPauliWeight 1 W :=
    hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_smul _ (hasMaxPauliWeight_numberOpAt j)
  have hdiff : (g : ℂ) • oneHotHpenGround n + oneHotQ (G.adjMatrix ℂ) =
      W + ((g : ℂ) • oneHotHpenGround n + oneHotQ (graphNegLaplacian G)) := by
    have hq : oneHotQ (G.adjMatrix ℂ) = W + oneHotQ (graphNegLaplacian G) := by
      rw [oneHotQ_def, oneHotQ_def]
      have hd : (∑ j : Fin n, ((G.adjMatrix ℂ j j).re : ℂ) • numberOpAt j) =
          W + ∑ j : Fin n, ((graphNegLaplacian G j j).re : ℂ) • numberOpAt j := by
        have hz : (∑ j : Fin n, ((G.adjMatrix ℂ j j).re : ℂ) • numberOpAt j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [SimpleGraph.adjMatrix_apply]
        have hgneg : (∑ j : Fin n, ((graphNegLaplacian G j j).re : ℂ) • numberOpAt j) = -W := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [graphNegLaplacian_apply, neg_smul]
        rw [hz, hgneg, add_neg_cancel]
      have ho : (∑ j : Fin n, ∑ k : Fin n, if j < k then
            ((G.adjMatrix ℂ j k).re : ℂ) • (pauliXAt k * pauliXAt j) +
              ((G.adjMatrix ℂ j k).im : ℂ) • (pauliXAt k * pauliYAt j) else 0) =
          ∑ j : Fin n, ∑ k : Fin n, if j < k then
            ((graphNegLaplacian G j k).re : ℂ) • (pauliXAt k * pauliXAt j) +
              ((graphNegLaplacian G j k).im : ℂ) • (pauliXAt k * pauliYAt j) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          split_ifs with hjk
          · simp [graphNegLaplacian_apply, SimpleGraph.adjMatrix_apply, Fin.ne_of_lt hjk]
          · rfl
      rw [hd, ho, add_assoc]
    rw [hq]; abel
  rw [hdiff, twoLocalPauliCount_add_weight_one hW, twoLocalPauliCount_oneHot_graphNegLaplacian G hg]

private lemma twoLocalPauliCount_oneHotPenFree_adj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    twoLocalPauliCount (oneHotPenFreeH (G.adjMatrix ℂ)) = 2 * G.edgeFinset.card := by
  let W : QubitOp n := ∑ j : Fin n, ((G.degree j : ℝ) : ℂ) • numberOpAt j
  have hW : HasMaxPauliWeight 1 W :=
    hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_smul _ (hasMaxPauliWeight_numberOpAt j)
  have hq : oneHotPenFreeH (G.adjMatrix ℂ) = W + oneHotPenFreeH (graphNegLaplacian G) := by
    rw [oneHotPenFreeH_def, oneHotPenFreeH_def]
    have hd : (∑ j : Fin n, ((G.adjMatrix ℂ j j).re : ℂ) • numberOpAt j) =
        W + ∑ j : Fin n, ((graphNegLaplacian G j j).re : ℂ) • numberOpAt j := by
      have hz : (∑ j : Fin n, ((G.adjMatrix ℂ j j).re : ℂ) • numberOpAt j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [SimpleGraph.adjMatrix_apply]
      have hgneg : (∑ j : Fin n, ((graphNegLaplacian G j j).re : ℂ) • numberOpAt j) = -W := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [graphNegLaplacian_apply, neg_smul]
      rw [hz, hgneg, add_neg_cancel]
    have ho : (∑ j : Fin n, ∑ k : Fin n, if j < k then
          ((G.adjMatrix ℂ j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
            ((G.adjMatrix ℂ j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
        else 0) =
        ∑ j : Fin n, ∑ k : Fin n, if j < k then
          ((graphNegLaplacian G j k).re : ℂ) •
            (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
            ((graphNegLaplacian G j k).im : ℂ) •
              (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
        else 0 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        split_ifs with hjk
        · simp [graphNegLaplacian_apply, SimpleGraph.adjMatrix_apply, Fin.ne_of_lt hjk]
        · rfl
    rw [hd, ho, add_assoc]
  rw [hq, twoLocalPauliCount_add_weight_one hW,
    twoLocalPauliCount_oneHotPenFree_graphNegLaplacian G]

private lemma isQuEraModelOp_antiferro_chain {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g) :
    IsQuEraModelOp ((g : ℂ) • antiferroHpenShift N +
      antiferroQ (graphNegLaplacian (SimpleGraph.pathGraph N))) := by
  have hnum : ∀ (c : ℝ) (j : Fin (N - 1)), IsQuEraModelOp ((c : ℂ) • numberOpAt j) := fun c j ↦ by
    rw [numberOpAt_def, smul_sub ((2 : ℂ)⁻¹), smul_sub (c : ℂ), smul_smul, smul_smul,
      sub_eq_add_neg, ← neg_smul,
      show (c : ℂ) * ((2 : ℂ)⁻¹) = ((c / 2 : ℝ) : ℂ) by push_cast; ring,
      show -((c / 2 : ℝ) : ℂ) = ((-c / 2 : ℝ) : ℂ) by push_cast; ring]
    exact isQuEraModelOp_add (isQuEraModelOp_smul_one _) (isQuEraModelOp_smul_pauliZAt _ j)
  have hpen : IsQuEraModelOp ((g : ℂ) • antiferroHpenShift N) := by
    rw [antiferroHpenShift_def]
    simp only [hN, ↓reduceIte, antiferroHpen_def, ↓reduceDIte]
    simp only [smul_add, Finset.smul_sum, smul_smul]
    refine isQuEraModelOp_add (isQuEraModelOp_add (isQuEraModelOp_add
      (isQuEraModelOp_sum _ _ fun j _ ↦ isQuEraModelOp_smul_pauliZAt_mul
        (by simp [Fin.ext_iff]) hg)
      (isQuEraModelOp_smul_pauliZAt g ⟨0, by omega⟩)) ?_) ?_
    · rw [show (g : ℂ) * (((-1 : ℝ) ^ (N - 1) : ℝ) : ℂ) =
          ((g * (-1 : ℝ) ^ (N - 1) : ℝ) : ℂ) by push_cast; rfl]
      exact isQuEraModelOp_smul_pauliZAt _ ⟨N - 2, by omega⟩
    · rw [show (g : ℂ) * (((N : ℝ) - 2 : ℝ) : ℂ) =
          ((g * ((N : ℝ) - 2) : ℝ) : ℂ) by push_cast; rfl]
      exact isQuEraModelOp_smul_one _
  refine isQuEraModelOp_add hpen ?_
  rw [(chainNegLaplacian_antiferro hN one_ne_zero).2.1, sub_eq_add_neg]
  refine isQuEraModelOp_add (isQuEraModelOp_add (isQuEraModelOp_add ?_ ?_) ?_)
    (isQuEraModelOp_sum _ _ fun j _ ↦ by
      simpa using isQuEraModelOp_smul_pauliXAt 1 j)
  · by_cases he : N % 2 = 0
    · simp only [he, ↓reduceIte]; simpa using isQuEraModelOp_smul_one (q := N - 1) (-1)
    · simp [he, isQuEraModelOp_zero]
  · simpa using hnum (-1) ⟨0, by omega⟩
  · exact hnum ((-1 : ℝ) ^ N) ⟨N - 2, by omega⟩

/-- Summary of `tab:reg_resource` (`appendix.tex:902-928`): all four `d`-dimensional regular
lattice Hamiltonian embeddings of `graphNegLaplacian (regLatticeGraph d N)` (`N ≥ 2`), with exact
2-local Pauli operator counts, Pauli weights `≤ 2`, and `IsIonQModelOp` / `IsQuEraModelOp`. -/
theorem regLattice_tab_resources {N : ℕ} (hN : 2 ≤ N) (d : ℕ) {g : ℝ} (hg : g ≠ 0) :
    let L1 := graphNegLaplacian (SimpleGraph.pathGraph N)
    let Ld := graphNegLaplacian (regLatticeGraph d N)
    let Hun := tensorSumQubit d ((g : ℂ) • unaryHpenShift N + unaryQ L1)
    let Haf := tensorSumQubit d ((g : ℂ) • antiferroHpenShift N + antiferroQ L1)
    let Hohp := tensorSumQubit d ((g : ℂ) • oneHotHpenGround N + oneHotQ L1)
    let Hohf := tensorSumQubit d (oneHotPenFreeH L1)
    (twoLocalPauliCount Hun = d * (N - 2) ∧ HasMaxPauliWeight 2 Hun ∧
      ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
        η ≤ d * C₁ / g' ∧ ε ≤ d * (C₂ * ‖(1 - unaryIsometry N * (unaryIsometry N)ᴴ) *
          unaryQ L1 * (unaryIsometry N * (unaryIsometry N)ᴴ)‖ / g') ∧
        IsEmbeddingWith ((N - 1) * d) η ε
          (tensorSumQubit d ((g' : ℂ) • unaryHpenShift N + unaryQ L1)) Ld
          (kronIsometryPow d (unaryIsometry N)) U) ∧
    (twoLocalPauliCount Haf = d * (N - 2) ∧ HasMaxPauliWeight 2 Haf ∧
      (0 ≤ g → IsQuEraModelOp Haf) ∧
      ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
        η ≤ d * C₁ / g' ∧ ε ≤ d * (C₂ * ‖(1 - antiferroIsometry N * (antiferroIsometry N)ᴴ) *
          antiferroQ L1 * (antiferroIsometry N * (antiferroIsometry N)ᴴ)‖ / g') ∧
        IsEmbeddingWith ((N - 1) * d) η ε
          (tensorSumQubit d ((g' : ℂ) • antiferroHpenShift N + antiferroQ L1)) Ld
          (kronIsometryPow d (antiferroIsometry N)) U) ∧
    (twoLocalPauliCount Hohp = d * ((N - 1) * (N + 2) / 2) ∧ HasMaxPauliWeight 2 Hohp ∧
      ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
        η ≤ d * C₁ / g' ∧ ε ≤ d * (C₂ * ‖(1 - oneHotIsometry N * (oneHotIsometry N)ᴴ) *
          oneHotQ L1 * (oneHotIsometry N * (oneHotIsometry N)ᴴ)‖ / g') ∧
        IsEmbeddingWith (N * d) η ε
          (tensorSumQubit d ((g' : ℂ) • oneHotHpenGround N + oneHotQ L1)) Ld
          (kronIsometryPow d (oneHotIsometry N)) U) ∧
    (twoLocalPauliCount Hohf = 2 * d * (N - 1) ∧ HasMaxPauliWeight 2 Hohf ∧
      IsIonQModelOp Hohf ∧
      IsEmbeddingWith (N * d) 0 0 Hohf Ld (kronIsometryPow d (oneHotIsometry N))
        (kronQubitPow d 1)) := by
  intro L1 Ld Hun Haf Hohp Hohf
  have hun1 := chainNegLaplacian_unary hN hg
  have haf1 := chainNegLaplacian_antiferro hN hg
  have hed := pathGraph_edgeFinset_card (by omega : 1 ≤ N)
  have hp_un : HasMaxPauliWeight 2 ((g : ℂ) • unaryHpenShift N + unaryQ L1) :=
    hasMaxPauliWeight_add (hasMaxPauliWeight_smul g (by
      rw [unaryHpenShift_def]; simp only [hN, ↓reduceIte]
      exact hasMaxPauliWeight_add (hasMaxPauliWeight_unaryHpen N)
        (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2))))
      (hasMaxPauliWeight_mono (by omega)
        (hasMaxPauliWeight_unaryQ_of_bound (chainNegLaplacian_isBandMatrix_one N)))
  have hp_af : HasMaxPauliWeight 2 ((g : ℂ) • antiferroHpenShift N + antiferroQ L1) :=
    hasMaxPauliWeight_add (hasMaxPauliWeight_smul g (by
      rw [antiferroHpenShift_def]; simp only [hN, ↓reduceIte]
      exact hasMaxPauliWeight_add (hasMaxPauliWeight_antiferroHpen N)
        (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2))))
      (hasMaxPauliWeight_mono (by omega)
        (hasMaxPauliWeight_antiferroQ_of_bound (chainNegLaplacian_isBandMatrix_one N)))
  have hp_ohp : HasMaxPauliWeight 2 ((g : ℂ) • oneHotHpenGround N + oneHotQ L1) :=
    (oneHot_embedding_pauliWeight g (isHermitian_graphNegLaplacian _)).2.1
  have hohp_cnt : twoLocalPauliCount ((g : ℂ) • oneHotHpenGround N + oneHotQ L1) =
      (N - 1) * (N + 2) / 2 := by
    rw [twoLocalPauliCount_oneHot_graphNegLaplacian _ hg, hed,
      show (N - 1) * (N + 2) = N * (N - 1) + 2 * (N - 1) by ring,
      Nat.add_mul_div_left _ _ zero_lt_two]
  have hohf_cnt : twoLocalPauliCount (oneHotPenFreeH L1) = 2 * (N - 1) := by
    rw [twoLocalPauliCount_oneHotPenFree_graphNegLaplacian, hed]
  obtain ⟨g₁, C₁₁, C₂₁, hg₁, hC₁₁, hC₂₁, ha₁⟩ := hun1.2.2.2
  obtain ⟨g₂, C₁₂, C₂₂, hg₂, hC₁₂, hC₂₂, ha₂⟩ := haf1.2.2.2.2
  obtain ⟨hHpen, hPH, hgap⟩ := oneHotHpenGround_data N
  obtain ⟨g₃, C₁₃, C₂₃, hg₃, hC₁₃, hC₂₃, ha₃⟩ := pert_asymp_exists (isIsometry_oneHotIsometry N)
    (isHermitian_oneHotQ L1) hHpen hPH (oneHotQ_compress_eq (isHermitian_graphNegLaplacian _))
    (by norm_num) hgap
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [twoLocalPauliCount_tensorSumQubit, hun1.2.2.1],
      hasMaxPauliWeight_tensorSumQubit d hp_un, g₁, C₁₁, C₂₁, hg₁, hC₁₁, hC₂₁, fun g' hg' ↦ ?_⟩
    obtain ⟨η, ε, U, hη, hε, hEmb⟩ := ha₁ g' hg'
    refine ⟨d * η, d * ε, kronQubitPow d U, ?_, mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg d),
      tensorSumQubit_isEmbeddingWith_regLattice hEmb d⟩
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg d)
  · refine ⟨by rw [twoLocalPauliCount_tensorSumQubit, haf1.2.2.2.1],
      hasMaxPauliWeight_tensorSumQubit d hp_af,
      fun hg0 ↦ isQuEraModelOp_tensorSumQubit d (isQuEraModelOp_antiferro_chain hN hg0),
      g₂, C₁₂, C₂₂, hg₂, hC₁₂, hC₂₂, fun g' hg' ↦ ?_⟩
    obtain ⟨η, ε, U, hη, hε, hEmb⟩ := ha₂ g' hg'
    refine ⟨d * η, d * ε, kronQubitPow d U, ?_, mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg d),
      tensorSumQubit_isEmbeddingWith_regLattice hEmb d⟩
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg d)
  · refine ⟨by rw [twoLocalPauliCount_tensorSumQubit, hohp_cnt],
      hasMaxPauliWeight_tensorSumQubit d hp_ohp, g₃, C₁₃, C₂₃, hg₃, hC₁₃, hC₂₃, fun g' hg' ↦ ?_⟩
    obtain ⟨η, ε, U, hη, hε, hEmb⟩ := ha₃ g' hg'
    refine ⟨d * η, d * ε, kronQubitPow d U, ?_, mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg d),
      tensorSumQubit_isEmbeddingWith_regLattice hEmb d⟩
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg d)
  · refine ⟨by rw [twoLocalPauliCount_tensorSumQubit, hohf_cnt]; ring,
      hasMaxPauliWeight_tensorSumQubit d (hasMaxPauliWeight_oneHotPenFreeH L1),
      isIonQModelOp_tensorSumQubit d (isIonQModelOp_oneHotPenFreeH L1), ?_⟩
    simpa only [mul_zero] using tensorSumQubit_isEmbeddingWith_regLattice
      (oneHotPenFreeH_isEmbeddingWith (isHermitian_graphNegLaplacian _)) d

/-- Summary of `tab:prd_resource` (`appendix.tex:955-983`): periodic `d`-dimensional lattice
embeddings (omitting the `-2d I` global shift per `appendix.tex:955`) for circulant unary/
antiferromagnetic (`m ≥ 3` vs. penalty-free `m = 2`) and one-hot (`N ≥ 3`) schemes. -/
theorem prdLattice_tab_resources (d : ℕ) {g : ℝ} (hg : g ≠ 0) :
    (∀ {m : ℕ}, 3 ≤ m →
      let Ad := (prdLatticeGraph d (2 * m)).adjMatrix ℂ
      let Hcu := tensorSumQubit d ((g : ℂ) • circUnaryHpenShift m + circUnaryQ m)
      let Hca := tensorSumQubit d ((g : ℂ) • circAntiferroHpenShift m + circAntiferroQ m)
      (twoLocalPauliCount Hcu = d * m ∧ HasMaxPauliWeight 2 Hcu ∧
        ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
          η ≤ d * C₁ / g' ∧ ε ≤ d * (C₂ * ‖(1 - circUnaryIsometry m * (circUnaryIsometry m)ᴴ) *
            circUnaryQ m * (circUnaryIsometry m * (circUnaryIsometry m)ᴴ)‖ / g') ∧
          IsEmbeddingWith (m * d) η ε
            (tensorSumQubit d ((g' : ℂ) • circUnaryHpenShift m + circUnaryQ m)) Ad
            (kronIsometryPow d (circUnaryIsometry m)) U) ∧
      (twoLocalPauliCount Hca = d * m ∧ HasMaxPauliWeight 2 Hca ∧
        ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
          η ≤ d * C₁ / g' ∧
          ε ≤ d * (C₂ * ‖(1 - circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ) *
            circAntiferroQ m * (circAntiferroIsometry m * (circAntiferroIsometry m)ᴴ)‖ / g') ∧
          IsEmbeddingWith (m * d) η ε
            (tensorSumQubit d ((g' : ℂ) • circAntiferroHpenShift m + circAntiferroQ m)) Ad
            (kronIsometryPow d (circAntiferroIsometry m)) U)) ∧
    (twoLocalPauliCount (tensorSumQubit d (circUnaryQ 2)) = 0 ∧
      IsEmbeddingWith (2 * d) 0 0 (tensorSumQubit d (circUnaryQ 2))
        ((prdLatticeGraph d 4).adjMatrix ℂ) (kronIsometryPow d (circUnaryIsometry 2))
        (kronQubitPow d 1)) ∧
    (∀ {N : ℕ}, 3 ≤ N →
      let A1 := (SimpleGraph.cycleGraph N).adjMatrix ℂ
      let Ad := (prdLatticeGraph d N).adjMatrix ℂ
      let Hohp := tensorSumQubit d ((g : ℂ) • oneHotHpenGround N + oneHotQ A1)
      let Hohf := tensorSumQubit d (oneHotPenFreeH A1)
      (twoLocalPauliCount Hohp = d * (N * (N + 1) / 2) ∧ HasMaxPauliWeight 2 Hohp ∧
        ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' → ∃ η ε U,
          η ≤ d * C₁ / g' ∧ ε ≤ d * (C₂ * ‖(1 - oneHotIsometry N * (oneHotIsometry N)ᴴ) *
            oneHotQ A1 * (oneHotIsometry N * (oneHotIsometry N)ᴴ)‖ / g') ∧
          IsEmbeddingWith (N * d) η ε
            (tensorSumQubit d ((g' : ℂ) • oneHotHpenGround N + oneHotQ A1)) Ad
            (kronIsometryPow d (oneHotIsometry N)) U) ∧
      (twoLocalPauliCount Hohf = 2 * d * N ∧ HasMaxPauliWeight 2 Hohf ∧ IsIonQModelOp Hohf ∧
        IsEmbeddingWith (N * d) 0 0 Hohf Ad (kronIsometryPow d (oneHotIsometry N))
          (kronQubitPow d 1))) := by
  refine ⟨fun {m} hm ↦ ?_, ?_, fun {N} hN ↦ ?_⟩
  · have hcu_cnt : twoLocalPauliCount ((g : ℂ) • circUnaryHpenShift m + circUnaryQ m) = m := by
      refine circ_cycle_twoLocalCount hm (-1) 1 hg (by norm_num) (by norm_num)
        ((((m : ℝ) - 2 : ℝ) : ℂ) • (1 : QubitOp m)) (circUnaryQ m) (circUnaryHpenShift m)
        (hasMaxPauliWeight_circUnaryQ m) (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 1)) ?_
      rw [circUnaryHpenShift_def]; simp only [hm, ↓reduceIte, circUnaryHpen_def,
        show 2 ≤ m by omega, ↓reduceDIte, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
        one_smul]
      abel
    have hca_cnt : twoLocalPauliCount
        ((g : ℂ) • circAntiferroHpenShift m + circAntiferroQ m) = m := by
      refine circ_cycle_twoLocalCount hm 1 (-(-1 : ℝ) ^ m) hg one_ne_zero
        (neg_ne_zero.mpr (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)))
        ((((m : ℝ) - 2 : ℝ) : ℂ) • (1 : QubitOp m)) (circAntiferroQ m) (circAntiferroHpenShift m)
        (hasMaxPauliWeight_circAntiferroQ m) (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 1)) ?_
      rw [circAntiferroHpenShift_def]; simp only [hm, ↓reduceIte, circAntiferroHpen_def,
        show 2 ≤ m by omega, ↓reduceDIte, Complex.ofReal_one, one_smul, Complex.ofReal_neg,
        Complex.ofReal_pow, neg_smul]
      rw [sub_eq_add_neg]; abel
    have hp_cu : HasMaxPauliWeight 2 ((g : ℂ) • circUnaryHpenShift m + circUnaryQ m) :=
      hasMaxPauliWeight_add (hasMaxPauliWeight_smul g (by
        rw [circUnaryHpenShift_def]; simp only [hm, ↓reduceIte]
        exact hasMaxPauliWeight_add (hasMaxPauliWeight_circUnaryHpen m)
          (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2))))
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circUnaryQ m))
    have hp_ca : HasMaxPauliWeight 2 ((g : ℂ) • circAntiferroHpenShift m + circAntiferroQ m) :=
      hasMaxPauliWeight_add (hasMaxPauliWeight_smul g (by
        rw [circAntiferroHpenShift_def]; simp only [hm, ↓reduceIte]
        exact hasMaxPauliWeight_add (hasMaxPauliWeight_circAntiferroHpen m)
          (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2))))
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circAntiferroQ m))
    obtain ⟨hH1, hP1, hG1⟩ := circUnaryHpenShift_data hm
    obtain ⟨g₁, C₁₁, C₂₁, hg₁, hC₁₁, hC₂₁, ha₁⟩ := pert_asymp_exists
      (isIsometry_circUnaryIsometry m) (isHermitian_circUnaryQ m) hH1 hP1
      (circUnaryQ_compress_eq (by omega)) (show (0 : ℝ) < 4 by norm_num) hG1
    obtain ⟨hH2, hP2, hG2⟩ := circAntiferroHpenShift_data hm
    obtain ⟨g₂, C₁₂, C₂₂, hg₂, hC₁₂, hC₂₂, ha₂⟩ := pert_asymp_exists
      (isIsometry_circAntiferroIsometry m) (isHermitian_circAntiferroQ m) hH2 hP2
      (circAntiferroQ_compress_eq (by omega)) (show (0 : ℝ) < 4 by norm_num) hG2
    refine ⟨⟨by rw [twoLocalPauliCount_tensorSumQubit, hcu_cnt],
        hasMaxPauliWeight_tensorSumQubit d hp_cu, g₁, C₁₁, C₂₁, hg₁, hC₁₁, hC₂₁, fun g' hg' ↦ ?_⟩,
      ⟨by rw [twoLocalPauliCount_tensorSumQubit, hca_cnt],
        hasMaxPauliWeight_tensorSumQubit d hp_ca, g₂, C₁₂, C₂₂, hg₂, hC₁₂, hC₂₂, fun g' hg' ↦ ?_⟩⟩
    · obtain ⟨η, ε, U, hη, hε, hEmb⟩ := ha₁ g' hg'
      refine ⟨d * η, d * ε, kronQubitPow d U, ?_, mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg d),
        tensorSumQubit_isEmbeddingWith_prdLattice_adj hEmb d⟩
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg d)
    · obtain ⟨η, ε, U, hη, hε, hEmb⟩ := ha₂ g' hg'
      refine ⟨d * η, d * ε, kronQubitPow d U, ?_, mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg d),
        tensorSumQubit_isEmbeddingWith_prdLattice_adj hEmb d⟩
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg d)
  · have hcu2 : twoLocalPauliCount (circUnaryQ 2) = 0 :=
      twoLocalPauliCount_of_hasMaxPauliWeight_le_one (hasMaxPauliWeight_circUnaryQ 2)
    have hbd2 : IsBlockDiag (circUnaryIsometry 2 * (circUnaryIsometry 2)ᴴ) (circUnaryQ 2) := by
      have hsurj : Function.Surjective (circUnaryCode 2) :=
        ((Fintype.bijective_iff_injective_and_card (circUnaryCode 2)).mpr
          ⟨circUnaryCode_injective 2, by decide⟩).2
      have hP1 : circUnaryIsometry 2 * (circUnaryIsometry 2)ᴴ = 1 := by
        ext σ τ; rw [circUnaryIsometry_def, basisLift_proj_apply (circUnaryCode_injective 2),
          Matrix.one_apply]
        simp [hsurj.range_eq]
      rw [isBlockDiag_def, hP1]; simp [sub_self]
    have hEmb2 : IsEmbeddingWith 2 0 0 (circUnaryQ 2) ((SimpleGraph.cycleGraph 4).adjMatrix ℂ)
        (circUnaryIsometry 2) 1 :=
      isEmbeddingWith_exact (isIsometry_circUnaryIsometry 2) hbd2 (circUnaryQ_compress_eq le_rfl)
    refine ⟨by rw [twoLocalPauliCount_tensorSumQubit, hcu2, mul_zero], ?_⟩
    simpa only [mul_zero] using tensorSumQubit_isEmbeddingWith_prdLattice_adj hEmb2 d
  · intro A1 Ad Hohp Hohf
    have hed := cycleGraph_edgeFinset_card hN
    have hp_ohp : HasMaxPauliWeight 2 ((g : ℂ) • oneHotHpenGround N + oneHotQ A1) :=
      (oneHot_embedding_pauliWeight g ((SimpleGraph.cycleGraph N).isHermitian_adjMatrix ℂ)).2.1
    have hohp_cnt : twoLocalPauliCount ((g : ℂ) • oneHotHpenGround N + oneHotQ A1) =
        N * (N + 1) / 2 := by
      rw [twoLocalPauliCount_oneHot_adj _ hg, hed, tri_add_self]
    have hohf_cnt : twoLocalPauliCount (oneHotPenFreeH A1) = 2 * N := by
      rw [twoLocalPauliCount_oneHotPenFree_adj, hed]
    obtain ⟨hHpen, hPH, hgap⟩ := oneHotHpenGround_data N
    obtain ⟨g₃, C₁₃, C₂₃, hg₃, hC₁₃, hC₂₃, ha₃⟩ := pert_asymp_exists (isIsometry_oneHotIsometry N)
      (isHermitian_oneHotQ A1) hHpen hPH
      (oneHotQ_compress_eq ((SimpleGraph.cycleGraph N).isHermitian_adjMatrix ℂ)) (by norm_num) hgap
    refine ⟨⟨by rw [twoLocalPauliCount_tensorSumQubit, hohp_cnt],
        hasMaxPauliWeight_tensorSumQubit d hp_ohp, g₃, C₁₃, C₂₃, hg₃, hC₁₃, hC₂₃, fun g' hg' ↦ ?_⟩,
      ⟨by rw [twoLocalPauliCount_tensorSumQubit, hohf_cnt]; ring,
        hasMaxPauliWeight_tensorSumQubit d (hasMaxPauliWeight_oneHotPenFreeH A1),
        isIonQModelOp_tensorSumQubit d (isIonQModelOp_oneHotPenFreeH A1), ?_⟩⟩
    · obtain ⟨η, ε, U, hη, hε, hEmb⟩ := ha₃ g' hg'
      refine ⟨d * η, d * ε, kronQubitPow d U, ?_, mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg d),
        tensorSumQubit_isEmbeddingWith_prdLattice_adj hEmb d⟩
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg d)
    · simpa only [mul_zero] using tensorSumQubit_isEmbeddingWith_prdLattice_adj
        (oneHotPenFreeH_isEmbeddingWith ((SimpleGraph.cycleGraph N).isHermitian_adjMatrix ℂ)) d

/-- IonQ Aria-1 1D `N = 15, r = 5` two-qubit gate counts (`140` for chain, `150` for cycle,
`appendix.tex:988-994`). -/
theorem ionq_1d_lattice_r5_gate_counts :
    let Hchain := oneHotPenFreeH ((SimpleGraph.pathGraph 15).adjMatrix ℂ)
    let Hcycle := oneHotPenFreeH ((SimpleGraph.cycleGraph 15).adjMatrix ℂ)
    IsEmbeddingWith 15 0 0 Hchain ((SimpleGraph.pathGraph 15).adjMatrix ℂ) (oneHotIsometry 15) 1 ∧
    IsEmbeddingWith 15 0 0 Hcycle ((SimpleGraph.cycleGraph 15).adjMatrix ℂ)
      (oneHotIsometry 15) 1 ∧
    IsIonQModelOp Hchain ∧ IsIonQModelOp Hcycle ∧
    5 * twoLocalPauliCount Hchain = 140 ∧ 5 * twoLocalPauliCount Hcycle = 150 := by
  refine ⟨oneHotPenFreeH_isEmbeddingWith ((SimpleGraph.pathGraph 15).isHermitian_adjMatrix ℂ),
    oneHotPenFreeH_isEmbeddingWith ((SimpleGraph.cycleGraph 15).isHermitian_adjMatrix ℂ),
    isIonQModelOp_oneHotPenFreeH _, isIonQModelOp_oneHotPenFreeH _, ?_, ?_⟩
  · rw [twoLocalPauliCount_oneHotPenFree_adj, pathGraph_edgeFinset_card (by omega)]
  · rw [twoLocalPauliCount_oneHotPenFree_adj, cycleGraph_edgeFinset_card (by omega)]

end

end Papers.arxiv_2401_08550
