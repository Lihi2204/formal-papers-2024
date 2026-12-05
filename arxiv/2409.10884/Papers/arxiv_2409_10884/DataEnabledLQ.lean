module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10884.BehavioralLTI

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Offline Data Matrix Partitioning, Data-Enabled LQ Control, and Non-Vacuity Witnesses

This module formalizes in Lean with standard axioms the partitioned offline data matrix
$H_{T_{\mathrm{ini}} + N}(w^d) = \mathrm{col}(U_p, Y_p, U_f, Y_f)$, rank invariance and
behavioral representation equivalence (Proposition 1), finite-horizon model-based ($\mathbf{P}_0$)
and data-enabled ($\mathbf{P}_1$) LQ optimal control, optimality equivalence (Proposition 2),
scaling-invariant parameter set $\Theta$, and concrete $n = 1, 2$ minimal-realization
non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2409_10884.hankelUp`, `Papers.arxiv_2409_10884.hankelUf`,
  `Papers.arxiv_2409_10884.hankelYp`, `Papers.arxiv_2409_10884.hankelYf`,
  `Papers.arxiv_2409_10884.hankelWp`, `Papers.arxiv_2409_10884.hankelPastFutureInput`,
  `Papers.arxiv_2409_10884.offlineDataMatrix`, `Papers.arxiv_2409_10884.splitStack`:
  partitioned offline data matrix blocks and stacked trajectory vector.
- `Papers.arxiv_2409_10884.rank_offlineDataMatrix`,
  `Papers.arxiv_2409_10884.offlineDataMatrix_representation_iff`,
  `Papers.arxiv_2409_10884.offlineDataMatrix_representation_of_max_le`: rank preservation and
  generalized PE representation equivalence (Proposition 1).
- `Papers.arxiv_2409_10884.forwardLQCost`, `Papers.arxiv_2409_10884.IsForwardLQOptimal`,
  `Papers.arxiv_2409_10884.existsUnique_forwardLQOptimal`: model-based forward LQ control
  problem ($\mathbf{P}_0$) and existence/uniqueness of its solution.
- `Papers.arxiv_2409_10884.blockDiagWeight`, `Papers.arxiv_2409_10884.dataEnabledLQCost`,
  `Papers.arxiv_2409_10884.IsDataEnabledLQOptimal`,
  `Papers.arxiv_2409_10884.dataEnabledLQOptimal_of_forwardLQOptimal`,
  `Papers.arxiv_2409_10884.eq_suffix_of_dataEnabledLQOptimal`: data-enabled LQ problem
  ($\mathbf{P}_1$) and optimality equivalence with $\mathbf{P}_0$ (Proposition 2).
- `Papers.arxiv_2409_10884.scalingInvariantSet`,
  `Papers.arxiv_2409_10884.exists_minimal_fin_one_pe_witness`,
  `Papers.arxiv_2409_10884.exists_minimal_fin_two_pe_witness`: scaling-invariant set $\Theta$
  and concrete $n = 1, 2$ minimal-realization PE witnesses.

## Source correspondence

Corresponds to `main.tex` (lines 175-215, 290-401):
- `\eqref{model-lq}` ($\mathbf{P}_0$): `forwardLQCost`, `IsForwardLQOptimal`,
  `existsUnique_forwardLQOptimal`.
- Proposition 1: `offlineDataMatrix`, `rank_offlineDataMatrix`,
  `offlineDataMatrix_representation_iff`, `offlineDataMatrix_representation_of_max_le`.
- $\mathbf{P}_1$ and Proposition 2: `dataEnabledLQCost`,
  `IsDataEnabledLQOptimal`, `dataEnabledLQOptimal_of_forwardLQOptimal`,
  `eq_suffix_of_dataEnabledLQOptimal`.
- Definition 2 (`scalingInvariantSet`): `scalingInvariantSet`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_10884

/-! ### 1. Partitioned Offline Data Matrix $H_{T_{\mathrm{ini}} + N}(w^d)$ and Proposition 1 -/

/-- Past-input block $U_p \in \mathbb{R}^{(T_{\mathrm{ini}} m) \times (T - T_{\mathrm{ini}} - N +
1)}$ of $\mathcal{H}_{T_{\mathrm{ini}} + N}(u^d)$. -/
def hankelUp {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ) :
    Matrix (Fin Tini × Fin m) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.of fun q j ↦ inputHankel (Tini + N) T hLT u_d (Fin.castAdd N q.1, q.2) j

/-- Definitional unfolding of `hankelUp`. -/
theorem hankelUp_def {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ) :
    hankelUp Tini N T hLT u_d =
      Matrix.of fun q j ↦ inputHankel (Tini + N) T hLT u_d (Fin.castAdd N q.1, q.2) j := rfl

/-- Entrywise evaluation of `hankelUp`. -/
@[simp, grind =]
theorem hankelUp_apply {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (q : Fin Tini × Fin m) (j : Fin (T - (Tini + N) + 1)) :
    hankelUp Tini N T hLT u_d q j = u_d ⟨q.1.1 + j.1, by omega⟩ q.2 := rfl

/-- Future-input block $U_f \in \mathbb{R}^{(N m) \times (T - T_{\mathrm{ini}} - N + 1)}$ of
$\mathcal{H}_{T_{\mathrm{ini}} + N}(u^d)$. -/
def hankelUf {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ) :
    Matrix (Fin N × Fin m) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.of fun q j ↦ inputHankel (Tini + N) T hLT u_d (Fin.natAdd Tini q.1, q.2) j

/-- Definitional unfolding of `hankelUf`. -/
theorem hankelUf_def {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ) :
    hankelUf Tini N T hLT u_d =
      Matrix.of fun q j ↦ inputHankel (Tini + N) T hLT u_d (Fin.natAdd Tini q.1, q.2) j := rfl

/-- Entrywise evaluation of `hankelUf`. -/
@[simp, grind =]
theorem hankelUf_apply {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (q : Fin N × Fin m) (j : Fin (T - (Tini + N) + 1)) :
    hankelUf Tini N T hLT u_d q j = u_d ⟨Tini + q.1.1 + j.1, by omega⟩ q.2 := rfl

/-- Past-output block $Y_p \in \mathbb{R}^{(T_{\mathrm{ini}} p) \times (T - T_{\mathrm{ini}} - N +
1)}$ of $\mathcal{H}_{T_{\mathrm{ini}} + N}(y^d)$. -/
def hankelYp {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (y_d : Fin T → Fin p → ℝ) :
    Matrix (Fin Tini × Fin p) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.of fun q j ↦ outputHankel (Tini + N) T hLT y_d (Fin.castAdd N q.1, q.2) j

/-- Definitional unfolding of `hankelYp`. -/
theorem hankelYp_def {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (y_d : Fin T → Fin p → ℝ) :
    hankelYp Tini N T hLT y_d =
      Matrix.of fun q j ↦ outputHankel (Tini + N) T hLT y_d (Fin.castAdd N q.1, q.2) j := rfl

/-- Entrywise evaluation of `hankelYp`. -/
@[simp, grind =]
theorem hankelYp_apply {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (y_d : Fin T → Fin p → ℝ)
    (q : Fin Tini × Fin p) (j : Fin (T - (Tini + N) + 1)) :
    hankelYp Tini N T hLT y_d q j = y_d ⟨q.1.1 + j.1, by omega⟩ q.2 := rfl

/-- Future-output block $Y_f \in \mathbb{R}^{(N p) \times (T - T_{\mathrm{ini}} - N + 1)}$ of
$\mathcal{H}_{T_{\mathrm{ini}} + N}(y^d)$. -/
def hankelYf {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (y_d : Fin T → Fin p → ℝ) :
    Matrix (Fin N × Fin p) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.of fun q j ↦ outputHankel (Tini + N) T hLT y_d (Fin.natAdd Tini q.1, q.2) j

/-- Definitional unfolding of `hankelYf`. -/
theorem hankelYf_def {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (y_d : Fin T → Fin p → ℝ) :
    hankelYf Tini N T hLT y_d =
      Matrix.of fun q j ↦ outputHankel (Tini + N) T hLT y_d (Fin.natAdd Tini q.1, q.2) j := rfl

/-- Entrywise evaluation of `hankelYf`. -/
@[simp, grind =]
theorem hankelYf_apply {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (y_d : Fin T → Fin p → ℝ)
    (q : Fin N × Fin p) (j : Fin (T - (Tini + N) + 1)) :
    hankelYf Tini N T hLT y_d q j = y_d ⟨Tini + q.1.1 + j.1, by omega⟩ q.2 := rfl

/-- Past input-output data block $w_p = \mathrm{col}(U_p, Y_p)$. -/
def hankelWp {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    Matrix ((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.fromRows (hankelUp Tini N T hLT u_d) (hankelYp Tini N T hLT y_d)

/-- Definitional unfolding of `hankelWp`. -/
theorem hankelWp_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    hankelWp Tini N T hLT u_d y_d =
      Matrix.fromRows (hankelUp Tini N T hLT u_d) (hankelYp Tini N T hLT y_d) := rfl

/-- Past trajectory plus future input matrix $\mathrm{col}(U_p, Y_p, U_f)$ used as the predictor
constraint block in simplified data-driven IOC. -/
def hankelPastFutureInput {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    Matrix (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m))
      (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.fromRows (hankelWp Tini N T hLT u_d y_d) (hankelUf Tini N T hLT u_d)

/-- Definitional unfolding of `hankelPastFutureInput`. -/
theorem hankelPastFutureInput_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    hankelPastFutureInput Tini N T hLT u_d y_d =
      Matrix.fromRows (hankelWp Tini N T hLT u_d y_d) (hankelUf Tini N T hLT u_d) := rfl

/-- Offline data matrix $H_{T_{\mathrm{ini}} + N}(w^d) = \mathrm{col}(U_p, Y_p, U_f, Y_f)$,
row-permutation equivalent to $\mathcal{H}_{T_{\mathrm{ini}} + N}(w^d)$. -/
def offlineDataMatrix {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    Matrix ((((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p))
      (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.fromRows (hankelPastFutureInput Tini N T hLT u_d y_d) (hankelYf Tini N T hLT y_d)

/-- Definitional unfolding of `offlineDataMatrix`. -/
theorem offlineDataMatrix_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    offlineDataMatrix Tini N T hLT u_d y_d =
      Matrix.fromRows (hankelPastFutureInput Tini N T hLT u_d y_d)
        (hankelYf Tini N T hLT y_d) := rfl

/-- Partitioned stacked vector $\mathrm{col}(u_{\mathrm{ini}}, y_{\mathrm{ini}}, u, y)$ matching
the row index type of `offlineDataMatrix`. -/
def splitStack {Tini N m p : ℕ} (u_ini : Fin Tini → Fin m → ℝ)
    (y_ini : Fin Tini → Fin p → ℝ) (u : Fin N → Fin m → ℝ) (y : Fin N → Fin p → ℝ) :
    (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p) → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (stackSeq u_ini) (stackSeq y_ini)) (stackSeq u)) (stackSeq y)

/-- Definitional unfolding of `splitStack`. -/
theorem splitStack_def {Tini N m p : ℕ} (u_ini : Fin Tini → Fin m → ℝ)
    (y_ini : Fin Tini → Fin p → ℝ) (u : Fin N → Fin m → ℝ) (y : Fin N → Fin p → ℝ) :
    splitStack u_ini y_ini u y =
      Sum.elim (Sum.elim (Sum.elim (stackSeq u_ini) (stackSeq y_ini)) (stackSeq u))
        (stackSeq y) := rfl

/-- Row-index equivalence between the partitioned offline data matrix and the interleaved Hankel
matrix $\mathcal{H}_{T_{\mathrm{ini}} + N}(w^d)$. -/
def offlineDataRowEquiv (Tini N m p : ℕ) :
    ((((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p)) ≃
      (Fin (Tini + N) × (Fin m ⊕ Fin p)) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl q)) => (Fin.castAdd N q.1, Sum.inl q.2)
    | Sum.inl (Sum.inl (Sum.inr q)) => (Fin.castAdd N q.1, Sum.inr q.2)
    | Sum.inl (Sum.inr q) => (Fin.natAdd Tini q.1, Sum.inl q.2)
    | Sum.inr q => (Fin.natAdd Tini q.1, Sum.inr q.2)
  invFun := fun ⟨t, s⟩ ↦ Fin.addCases
    (fun t₁ ↦ Sum.elim (fun i ↦ Sum.inl (Sum.inl (Sum.inl (t₁, i))))
      (fun j ↦ Sum.inl (Sum.inl (Sum.inr (t₁, j)))) s)
    (fun t₂ ↦ Sum.elim (fun i ↦ Sum.inl (Sum.inr (t₂, i)))
      (fun j ↦ Sum.inr (t₂, j)) s) t
  left_inv x := by
    rcases x with (((⟨t₁, i⟩ | ⟨t₁, j⟩) | ⟨t₂, i⟩) | ⟨t₂, j⟩) <;>
      simp [Fin.addCases_left, Fin.addCases_right]
  right_inv := fun ⟨t, s⟩ ↦ by
    refine Fin.addCases (fun t₁ ↦ ?_) (fun t₂ ↦ ?_) t <;> cases s <;>
      simp [Fin.addCases_left, Fin.addCases_right]

/-- Submatrix identity relating `ioHankel` and `offlineDataMatrix` via `offlineDataRowEquiv`. -/
theorem offlineDataMatrix_eq_submatrix_ioHankel {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    offlineDataMatrix Tini N T hLT u_d y_d =
      (ioHankel (Tini + N) T hLT u_d y_d).submatrix (offlineDataRowEquiv Tini N m p) id := by
  ext r j
  rcases r with (((⟨t₁, i⟩ | ⟨t₁, i⟩) | ⟨t₂, i⟩) | ⟨t₂, i⟩) <;>
    simp [offlineDataMatrix, hankelPastFutureInput, hankelWp, offlineDataRowEquiv,
      Nat.add_assoc]

/-- Transporting `splitStack` along `(offlineDataRowEquiv Tini N m p).symm` gives the interleaved
stacked concatenated trajectory `stackIO (concatSeq u_ini u) (concatSeq y_ini y)`. -/
theorem splitStack_comp_symm {Tini N m p : ℕ} (u_ini : Fin Tini → Fin m → ℝ)
    (y_ini : Fin Tini → Fin p → ℝ) (u : Fin N → Fin m → ℝ) (y : Fin N → Fin p → ℝ) :
    splitStack u_ini y_ini u y ∘ (offlineDataRowEquiv Tini N m p).symm =
      stackIO (concatSeq u_ini u) (concatSeq y_ini y) := by
  ext ⟨t, s⟩
  refine Fin.addCases (fun t₁ ↦ ?_) (fun t₂ ↦ ?_) t <;> cases s <;>
    simp [splitStack, offlineDataRowEquiv, Fin.addCases_left, Fin.addCases_right]

/-- Compatibility of `offlineDataMatrix *ᵥ g` with `ioHankel *ᵥ g` under `offlineDataRowEquiv`. -/
theorem offlineDataMatrix_mulVec_eq {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_ini : Fin Tini → Fin m → ℝ) (y_ini : Fin Tini → Fin p → ℝ)
    (u : Fin N → Fin m → ℝ) (y : Fin N → Fin p → ℝ) (g : Fin (T - (Tini + N) + 1) → ℝ) :
    offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g = splitStack u_ini y_ini u y ↔
      ioHankel (Tini + N) T hLT u_d y_d *ᵥ g =
        stackIO (concatSeq u_ini u) (concatSeq y_ini y) := by
  rw [offlineDataMatrix_eq_submatrix_ioHankel hLT u_d y_d]
  constructor
  · intro h
    ext ⟨t, s⟩
    have hq := congrFun h ((offlineDataRowEquiv Tini N m p).symm (t, s))
    have h1 : ((ioHankel (Tini + N) T hLT u_d y_d).submatrix
        (offlineDataRowEquiv Tini N m p) id *ᵥ g)
        ((offlineDataRowEquiv Tini N m p).symm (t, s)) =
        (ioHankel (Tini + N) T hLT u_d y_d *ᵥ g) (t, s) := by
      simp [Matrix.mulVec, dotProduct]
    have h2 : splitStack u_ini y_ini u y ((offlineDataRowEquiv Tini N m p).symm (t, s)) =
        stackIO (concatSeq u_ini u) (concatSeq y_ini y) (t, s) :=
      congrFun (splitStack_comp_symm u_ini y_ini u y) (t, s)
    rwa [h1, h2] at hq
  · intro h
    ext r
    have hq := congrFun h (offlineDataRowEquiv Tini N m p r)
    have h2 : splitStack u_ini y_ini u y r =
        stackIO (concatSeq u_ini u) (concatSeq y_ini y) (offlineDataRowEquiv Tini N m p r) := by
      have hc := congrFun (splitStack_comp_symm u_ini y_ini u y) (offlineDataRowEquiv Tini N m p r)
      simpa [Equiv.symm_apply_apply] using hc
    simpa [Matrix.mulVec, dotProduct, h2] using hq

/-- Rank invariance between `offlineDataMatrix` and `ioHankel`:
$\mathrm{rank}(H_{T_{\mathrm{ini}} + N}(w^d)) = \mathrm{rank}(\mathcal{H}_{T_{\mathrm{ini}} +
N}(w^d))$. -/
theorem rank_offlineDataMatrix {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    (offlineDataMatrix Tini N T hLT u_d y_d).rank =
      (ioHankel (Tini + N) T hLT u_d y_d).rank := by
  rw [offlineDataMatrix_eq_submatrix_ioHankel hLT u_d y_d]
  let e := offlineDataRowEquiv Tini N m p
  let A := ioHankel (Tini + N) T hLT u_d y_d
  have hle₁ : (A.submatrix e id).rank ≤ A.rank := by
    have hlin : (A.submatrix e id).mulVecLin =
        (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap.comp A.mulVecLin := by
      apply LinearMap.ext
      intro v
      ext r
      simp [Matrix.mulVec, dotProduct]
    rw [Matrix.rank, hlin, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hle₂ : A.rank ≤ (A.submatrix e id).rank := by
    have hlin : A.mulVecLin =
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap.comp (A.submatrix e id).mulVecLin := by
      apply LinearMap.ext
      intro v
      ext q
      simp [Matrix.mulVec, dotProduct]
    rw [Matrix.rank, hlin, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  exact le_antisymm hle₁ hle₂

/-- **Generalized PE representation equivalence**: if $(A, C)$
is observable, $(u^d, y^d)$ is a length-$T$ trajectory, $\mathrm{systemLag}\,A\,C \le
T_{\mathrm{ini}} + N \le T$, and $\mathrm{rank}(H_{T_{\mathrm{ini}} + N}(w^d)) =
m(T_{\mathrm{ini}} + N) + n$, then $(u_{\mathrm{ini}} \wedge u, y_{\mathrm{ini}} \wedge y) \in
\mathscr{B}|_{T_{\mathrm{ini}} + N}$ if and only if $\mathrm{splitStack}(u_{\mathrm{ini}},
y_{\mathrm{ini}}, u, y)$ lies in the column space of $H_{T_{\mathrm{ini}} + N}(w^d)$. -/
theorem offlineDataMatrix_representation_iff {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C)
    (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini + N) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    (u_ini : Fin Tini → Fin m → ℝ) (y_ini : Fin Tini → Fin p → ℝ)
    (u : Fin N → Fin m → ℝ) (y : Fin N → Fin p → ℝ) :
    (∃ g : Fin (T - (Tini + N) + 1) → ℝ,
        offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g = splitStack u_ini y_ini u y) ↔
      IsLTITrajectory A B C D (Tini + N) (concatSeq u_ini u) (concatSeq y_ini y) := by
  rw [rank_offlineDataMatrix] at hPE
  have hRange := (generalized_fundamental_lemma hObs hTraj hLag hLT).mpr hPE
  simp_rw [offlineDataMatrix_mulVec_eq]
  rw [← stackIO_mem_ltiBehavior_iff, ← hRange, LinearMap.mem_range]
  rfl

/-- Generalized PE representation equivalence under the horizon bound
$\max(l, n) \le T_{\mathrm{ini}} + N \le T$. -/
theorem offlineDataMatrix_representation_of_max_le {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C)
    (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hMax : max (systemLag A C) n ≤ Tini + N) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    (u_ini : Fin Tini → Fin m → ℝ) (y_ini : Fin Tini → Fin p → ℝ)
    (u : Fin N → Fin m → ℝ) (y : Fin N → Fin p → ℝ) :
    (∃ g : Fin (T - (Tini + N) + 1) → ℝ,
        offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g = splitStack u_ini y_ini u y) ↔
      IsLTITrajectory A B C D (Tini + N) (concatSeq u_ini u) (concatSeq y_ini y) :=
  offlineDataMatrix_representation_iff hObs hTraj ((le_max_left _ _).trans hMax) hLT hPE
    u_ini y_ini u y

/-! ### 2. Forward LQ ($\mathbf{P}_0$), Data-Enabled LQ ($\mathbf{P}_1$), and Scaling Set -/

/-- Finite-horizon forward linear-quadratic cost
$\sum_{k=0}^{N'-1} (y_k^T Q y_k + u_k^T R u_k)$. -/
def forwardLQCost {N' m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin N' → Fin m → ℝ) (y : Fin N' → Fin p → ℝ) : ℝ :=
  ∑ k : Fin N', (dotProduct (y k) (Q *ᵥ y k) + dotProduct (u k) (R *ᵥ u k))

/-- Definitional unfolding of `forwardLQCost`. -/
theorem forwardLQCost_def {N' m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N' → Fin m → ℝ) (y : Fin N' → Fin p → ℝ) :
    forwardLQCost Q R u y =
      ∑ k : Fin N', (dotProduct (y k) (Q *ᵥ y k) + dotProduct (u k) (R *ᵥ u k)) := rfl

/-- Cost splitting along concatenated trajectories of lengths $T_{\mathrm{ini}}$ and $N$. -/
theorem forwardLQCost_concatSeq {Tini N m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u₁ : Fin Tini → Fin m → ℝ) (y₁ : Fin Tini → Fin p → ℝ)
    (u₂ : Fin N → Fin m → ℝ) (y₂ : Fin N → Fin p → ℝ) :
    forwardLQCost Q R (concatSeq u₁ u₂) (concatSeq y₁ y₂) =
      forwardLQCost Q R u₁ y₁ + forwardLQCost Q R u₂ y₂ := by
  simp only [forwardLQCost, Fin.sum_univ_add, concatSeq_castAdd, concatSeq_natAdd]

/-- Optimality predicate for the model-based finite-horizon LQ control problem $\mathbf{P}_0$
from fixed initial state $\bar{x} \in \mathbb{R}^n$. -/
def IsForwardLQOptimal {n m p N' : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x_bar : Fin n → ℝ)
    (u_o : Fin N' → Fin m → ℝ) (y_o : Fin N' → Fin p → ℝ) : Prop :=
  (∀ k : Fin N', y_o k = ltiOutput A B C D x_bar (extendFinSeq u_o) k) ∧
    ∀ u : Fin N' → Fin m → ℝ,
      forwardLQCost Q R u_o y_o ≤
        forwardLQCost Q R u (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u) k)

/-- Definitional unfolding of `IsForwardLQOptimal`. -/
theorem isForwardLQOptimal_def {n m p N' : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x_bar : Fin n → ℝ)
    (u_o : Fin N' → Fin m → ℝ) (y_o : Fin N' → Fin p → ℝ) :
    IsForwardLQOptimal A B C D Q R x_bar u_o y_o =
      ((∀ k : Fin N', y_o k = ltiOutput A B C D x_bar (extendFinSeq u_o) k) ∧
        ∀ u : Fin N' → Fin m → ℝ,
          forwardLQCost Q R u_o y_o ≤
            forwardLQCost Q R u (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u) k)) := rfl

/-- Block-diagonal weighting matrix $\mathrm{diag}(M, \dots, M)$ of horizon $N$ with $k \times k$
blocks $M$. -/
def blockDiagWeight (N : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ :=
  Matrix.of fun q₁ q₂ ↦ if q₁.1 = q₂.1 then M q₁.2 q₂.2 else 0

/-- Definitional unfolding of `blockDiagWeight`. -/
theorem blockDiagWeight_def (N : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    blockDiagWeight N M = Matrix.of fun q₁ q₂ ↦ if q₁.1 = q₂.1 then M q₁.2 q₂.2 else 0 := rfl

/-- Entrywise evaluation of `blockDiagWeight`. -/
@[simp, grind =]
theorem blockDiagWeight_apply (N : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (q₁ q₂ : Fin N × Fin k) :
    blockDiagWeight N M q₁ q₂ = if q₁.1 = q₂.1 then M q₁.2 q₂.2 else 0 := rfl

/-- Symmetry preservation for `blockDiagWeight`. -/
theorem isSymm_blockDiagWeight (N : ℕ) {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) : (blockDiagWeight N M).IsSymm := by
  ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
  simp only [Matrix.transpose_apply, blockDiagWeight_apply]
  by_cases h : t₁ = t₂
  · subst h
    simp [hM.apply i₂ i₁]
  · have h' : t₂ ≠ t₁ := Ne.symm h
    simp [h, h']

/-- Quadratic form evaluation of `blockDiagWeight` as a time sum over $t : \mathrm{Fin}\,N$. -/
theorem dotProduct_blockDiagWeight_mulVec (N : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin N × Fin k → ℝ) :
    dotProduct v (blockDiagWeight N M *ᵥ v) =
      ∑ t : Fin N, dotProduct (unstackSeq v t) (M *ᵥ unstackSeq v t) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiagWeight_apply,
    unstackSeq_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsum : ∀ i : Fin k,
      (∑ x : Fin N, ∑ y : Fin k, (if t = x then M i y else 0) * v (x, y)) =
        ∑ y : Fin k, M i y * v (t, y) := by
    intro i
    have hx : ∀ x : Fin N,
        (∑ y : Fin k, (if t = x then M i y else 0) * v (x, y)) =
          if t = x then ∑ y : Fin k, M i y * v (x, y) else 0 := by
      intro x
      split_ifs <;> simp
    simp_rw [hx]
    simp
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsum i, Finset.mul_sum]

/-- Quadratic form identity on `stackSeq v`. -/
theorem dotProduct_blockDiagWeight_stackSeq (N : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin N → Fin k → ℝ) :
    dotProduct (stackSeq v) (blockDiagWeight N M *ᵥ stackSeq v) =
      ∑ t : Fin N, dotProduct (v t) (M *ᵥ v t) := by
  rw [dotProduct_blockDiagWeight_mulVec, unstackSeq_stackSeq]

/-- Positive semidefiniteness preservation for `blockDiagWeight`. -/
theorem posSemidef_blockDiagWeight (N : ℕ) {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) : (blockDiagWeight N M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_blockDiagWeight N (Matrix.isHermitian_iff_isSymm.mp hM.1)
  · simp only [star_trivial]
    rw [dotProduct_blockDiagWeight_mulVec]
    exact Finset.sum_nonneg fun t _ ↦ by
      simpa using hM.dotProduct_mulVec_nonneg (unstackSeq v t)

/-- Positive definiteness preservation for `blockDiagWeight`. -/
theorem posDef_blockDiagWeight (N : ℕ) {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) : (blockDiagWeight N M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_blockDiagWeight N (Matrix.isHermitian_iff_isSymm.mp hM.1)
  · simp only [star_trivial]
    rw [dotProduct_blockDiagWeight_mulVec]
    have hne : ∃ t : Fin N, unstackSeq v t ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext ⟨t, i⟩
      exact congrFun (hall t) i
    obtain ⟨t₀, ht₀⟩ := hne
    refine Finset.sum_pos' (fun t _ ↦ by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (unstackSeq v t)) ?_
    exact ⟨t₀, Finset.mem_univ t₀, by simpa using hM.dotProduct_mulVec_pos ht₀⟩

/-- Linear map extracting the stacked output trajectory from a stacked input sequence under fixed
initial state $x_0 = 0$: $u \mapsto \mathrm{stackSeq}(k \mapsto C x_k(0, u) + D u_k)$. -/
private def zeroStateOutputMap {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (N' : ℕ) :
    (Fin N' × Fin m → ℝ) →ₗ[ℝ] (Fin N' × Fin p → ℝ) where
  toFun u := stackSeq fun k ↦ ltiOutput A B C D 0 (extendFinSeq (unstackSeq u)) k
  map_add' u v := by
    have hun : unstackSeq (u + v) = unstackSeq u + unstackSeq v := rfl
    ext ⟨k, j⟩
    simp only [stackSeq_apply, hun, extendFinSeq_add, Pi.add_apply]
    simpa using congrFun (ltiOutput_add A B C D 0 0 (extendFinSeq (unstackSeq u))
      (extendFinSeq (unstackSeq v)) k.1) j
  map_smul' c u := by
    have hun : unstackSeq (c • u) = c • unstackSeq u := rfl
    ext ⟨k, j⟩
    simp only [stackSeq_apply, hun, extendFinSeq_smul, Pi.smul_apply, RingHom.id_apply]
    simpa using congrFun (ltiOutput_smul A B C D c 0 (extendFinSeq (unstackSeq u)) k.1) j

/-- Existence and uniqueness of the forward LQ optimal control trajectory `(u_o, y_o)` for
$\mathbf{P}_0$ whenever $Q \succeq 0$ and $R \succ 0$. -/
theorem existsUnique_forwardLQOptimal {n m p N' : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (x_bar : Fin n → ℝ) :
    ∃ u_o : Fin N' → Fin m → ℝ, ∃ y_o : Fin N' → Fin p → ℝ,
      IsForwardLQOptimal A B C D Q R x_bar u_o y_o ∧
        ∀ u₁ y₁, IsForwardLQOptimal A B C D Q R x_bar u₁ y₁ → u₁ = u_o ∧ y₁ = y_o := by
  let Lmap := zeroStateOutputMap A B C D N'
  let M_L : Matrix (Fin N' × Fin p) (Fin N' × Fin m) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) Lmap
  have hM_L : ∀ u : Fin N' × Fin m → ℝ, M_L *ᵥ u = Lmap u := fun u ↦ by
    have hrep := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin N' × Fin m))
      (Pi.basisFun ℝ (Fin N' × Fin p)) Lmap u
    have h1 : ⇑((Pi.basisFun ℝ (Fin N' × Fin m)).repr u) = u := by
      ext x
      simp [Pi.basisFun_repr]
    have h2 : ⇑((Pi.basisFun ℝ (Fin N' × Fin p)).repr (Lmap u)) = Lmap u := by
      ext y
      simp [Pi.basisFun_repr]
    rw [h1, h2] at hrep
    exact hrep
  let y_free : Fin N' × Fin p → ℝ := stackSeq fun k ↦ ltiOutput A B C D x_bar 0 k
  let H : Matrix (Fin N' × Fin m) (Fin N' × Fin m) ℝ :=
    M_Lᵀ * blockDiagWeight N' Q * M_L + blockDiagWeight N' R
  have hQ_blk : (blockDiagWeight N' Q).PosSemidef := posSemidef_blockDiagWeight N' hQ
  have hR_blk : (blockDiagWeight N' R).PosDef := posDef_blockDiagWeight N' hR
  have hH_pd : H.PosDef := by
    have h1 : (M_Lᵀ * blockDiagWeight N' Q * M_L).PosSemidef := by
      simpa using hQ_blk.conjTranspose_mul_mul_same M_L
    exact Matrix.PosDef.of_dotProduct_mulVec_pos
      (h1.isHermitian.add hR_blk.isHermitian) fun v hv ↦ by
        change 0 < dotProduct v ((M_Lᵀ * blockDiagWeight N' Q * M_L + blockDiagWeight N' R) *ᵥ v)
        rw [Matrix.add_mulVec, dotProduct_add]
        have hnn := h1.dotProduct_mulVec_nonneg v
        have hpos := hR_blk.dotProduct_mulVec_pos hv
        simp only [star_trivial] at hnn hpos
        linarith
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH_pd.1
  let _hInv : Invertible H := hH_pd.isUnit.invertible
  let b : Fin N' × Fin m → ℝ := M_Lᵀ *ᵥ (blockDiagWeight N' Q *ᵥ y_free)
  let u_vec : Fin N' × Fin m → ℝ := -(H⁻¹ *ᵥ b)
  let u_o : Fin N' → Fin m → ℝ := unstackSeq u_vec
  let y_o : Fin N' → Fin p → ℝ := fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k
  have hcost_eq : ∀ u : Fin N' → Fin m → ℝ,
      forwardLQCost Q R u (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u) k) =
        dotProduct (stackSeq u) (H *ᵥ stackSeq u) + 2 * dotProduct b (stackSeq u) +
          dotProduct y_free (blockDiagWeight N' Q *ᵥ y_free) := by
    intro u
    let yu : Fin N' × Fin p → ℝ := M_L *ᵥ stackSeq u + y_free
    have hyu : stackSeq (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u) k) = yu := by
      ext ⟨k, j⟩
      have hadd : ltiOutput A B C D x_bar (extendFinSeq u) k =
          ltiOutput A B C D 0 (extendFinSeq u) k + ltiOutput A B C D x_bar 0 k := by
        simpa using ltiOutput_add A B C D 0 x_bar (extendFinSeq u) 0 k
      simp only [yu, Pi.add_apply, hM_L, stackSeq_apply, Lmap, zeroStateOutputMap,
        LinearMap.coe_mk, AddHom.coe_mk, unstackSeq_stackSeq, y_free]
      rw [hadd, Pi.add_apply]
    have hsplit : forwardLQCost Q R u (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u) k) =
        dotProduct yu (blockDiagWeight N' Q *ᵥ yu) +
          dotProduct (stackSeq u) (blockDiagWeight N' R *ᵥ stackSeq u) := by
      rw [forwardLQCost, Finset.sum_add_distrib, ← hyu, dotProduct_blockDiagWeight_stackSeq,
        dotProduct_blockDiagWeight_stackSeq]
    rw [hsplit]
    have hquad : dotProduct yu (blockDiagWeight N' Q *ᵥ yu) =
        dotProduct (stackSeq u) ((M_Lᵀ * blockDiagWeight N' Q * M_L) *ᵥ stackSeq u) +
          2 * dotProduct b (stackSeq u) +
          dotProduct y_free (blockDiagWeight N' Q *ᵥ y_free) := by
      simp only [yu, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      have hcross : dotProduct (M_L *ᵥ stackSeq u) (blockDiagWeight N' Q *ᵥ y_free) =
          dotProduct b (stackSeq u) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hcross2 : dotProduct y_free (blockDiagWeight N' Q *ᵥ (M_L *ᵥ stackSeq u)) =
          dotProduct b (stackSeq u) := by
        have hsym := hQ_blk.isHermitian
        rw [Matrix.isHermitian_iff_isSymm] at hsym
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm,
          ← hcross, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hquad_u : dotProduct (M_L *ᵥ stackSeq u) (blockDiagWeight N' Q *ᵥ (M_L *ᵥ stackSeq u)) =
          dotProduct (stackSeq u) ((M_Lᵀ * blockDiagWeight N' Q * M_L) *ᵥ stackSeq u) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
      rw [hquad_u, hcross, hcross2]
      ring
    rw [hquad]
    have hH_split : dotProduct (stackSeq u) (H *ᵥ stackSeq u) =
        dotProduct (stackSeq u) ((M_Lᵀ * blockDiagWeight N' Q * M_L) *ᵥ stackSeq u) +
          dotProduct (stackSeq u) (blockDiagWeight N' R *ᵥ stackSeq u) := by
      simp only [H, Matrix.add_mulVec, dotProduct_add]
    rw [hH_split]
    ring
  have hdiff_sq : ∀ u : Fin N' → Fin m → ℝ,
      forwardLQCost Q R u (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u) k) -
        forwardLQCost Q R u_o y_o =
        dotProduct (stackSeq u - u_vec) (H *ᵥ (stackSeq u - u_vec)) := by
    intro u
    have hyo : y_o = fun (k : Fin N') ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k := rfl
    rw [hcost_eq u, hyo, hcost_eq u_o]
    have huo_stack : stackSeq u_o = u_vec := stackSeq_unstackSeq u_vec
    rw [huo_stack]
    have hHu : H *ᵥ u_vec = -b := by
      simp only [u_vec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
        Matrix.one_mulVec]
    have hsym_cross :
        dotProduct (stackSeq u) (H *ᵥ u_vec) = dotProduct u_vec (H *ᵥ stackSeq u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH_symm.eq, dotProduct_comm]
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hHu, dotProduct_neg]
    have hHu2 : dotProduct u_vec (H *ᵥ stackSeq u) = -dotProduct b (stackSeq u) := by
      rw [← hsym_cross, hHu, dotProduct_neg, dotProduct_comm]
    rw [hHu2, dotProduct_comm u_vec b, dotProduct_comm (stackSeq u) b]
    ring
  have hopt : IsForwardLQOptimal A B C D Q R x_bar u_o y_o := by
    refine ⟨fun _ ↦ rfl, fun u ↦ ?_⟩
    have hnn := hH_pd.posSemidef.dotProduct_mulVec_nonneg (stackSeq u - u_vec)
    simp only [star_trivial] at hnn
    rw [← hdiff_sq u] at hnn
    linarith
  refine ⟨u_o, y_o, hopt, fun u₁ y₁ hopt₁ ↦ ?_⟩
  have hy1 : y₁ = fun (k : Fin N') ↦ ltiOutput A B C D x_bar (extendFinSeq u₁) k := funext hopt₁.1
  have hle₁ : forwardLQCost Q R u₁ y₁ ≤ forwardLQCost Q R u_o y_o := by
    have hyo : y_o = fun (k : Fin N') ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k := rfl
    simpa [← hyo] using hopt₁.2 u_o
  have hle₀ : forwardLQCost Q R u_o y_o ≤ forwardLQCost Q R u₁ y₁ := by
    simpa [← hy1] using hopt.2 u₁
  have heq_cost : forwardLQCost Q R u₁
      (fun (k : Fin N') ↦ ltiOutput A B C D x_bar (extendFinSeq u₁) k) -
      forwardLQCost Q R u_o y_o = 0 := by
    rw [← hy1]
    linarith
  rw [hdiff_sq u₁] at heq_cost
  have hu1_eq : stackSeq u₁ - u_vec = 0 := by
    by_contra hne
    have hpos := hH_pd.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    linarith
  have hu1_eq' : u₁ = u_o := by
    have hs := sub_eq_zero.mp hu1_eq
    have := congrArg unstackSeq hs
    simpa [u_o] using this
  have hy1_eq : y₁ = y_o := by
    ext k j
    rw [hopt₁.1 k, hu1_eq']
  exact ⟨hu1_eq', hy1_eq⟩

/-- Data-enabled finite-horizon LQ cost $y^T \mathcal{Q} y + u^T \mathcal{R} u$. -/
def dataEnabledLQCost {N m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ) : ℝ :=
  dotProduct y (blockDiagWeight N Q *ᵥ y) + dotProduct u (blockDiagWeight N R *ᵥ u)

/-- Definitional unfolding of `dataEnabledLQCost`. -/
theorem dataEnabledLQCost_def {N m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ) :
    dataEnabledLQCost Q R u y =
      dotProduct y (blockDiagWeight N Q *ᵥ y) + dotProduct u (blockDiagWeight N R *ᵥ u) := rfl

/-- Equality between `dataEnabledLQCost` on stacked vectors and `forwardLQCost` on unstacked
sequences. -/
theorem dataEnabledLQCost_stackSeq {N m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N → Fin m → ℝ) (y : Fin N → Fin p → ℝ) :
    dataEnabledLQCost Q R (stackSeq u) (stackSeq y) = forwardLQCost Q R u y := by
  rw [dataEnabledLQCost, dotProduct_blockDiagWeight_stackSeq, dotProduct_blockDiagWeight_stackSeq,
    forwardLQCost, Finset.sum_add_distrib]

/-- Equality between `dataEnabledLQCost` and `forwardLQCost` on `unstackSeq`. -/
theorem dataEnabledLQCost_eq_forwardLQCost {N m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ) :
    dataEnabledLQCost Q R u y = forwardLQCost Q R (unstackSeq u) (unstackSeq y) := by
  rw [← dataEnabledLQCost_stackSeq, stackSeq_unstackSeq, stackSeq_unstackSeq]

/-- Optimality predicate for the data-enabled LQ problem $\mathbf{P}_1$ given offline data
matrix $H_{T_{\mathrm{ini}} + N}(w^d)$ and initial stacked trajectory `(u_ini, y_ini)`. -/
def IsDataEnabledLQOptimal {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin p → ℝ)
    (g : Fin (T - (Tini + N) + 1) → ℝ)
    (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ) : Prop :=
  offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
      splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y) ∧
    ∀ g' : Fin (T - (Tini + N) + 1) → ℝ, ∀ u' : Fin N × Fin m → ℝ, ∀ y' : Fin N × Fin p → ℝ,
      offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g' =
          splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u') (unstackSeq y') →
        dataEnabledLQCost Q R u y ≤ dataEnabledLQCost Q R u' y'

/-- Definitional unfolding of `IsDataEnabledLQOptimal`. -/
theorem isDataEnabledLQOptimal_def {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin p → ℝ)
    (g : Fin (T - (Tini + N) + 1) → ℝ)
    (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ) :
    IsDataEnabledLQOptimal hLT u_d y_d Q R u_ini y_ini g u y =
      (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
          splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y) ∧
        ∀ g' : Fin (T - (Tini + N) + 1) → ℝ, ∀ u' : Fin N × Fin m → ℝ, ∀ y' : Fin N × Fin p → ℝ,
          offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g' =
              splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u') (unstackSeq y') →
            dataEnabledLQCost Q R u y ≤ dataEnabledLQCost Q R u' y') := rfl

/-- Helper lemma: if a concatenated trajectory `(prefixSeq u_o ∧ u', prefixSeq y_o ∧ y')` is
realized from `x_init`, and `(u_o, y_o)` is realized from `x_bar`, then `x_init = x_bar`. -/
private theorem eq_initialState_of_prefix_extension {n m p Tini N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hObs : Matrix.IsObservable A C) (hLag : systemLag A C ≤ Tini)
    {x_bar x_init : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N) → Fin p → ℝ}
    (hy_o : ∀ k : Fin (Tini + N), y_o k = ltiOutput A B C D x_bar (extendFinSeq u_o) k)
    {u' : Fin N → Fin m → ℝ} {y' : Fin N → Fin p → ℝ}
    (hy_init : ∀ k : Fin (Tini + N),
      concatSeq (prefixSeq y_o) y' k =
        ltiOutput A B C D x_init (extendFinSeq (concatSeq (prefixSeq u_o) u')) k) :
    x_init = x_bar := by
  have h1 : ∀ t : Fin Tini, prefixSeq y_o t =
      ltiOutput A B C D x_init (extendFinSeq (prefixSeq u_o)) t := fun t ↦ by
    have hk := hy_init (Fin.castAdd N t)
    rw [concatSeq_castAdd, Fin.val_castAdd] at hk
    rw [hk]
    exact ltiOutput_congr fun s hs ↦
      extendFinSeq_concatSeq_of_lt (prefixSeq u_o) u' (lt_of_le_of_lt hs t.isLt)
  have h0 : ∀ t : Fin Tini, prefixSeq y_o t =
      ltiOutput A B C D x_bar (extendFinSeq (prefixSeq u_o)) t := fun t ↦ by
    have hk := hy_o (Fin.castAdd N t)
    rw [Fin.val_castAdd] at hk
    change y_o (Fin.castAdd N t) = _
    rw [hk]
    exact ltiOutput_congr fun s hs ↦ by
      have hsT : s < Tini := lt_of_le_of_lt hs t.isLt
      have hlt : s < Tini + N := by omega
      rw [extendFinSeq_of_lt _ hlt, extendFinSeq_of_lt _ hsT]
      rfl
  have hdiff : observabilityHorizonMatrix A C Tini *ᵥ x_init =
      observabilityHorizonMatrix A C Tini *ᵥ x_bar := by
    rw [← stackSeq_ltiOutput_zero_eq_observabilityHorizonMatrix_mulVec A B C D Tini x_init,
      ← stackSeq_ltiOutput_zero_eq_observabilityHorizonMatrix_mulVec A B C D Tini x_bar]
    ext ⟨t, j⟩
    have h1j := congrFun (h1 t) j
    have h0j := congrFun (h0 t) j
    rw [h0j] at h1j
    have hcon1 : ltiOutput A B C D x_init (extendFinSeq (prefixSeq u_o)) t =
        ltiOutput A B C D x_init 0 t +
          ltiOutput A B C D 0 (extendFinSeq (prefixSeq u_o)) t := by
      simpa using ltiOutput_add A B C D x_init 0 0 (extendFinSeq (prefixSeq u_o)) t.1
    have hcon0 : ltiOutput A B C D x_bar (extendFinSeq (prefixSeq u_o)) t =
        ltiOutput A B C D x_bar 0 t +
          ltiOutput A B C D 0 (extendFinSeq (prefixSeq u_o)) t := by
      simpa using ltiOutput_add A B C D x_bar 0 0 (extendFinSeq (prefixSeq u_o)) t.1
    rw [hcon1, hcon0] at h1j
    exact add_right_cancel h1j.symm
  exact mulVec_observabilityHorizonMatrix_injective_of_systemLag_le hObs hLag hdiff

/-- **Optimality equivalence between model-based and data-enabled LQ control**:
if $(A, C)$ is observable, $(u^d, y^d)$ is a length-$T$ trajectory, $l \le T_{\mathrm{ini}}$,
$\mathrm{rank}(H_{T_{\mathrm{ini}} + N}(w^d)) = m(T_{\mathrm{ini}} + N) + n$, and
$(u^o, y^o)$ is optimal for $\mathbf{P}_0$ on horizon $T_{\mathrm{ini}} + N$ from $\bar{x}$, then
the suffix $(\tilde{u}, \tilde{y})$ split from $(u^o, y^o)$ solves $\mathbf{P}_1$. -/
theorem dataEnabledLQOptimal_of_forwardLQOptimal {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C)
    (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {x_bar : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N) → Fin p → ℝ}
    (hOpt : IsForwardLQOptimal A B C D Q R x_bar u_o y_o) :
    ∃ g_star : Fin (T - (Tini + N) + 1) → ℝ,
      IsDataEnabledLQOptimal hLT u_d y_d Q R
        (stackSeq (prefixSeq u_o)) (stackSeq (prefixSeq y_o)) g_star
        (stackSeq (suffixSeq u_o)) (stackSeq (suffixSeq y_o)) := by
  have hLagSum : systemLag A C ≤ Tini + N := le_trans hLag (Nat.le_add_right Tini N)
  have hTraj_o : IsLTITrajectory A B C D (Tini + N)
      (concatSeq (prefixSeq u_o) (suffixSeq u_o))
      (concatSeq (prefixSeq y_o) (suffixSeq y_o)) := by
    rw [concatSeq_prefixSeq_suffixSeq, concatSeq_prefixSeq_suffixSeq]
    exact ⟨x_bar, hOpt.1⟩
  obtain ⟨g_star, hg_star⟩ :=
    (offlineDataMatrix_representation_iff hObs hTraj hLagSum hLT hPE
      (prefixSeq u_o) (prefixSeq y_o) (suffixSeq u_o) (suffixSeq y_o)).mpr hTraj_o
  refine ⟨g_star, ?_, ?_⟩
  · simpa [unstackSeq_stackSeq] using hg_star
  · intro g' u' y' hg'
    have hTraj' : IsLTITrajectory A B C D (Tini + N)
        (concatSeq (prefixSeq u_o) (unstackSeq u'))
        (concatSeq (prefixSeq y_o) (unstackSeq y')) :=
      (offlineDataMatrix_representation_iff hObs hTraj hLagSum hLT hPE
        (prefixSeq u_o) (prefixSeq y_o) (unstackSeq u') (unstackSeq y')).mp
        ⟨g', by simpa [unstackSeq_stackSeq] using hg'⟩
    obtain ⟨x_init, hy_init⟩ := hTraj'
    have hx_bar_eq : x_init = x_bar :=
      eq_initialState_of_prefix_extension hObs hLag hOpt.1 hy_init
    subst hx_bar_eq
    have hy'_eq : concatSeq (prefixSeq y_o) (unstackSeq y') =
        fun (k : Fin (Tini + N)) ↦ ltiOutput A B C D x_init
          (extendFinSeq (concatSeq (prefixSeq u_o) (unstackSeq u'))) k :=
      funext hy_init
    have hopt_bound := hOpt.2 (concatSeq (prefixSeq u_o) (unstackSeq u'))
    rw [← concatSeq_prefixSeq_suffixSeq u_o, ← concatSeq_prefixSeq_suffixSeq y_o,
      forwardLQCost_concatSeq] at hopt_bound
    have hrhs : (fun (k : Fin (Tini + N)) ↦ ltiOutput A B C D x_init
        (extendFinSeq (concatSeq (prefixSeq (concatSeq (prefixSeq u_o) (suffixSeq u_o)))
          (unstackSeq u'))) k) = concatSeq (prefixSeq y_o) (unstackSeq y') := by
      rw [concatSeq_prefixSeq_suffixSeq, hy'_eq]
    rw [hrhs, forwardLQCost_concatSeq] at hopt_bound
    simp only [concatSeq_prefixSeq_suffixSeq] at hopt_bound
    rw [dataEnabledLQCost_stackSeq, dataEnabledLQCost_eq_forwardLQCost]
    linarith

/-- Uniqueness of the optimal suffix `(u, y)` in $\mathbf{P}_1$ when $Q \succeq 0$ and $R \succ
0$. -/
theorem eq_suffix_of_dataEnabledLQOptimal {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C)
    (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    {x_bar : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N) → Fin p → ℝ}
    (hOpt : IsForwardLQOptimal A B C D Q R x_bar u_o y_o)
    {g : Fin (T - (Tini + N) + 1) → ℝ}
    {u : Fin N × Fin m → ℝ} {y : Fin N × Fin p → ℝ}
    (hOpt1 : IsDataEnabledLQOptimal hLT u_d y_d Q R
      (stackSeq (prefixSeq u_o)) (stackSeq (prefixSeq y_o)) g u y) :
    u = stackSeq (suffixSeq u_o) ∧ y = stackSeq (suffixSeq y_o) := by
  have hLagSum : systemLag A C ≤ Tini + N := le_trans hLag (Nat.le_add_right Tini N)
  obtain ⟨g_star, hg_star⟩ :=
    dataEnabledLQOptimal_of_forwardLQOptimal hObs hTraj hLag hLT hPE hOpt
  have hTraj_cand : IsLTITrajectory A B C D (Tini + N)
      (concatSeq (prefixSeq u_o) (unstackSeq u))
      (concatSeq (prefixSeq y_o) (unstackSeq y)) :=
    (offlineDataMatrix_representation_iff hObs hTraj hLagSum hLT hPE
      (prefixSeq u_o) (prefixSeq y_o) (unstackSeq u) (unstackSeq y)).mp
      ⟨g, by simpa [unstackSeq_stackSeq] using hOpt1.1⟩
  obtain ⟨x_init, hy_init⟩ := hTraj_cand
  have hx_eq : x_init = x_bar :=
    eq_initialState_of_prefix_extension hObs hLag hOpt.1 hy_init
  subst hx_eq
  have hcost_eq : forwardLQCost Q R (concatSeq (prefixSeq u_o) (unstackSeq u))
      (concatSeq (prefixSeq y_o) (unstackSeq y)) =
      forwardLQCost Q R u_o y_o := by
    have hc1 := hOpt1.2 g_star (stackSeq (suffixSeq u_o)) (stackSeq (suffixSeq y_o))
      (by simpa [unstackSeq_stackSeq] using hg_star.1)
    have hc2 := hg_star.2 g u y (by simpa [unstackSeq_stackSeq] using hOpt1.1)
    have heq_data : dataEnabledLQCost Q R u y =
        dataEnabledLQCost Q R (stackSeq (suffixSeq u_o)) (stackSeq (suffixSeq y_o)) :=
      le_antisymm hc1 hc2
    rw [dataEnabledLQCost_eq_forwardLQCost, dataEnabledLQCost_stackSeq] at heq_data
    rw [forwardLQCost_concatSeq, heq_data, ← forwardLQCost_concatSeq,
      concatSeq_prefixSeq_suffixSeq, concatSeq_prefixSeq_suffixSeq]
  have hcand_opt : IsForwardLQOptimal A B C D Q R x_init
      (concatSeq (prefixSeq u_o) (unstackSeq u))
      (concatSeq (prefixSeq y_o) (unstackSeq y)) := by
    refine ⟨hy_init, fun u' ↦ ?_⟩
    rw [hcost_eq]
    exact hOpt.2 u'
  obtain ⟨_, _, _, huniq⟩ := existsUnique_forwardLQOptimal A B C D hQ hR x_init
  have h1 := huniq _ _ hcand_opt
  have h2 := huniq _ _ hOpt
  have hu_all : concatSeq (prefixSeq u_o) (unstackSeq u) = u_o := h1.1.trans h2.1.symm
  have hy_all : concatSeq (prefixSeq y_o) (unstackSeq y) = y_o := h1.2.trans h2.2.symm
  refine ⟨?_, ?_⟩
  · have := congrArg suffixSeq hu_all
    rw [suffixSeq_concatSeq] at this
    rw [← stackSeq_unstackSeq u, this]
  · have := congrArg suffixSeq hy_all
    rw [suffixSeq_concatSeq] at this
    rw [← stackSeq_unstackSeq y, this]

/-- Scaling-invariant parameter set $\Theta = \{(\alpha Q, \alpha R) \mid \alpha > 0\}$ for true
LQ weighting matrices $(Q, R)$. -/
def scalingInvariantSet {m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ) :=
  {P | ∃ α : ℝ, 0 < α ∧ P = (α • Q, α • R)}

/-- Definitional unfolding of `scalingInvariantSet`. -/
theorem scalingInvariantSet_def {m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    scalingInvariantSet Q R = {P | ∃ α : ℝ, 0 < α ∧ P = (α • Q, α • R)} := rfl

/-- Membership characterization for `scalingInvariantSet`. -/
@[simp, grind =]
theorem mem_scalingInvariantSet_iff {m p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ} :
    P ∈ scalingInvariantSet Q R ↔ ∃ α : ℝ, 0 < α ∧ P = (α • Q, α • R) := Iff.rfl

/-- The true pair $(Q, R)$ belongs to `scalingInvariantSet Q R`. -/
theorem self_mem_scalingInvariantSet {m p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    (Q, R) ∈ scalingInvariantSet Q R :=
  ⟨1, one_pos, by simp⟩

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses ($n = 1$ and $n = 2$) -/

/-- Concrete $n = 1$ minimal LTI realization with persistently exciting input of order $L + n = 3$
($T = 5$) and full generalized PE rank $m(T_{\mathrm{ini}} + N) + n = 3$ on `offlineDataMatrix`. -/
theorem exists_minimal_fin_one_pe_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u_d : Fin 5 → Fin 1 → ℝ) (y_d : Fin 5 → Fin 1 → ℝ),
      IsMinimalRealization A B C ∧
        systemLag A C = 1 ∧
        IsLTITrajectory A B C D 5 u_d y_d ∧
        IsPersistentlyExciting 3 5 (by omega) (by omega) u_d ∧
        (offlineDataMatrix 1 1 5 (by omega) u_d y_d).rank = 1 * (1 + 1) + 1 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let u_d : Fin 5 → Fin 1 → ℝ := fun t _ ↦ if (t : ℕ) = 2 then 1 else 0
  let y_d : Fin 5 → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D 0 (extendFinSeq u_d) k
  have hCtrl : Matrix.IsControllable A B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank, Matrix.rank_eq_card_iff_vecMul_injective,
      Function.Injective]
    intro v₁ v₂ hv
    have hv0 := congrFun hv (0, 0)
    ext i
    fin_cases i
    simpa [A, B, Matrix.vecMul, dotProduct] using hv0
  have hObs : Matrix.IsObservable A C := by
    rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
      Matrix.observabilityRank_eq_rank, Matrix.rank_eq_card_iff_mulVec_injective,
      Function.Injective]
    intro v₁ v₂ hv
    have hv0 := congrFun hv (0, 0)
    ext i
    fin_cases i
    simpa [A, C, Matrix.mulVec, dotProduct] using hv0
  have hLag : systemLag A C = 1 :=
    le_antisymm (systemLag_le_dim hObs (by omega)) (one_le_systemLag hObs)
  have hTraj : IsLTITrajectory A B C D 5 u_d y_d := ⟨0, fun _ ↦ rfl⟩
  have hPE3 : IsPersistentlyExciting 3 5 (by omega) (by omega) u_d := by
    rw [isPersistentlyExciting_iff_vecMul_injective, Function.Injective]
    intro v₁ v₂ hv
    have hc0 := congrFun hv 0
    have hc1 := congrFun hv 1
    have hc2 := congrFun hv 2
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_one, inputHankel_apply, u_d] at hc0 hc1 hc2
    ext ⟨t, i⟩
    fin_cases i
    fin_cases t
    · simpa using hc2
    · simpa using hc1
    · simpa using hc0
  have hRange := willems_fundamental_lemma hCtrl hTraj (L := 2) (by omega) (by omega) hPE3
  have hRank_io : (ioHankel 2 5 (by omega) u_d y_d).rank = 1 * (1 + 1) + 1 :=
    (generalized_fundamental_lemma hObs hTraj (by omega) (by omega)).mp hRange
  have hRank_off : (offlineDataMatrix 1 1 5 (by omega) u_d y_d).rank = 1 * (1 + 1) + 1 := by
    rw [rank_offlineDataMatrix]
    exact hRank_io
  exact ⟨A, B, C, D, u_d, y_d, ⟨hCtrl, hObs⟩, hLag, hTraj, hPE3, hRank_off⟩

/-- Concrete $n = 2$ minimal shift-register LTI realization (`A = [[0, 1], [0, 0]]`,
`B = [0, 1]ᵀ`, `C = [1, 0]`, `D = 0`) with $\mathrm{systemLag}\,A\,C = 2 = n$, persistently
exciting input of order $L + n = 4$ ($T = 7$), and full generalized PE rank
$m(T_{\mathrm{ini}} + N) + n = 4$ on `offlineDataMatrix`. -/
theorem exists_minimal_fin_two_pe_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u_d : Fin 7 → Fin 1 → ℝ) (y_d : Fin 7 → Fin 1 → ℝ),
      IsMinimalRealization A B C ∧
        systemLag A C = 2 ∧
        IsLTITrajectory A B C D 7 u_d y_d ∧
        IsPersistentlyExciting 4 7 (by omega) (by omega) u_d ∧
        (offlineDataMatrix 1 1 7 (by omega) u_d y_d).rank = 1 * (1 + 1) + 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let u_d : Fin 7 → Fin 1 → ℝ := fun t _ ↦ if (t : ℕ) = 3 then 1 else 0
  let y_d : Fin 7 → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D 0 (extendFinSeq u_d) k
  have hCtrl : Matrix.IsControllable A B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank, Matrix.rank_eq_card_iff_vecMul_injective,
      Function.Injective]
    intro v₁ v₂ hv
    have hv0 := congrFun hv (0, 0)
    have hv1 := congrFun hv (1, 0)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.controllabilityMatrix_apply,
      Matrix.mul_apply, A, B, Matrix.of_apply] at hv0 hv1
    ext i
    fin_cases i
    · simpa using hv1
    · simpa using hv0
  have hObs : Matrix.IsObservable A C := by
    rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
      Matrix.observabilityRank_eq_rank, Matrix.rank_eq_card_iff_mulVec_injective,
      Function.Injective]
    intro v₁ v₂ hv
    have hv0 := congrFun hv (0, 0)
    have hv1 := congrFun hv (1, 0)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.observabilityMatrix_apply,
      Matrix.mul_apply, A, C, Matrix.of_apply] at hv0 hv1
    ext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
  have hLag_le : systemLag A C ≤ 2 := systemLag_le_dim hObs (by omega)
  have hLag_ge : 2 ≤ systemLag A C := by
    by_contra hlt
    have h1 : systemLag A C = 1 := by
      have := one_le_systemLag hObs
      omega
    have hr := rank_observabilityHorizonMatrix_systemLag hObs
    rw [h1] at hr
    have hle : (observabilityHorizonMatrix A C 1).rank ≤ 1 := by
      simpa using (observabilityHorizonMatrix A C 1).rank_le_card_height
    omega
  have hLag : systemLag A C = 2 := le_antisymm hLag_le hLag_ge
  have hTraj : IsLTITrajectory A B C D 7 u_d y_d := ⟨0, fun _ ↦ rfl⟩
  have hPE4 : IsPersistentlyExciting 4 7 (by omega) (by omega) u_d := by
    rw [isPersistentlyExciting_iff_vecMul_injective, Function.Injective]
    intro v₁ v₂ hv
    have hc0 := congrFun hv 0
    have hc1 := congrFun hv 1
    have hc2 := congrFun hv 2
    have hc3 := congrFun hv 3
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_one, inputHankel_apply, u_d] at hc0 hc1 hc2 hc3
    ext ⟨t, i⟩
    fin_cases i
    fin_cases t
    · simpa using hc3
    · simpa using hc2
    · simpa using hc1
    · simpa using hc0
  have hRange := willems_fundamental_lemma hCtrl hTraj (L := 2) (by omega) (by omega) hPE4
  have hRank_io : (ioHankel 2 7 (by omega) u_d y_d).rank = 1 * (1 + 1) + 2 :=
    (generalized_fundamental_lemma hObs hTraj (by omega) (by omega)).mp hRange
  have hRank_off : (offlineDataMatrix 1 1 7 (by omega) u_d y_d).rank = 1 * (1 + 1) + 2 := by
    rw [rank_offlineDataMatrix]
    exact hRank_io
  exact ⟨A, B, C, D, u_d, y_d, ⟨hCtrl, hObs⟩, hLag, hTraj, hPE4, hRank_off⟩

end Papers.arxiv_2409_10884
