module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Laurent Bako, Necmiye Ozay,
   "Minimal L2-Consistent Data-Transmission", arXiv:2408.04012 (v1),
   https://arxiv.org/abs/2408.04012v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04012.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact

/-!
# Approximate Causal Factorization Algorithm and Guarantees

This module formalizes Section IV-A (`algo:causalFactorization` and `thm:causalFactorization`) of
Aspeel, Bako, and Ozay, proving existence of a row-approximation minimizer at each greedy step,
constructing Algorithm 1 iteratively over flattened block rows, and establishing that for any
block-lower-triangular matrix `X` and `ε ≥ 0`, Algorithm 1 returns an `ε`-causal factorization
whose band equals `X.rank` when `ε = 0` and vanishes when `‖X‖ ≤ ε`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_row_approx_minimizer`, `rowApproxMinimizer`, `rowApproxMinimizer_spec`, and
  `exists_row_approx_le_iff_minimizer`: existence and optimality of a greedy row-approximation
  coefficient vector minimizing `‖Matrix.fromRows R₀ (x₀ - d * E)‖`.
- `rowIndexEquiv`, `colIndexEquiv`, `FactorizationState`, `initFactorizationState`,
  `stepFactorizationState`, `runFactorization`, `approxCausalBand`, `approxCausalDec`,
  `approxCausalEnc`, and `approxCausalTxTime`: constructive formalization of Algorithm 1.
- `theorem2_eps_causal`, `theorem2_rank_of_zero`, `theorem2_zero_band_of_norm_le`, and
  `theorem2_approx_causal_factorization`: all three parts of Theorem 2 (`thm:causalFactorization`).
- `exists_exact_causal_factorization`, `rank_le_band_of_isCausalFactorization`, and
  `rank_approx_le_band_of_isEpsCausalFactorization`: exact causal factorization existence at rank
  `X.rank` and rank lower bounds on causal and `ε`-causal factorizations.
-/

public section

namespace Papers.arxiv_2408_04012

open scoped _root_.Matrix _root_.Matrix.Norms.L2Operator

/-! ### 1. Existence of Row-Approximation Minimizer -/

section RowApproximation

/-- For any residual block `R₀`, target row `x₀`, and encoder basis `E`, there exists a row vector
`dStar ∈ ℝ^{1 × r}` minimizing the induced Euclidean operator norm of
`Matrix.fromRows R₀ (x₀ - d * E)`. -/
theorem exists_row_approx_minimizer {l r n : ℕ}
    (R₀ : Matrix (Fin l) (Fin n) ℝ) (x₀ : Matrix (Fin 1) (Fin n) ℝ)
    (E : Matrix (Fin r) (Fin n) ℝ) :
    ∃ dStar : Matrix (Fin 1) (Fin r) ℝ,
      ∀ d : Matrix (Fin 1) (Fin r) ℝ,
        ‖Matrix.fromRows R₀ (x₀ - dStar * E)‖ ≤ ‖Matrix.fromRows R₀ (x₀ - d * E)‖ := by
  let L : Matrix (Fin 1) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin n) ℝ :=
    { toFun := fun d ↦ d * E
      map_add' := fun d₁ d₂ ↦ Matrix.add_mul d₁ d₂ E
      map_smul' := fun c d ↦ Matrix.smul_mul c d E }
  let W : Submodule ℝ (Matrix (Fin 1) (Fin n) ℝ) := LinearMap.range L
  have hW_fin : FiniteDimensional ℝ W := LinearMap.finiteDimensional_range L
  have hW_closed : IsClosed (W : Set (Matrix (Fin 1) (Fin n) ℝ)) :=
    Submodule.isClosed_of_finiteDimensional W
  have hW_proper : ProperSpace W := FiniteDimensional.proper ℝ W
  let liftBot : Matrix (Fin 1) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin l ⊕ Fin 1) (Fin n) ℝ :=
    { toFun := fun M ↦ Matrix.fromRows 0 M
      map_add' := fun M₁ M₂ ↦ by
        ext p j
        cases p <;> simp
      map_smul' := fun c M ↦ by
        ext p j
        cases p <;> simp }
  have hlift_cont : Continuous liftBot := LinearMap.continuous_of_finiteDimensional liftBot
  let φ : W → ℝ := fun w ↦ ‖Matrix.fromRows R₀ (x₀ - w.1)‖
  have hφ_eq : φ = fun w : W ↦ ‖Matrix.fromRows R₀ (0 : Matrix (Fin 1) (Fin n) ℝ) +
      liftBot (x₀ - w.1)‖ := by
    ext w
    refine congrArg norm ?_
    ext p j
    cases p <;> simp [liftBot]
  have hφ_cont : Continuous φ := by
    rw [hφ_eq]
    exact (continuous_const.add
      (hlift_cont.comp (continuous_const.sub continuous_subtype_val))).norm
  let S : Set W := {w : W | φ w ≤ φ 0}
  have h0S : (0 : W) ∈ S := show φ 0 ≤ φ 0 from le_rfl
  have hS_closed : IsClosed S := isClosed_Iic.preimage hφ_cont
  have hS_bdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr ⟨φ 0 + ‖x₀‖, fun w hw ↦ ?_⟩
    have hsub : x₀ - w.1 = (Matrix.fromRows R₀ (x₀ - w.1)).submatrix Sum.inr id := by
      ext i j
      rfl
    have hnorm_sub : ‖x₀ - w.1‖ ≤ φ w := by
      calc ‖x₀ - w.1‖
          = ‖(Matrix.fromRows R₀ (x₀ - w.1)).submatrix Sum.inr id‖ := by rw [← hsub]
        _ ≤ ‖Matrix.fromRows R₀ (x₀ - w.1)‖ := l2_opNorm_subRows_le _ Sum.inr_injective
        _ = φ w := rfl
    have hw_le : ‖w.1‖ - ‖x₀‖ ≤ ‖x₀ - w.1‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le w.1 x₀
    change ‖w.1‖ ≤ φ 0 + ‖x₀‖
    linarith [show φ w ≤ φ 0 from hw]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨0, h0S⟩ hφ_cont.continuousOn
  obtain ⟨dStar, hdStar⟩ := wStar.2
  refine ⟨dStar, fun d ↦ ?_⟩
  let wd : W := ⟨d * E, ⟨d, rfl⟩⟩
  have hmin_all : ∀ w : W, φ wStar ≤ φ w := by
    intro w
    by_cases hw : w ∈ S
    · exact hwStar_min hw
    · have hgt : φ 0 < φ w := not_le.mp hw
      exact le_trans hwStar_mem (le_of_lt hgt)
  have hspec := hmin_all wd
  simpa [φ, wd, L, ← hdStar] using hspec

/-- Choice of a row-approximation coefficient vector minimizing `‖Matrix.fromRows R₀ (x₀ - d * E)‖`.
-/
noncomputable def rowApproxMinimizer {l r n : ℕ}
    (R₀ : Matrix (Fin l) (Fin n) ℝ) (x₀ : Matrix (Fin 1) (Fin n) ℝ)
    (E : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin 1) (Fin r) ℝ :=
  Classical.choose (exists_row_approx_minimizer R₀ x₀ E)

/-- Global optimality of `rowApproxMinimizer`. -/
theorem rowApproxMinimizer_spec {l r n : ℕ}
    (R₀ : Matrix (Fin l) (Fin n) ℝ) (x₀ : Matrix (Fin 1) (Fin n) ℝ)
    (E : Matrix (Fin r) (Fin n) ℝ) (d : Matrix (Fin 1) (Fin r) ℝ) :
    ‖Matrix.fromRows R₀ (x₀ - rowApproxMinimizer R₀ x₀ E * E)‖ ≤
      ‖Matrix.fromRows R₀ (x₀ - d * E)‖ :=
  Classical.choose_spec (exists_row_approx_minimizer R₀ x₀ E) d

/-- Existence of a row approximation within tolerance `ε` is equivalent to `rowApproxMinimizer`
achieving norm at most `ε`. -/
theorem exists_row_approx_le_iff_minimizer {l r n : ℕ}
    (R₀ : Matrix (Fin l) (Fin n) ℝ) (x₀ : Matrix (Fin 1) (Fin n) ℝ)
    (E : Matrix (Fin r) (Fin n) ℝ) (ε : ℝ) :
    (∃ d : Matrix (Fin 1) (Fin r) ℝ, ‖Matrix.fromRows R₀ (x₀ - d * E)‖ ≤ ε) ↔
      ‖Matrix.fromRows R₀ (x₀ - rowApproxMinimizer R₀ x₀ E * E)‖ ≤ ε :=
  ⟨fun ⟨d, hd⟩ ↦ (rowApproxMinimizer_spec R₀ x₀ E d).trans hd,
   fun h ↦ ⟨rowApproxMinimizer R₀ x₀ E, h⟩⟩

end RowApproximation

/-! ### 2. Index Reindexing and Algorithm 1 -/

section Algorithm1

/-- Row-major flattening equivalence `Fin (T + 1) × n_u ≃ Fin ((T + 1) * Fintype.card n_u)`
preserving block-time monotonicity. -/
noncomputable def rowIndexEquiv (T : ℕ) (n_u : Type*) [Fintype n_u] :
    (Fin (T + 1) × n_u) ≃ Fin ((T + 1) * Fintype.card n_u) :=
  (Equiv.prodCongr (Equiv.refl (Fin (T + 1))) (Fintype.equivFin n_u)).trans finProdFinEquiv

/-- Column-major flattening equivalence `Fin (T + 1) × n_x ≃ Fin ((T + 1) * Fintype.card n_x)`. -/
noncomputable def colIndexEquiv (T : ℕ) (n_x : Type*) [Fintype n_x] :
    (Fin (T + 1) × n_x) ≃ Fin ((T + 1) * Fintype.card n_x) :=
  (Equiv.prodCongr (Equiv.refl (Fin (T + 1))) (Fintype.equivFin n_x)).trans finProdFinEquiv

private lemma rowIndexEquiv_symm_fst_val (T : ℕ) (n_u : Type*) [Fintype n_u]
    (r : Fin ((T + 1) * Fintype.card n_u)) :
    ((rowIndexEquiv T n_u).symm r).1.val = r.val / Fintype.card n_u := by
  simp [rowIndexEquiv, finProdFinEquiv]

private lemma rowIndexEquiv_symm_fst_mono (T : ℕ) (n_u : Type*) [Fintype n_u] :
    Monotone fun r : Fin ((T + 1) * Fintype.card n_u) ↦ ((rowIndexEquiv T n_u).symm r).1 := by
  intro r₁ r₂ hr
  rw [← Fin.val_fin_le, rowIndexEquiv_symm_fst_val, rowIndexEquiv_symm_fst_val]
  exact Nat.div_le_div_right hr

/-- Intermediate state of Algorithm 1 after processing `l` flattened rows. -/
structure FactorizationState (T n_col : ℕ) (l : ℕ) where
  /-- Current band (number of transmitted scalar messages). -/
  band : ℕ
  /-- Current decoder matrix of size `l × band`. -/
  dec : Matrix (Fin l) (Fin band) ℝ
  /-- Current encoder matrix of size `band × n_col`. -/
  enc : Matrix (Fin band) (Fin n_col) ℝ
  /-- Transmission times associated with each message index in `Fin band`. -/
  txTime : Fin band → Fin (T + 1)

/-- Initial state of Algorithm 1 before processing any rows (`l = 0`, `band = 0`). -/
def initFactorizationState (T n_col : ℕ) : FactorizationState T n_col 0 where
  band := 0
  dec := 0
  enc := 0
  txTime := Fin.elim0

private def appendRow {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Matrix (Fin 1) (Fin n) ℝ) :
    Matrix (Fin (m + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (r 0 j) (fun i₀ ↦ A i₀ j) i

private def appendDiagOne {m k : ℕ}
    (D : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun _ ↦ 0) j)
      (fun i₀ ↦ Fin.lastCases (0 : ℝ) (fun j₀ ↦ D i₀ j₀) j)
      i

@[simp]
private lemma appendRow_castSucc {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Matrix (Fin 1) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    appendRow A r i.castSucc j = A i j := by
  simp [appendRow]

@[simp]
private lemma appendRow_last {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Matrix (Fin 1) (Fin n) ℝ) (j : Fin n) :
    appendRow A r (Fin.last m) j = r 0 j := by
  simp [appendRow]

@[simp]
private lemma appendDiagOne_castSucc_castSucc {m k : ℕ}
    (D : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    appendDiagOne D i.castSucc j.castSucc = D i j := by
  simp [appendDiagOne]

@[simp]
private lemma appendDiagOne_castSucc_last {m k : ℕ}
    (D : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) :
    appendDiagOne D i.castSucc (Fin.last k) = 0 := by
  simp [appendDiagOne]

@[simp]
private lemma appendDiagOne_last_castSucc {m k : ℕ}
    (D : Matrix (Fin m) (Fin k) ℝ) (j : Fin k) :
    appendDiagOne D (Fin.last m) j.castSucc = 0 := by
  simp [appendDiagOne]

@[simp]
private lemma appendDiagOne_last_last {m k : ℕ}
    (D : Matrix (Fin m) (Fin k) ℝ) :
    appendDiagOne D (Fin.last m) (Fin.last k) = 1 := by
  simp [appendDiagOne]

private lemma appendRow_submatrix_finSumFinEquiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Matrix (Fin 1) (Fin n) ℝ) :
    (appendRow A r).submatrix finSumFinEquiv id = Matrix.fromRows A r := by
  ext p j
  cases p with
  | inl i =>
    change appendRow A r i.castSucc j = A i j
    exact appendRow_castSucc A r i j
  | inr i =>
    fin_cases i
    change appendRow A r (Fin.last m) j = r 0 j
    exact appendRow_last A r j

private lemma appendRow_mul {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (r : Matrix (Fin 1) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) :
    appendRow A r * C = appendRow (A * C) (r * C) := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> simp [Matrix.mul_apply]

private lemma appendDiagOne_mul_appendRow {m k n : ℕ}
    (D : Matrix (Fin m) (Fin k) ℝ) (E : Matrix (Fin k) (Fin n) ℝ)
    (x : Matrix (Fin 1) (Fin n) ℝ) :
    appendDiagOne D * appendRow E x = appendRow (D * E) x := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- Single greedy row-processing step of Algorithm 1 at flattened row index `l`. -/
noncomputable def stepFactorizationState {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    {l : ℕ} (hl : l < (T + 1) * Fintype.card n_u)
    (st : FactorizationState T ((T + 1) * Fintype.card n_x) l) :
    FactorizationState T ((T + 1) * Fintype.card n_x) (l + 1) :=
  let eRow := rowIndexEquiv T n_u
  let eCol := colIndexEquiv T n_x
  let X_flat := X.submatrix eRow.symm eCol.symm
  let x_row : Matrix (Fin 1) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
    Matrix.of fun _ j ↦ X_flat ⟨l, hl⟩ j
  let R₀ : Matrix (Fin l) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
    X_flat.submatrix (Fin.castLE (Nat.le_of_lt hl)) id - st.dec * st.enc
  let t_l : Fin (T + 1) := (eRow.symm ⟨l, hl⟩).1
  by
    classical
    exact if ∃ d : Matrix (Fin 1) (Fin st.band) ℝ,
        ‖Matrix.fromRows R₀ (x_row - d * st.enc)‖ ≤ ε then
      { band := st.band
        dec := appendRow st.dec (rowApproxMinimizer R₀ x_row st.enc)
        enc := st.enc
        txTime := st.txTime }
    else
      { band := st.band + 1
        dec := appendDiagOne st.dec
        enc := appendRow st.enc x_row
        txTime := Fin.snoc st.txTime t_l }

private lemma stepFactorizationState_of_exists {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    {l : ℕ} (hl : l < (T + 1) * Fintype.card n_u)
    (st : FactorizationState T ((T + 1) * Fintype.card n_x) l)
    (h : ∃ d : Matrix (Fin 1) (Fin st.band) ℝ,
      ‖Matrix.fromRows
        ((X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm).submatrix
          (Fin.castLE (Nat.le_of_lt hl)) id - st.dec * st.enc)
        ((Matrix.of fun _ j ↦
          (X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm) ⟨l, hl⟩ j) -
          d * st.enc)‖ ≤ ε) :
    stepFactorizationState ε X hl st =
      { band := st.band
        dec := appendRow st.dec (rowApproxMinimizer
          ((X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm).submatrix
            (Fin.castLE (Nat.le_of_lt hl)) id - st.dec * st.enc)
          (Matrix.of fun _ j ↦
            (X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm) ⟨l, hl⟩ j)
          st.enc)
        enc := st.enc
        txTime := st.txTime } := by
  unfold stepFactorizationState
  dsimp only
  split_ifs with h'
  · rfl
  · exact absurd h h'

private lemma stepFactorizationState_of_not_exists {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    {l : ℕ} (hl : l < (T + 1) * Fintype.card n_u)
    (st : FactorizationState T ((T + 1) * Fintype.card n_x) l)
    (h : ¬∃ d : Matrix (Fin 1) (Fin st.band) ℝ,
      ‖Matrix.fromRows
        ((X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm).submatrix
          (Fin.castLE (Nat.le_of_lt hl)) id - st.dec * st.enc)
        ((Matrix.of fun _ j ↦
          (X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm) ⟨l, hl⟩ j) -
          d * st.enc)‖ ≤ ε) :
    stepFactorizationState ε X hl st =
      { band := st.band + 1
        dec := appendDiagOne st.dec
        enc := appendRow st.enc
          (Matrix.of fun _ j ↦
            (X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm) ⟨l, hl⟩ j)
        txTime := Fin.snoc st.txTime ((rowIndexEquiv T n_u).symm ⟨l, hl⟩).1 } := by
  unfold stepFactorizationState
  dsimp only
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Iteration of `stepFactorizationState` over the first `l` flattened rows. -/
noncomputable def runFactorization (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    (l : ℕ) → l ≤ (T + 1) * Fintype.card n_u →
      FactorizationState T ((T + 1) * Fintype.card n_x) l
  | 0, _ => initFactorizationState T ((T + 1) * Fintype.card n_x)
  | l + 1, hl =>
      stepFactorizationState ε X (Nat.lt_of_succ_le hl)
        (runFactorization T ε X l (Nat.le_of_succ_le hl))

/-- Band (number of transmitted messages) returned by Algorithm 1 on `(X, ε)`. -/
@[expose]
noncomputable def approxCausalBand (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) : ℕ :=
  (runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl).band

/-- Definitional unfolding of `approxCausalBand`. -/
lemma approxCausalBand_def (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    approxCausalBand T ε X =
      (runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl).band :=
  rfl

/-- Decoder matrix `D` returned by Algorithm 1 on `(X, ε)`. -/
@[expose]
noncomputable def approxCausalDec (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    Matrix (Fin (T + 1) × n_u) (Fin (approxCausalBand T ε X)) ℝ :=
  (runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl).dec.submatrix
    (rowIndexEquiv T n_u) id

/-- Definitional unfolding of `approxCausalDec`. -/
lemma approxCausalDec_def (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    approxCausalDec T ε X =
      (runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl).dec.submatrix
        (rowIndexEquiv T n_u) id :=
  rfl

/-- Encoder matrix `E` returned by Algorithm 1 on `(X, ε)`. -/
@[expose]
noncomputable def approxCausalEnc (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    Matrix (Fin (approxCausalBand T ε X)) (Fin (T + 1) × n_x) ℝ :=
  (runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl).enc.submatrix
    id (colIndexEquiv T n_x)

/-- Definitional unfolding of `approxCausalEnc`. -/
lemma approxCausalEnc_def (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    approxCausalEnc T ε X =
      (runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl).enc.submatrix
        id (colIndexEquiv T n_x) :=
  rfl

/-- Monotone transmission schedule returned by Algorithm 1 on `(X, ε)`. -/
@[expose]
noncomputable def approxCausalTxTime (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    Fin (approxCausalBand T ε X) → Fin (T + 1) :=
  (runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl).txTime

/-- Definitional unfolding of `approxCausalTxTime`. -/
lemma approxCausalTxTime_def (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    approxCausalTxTime T ε X =
      (runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl).txTime :=
  rfl

end Algorithm1

/-! ### 3. Internal Step Invariants and Theorem 2 Proofs -/

section Theorem2Proofs

private lemma fin_snoc_monotone {b : ℕ} {α : Type*} [Preorder α]
    {f : Fin b → α} (hf : Monotone f) {x : α} (hx : ∀ k : Fin b, f k ≤ x) :
    Monotone (Fin.snoc f x) := by
  intro i j hij
  revert hij
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · intro hij
    have hj : j = Fin.last b := le_antisymm (Fin.le_last j) hij
    subst hj
    exact le_rfl
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · intro _
      simp [Fin.snoc_castSucc, Fin.snoc_last, hx i₀]
    · intro hij
      simp only [Fin.snoc_castSucc]
      exact hf (Fin.castSucc_le_castSucc_iff.mp hij)

private lemma submatrix_finSumFinEquiv_fromRows {m n : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    M.submatrix finSumFinEquiv id =
      Matrix.fromRows (M.submatrix (Fin.castAdd 1) id)
        (Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ M (Fin.last m) j) := by
  ext p j
  cases p with
  | inl i =>
    simp [finSumFinEquiv, Fin.castAdd]
  | inr i =>
    fin_cases i
    rfl

private lemma l2_opNorm_eq_submatrix_finSumFinEquiv {m n : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    ‖M‖ = ‖M.submatrix finSumFinEquiv id‖ := by
  refine le_antisymm ?_ ?_
  · have hM : M = (M.submatrix finSumFinEquiv id).submatrix finSumFinEquiv.symm id := by
      ext i j
      simp
    calc ‖M‖
        = ‖(M.submatrix finSumFinEquiv id).submatrix finSumFinEquiv.symm id‖ := by rw [← hM]
      _ ≤ ‖M.submatrix finSumFinEquiv id‖ :=
        l2_opNorm_subRows_le _ finSumFinEquiv.symm.injective
  · exact l2_opNorm_subRows_le _ finSumFinEquiv.injective

private lemma l2_opNorm_submatrix_equiv {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (M : Matrix m₁ n₁ ℝ) (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁) :
    ‖M.submatrix e₁ e₂‖ = ‖M‖ := by
  refine le_antisymm (Matrix.l2_opNorm_submatrix_le M e₁.injective e₂.injective) ?_
  have hM : M = (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by
    ext i j
    simp
  calc ‖M‖
      = ‖(M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm‖ := by rw [← hM]
    _ ≤ ‖M.submatrix e₁ e₂‖ :=
      Matrix.l2_opNorm_submatrix_le _ e₁.symm.injective e₂.symm.injective

private lemma submatrix_castLE_succ_finSumFinEquiv {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hl : l + 1 ≤ m) :
    (A.submatrix (Fin.castLE hl) id).submatrix finSumFinEquiv id =
      Matrix.fromRows (A.submatrix (Fin.castLE (Nat.le_of_succ_le hl)) id)
        (Matrix.of fun _ j ↦ A ⟨l, Nat.lt_of_succ_le hl⟩ j) := by
  rw [submatrix_finSumFinEquiv_fromRows]
  congr 1

private lemma runFactorization_causal_inv {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hX : X.IsBlockLowerTriangular) (ε : ℝ) :
    ∀ (l : ℕ) (hl : l ≤ (T + 1) * Fintype.card n_u),
      let st := runFactorization T ε X l hl
      Monotone st.txTime ∧
      (∀ k : Fin st.band, (st.txTime k).val ≤ l / Fintype.card n_u) ∧
      (∀ (k : Fin st.band) (r : Fin l),
        ((rowIndexEquiv T n_u).symm ⟨r.val, lt_of_lt_of_le r.isLt hl⟩).1 < st.txTime k →
          st.dec r k = 0) ∧
      (∀ (k : Fin st.band) (c : Fin ((T + 1) * Fintype.card n_x)),
        st.txTime k < ((colIndexEquiv T n_x).symm c).1 → st.enc k c = 0)
  | 0, _ => by
    refine ⟨fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | l + 1, hl => by
    have hlt : l < (T + 1) * Fintype.card n_u := Nat.lt_of_succ_le hl
    have hle : l ≤ (T + 1) * Fintype.card n_u := Nat.le_of_lt hlt
    obtain ⟨hmono, htime_le, hdec, henc⟩ := runFactorization_causal_inv hX ε l hle
    set st := runFactorization T ε X l hle
    set eRow := rowIndexEquiv T n_u
    set eCol := colIndexEquiv T n_x
    set X_flat := X.submatrix eRow.symm eCol.symm
    set x_row : Matrix (Fin 1) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
      Matrix.of fun _ j ↦ X_flat ⟨l, hlt⟩ j
    set R₀ : Matrix (Fin l) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
      X_flat.submatrix (Fin.castLE hle) id - st.dec * st.enc
    set t_l : Fin (T + 1) := (eRow.symm ⟨l, hlt⟩).1
    have ht_l_val : t_l.val = l / Fintype.card n_u := rowIndexEquiv_symm_fst_val T n_u ⟨l, hlt⟩
    have hdiv_le : l / Fintype.card n_u ≤ (l + 1) / Fintype.card n_u :=
      Nat.div_le_div_right (Nat.le_succ l)
    dsimp only [runFactorization]
    by_cases hex : ∃ d : Matrix (Fin 1) (Fin st.band) ℝ,
        ‖Matrix.fromRows R₀ (x_row - d * st.enc)‖ ≤ ε
    · rw [stepFactorizationState_of_exists ε X hlt st hex]
      dsimp only
      refine ⟨hmono, fun k ↦ (htime_le k).trans hdiv_le, ?_, henc⟩
      intro k r hr
      revert hr
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
      · intro hr
        have hle_tl : (st.txTime k).val ≤ ((eRow.symm ⟨l, hlt⟩).1).val := by
          rw [rowIndexEquiv_symm_fst_val]
          exact htime_le k
        exact absurd hr (not_lt_of_ge hle_tl)
      · intro hr
        rw [appendRow_castSucc]
        exact hdec k r₀ hr
    · rw [stepFactorizationState_of_not_exists ε X hlt st hex]
      dsimp only
      have hx_le_tl : ∀ k : Fin st.band, st.txTime k ≤ t_l := by
        intro k
        rw [← Fin.val_fin_le, ht_l_val]
        exact htime_le k
      refine ⟨fin_snoc_monotone hmono hx_le_tl, ?_, ?_, ?_⟩
      · intro k
        refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
        · simpa [Fin.snoc_last, rowIndexEquiv_symm_fst_val] using hdiv_le
        · simpa [Fin.snoc_castSucc] using (htime_le k₀).trans hdiv_le
      · intro k r hr
        revert hr
        refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
        · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
          · intro hr
            simp only [Fin.snoc_last] at hr
            exact absurd hr (lt_irrefl _)
          · intro _
            exact appendDiagOne_last_castSucc st.dec k₀
        · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
          · intro _
            exact appendDiagOne_castSucc_last st.dec r₀
          · intro hr
            simp only [Fin.snoc_castSucc] at hr
            rw [appendDiagOne_castSucc_castSucc]
            exact hdec k₀ r₀ hr
      · intro k c hc
        revert hc
        refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
        · intro hc
          simp only [Fin.snoc_last] at hc
          rw [appendRow_last, Matrix.of_apply]
          exact hX (eRow.symm ⟨l, hlt⟩).1 (eCol.symm c).1 (eRow.symm ⟨l, hlt⟩).2
            (eCol.symm c).2 hc
        · intro hc
          simp only [Fin.snoc_castSucc] at hc
          rw [appendRow_castSucc]
          exact henc k₀ c hc

private lemma runFactorization_norm_inv {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (l : ℕ) (hl : l ≤ (T + 1) * Fintype.card n_u),
      let st := runFactorization T ε X l hl
      let X_flat := X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm
      ‖X_flat.submatrix (Fin.castLE hl) id - st.dec * st.enc‖ ≤ ε
  | 0, _ => by
    have hzero :
        (X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm).submatrix
          (Fin.castLE (Nat.zero_le _)) id -
        (runFactorization T ε X 0 (Nat.zero_le _)).dec *
        (runFactorization T ε X 0 (Nat.zero_le _)).enc = 0 := by
      ext r c
      exact r.elim0
    simpa [hzero] using hε
  | l + 1, hl => by
    have hlt : l < (T + 1) * Fintype.card n_u := Nat.lt_of_succ_le hl
    have hle : l ≤ (T + 1) * Fintype.card n_u := Nat.le_of_lt hlt
    have ih := runFactorization_norm_inv X hε l hle
    set st := runFactorization T ε X l hle
    set X_flat := X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm
    set x_row : Matrix (Fin 1) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
      Matrix.of fun _ j ↦ X_flat ⟨l, hlt⟩ j
    set R₀ : Matrix (Fin l) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
      X_flat.submatrix (Fin.castLE hle) id - st.dec * st.enc
    have hX_split := submatrix_castLE_succ_finSumFinEquiv X_flat hl
    dsimp only [runFactorization]
    by_cases hex : ∃ d : Matrix (Fin 1) (Fin st.band) ℝ,
        ‖Matrix.fromRows R₀ (x_row - d * st.enc)‖ ≤ ε
    · rw [stepFactorizationState_of_exists ε X hlt st hex]
      dsimp only
      rw [l2_opNorm_eq_submatrix_finSumFinEquiv]
      have hdiff :
          (X_flat.submatrix (Fin.castLE hl) id -
            appendRow st.dec (rowApproxMinimizer R₀ x_row st.enc) * st.enc).submatrix
            finSumFinEquiv id =
          Matrix.fromRows R₀ (x_row - rowApproxMinimizer R₀ x_row st.enc * st.enc) := by
        rw [appendRow_mul]
        ext p j
        cases p with
        | inl i =>
          have h1 := congrFun (congrFun hX_split (Sum.inl i)) j
          simp only [Matrix.submatrix_apply, Matrix.fromRows_apply_inl, id_eq] at h1
          have h2 := congrFun (congrFun (appendRow_submatrix_finSumFinEquiv
            (st.dec * st.enc) (rowApproxMinimizer R₀ x_row st.enc * st.enc)) (Sum.inl i)) j
          simp only [Matrix.submatrix_apply, Matrix.fromRows_apply_inl, id_eq] at h2
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.fromRows_apply_inl, id_eq]
          rw [h1, h2]
          rfl
        | inr i =>
          have h1 := congrFun (congrFun hX_split (Sum.inr i)) j
          simp only [Matrix.submatrix_apply, Matrix.fromRows_apply_inr, id_eq] at h1
          have h2 := congrFun (congrFun (appendRow_submatrix_finSumFinEquiv
            (st.dec * st.enc) (rowApproxMinimizer R₀ x_row st.enc * st.enc)) (Sum.inr i)) j
          simp only [Matrix.submatrix_apply, Matrix.fromRows_apply_inr, id_eq] at h2
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.fromRows_apply_inr, id_eq]
          rw [h1, h2]
      rw [hdiff]
      exact (exists_row_approx_le_iff_minimizer R₀ x_row st.enc ε).mp hex
    · rw [stepFactorizationState_of_not_exists ε X hlt st hex]
      dsimp only
      rw [l2_opNorm_eq_submatrix_finSumFinEquiv]
      have hdiff :
          (X_flat.submatrix (Fin.castLE hl) id -
            appendDiagOne st.dec * appendRow st.enc x_row).submatrix
            finSumFinEquiv id =
          Matrix.fromRows R₀ (0 : Matrix (Fin 1) (Fin ((T + 1) * Fintype.card n_x)) ℝ) := by
        rw [appendDiagOne_mul_appendRow]
        ext p j
        cases p with
        | inl i =>
          have h1 := congrFun (congrFun hX_split (Sum.inl i)) j
          simp only [Matrix.submatrix_apply, Matrix.fromRows_apply_inl, id_eq] at h1
          have h2 := congrFun (congrFun (appendRow_submatrix_finSumFinEquiv
            (st.dec * st.enc) x_row) (Sum.inl i)) j
          simp only [Matrix.submatrix_apply, Matrix.fromRows_apply_inl, id_eq] at h2
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.fromRows_apply_inl, id_eq]
          rw [h1, h2]
          rfl
        | inr i =>
          have h1 := congrFun (congrFun hX_split (Sum.inr i)) j
          simp only [Matrix.submatrix_apply, Matrix.fromRows_apply_inr, id_eq] at h1
          have h2 := congrFun (congrFun (appendRow_submatrix_finSumFinEquiv
            (st.dec * st.enc) x_row) (Sum.inr i)) j
          simp only [Matrix.submatrix_apply, Matrix.fromRows_apply_inr, id_eq] at h2
          simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.fromRows_apply_inr, id_eq]
          rw [h1, h2, sub_self]
          rfl
      rw [hdiff, l2_opNorm_fromRows_zero_bottom]
      exact ih

private lemma linearIndependent_fin_snoc {b : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    {v : Fin b → V} (hv : LinearIndependent ℝ v) {x : V}
    (hx : x ∉ Submodule.span ℝ (Set.range v)) :
    LinearIndependent ℝ (Fin.snoc v x) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hgb : g (Fin.last b) = 0 := by
    by_contra hne
    have hmem : x ∈ Submodule.span ℝ (Set.range v) := by
      have hx_eq : x = ∑ i : Fin b, (-(g (Fin.last b))⁻¹ * g i.castSucc) • v i := by
        have h1 : g (Fin.last b) • x = -∑ i : Fin b, g i.castSucc • v i :=
          eq_neg_of_add_eq_zero_right hg
        calc x
            = (g (Fin.last b))⁻¹ • (g (Fin.last b) • x) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (g (Fin.last b))⁻¹ • (-∑ i : Fin b, g i.castSucc • v i) := by rw [h1]
          _ = ∑ i : Fin b, (-(g (Fin.last b))⁻¹ * g i.castSucc) • v i := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul, ← neg_smul, neg_mul]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hx hmem
  rw [hgb, zero_smul, add_zero] at hg
  have hgi := hv (fun i ↦ g i.castSucc) hg
  intro i
  refine Fin.lastCases hgb (fun i₀ ↦ hgi i₀) i

private lemma span_range_fin_snoc {b : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (v : Fin b → V) (x : V) :
    Submodule.span ℝ (Set.range (Fin.snoc v x)) =
      (ℝ ∙ x) ⊔ Submodule.span ℝ (Set.range v) := by
  have hrange : Set.range (Fin.snoc v x) = insert x (Set.range v) := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (Or.inl (by simp)) (fun i₀ ↦ Or.inr ⟨i₀, by simp⟩) i
    · rintro (rfl | ⟨i₀, rfl⟩)
      · exact ⟨Fin.last b, by simp⟩
      · exact ⟨i₀.castSucc, by simp⟩
  rw [hrange, Submodule.span_insert]

private lemma runFactorization_zero_inv {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    ∀ (l : ℕ) (hl : l ≤ (T + 1) * Fintype.card n_u),
      let st := runFactorization T 0 X l hl
      let X_flat := X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm
      LinearIndependent ℝ (fun k : Fin st.band ↦ st.enc k) ∧
      Submodule.span ℝ (Set.range fun k : Fin st.band ↦ st.enc k) =
        Submodule.span ℝ (Set.range fun r : Fin l ↦ X_flat (Fin.castLE hl r))
  | 0, _ => by
    simp only [runFactorization, initFactorizationState]
    refine ⟨linearIndependent_empty_type, ?_⟩
    have h2 : (Set.range fun r : Fin 0 ↦
        (X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm)
          (Fin.castLE (Nat.zero_le _) r)) = ∅ := Set.range_eq_empty _
    simp [h2]
  | l + 1, hl => by
    have hlt : l < (T + 1) * Fintype.card n_u := Nat.lt_of_succ_le hl
    have hle : l ≤ (T + 1) * Fintype.card n_u := Nat.le_of_lt hlt
    obtain ⟨hli, hspan⟩ := runFactorization_zero_inv X l hle
    have hres_norm := runFactorization_norm_inv X le_rfl l hle
    set st := runFactorization T 0 X l hle
    set X_flat := X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm
    set R₀ : Matrix (Fin l) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
      X_flat.submatrix (Fin.castLE hle) id - st.dec * st.enc
    set x_row : Matrix (Fin 1) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
      Matrix.of fun _ j ↦ X_flat ⟨l, hlt⟩ j
    change ‖R₀‖ ≤ 0 at hres_norm
    have hR₀ : R₀ = 0 := norm_le_zero_iff.mp hres_norm
    have hspan_succ :
        Submodule.span ℝ (Set.range fun r : Fin (l + 1) ↦ X_flat (Fin.castLE hl r)) =
          (ℝ ∙ X_flat ⟨l, hlt⟩) ⊔
            Submodule.span ℝ (Set.range fun r : Fin l ↦ X_flat (Fin.castLE hle r)) := by
      have heq : (fun r : Fin (l + 1) ↦ X_flat (Fin.castLE hl r)) =
          Fin.snoc (fun r : Fin l ↦ X_flat (Fin.castLE hle r)) (X_flat ⟨l, hlt⟩) := by
        ext r j
        refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
        · rw [Fin.snoc_last]
          rfl
        · simp [Fin.snoc_castSucc]
      rw [heq, span_range_fin_snoc]
    have hex_iff :
        (∃ d : Matrix (Fin 1) (Fin st.band) ℝ,
          ‖Matrix.fromRows R₀ (x_row - d * st.enc)‖ ≤ 0) ↔
          X_flat ⟨l, hlt⟩ ∈ Submodule.span ℝ (Set.range fun k : Fin st.band ↦ st.enc k) := by
      rw [Submodule.mem_span_range_iff_exists_fun ℝ]
      constructor
      · rintro ⟨d, hd⟩
        have hmat : Matrix.fromRows R₀ (x_row - d * st.enc) = 0 := norm_le_zero_iff.mp hd
        refine ⟨fun k ↦ d 0 k, ?_⟩
        ext j
        have hj := congrFun (congrFun hmat (Sum.inr 0)) j
        simp only [Matrix.fromRows_apply_inr, Matrix.sub_apply, Matrix.zero_apply,
          sub_eq_zero] at hj
        simpa [x_row, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using hj.symm
      · rintro ⟨c, hc⟩
        refine ⟨Matrix.of fun _ k ↦ c k, ?_⟩
        have hmat : Matrix.fromRows R₀ (x_row - (Matrix.of fun _ k ↦ c k) * st.enc) = 0 := by
          ext p j
          cases p with
          | inl i =>
            simp [hR₀]
          | inr i =>
            fin_cases i
            have hj := congrFun hc j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
            simp [x_row, Matrix.mul_apply, hj]
        rw [hmat, norm_zero]
    dsimp only [runFactorization]
    by_cases hex' : ∃ d : Matrix (Fin 1) (Fin st.band) ℝ,
        ‖Matrix.fromRows R₀ (x_row - d * st.enc)‖ ≤ 0
    · rw [stepFactorizationState_of_exists 0 X hlt st hex']
      refine ⟨hli, ?_⟩
      have hmem : X_flat ⟨l, hlt⟩ ∈ Submodule.span ℝ (Set.range fun k : Fin st.band ↦ st.enc k) :=
        hex_iff.mp hex'
      rw [hspan_succ, ← hspan, sup_of_le_right]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    · rw [stepFactorizationState_of_not_exists 0 X hlt st hex']
      have hnot_mem :
          X_flat ⟨l, hlt⟩ ∉ Submodule.span ℝ (Set.range fun k : Fin st.band ↦ st.enc k) :=
        fun hm ↦ hex' (hex_iff.mpr hm)
      have henc_snoc :
          (fun k : Fin (st.band + 1) ↦ appendRow st.enc x_row k) =
            Fin.snoc (fun k : Fin st.band ↦ st.enc k) (X_flat ⟨l, hlt⟩) := by
        ext k j
        refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
        · simp [Fin.snoc_last, x_row]
        · simp [Fin.snoc_castSucc]
      refine ⟨?_, ?_⟩
      · rw [henc_snoc]
        exact linearIndependent_fin_snoc hli hnot_mem
      · rw [henc_snoc, span_range_fin_snoc, hspan, hspan_succ]

private lemma runFactorization_zero_band_of_norm_le {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {ε : ℝ} (hnorm : ‖X‖ ≤ ε) :
    ∀ (l : ℕ) (hl : l ≤ (T + 1) * Fintype.card n_u),
      (runFactorization T ε X l hl).band = 0
  | 0, _ => rfl
  | l + 1, hl => by
    have hlt : l < (T + 1) * Fintype.card n_u := Nat.lt_of_succ_le hl
    have hle : l ≤ (T + 1) * Fintype.card n_u := Nat.le_of_lt hlt
    have ih := runFactorization_zero_band_of_norm_le hnorm l hle
    set st := runFactorization T ε X l hle
    have hprod_zero : st.dec * st.enc = 0 := by
      ext r c
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact Fin.elim0 (ih ▸ k)
    set X_flat := X.submatrix (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm
    set x_row : Matrix (Fin 1) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
      Matrix.of fun _ j ↦ X_flat ⟨l, hlt⟩ j
    set R₀ : Matrix (Fin l) (Fin ((T + 1) * Fintype.card n_x)) ℝ :=
      X_flat.submatrix (Fin.castLE hle) id - st.dec * st.enc
    have hX_split := submatrix_castLE_succ_finSumFinEquiv X_flat hl
    have hex : ∃ d : Matrix (Fin 1) (Fin st.band) ℝ,
        ‖Matrix.fromRows R₀ (x_row - d * st.enc)‖ ≤ ε := by
      refine ⟨0, ?_⟩
      have hmat :
          Matrix.fromRows R₀ (x_row - (0 : Matrix (Fin 1) (Fin st.band) ℝ) * st.enc) =
            (X_flat.submatrix (Fin.castLE hl) id).submatrix finSumFinEquiv id := by
        rw [hX_split]
        ext p j
        cases p with
        | inl i =>
          simp [R₀, hprod_zero]
        | inr i =>
          fin_cases i
          simp
          rfl
      rw [hmat, ← l2_opNorm_eq_submatrix_finSumFinEquiv]
      have hsub_le : ‖X_flat.submatrix (Fin.castLE hl) id‖ ≤ ‖X_flat‖ :=
        l2_opNorm_subRows_le _ (Fin.castLE_injective hl)
      have hflat_eq : ‖X_flat‖ = ‖X‖ :=
        l2_opNorm_submatrix_equiv X (rowIndexEquiv T n_u).symm (colIndexEquiv T n_x).symm
      exact hsub_le.trans (hflat_eq.le.trans hnorm)
    simp only [runFactorization, stepFactorizationState]
    split_ifs with hex'
    · exact ih
    · exact absurd hex hex'

end Theorem2Proofs

/-! ### 4. Theorem 2 (`thm:causalFactorization`) and Corollaries -/

section Theorem2

/-- The decoder and encoder matrices returned by Algorithm 1 satisfy `CausalConstraint` whenever
`X` is block lower triangular. -/
theorem approxCausal_causalConstraint {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hX : X.IsBlockLowerTriangular) (ε : ℝ) :
    CausalConstraint (approxCausalDec T ε X) (approxCausalEnc T ε X) := by
  obtain ⟨hmono, _, hdec, henc⟩ :=
    runFactorization_causal_inv hX ε ((T + 1) * Fintype.card n_u) le_rfl
  refine ⟨approxCausalTxTime T ε X, hmono, ?_, ?_⟩
  · intro k s i hst
    simp only [approxCausalDec_def]
    rw [approxCausalTxTime_def] at hst
    exact hdec k (rowIndexEquiv T n_u (s, i)) (by simpa using hst)
  · intro k τ j htτ
    simp only [approxCausalEnc_def]
    rw [approxCausalTxTime_def] at htτ
    exact henc k (colIndexEquiv T n_x (τ, j)) (by simpa using htτ)

/-- For `ε ≥ 0`, the approximation residual `‖X - D * E‖` of Algorithm 1 is at most `ε`. -/
theorem approxCausal_norm_sub_le {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ‖X - approxCausalDec T ε X * approxCausalEnc T ε X‖ ≤ ε := by
  have hflat := runFactorization_norm_inv X hε ((T + 1) * Fintype.card n_u) le_rfl
  set st := runFactorization T ε X ((T + 1) * Fintype.card n_u) le_rfl
  set eRow := rowIndexEquiv T n_u
  set eCol := colIndexEquiv T n_x
  have hsub :
      (X - approxCausalDec T ε X * approxCausalEnc T ε X).submatrix eRow.symm eCol.symm =
        (X.submatrix eRow.symm eCol.symm).submatrix (Fin.castLE le_rfl) id - st.dec * st.enc := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, id_eq, Fin.castLE_rfl]
    refine congrArg (X (eRow.symm r) (eCol.symm c) - ·) ?_
    change ((st.dec.submatrix eRow id) * (st.enc.submatrix id eCol)) (eRow.symm r) (eCol.symm c) =
      (st.dec * st.enc) r c
    simp [Matrix.mul_apply]
  rw [← l2_opNorm_submatrix_equiv _ eRow.symm eCol.symm, hsub]
  exact hflat

/-- First part of Theorem 2 (`thm:causalFactorization`): for any block-lower-triangular matrix `X`
and `ε ≥ 0`, Algorithm 1 returns an `ε`-causal factorization of `X`. -/
theorem theorem2_eps_causal {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hX : X.IsBlockLowerTriangular) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsCausalFactorization ε X (approxCausalDec T ε X) (approxCausalEnc T ε X) :=
  ⟨hX, approxCausal_norm_sub_le X hε, approxCausal_causalConstraint hX ε⟩

/-- Second part of Theorem 2 (`thm:causalFactorization`): when `ε = 0`, the band returned by
Algorithm 1 equals `X.rank`. -/
theorem theorem2_rank_of_zero {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Fintype n_u]
    (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    approxCausalBand T 0 X = X.rank := by
  set m := (T + 1) * Fintype.card n_u
  set n_col := (T + 1) * Fintype.card n_x
  set eRow := rowIndexEquiv T n_u
  set eCol := colIndexEquiv T n_x
  set X_flat : Matrix (Fin m) (Fin n_col) ℝ := X.submatrix eRow.symm eCol.symm
  obtain ⟨hli, hspan⟩ := runFactorization_zero_inv X m le_rfl
  set st := runFactorization T 0 X m le_rfl
  let W : Submodule ℝ (Fin n_col → ℝ) :=
    Submodule.span ℝ (Set.range fun r : Fin m ↦ X_flat r)
  have hbasis_span : Submodule.span ℝ (Set.range fun k : Fin st.band ↦ st.enc k) = W := by
    simpa [W, X_flat, Fin.castLE_refl] using hspan
  have hfinrank_W : Module.finrank ℝ W = st.band := by
    rw [← hbasis_span, finrank_span_eq_card hli, Fintype.card_fin]
  have hW_eq_range : W = LinearMap.range X_flat.transpose.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single r 1, ?_⟩
      ext c
      simp
    · rintro _ ⟨v, rfl⟩
      have hvec : Matrix.mulVec X_flat.transpose v = ∑ r : Fin m, v r • X_flat r := by
        ext c
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [Matrix.mulVecLin_apply, hvec]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hrank_flat : X_flat.rank = st.band := by
    rw [← Matrix.rank_transpose, Matrix.rank, ← hW_eq_range, hfinrank_W]
  have hrank_eq : X_flat.rank = X.rank := by
    refine le_antisymm ?_ ?_
    · simp [X_flat]
    · have hX_eq : X = X_flat.submatrix eRow eCol := by
        ext i j
        simp [X_flat]
      calc X.rank
          = (X_flat.submatrix eRow eCol).rank := by rw [← hX_eq]
        _ ≤ X_flat.rank := Matrix.rank_submatrix_le X_flat eRow eCol
  rw [approxCausalBand_def, ← hrank_flat, hrank_eq]

/-- Third part of Theorem 2 (`thm:causalFactorization`): when `‖X‖ ≤ ε`, the band returned by
Algorithm 1 is zero. -/
theorem theorem2_zero_band_of_norm_le {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {ε : ℝ} (hnorm : ‖X‖ ≤ ε) :
    approxCausalBand T ε X = 0 :=
  runFactorization_zero_band_of_norm_le hnorm ((T + 1) * Fintype.card n_u) le_rfl

/-- Theorem 2 (`thm:causalFactorization`): for any block-lower-triangular matrix `X` and `ε ≥ 0`,
Algorithm 1 returns an `ε`-causal factorization of `X`, with band `X.rank` when `ε = 0` and band
`0` when `‖X‖ ≤ ε`. -/
theorem theorem2_approx_causal_factorization {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hX : X.IsBlockLowerTriangular) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsCausalFactorization ε X (approxCausalDec T ε X) (approxCausalEnc T ε X) ∧
      (ε = 0 → approxCausalBand T ε X = X.rank) ∧
      (‖X‖ ≤ ε → approxCausalBand T ε X = 0) :=
  ⟨theorem2_eps_causal hX hε,
   fun h0 ↦ h0 ▸ theorem2_rank_of_zero X,
   theorem2_zero_band_of_norm_le⟩

/-- Every block-lower-triangular matrix `X` admits an exact causal factorization of band `X.rank`.
-/
theorem exists_exact_causal_factorization {T : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [Finite n_u]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hX : X.IsBlockLowerTriangular) :
    ∃ (D_mat : Matrix (Fin (T + 1) × n_u) (Fin X.rank) ℝ)
      (E_mat : Matrix (Fin X.rank) (Fin (T + 1) × n_x) ℝ),
      IsCausalFactorization X D_mat E_mat := by
  classical
  let _ := Fintype.ofFinite n_u
  have heps : IsEpsCausalFactorization 0 X (approxCausalDec T 0 X) (approxCausalEnc T 0 X) :=
    theorem2_eps_causal hX le_rfl
  have hexact : IsCausalFactorization X (approxCausalDec T 0 X) (approxCausalEnc T 0 X) :=
    (isEpsCausalFactorization_zero_iff).mp heps
  have hr : approxCausalBand T 0 X = X.rank := theorem2_rank_of_zero X
  refine ⟨(approxCausalDec T 0 X).submatrix id (finCongr hr.symm),
    (approxCausalEnc T 0 X).submatrix (finCongr hr.symm) id, ?_⟩
  rcases hexact with ⟨hblt, hmul, t, hmono, hD, hE⟩
  refine ⟨hblt, ?_, t ∘ finCongr hr.symm, fun a b hab ↦ hmono hab, ?_, ?_⟩
  · ext p q
    conv_lhs => rw [hmul]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact (Fintype.sum_equiv (finCongr hr.symm) _ _ fun _ ↦ rfl).symm
  · intro k s i hst
    exact hD (finCongr hr.symm k) s i hst
  · intro k τ j htτ
    exact hE (finCongr hr.symm k) τ j htτ

/-- The band `r` of any exact causal factorization of `X` is at least `X.rank`. -/
theorem rank_le_band_of_isCausalFactorization {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    [Fintype n_x]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (h : IsCausalFactorization X D_mat E_mat) :
    X.rank ≤ r := by
  rcases h with ⟨_, rfl, _⟩
  simpa using (Matrix.rank_mul_le_right D_mat E_mat).trans (Matrix.rank_le_card_height E_mat)

/-- The rank of the approximating product `D_mat * E_mat` in any `ε`-causal factorization of band
`r` is at most `r`. -/
theorem rank_approx_le_band_of_isEpsCausalFactorization {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    {ε : ℝ} {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (_h : IsEpsCausalFactorization ε X D_mat E_mat) :
    (D_mat * E_mat).rank ≤ r := by
  simpa using (Matrix.rank_mul_le_right D_mat E_mat).trans (Matrix.rank_le_card_height E_mat)

end Theorem2

end Papers.arxiv_2408_04012
