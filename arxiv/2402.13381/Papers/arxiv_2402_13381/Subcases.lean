module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v2), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13381.HSSRankProfile

/-!
# Sequentially and Hierarchically Semi-Separable Matrices as TSS Subcases

This module formalizes sequentially semi-separable (SSS) matrices and their exact bidirectional
unification as path-graph tree semi-separable (TSS) matrices, and re-exports the binary-tree
hierarchically semi-separable (HSS) unification from Sections 2.1, 2.2, and 3.4 of Govindarajan
and Chandrasekaran, *Tree Semi-separable Matrices* (`arXiv:2402.13381v2`), under standard Lean
axioms.

## Main declarations

- `finPredStep`, `SSSGenerator`, `SSSGenerator.reindexState`,
  `SSSGenerator.lowerTransfer`, `SSSGenerator.upperTransfer`,
  `SSSGenerator.toMatrix`, `SSSGenerator.sigmaBlock_toMatrix_self`,
  `SSSGenerator.sigmaBlock_toMatrix_of_gt`, `SSSGenerator.lowerCSucc`,
  `SSSGenerator.upperPSucc`, `SSSGenerator.sigmaBlock_toMatrix_succ_left`,
  `SSSGenerator.sigmaBlock_toMatrix_of_lt`,
  `SSSGenerator.sigmaBlock_toMatrix_succ_right`,
  `SSSGenerator.toMatrix_reindexState`.
- `pathLowerDart`, `pathUpperDart`, `pathGraphDartState`,
  `pathGraphDartStateLowerEquiv`, `pathGraphDartStateUpperEquiv`,
  `dist_pathGraph_last`, `isChild_pathGraph_last_iff`,
  `siblings_pathGraph_last`, `SSSGenerator.toTSSGenerator`,
  `TSSGenerator.toSSSGenerator`, `TSSGenerator.toSSSGenerator_toMatrix`,
  `SSSGenerator.toSSSGenerator_toTSSGenerator`,
  `SSSGenerator.toTSSGenerator_toMatrix`,
  `TSSGenerator.toSSSGenerator_spinners`, `SSSGenerator.toTSSGenerator_spinners`.
- `IsSSSWithRankProfile`, `pathGraphDartRankProfile`,
  `isSSSWithRankProfile_iff_isTSSWithRankProfile`,
  `isTSSWithRankProfile_pathGraph_iff_isSSSWithRankProfile`,
  `IsSSSWithRankProfile.hasGIRS_of_le`.
- `sssFourWitness`, `sssFourWitness_spec`,
  `exists_isSSSWithRankProfile_four`, `exists_not_isSSSWithRankProfile_four`.
- Re-exported HSS cluster trees, generators, TSS unification, rank-profile equivalence, GIRS
  inheritance, and 5-node witnesses from `Papers.arxiv_2402_13381.HSS`,
  `Papers.arxiv_2402_13381.HSSUnification`, and `Papers.arxiv_2402_13381.HSSRankProfile`.

## Source correspondence

Corresponds to `main.tex`: `\label{sec:review}`, and `\label{sec:HSSandSSSandTSS}`.

## Formalization Notes

None. (Minor typographic slips in `main.tex` are normalized directly: in `\label{sec:SSS}`,
causal and anti-causal state weights $\rho_{(i, i+1)}$ and $\rho_{(i+1, i)}$ are distinguished and
$\mathbf{Q}^i_{i+1}$ ranges over $1 \le i \le K - 1$; display slips in `\label{eq:SSSSn4}` and the
example spinner table $S^3$ in `\label{sec:HSSandSSSandTSS}` follow the general recurrences.)
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

/-! ## Section 1. Sequentially Semi-Separable (SSS) Matrices -/

/-- The predecessor adjacent-step interface `(i - 1, i)` for `i : Fin K` with `0 < i.1`. -/
abbrev finPredStep {K : ℕ} (i : Fin K) (hi : 0 < i.1) : {j : Fin K // j.1 + 1 < K} :=
  ⟨⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩, (Nat.sub_add_cancel hi).trans_lt i.2⟩

theorem finPredStep_def {K : ℕ} (i : Fin K) (hi : 0 < i.1) :
    finPredStep i hi =
      ⟨⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩,
        (Nat.sub_add_cancel hi).trans_lt i.2⟩ := rfl

/-- A *sequentially semi-separable (SSS) generator* over `K` block stages. -/
@[ext]
structure SSSGenerator (K : ℕ) (m n : Fin K → Type*)
    (σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type*) (R : Type*) where
  /-- Block-diagonal operator `D^i` at stage `i : Fin K`. -/
  diag : ∀ i : Fin K, Matrix (m i) (n i) R
  /-- Causal input-to-state operator `B^i_{i+1}` for `i.1 + 1 < K`. -/
  lowerB : ∀ (i : Fin K) (hi : i.1 + 1 < K), Matrix (σLower ⟨i, hi⟩) (n i) R
  /-- Causal state-to-state transition operator `U^i_{i+1, i-1}`. -/
  lowerU : ∀ (i : Fin K) (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < K),
    Matrix (σLower ⟨i, hi₁⟩) (σLower (finPredStep i hi₀)) R
  /-- Causal state-to-output operator `C^i_{i-1}` for `0 < i.1`. -/
  lowerC : ∀ (i : Fin K) (hi₀ : 0 < i.1), Matrix (m i) (σLower (finPredStep i hi₀)) R
  /-- Anti-causal input-to-state operator `P^i_{i-1}` for `0 < i.1`. -/
  upperP : ∀ (i : Fin K) (hi₀ : 0 < i.1), Matrix (σUpper (finPredStep i hi₀)) (n i) R
  /-- Anti-causal state-to-state transition operator `W^i_{i-1, i+1}`. -/
  upperW : ∀ (i : Fin K) (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < K),
    Matrix (σUpper (finPredStep i hi₀)) (σUpper ⟨i, hi₁⟩) R
  /-- Anti-causal state-to-output operator `Q^i_{i+1}` for `i.1 + 1 < K`. -/
  upperQ : ∀ (i : Fin K) (hi₁ : i.1 + 1 < K), Matrix (m i) (σUpper ⟨i, hi₁⟩) R

section SSSOperators

variable {K : ℕ} {m n : Fin K → Type*}
  {σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type*} {R : Type*}

/-- Reindex the causal and anti-causal state spaces of an SSS generator along equivalences. -/
def SSSGenerator.reindexState {σLower' σUpper' : {i : Fin K // i.1 + 1 < K} → Type*}
    (G : SSSGenerator K m n σLower σUpper R)
    (eL : ∀ s, σLower s ≃ σLower' s) (eU : ∀ s, σUpper s ≃ σUpper' s) :
    SSSGenerator K m n σLower' σUpper' R where
  diag := G.diag
  lowerB i hi := (G.lowerB i hi).submatrix (eL ⟨i, hi⟩).symm id
  lowerU i hi₀ hi₁ :=
    (G.lowerU i hi₀ hi₁).submatrix (eL ⟨i, hi₁⟩).symm (eL (finPredStep i hi₀)).symm
  lowerC i hi₀ := (G.lowerC i hi₀).submatrix id (eL (finPredStep i hi₀)).symm
  upperP i hi₀ := (G.upperP i hi₀).submatrix (eU (finPredStep i hi₀)).symm id
  upperW i hi₀ hi₁ :=
    (G.upperW i hi₀ hi₁).submatrix (eU (finPredStep i hi₀)).symm (eU ⟨i, hi₁⟩).symm
  upperQ i hi₁ := (G.upperQ i hi₁).submatrix id (eU ⟨i, hi₁⟩).symm

theorem SSSGenerator.reindexState_def {σLower' σUpper' : {i : Fin K // i.1 + 1 < K} → Type*}
    (G : SSSGenerator K m n σLower σUpper R)
    (eL : ∀ s, σLower s ≃ σLower' s) (eU : ∀ s, σUpper s ≃ σUpper' s) :
    G.reindexState eL eU =
      { diag := G.diag
        lowerB := fun i hi ↦ (G.lowerB i hi).submatrix (eL ⟨i, hi⟩).symm id
        lowerU := fun i hi₀ hi₁ ↦
          (G.lowerU i hi₀ hi₁).submatrix (eL ⟨i, hi₁⟩).symm (eL (finPredStep i hi₀)).symm
        lowerC := fun i hi₀ ↦ (G.lowerC i hi₀).submatrix id (eL (finPredStep i hi₀)).symm
        upperP := fun i hi₀ ↦ (G.upperP i hi₀).submatrix (eU (finPredStep i hi₀)).symm id
        upperW := fun i hi₀ hi₁ ↦
          (G.upperW i hi₀ hi₁).submatrix (eU (finPredStep i hi₀)).symm (eU ⟨i, hi₁⟩).symm
        upperQ := fun i hi₁ ↦ (G.upperQ i hi₁).submatrix id (eU ⟨i, hi₁⟩).symm } := rfl

/-- Causal `d`-step state-to-output chain `C^i_{i-1} * U^{i-1}_{i, i-2} * ⋯ * U^{u+1}_{u+2, u}`. -/
def SSSGenerator.lowerTransfer [Semiring R] [∀ s, Fintype (σLower s)]
    (G : SSSGenerator K m n σLower σUpper R) :
    ∀ (d : ℕ) {u i : Fin K} (hu : u.1 + 1 < K),
      u.1 + 1 + d = i.1 → Matrix (m i) (σLower ⟨u, hu⟩) R
  | 0, u, i, hu, hn =>
      have hi₀ : 0 < i.1 := by omega
      have hstep : finPredStep i hi₀ = ⟨u, hu⟩ := Subtype.ext (Fin.ext (by simp; omega))
      (G.lowerC i hi₀).submatrix id (Equiv.cast (congrArg σLower hstep.symm))
  | d + 1, u, i, hu, hn =>
      have hu' : (⟨u.1 + 1, hu⟩ : Fin K).1 + 1 < K := by simp; omega
      G.lowerTransfer d (u := ⟨u.1 + 1, hu⟩) (i := i) hu' (by simp; omega) *
        G.lowerU ⟨u.1 + 1, hu⟩ (Nat.succ_pos _) hu'

@[simp] theorem SSSGenerator.lowerTransfer_zero [Semiring R] [∀ s, Fintype (σLower s)]
    (G : SSSGenerator K m n σLower σUpper R) (u : Fin K) (hu : u.1 + 1 < K) :
    G.lowerTransfer 0 (u := u) (i := ⟨u.1 + 1, hu⟩) hu rfl =
      G.lowerC ⟨u.1 + 1, hu⟩ (Nat.succ_pos _) := rfl

@[simp] theorem SSSGenerator.lowerTransfer_succ [Semiring R] [∀ s, Fintype (σLower s)]
    (G : SSSGenerator K m n σLower σUpper R) (d : ℕ) {u i : Fin K} (hu : u.1 + 1 < K)
    (hn : u.1 + 1 + (d + 1) = i.1) :
    G.lowerTransfer (d + 1) hu hn =
      G.lowerTransfer d (u := ⟨u.1 + 1, hu⟩) (i := i) (by simp; omega) (by simp; omega) *
        G.lowerU ⟨u.1 + 1, hu⟩ (Nat.succ_pos _) (by simp; omega) := rfl

/-- Anti-causal `d`-step state-to-output chain
`Q^i_{i+1} * W^{i+1}_{i, i+2} * ⋯ * W^u_{u-1, u+1}`. -/
def SSSGenerator.upperTransfer [Semiring R] [∀ s, Fintype (σUpper s)]
    (G : SSSGenerator K m n σLower σUpper R) :
    ∀ (d : ℕ) {i u : Fin K} (hu : u.1 + 1 < K),
      i.1 + d = u.1 → Matrix (m i) (σUpper ⟨u, hu⟩) R
  | 0, i, u, hu, hn =>
      have hi : i.1 + 1 < K := by omega
      have hstep : (⟨i, hi⟩ : {x : Fin K // x.1 + 1 < K}) = ⟨u, hu⟩ := Subtype.ext (Fin.ext hn)
      (G.upperQ i hi).submatrix id (Equiv.cast (congrArg σUpper hstep.symm))
  | d + 1, i, u, hu, hn =>
      have hu₀ : 0 < u.1 := by omega
      G.upperTransfer d (i := i) (u := (finPredStep u hu₀).1) (finPredStep u hu₀).2
          (by simp; omega) *
        G.upperW u hu₀ hu

@[simp] theorem SSSGenerator.upperTransfer_zero [Semiring R] [∀ s, Fintype (σUpper s)]
    (G : SSSGenerator K m n σLower σUpper R) (i : Fin K) (hi : i.1 + 1 < K) :
    G.upperTransfer 0 (i := i) (u := i) hi rfl = G.upperQ i hi := rfl

@[simp] theorem SSSGenerator.upperTransfer_succ [Semiring R] [∀ s, Fintype (σUpper s)]
    (G : SSSGenerator K m n σLower σUpper R) (d : ℕ) {i u : Fin K} (hu : u.1 + 1 < K)
    (hn : i.1 + (d + 1) = u.1) :
    G.upperTransfer (d + 1) hu hn =
      G.upperTransfer d (i := i) (u := (finPredStep u (by omega)).1)
          (finPredStep u (by omega)).2 (by simp; omega) *
        G.upperW u (by omega) hu := rfl

section SSSMatrix

variable [Semiring R] [∀ s, Fintype (σLower s)] [∀ s, Fintype (σUpper s)]

/-- The block-partitioned sequentially semi-separable (SSS) matrix realized by generator `G`. -/
def SSSGenerator.toMatrix (G : SSSGenerator K m n σLower σUpper R) :
    Matrix (Σ i : Fin K, m i) (Σ j : Fin K, n j) R :=
  ofSigmaBlocks fun i j ↦
    if hji : j < i then
      have hj₁ : j.1 + 1 < K := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2
      G.lowerTransfer (i.1 - 1 - j.1) (u := j) (i := i) hj₁ (by omega) * G.lowerB j hj₁
    else if hij : i < j then
      have hj₀ : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
      G.upperTransfer (j.1 - 1 - i.1) (i := i) (u := (finPredStep j hj₀).1)
          (finPredStep j hj₀).2 (by simp; omega) * G.upperP j hj₀
    else
      (Fin.ext (by omega) : j = i) ▸ G.diag i

theorem SSSGenerator.toMatrix_def (G : SSSGenerator K m n σLower σUpper R) :
    G.toMatrix = ofSigmaBlocks fun (i j : Fin K) ↦
      if hji : j < i then
        have hj₁ : j.1 + 1 < K := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2
        G.lowerTransfer (i.1 - 1 - j.1) (u := j) (i := i) hj₁ (by omega) * G.lowerB j hj₁
      else if hij : i < j then
        have hj₀ : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
        G.upperTransfer (j.1 - 1 - i.1) (i := i) (u := (finPredStep j hj₀).1)
            (finPredStep j hj₀).2 (by simp; omega) * G.upperP j hj₀
      else
        (Fin.ext (by omega) : j = i) ▸ G.diag i := rfl

@[simp, grind =] theorem SSSGenerator.sigmaBlock_toMatrix_self
    (G : SSSGenerator K m n σLower σUpper R) (i : Fin K) :
    sigmaBlock G.toMatrix i i = G.diag i := by simp [SSSGenerator.toMatrix_def]

/-- Strictly lower-triangular `(i, j)` block (`j < i`) of an SSS matrix. -/
theorem SSSGenerator.sigmaBlock_toMatrix_of_gt (G : SSSGenerator K m n σLower σUpper R)
    {i j : Fin K} (hji : j < i) :
    sigmaBlock G.toMatrix i j =
      G.lowerTransfer (i.1 - 1 - j.1) (u := j) (i := i)
        (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2) (by omega) *
        G.lowerB j (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2) := by
  rw [SSSGenerator.toMatrix_def, sigmaBlock_ofSigmaBlocks]
  exact dite_eq_left_of_eq_true (eq_true hji)

/-- Adjacent causal output projection `C^{j+1}_j` typed directly over `σLower ⟨j, hj⟩`. -/
abbrev SSSGenerator.lowerCSucc (G : SSSGenerator K m n σLower σUpper R)
    (j : Fin K) (hj : j.1 + 1 < K) : Matrix (m ⟨j.1 + 1, hj⟩) (σLower ⟨j, hj⟩) R :=
  G.lowerC ⟨j.1 + 1, hj⟩ (Nat.succ_pos _)

/-- Adjacent anti-causal input projection `P^{i+1}_i` typed directly over `σUpper ⟨i, hi⟩`. -/
abbrev SSSGenerator.upperPSucc (G : SSSGenerator K m n σLower σUpper R)
    (i : Fin K) (hi : i.1 + 1 < K) : Matrix (σUpper ⟨i, hi⟩) (n ⟨i.1 + 1, hi⟩) R :=
  G.upperP ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)

/-- Subdiagonal adjacent `(j + 1, j)` block of an SSS matrix: `C^{j+1}_j * B^j_{j+1}`. -/
@[simp] theorem SSSGenerator.sigmaBlock_toMatrix_succ_left
    (G : SSSGenerator K m n σLower σUpper R) (j : Fin K) (hj : j.1 + 1 < K) :
    sigmaBlock G.toMatrix ⟨j.1 + 1, hj⟩ j = G.lowerCSucc j hj * G.lowerB j hj := by
  rw [G.sigmaBlock_toMatrix_of_gt (Fin.lt_def.mpr (Nat.lt_succ_self j.1))]
  have htr : ∀ (d : ℕ) (_ : d = 0) (hn : j.1 + 1 + d = (⟨j.1 + 1, hj⟩ : Fin K).1),
      G.lowerTransfer d (u := j) (i := ⟨j.1 + 1, hj⟩) hj hn = G.lowerCSucc j hj := by
    rintro _ rfl _; rfl
  exact congrArg (· * G.lowerB j hj) (htr _ (Nat.sub_self j.1) _)

/-- Strictly upper-triangular `(i, j)` block (`i < j`) of an SSS matrix. -/
theorem SSSGenerator.sigmaBlock_toMatrix_of_lt (G : SSSGenerator K m n σLower σUpper R)
    {i j : Fin K} (hij : i < j) :
    sigmaBlock G.toMatrix i j =
      G.upperTransfer (j.1 - 1 - i.1) (i := i)
        (u := (finPredStep j (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)).1)
        (finPredStep j (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)).2 (by simp; omega) *
        G.upperP j (Nat.lt_of_le_of_lt (Nat.zero_le _) hij) := by
  rw [SSSGenerator.toMatrix_def, sigmaBlock_ofSigmaBlocks,
    dite_eq_right_of_eq_false (eq_false (asymm hij)), dite_eq_left_of_eq_true (eq_true hij)]

/-- Superdiagonal adjacent `(i, i + 1)` block of an SSS matrix: `Q^i_{i+1} * P^{i+1}_i`. -/
@[simp] theorem SSSGenerator.sigmaBlock_toMatrix_succ_right
    (G : SSSGenerator K m n σLower σUpper R) (i : Fin K) (hi : i.1 + 1 < K) :
    sigmaBlock G.toMatrix i ⟨i.1 + 1, hi⟩ = G.upperQ i hi * G.upperPSucc i hi := by
  rw [G.sigmaBlock_toMatrix_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.1))]
  have htr : ∀ (d : ℕ) (_ : d = 0)
      (hn : i.1 + d = (finPredStep ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)).1.1),
      G.upperTransfer d (i := i) (u := (finPredStep ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)).1)
        (finPredStep ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)).2 hn =
      (G.upperQ i hi : Matrix (m i)
        (σUpper (finPredStep ⟨i.1 + 1, hi⟩ (Nat.succ_pos _))) R) := by
    rintro _ rfl _; rfl
  ext r c
  exact congrArg (fun M ↦ (M * G.upperP ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)) r c)
    (htr _ (Nat.sub_self i.1) _)

end SSSMatrix

private lemma lowerTransfer_reindexState [Semiring R] [∀ s, Fintype (σLower s)]
    {σLower' σUpper' : {i : Fin K // i.1 + 1 < K} → Type*} [∀ s, Fintype (σLower' s)]
    (G : SSSGenerator K m n σLower σUpper R)
    (eL : ∀ s, σLower s ≃ σLower' s) (eU : ∀ s, σUpper s ≃ σUpper' s) :
    ∀ (d : ℕ) {u i : Fin K} (hu : u.1 + 1 < K) (hn : u.1 + 1 + d = i.1),
      (G.reindexState eL eU).lowerTransfer d hu hn =
        (G.lowerTransfer d hu hn).submatrix id (eL ⟨u, hu⟩).symm
  | 0, u, i, hu, hn => by
      have hstep : finPredStep i (by omega) = ⟨u, hu⟩ := Subtype.ext (Fin.ext (by simp; omega))
      simp only [SSSGenerator.lowerTransfer, SSSGenerator.reindexState_def]
      cases hstep; rfl
  | d + 1, u, i, hu, hn => by
      have hu' : (⟨u.1 + 1, hu⟩ : Fin K).1 + 1 < K := by simp; omega
      rw [SSSGenerator.lowerTransfer_succ,
        lowerTransfer_reindexState G eL eU d hu' (by simp; omega),
        SSSGenerator.lowerTransfer_succ]
      exact submatrix_mul_equiv _ _ id (eL ⟨⟨u.1 + 1, hu⟩, hu'⟩).symm (eL ⟨u, hu⟩).symm

private lemma upperTransfer_reindexState [Semiring R] [∀ s, Fintype (σUpper s)]
    {σLower' σUpper' : {i : Fin K // i.1 + 1 < K} → Type*} [∀ s, Fintype (σUpper' s)]
    (G : SSSGenerator K m n σLower σUpper R)
    (eL : ∀ s, σLower s ≃ σLower' s) (eU : ∀ s, σUpper s ≃ σUpper' s) :
    ∀ (d : ℕ) {i u : Fin K} (hu : u.1 + 1 < K) (hn : i.1 + d = u.1),
      (G.reindexState eL eU).upperTransfer d hu hn =
        (G.upperTransfer d hu hn).submatrix id (eU ⟨u, hu⟩).symm
  | 0, i, u, hu, hn => by
      have hstep : (⟨i, by omega⟩ : {x : Fin K // x.1 + 1 < K}) = ⟨u, hu⟩ :=
        Subtype.ext (Fin.ext hn)
      simp only [SSSGenerator.upperTransfer, SSSGenerator.reindexState_def]
      cases hstep; rfl
  | d + 1, i, u, hu, hn => by
      have hu₀ : 0 < u.1 := by omega
      rw [SSSGenerator.upperTransfer_succ,
        upperTransfer_reindexState G eL eU d (finPredStep u hu₀).2 (by simp; omega),
        SSSGenerator.upperTransfer_succ]
      exact submatrix_mul_equiv _ _ id (eU (finPredStep u hu₀)).symm (eU ⟨u, hu⟩).symm

/-- Reindexing the state spaces of an SSS generator preserves its realized matrix. -/
@[simp] theorem SSSGenerator.toMatrix_reindexState [Semiring R]
    [∀ s, Fintype (σLower s)] [∀ s, Fintype (σUpper s)]
    {σLower' σUpper' : {i : Fin K // i.1 + 1 < K} → Type*}
    [∀ s, Fintype (σLower' s)] [∀ s, Fintype (σUpper' s)]
    (G : SSSGenerator K m n σLower σUpper R)
    (eL : ∀ s, σLower s ≃ σLower' s) (eU : ∀ s, σUpper s ≃ σUpper' s) :
    (G.reindexState eL eU).toMatrix = G.toMatrix := by
  refine sigmaBlock_ext_iff.mpr fun i j ↦ ?_
  rw [SSSGenerator.toMatrix_def, SSSGenerator.toMatrix_def, sigmaBlock_ofSigmaBlocks,
    sigmaBlock_ofSigmaBlocks]
  split_ifs with hji hij
  · dsimp only; rw [lowerTransfer_reindexState G eL eU]
    exact (submatrix_mul_equiv _ _ id (eL _).symm id).trans (submatrix_id_id _)
  · dsimp only; rw [upperTransfer_reindexState G eL eU]
    exact (submatrix_mul_equiv _ _ id (eU _).symm id).trans (submatrix_id_id _)
  · rfl

end SSSOperators

section PathGraphEquivalence

/-- The causal forward dart `(s.1, s.1 + 1)` on `SimpleGraph.pathGraph K`. -/
abbrev pathLowerDart {K : ℕ} (s : {i : Fin K // i.1 + 1 < K}) :
    (SimpleGraph.pathGraph K).Dart :=
  ⟨(s.1, ⟨s.1.1 + 1, s.2⟩), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩

theorem pathLowerDart_def {K : ℕ} (s : {i : Fin K // i.1 + 1 < K}) :
    pathLowerDart s = ⟨(s.1, ⟨s.1.1 + 1, s.2⟩), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩ := rfl

/-- The anti-causal backward dart `(s.1 + 1, s.1)` on `SimpleGraph.pathGraph K`. -/
abbrev pathUpperDart {K : ℕ} (s : {i : Fin K // i.1 + 1 < K}) :
    (SimpleGraph.pathGraph K).Dart :=
  ⟨(⟨s.1.1 + 1, s.2⟩, s.1), SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)⟩

theorem pathUpperDart_def {K : ℕ} (s : {i : Fin K // i.1 + 1 < K}) :
    pathUpperDart s = ⟨(⟨s.1.1 + 1, s.2⟩, s.1), SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)⟩ := rfl

/-- Dart state-space family on `SimpleGraph.pathGraph K` induced by `σLower` and `σUpper`. -/
def pathGraphDartState.{u} {K : ℕ}
    (σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type u)
    (d : (SimpleGraph.pathGraph K).Dart) : Type u :=
  if h : d.fst.1 + 1 = d.snd.1 then σLower ⟨d.fst, h.trans_lt d.snd.2⟩
  else σUpper ⟨d.snd, ((SimpleGraph.pathGraph_adj.mp d.adj).resolve_left h).trans_lt d.fst.2⟩

theorem pathGraphDartState_def.{u} {K : ℕ}
    (σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type u)
    (d : (SimpleGraph.pathGraph K).Dart) :
    pathGraphDartState σLower σUpper d =
      if h : d.fst.1 + 1 = d.snd.1 then σLower ⟨d.fst, h.trans_lt d.snd.2⟩
      else σUpper ⟨d.snd,
        ((SimpleGraph.pathGraph_adj.mp d.adj).resolve_left h).trans_lt d.fst.2⟩ := rfl

/-- Canonical equivalence identifying `pathGraphDartState` on `(i, i + 1)` with `σLower`. -/
def pathGraphDartStateLowerEquiv.{u} {K : ℕ}
    (σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type u)
    {d : (SimpleGraph.pathGraph K).Dart} (h : d.fst.1 + 1 = d.snd.1) :
    pathGraphDartState σLower σUpper d ≃ σLower ⟨d.fst, h.trans_lt d.snd.2⟩ :=
  Equiv.cast (dite_eq_left_of_eq_true (eq_true h))

/-- Canonical equivalence identifying `pathGraphDartState` on `(i + 1, i)` with `σUpper`. -/
def pathGraphDartStateUpperEquiv.{u} {K : ℕ}
    (σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type u)
    {d : (SimpleGraph.pathGraph K).Dart} (h : ¬ d.fst.1 + 1 = d.snd.1) :
    pathGraphDartState σLower σUpper d ≃
      σUpper ⟨d.snd, ((SimpleGraph.pathGraph_adj.mp d.adj).resolve_left h).trans_lt d.fst.2⟩ :=
  Equiv.cast (dite_eq_right_of_eq_false (eq_false h))

/-- Finite-type instance on `pathGraphDartState`. -/
instance instFintypePathGraphDartState.{u} {K : ℕ}
    (σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type u)
    [∀ s, Fintype (σLower s)] [∀ s, Fintype (σUpper s)]
    (d : (SimpleGraph.pathGraph K).Dart) :
    Fintype (pathGraphDartState σLower σUpper d) :=
  if h : d.fst.1 + 1 = d.snd.1 then
    Fintype.ofEquiv _ (pathGraphDartStateLowerEquiv σLower σUpper h).symm
  else Fintype.ofEquiv _ (pathGraphDartStateUpperEquiv σLower σUpper h).symm

private def pathGraphAscWalkAux {K : ℕ} :
    ∀ (d : ℕ) {j i : Fin K}, j.1 + d = i.1 → (SimpleGraph.pathGraph K).Walk j i
  | 0, j, i, hn => (Fin.ext hn : j = i) ▸ .nil
  | d + 1, j, i, hn =>
      .cons (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl) :
          (SimpleGraph.pathGraph K).Adj j ⟨j.1 + 1, by omega⟩)
        (pathGraphAscWalkAux d (j := ⟨j.1 + 1, by omega⟩) (i := i) (by simp; omega))

private lemma mem_support_pathGraphAscWalkAux_ge {K : ℕ} :
    ∀ (d : ℕ) {j i w : Fin K} (hn : j.1 + d = i.1),
      w ∈ (pathGraphAscWalkAux d hn).support → j.1 ≤ w.1
  | 0, _, _, _, hn, hw => by
      cases Fin.ext hn; rcases List.mem_singleton.mp hw with rfl; exact le_rfl
  | d + 1, _, _, _, hn, hw => by
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact le_rfl
      · have := mem_support_pathGraphAscWalkAux_ge d _ hw'; simp at this; omega

private lemma isPath_pathGraphAscWalkAux {K : ℕ} :
    ∀ (d : ℕ) {j i : Fin K} (hn : j.1 + d = i.1), (pathGraphAscWalkAux d hn).IsPath
  | 0, _, _, hn => by cases Fin.ext hn; exact SimpleGraph.Walk.IsPath.nil
  | d + 1, _, _, hn => SimpleGraph.Walk.IsPath.cons (isPath_pathGraphAscWalkAux d _) fun hm ↦
      by have := mem_support_pathGraphAscWalkAux_ge d _ hm; simp at this

private lemma length_pathGraphAscWalkAux {K : ℕ} :
    ∀ (d : ℕ) {j i : Fin K} (hn : j.1 + d = i.1), (pathGraphAscWalkAux d hn).length = d
  | 0, _, _, hn => by cases Fin.ext hn; rfl
  | d + 1, _, _, hn => by
      simp only [pathGraphAscWalkAux, SimpleGraph.Walk.length_cons, length_pathGraphAscWalkAux d]

private def pathGraphDescWalkAux {K : ℕ} :
    ∀ (d : ℕ) {j i : Fin K}, i.1 + d = j.1 → (SimpleGraph.pathGraph K).Walk j i
  | 0, j, i, hn => (Fin.ext hn : i = j) ▸ .nil
  | d + 1, j, i, hn =>
      have hj₀ : 0 < j.1 := by omega
      .cons (SimpleGraph.pathGraph_adj.mpr (Or.inr (Nat.sub_add_cancel hj₀)) :
          (SimpleGraph.pathGraph K).Adj j (finPredStep j hj₀).1)
        (pathGraphDescWalkAux d (j := (finPredStep j hj₀).1) (i := i) (by simp; omega))

private lemma mem_support_pathGraphDescWalkAux_le {K : ℕ} :
    ∀ (d : ℕ) {j i w : Fin K} (hn : i.1 + d = j.1),
      w ∈ (pathGraphDescWalkAux d hn).support → w.1 ≤ j.1
  | 0, _, _, _, hn, hw => by
      cases Fin.ext hn; rcases List.mem_singleton.mp hw with rfl; exact le_rfl
  | d + 1, _, _, _, hn, hw => by
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact le_rfl
      · have := mem_support_pathGraphDescWalkAux_le d _ hw'; simp at this; omega

private lemma isPath_pathGraphDescWalkAux {K : ℕ} :
    ∀ (d : ℕ) {j i : Fin K} (hn : i.1 + d = j.1), (pathGraphDescWalkAux d hn).IsPath
  | 0, _, _, hn => by cases Fin.ext hn; exact SimpleGraph.Walk.IsPath.nil
  | d + 1, _, _, hn => SimpleGraph.Walk.IsPath.cons (isPath_pathGraphDescWalkAux d _) fun hm ↦
      by have := mem_support_pathGraphDescWalkAux_le d _ hm; simp at this; omega

/-- Graph distance from the final node `Fin.last k` on `SimpleGraph.pathGraph (k + 1)`. -/
theorem dist_pathGraph_last (k : ℕ) (x : Fin (k + 1)) :
    (SimpleGraph.pathGraph (k + 1)).dist (Fin.last k) x = k - x.1 := by
  let hG := SimpleGraph.isTree_pathGraph_add_one k
  have hn : x.1 + (k - x.1) = (Fin.last k).1 := by have := x.2; simp [Fin.last]; omega
  rw [SimpleGraph.dist_comm, ← hG.uniquePath_length_eq_dist,
    ← hG.uniquePath_eq_of_isPath (isPath_pathGraphAscWalkAux (k - x.1) hn),
    length_pathGraphAscWalkAux]

/-- On `SimpleGraph.pathGraph (k + 1)` rooted at `Fin.last k`, `c` is a child of `p` iff
`c.1 + 1 = p.1`. -/
@[scoped simp] theorem isChild_pathGraph_last_iff {k : ℕ} {p c : Fin (k + 1)} :
    (SimpleGraph.isTree_pathGraph_add_one k).IsChild (Fin.last k) p c ↔ c.1 + 1 = p.1 := by
  let hG := SimpleGraph.isTree_pathGraph_add_one k
  rw [hG.isChild_iff_adj_and_dist_eq, SimpleGraph.pathGraph_adj, dist_pathGraph_last,
    dist_pathGraph_last]
  have hp := p.2; have hc := c.2; omega

/-- Every vertex of `SimpleGraph.pathGraph (k + 1)` rooted at `Fin.last k` has empty siblings. -/
@[simp, grind =] theorem siblings_pathGraph_last (k : ℕ) (i : Fin (k + 1)) :
    siblings (SimpleGraph.isTree_pathGraph_add_one k) (Fin.last k) i = ∅ := by
  let hG := SimpleGraph.isTree_pathGraph_add_one k
  ext j; simp only [mem_siblings_iff hG, Set.mem_empty_iff_false, iff_false, not_and]
  intro hne hi hj hpar
  have hci := isChild_pathGraph_last_iff.mp ((hG.treeParent_eq_iff hi).mp rfl)
  have hcj := isChild_pathGraph_last_iff.mp ((hG.treeParent_eq_iff hj).mp hpar)
  exact hne (Fin.ext (by omega))

/-- Convert an `SSSGenerator` over `K` stages into a `TSSGenerator` on `SimpleGraph.pathGraph K`. -/
def SSSGenerator.toTSSGenerator.{u₁, u₂, u₃, u₄} {K : ℕ}
    {m : Fin K → Type u₁} {n : Fin K → Type u₂}
    {σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type u₃} {R : Type u₄} [Zero R]
    (G : SSSGenerator K m n σLower σUpper R) :
    TSSGenerator (SimpleGraph.pathGraph K) m n (pathGraphDartState σLower σUpper) R where
  diag := G.diag
  inp d :=
    if h : d.fst.1 + 1 = d.snd.1 then
      (G.lowerB d.fst (h.trans_lt d.snd.2)).submatrix
        (pathGraphDartStateLowerEquiv σLower σUpper h) id
    else
      have h' : d.snd.1 + 1 = d.fst.1 := (SimpleGraph.pathGraph_adj.mp d.adj).resolve_left h
      have hd₀ : 0 < d.fst.1 := by omega
      have hstep : finPredStep d.fst hd₀ = ⟨d.snd, h'.trans_lt d.fst.2⟩ :=
        Subtype.ext (Fin.ext (by simp; omega))
      (G.upperP d.fst hd₀).submatrix
        ((pathGraphDartStateUpperEquiv σLower σUpper h).trans
          (Equiv.cast (congrArg σUpper hstep.symm))) id
  trans d_out d_in hjoin :=
    if h_in : d_in.fst.1 + 1 = d_in.snd.1 then
      if h_out : d_out.fst.1 + 1 = d_out.snd.1 then
        have hj : d_in.snd.1 = d_out.fst.1 := congrArg Fin.val hjoin
        have hv₀ : 0 < d_out.fst.1 := by omega
        have hstep : finPredStep d_out.fst hv₀ = ⟨d_in.fst, h_in.trans_lt d_in.snd.2⟩ :=
          Subtype.ext (Fin.ext (by simp; omega))
        (G.lowerU d_out.fst hv₀ (h_out.trans_lt d_out.snd.2)).submatrix
          (pathGraphDartStateLowerEquiv σLower σUpper h_out)
          ((pathGraphDartStateLowerEquiv σLower σUpper h_in).trans
            (Equiv.cast (congrArg σLower hstep.symm)))
      else 0
    else
      if h_out : d_out.fst.1 + 1 = d_out.snd.1 then 0
      else
        have h_in' : d_in.snd.1 + 1 = d_in.fst.1 :=
          (SimpleGraph.pathGraph_adj.mp d_in.adj).resolve_left h_in
        have h_out' : d_out.snd.1 + 1 = d_out.fst.1 :=
          (SimpleGraph.pathGraph_adj.mp d_out.adj).resolve_left h_out
        have hj : d_in.snd.1 = d_out.fst.1 := congrArg Fin.val hjoin
        have hv₀ : 0 < d_out.fst.1 := by omega
        have hv₁ : d_out.fst.1 + 1 < K := by have := d_in.fst.2; omega
        have hstep_out : finPredStep d_out.fst hv₀ =
            ⟨d_out.snd, h_out'.trans_lt d_out.fst.2⟩ := Subtype.ext (Fin.ext (by simp; omega))
        have hstep_in : (⟨d_out.fst, hv₁⟩ : {x : Fin K // x.1 + 1 < K}) =
            ⟨d_in.snd, h_in'.trans_lt d_in.fst.2⟩ := Subtype.ext (Fin.ext hj.symm)
        (G.upperW d_out.fst hv₀ hv₁).submatrix
          ((pathGraphDartStateUpperEquiv σLower σUpper h_out).trans
            (Equiv.cast (congrArg σUpper hstep_out.symm)))
          ((pathGraphDartStateUpperEquiv σLower σUpper h_in).trans
            (Equiv.cast (congrArg σUpper hstep_in.symm)))
  out d :=
    if h : d.fst.1 + 1 = d.snd.1 then
      have hd₀ : 0 < d.snd.1 := by omega
      have hstep : finPredStep d.snd hd₀ = ⟨d.fst, h.trans_lt d.snd.2⟩ :=
        Subtype.ext (Fin.ext (by simp; omega))
      (G.lowerC d.snd hd₀).submatrix id
        ((pathGraphDartStateLowerEquiv σLower σUpper h).trans
          (Equiv.cast (congrArg σLower hstep.symm)))
    else
      have h' : d.snd.1 + 1 = d.fst.1 := (SimpleGraph.pathGraph_adj.mp d.adj).resolve_left h
      (G.upperQ d.snd (h'.trans_lt d.fst.2)).submatrix id
        (pathGraphDartStateUpperEquiv σLower σUpper h)

/-- Convert a `TSSGenerator` on `SimpleGraph.pathGraph K` into an `SSSGenerator`. -/
def TSSGenerator.toSSSGenerator {K : ℕ} {m n : Fin K → Type*}
    {σ : (SimpleGraph.pathGraph K).Dart → Type*} {R : Type*}
    (S : TSSGenerator (SimpleGraph.pathGraph K) m n σ R) :
    SSSGenerator K m n (fun s ↦ σ (pathLowerDart s)) (fun s ↦ σ (pathUpperDart s)) R where
  diag := S.diag
  lowerB i hi := S.inp (pathLowerDart ⟨i, hi⟩)
  lowerU i hi₀ hi₁ := S.trans (pathLowerDart ⟨i, hi₁⟩) (pathLowerDart (finPredStep i hi₀))
    (Fin.ext (Nat.sub_add_cancel hi₀))
  lowerC i hi₀ := (S.out (pathLowerDart (finPredStep i hi₀))).submatrix
    (Equiv.cast (congrArg m (Fin.ext (Nat.sub_add_cancel hi₀)).symm)) id
  upperP i hi₀ := (S.inp (pathUpperDart (finPredStep i hi₀))).submatrix id
    (Equiv.cast (congrArg n (Fin.ext (Nat.sub_add_cancel hi₀)).symm))
  upperW i hi₀ hi₁ := S.trans (pathUpperDart (finPredStep i hi₀)) (pathUpperDart ⟨i, hi₁⟩)
    (Fin.ext (Nat.sub_add_cancel hi₀).symm)
  upperQ i hi₁ := S.out (pathUpperDart ⟨i, hi₁⟩)

theorem TSSGenerator.toSSSGenerator_def {K : ℕ} {m n : Fin K → Type*}
    {σ : (SimpleGraph.pathGraph K).Dart → Type*} {R : Type*}
    (S : TSSGenerator (SimpleGraph.pathGraph K) m n σ R) :
    S.toSSSGenerator =
      { diag := S.diag
        lowerB := fun i hi ↦ S.inp (pathLowerDart ⟨i, hi⟩)
        lowerU := fun i hi₀ hi₁ ↦
          S.trans (pathLowerDart ⟨i, hi₁⟩) (pathLowerDart (finPredStep i hi₀))
            (Fin.ext (Nat.sub_add_cancel hi₀))
        lowerC := fun i hi₀ ↦
          (S.out (pathLowerDart (finPredStep i hi₀))).submatrix
            (Equiv.cast (congrArg m (Fin.ext (Nat.sub_add_cancel hi₀)).symm)) id
        upperP := fun i hi₀ ↦
          (S.inp (pathUpperDart (finPredStep i hi₀))).submatrix id
            (Equiv.cast (congrArg n (Fin.ext (Nat.sub_add_cancel hi₀)).symm))
        upperW := fun i hi₀ hi₁ ↦
          S.trans (pathUpperDart (finPredStep i hi₀)) (pathUpperDart ⟨i, hi₁⟩)
            (Fin.ext (Nat.sub_add_cancel hi₀).symm)
        upperQ := fun i hi₁ ↦ S.out (pathUpperDart ⟨i, hi₁⟩) } := rfl

section EquivalenceProofs

variable {K : ℕ} {m n : Fin K → Type*}
  {σ : (SimpleGraph.pathGraph K).Dart → Type*} {R : Type*}
  [Semiring R] [∀ d, Fintype (σ d)]

private lemma walkTransfer_ascWalkAux
    (S : TSSGenerator (SimpleGraph.pathGraph K) m n σ R) :
    ∀ (d : ℕ) {u i : Fin K} (hu : u.1 + 1 < K) (hn : u.1 + 1 + d = i.1),
      S.walkTransfer (pathLowerDart ⟨u, hu⟩) rfl (pathGraphAscWalkAux d hn) =
        S.toSSSGenerator.lowerTransfer d hu hn
  | 0, u, i, hu, hn => by have heq : (⟨u.1 + 1, hu⟩ : Fin K) = i := Fin.ext hn; cases heq; rfl
  | d + 1, u, i, hu, hn => by
      have hu' : (⟨u.1 + 1, hu⟩ : Fin K).1 + 1 < K := by simp; omega
      simp only [pathGraphAscWalkAux, TSSGenerator.walkTransfer_cons,
        SSSGenerator.lowerTransfer_succ]
      rw [walkTransfer_ascWalkAux S d hu' (by simp; omega)]; rfl

private lemma walkTransfer_descWalkAux
    (S : TSSGenerator (SimpleGraph.pathGraph K) m n σ R) :
    ∀ (d : ℕ) {u i : Fin K} (hu : u.1 + 1 < K) (hn : i.1 + d = u.1),
      S.walkTransfer (pathUpperDart ⟨u, hu⟩) rfl (pathGraphDescWalkAux d hn) =
        S.toSSSGenerator.upperTransfer d hu hn
  | 0, u, i, hu, hn => by have heq : i = u := Fin.ext hn; cases heq; rfl
  | d + 1, u, i, hu, hn => by
      have hu₀ : 0 < u.1 := by omega
      simp only [pathGraphDescWalkAux, TSSGenerator.walkTransfer_cons,
        SSSGenerator.upperTransfer_succ]
      have hrec : S.walkTransfer
            ⟨(u, (finPredStep u hu₀).1),
              SimpleGraph.pathGraph_adj.mpr (Or.inr (Nat.sub_add_cancel hu₀))⟩ rfl
            (pathGraphDescWalkAux d (j := (finPredStep u hu₀).1) (i := i) (by simp; omega)) *
            S.trans
              ⟨(u, (finPredStep u hu₀).1),
                SimpleGraph.pathGraph_adj.mpr (Or.inr (Nat.sub_add_cancel hu₀))⟩
              (pathUpperDart ⟨u, hu⟩) rfl =
          S.walkTransfer (pathUpperDart (finPredStep u hu₀)) rfl
            (pathGraphDescWalkAux d (j := (finPredStep u hu₀).1) (i := i) (by simp; omega)) *
            S.toSSSGenerator.upperW u hu₀ hu := by
        rcases u with ⟨u_val, hu_lt⟩
        cases u_val with | zero => exact absurd hu₀ (Nat.not_lt_zero 0) | succ _ => rfl
      rw [hrec, walkTransfer_descWalkAux S d (finPredStep u hu₀).2 (by simp; omega)]

/-- Converting any `TSSGenerator` on `SimpleGraph.pathGraph (k + 1)` to an `SSSGenerator`
preserves the realized matrix identically. -/
@[simp] theorem TSSGenerator.toSSSGenerator_toMatrix {k : ℕ}
    {m n : Fin (k + 1) → Type*} {σ : (SimpleGraph.pathGraph (k + 1)).Dart → Type*}
    [∀ d, Fintype (σ d)] (S : TSSGenerator (SimpleGraph.pathGraph (k + 1)) m n σ R) :
    S.toSSSGenerator.toMatrix = S.toMatrix (SimpleGraph.isTree_pathGraph_add_one k) := by
  let hG := SimpleGraph.isTree_pathGraph_add_one k
  refine sigmaBlock_ext_iff.mpr fun i j ↦ ?_
  rw [S.sigmaBlock_toMatrix hG]
  by_cases hji : j < i
  · have hj₁ : j.1 + 1 < k + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2
    have hn : j.1 + 1 + (i.1 - 1 - j.1) = i.1 := by omega
    have hpath : hG.uniquePath j i = pathGraphAscWalkAux ((i.1 - 1 - j.1) + 1) (by omega) :=
      (hG.uniquePath_eq_of_isPath (isPath_pathGraphAscWalkAux _ _)).symm
    rw [S.toSSSGenerator.sigmaBlock_toMatrix_of_gt hji, hpath]
    simp only [pathGraphAscWalkAux, TSSGenerator.evalWalk_cons]
    rw [walkTransfer_ascWalkAux S (i.1 - 1 - j.1) hj₁ hn]; rfl
  · by_cases hij : i < j
    · have hj₀ : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
      have hn : i.1 + (j.1 - 1 - i.1) = (finPredStep j hj₀).1.1 := by simp; omega
      have hpath : hG.uniquePath j i = pathGraphDescWalkAux ((j.1 - 1 - i.1) + 1) (by omega) :=
        (hG.uniquePath_eq_of_isPath (isPath_pathGraphDescWalkAux _ _)).symm
      rw [S.toSSSGenerator.sigmaBlock_toMatrix_of_lt hij, hpath]
      simp only [pathGraphDescWalkAux, TSSGenerator.evalWalk_cons]
      have hsplit : S.walkTransfer
            ⟨(j, (finPredStep j hj₀).1),
              SimpleGraph.pathGraph_adj.mpr (Or.inr (Nat.sub_add_cancel hj₀))⟩ rfl
            (pathGraphDescWalkAux (j.1 - 1 - i.1) hn) *
            S.inp ⟨(j, (finPredStep j hj₀).1),
              SimpleGraph.pathGraph_adj.mpr (Or.inr (Nat.sub_add_cancel hj₀))⟩ =
          S.walkTransfer (pathUpperDart (finPredStep j hj₀)) rfl
            (pathGraphDescWalkAux (j.1 - 1 - i.1) hn) * S.toSSSGenerator.upperP j hj₀ := by
        rcases j with ⟨j_val, hj_lt⟩
        cases j_val with | zero => exact absurd hj₀ (Nat.not_lt_zero 0) | succ _ => rfl
      rw [hsplit, walkTransfer_descWalkAux S (j.1 - 1 - i.1) (finPredStep j hj₀).2 hn]
    · have heq : i = j := Fin.ext (by omega)
      subst heq; simp [TSSGenerator.toSSSGenerator_def]

/-- Generator roundtrip from `SSSGenerator` through `toTSSGenerator` and `toSSSGenerator`. -/
theorem SSSGenerator.toSSSGenerator_toTSSGenerator.{u₁, u₂, u₃, u₄} {K : ℕ}
    {m : Fin K → Type u₁} {n : Fin K → Type u₂}
    {σLower σUpper : {i : Fin K // i.1 + 1 < K} → Type u₃} {R : Type u₄} [Zero R]
    (G : SSSGenerator K m n σLower σUpper R) :
    (G.toTSSGenerator).toSSSGenerator.reindexState
      (fun s ↦ pathGraphDartStateLowerEquiv σLower σUpper (d := pathLowerDart s) rfl)
      (fun s ↦ pathGraphDartStateUpperEquiv σLower σUpper (d := pathUpperDart s)
        (by simp; omega)) = G := by
  refine SSSGenerator.ext (by funext i; rfl) ?_ ?_ ?_ ?_ ?_ ?_
  · funext i hi; ext a c
    simp [TSSGenerator.toSSSGenerator_def, SSSGenerator.toTSSGenerator,
      SSSGenerator.reindexState_def]
  · funext ⟨i_val, hi_lt⟩ hi₀ hi₁
    cases i_val with
    | zero => exact absurd hi₀ (Nat.not_lt_zero 0)
    | succ _ => ext a b; simp [TSSGenerator.toSSSGenerator_def, SSSGenerator.toTSSGenerator,
        SSSGenerator.reindexState_def]
  · funext ⟨i_val, hi_lt⟩ hi₀
    cases i_val with
    | zero => exact absurd hi₀ (Nat.not_lt_zero 0)
    | succ _ => ext r b; simp [TSSGenerator.toSSSGenerator_def, SSSGenerator.toTSSGenerator,
        SSSGenerator.reindexState_def]
  · funext ⟨i_val, hi_lt⟩ hi₀
    cases i_val with
    | zero => exact absurd hi₀ (Nat.not_lt_zero 0)
    | succ m_val =>
      ext a c; have hd : ¬ m_val + 1 + 1 = m_val := by omega
      simp [TSSGenerator.toSSSGenerator_def, SSSGenerator.toTSSGenerator,
        SSSGenerator.reindexState_def, hd]
  · funext ⟨i_val, hi_lt⟩ hi₀ hi₁
    cases i_val with
    | zero => exact absurd hi₀ (Nat.not_lt_zero 0)
    | succ m_val =>
      ext a b; have hd₂ : ¬ m_val + 1 + 1 = m_val := by omega
      simp [TSSGenerator.toSSSGenerator_def, SSSGenerator.toTSSGenerator,
        SSSGenerator.reindexState_def, hd₂]
  · funext i hi₁; ext r b; have hd : ¬ i.1 + 1 + 1 = i.1 := by omega
    simp [TSSGenerator.toSSSGenerator_def, SSSGenerator.toTSSGenerator,
      SSSGenerator.reindexState_def, hd]

/-- Converting any `SSSGenerator` over `k + 1` stages to a `TSSGenerator` on
`SimpleGraph.pathGraph (k + 1)` preserves the realized matrix identically. -/
@[simp] theorem SSSGenerator.toTSSGenerator_toMatrix.{u₁, u₂, u₃} {k : ℕ}
    {m : Fin (k + 1) → Type u₁} {n : Fin (k + 1) → Type u₂}
    {σLower σUpper : {i : Fin (k + 1) // i.1 + 1 < k + 1} → Type u₃}
    [∀ s, Fintype (σLower s)] [∀ s, Fintype (σUpper s)]
    (G : SSSGenerator (k + 1) m n σLower σUpper R) :
    (G.toTSSGenerator).toMatrix (SimpleGraph.isTree_pathGraph_add_one k) = G.toMatrix := by
  rw [← (G.toTSSGenerator).toSSSGenerator_toMatrix,
    ← (G.toTSSGenerator).toSSSGenerator.toMatrix_reindexState
      (fun s ↦ pathGraphDartStateLowerEquiv σLower σUpper (d := pathLowerDart s) rfl)
      (fun s ↦ pathGraphDartStateUpperEquiv σLower σUpper (d := pathUpperDart s) (by simp; omega)),
    G.toSSSGenerator_toTSSGenerator]

end EquivalenceProofs

section SpinnerAndRankProfile

variable {k : ℕ} {m n : Fin (k + 1) → Type*}
  {σ : (SimpleGraph.pathGraph (k + 1)).Dart → Type*}

/-- Rooted spinner alignment for `TSSGenerator.toSSSGenerator` at root `Fin.last k`. -/
theorem TSSGenerator.toSSSGenerator_spinners {R : Type*}
    (S : TSSGenerator (SimpleGraph.pathGraph (k + 1)) m n σ R) :
    let hG := SimpleGraph.isTree_pathGraph_add_one k
    (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      S.toSSSGenerator.lowerB i hi = S.spinnerB (hG := hG) (r := Fin.last k)
        (j := ⟨i.1 + 1, hi⟩) (k := i) (isChild_pathGraph_last_iff.mpr rfl)) ∧
    (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      S.toSSSGenerator.upperP ⟨i.1 + 1, hi⟩ (Nat.succ_pos _) =
        S.spinnerP (hG := hG) (r := Fin.last k) (k := ⟨i.1 + 1, hi⟩) (j := i)
          (isChild_pathGraph_last_iff.mpr rfl)) ∧
    (∀ (i : Fin (k + 1)) (hi₂ : i.1 + 2 < k + 1),
      S.toSSSGenerator.lowerU ⟨i.1 + 1, by omega⟩ (Nat.succ_pos _) hi₂ =
        S.spinnerU (hG := hG) (r := Fin.last k)
          (i := ⟨i.1 + 2, hi₂⟩) (k := ⟨i.1 + 1, by omega⟩) (j := i)
          (isChild_pathGraph_last_iff.mpr rfl) (isChild_pathGraph_last_iff.mpr rfl)) ∧
    (∀ (i : Fin (k + 1)) (hi₂ : i.1 + 2 < k + 1),
      S.toSSSGenerator.upperW ⟨i.1 + 1, by omega⟩ (Nat.succ_pos _) hi₂ =
        S.spinnerW (hG := hG) (r := Fin.last k)
          (k := ⟨i.1 + 1, by omega⟩) (i := i) (j := ⟨i.1 + 2, hi₂⟩)
          (isChild_pathGraph_last_iff.mpr rfl) (isChild_pathGraph_last_iff.mpr rfl)) ∧
    (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      S.toSSSGenerator.lowerC ⟨i.1 + 1, hi⟩ (Nat.succ_pos _) =
        S.spinnerC (hG := hG) (r := Fin.last k) (k := ⟨i.1 + 1, hi⟩) (i := i)
          (isChild_pathGraph_last_iff.mpr rfl)) ∧
    (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      S.toSSSGenerator.upperQ i hi = S.spinnerQ (hG := hG) (r := Fin.last k)
        (i := ⟨i.1 + 1, hi⟩) (k := i) (isChild_pathGraph_last_iff.mpr rfl)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ by ext; rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ by ext; rfl, fun _ _ ↦ rfl⟩

/-- Rooted spinner alignment for `SSSGenerator.toTSSGenerator` at root `Fin.last k`. -/
theorem SSSGenerator.toTSSGenerator_spinners.{u₁, u₂, u₃, u₄}
    {m' : Fin (k + 1) → Type u₁} {n' : Fin (k + 1) → Type u₂}
    {σLower σUpper : {i : Fin (k + 1) // i.1 + 1 < k + 1} → Type u₃} {R : Type u₄} [Zero R]
    (G : SSSGenerator (k + 1) m' n' σLower σUpper R) :
    let hG := SimpleGraph.isTree_pathGraph_add_one k
    (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      ((G.toTSSGenerator).spinnerB (hG := hG) (r := Fin.last k) (j := ⟨i.1 + 1, hi⟩) (k := i)
        (isChild_pathGraph_last_iff.mpr rfl)).submatrix
        (pathGraphDartStateLowerEquiv σLower σUpper (d := pathLowerDart ⟨i, hi⟩) rfl).symm id =
        G.lowerB i hi) ∧
    (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      ((G.toTSSGenerator).spinnerP (hG := hG) (r := Fin.last k) (k := ⟨i.1 + 1, hi⟩) (j := i)
        (isChild_pathGraph_last_iff.mpr rfl)).submatrix
        (pathGraphDartStateUpperEquiv σLower σUpper
          (d := pathUpperDart ⟨i, hi⟩) (by simp; omega)).symm id =
        G.upperP ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)) ∧
    (∀ (i : Fin (k + 1)) (hi₂ : i.1 + 2 < k + 1),
      ((G.toTSSGenerator).spinnerU (hG := hG) (r := Fin.last k)
        (i := ⟨i.1 + 2, hi₂⟩) (k := ⟨i.1 + 1, by omega⟩) (j := i)
        (isChild_pathGraph_last_iff.mpr rfl) (isChild_pathGraph_last_iff.mpr rfl)).submatrix
        (pathGraphDartStateLowerEquiv σLower σUpper
          (d := pathLowerDart ⟨⟨i.1 + 1, by omega⟩, hi₂⟩) rfl).symm
        (pathGraphDartStateLowerEquiv σLower σUpper (d := pathLowerDart ⟨i, by omega⟩) rfl).symm =
        G.lowerU ⟨i.1 + 1, by omega⟩ (Nat.succ_pos _) hi₂) ∧
    (∀ (i : Fin (k + 1)) (hi₂ : i.1 + 2 < k + 1),
      ((G.toTSSGenerator).spinnerW (hG := hG) (r := Fin.last k)
        (k := ⟨i.1 + 1, by omega⟩) (i := i) (j := ⟨i.1 + 2, hi₂⟩)
        (isChild_pathGraph_last_iff.mpr rfl) (isChild_pathGraph_last_iff.mpr rfl)).submatrix
        (pathGraphDartStateUpperEquiv σLower σUpper
          (d := pathUpperDart ⟨i, by omega⟩) (by simp; omega)).symm
        (pathGraphDartStateUpperEquiv σLower σUpper
          (d := pathUpperDart ⟨⟨i.1 + 1, by omega⟩, hi₂⟩) (by simp; omega)).symm =
        G.upperW ⟨i.1 + 1, by omega⟩ (Nat.succ_pos _) hi₂) ∧
    (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      ((G.toTSSGenerator).spinnerC (hG := hG) (r := Fin.last k) (k := ⟨i.1 + 1, hi⟩) (i := i)
        (isChild_pathGraph_last_iff.mpr rfl)).submatrix id
        (pathGraphDartStateLowerEquiv σLower σUpper (d := pathLowerDart ⟨i, hi⟩) rfl).symm =
        G.lowerC ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)) ∧
    (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      ((G.toTSSGenerator).spinnerQ (hG := hG) (r := Fin.last k) (i := ⟨i.1 + 1, hi⟩) (k := i)
        (isChild_pathGraph_last_iff.mpr rfl)).submatrix id
        (pathGraphDartStateUpperEquiv σLower σUpper
          (d := pathUpperDart ⟨i, hi⟩) (by simp; omega)).symm =
        G.upperQ i hi) := by
  have hrt := G.toSSSGenerator_toTSSGenerator
  have hsp := (G.toTSSGenerator).toSSSGenerator_spinners
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi₂ ↦ ?_, fun i hi₂ ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · rw [← hsp.1 i hi]; exact congrArg (fun X ↦ X.lowerB i hi) hrt
  · rw [← hsp.2.1 i hi]; exact congrArg (fun X ↦ X.upperP ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)) hrt
  · rw [← hsp.2.2.1 i hi₂]
    exact congrArg (fun X ↦ X.lowerU ⟨i.1 + 1, by omega⟩ (Nat.succ_pos _) hi₂) hrt
  · rw [← hsp.2.2.2.1 i hi₂]
    exact congrArg (fun X ↦ X.upperW ⟨i.1 + 1, by omega⟩ (Nat.succ_pos _) hi₂) hrt
  · rw [← hsp.2.2.2.2.1 i hi]; exact congrArg (fun X ↦ X.lowerC ⟨i.1 + 1, hi⟩ (Nat.succ_pos _)) hrt
  · rw [← hsp.2.2.2.2.2 i hi]; exact congrArg (fun X ↦ X.upperQ i hi) hrt

/-- Predicate asserting that `A` admits an SSS representation with causal/anti-causal rank
profiles `ρLower, ρUpper`. -/
def IsSSSWithRankProfile {K : ℕ} {m n : Fin K → Type*} {R : Type*} [Semiring R]
    (A : Matrix (Σ i : Fin K, m i) (Σ j : Fin K, n j) R)
    (ρLower ρUpper : {i : Fin K // i.1 + 1 < K} → ℕ) : Prop :=
  ∃ G : SSSGenerator K m n (fun s ↦ Fin (ρLower s)) (fun s ↦ Fin (ρUpper s)) R,
    G.toMatrix = A

theorem isSSSWithRankProfile_def {K : ℕ} {m n : Fin K → Type*} {R : Type*} [Semiring R]
    (A : Matrix (Σ i : Fin K, m i) (Σ j : Fin K, n j) R)
    (ρLower ρUpper : {i : Fin K // i.1 + 1 < K} → ℕ) :
    IsSSSWithRankProfile A ρLower ρUpper =
      ∃ G : SSSGenerator K m n (fun s ↦ Fin (ρLower s)) (fun s ↦ Fin (ρUpper s)) R,
        G.toMatrix = A := rfl

@[simp, grind =] theorem isSSSWithRankProfile_iff {K : ℕ} {m n : Fin K → Type*} {R : Type*}
    [Semiring R] {A : Matrix (Σ i : Fin K, m i) (Σ j : Fin K, n j) R}
    {ρLower ρUpper : {i : Fin K // i.1 + 1 < K} → ℕ} :
    IsSSSWithRankProfile A ρLower ρUpper ↔
      ∃ G : SSSGenerator K m n (fun s ↦ Fin (ρLower s)) (fun s ↦ Fin (ρUpper s)) R,
        G.toMatrix = A := Iff.rfl

/-- Dart rank profile on `SimpleGraph.pathGraph K` induced by causal/anti-causal rank profiles. -/
def pathGraphDartRankProfile {K : ℕ} (ρLower ρUpper : {i : Fin K // i.1 + 1 < K} → ℕ)
    (d : (SimpleGraph.pathGraph K).Dart) : ℕ :=
  if h : d.fst.1 + 1 = d.snd.1 then ρLower ⟨d.fst, h.trans_lt d.snd.2⟩
  else ρUpper ⟨d.snd, ((SimpleGraph.pathGraph_adj.mp d.adj).resolve_left h).trans_lt d.fst.2⟩

theorem pathGraphDartRankProfile_def {K : ℕ} (ρLower ρUpper : {i : Fin K // i.1 + 1 < K} → ℕ)
    (d : (SimpleGraph.pathGraph K).Dart) :
    pathGraphDartRankProfile ρLower ρUpper d =
      if h : d.fst.1 + 1 = d.snd.1 then ρLower ⟨d.fst, h.trans_lt d.snd.2⟩
      else ρUpper ⟨d.snd,
        ((SimpleGraph.pathGraph_adj.mp d.adj).resolve_left h).trans_lt d.fst.2⟩ := rfl

@[simp, grind =] theorem pathGraphDartRankProfile_lower {K : ℕ}
    (ρLower ρUpper : {i : Fin K // i.1 + 1 < K} → ℕ) (s : {i : Fin K // i.1 + 1 < K}) :
    pathGraphDartRankProfile ρLower ρUpper (pathLowerDart s) = ρLower s := by
  simp [pathGraphDartRankProfile_def]

@[simp, grind =] theorem pathGraphDartRankProfile_upper {K : ℕ}
    (ρLower ρUpper : {i : Fin K // i.1 + 1 < K} → ℕ) (s : {i : Fin K // i.1 + 1 < K}) :
    pathGraphDartRankProfile ρLower ρUpper (pathUpperDart s) = ρUpper s := by
  have h : ¬ (pathUpperDart s).fst.1 + 1 = (pathUpperDart s).snd.1 := by simp; omega
  rw [pathGraphDartRankProfile_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Exact equivalence between `IsSSSWithRankProfile` over `k + 1` stages and
`IsTSSWithRankProfile` on `SimpleGraph.pathGraph (k + 1)`. -/
theorem isSSSWithRankProfile_iff_isTSSWithRankProfile {R : Type*} [Semiring R]
    {A : Matrix (Σ i : Fin (k + 1), m i) (Σ j : Fin (k + 1), n j) R}
    {ρLower ρUpper : {i : Fin (k + 1) // i.1 + 1 < k + 1} → ℕ} :
    IsSSSWithRankProfile A ρLower ρUpper ↔
      IsTSSWithRankProfile (SimpleGraph.pathGraph (k + 1))
        (SimpleGraph.isTree_pathGraph_add_one k) A
        (pathGraphDartRankProfile ρLower ρUpper) := by
  let hG := SimpleGraph.isTree_pathGraph_add_one k
  refine ⟨fun ⟨G, hGA⟩ ↦ ?_, fun ⟨S, hSA⟩ ↦ ?_⟩
  · let e : ∀ d, pathGraphDartState (fun s ↦ Fin (ρLower s)) (fun s ↦ Fin (ρUpper s)) d ≃
        Fin (pathGraphDartRankProfile ρLower ρUpper d) := fun d ↦
      if h : d.fst.1 + 1 = d.snd.1 then
        (pathGraphDartStateLowerEquiv _ _ h).trans
          (finCongr (by rw [pathGraphDartRankProfile_def, dite_eq_left_of_eq_true (eq_true h)]))
      else
        (pathGraphDartStateUpperEquiv _ _ h).trans
          (finCongr (by rw [pathGraphDartRankProfile_def, dite_eq_right_of_eq_false (eq_false h)]))
    exact ⟨G.toTSSGenerator.reindexState e,
      (G.toTSSGenerator.toMatrix_reindexState e hG).trans (G.toTSSGenerator_toMatrix.trans hGA)⟩
  · refine ⟨S.toSSSGenerator.reindexState
        (fun s ↦ finCongr (pathGraphDartRankProfile_lower ρLower ρUpper s))
        (fun s ↦ finCongr (pathGraphDartRankProfile_upper ρLower ρUpper s)), ?_⟩
    rw [S.toSSSGenerator.toMatrix_reindexState, S.toSSSGenerator_toMatrix, hSA]

/-- Exact equivalence characterizing `IsTSSWithRankProfile` on `SimpleGraph.pathGraph (k + 1)`
in terms of `IsSSSWithRankProfile`. -/
theorem isTSSWithRankProfile_pathGraph_iff_isSSSWithRankProfile {R : Type*} [Semiring R]
    {A : Matrix (Σ i : Fin (k + 1), m i) (Σ j : Fin (k + 1), n j) R}
    {ρ : (SimpleGraph.pathGraph (k + 1)).Dart → ℕ} :
    IsTSSWithRankProfile (SimpleGraph.pathGraph (k + 1))
        (SimpleGraph.isTree_pathGraph_add_one k) A ρ ↔
      IsSSSWithRankProfile A (fun s ↦ ρ (pathLowerDart s)) (fun s ↦ ρ (pathUpperDart s)) := by
  rw [isSSSWithRankProfile_iff_isTSSWithRankProfile]
  have hρ : pathGraphDartRankProfile (fun s ↦ ρ (pathLowerDart s))
      (fun s ↦ ρ (pathUpperDart s)) = ρ := by
    ext d; rcases d with ⟨⟨u, v⟩, hadj⟩
    by_cases h : u.1 + 1 = v.1
    · have hd : (⟨(u, v), hadj⟩ : (SimpleGraph.pathGraph (k + 1)).Dart) =
          pathLowerDart ⟨u, h.trans_lt v.2⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Fin.ext h.symm))
      rw [hd, pathGraphDartRankProfile_lower]
    · have h' : v.1 + 1 = u.1 := (SimpleGraph.pathGraph_adj.mp hadj).resolve_left h
      have hd : (⟨(u, v), hadj⟩ : (SimpleGraph.pathGraph (k + 1)).Dart) =
          pathUpperDart ⟨v, h'.trans_lt u.2⟩ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext (Fin.ext h'.symm) rfl)
      rw [hd, pathGraphDartRankProfile_upper]
  rw [hρ]

/-- Every SSS matrix over a field with rank profiles bounded by `c` satisfies `HasGIRS`. -/
theorem IsSSSWithRankProfile.hasGIRS_of_le {F : Type*} [Field F] [∀ j, Fintype (n j)]
    {A : Matrix (Σ i : Fin (k + 1), m i) (Σ j : Fin (k + 1), n j) F}
    {ρLower ρUpper : {i : Fin (k + 1) // i.1 + 1 < k + 1} → ℕ} {c : ℝ}
    (hA : IsSSSWithRankProfile A ρLower ρUpper)
    (hL : ∀ s, (ρLower s : ℝ) ≤ c) (hU : ∀ s, (ρUpper s : ℝ) ≤ c) :
    HasGIRS (SimpleGraph.pathGraph (k + 1)) A c := by
  refine (isSSSWithRankProfile_iff_isTSSWithRankProfile.mp hA).hasGIRS_of_le fun d ↦ ?_
  rw [pathGraphDartRankProfile_def]; split_ifs with h <;> [exact hL _; exact hU _]

end SpinnerAndRankProfile

end PathGraphEquivalence

section SSSWitnesses

/-- Zero causal/anti-causal rank profile on 4 stages. -/
def sssFourZeroProfile : {i : Fin 4 // i.1 + 1 < 4} → ℕ := fun _ ↦ 0

/-- Unit causal/anti-causal rank profile on 4 stages. -/
def sssFourOneProfile : {i : Fin 4 // i.1 + 1 < 4} → ℕ := fun _ ↦ 1

/-- Concrete 4-stage rational SSS generator realizing a rank-1 off-diagonal matrix. -/
def sssFourWitnessGen :
    SSSGenerator 4 (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)
      (fun s ↦ Fin (sssFourOneProfile s)) (fun s ↦ Fin (sssFourOneProfile s)) ℚ where
  diag _ := !![1]
  lowerB _ _ := !![1]
  lowerU _ _ _ := !![1]
  lowerC _ _ := !![1]
  upperP _ _ := !![1]
  upperW _ _ _ := !![1]
  upperQ _ _ := !![1]

/-- Concrete 4-stage `4 × 4` all-ones rational SSS witness matrix (equation `eq:SSSSn4`). -/
def sssFourWitness : Matrix (Σ _ : Fin 4, Fin 1) (Σ _ : Fin 4, Fin 1) ℚ :=
  sssFourWitnessGen.toMatrix

/-- Exact SSS rank-profile and `HasGIRS` witness specification for `sssFourWitness`. -/
theorem sssFourWitness_spec :
    IsSSSWithRankProfile sssFourWitness sssFourOneProfile sssFourOneProfile ∧
    HasGIRS (SimpleGraph.pathGraph 4) sssFourWitness 1 ∧
    ¬ IsSSSWithRankProfile sssFourWitness sssFourZeroProfile sssFourZeroProfile := by
  have h1 : IsSSSWithRankProfile sssFourWitness sssFourOneProfile sssFourOneProfile :=
    ⟨sssFourWitnessGen, rfl⟩
  refine ⟨h1, h1.hasGIRS_of_le (fun _ ↦ by norm_num [sssFourOneProfile])
      (fun _ ↦ by norm_num [sssFourOneProfile]), ?_⟩
  rintro ⟨G, hG⟩
  have hblk := congrArg (fun M ↦ sigmaBlock M ⟨(0 : Fin 4).1 + 1, by decide⟩ 0) hG
  rw [G.sigmaBlock_toMatrix_succ_left 0 (by decide)] at hblk
  have hzero :
      G.lowerCSucc 0 (Nat.one_lt_succ_succ 2) * G.lowerB 0 (Nat.one_lt_succ_succ 2) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hempty : IsEmpty (Fin (sssFourZeroProfile ⟨0, Nat.one_lt_succ_succ 2⟩)) := Fin.isEmpty'
    exact @Fintype.sum_empty _ _ _ _ hempty _
  rw [hzero] at hblk
  have hval := congrArg (fun M ↦ M 0 0) hblk
  have hwit : sigmaBlock sssFourWitness ⟨(0 : Fin 4).1 + 1, by decide⟩ 0 0 0 = 1 := by
    rw [sssFourWitness, sssFourWitnessGen.sigmaBlock_toMatrix_succ_left 0 (by decide),
      Matrix.mul_apply]
    change ∑ _ : Fin 1, (1 : ℚ) * 1 = 1
    simp
  rw [hwit] at hval
  norm_num at hval

/-- Positive existence witness: there exists a 4-stage SSS matrix over `ℚ` with unit causal and
anti-causal rank profiles and `HasGIRS (SimpleGraph.pathGraph 4) · 1`. -/
theorem exists_isSSSWithRankProfile_four :
    ∃ A : Matrix (Σ _ : Fin 4, Fin 1) (Σ _ : Fin 4, Fin 1) ℚ,
      IsSSSWithRankProfile A (fun _ ↦ 1) (fun _ ↦ 1) ∧
      HasGIRS (SimpleGraph.pathGraph 4) A 1 :=
  ⟨sssFourWitness, sssFourWitness_spec.1, sssFourWitness_spec.2.1⟩

/-- Negative existence witness: there exists a 4-stage matrix over `ℚ` failing
`IsSSSWithRankProfile · 0 0`. -/
theorem exists_not_isSSSWithRankProfile_four :
    ∃ A : Matrix (Σ _ : Fin 4, Fin 1) (Σ _ : Fin 4, Fin 1) ℚ,
      ¬ IsSSSWithRankProfile A (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨sssFourWitness, sssFourWitness_spec.2.2⟩

end SSSWitnesses

end Papers.arxiv_2402_13381
