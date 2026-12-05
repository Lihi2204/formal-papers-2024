module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.ShallowWalkBridge
public import Papers.arxiv_2402_17911.BrickworkCNOT

/-!
# Two-Site `PauliMPS` Transfer Operators

Formalizes the single-site and two-site `PauliMPS` transfer operators (`PauliMPS.allIZ`,
`PauliMPS.applySingleSiteTransfer`, `twoSiteBondDim`, `PauliMPS.applyTwoSiteTransfer`, `updateTwo`)
used to represent brickwork noisy Pauli weights in Section 3.2 (`main.tex:278`), Algorithm 1
(`main.tex:293`), and Appendix C.2 (`main.tex:697-723`, Eqs. (38)--(41)) under standard Lean axioms
for `arXiv:2402.17911v2`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped BigOperators Kronecker Matrix

/-! ### 1. Single-Site and Two-Site `PauliMPS` Transfer Operators -/

/-- Bond-dimension-1 `PauliMPS` vector `|+⟩ = [1, 0, 0, 1]^{⊗ N}` representing `{I, Z}^N`
readout selection (`main.tex:720-723`, Eq. (41)). -/
def PauliMPS.allIZ (N : ℕ) : PauliMPS N (fun _ ↦ 1) :=
  ⟨rfl, rfl, fun _ p ↦ Matrix.of fun _ _ ↦ if p = .I ∨ p = .Z then 1 else 0⟩

@[simp] theorem PauliMPS.allIZ_eval (N : ℕ) (P : PauliString N) :
    (PauliMPS.allIZ N).eval P = ∏ j : Fin N, if P j = .I ∨ P j = .Z then (1 : ℂ) else 0 := by
  rw [PauliMPS.eval_def]
  have hl : (PauliMPS.allIZ N).leftIdx = 0 := Fin.ext (PauliMPS.leftIdx_val _)
  have hr : (PauliMPS.allIZ N).rightIdx = 0 := Fin.ext (PauliMPS.rightIdx_val _)
  rw [hl, hr]
  have h1 : ∀ (M : ℕ) (f : Fin M → ℂ),
      matrixChainProd (fun _ ↦ Fin 1) (fun j ↦ Matrix.of fun _ _ ↦ f j) 0 0 =
        ∏ j : Fin M, f j := by
    intro M; induction M with
    | zero => intro _; simp [matrixChainProd_zero]
    | succ M ih =>
      intro f
      rw [matrixChainProd_succ, Matrix.mul_apply, Fin.sum_univ_one, Fin.prod_univ_succ,
        ← ih (fun j ↦ f j.succ)]
      rfl
  exact h1 N (fun j ↦ if P j = .I ∨ P j = .Z then (1 : ℂ) else 0)

/-- Applies a single-site transfer operator `A` across all `N` sites of a `PauliMPS` without
changing any bond dimension. -/
def PauliMPS.applySingleSiteTransfer {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ)
    (A : Fin N → Matrix PauliOp PauliOp ℂ) : PauliMPS N χ :=
  ⟨M.h0, M.hN, fun j p ↦ ∑ q : PauliOp, A j q p • M.tensor j q⟩

private lemma matrixChainProd_singleSite : ∀ (N : ℕ) {χ : Fin (N + 1) → ℕ}
    (T : ∀ j : Fin N, PauliOp → Matrix (Fin (χ j.castSucc)) (Fin (χ j.succ)) ℂ)
    (A : Fin N → Matrix PauliOp PauliOp ℂ) (P : PauliString N),
    matrixChainProd (fun k ↦ Fin (χ k)) (fun j ↦ ∑ q : PauliOp, A j q (P j) • T j q) =
      ∑ Q : PauliString N, (∏ j : Fin N, A j (Q j) (P j)) •
        matrixChainProd (fun k ↦ Fin (χ k)) (fun j ↦ T j (Q j))
  | 0, χ, T, A, P => by simp [matrixChainProd_zero]
  | N + 1, χ, T, A, P => by
    rw [matrixChainProd_succ]
    have ih := matrixChainProd_singleSite N (χ := fun k ↦ χ k.succ) (fun j ↦ T j.succ)
      (fun j ↦ A j.succ) (fun j ↦ P j.succ)
    rw [ih, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    let e : PauliOp × PauliString N ≃ PauliString (N + 1) :=
      { toFun p := Fin.cons p.1 p.2, invFun Q := (Q 0, Fin.tail Q),
        left_inv p := by simp, right_inv Q := Fin.cons_self_tail Q }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨q₀, Q'⟩ _ ↦ ?_
    have hz : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := Fin.ext (Nat.zero_mod _).symm
    rw [Fin.prod_univ_succ, matrixChainProd_succ]
    simp [e, hz]

theorem PauliMPS.applySingleSiteTransfer_eval {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ)
    (A : Fin N → Matrix PauliOp PauliOp ℂ) (P : PauliString N) :
    (M.applySingleSiteTransfer A).eval P =
      ∑ Q : PauliString N, (∏ j : Fin N, A j (Q j) (P j)) * M.eval Q := by
  have hl : (M.applySingleSiteTransfer A).leftIdx = M.leftIdx :=
    Fin.ext ((PauliMPS.leftIdx_val _).trans (PauliMPS.leftIdx_val M).symm)
  have hr : (M.applySingleSiteTransfer A).rightIdx = M.rightIdx :=
    Fin.ext ((PauliMPS.rightIdx_val _).trans (PauliMPS.rightIdx_val M).symm)
  rw [PauliMPS.eval_def, hl, hr]
  change matrixChainProd (fun k ↦ Fin (χ k))
      (fun j ↦ ∑ q : PauliOp, A j q (P j) • M.tensor j q) M.leftIdx M.rightIdx = _
  rw [matrixChainProd_singleSite N M.tensor A P]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PauliMPS.eval_def]

/-- Bond-dimension update multiplying `χ` by `16` exclusively at bond `j + 1`. -/
def twoSiteBondDim {N : ℕ} (χ : Fin (N + 1) → ℕ) (j : ℕ) : Fin (N + 1) → ℕ :=
  fun k ↦ if (k : ℕ) = j + 1 then χ k * 16 else χ k

@[simp] theorem twoSiteBondDim_apply {N : ℕ} (χ : Fin (N + 1) → ℕ) (j : ℕ) (k : Fin (N + 1)) :
    twoSiteBondDim χ j k = if (k : ℕ) = j + 1 then χ k * 16 else χ k := by
  rfl

private lemma twoSiteBondDim_eq {N : ℕ} (χ : Fin (N + 1) → ℕ) (j : ℕ) (k : Fin (N + 1))
    (h : (k : ℕ) = j + 1) : twoSiteBondDim χ j k = χ k * 16 := by
  simp [twoSiteBondDim, h]

private lemma twoSiteBondDim_ne {N : ℕ} (χ : Fin (N + 1) → ℕ) (j : ℕ) (k : Fin (N + 1))
    (h : (k : ℕ) ≠ j + 1) : twoSiteBondDim χ j k = χ k := by
  simp [twoSiteBondDim, h]

private def pauliOpEquiv : PauliOp ≃ Fin 4 where
  toFun | .I => 0 | .X => 1 | .Y => 2 | .Z => 3
  invFun | 0 => .I | 1 => .X | 2 => .Y | 3 => .Z
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def midEquiv (m : ℕ) : Fin m × (PauliOp × PauliOp) ≃ Fin (m * 16) :=
  (Equiv.prodCongr (Equiv.refl (Fin m))
    ((pauliOpEquiv.prodCongr pauliOpEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

private def twoSiteTensor {N : ℕ} (χ : Fin (N + 1) → ℕ)
    (T : ∀ k : Fin N, PauliOp → Matrix (Fin (χ k.castSucc)) (Fin (χ k.succ)) ℂ)
    (j : ℕ) (G : PauliOp × PauliOp → PauliOp × PauliOp → ℂ) (k : Fin N) (p : PauliOp) :
    Matrix (Fin (twoSiteBondDim χ j k.castSucc)) (Fin (twoSiteBondDim χ j k.succ)) ℂ :=
  if hk0 : (k : ℕ) = j then
    let eL : Fin (twoSiteBondDim χ j k.castSucc) ≃ Fin (χ k.castSucc) :=
      finCongr (twoSiteBondDim_ne χ j k.castSucc (by simp [hk0]))
    let eR : Fin (twoSiteBondDim χ j k.succ) ≃ Fin (χ k.succ) × (PauliOp × PauliOp) :=
      (finCongr (twoSiteBondDim_eq χ j k.succ (by simp [hk0]))).trans (midEquiv _).symm
    (Matrix.of fun (a : Fin (χ k.castSucc)) (b : Fin (χ k.succ) × (PauliOp × PauliOp)) ↦
      if b.2.2 = p then T k b.2.1 a b.1 else 0).submatrix eL eR
  else if hk1 : (k : ℕ) = j + 1 then
    let eL : Fin (twoSiteBondDim χ j k.castSucc) ≃ Fin (χ k.castSucc) × (PauliOp × PauliOp) :=
      (finCongr (twoSiteBondDim_eq χ j k.castSucc (by simp [hk1]))).trans (midEquiv _).symm
    let eR : Fin (twoSiteBondDim χ j k.succ) ≃ Fin (χ k.succ) :=
      finCongr (twoSiteBondDim_ne χ j k.succ (by simp [hk1]))
    (Matrix.of fun (b : Fin (χ k.castSucc) × (PauliOp × PauliOp)) (c : Fin (χ k.succ)) ↦
      ∑ q₁ : PauliOp, G (b.2.1, q₁) (b.2.2, p) * T k q₁ b.1 c).submatrix eL eR
  else
    let eL : Fin (twoSiteBondDim χ j k.castSucc) ≃ Fin (χ k.castSucc) :=
      finCongr (twoSiteBondDim_ne χ j k.castSucc (by simp [hk1]))
    let eR : Fin (twoSiteBondDim χ j k.succ) ≃ Fin (χ k.succ) :=
      finCongr (twoSiteBondDim_ne χ j k.succ (by simp [hk0]))
    (T k p).submatrix eL eR

/-- Applies a general 2-qubit transfer matrix `G` at adjacent sites `(j, j + 1)`, increasing the
bond dimension ONLY at bond `j + 1` by factor `16`. -/
def PauliMPS.applyTwoSiteTransfer {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ)
    (j : ℕ) (hj : j + 1 < N) (G : PauliOp × PauliOp → PauliOp × PauliOp → ℂ) :
    PauliMPS N (twoSiteBondDim χ j) where
  h0 := by simp [twoSiteBondDim, M.h0]
  hN := by
    have hne : N ≠ j + 1 := by omega
    simp [twoSiteBondDim, hne, M.hN]
  tensor k p := twoSiteTensor χ M.tensor j G k p

/-- Updates sites `j` and `j + 1` of an $N$-qubit Pauli string `P` to `q₀` and `q₁`. -/
def updateTwo {N : ℕ} (P : PauliString N) (j : ℕ) (q₀ q₁ : PauliOp) : PauliString N :=
  fun k ↦ if (k : ℕ) = j then q₀ else if (k : ℕ) = j + 1 then q₁ else P k

theorem updateTwo_def {N : ℕ} (P : PauliString N) (j : ℕ) (q₀ q₁ : PauliOp) :
    updateTwo P j q₀ q₁ =
      fun k : Fin N ↦ if (k : ℕ) = j then q₀ else if (k : ℕ) = j + 1 then q₁ else P k := by
  rfl

@[simp] theorem updateTwo_apply {N : ℕ} (P : PauliString N) (j : ℕ) (q₀ q₁ : PauliOp)
    (k : Fin N) :
    updateTwo P j q₀ q₁ k =
      if (k : ℕ) = j then q₀ else if (k : ℕ) = j + 1 then q₁ else P k := by
  rfl

private lemma matrixChainProd_submatrix {N : ℕ} {β γ : Fin (N + 1) → Type*}
    [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
    [∀ k, Fintype (γ k)] [∀ k, DecidableEq (γ k)]
    (e : ∀ k, β k ≃ γ k)
    (A : ∀ j : Fin N, Matrix (β j.castSucc) (β j.succ) ℂ)
    (B : ∀ j : Fin N, Matrix (γ j.castSucc) (γ j.succ) ℂ)
    (hAB : ∀ j : Fin N, A j = (B j).submatrix (e j.castSucc) (e j.succ)) :
    matrixChainProd β A =
      (matrixChainProd γ B).submatrix (e ⟨0, Nat.zero_lt_succ N⟩) (e (Fin.last N)) := by
  induction N with
  | zero => simp [matrixChainProd_zero, Matrix.submatrix_one_equiv]
  | succ N ih =>
    rw [matrixChainProd_succ, matrixChainProd_succ, hAB ⟨0, Nat.zero_lt_succ N⟩,
      ih (fun k ↦ e k.succ) (fun j ↦ A j.succ) (fun j ↦ B j.succ) (fun j ↦ hAB j.succ)]
    exact Matrix.submatrix_mul_equiv _ _ _ _ _

private lemma twoSiteTensor_chainProd :
    ∀ (N : ℕ) {χ : Fin (N + 1) → ℕ}
      (T : ∀ k : Fin N, PauliOp → Matrix (Fin (χ k.castSucc)) (Fin (χ k.succ)) ℂ)
      (j : ℕ) (hj : j + 1 < N) (G : PauliOp × PauliOp → PauliOp × PauliOp → ℂ)
      (P : PauliString N),
      matrixChainProd (fun k ↦ Fin (twoSiteBondDim χ j k))
        (fun k ↦ twoSiteTensor χ T j G k (P k)) =
      (∑ q₀ : PauliOp, ∑ q₁ : PauliOp,
        G (q₀, q₁) (P ⟨j, Nat.lt_of_succ_lt hj⟩, P ⟨j + 1, hj⟩) •
          matrixChainProd (fun k ↦ Fin (χ k)) (fun k ↦ T k (updateTwo P j q₀ q₁ k))).submatrix
        (finCongr (twoSiteBondDim_ne χ j ⟨0, Nat.zero_lt_succ N⟩ (by simp)))
        (finCongr (twoSiteBondDim_ne χ j (Fin.last N) (by simp; omega)))
  | 0, _, _, j, hj, _, _ => (Nat.not_lt_zero _ hj).elim
  | 1, _, _, j, hj, _, _ => by omega
  | N + 2, χ, T, 0, hj, G, P => by
    rw [matrixChainProd_succ, matrixChainProd_succ (fun k ↦ Fin (twoSiteBondDim χ 0 k.succ))]
    have h0 : twoSiteTensor χ T 0 G ⟨0, Nat.zero_lt_succ (N + 1)⟩
          (P ⟨0, Nat.zero_lt_succ (N + 1)⟩) =
        (Matrix.of fun a (b : Fin (χ (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ) ×
            (PauliOp × PauliOp)) ↦
          if b.2.2 = P ⟨0, Nat.zero_lt_succ (N + 1)⟩ then
            T ⟨0, Nat.zero_lt_succ (N + 1)⟩ b.2.1 a b.1 else 0).submatrix
          (finCongr (twoSiteBondDim_ne χ 0 (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).castSucc
            (by simp)))
          ((finCongr (twoSiteBondDim_eq χ 0 (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ
            (by simp))).trans (midEquiv _).symm) := by
      dsimp only [twoSiteTensor]; rw [dite_eq_left rfl]
    have h1 : twoSiteTensor χ T 0 G (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ
          (P (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ) =
        (Matrix.of fun (b : Fin (χ (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ) ×
            (PauliOp × PauliOp)) c ↦
          ∑ q₁ : PauliOp, G (b.2.1, q₁) (b.2.2, P (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ) *
            T (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ q₁ b.1 c).submatrix
          ((finCongr (twoSiteBondDim_eq χ 0 (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ
            (by simp))).trans (midEquiv _).symm)
          (finCongr (twoSiteBondDim_ne χ 0 (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ.succ
            (by simp only [Fin.val_succ]; omega))) := by
      dsimp only [twoSiteTensor]
      rw [dite_eq_right (by simp), dite_eq_left (by simp)]; rfl
    have htail : matrixChainProd (fun k : Fin (N + 1) ↦ Fin (twoSiteBondDim χ 0 k.succ.succ))
        (fun k : Fin N ↦ twoSiteTensor χ T 0 G k.succ.succ (P k.succ.succ)) =
        (matrixChainProd (fun k : Fin (N + 1) ↦ Fin (χ k.succ.succ))
          (fun k : Fin N ↦ T k.succ.succ (P k.succ.succ))).submatrix
          (finCongr (twoSiteBondDim_ne χ 0 (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ.succ
            (by simp only [Fin.val_succ]; omega)))
          (finCongr (twoSiteBondDim_ne χ 0 (Fin.last (N + 2)) (by simp))) :=
      matrixChainProd_submatrix
        (fun k ↦ finCongr (twoSiteBondDim_ne χ 0 k.succ.succ (by simp))) _ _ fun k ↦ by
        dsimp only [twoSiteTensor]
        rw [dite_eq_right (by simp), dite_eq_right (by simp)]
    rw [h0, h1, htail, ← Matrix.mul_assoc]
    let T1 : PauliOp →
        Matrix (Fin (χ (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ))
          (Fin (χ (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ.succ)) ℂ :=
      fun q₁ ↦ T (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ q₁
    have hmul01 :
        (Matrix.of fun a (b : Fin (χ (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ) ×
            (PauliOp × PauliOp)) ↦
          if b.2.2 = P ⟨0, Nat.zero_lt_succ (N + 1)⟩ then
            T ⟨0, Nat.zero_lt_succ (N + 1)⟩ b.2.1 a b.1 else 0).submatrix
          (finCongr (twoSiteBondDim_ne χ 0 (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).castSucc
            (by simp)))
          ((finCongr (twoSiteBondDim_eq χ 0 (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ
            (by simp))).trans (midEquiv _).symm) *
        (Matrix.of fun (b : Fin (χ (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ) ×
            (PauliOp × PauliOp)) c ↦
          ∑ q₁ : PauliOp, G (b.2.1, q₁) (b.2.2, P (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ) *
            T (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ q₁ b.1 c).submatrix
          ((finCongr (twoSiteBondDim_eq χ 0 (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).succ
            (by simp))).trans (midEquiv _).symm)
          (finCongr (twoSiteBondDim_ne χ 0 (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ.succ
            (by simp only [Fin.val_succ]; omega))) =
        (∑ q₀ : PauliOp, ∑ q₁ : PauliOp,
          G (q₀, q₁) (P ⟨0, Nat.zero_lt_succ (N + 1)⟩,
            P (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ) •
          (T ⟨0, Nat.zero_lt_succ (N + 1)⟩ q₀ * T1 q₁)).submatrix
          (finCongr (twoSiteBondDim_ne χ 0 (⟨0, Nat.zero_lt_succ (N + 1)⟩ : Fin (N + 2)).castSucc
            (by simp)))
          (finCongr (twoSiteBondDim_ne χ 0 (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ.succ
            (by simp only [Fin.val_succ]; omega))) := by
      rw [Matrix.submatrix_mul_equiv]
      congr 1; ext a c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [T1]; ring
    rw [hmul01, Matrix.submatrix_mul_equiv]
    congr 1
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Matrix.smul_mul]
    congr 1
    rw [matrixChainProd_succ, matrixChainProd_succ (fun k ↦ Fin (χ k.succ))]
    have ht0 : T ⟨0, Nat.zero_lt_succ (N + 1)⟩
        (updateTwo P 0 q₀ q₁ ⟨0, Nat.zero_lt_succ (N + 1)⟩) =
        T ⟨0, Nat.zero_lt_succ (N + 1)⟩ q₀ := rfl
    have ht1 : T (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ
        (updateTwo P 0 q₀ q₁ (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ) =
        T (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)).succ q₁ := rfl
    have htl : (fun k : Fin N ↦ T k.succ.succ (updateTwo P 0 q₀ q₁ k.succ.succ)) =
        fun k : Fin N ↦ T k.succ.succ (P k.succ.succ) := funext fun k ↦ by simp
    rw [ht0, ht1, htl, Matrix.mul_assoc]
  | N + 2, χ, T, j + 1, hj, G, P => by
    have hj' : j + 1 < N + 1 := Nat.lt_of_succ_lt_succ hj
    let k0 : Fin (N + 2) := ⟨0, Nat.zero_lt_succ (N + 1)⟩
    rw [matrixChainProd_succ]
    have h0 : twoSiteTensor χ T (j + 1) G k0 (P k0) = (T k0 (P k0)).submatrix
        (finCongr (twoSiteBondDim_ne χ (j + 1) k0.castSucc (by simp [k0])))
        (finCongr (twoSiteBondDim_ne χ (j + 1) k0.succ (by simp [k0]))) := by
      dsimp only [twoSiteTensor]
      rw [dite_eq_right (by simp [k0]), dite_eq_right (by simp [k0])]
    have hbd (k : Fin (N + 2)) :
        twoSiteBondDim χ (j + 1) k.succ = twoSiteBondDim (fun m ↦ χ m.succ) j k := by
      simp [twoSiteBondDim]
    have htail : matrixChainProd (fun k : Fin (N + 2) ↦ Fin (twoSiteBondDim χ (j + 1) k.succ))
        (fun k : Fin (N + 1) ↦ twoSiteTensor χ T (j + 1) G k.succ (P k.succ)) =
        (matrixChainProd (fun k : Fin (N + 2) ↦ Fin (twoSiteBondDim (fun m ↦ χ m.succ) j k))
          (fun k : Fin (N + 1) ↦ twoSiteTensor (fun m ↦ χ m.succ) (fun m ↦ T m.succ) j G k
            (Fin.tail P k))).submatrix
          (finCongr (hbd ⟨0, Nat.zero_lt_succ (N + 1)⟩)) (finCongr (hbd (Fin.last (N + 1)))) :=
      matrixChainProd_submatrix (fun k ↦ finCongr (hbd k)) _ _ fun k ↦ by
        ext a b
        dsimp only [twoSiteTensor, Matrix.submatrix_apply, Fin.tail]
        by_cases hk0 : (k : ℕ) = j
        · have hk0' : (k.succ : ℕ) = j + 1 := by simp [hk0]
          rw [dite_eq_left hk0', dite_eq_left hk0]
          simp only [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply, Fin.cast_cast]
          rfl
        · have hk0' : (k.succ : ℕ) ≠ j + 1 := by simp [hk0]
          rw [dite_eq_right hk0', dite_eq_right hk0]
          by_cases hk1 : (k : ℕ) = j + 1
          · have hk1' : (k.succ : ℕ) = j + 1 + 1 := by simp [hk1]
            rw [dite_eq_left hk1', dite_eq_left hk1]
            simp only [Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply, Fin.cast_cast]
            rfl
          · have hk1' : (k.succ : ℕ) ≠ j + 1 + 1 := by simp [hk1]
            rw [dite_eq_right hk1', dite_eq_right hk1]
            simp only [Matrix.submatrix_apply, finCongr_apply, Fin.cast_cast]
    have ih := twoSiteTensor_chainProd (N + 1) (χ := fun m ↦ χ m.succ)
      (fun m ↦ T m.succ) j hj' G (Fin.tail P)
    rw [htail, ih, Matrix.submatrix_submatrix, h0]
    have hcompL : (finCongr (twoSiteBondDim_ne (fun m ↦ χ m.succ) j ⟨0, Nat.zero_lt_succ (N + 1)⟩
        (by simp))) ∘ (finCongr (hbd ⟨0, Nat.zero_lt_succ (N + 1)⟩)) =
        finCongr (twoSiteBondDim_ne χ (j + 1) k0.succ (by simp [k0])) := by
      ext x; rfl
    have hcompR : (finCongr (twoSiteBondDim_ne (fun m ↦ χ m.succ) j (Fin.last (N + 1))
        (by simp; omega))) ∘ (finCongr (hbd (Fin.last (N + 1)))) =
        finCongr (twoSiteBondDim_ne χ (j + 1) (Fin.last (N + 2)) (by simp; omega)) := by
      ext x; rfl
    rw [hcompL, hcompR, Matrix.submatrix_mul_equiv]
    congr 1
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Matrix.mul_smul]; congr 1
    rw [matrixChainProd_succ (fun k ↦ Fin (χ k))]
    have hu0 : updateTwo P (j + 1) q₀ q₁ k0 = P k0 := by simp [k0]
    have hut (m : Fin (N + 1)) : updateTwo P (j + 1) q₀ q₁ m.succ =
        updateTwo (Fin.tail P) j q₀ q₁ m := by simp [Fin.tail]
    change T k0 (P k0) *
        matrixChainProd (fun k ↦ Fin (χ k.succ))
          (fun k ↦ T k.succ (updateTwo (Fin.tail P) j q₀ q₁ k)) =
      T k0 (updateTwo P (j + 1) q₀ q₁ k0) *
        matrixChainProd (fun k ↦ Fin (χ k.succ))
          (fun k ↦ T k.succ (updateTwo P (j + 1) q₀ q₁ k.succ))
    simp_rw [hu0, hut]

theorem PauliMPS.applyTwoSiteTransfer_eval {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ)
    (j : ℕ) (hj : j + 1 < N) (G : PauliOp × PauliOp → PauliOp × PauliOp → ℂ) (P : PauliString N) :
    (M.applyTwoSiteTransfer j hj G).eval P =
      ∑ q₀ : PauliOp, ∑ q₁ : PauliOp,
        G (q₀, q₁) (P ⟨j, Nat.lt_of_succ_lt hj⟩, P ⟨j + 1, hj⟩) *
          M.eval (updateTwo P j q₀ q₁) := by
  rw [PauliMPS.eval_def]
  change matrixChainProd (fun k ↦ Fin (twoSiteBondDim χ j k))
      (fun k ↦ twoSiteTensor χ M.tensor j G k (P k))
      (M.applyTwoSiteTransfer j hj G).leftIdx (M.applyTwoSiteTransfer j hj G).rightIdx = _
  rw [twoSiteTensor_chainProd N M.tensor j hj G P, Matrix.submatrix_apply]
  have hl : (finCongr (twoSiteBondDim_ne χ j ⟨0, Nat.zero_lt_succ N⟩ (by simp)))
      (M.applyTwoSiteTransfer j hj G).leftIdx = M.leftIdx :=
    Fin.ext (by rw [finCongr_apply, Fin.val_cast, PauliMPS.leftIdx_val, PauliMPS.leftIdx_val])
  have hr : (finCongr (twoSiteBondDim_ne χ j (Fin.last N) (by simp; omega)))
      (M.applyTwoSiteTransfer j hj G).rightIdx = M.rightIdx :=
    Fin.ext (by rw [finCongr_apply, Fin.val_cast, PauliMPS.rightIdx_val, PauliMPS.rightIdx_val])
  rw [hl, hr]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PauliMPS.eval_def]

end Papers.arxiv_2402_17911
