module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v3), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20059.ParallelAut
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multi-Block Automorphism Group Characterization `thm:caratt_h0_msomme`

This module formalizes the multi-block characterization of the automorphism group $H_\circ$ of a
parallel alternative operation from Section 2 (`sec2_parall.tex` L136–247) of Calderini, Civino,
and Invernizzi (*Optimal s-boxes against alternative operations and linear propagation*,
`arXiv:2403.20059v3`):

1. **Block equivalence & decomposition**: `blockVecEquiv`, `parallelRowLinearEquiv`, `blockA`,
   `blockB`, `blockC`, `blockD`, `assembleBlockMatrix`, and `assembleFullBlockMatrix`.
2. **Multi-block characterization (`thm:caratt_h0_msomme`)**: `thm_caratt_h0_msomme`
   characterizing when $\Lambda \in (\mathbb{F}_2)^{(bs) \times (bs)}$ lies in $H_\circ$ for a
   parallel operation $\circ = (\circ_1, \dots, \circ_b)$ with $\dim(W_{\circ_j}) = s - 2$ and
   common defining vector $\mathbf{b}$.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped Affine Matrix

namespace Papers.arxiv_2403_20059

section Helpers

private lemma zmod2_add_self'' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_cases' (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma det_eq_one_of_isUnit_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (ZMod 2)} (hM : IsUnit M) : M.det = 1 := by
  rcases (Matrix.isUnit_iff_isUnit_det M).mp hM with ⟨u, hu⟩
  rcases zmod2_cases' u.val with h | h
  · exact absurd h u.ne_zero
  · rw [← hu, h]

private def det2 (u v : Vec 2) : ZMod 2 :=
  u 0 * v 1 + u 1 * v 0

private lemma det2_vecMul (u v : Vec 2) (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    det2 (Matrix.vecMul u A) (Matrix.vecMul v A) = A.det * det2 u v := by
  dsimp [det2]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, sub_eq_add_neg]
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hneg : -(A 0 1 * A 1 0) = A 0 1 * A 1 0 := CharTwo.neg_eq _
  rw [hneg]
  calc (u 0 * A 0 0 + u 1 * A 1 0) * (v 0 * A 0 1 + v 1 * A 1 1) +
        (u 0 * A 0 1 + u 1 * A 1 1) * (v 0 * A 0 0 + v 1 * A 1 0)
      = (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (u 0 * v 1 + u 1 * v 0) +
          2 * (u 0 * v 0 * A 0 0 * A 0 1 + u 1 * v 1 * A 1 0 * A 1 1) := by ring
    _ = (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (u 0 * v 1 + u 1 * v 0) := by
          rw [htwo, zero_mul, add_zero]

private lemma zmod2_vec2_symp_eq_zero_iff (u v : Vec 2) :
    det2 u v = 0 ↔ u = 0 ∨ v = 0 ∨ u = v := by
  dsimp [det2]
  constructor
  · intro h
    rcases zmod2_cases' (u 0) with hu0 | hu0 <;>
      rcases zmod2_cases' (u 1) with hu1 | hu1 <;>
      rcases zmod2_cases' (v 0) with hv0 | hv0 <;>
      rcases zmod2_cases' (v 1) with hv1 | hv1
    all_goals first
      | (left; ext i; fin_cases i <;> first | exact hu0 | exact hu1)
      | (right; left; ext i; fin_cases i <;> first | exact hv0 | exact hv1)
      | (right; right; ext i; fin_cases i <;>
          first | exact hu0.trans hv0.symm | exact hu1.trans hv1.symm)
      | (exfalso; simp [hu0, hu1, hv0, hv1] at h)
  · rintro (rfl | rfl | rfl)
    · simp
    · simp
    · rw [mul_comm (u 1)]; exact zmod2_add_self'' _

private lemma sum_fin_split2 {s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2) (f : Fin s → ZMod 2) :
    ∑ k : Fin s, f k =
      (∑ a : Fin 2, f ⟨a.val, by omega⟩) +
      (∑ b : Fin d, f ⟨2 + b.val, by omega⟩) := by
  let e : Fin 2 ⊕ Fin d ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + d = s))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; rfl

private lemma isUnit_of_vecMul_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 2)) (hinj : ∀ v : ι → ZMod 2, Matrix.vecMul v M = 0 → v = 0) :
    IsUnit M := by
  let f : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun v ↦ Matrix.vecMul v M
      map_add' := fun u v ↦ Matrix.add_vecMul M u v
      map_smul' := fun c v ↦ Matrix.smul_vecMul c v M }
  have hfinj : Function.Injective f := fun u v huv ↦ sub_eq_zero.mp
    (hinj (u - v) (by rw [← sub_eq_zero] at huv; simpa [f, Matrix.sub_vecMul] using huv))
  let e : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
    LinearEquiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  let M' : Matrix ι ι (ZMod 2) := Matrix.of fun i j ↦ e.symm (Pi.single i 1) j
  have hMM' : M * M' = 1 := by
    ext i j
    have hi : e (Pi.single i 1) = fun c ↦ M i c := funext fun c ↦ by
      simp [e, f, Matrix.vecMul, dotProduct, Pi.single_apply]
    have hsym := congrFun (e.symm_apply_apply (Pi.single i 1)) j
    rw [hi] at hsym
    have hesym : Matrix.vecMul (fun c ↦ M i c) M' = e.symm (fun c ↦ M i c) := by
      have hexp : (fun c ↦ M i c) = ∑ r : ι, M i r • Pi.single r 1 := funext fun c ↦ by
        simp [Pi.single_apply]
      conv_rhs => rw [hexp, map_sum]
      ext k; simp only [Matrix.vecMul, dotProduct, M', Matrix.of_apply,
        Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
    change Matrix.vecMul (fun c ↦ M i c) M' j = (1 : Matrix ι ι (ZMod 2)) i j
    rw [hesym, hsym]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hM'M : M' * M = 1 := by
    ext i j
    have hrow : Matrix.vecMul (e.symm (Pi.single i 1)) M = (M' * M) i := funext fun c ↦ rfl
    rw [← congrFun hrow j]
    change e (e.symm (Pi.single i 1)) j = (1 : Matrix ι ι (ZMod 2)) i j
    rw [e.apply_symm_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  exact ⟨⟨M, M', hMM', hM'M⟩, rfl⟩

end Helpers

/-! ### Multi-Block Characterization `thm:caratt_h0_msomme` (`sec2_parall.tex` L136–247) -/

section MultiBlockAut

/-- Linear isomorphism identifying `(Fin b → Vec s)` with `Vec (b * s)` via `finProdFinEquiv`. -/
def blockVecEquiv (b s : ℕ) : (Fin b → Vec s) ≃ₗ[ZMod 2] Vec (b * s) where
  toFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i r := v (finProdFinEquiv (i, r))
  left_inv x := funext fun i ↦ funext fun r ↦ by simp
  right_inv v := funext fun k ↦ by dsimp only; rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem blockVecEquiv_def (b s : ℕ) (x : Fin b → Vec s) :
    blockVecEquiv b s x = fun k ↦ x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [blockVecEquiv]; rfl

@[simp]
theorem blockVecEquiv_apply (b s : ℕ) (x : Fin b → Vec s) (k : Fin (b * s)) :
    blockVecEquiv b s x k = x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rw [blockVecEquiv_def]

@[simp]
theorem blockVecEquiv_symm_apply (b s : ℕ) (v : Vec (b * s)) (i : Fin b) (r : Fin s) :
    (blockVecEquiv b s).symm v i r = v (finProdFinEquiv (i, r)) := by
  rw [blockVecEquiv]; rfl

/-- Right-multiplication action of `u ∈ GL(b * s, 𝔽_2)` on `(Fin b → Vec s)` via
`blockVecEquiv`. -/
def parallelRowLinearEquiv {b s : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin (b * s)) (ZMod 2)) :
    (Fin b → Vec s) ≃ₗ[ZMod 2] (Fin b → Vec s) :=
  (blockVecEquiv b s).trans ((rowLinearEquiv u).trans (blockVecEquiv b s).symm)

theorem parallelRowLinearEquiv_def {b s : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin (b * s)) (ZMod 2)) :
    parallelRowLinearEquiv u =
      (blockVecEquiv b s).trans ((rowLinearEquiv u).trans (blockVecEquiv b s).symm) := by
  rw [parallelRowLinearEquiv]

@[simp]
theorem parallelRowLinearEquiv_apply {b s : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin (b * s)) (ZMod 2))
    (x : Fin b → Vec s) (j : Fin b) (r : Fin s) :
    parallelRowLinearEquiv u x j r =
      Matrix.vecMul (blockVecEquiv b s x) u.val (finProdFinEquiv (j, r)) := by
  rw [parallelRowLinearEquiv_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    blockVecEquiv_symm_apply, rowLinearEquiv_apply]

/-- The `(i, j)` strong-to-strong `2 × 2` block `A_{ij}` of `Λ ∈ (𝔽_2)^{(b*s) × (b*s)}`. -/
def blockA {b s : ℕ} (hs : 3 ≤ s) (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun p q ↦
    Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, ⟨q.val, by omega⟩))

theorem blockA_def {b s : ℕ} (hs : 3 ≤ s) (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) :
    blockA hs Λ i j = Matrix.of fun p q ↦
      Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, ⟨q.val, by omega⟩)) := by
  rw [blockA]

@[simp]
theorem blockA_apply {b s : ℕ} (hs : 3 ≤ s) (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) (p q : Fin 2) :
    blockA hs Λ i j p q =
      Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, ⟨q.val, by omega⟩)) := by
  rw [blockA_def, Matrix.of_apply]

/-- The `(i, j)` strong-to-weak `2 × d` block `B_{ij}` of `Λ ∈ (𝔽_2)^{(b*s) × (b*s)}`. -/
def blockB {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) : Matrix (Fin 2) (Fin d) (ZMod 2) :=
  Matrix.of fun p q ↦
    Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, ⟨2 + q.val, by omega⟩))

theorem blockB_def {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2)) (i j : Fin b) :
    blockB hs hd Λ i j = Matrix.of fun p q ↦
      Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, ⟨2 + q.val, by omega⟩)) := by
  rw [blockB]

@[simp]
theorem blockB_apply {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) (p : Fin 2) (q : Fin d) :
    blockB hs hd Λ i j p q =
      Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, ⟨2 + q.val, by omega⟩)) := by
  rw [blockB_def, Matrix.of_apply]

/-- The `(i, j)` weak-to-strong `d × 2` block `C_{ij}` of `Λ ∈ (𝔽_2)^{(b*s) × (b*s)}`. -/
def blockC {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) : Matrix (Fin d) (Fin 2) (ZMod 2) :=
  Matrix.of fun p q ↦
    Λ (finProdFinEquiv (i, ⟨2 + p.val, by omega⟩)) (finProdFinEquiv (j, ⟨q.val, by omega⟩))

theorem blockC_def {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2)) (i j : Fin b) :
    blockC hs hd Λ i j = Matrix.of fun p q ↦
      Λ (finProdFinEquiv (i, ⟨2 + p.val, by omega⟩)) (finProdFinEquiv (j, ⟨q.val, by omega⟩)) := by
  rw [blockC]

@[simp]
theorem blockC_apply {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) (p : Fin d) (q : Fin 2) :
    blockC hs hd Λ i j p q =
      Λ (finProdFinEquiv (i, ⟨2 + p.val, by omega⟩)) (finProdFinEquiv (j, ⟨q.val, by omega⟩)) := by
  rw [blockC_def, Matrix.of_apply]

/-- The `(i, j)` weak-to-weak `d × d` block `D_{ij}` of `Λ ∈ (𝔽_2)^{(b*s) × (b*s)}`. -/
def blockD {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun p q ↦
    Λ (finProdFinEquiv (i, ⟨2 + p.val, by omega⟩)) (finProdFinEquiv (j, ⟨2 + q.val, by omega⟩))

theorem blockD_def {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2)) (i j : Fin b) :
    blockD hs hd Λ i j = Matrix.of fun p q ↦
      Λ (finProdFinEquiv (i, ⟨2 + p.val, by omega⟩))
        (finProdFinEquiv (j, ⟨2 + q.val, by omega⟩)) := by
  rw [blockD]

@[simp]
theorem blockD_apply {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
    (i j : Fin b) (p q : Fin d) :
    blockD hs hd Λ i j p q =
      Λ (finProdFinEquiv (i, ⟨2 + p.val, by omega⟩))
        (finProdFinEquiv (j, ⟨2 + q.val, by omega⟩)) := by
  rw [blockD_def, Matrix.of_apply]

/-- Assembles `b × b` blocks `D_{ij} : Matrix (Fin d) (Fin d) (ZMod 2)` into a single
`(b * d) × (b * d)` matrix (`sec2_parall.tex` item 4 of `thm:caratt_h0_msomme`). -/
def assembleBlockMatrix {b d : ℕ}
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) :
    Matrix (Fin (b * d)) (Fin (b * d)) (ZMod 2) :=
  Matrix.of fun r c ↦
    D (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
      (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2

theorem assembleBlockMatrix_def {b d : ℕ}
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) :
    assembleBlockMatrix D = Matrix.of fun r c ↦
      D (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by
  rw [assembleBlockMatrix]

@[simp]
theorem assembleBlockMatrix_apply {b d : ℕ}
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) (i j : Fin b) (p q : Fin d) :
    assembleBlockMatrix D (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) = D i j p q := by
  simp only [assembleBlockMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Assembles `b × b` block families `(A_{ij}, B_{ij}, C_{ij}, D_{ij})` into a
`(b * s) × (b * s)` matrix over `ZMod 2`. -/
def assembleFullBlockMatrix {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Fin b → Fin b → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Fin b → Fin b → Matrix (Fin 2) (Fin d) (ZMod 2))
    (C : Fin b → Fin b → Matrix (Fin d) (Fin 2) (ZMod 2))
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) :
    Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2) :=
  Matrix.of fun r c ↦
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if hr : pr.2.val < 2 then
      if hc : pc.2.val < 2 then A pr.1 pc.1 ⟨pr.2.val, hr⟩ ⟨pc.2.val, hc⟩
      else B pr.1 pc.1 ⟨pr.2.val, hr⟩ ⟨pc.2.val - 2, by omega⟩
    else
      if hc : pc.2.val < 2 then C pr.1 pc.1 ⟨pr.2.val - 2, by omega⟩ ⟨pc.2.val, hc⟩
      else D pr.1 pc.1 ⟨pr.2.val - 2, by omega⟩ ⟨pc.2.val - 2, by omega⟩

theorem assembleFullBlockMatrix_def {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Fin b → Fin b → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Fin b → Fin b → Matrix (Fin 2) (Fin d) (ZMod 2))
    (C : Fin b → Fin b → Matrix (Fin d) (Fin 2) (ZMod 2))
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) :
    assembleFullBlockMatrix hs hd A B C D = Matrix.of fun r c ↦
      let pr := finProdFinEquiv.symm r
      let pc := finProdFinEquiv.symm c
      if hr : pr.2.val < 2 then
        if hc : pc.2.val < 2 then A pr.1 pc.1 ⟨pr.2.val, hr⟩ ⟨pc.2.val, hc⟩
        else B pr.1 pc.1 ⟨pr.2.val, hr⟩ ⟨pc.2.val - 2, by omega⟩
      else
        if hc : pc.2.val < 2 then C pr.1 pc.1 ⟨pr.2.val - 2, by omega⟩ ⟨pc.2.val, hc⟩
        else D pr.1 pc.1 ⟨pr.2.val - 2, by omega⟩ ⟨pc.2.val - 2, by omega⟩ := by
  rw [assembleFullBlockMatrix]

@[simp]
theorem blockA_assembleFullBlockMatrix {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Fin b → Fin b → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Fin b → Fin b → Matrix (Fin 2) (Fin d) (ZMod 2))
    (C : Fin b → Fin b → Matrix (Fin d) (Fin 2) (ZMod 2))
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) :
    blockA hs (assembleFullBlockMatrix hs hd A B C D) = A := by
  ext i j p q
  simp only [blockA_apply, assembleFullBlockMatrix_def, Matrix.of_apply,
    Equiv.symm_apply_apply, p.isLt, q.isLt, ↓reduceDIte]

@[simp]
theorem blockB_assembleFullBlockMatrix {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Fin b → Fin b → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Fin b → Fin b → Matrix (Fin 2) (Fin d) (ZMod 2))
    (C : Fin b → Fin b → Matrix (Fin d) (Fin 2) (ZMod 2))
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) :
    blockB hs hd (assembleFullBlockMatrix hs hd A B C D) = B := by
  ext i j p q
  have hq : ¬ (2 + q.val < 2) := by omega
  simp only [blockB_apply, assembleFullBlockMatrix_def, Matrix.of_apply,
    Equiv.symm_apply_apply, p.isLt, hq, ↓reduceDIte, Nat.add_sub_cancel_left]

@[simp]
theorem blockC_assembleFullBlockMatrix {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Fin b → Fin b → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Fin b → Fin b → Matrix (Fin 2) (Fin d) (ZMod 2))
    (C : Fin b → Fin b → Matrix (Fin d) (Fin 2) (ZMod 2))
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) :
    blockC hs hd (assembleFullBlockMatrix hs hd A B C D) = C := by
  ext i j p q
  have hp : ¬ (2 + p.val < 2) := by omega
  simp only [blockC_apply, assembleFullBlockMatrix_def, Matrix.of_apply,
    Equiv.symm_apply_apply, hp, q.isLt, ↓reduceDIte, Nat.add_sub_cancel_left]

@[simp]
theorem blockD_assembleFullBlockMatrix {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    (A : Fin b → Fin b → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Fin b → Fin b → Matrix (Fin 2) (Fin d) (ZMod 2))
    (C : Fin b → Fin b → Matrix (Fin d) (Fin 2) (ZMod 2))
    (D : Fin b → Fin b → Matrix (Fin d) (Fin d) (ZMod 2)) :
    blockD hs hd (assembleFullBlockMatrix hs hd A B C D) = D := by
  ext i j p q
  have hp : ¬ (2 + p.val < 2) := by omega
  have hq : ¬ (2 + q.val < 2) := by omega
  simp only [blockD_apply, assembleFullBlockMatrix_def, Matrix.of_apply,
    Equiv.symm_apply_apply, hp, hq, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Theorem `thm:caratt_h0_msomme` (`sec2_parall.tex` L136–247): characterization of the
automorphism group `H_∘ ≤ GL(V, +)` of a parallel alternative operation `∘ = (∘_1, ..., ∘_b)`
on `Fin b → Vec s` where each `∘_j` has `W_{∘_j} = canonicalWeakKeySubspace s d _` (`d = s - 2`)
and defining vector `bVec ∈ (𝔽_2)^d`. -/
theorem thm_caratt_h0_msomme {b s d : ℕ} (hs : 3 ≤ s) (hd : d = s - 2)
    {T : Subgroup ((Fin b → Vec s) ≃ᵃ[ZMod 2] (Fin b → Vec s))}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    {Tj : Fin b → Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hTj : ∀ j : Fin b, IsRegularElemAbelianTwoSubgroup (Tj j))
    (hPar : IsParallelAltOpWith hT Tj hTj)
    (hDual : ∀ j : Fin b, IsDualTranslationSubgroup (hTj j))
    (hW : ∀ j : Fin b, weakKeySubspace (hTj j) = canonicalWeakKeySubspace s d (by omega))
    (bVec : Vec d)
    (hb : ∀ j : Fin b,
      definingMatrix (hTj j) (by omega : d ≤ s) ⟨0, by omega⟩ ⟨1, by omega⟩ = bVec)
    (Λ : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2)) :
    (∃ u : Matrix.GeneralLinearGroup (Fin (b * s)) (ZMod 2),
      u.val = Λ ∧ parallelRowLinearEquiv u ∈ altAutGroup hT) ↔
    ((∀ i : Fin b, ∃! j : Fin b, blockA hs Λ i j ≠ 0) ∧
      (∀ j : Fin b, ∃! i : Fin b, blockA hs Λ i j ≠ 0) ∧
      (∀ i j : Fin b, blockA hs Λ i j ≠ 0 → IsUnit (blockA hs Λ i j))) ∧
    (∀ i j : Fin b, blockC hs hd Λ i j = 0) ∧
    ((∀ i j : Fin b,
      (blockA hs Λ i j = 0 → Matrix.vecMul bVec (blockD hs hd Λ i j) = 0) ∧
      (IsUnit (blockA hs Λ i j) → Matrix.vecMul bVec (blockD hs hd Λ i j) = bVec)) ∧
     IsUnit (assembleBlockMatrix (blockD hs hd Λ))) := by
  have hds : d ≤ s := by omega
  have hForm : ∀ j : Fin b, HasCanonicalBlockForm (hTj j) hds := fun j ↦
    hasCanonicalBlockForm_of_weakKeySubspace_eq (hTj j) hds (hDual j) (hW j)
  let strongBlk : (Fin b → Vec s) → Fin b → Vec 2 := fun x j p ↦ x j ⟨p.val, by omega⟩
  have haltMul_lt : ∀ (x y : Fin b → Vec s) (j : Fin b) (p : Fin 2),
      altMul hT x y j ⟨p.val, by omega⟩ = 0 := fun x y j p ↦ by
    rw [altMul_eq_of_isParallelAltOpWith hPar]
    exact altMul_apply_lt_of_hasCanonicalBlockForm (hTj j) hds (hForm j) (x j) (y j)
      (by dsimp; omega)
  have haltMul_tail : ∀ (x y : Fin b → Vec s) (j : Fin b) (k : Fin d),
      altMul hT x y j ⟨2 + k.val, by omega⟩ =
        det2 (strongBlk x j) (strongBlk y j) * bVec k := fun x y j k ↦ by
    rw [altMul_eq_of_isParallelAltOpWith hPar]
    have hidx : (⟨2 + k.val, by omega⟩ : Fin s) = ⟨s - d + k.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, ← tailVec_apply hds (altMul (hTj j) (x j) (y j)) k,
      altMul_tailVec_sum_eq (hTj j) hds (hForm j) (hDual j)]
    have hsum2 : ∀ f : Fin (s - d) → ZMod 2,
        ∑ r : Fin (s - d), f r = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := fun f ↦ by
      let e : Fin 2 ≃ Fin (s - d) := finCongr (by omega : 2 = s - d)
      rw [← Equiv.sum_comp e f, Fin.sum_univ_two]; rfl
    rw [hsum2]; simp_rw [hsum2]
    rw [definingMatrix_diag (hTj j) hds ⟨0, by omega⟩,
      definingMatrix_diag (hTj j) hds ⟨1, by omega⟩,
      definingMatrix_symm (hTj j) hds ⟨1, by omega⟩ ⟨0, by omega⟩, hb j]
    simp only [Pi.zero_apply, Fin.val_zero, Fin.val_one, det2, strongBlk]
    ring
  have hvecMul_split : ∀ (M : Matrix (Fin (b * s)) (Fin (b * s)) (ZMod 2))
      (x : Fin b → Vec s) (j : Fin b) (q : Fin s),
      Matrix.vecMul (blockVecEquiv b s x) M (finProdFinEquiv (j, q)) =
        (∑ i : Fin b, ∑ p : Fin 2,
          x i ⟨p.val, by omega⟩ * M (finProdFinEquiv (i, ⟨p.val, by omega⟩))
            (finProdFinEquiv (j, q))) +
        (∑ i : Fin b, ∑ m : Fin d,
          x i ⟨2 + m.val, by omega⟩ * M (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
            (finProdFinEquiv (j, q))) := fun M x j q ↦ by
    simp only [Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [blockVecEquiv_apply, Equiv.symm_apply_apply]
    simp_rw [sum_fin_split2 hs hd]
    exact Finset.sum_add_distrib
  let blkBasis : Fin b → Fin s → (Fin b → Vec s) := fun i r j ↦
    if j = i then stdBasis s r else 0
  have hbasis_eval : ∀ (u : Matrix.GeneralLinearGroup (Fin (b * s)) (ZMod 2))
      (i j : Fin b) (r q : Fin s),
      parallelRowLinearEquiv u (blkBasis i r) j q =
        u.val (finProdFinEquiv (i, r)) (finProdFinEquiv (j, q)) := fun u i j r q ↦ by
    rw [parallelRowLinearEquiv_apply, hvecMul_split]
    have hzero_blk : ∀ (i' : Fin b), i' ≠ i → ∀ (c : Fin s), blkBasis i r i' c = 0 := by
      intro i' hi' c; simp [blkBasis, hi']
    have hsum_i1 : ∑ i' : Fin b, ∑ p : Fin 2, blkBasis i r i' ⟨p.val, by omega⟩ *
        u.val (finProdFinEquiv (i', ⟨p.val, by omega⟩)) (finProdFinEquiv (j, q)) =
        ∑ p : Fin 2, stdBasis s r ⟨p.val, by omega⟩ *
          u.val (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, q)) := by
      rw [Finset.sum_eq_single i]
      · simp [blkBasis]
      · intro i' _ hi'; exact Finset.sum_eq_zero fun p _ ↦ by rw [hzero_blk i' hi', zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_i2 : ∑ i' : Fin b, ∑ m : Fin d, blkBasis i r i' ⟨2 + m.val, by omega⟩ *
        u.val (finProdFinEquiv (i', ⟨2 + m.val, by omega⟩)) (finProdFinEquiv (j, q)) =
        ∑ m : Fin d, stdBasis s r ⟨2 + m.val, by omega⟩ *
          u.val (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩)) (finProdFinEquiv (j, q)) := by
      rw [Finset.sum_eq_single i]
      · simp [blkBasis]
      · intro i' _ hi'; exact Finset.sum_eq_zero fun m _ ↦ by rw [hzero_blk i' hi', zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_i1, hsum_i2]
    simp only [stdBasis_apply]
    by_cases hr : r.val < 2
    · have h1 : ∑ p : Fin 2, (if (⟨p.val, by omega⟩ : Fin s) = r then (1 : ZMod 2) else 0) *
          u.val (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, q)) =
          u.val (finProdFinEquiv (i, r)) (finProdFinEquiv (j, q)) := by
        rw [Finset.sum_eq_single ⟨r.val, hr⟩]
        · simp
        · intro p _ hp; have hne : (⟨p.val, by omega⟩ : Fin s) ≠ r := fun h ↦ hp (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this ⊢; exact this))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ m : Fin d, (if (⟨2 + m.val, by omega⟩ : Fin s) = r then (1 : ZMod 2) else 0) *
          u.val (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩)) (finProdFinEquiv (j, q)) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          have hne : (⟨2 + m.val, by omega⟩ : Fin s) ≠ r := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
      rw [h1, h2, add_zero]
    · have h1 : ∑ p : Fin 2, (if (⟨p.val, by omega⟩ : Fin s) = r then (1 : ZMod 2) else 0) *
          u.val (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, q)) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          have hne : (⟨p.val, by omega⟩ : Fin s) ≠ r := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; have := p.isLt; omega
          simp [hne]
      have h2 : ∑ m : Fin d, (if (⟨2 + m.val, by omega⟩ : Fin s) = r then (1 : ZMod 2) else 0) *
          u.val (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩)) (finProdFinEquiv (j, q)) =
          u.val (finProdFinEquiv (i, r)) (finProdFinEquiv (j, q)) := by
        rw [Finset.sum_eq_single ⟨r.val - 2, by omega⟩]
        · have hidx : (⟨2 + (r.val - 2), by omega⟩ : Fin s) = r := Fin.ext (by dsimp; omega)
          simp [hidx]
        · intro m _ hm; have hne : (⟨2 + m.val, by omega⟩ : Fin s) ≠ r := fun h ↦ hm (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this ⊢; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, zero_add]
  constructor
  · rintro ⟨u, rfl, hu⟩
    let f := parallelRowLinearEquiv u
    have hC0 : ∀ i j : Fin b, blockC hs hd u.val i j = 0 := fun i j ↦ by
      ext m q
      have hm_mem : blkBasis i ⟨2 + m.val, by omega⟩ ∈ weakKeySubspace hT := by
        rw [mem_weakKeySubspace_iff_of_isParallelAltOpWith hPar]; intro r
        dsimp [blkBasis]; split_ifs
        · rw [hW]; exact stdBasis_mem_canonicalWeakKeySubspace hds (by dsimp; omega)
        · exact Submodule.zero_mem _
      have hf_mem : f (blkBasis i ⟨2 + m.val, by omega⟩) ∈ weakKeySubspace hT := by
        rw [← weakKeySubspace_map_eq_of_mem_altAutGroup hT hu]; exact ⟨_, hm_mem, rfl⟩
      rw [mem_weakKeySubspace_iff_of_isParallelAltOpWith hPar] at hf_mem
      simp_rw [hW, mem_canonicalWeakKeySubspace_iff] at hf_mem
      simpa [blockC_apply, f, hbasis_eval] using
        hf_mem j ⟨q.val, by omega⟩ (by dsimp; have := q.isLt; omega)
    have hD_unit : IsUnit (assembleBlockMatrix (blockD hs hd u.val)) := by
      refine isUnit_of_vecMul_injective _ fun w hw ↦ ?_
      let x : Fin b → Vec s := fun i r ↦
        if hr : r.val < 2 then 0 else w (finProdFinEquiv (i, ⟨r.val - 2, by omega⟩))
      have hfx0 : f x = 0 := funext fun j ↦ funext fun q ↦ by
        rw [parallelRowLinearEquiv_apply, hvecMul_split]
        have hstrong0 : ∑ i : Fin b, ∑ p : Fin 2, x i ⟨p.val, by omega⟩ *
            u.val (finProdFinEquiv (i, ⟨p.val, by omega⟩)) (finProdFinEquiv (j, q)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun p _ ↦ by
            have hp : (⟨p.val, by omega⟩ : Fin s).val < 2 := p.isLt
            dsimp only [x]; split_ifs with h_lt
            · rw [zero_mul]
            · exact absurd hp h_lt
        rw [hstrong0, zero_add]
        by_cases hq : q.val < 2
        · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
          have hCij : u.val (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
              (finProdFinEquiv (j, q)) = blockC hs hd u.val i j m ⟨q.val, hq⟩ := rfl
          rw [hCij, hC0 i j, Matrix.zero_apply, mul_zero]
        · have hwj := congrFun hw (finProdFinEquiv (j, ⟨q.val - 2, by omega⟩))
          simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hwj
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at hwj
          convert hwj using 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          have hm_not : ¬ (2 + m.val < 2) := by omega
          have hq_eq : (⟨2 + (q.val - 2), by omega⟩ : Fin s) = q := Fin.ext (by dsimp; omega)
          simp only [x, hm_not, ↓reduceDIte, Nat.add_sub_cancel_left,
            assembleBlockMatrix_apply, blockD_apply, hq_eq]
      have hx0 : x = 0 := f.injective (hfx0.trans (map_zero f).symm)
      ext idx
      have hk := congrFun (congrFun hx0 (finProdFinEquiv.symm idx).1)
        ⟨2 + (finProdFinEquiv.symm idx).2.val, by omega⟩
      have hnot : ¬ (2 + (finProdFinEquiv.symm idx).2.val < 2) := by omega
      simp only [x, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Prod.mk.eta,
        Equiv.apply_symm_apply, Pi.zero_apply] at hk
      exact hk
    have hstrong_f : ∀ (y : Fin b → Vec s) (j : Fin b),
        strongBlk (f y) j = ∑ i : Fin b, Matrix.vecMul (strongBlk y i) (blockA hs u.val i j) := by
      intro y j; ext q
      dsimp [strongBlk, f]; rw [parallelRowLinearEquiv_apply, hvecMul_split]
      have hweak0 : ∑ i : Fin b, ∑ m : Fin d, y i ⟨2 + m.val, by omega⟩ *
          u.val (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
            (finProdFinEquiv (j, ⟨q.val, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ by
          have hCij : u.val (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
              (finProdFinEquiv (j, ⟨q.val, by omega⟩)) = blockC hs hd u.val i j m q := rfl
          rw [hCij, hC0 i j, Matrix.zero_apply, mul_zero]
      rw [hweak0, add_zero]
      simp only [Matrix.vecMul, dotProduct, blockA_apply, Finset.sum_apply]
    have hA_row_eq : ∀ (i j : Fin b) (p : Fin 2),
        strongBlk (f (blkBasis i ⟨p.val, by omega⟩)) j = blockA hs u.val i j p := fun i j p ↦ by
      ext q; simp [strongBlk, f, hbasis_eval, blockA_apply]
    have hmul_pres := (mem_altAutGroup_iff_altMul hT).mp hu
    have hBD_eq : ∀ (i j : Fin b) (k : Fin d),
        Matrix.vecMul bVec (blockD hs hd u.val i j) k =
          det2 (blockA hs u.val i j 0) (blockA hs u.val i j 1) * bVec k := by
      intro i j k
      let e0 := blkBasis i ⟨0, by omega⟩
      let e1 := blkBasis i ⟨1, by omega⟩
      have hpres := congrFun (congrFun (hmul_pres e0 e1) j) ⟨2 + k.val, by omega⟩
      have hleft : f (altMul hT e0 e1) j ⟨2 + k.val, by omega⟩ =
          Matrix.vecMul bVec (blockD hs hd u.val i j) k := by
        dsimp [f]; rw [parallelRowLinearEquiv_apply, hvecMul_split]
        have hstrong0 : ∑ r : Fin b, ∑ p : Fin 2, altMul hT e0 e1 r ⟨p.val, by omega⟩ *
            u.val (finProdFinEquiv (r, ⟨p.val, by omega⟩))
              (finProdFinEquiv (j, ⟨2 + k.val, by omega⟩)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun p _ ↦ by
            rw [haltMul_lt, zero_mul]
        rw [hstrong0, zero_add, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [haltMul_tail]
          have hdet1 : det2 (strongBlk e0 i) (strongBlk e1 i) = 1 := by
            simp [det2, strongBlk, e0, e1, blkBasis, stdBasis_apply]
          rw [hdet1, one_mul]
          dsimp only
          rw [blockD_apply]
        · intro r _ hri
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [haltMul_tail]
          have hzero : strongBlk e0 r = 0 := funext fun a ↦ by simp [strongBlk, e0, blkBasis, hri]
          rw [hzero]; simp [det2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hright : altMul hT (f e0) (f e1) j ⟨2 + k.val, by omega⟩ =
          det2 (blockA hs u.val i j 0) (blockA hs u.val i j 1) * bVec k := by
        rw [haltMul_tail]
        have h0 := hA_row_eq i j 0
        have h1 := hA_row_eq i j 1
        simp only [Fin.val_zero, Fin.val_one] at h0 h1
        rw [h0, h1]
      rw [← hleft, ← hright, hpres]
    have hA_orth : ∀ (i l j : Fin b), i ≠ l → ∀ (p q : Fin 2),
        det2 (blockA hs u.val i j p) (blockA hs u.val l j q) = 0 := by
      intro i l j hil p q
      by_cases hb0 : bVec = 0
      · exfalso; exact definingMatrix_01_ne_zero hs hd (hTj j) (hDual j) (hW j) ((hb j).trans hb0)
      · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, bVec k₀ ≠ 0 := by
          by_contra h0; push Not at h0; exact hb0 (funext h0)
        have hm0 : altMul hT (blkBasis i ⟨p.val, by omega⟩) (blkBasis l ⟨q.val, by omega⟩) = 0 := by
          ext r c; by_cases hc : c.val < 2
          · simpa [hc] using haltMul_lt (blkBasis i ⟨p.val, by omega⟩)
              (blkBasis l ⟨q.val, by omega⟩) r ⟨c.val, hc⟩
          · let ck : Fin d := ⟨c.val - 2, by omega⟩
            have hc_eq : (⟨2 + ck.val, by omega⟩ : Fin s) = c := Fin.ext (by dsimp [ck]; omega)
            rw [← hc_eq, haltMul_tail]
            have hdet0 : det2 (strongBlk (blkBasis i ⟨p.val, by omega⟩) r)
                (strongBlk (blkBasis l ⟨q.val, by omega⟩) r) = 0 := by
              by_cases hri : r = i
              · subst hri; have hrl : r ≠ l := hil
                have hzero : strongBlk (blkBasis l ⟨q.val, by omega⟩) r = 0 :=
                  funext fun a ↦ by simp [strongBlk, blkBasis, hrl]
                rw [hzero]; simp [det2]
              · have hzero : strongBlk (blkBasis i ⟨p.val, by omega⟩) r = 0 :=
                  funext fun a ↦ by simp [strongBlk, blkBasis, hri]
                rw [hzero]; simp [det2]
            rw [hdet0, zero_mul]; rfl
        have hpres := congrFun (congrFun (hmul_pres (blkBasis i ⟨p.val, by omega⟩)
          (blkBasis l ⟨q.val, by omega⟩)) j) ⟨2 + k₀.val, by omega⟩
        rw [hm0, map_zero, Pi.zero_apply, Pi.zero_apply, haltMul_tail, hA_row_eq, hA_row_eq]
          at hpres
        rcases mul_eq_zero.mp hpres.symm with h0 | h0
        · exact h0
        · exact absurd h0 hk₀
    have hA_col_ex : ∀ j : Fin b, ∃! i : Fin b, blockA hs u.val i j ≠ 0 := by
      intro j
      have hsurj_j : Function.Surjective (fun y : Fin b → Vec s ↦ strongBlk (f y) j) := by
        intro w2
        let z : Fin b → Vec s := fun r c ↦
          if r = j then (if hc : c.val < 2 then w2 ⟨c.val, hc⟩ else 0) else 0
        refine ⟨f.symm z, funext fun q ↦ ?_⟩
        dsimp [strongBlk]; rw [f.apply_symm_apply]
        dsimp only [z]
        split_ifs with hr hq
        · rfl
        · exact absurd q.isLt hq
        · exact absurd rfl hr
      have hat_most_one : ∀ i₁ i₂ : Fin b,
          blockA hs u.val i₁ j ≠ 0 → blockA hs u.val i₂ j ≠ 0 → i₁ = i₂ := by
        intro i₁ i₂ h1 h2; by_contra hne
        obtain ⟨p₁, hp₁⟩ : ∃ p₁ : Fin 2, blockA hs u.val i₁ j p₁ ≠ 0 := by
          by_contra h0; push Not at h0; exact h1 (Matrix.ext fun p q ↦ congrFun (h0 p) q)
        obtain ⟨p₂, hp₂⟩ : ∃ p₂ : Fin 2, blockA hs u.val i₂ j p₂ ≠ 0 := by
          by_contra h0; push Not at h0; exact h2 (Matrix.ext fun p q ↦ congrFun (h0 p) q)
        have heq_row : blockA hs u.val i₁ j p₁ = blockA hs u.val i₂ j p₂ := by
          rcases (zmod2_vec2_symp_eq_zero_iff _ _).mp (hA_orth i₁ i₂ j hne p₁ p₂) with
            h0 | h0 | heq
          · exact absurd h0 hp₁
          · exact absurd h0 hp₂
          · exact heq
        have hall_col : ∀ (i : Fin b) (p : Fin 2),
            blockA hs u.val i j p = 0 ∨ blockA hs u.val i j p = blockA hs u.val i₁ j p₁ := by
          intro i p
          by_cases hi1 : i = i₁
          · subst hi1
            rcases (zmod2_vec2_symp_eq_zero_iff _ _).mp (hA_orth i i₂ j hne p p₂) with
              h0 | h0 | heq
            · exact Or.inl h0
            · exact absurd h0 hp₂
            · exact Or.inr (heq.trans heq_row.symm)
          · rcases (zmod2_vec2_symp_eq_zero_iff _ _).mp (hA_orth i i₁ j hi1 p p₁) with
              h0 | h0 | heq
            · exact Or.inl h0
            · exact absurd h0 hp₁
            · exact Or.inr heq
        have himg_small : ∀ y : Fin b → Vec s,
            strongBlk (f y) j = 0 ∨ strongBlk (f y) j = blockA hs u.val i₁ j p₁ := by
          intro y; rw [hstrong_f]
          have hterm : ∀ i : Fin b, Matrix.vecMul (strongBlk y i) (blockA hs u.val i j) = 0 ∨
              Matrix.vecMul (strongBlk y i) (blockA hs u.val i j) = blockA hs u.val i₁ j p₁ := by
            intro i
            have hexp : Matrix.vecMul (strongBlk y i) (blockA hs u.val i j) =
                strongBlk y i 0 • blockA hs u.val i j 0 +
                strongBlk y i 1 • blockA hs u.val i j 1 := by
              ext q; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
            rw [hexp]
            rcases zmod2_cases' (strongBlk y i 0) with hc0 | hc0 <;>
              rcases zmod2_cases' (strongBlk y i 1) with hc1 | hc1 <;>
              rcases hall_col i 0 with hr0 | hr0 <;>
              rcases hall_col i 1 with hr1 | hr1 <;>
              simp [hc0, hc1, hr0, hr1, zmod2_add_self'']
          suffices ∀ S : Finset (Fin b),
              (∑ i ∈ S, Matrix.vecMul (strongBlk y i) (blockA hs u.val i j)) = 0 ∨
              (∑ i ∈ S, Matrix.vecMul (strongBlk y i) (blockA hs u.val i j)) =
                blockA hs u.val i₁ j p₁ from this Finset.univ
          intro S; classical
          induction S using Finset.induction_on with
          | empty => exact Or.inl rfl
          | @insert i S hi ih =>
            rw [Finset.sum_insert hi]
            rcases hterm i with hti | hti <;> rcases ih with hs0 | hs1
            · exact Or.inl (by rw [hti, hs0, zero_add])
            · exact Or.inr (by rw [hti, hs1, zero_add])
            · exact Or.inr (by rw [hti, hs0, add_zero])
            · exact Or.inl (by rw [hti, hs1]; exact zmod2_add_self'' _)
        let w_bad : Vec 2 := fun q ↦
          if q = 0 then blockA hs u.val i₁ j p₁ 0 + 1 else 1
        obtain ⟨y_bad, hy_bad⟩ := hsurj_j w_bad
        rcases himg_small y_bad with h0 | h1
        · have h0' := congrFun (hy_bad.symm.trans h0) 1
          change w_bad 1 = 0 at h0'
          dsimp only [w_bad] at h0'
          norm_num at h0'
        · have h1' := congrFun (hy_bad.symm.trans h1) 0
          change w_bad 0 = blockA hs u.val i₁ j p₁ 0 at h1'
          dsimp only [w_bad] at h1'
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1'
          have h10 : (1 : ZMod 2) = 0 := add_left_cancel (h1'.trans (add_zero _).symm)
          exact one_ne_zero h10
      obtain ⟨y1, hy1⟩ := hsurj_j (fun _ ↦ 1)
      have hex : ∃ i : Fin b, blockA hs u.val i j ≠ 0 := by
        by_contra hnone; push Not at hnone
        have h0 : strongBlk (f y1) j = 0 := by
          rw [hstrong_f]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hnone i]
        have := congrFun (hy1.symm.trans h0) 0; simp at this
      rcases hex with ⟨i₀, hi₀⟩
      exact ⟨i₀, hi₀, fun i hi ↦ hat_most_one i i₀ hi hi₀⟩
    let colOwner : Fin b → Fin b := fun j ↦ (hA_col_ex j).choose
    have hcolOwner_ne : ∀ j : Fin b, blockA hs u.val (colOwner j) j ≠ 0 :=
      fun j ↦ (hA_col_ex j).choose_spec.1
    have hcolOwner_uniq : ∀ (i j : Fin b), blockA hs u.val i j ≠ 0 → i = colOwner j :=
      fun i j h ↦ (hA_col_ex j).choose_spec.2 i h
    have hcolOwner_surj : Function.Surjective colOwner := by
      intro i
      by_contra hnot
      push Not at hnot
      have hrow0 : ∀ j : Fin b, blockA hs u.val i j = 0 := fun j ↦ by
        by_contra hne; exact hnot j (hcolOwner_uniq i j hne).symm
      let w : Fin (b * d) → ZMod 2 := fun idx ↦
        if (finProdFinEquiv.symm idx).1 = i then bVec (finProdFinEquiv.symm idx).2 else 0
      have hw_mul : Matrix.vecMul w (assembleBlockMatrix (blockD hs hd u.val)) = 0 := by
        ext idx
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · have hidx_eq : finProdFinEquiv ((finProdFinEquiv.symm idx).1,
              (finProdFinEquiv.symm idx).2) = idx := by
            rw [Prod.mk.eta, Equiv.apply_symm_apply]
          have hterm : ∀ m : Fin d, w (finProdFinEquiv (i, m)) *
              assembleBlockMatrix (blockD hs hd u.val) (finProdFinEquiv (i, m)) idx =
              bVec m * blockD hs hd u.val i (finProdFinEquiv.symm idx).1 m
                (finProdFinEquiv.symm idx).2 := fun m ↦ by
            simp only [w, Equiv.symm_apply_apply, ↓reduceIte]
            conv_lhs => rhs; rw [← hidx_eq]
            rw [assembleBlockMatrix_apply]
          simp_rw [hterm]
          change Matrix.vecMul bVec (blockD hs hd u.val i (finProdFinEquiv.symm idx).1)
            (finProdFinEquiv.symm idx).2 = 0
          rw [hBD_eq, hrow0]; simp [det2]
        · intro i' _ hi'
          exact Finset.sum_eq_zero fun m _ ↦ by
            simp only [w, Equiv.symm_apply_apply, hi', ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rcases hD_unit with ⟨uD, huD⟩
      have hw0 : w = 0 := by
        calc w = Matrix.vecMul w 1 := (Matrix.vecMul_one w).symm
          _ = Matrix.vecMul w (uD.val * (uD⁻¹).val) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = Matrix.vecMul (Matrix.vecMul w uD.val) (uD⁻¹).val :=
              (Matrix.vecMul_vecMul w uD.val (uD⁻¹).val).symm
          _ = 0 := by rw [huD, hw_mul, Matrix.zero_vecMul]
      have hb0 : bVec = 0 := funext fun k ↦ by
        have hk := congrFun hw0 (finProdFinEquiv (i, k))
        simp only [w, Equiv.symm_apply_apply, ↓reduceIte, Pi.zero_apply] at hk
        exact hk
      exact definingMatrix_01_ne_zero hs hd (hTj i) (hDual i) (hW i) ((hb i).trans hb0)
    have hcolOwner_bij : Function.Bijective colOwner :=
      Finite.surjective_iff_bijective.mp hcolOwner_surj
    have hA_row_ex : ∀ i : Fin b, ∃! j : Fin b, blockA hs u.val i j ≠ 0 := by
      intro i
      obtain ⟨j₀, hj₀⟩ := hcolOwner_bij.2 i
      refine ⟨j₀, hj₀ ▸ hcolOwner_ne j₀, fun j hj ↦ ?_⟩
      exact hcolOwner_bij.1 ((hcolOwner_uniq i j hj).symm.trans hj₀.symm)
    have hA_unit : ∀ i j : Fin b, blockA hs u.val i j ≠ 0 → IsUnit (blockA hs u.val i j) := by
      intro i j hij
      have hi_owner : i = colOwner j := hcolOwner_uniq i j hij
      refine isUnit_of_vecMul_injective _ fun v2 hv2 ↦ ?_
      let y : Fin b → Vec s := fun r c ↦
        if r = i then (if hc : c.val < 2 then v2 ⟨c.val, hc⟩ else 0) else 0
      have hfy_strong : ∀ r : Fin b, strongBlk (f y) r = 0 := by
        intro r; rw [hstrong_f]
        by_cases hrj : r = j
        · subst hrj
          rw [Finset.sum_eq_single i]
          · have hyi : strongBlk y i = v2 := funext fun a ↦ by
              dsimp only [strongBlk, y]
              split_ifs with h1 h2
              · rfl
              · exact absurd a.isLt h2
              · exact absurd rfl h1
            rw [hyi]; exact hv2
          · intro i' _ hi'i
            have hyi' : strongBlk y i' = 0 := funext fun a ↦ by
              dsimp only [strongBlk, y]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hi'i
            rw [hyi', Matrix.zero_vecMul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact Finset.sum_eq_zero fun i' _ ↦ by
            by_cases hi'i : i' = i
            · subst hi'i
              have hA0 : blockA hs u.val i' r = 0 := by
                by_contra hne
                exact hrj (hcolOwner_bij.1 ((hcolOwner_uniq i' r hne).symm.trans hi_owner))
              rw [hA0, Matrix.vecMul_zero]
            · have hyi' : strongBlk y i' = 0 := funext fun a ↦ by
                dsimp only [strongBlk, y]
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hi'i
              rw [hyi', Matrix.zero_vecMul]
      have hfy_mem : f y ∈ weakKeySubspace hT := by
        rw [mem_weakKeySubspace_iff_of_isParallelAltOpWith hPar]; intro r
        rw [hW, mem_canonicalWeakKeySubspace_iff]; intro c hc
        have h0 := congrFun (hfy_strong r) ⟨c.val, by omega⟩
        simpa [strongBlk] using h0
      rw [← weakKeySubspace_map_eq_of_mem_altAutGroup hT hu] at hfy_mem
      rcases hfy_mem with ⟨w, hw_mem, hfw⟩
      have hyw : y = w := (f.injective hfw).symm
      rw [SetLike.mem_coe, mem_weakKeySubspace_iff_of_isParallelAltOpWith hPar] at hw_mem
      have hwi := hw_mem i
      rw [hW, mem_canonicalWeakKeySubspace_iff] at hwi
      ext a
      have ha := hwi ⟨a.val, by omega⟩ (by dsimp; omega)
      have hy_val : y i ⟨a.val, by omega⟩ = v2 a := by
        dsimp only [y]
        split_ifs with h1 h2
        · rfl
        · exact absurd a.isLt h2
        · exact absurd rfl h1
      rw [← hyw, hy_val] at ha
      exact ha
    have hBD_cond : ∀ i j : Fin b,
        (blockA hs u.val i j = 0 → Matrix.vecMul bVec (blockD hs hd u.val i j) = 0) ∧
        (IsUnit (blockA hs u.val i j) → Matrix.vecMul bVec (blockD hs hd u.val i j) = bVec) := by
      intro i j
      refine ⟨fun h0 ↦ funext fun k ↦ by rw [hBD_eq, h0]; simp [det2],
        fun hunit ↦ funext fun k ↦ ?_⟩
      have hdet_eq : det2 (blockA hs u.val i j 0) (blockA hs u.val i j 1) =
          (blockA hs u.val i j).det := by
        simp only [det2, Matrix.det_fin_two, sub_eq_add_neg]
        congr 1; exact (CharTwo.neg_eq _).symm
      rw [hBD_eq, hdet_eq, det_eq_one_of_isUnit_zmod2 hunit, one_mul]
    exact ⟨⟨hA_row_ex, hA_col_ex, hA_unit⟩, hC0, hBD_cond, hD_unit⟩
  · rintro ⟨⟨hA_row_ex, hA_col_ex, hA_unit⟩, hC0, hBD, hD_unit⟩
    have hΛ_unit : IsUnit Λ := by
      refine isUnit_of_vecMul_injective Λ fun v hv ↦ ?_
      let x : Fin b → Vec s := (blockVecEquiv b s).symm v
      have hxv : blockVecEquiv b s x = v := (blockVecEquiv b s).apply_symm_apply v
      have hv' : ∀ (j : Fin b) (q : Fin s),
          Matrix.vecMul (blockVecEquiv b s x) Λ (finProdFinEquiv (j, q)) = 0 := by
        intro j q; rw [hxv, hv]; rfl
      have hx_strong : ∀ i : Fin b, strongBlk x i = 0 := by
        intro i
        rcases hA_row_ex i with ⟨j, hij, _⟩
        have hcol_zero : ∀ i' : Fin b, i' ≠ i → blockA hs Λ i' j = 0 := by
          intro i' hi'i
          by_contra hne
          rcases hA_col_ex j with ⟨i₀, _, hu_j⟩
          exact hi'i ((hu_j i' hne).trans (hu_j i hij).symm)
        have hvec0 : Matrix.vecMul (strongBlk x i) (blockA hs Λ i j) = 0 := by
          ext q
          have hq := hv' j ⟨q.val, by omega⟩
          rw [hvecMul_split] at hq
          have hweak0 : ∑ i' : Fin b, ∑ m : Fin d, x i' ⟨2 + m.val, by omega⟩ *
              Λ (finProdFinEquiv (i', ⟨2 + m.val, by omega⟩))
                (finProdFinEquiv (j, ⟨q.val, by omega⟩)) = 0 :=
            Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun m _ ↦ by
              have hCij : Λ (finProdFinEquiv (i', ⟨2 + m.val, by omega⟩))
                  (finProdFinEquiv (j, ⟨q.val, by omega⟩)) = blockC hs hd Λ i' j m q := rfl
              rw [hCij, hC0 i' j, Matrix.zero_apply, mul_zero]
          rw [hweak0, add_zero, Finset.sum_eq_single i] at hq
          · simpa [Matrix.vecMul, dotProduct, strongBlk, blockA_apply] using hq
          · intro i' _ hi'i
            exact Finset.sum_eq_zero fun p _ ↦ by
              have hAij : Λ (finProdFinEquiv (i', ⟨p.val, by omega⟩))
                  (finProdFinEquiv (j, ⟨q.val, by omega⟩)) = blockA hs Λ i' j p q := rfl
              rw [hAij, hcol_zero i' hi'i, Matrix.zero_apply, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rcases hA_unit i j hij with ⟨uA, huA⟩
        calc strongBlk x i = Matrix.vecMul (strongBlk x i) 1 := (Matrix.vecMul_one _).symm
          _ = Matrix.vecMul (strongBlk x i) (uA.val * (uA⁻¹).val) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = Matrix.vecMul (Matrix.vecMul (strongBlk x i) uA.val) (uA⁻¹).val :=
              (Matrix.vecMul_vecMul _ _ _).symm
          _ = 0 := by rw [huA, hvec0, Matrix.zero_vecMul]
      let w : Fin (b * d) → ZMod 2 := fun idx ↦
        x (finProdFinEquiv.symm idx).1 ⟨2 + (finProdFinEquiv.symm idx).2.val, by omega⟩
      have hw_mul : Matrix.vecMul w (assembleBlockMatrix (blockD hs hd Λ)) = 0 := by
        ext idx
        let j := (finProdFinEquiv.symm idx).1
        let k := (finProdFinEquiv.symm idx).2
        have hidx_eq : finProdFinEquiv (j, k) = idx := by
          dsimp only [j, k]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
        have hq := hv' j ⟨2 + k.val, by omega⟩
        rw [hvecMul_split] at hq
        have hstrong0 : ∑ i : Fin b, ∑ p : Fin 2, x i ⟨p.val, by omega⟩ *
            Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩))
              (finProdFinEquiv (j, ⟨2 + k.val, by omega⟩)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun p _ ↦ by
            have hxi : x i ⟨p.val, by omega⟩ = strongBlk x i p := rfl
            rw [hxi, hx_strong i, Pi.zero_apply, zero_mul]
        rw [hstrong0, zero_add] at hq
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        convert hq using 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have h_asm : assembleBlockMatrix (blockD hs hd Λ) (finProdFinEquiv (i, m)) idx =
            blockD hs hd Λ i j m k := by
          conv_lhs => rw [← hidx_eq]
          exact assembleBlockMatrix_apply (blockD hs hd Λ) i j m k
        rw [h_asm]
        simp only [w, Equiv.symm_apply_apply, blockD_apply]
      rcases hD_unit with ⟨uD, huD⟩
      have hw0 : w = 0 := by
        calc w = Matrix.vecMul w 1 := (Matrix.vecMul_one w).symm
          _ = Matrix.vecMul w (uD.val * (uD⁻¹).val) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = Matrix.vecMul (Matrix.vecMul w uD.val) (uD⁻¹).val :=
              (Matrix.vecMul_vecMul _ _ _).symm
          _ = 0 := by rw [huD, hw_mul, Matrix.zero_vecMul]
      have hx0 : x = 0 := funext fun i ↦ funext fun r ↦ by
        by_cases hr : r.val < 2
        · have hr_eq : (⟨(⟨r.val, hr⟩ : Fin 2).val, by omega⟩ : Fin s) = r := Fin.ext rfl
          rw [← hr_eq]
          exact congrFun (hx_strong i) ⟨r.val, hr⟩
        · have hr_eq : (⟨2 + (⟨r.val - 2, by omega⟩ : Fin d).val, by omega⟩ : Fin s) = r :=
            Fin.ext (by dsimp; omega)
          rw [← hr_eq]
          have hw_im := congrFun hw0 (finProdFinEquiv (i, ⟨r.val - 2, by omega⟩))
          simp only [w, Equiv.symm_apply_apply, Pi.zero_apply] at hw_im
          exact hw_im
      rw [← hxv, hx0, map_zero]
    rcases hΛ_unit with ⟨u, hu_val⟩
    have hu_fun : ∀ z : Fin b → Vec s, parallelRowLinearEquiv u z =
        fun r c ↦ Matrix.vecMul (blockVecEquiv b s z) Λ (finProdFinEquiv (r, c)) :=
      fun z ↦ funext fun r ↦ funext fun c ↦ by rw [parallelRowLinearEquiv_apply, hu_val]
    refine ⟨u, hu_val, (mem_altAutGroup_iff_altMul hT).mpr
      fun x y ↦ funext fun j ↦ funext fun q ↦ ?_⟩
    rw [parallelRowLinearEquiv_apply, hu_val, hu_fun x, hu_fun y]
    by_cases hq : q.val < 2
    · let q₂ : Fin 2 := ⟨q.val, hq⟩
      have hq_eq : (⟨q₂.val, by omega⟩ : Fin s) = q := Fin.ext rfl
      rw [← hq_eq, haltMul_lt, hvecMul_split]
      have h1 : ∑ i : Fin b, ∑ p : Fin 2, altMul hT x y i ⟨p.val, by omega⟩ *
          Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩))
            (finProdFinEquiv (j, ⟨q₂.val, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun p _ ↦ by
          rw [haltMul_lt, zero_mul]
      have h2 : ∑ i : Fin b, ∑ m : Fin d, altMul hT x y i ⟨2 + m.val, by omega⟩ *
          Λ (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
            (finProdFinEquiv (j, ⟨q₂.val, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ by
          have hCij : Λ (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
              (finProdFinEquiv (j, ⟨q₂.val, by omega⟩)) = blockC hs hd Λ i j m q₂ :=
            (blockC_apply hs hd Λ i j m q₂).symm
          rw [hCij, hC0 i j, Matrix.zero_apply, mul_zero]
      rw [h1, h2, add_zero]
    · let k : Fin d := ⟨q.val - 2, by omega⟩
      have hq_eq : (⟨2 + k.val, by omega⟩ : Fin s) = q := Fin.ext (by dsimp [k]; omega)
      rw [← hq_eq]
      rcases hA_col_ex j with ⟨i₀, hi₀_ne, hi₀_uniq⟩
      have hcol_zero : ∀ i : Fin b, i ≠ i₀ → blockA hs Λ i j = 0 := fun i hii₀ ↦ by
        by_contra hne; exact hii₀ (hi₀_uniq i hne)
      have hleft : Matrix.vecMul (blockVecEquiv b s (altMul hT x y)) Λ
          (finProdFinEquiv (j, ⟨2 + k.val, by omega⟩)) =
          det2 (strongBlk x i₀) (strongBlk y i₀) * bVec k := by
        rw [hvecMul_split]
        have h1 : ∑ i : Fin b, ∑ p : Fin 2, altMul hT x y i ⟨p.val, by omega⟩ *
            Λ (finProdFinEquiv (i, ⟨p.val, by omega⟩))
              (finProdFinEquiv (j, ⟨2 + k.val, by omega⟩)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun p _ ↦ by
            rw [haltMul_lt, zero_mul]
        rw [h1, zero_add, Finset.sum_eq_single i₀]
        · have hBD_i₀ : Matrix.vecMul bVec (blockD hs hd Λ i₀ j) = bVec :=
            (hBD i₀ j).2 (hA_unit i₀ j hi₀_ne)
          calc ∑ m : Fin d, altMul hT x y i₀ ⟨2 + m.val, by omega⟩ *
                  Λ (finProdFinEquiv (i₀, ⟨2 + m.val, by omega⟩))
                    (finProdFinEquiv (j, ⟨2 + k.val, by omega⟩))
              = ∑ m : Fin d, (det2 (strongBlk x i₀) (strongBlk y i₀) * bVec m) *
                  blockD hs hd Λ i₀ j m k :=
                Finset.sum_congr rfl fun m _ ↦ by rw [haltMul_tail, blockD_apply]
            _ = det2 (strongBlk x i₀) (strongBlk y i₀) *
                  Matrix.vecMul bVec (blockD hs hd Λ i₀ j) k := by
                simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
            _ = det2 (strongBlk x i₀) (strongBlk y i₀) * bVec k := by rw [hBD_i₀]
        · intro i _ hii₀
          have hBD_i : Matrix.vecMul bVec (blockD hs hd Λ i j) = 0 :=
            (hBD i j).1 (hcol_zero i hii₀)
          calc ∑ m : Fin d, altMul hT x y i ⟨2 + m.val, by omega⟩ *
                  Λ (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
                    (finProdFinEquiv (j, ⟨2 + k.val, by omega⟩))
              = det2 (strongBlk x i) (strongBlk y i) *
                  Matrix.vecMul bVec (blockD hs hd Λ i j) k := by
                simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [haltMul_tail, blockD_apply, mul_assoc]
            _ = 0 := by rw [hBD_i, Pi.zero_apply, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hstrong_u : ∀ z : Fin b → Vec s,
          strongBlk (fun r c ↦ Matrix.vecMul (blockVecEquiv b s z) Λ (finProdFinEquiv (r, c))) j =
            Matrix.vecMul (strongBlk z i₀) (blockA hs Λ i₀ j) := fun z ↦ funext fun p ↦ by
        dsimp [strongBlk]
        rw [hvecMul_split]
        have hweak0 : ∑ i : Fin b, ∑ m : Fin d, z i ⟨2 + m.val, by omega⟩ *
            Λ (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
              (finProdFinEquiv (j, ⟨p.val, by omega⟩)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ by
            have hCij : Λ (finProdFinEquiv (i, ⟨2 + m.val, by omega⟩))
                (finProdFinEquiv (j, ⟨p.val, by omega⟩)) = blockC hs hd Λ i j m p :=
              (blockC_apply hs hd Λ i j m p).symm
            rw [hCij, hC0 i j, Matrix.zero_apply, mul_zero]
        rw [hweak0, add_zero, Finset.sum_eq_single i₀]
        · simp only [Matrix.vecMul, dotProduct, blockA_apply]
        · intro i _ hii₀
          exact Finset.sum_eq_zero fun a _ ↦ by
            have hAij : Λ (finProdFinEquiv (i, ⟨a.val, by omega⟩))
                (finProdFinEquiv (j, ⟨p.val, by omega⟩)) = blockA hs Λ i j a p :=
              (blockA_apply hs Λ i j a p).symm
            rw [hAij, hcol_zero i hii₀, Matrix.zero_apply, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hright : altMul hT
          (fun r c ↦ Matrix.vecMul (blockVecEquiv b s x) Λ (finProdFinEquiv (r, c)))
          (fun r c ↦ Matrix.vecMul (blockVecEquiv b s y) Λ (finProdFinEquiv (r, c)))
          j ⟨2 + k.val, by omega⟩ =
          det2 (strongBlk x i₀) (strongBlk y i₀) * bVec k := by
        rw [haltMul_tail, hstrong_u x, hstrong_u y, det2_vecMul,
          det_eq_one_of_isUnit_zmod2 (hA_unit i₀ j hi₀_ne), one_mul]
      rw [hleft, hright]

end MultiBlockAut

end Papers.arxiv_2403_20059
