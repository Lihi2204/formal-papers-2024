module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.LISCombinatorics
public import CslibFrontier.Algorithms.Lean.EditDistance.LCS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Diagonal Permutation Multiplication and Hunt–Szymanski LCS Reduction

This module proves the block-diagonal distributivity of `permBoxdot` and the Hunt–Szymanski
semi-local and global LCS-to-LIS reduction used in Section 4 (`main.tex:238-255, 676-681`) of
Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications
to LIS* (`arXiv:2404.13486`).

## Main definitions

- `blockDiag2`, `blockDiagPermList`
- `matchRow`, `huntSzymanskiSeq`, `matchPrefixCount`

## Main results

- `distMatrix_blockDiag2`, `permBoxdot_blockDiag2`, `blockDiagPermList_apply_block`,
  `permBoxdot_blockDiagPermList`
- `matchRow_spec`, `huntSzymanskiSeq_length_le`, `huntSzymanskiSeq_subseg`
- `semilocal_lcs_eq_lis`, `lcs_eq_lis`
-/

public section

namespace Papers.arxiv_2404_13486

open scoped List

/-! ### Part 1: Block-Diagonal Permutation Multiplication -/

section BlockDiagPerm

/-- Block-diagonal direct sum of two permutations `σ₁ : Equiv.Perm (Fin n₁)` and
`σ₂ : Equiv.Perm (Fin n₂)` acting on `Fin (n₁ + n₂)`. -/
def blockDiag2 {n₁ n₂ : ℕ} (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    Equiv.Perm (Fin (n₁ + n₂)) where
  toFun x :=
    if h : x.val < n₁ then Fin.castAdd n₂ (σ₁ ⟨x.val, h⟩)
    else Fin.natAdd n₁ (σ₂ ⟨x.val - n₁, by omega⟩)
  invFun x :=
    if h : x.val < n₁ then Fin.castAdd n₂ (σ₁.symm ⟨x.val, h⟩)
    else Fin.natAdd n₁ (σ₂.symm ⟨x.val - n₁, by omega⟩)
  left_inv x := by
    by_cases h : x.val < n₁
    · simp [h]
    · simp only [h, ↓reduceDIte, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right n₁ _),
        Nat.add_sub_cancel_left]
      ext; simp; omega
  right_inv x := by
    by_cases h : x.val < n₁
    · simp [h]
    · simp only [h, ↓reduceDIte, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right n₁ _),
        Nat.add_sub_cancel_left]
      ext; simp; omega

/-- Pointwise value formula for `blockDiag2 σ₁ σ₂`. -/
theorem blockDiag2_apply_val {n₁ n₂ : ℕ} (σ₁ : Equiv.Perm (Fin n₁))
    (σ₂ : Equiv.Perm (Fin n₂)) (x : Fin (n₁ + n₂)) :
    (blockDiag2 σ₁ σ₂ x).val =
      if h : x.val < n₁ then (σ₁ ⟨x.val, h⟩).val
      else n₁ + (σ₂ ⟨x.val - n₁, by have := x.isLt; omega⟩).val := by
  change (if h : x.val < n₁ then Fin.castAdd n₂ (σ₁ ⟨x.val, h⟩)
    else Fin.natAdd n₁ (σ₂ ⟨x.val - n₁, by omega⟩)).val = _
  split_ifs <;> rfl

/-- The identity permutation is idempotent under `permBoxdot`. -/
theorem permBoxdot_refl (r : ℕ) :
    permBoxdot (Equiv.refl (Fin r)) (Equiv.refl (Fin r)) = Equiv.refl (Fin r) := by
  let e : Equiv.Perm (Fin r) := Equiv.refl (Fin r)
  have hdist : ∀ i j : Fin (r + 1), distMatrix (e.permMatrix ℕ) i j = j.val - i.val := by
    intro i j
    simp only [distMatrix_eq_sum, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, e, Equiv.refl_apply, Option.mem_def, Option.some.injEq]
    have hrow : ∀ x : Fin r,
        (∑ c : Fin r,
          if i.val ≤ x.val ∧ c.val < j.val then (if x = c then 1 else 0) else 0) =
        if i.val ≤ x.val ∧ x.val < j.val then 1 else 0 := fun x ↦ by
      by_cases hx : i.val ≤ x.val ∧ x.val < j.val
      · simp only [hx]
        rw [Finset.sum_eq_single x]
        · simp [hx]
        · intro c _ hcx; split_ifs with h1 h2
          · exact False.elim (hcx h2.symm)
          · rfl
          · rfl
        · intro h; exact False.elim (h (Finset.mem_univ x))
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hxc : x = c
        · subst hxc; simp [hx]
        · simp [hxc]
    simp_rw [hrow, Finset.sum_boole, Nat.cast_id]
    have hbij : (Finset.univ.filter fun x : Fin r ↦ i.val ≤ x.val ∧ x.val < j.val).card =
        (Finset.Ico i.val j.val).card :=
      Finset.card_bij (fun x _ ↦ x.val)
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_Ico.mpr hx)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun v hv ↦ by
          have hv' := Finset.mem_Ico.mp hv
          exact ⟨⟨v, by have := j.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hdeq : distMatrix ((permBoxdot e e).permMatrix ℕ) = distMatrix (e.permMatrix ℕ) := by
    funext i k
    rw [distMatrix_permBoxdot, hdist]
    apply le_antisymm
    · have hle := minPlusProd_le (distMatrix (e.permMatrix ℕ)) (distMatrix (e.permMatrix ℕ)) i i k
      rw [hdist, hdist] at hle; omega
    · rcases exists_eq_minPlusProd (distMatrix (e.permMatrix ℕ)) (distMatrix (e.permMatrix ℕ))
        i k with ⟨j, hj⟩
      rw [hj, hdist, hdist]; omega
  have hmat := distMatrix_injective hdeq
  ext x
  have hx := congrFun (congrFun hmat x) (e x)
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, ↓reduceIte] at hx
  by_contra hne
  have hne' : permBoxdot e e x ≠ e x := fun h ↦ hne (congrArg Fin.val h)
  simp [hne'] at hx

private lemma distMatrix_perm_row_bound {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    n - i.val ≤ distMatrix (σ.permMatrix ℕ) i j + (n - j.val) := by
  have hlast : distMatrix (σ.permMatrix ℕ) i (Fin.last n) = n - i.val :=
    distMatrix_last_col_of_row_sum_eq_one (fun r ↦ by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]) i
  rw [← hlast]
  have hstep : ∀ d : ℕ, ∀ hd : j.val + d ≤ n,
      distMatrix (σ.permMatrix ℕ) i ⟨j.val + d, by omega⟩ ≤
        distMatrix (σ.permMatrix ℕ) i j + d := by
    intro d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have h1 := distMatrix_col_step_le_one (isPermMatrix_permMatrix σ).isSubPermMatrix i
        ⟨j.val + d, by omega⟩
      have h2 := ih (by omega)
      have hsucc : (⟨j.val + d, by omega⟩ : Fin n).succ = ⟨j.val + (d + 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hsucc] at h1
      change distMatrix (σ.permMatrix ℕ) i ⟨j.val + (d + 1), _⟩ ≤
        distMatrix (σ.permMatrix ℕ) i ⟨j.val + d, _⟩ + 1 at h1
      omega
  have h := hstep (n - j.val) (by have := j.isLt; omega)
  have hlast_eq : (⟨j.val + (n - j.val), by have := j.isLt; omega⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (by simp; have := j.isLt; omega)
  rw [hlast_eq] at h; exact h

private lemma distMatrix_perm_col_bound {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    j.val ≤ i.val + distMatrix (σ.permMatrix ℕ) i j := by
  have hzero : distMatrix (σ.permMatrix ℕ) 0 j = j.val :=
    distMatrix_zero_row_of_col_sum_eq_one (fun c ↦ by
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      have h1 : ∀ r : Fin n, (if σ r = c then (1 : ℕ) else 0) = if r = σ.symm c then 1 else 0 :=
        fun r ↦ by simp [Equiv.eq_symm_apply]
      simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ (σ.symm c)]; simp) j
  rw [← hzero]
  have hstep : ∀ d : ℕ, ∀ hd : d ≤ i.val,
      distMatrix (σ.permMatrix ℕ) ⟨i.val - d, by have := i.isLt; omega⟩ j ≤
        d + distMatrix (σ.permMatrix ℕ) i j := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := distMatrix_row_step_le_one (isPermMatrix_permMatrix σ).isSubPermMatrix
        ⟨i.val - (d + 1), by have := i.isLt; omega⟩ j
      have h2 := ih (by omega)
      have hsucc : (⟨i.val - (d + 1), by have := i.isLt; omega⟩ : Fin n).succ =
          ⟨i.val - d, by have := i.isLt; omega⟩ := Fin.ext (by simp; omega)
      rw [hsucc] at h1
      change distMatrix (σ.permMatrix ℕ) ⟨i.val - (d + 1), _⟩ j ≤ _ at h1
      omega
  have h := hstep i.val le_rfl
  have h0eq : (⟨i.val - i.val, by have := i.isLt; omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
  rw [h0eq] at h; exact h

/-- Exact distribution matrix of `blockDiag2 σ₁ σ₂`: splits additively across the two blocks. -/
theorem distMatrix_blockDiag2 {n₁ n₂ : ℕ}
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (i j : Fin (n₁ + n₂ + 1)) :
    distMatrix ((blockDiag2 σ₁ σ₂).permMatrix ℕ) i j =
      distMatrix (σ₁.permMatrix ℕ)
        ⟨min i.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩
        ⟨min j.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩ +
      distMatrix (σ₂.permMatrix ℕ)
        ⟨i.val - n₁, by have := i.isLt; omega⟩
        ⟨j.val - n₁, by have := j.isLt; omega⟩ := by
  simp only [distMatrix_eq_sum, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.sum_univ_add]
    have hzero : (∑ c : Fin n₂,
        if i.val ≤ (Fin.castAdd n₂ r).val ∧ (Fin.natAdd n₁ c).val < j.val then
          (if blockDiag2 σ₁ σ₂ (Fin.castAdd n₂ r) = Fin.natAdd n₁ c then 1 else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : blockDiag2 σ₁ σ₂ (Fin.castAdd n₂ r) ≠ Fin.natAdd n₁ c := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [blockDiag2, Equiv.coe_fn_mk, Fin.val_castAdd, r.isLt, ↓reduceDIte,
          Fin.val_natAdd] at hv
        have := (σ₁ r).isLt; omega
      simp [hne]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [blockDiag2, Equiv.coe_fn_mk, Fin.val_castAdd, r.isLt, ↓reduceDIte]
    have h1 : i.val ≤ r.val ↔ min i.val n₁ ≤ r.val := by have := r.isLt; omega
    have h2 : c.val < j.val ↔ c.val < min j.val n₁ := by have := c.isLt; omega
    have h3 : Fin.castAdd n₂ (σ₁ r) = Fin.castAdd n₂ c ↔ σ₁ r = c := by
      simp [Fin.ext_iff]
    simp only [h1, h2, h3]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.sum_univ_add]
    have hzero : (∑ c : Fin n₁,
        if i.val ≤ (Fin.natAdd n₁ r).val ∧ (Fin.castAdd n₂ c).val < j.val then
          (if blockDiag2 σ₁ σ₂ (Fin.natAdd n₁ r) = Fin.castAdd n₂ c then 1 else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : blockDiag2 σ₁ σ₂ (Fin.natAdd n₁ r) ≠ Fin.castAdd n₂ c := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [blockDiag2, Equiv.coe_fn_mk, Fin.val_natAdd, Fin.val_castAdd,
          not_lt.mpr (Nat.le_add_right n₁ _), ↓reduceDIte] at hv
        have := c.isLt; omega
      simp [hne]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [blockDiag2, Equiv.coe_fn_mk, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right n₁ _),
      ↓reduceDIte, Nat.add_sub_cancel_left]
    have h1 : i.val ≤ n₁ + r.val ↔ i.val - n₁ ≤ r.val := by omega
    have h2 : n₁ + c.val < j.val ↔ c.val < j.val - n₁ := by omega
    have h3 : Fin.natAdd n₁ (σ₂ r) = Fin.natAdd n₁ c ↔ σ₂ r = c := by
      simp [Fin.ext_iff]
    simp only [h1, h2, h3]

/-- **Block-diagonal distributivity of `permBoxdot`**:
`permBoxdot (blockDiag2 σA₁ σA₂) (blockDiag2 σB₁ σB₂)` equals
`blockDiag2 (permBoxdot σA₁ σB₁) (permBoxdot σA₂ σB₂)`. -/
theorem permBoxdot_blockDiag2 {n₁ n₂ : ℕ}
    (σA₁ σB₁ : Equiv.Perm (Fin n₁)) (σA₂ σB₂ : Equiv.Perm (Fin n₂)) :
    permBoxdot (blockDiag2 σA₁ σA₂) (blockDiag2 σB₁ σB₂) =
      blockDiag2 (permBoxdot σA₁ σB₁) (permBoxdot σA₂ σB₂) := by
  have hdist : distMatrix ((permBoxdot (blockDiag2 σA₁ σA₂) (blockDiag2 σB₁ σB₂)).permMatrix ℕ) =
      distMatrix ((blockDiag2 (permBoxdot σA₁ σB₁) (permBoxdot σA₂ σB₂)).permMatrix ℕ) := by
    funext i k
    rw [distMatrix_permBoxdot, distMatrix_blockDiag2, distMatrix_permBoxdot, distMatrix_permBoxdot]
    set i₁ : Fin (n₁ + 1) := ⟨min i.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩
    set k₁ : Fin (n₁ + 1) := ⟨min k.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩
    set i₂ : Fin (n₂ + 1) := ⟨i.val - n₁, by have := i.isLt; omega⟩
    set k₂ : Fin (n₂ + 1) := ⟨k.val - n₁, by have := k.isLt; omega⟩
    have hA1_last : ∀ p : Fin (n₁ + 1),
        distMatrix (σA₁.permMatrix ℕ) p (Fin.last n₁) = n₁ - p.val := fun p ↦
      distMatrix_last_col_of_row_sum_eq_one (fun r ↦ by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]) p
    have hB2_zero : ∀ q : Fin (n₂ + 1),
        distMatrix (σB₂.permMatrix ℕ) 0 q = q.val := fun q ↦
      distMatrix_zero_row_of_col_sum_eq_one (fun c ↦ by
        simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq]
        have h1 : ∀ r : Fin n₂,
            (if σB₂ r = c then (1 : ℕ) else 0) = if r = σB₂.symm c then 1 else 0 :=
          fun r ↦ by simp [Equiv.eq_symm_apply]
        simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ (σB₂.symm c)]; simp) q
    have hA2_zero : ∀ q : Fin (n₂ + 1),
        distMatrix (σA₂.permMatrix ℕ) 0 q = q.val := fun q ↦
      distMatrix_zero_row_of_col_sum_eq_one (fun c ↦ by
        simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq]
        have h1 : ∀ r : Fin n₂,
            (if σA₂ r = c then (1 : ℕ) else 0) = if r = σA₂.symm c then 1 else 0 :=
          fun r ↦ by simp [Equiv.eq_symm_apply]
        simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ (σA₂.symm c)]; simp) q
    have hB1_last : ∀ p : Fin (n₁ + 1),
        distMatrix (σB₁.permMatrix ℕ) p (Fin.last n₁) = n₁ - p.val := fun p ↦
      distMatrix_last_col_of_row_sum_eq_one (fun r ↦ by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]) p
    apply le_antisymm
    · -- Upper bound by picking witness `j` in the relevant quadrant
      by_cases hi : i.val ≤ n₁
      · by_cases hk : k.val ≤ n₁
        · rcases exists_eq_minPlusProd (distMatrix (σA₁.permMatrix ℕ))
            (distMatrix (σB₁.permMatrix ℕ)) i₁ k₁ with ⟨j₁, hj₁⟩
          let j : Fin (n₁ + n₂ + 1) := ⟨j₁.val, by have := j₁.isLt; omega⟩
          have hle := minPlusProd_le (distMatrix ((blockDiag2 σA₁ σA₂).permMatrix ℕ))
            (distMatrix ((blockDiag2 σB₁ σB₂).permMatrix ℕ)) i j k
          rw [distMatrix_blockDiag2, distMatrix_blockDiag2] at hle
          have hj1 : (⟨min j.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n₁ + 1)) = j₁ :=
            Fin.ext (by simp [j, Nat.le_of_lt_succ j₁.isLt])
          have hj2 : (⟨j.val - n₁, by have := j.isLt; omega⟩ : Fin (n₂ + 1)) = 0 :=
            Fin.ext (by simp [j]; have := j₁.isLt; omega)
          have hk2 : k₂ = 0 := Fin.ext (by simp [k₂]; omega)
          change _ ≤ distMatrix (σA₁.permMatrix ℕ) i₁ _ + distMatrix (σA₂.permMatrix ℕ) i₂ _ +
            (distMatrix (σB₁.permMatrix ℕ) _ k₁ + distMatrix (σB₂.permMatrix ℕ) _ k₂) at hle
          rw [hj1, hj2, distMatrix_zero_col, hk2, distMatrix_zero_col] at hle
          rw [hj₁, hk2]
          have h0 : minPlusProd (distMatrix (σA₂.permMatrix ℕ)) (distMatrix (σB₂.permMatrix ℕ))
              i₂ 0 = 0 := by
            have := minPlusProd_le (distMatrix (σA₂.permMatrix ℕ)) (distMatrix (σB₂.permMatrix ℕ))
              i₂ 0 0
            simp only [distMatrix_zero_col, Nat.add_zero] at this; exact Nat.eq_zero_of_le_zero this
          omega
        · -- `i ≤ n₁, k > n₁`: witness `j = n₁`
          let j : Fin (n₁ + n₂ + 1) := ⟨n₁, by omega⟩
          have hle := minPlusProd_le (distMatrix ((blockDiag2 σA₁ σA₂).permMatrix ℕ))
            (distMatrix ((blockDiag2 σB₁ σB₂).permMatrix ℕ)) i j k
          rw [distMatrix_blockDiag2, distMatrix_blockDiag2] at hle
          have hj1 : (⟨min j.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n₁ + 1)) =
              Fin.last n₁ := Fin.ext (by simp [j])
          have hj2 : (⟨j.val - n₁, by have := j.isLt; omega⟩ : Fin (n₂ + 1)) = 0 :=
            Fin.ext (by simp [j])
          have hk1 : k₁ = Fin.last n₁ := Fin.ext (by simp [k₁]; omega)
          have hi2 : i₂ = 0 := Fin.ext (by simp [i₂]; omega)
          change _ ≤ distMatrix (σA₁.permMatrix ℕ) i₁ _ + distMatrix (σA₂.permMatrix ℕ) i₂ _ +
            (distMatrix (σB₁.permMatrix ℕ) _ k₁ + distMatrix (σB₂.permMatrix ℕ) _ k₂) at hle
          rw [hj1, hj2, distMatrix_zero_col, distMatrix_last_row, hA1_last, hB2_zero] at hle
          have h1 : n₁ - i₁.val ≤ minPlusProd (distMatrix (σA₁.permMatrix ℕ))
              (distMatrix (σB₁.permMatrix ℕ)) i₁ k₁ := by
            rcases exists_eq_minPlusProd (distMatrix (σA₁.permMatrix ℕ))
              (distMatrix (σB₁.permMatrix ℕ)) i₁ k₁ with ⟨t, ht⟩
            rw [ht, hk1, hB1_last]; exact distMatrix_perm_row_bound σA₁ i₁ t
          have h2 : k₂.val ≤ minPlusProd (distMatrix (σA₂.permMatrix ℕ))
              (distMatrix (σB₂.permMatrix ℕ)) i₂ k₂ := by
            rcases exists_eq_minPlusProd (distMatrix (σA₂.permMatrix ℕ))
              (distMatrix (σB₂.permMatrix ℕ)) i₂ k₂ with ⟨t, ht⟩
            rw [ht, hi2, hA2_zero]; exact distMatrix_perm_col_bound σB₂ t k₂
          omega
      · by_cases hk : k.val ≤ n₁
        · -- `i > n₁, k ≤ n₁`: witness `j = n₁` gives `0`
          let j : Fin (n₁ + n₂ + 1) := ⟨n₁, by omega⟩
          have hle := minPlusProd_le (distMatrix ((blockDiag2 σA₁ σA₂).permMatrix ℕ))
            (distMatrix ((blockDiag2 σB₁ σB₂).permMatrix ℕ)) i j k
          rw [distMatrix_blockDiag2, distMatrix_blockDiag2] at hle
          have hi1 : i₁ = Fin.last n₁ := Fin.ext (by simp [i₁]; omega)
          have hj1 : (⟨min j.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n₁ + 1)) =
              Fin.last n₁ := Fin.ext (by simp [j])
          have hj2 : (⟨j.val - n₁, by have := j.isLt; omega⟩ : Fin (n₂ + 1)) = 0 :=
            Fin.ext (by simp [j])
          have hk2 : k₂ = 0 := Fin.ext (by simp [k₂]; omega)
          change _ ≤ distMatrix (σA₁.permMatrix ℕ) i₁ _ + distMatrix (σA₂.permMatrix ℕ) i₂ _ +
            (distMatrix (σB₁.permMatrix ℕ) _ k₁ + distMatrix (σB₂.permMatrix ℕ) _ k₂) at hle
          rw [hi1, hj1, hj2, hk2, distMatrix_last_row, distMatrix_last_row, distMatrix_zero_col,
            distMatrix_zero_col] at hle
          omega
        · -- `i > n₁, k > n₁`
          rcases exists_eq_minPlusProd (distMatrix (σA₂.permMatrix ℕ))
            (distMatrix (σB₂.permMatrix ℕ)) i₂ k₂ with ⟨j₂, hj₂⟩
          let j : Fin (n₁ + n₂ + 1) := ⟨n₁ + j₂.val, by have := j₂.isLt; omega⟩
          have hle := minPlusProd_le (distMatrix ((blockDiag2 σA₁ σA₂).permMatrix ℕ))
            (distMatrix ((blockDiag2 σB₁ σB₂).permMatrix ℕ)) i j k
          rw [distMatrix_blockDiag2, distMatrix_blockDiag2] at hle
          have hi1 : i₁ = Fin.last n₁ := Fin.ext (by simp [i₁]; omega)
          have hj1 : (⟨min j.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n₁ + 1)) =
              Fin.last n₁ := Fin.ext (by simp [j])
          have hj2' : (⟨j.val - n₁, by have := j.isLt; omega⟩ : Fin (n₂ + 1)) = j₂ :=
            Fin.ext (by simp [j])
          change _ ≤ distMatrix (σA₁.permMatrix ℕ) i₁ _ + distMatrix (σA₂.permMatrix ℕ) i₂ _ +
            (distMatrix (σB₁.permMatrix ℕ) _ k₁ + distMatrix (σB₂.permMatrix ℕ) _ k₂) at hle
          rw [hi1, hj1, hj2', distMatrix_last_row, distMatrix_last_row] at hle
          omega
    · -- Lower bound: split on `j ≤ n₁` vs `j ≥ n₁`
      rcases exists_eq_minPlusProd (distMatrix ((blockDiag2 σA₁ σA₂).permMatrix ℕ))
        (distMatrix ((blockDiag2 σB₁ σB₂).permMatrix ℕ)) i k with ⟨j, hj⟩
      rw [hj, distMatrix_blockDiag2, distMatrix_blockDiag2]
      set j₁ : Fin (n₁ + 1) := ⟨min j.val n₁, Nat.lt_succ_of_le (min_le_right _ _)⟩
      set j₂ : Fin (n₂ + 1) := ⟨j.val - n₁, by have := j.isLt; omega⟩
      change _ ≤ distMatrix (σA₁.permMatrix ℕ) i₁ j₁ + distMatrix (σA₂.permMatrix ℕ) i₂ j₂ +
        (distMatrix (σB₁.permMatrix ℕ) j₁ k₁ + distMatrix (σB₂.permMatrix ℕ) j₂ k₂)
      have h1 := minPlusProd_le (distMatrix (σA₁.permMatrix ℕ)) (distMatrix (σB₁.permMatrix ℕ))
        i₁ j₁ k₁
      have h2 := minPlusProd_le (distMatrix (σA₂.permMatrix ℕ)) (distMatrix (σB₂.permMatrix ℕ))
        i₂ j₂ k₂
      omega
  have hmat := distMatrix_injective hdist
  ext x
  have hx := congrFun (congrFun hmat x) (blockDiag2 (permBoxdot σA₁ σB₁) (permBoxdot σA₂ σB₂) x)
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, ↓reduceIte] at hx
  by_contra hne
  have hne' : permBoxdot (blockDiag2 σA₁ σA₂) (blockDiag2 σB₁ σB₂) x ≠
      blockDiag2 (permBoxdot σA₁ σB₁) (permBoxdot σA₂ σB₂) x := fun h ↦ hne (congrArg Fin.val h)
  simp [hne'] at hx

/-- Recursive block-diagonal packing of a list of permutations of arbitrary sizes into one
permutation on `Fin (blocks.map Sigma.fst).sum`. -/
def blockDiagPermList :
    (blocks : List (Σ n : ℕ, Equiv.Perm (Fin n))) → Equiv.Perm (Fin (blocks.map Sigma.fst).sum)
  | [] => 1
  | ⟨_, σ⟩ :: rest => blockDiag2 σ (blockDiagPermList rest)

/-- Action of `blockDiagPermList` on an entry inside block `t` at local index `r`. -/
theorem blockDiagPermList_apply_block (blocks : List (Σ n : ℕ, Equiv.Perm (Fin n)))
    (t : Fin blocks.length) (r : Fin blocks[t.val].1) :
    let off := ((blocks.take t.val).map Sigma.fst).sum
    have hoff : off + blocks[t.val].1 ≤ (blocks.map Sigma.fst).sum := by
      have hsp := List.take_append_drop t.val blocks
      have hdrop : blocks.drop t.val = blocks[t.val] :: blocks.drop (t.val + 1) :=
        List.drop_eq_getElem_cons t.isLt
      have hsum : (blocks.map Sigma.fst).sum =
          ((blocks.take t.val).map Sigma.fst).sum + blocks[t.val].1 +
            ((blocks.drop (t.val + 1)).map Sigma.fst).sum := by
        conv_lhs => rw [← hsp, hdrop]
        rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Nat.add_assoc]
      omega
    (blockDiagPermList blocks ⟨off + r.val, by have := r.isLt; omega⟩).val =
      off + (blocks[t.val].2 r).val := by
  induction blocks with
  | nil => exact Fin.elim0 t
  | cons hd tl ih =>
    rcases hd with ⟨n₀, σ₀⟩
    rcases t with ⟨tv, ht⟩
    cases tv with
    | zero =>
      intro off hoff
      have hr0 : r.val < n₀ := r.isLt
      have hoff0 : off = 0 := by simp [off]
      have hbd : (blockDiagPermList (⟨n₀, σ₀⟩ :: tl)
          ⟨off + r.val, by have := r.isLt; omega⟩).val =
          (σ₀ ⟨off + r.val, by omega⟩).val := by
        change (blockDiag2 σ₀ (blockDiagPermList tl) ⟨off + r.val, _⟩).val = _
        rw [blockDiag2_apply_val]; simp [hoff0, hr0]
      have harg : (⟨off + r.val, by omega⟩ : Fin n₀) = r := Fin.ext (by simp [hoff0])
      rw [hbd, harg, hoff0, Nat.zero_add]; rfl
    | succ t' =>
      intro off hoff
      let tTail : Fin tl.length := ⟨t', Nat.lt_of_succ_lt_succ ht⟩
      have hoff_eq : off = n₀ + ((tl.take tTail.val).map Sigma.fst).sum := by simp [off, tTail]
      have hgt : ¬ off + r.val < n₀ := by omega
      have hsub : off + r.val - n₀ = ((tl.take tTail.val).map Sigma.fst).sum + r.val := by omega
      have hlt_tl : ((tl.take tTail.val).map Sigma.fst).sum + r.val < (tl.map Sigma.fst).sum := by
        have hr_lt : r.val < tl[tTail.val].1 := r.isLt
        have hoff' : off + tl[tTail.val].1 ≤ n₀ + (tl.map Sigma.fst).sum := by
          simpa only [List.map_cons, List.sum_cons, List.getElem_cons_succ] using hoff
        omega
      have hbd : (blockDiagPermList (⟨n₀, σ₀⟩ :: tl)
          ⟨off + r.val, by have := r.isLt; omega⟩).val =
          n₀ + (blockDiagPermList tl ⟨off + r.val - n₀, by omega⟩).val := by
        change (blockDiag2 σ₀ (blockDiagPermList tl) ⟨off + r.val, _⟩).val = _
        rw [blockDiag2_apply_val]; simp [hgt]
      rw [hbd]
      have hcast : (⟨off + r.val - n₀, by omega⟩ : Fin (tl.map Sigma.fst).sum) =
          ⟨((tl.take tTail.val).map Sigma.fst).sum + r.val, hlt_tl⟩ := Fin.ext hsub
      rw [hcast]
      have hih := ih tTail r
      dsimp only at hih
      rw [hih, hoff_eq, Nat.add_assoc]
      rfl

/-- **Multi-block distributivity of `permBoxdot`**: multiplying two block-diagonal permutations
with matching block sizes multiplies each pair of corresponding blocks independently. -/
theorem permBoxdot_blockDiagPermList (sizes : List ℕ)
    (blocksA blocksB : List (Σ n : ℕ, Equiv.Perm (Fin n)))
    (hA : blocksA.map Sigma.fst = sizes) (hB : blocksB.map Sigma.fst = sizes) :
    let blocksC : List (Σ n : ℕ, Equiv.Perm (Fin n)) :=
      (blocksA.zip blocksB).map fun p ↦
        if heq : p.1.1 = p.2.1 then ⟨p.1.1, permBoxdot p.1.2 (heq ▸ p.2.2)⟩
        else p.1
    have hsumA : (blocksA.map Sigma.fst).sum = sizes.sum := congrArg List.sum hA
    have hsumB : (blocksB.map Sigma.fst).sum = sizes.sum := congrArg List.sum hB
    have hsumC : (blocksC.map Sigma.fst).sum = sizes.sum := by
      have hmapC : blocksC.map Sigma.fst = blocksA.map Sigma.fst := by
        dsimp only [blocksC]; rw [List.map_map]
        have hlen : blocksA.length = blocksB.length := by
          have := congrArg List.length (hA.trans hB.symm); simpa using this
        refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
        simp only [List.getElem_map, List.getElem_zip, Function.comp_apply]
        split_ifs <;> rfl
      rw [hmapC, hsumA]
    ∀ i : Fin sizes.sum,
      (permBoxdot (Equiv.permCongr (finCongr hsumA) (blockDiagPermList blocksA))
        (Equiv.permCongr (finCongr hsumB) (blockDiagPermList blocksB)) i).val =
      (blockDiagPermList blocksC ⟨i.val, hsumC.symm ▸ i.isLt⟩).val := by
  induction sizes generalizing blocksA blocksB with
  | nil =>
    cases blocksA <;> cases blocksB <;> simp at hA hB
    intro _ _ _ _ i; exact Fin.elim0 i
  | cons n₀ rest ih =>
    cases blocksA with
    | nil => simp at hA
    | cons a tlA =>
      cases blocksB with
      | nil => simp at hB
      | cons b tlB =>
        rcases a with ⟨na, σa⟩; rcases b with ⟨nb, σb⟩
        simp only [List.map_cons, List.cons.injEq] at hA hB
        rcases hA with ⟨rfl, htlA⟩; rcases hB with ⟨rfl, htlB⟩
        intro blocksC hsumA hsumB hsumC i
        have hsum_tlA : (tlA.map Sigma.fst).sum = rest.sum := congrArg List.sum htlA
        have hsum_tlB : (tlB.map Sigma.fst).sum = rest.sum := congrArg List.sum htlB
        have hpb_congr : ∀ {N M : ℕ} (hEq : N = M) (σ τ : Equiv.Perm (Fin N)) (x : Fin M),
            (permBoxdot (Equiv.permCongr (finCongr hEq) σ)
              (Equiv.permCongr (finCongr hEq) τ) x).val =
            (permBoxdot σ τ ⟨x.val, hEq ▸ x.isLt⟩).val := by
          intro N M hEq σ τ x; subst hEq; rfl
        -- Align `blockDiagPermList tlA` and `blockDiagPermList tlB` on `Fin rest.sum`
        have htl_eq : ∀ j : Fin rest.sum,
            (permBoxdot (Equiv.permCongr (finCongr hsum_tlA) (blockDiagPermList tlA))
              (Equiv.permCongr (finCongr hsum_tlB) (blockDiagPermList tlB)) j).val =
            (blockDiagPermList ((tlA.zip tlB).map fun p ↦
              if heq : p.1.1 = p.2.1 then ⟨p.1.1, permBoxdot p.1.2 (heq ▸ p.2.2)⟩
              else p.1) ⟨j.val, by
                have hlen : tlA.length = tlB.length := by
                  have := congrArg List.length (htlA.trans htlB.symm); simpa using this
                have hmc : (((tlA.zip tlB).map fun p ↦
                    if heq : p.1.1 = p.2.1 then ⟨p.1.1, permBoxdot p.1.2 (heq ▸ p.2.2)⟩
                    else p.1).map Sigma.fst) = tlA.map Sigma.fst := by
                  rw [List.map_map]
                  refine List.ext_getElem (by simp [hlen]) fun idx hidx _ ↦ ?_
                  simp only [List.getElem_map, List.getElem_zip, Function.comp_apply]
                  split_ifs <;> rfl
                rw [hmc, hsum_tlA]; exact j.isLt⟩).val := ih tlA tlB htlA htlB
        -- Show `permBoxdot` of congruent block-diagonal lists equals `blockDiagPermList blocksC`
        have hsum_AB : (tlA.map Sigma.fst).sum = (tlB.map Sigma.fst).sum :=
          hsum_tlA.trans hsum_tlB.symm
        have hblocksC : blocksC = ⟨nb, permBoxdot σa σb⟩ ::
            ((tlA.zip tlB).map fun p ↦
              if heq : p.1.1 = p.2.1 then ⟨p.1.1, permBoxdot p.1.2 (heq ▸ p.2.2)⟩
              else p.1) := by
          simp [blocksC]
        have hsumA' : nb + (tlA.map Sigma.fst).sum = (nb :: rest).sum := by
          simpa only [List.map_cons, List.sum_cons] using hsumA
        have hconvA :
            Equiv.permCongr (finCongr hsumA) (blockDiagPermList (⟨nb, σa⟩ :: tlA)) =
            Equiv.permCongr (finCongr hsumA') (blockDiag2 σa (blockDiagPermList tlA)) := by
          ext x
          simp only [Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast]
          change (blockDiag2 σa (blockDiagPermList tlA) ⟨x.val, _⟩).val =
            (blockDiag2 σa (blockDiagPermList tlA) ⟨x.val, _⟩).val
          rfl
        have hconvB :
            Equiv.permCongr (finCongr hsumB) (blockDiagPermList (⟨nb, σb⟩ :: tlB)) =
            Equiv.permCongr (finCongr hsumA')
              (blockDiag2 σb
                (Equiv.permCongr (finCongr hsum_AB.symm) (blockDiagPermList tlB))) := by
          ext x
          simp only [Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast]
          change (blockDiag2 σb (blockDiagPermList tlB) ⟨x.val, _⟩).val =
            (blockDiag2 σb (Equiv.permCongr (finCongr hsum_AB.symm) (blockDiagPermList tlB))
              ⟨x.val, _⟩).val
          rw [blockDiag2_apply_val, blockDiag2_apply_val]
          by_cases hx : x.val < nb
          · simp [hx]
          · simp [hx]
        rw [hconvA, hconvB, hpb_congr hsumA', permBoxdot_blockDiag2, blockDiag2_apply_val]
        by_cases hi : i.val < nb
        · simp only [hi, ↓reduceDIte]
          have hC_apply : (blockDiagPermList blocksC ⟨i.val, hsumC.symm ▸ i.isLt⟩).val =
              (permBoxdot σa σb ⟨i.val, hi⟩).val := by
            have hstep : ∀ (B l : List (Σ n, Equiv.Perm (Fin n)))
                (hE : B = ⟨nb, permBoxdot σa σb⟩ :: l)
                (hlt : i.val < (B.map Sigma.fst).sum),
                (blockDiagPermList B ⟨i.val, hlt⟩).val =
                  (permBoxdot σa σb ⟨i.val, hi⟩).val := by
              intro B l hE hlt; subst hE
              change (blockDiag2 (permBoxdot σa σb) (blockDiagPermList l) ⟨i.val, _⟩).val = _
              rw [blockDiag2_apply_val]; simp [hi]
            exact hstep blocksC _ hblocksC _
          exact hC_apply.symm
        · simp only [hi, ↓reduceDIte]
          let j : Fin rest.sum := ⟨i.val - nb, by have := i.isLt; simp at this; omega⟩
          have hj_pb : (permBoxdot (blockDiagPermList tlA)
              (Equiv.permCongr (finCongr hsum_AB.symm) (blockDiagPermList tlB))
              ⟨i.val - nb, by have := i.isLt; simp [← hsum_tlA] at this; omega⟩).val =
              (permBoxdot (Equiv.permCongr (finCongr hsum_tlA) (blockDiagPermList tlA))
                (Equiv.permCongr (finCongr hsum_tlB) (blockDiagPermList tlB)) j).val := by
            have hB_eq' : Equiv.permCongr (finCongr hsum_tlB) (blockDiagPermList tlB) =
                Equiv.permCongr (finCongr hsum_tlA)
                  (Equiv.permCongr (finCongr hsum_AB.symm) (blockDiagPermList tlB)) := by
              ext y; simp
            rw [hB_eq', hpb_congr hsum_tlA]
          rw [hj_pb, htl_eq j]
          have hC_apply : ∀ (B l : List (Σ n, Equiv.Perm (Fin n)))
              (hE : B = ⟨nb, permBoxdot σa σb⟩ :: l)
              (hlt : i.val < (B.map Sigma.fst).sum)
              (hlt_l : i.val - nb < (l.map Sigma.fst).sum),
              (blockDiagPermList B ⟨i.val, hlt⟩).val =
                nb + (blockDiagPermList l ⟨i.val - nb, hlt_l⟩).val := by
            intro B l hE hlt hlt_l; subst hE
            change (blockDiag2 (permBoxdot σa σb) (blockDiagPermList l) ⟨i.val, _⟩).val = _
            rw [blockDiag2_apply_val]; simp [hi]
          rw [hC_apply blocksC _ hblocksC _ (by
            have hlen : tlA.length = tlB.length := by
              have := congrArg List.length (htlA.trans htlB.symm); simpa using this
            have hmc : (((tlA.zip tlB).map fun p ↦
                if heq : p.1.1 = p.2.1 then ⟨p.1.1, permBoxdot p.1.2 (heq ▸ p.2.2)⟩
                else p.1).map Sigma.fst) = tlA.map Sigma.fst := by
              rw [List.map_map]
              refine List.ext_getElem (by simp [hlen]) fun idx hidx _ ↦ ?_
              simp only [List.getElem_map, List.getElem_zip, Function.comp_apply]
              split_ifs <;> rfl
            rw [hmc, hsum_tlA]; exact j.isLt)]

end BlockDiagPerm

/-! ### Part 2: Hunt–Szymanski Semi-Local & Global LCS-to-LIS Reduction -/

section HuntSzymanskiLCS

/-- Decreasing list of indices `i < nS` where `S i = x`. -/
def matchRow {α : Type*} [DecidableEq α] {nS : ℕ} (S : Fin nS → α) (x : α) : List ℕ :=
  (((List.finRange nS).filter fun i : Fin nS ↦ decide (S i = x)).reverse).map Fin.val

/-- The Hunt–Szymanski sequence of `(S, T)`: concatenation over `j = 0, ..., nT - 1` of the
decreasing list of matching indices `i` with `S i = T j`. -/
def huntSzymanskiSeq {α : Type*} [DecidableEq α] {nS nT : ℕ} (S : Fin nS → α) (T : Fin nT → α) :
    List ℕ :=
  (List.finRange nT).flatMap fun j ↦ matchRow S (T j)

/-- Evaluation formula for `huntSzymanskiSeq`. -/
theorem huntSzymanskiSeq_eq {α : Type*} [DecidableEq α] {nS nT : ℕ}
    (S : Fin nS → α) (T : Fin nT → α) :
    huntSzymanskiSeq S T = (List.finRange nT).flatMap fun j ↦ matchRow S (T j) := by
  unfold huntSzymanskiSeq; rfl

/-- Prefix length of `huntSzymanskiSeq S T` covering the first `q` positions of `T`. -/
def matchPrefixCount {α : Type*} [DecidableEq α] {nS nT : ℕ} (S : Fin nS → α) (T : Fin nT → α)
    (q : ℕ) : ℕ :=
  (((List.finRange nT).take q).flatMap fun j ↦ matchRow S (T j)).length

/-- Evaluation formula for `matchPrefixCount`. -/
theorem matchPrefixCount_eq {α : Type*} [DecidableEq α] {nS nT : ℕ}
    (S : Fin nS → α) (T : Fin nT → α) (q : ℕ) :
    matchPrefixCount S T q =
      (((List.finRange nT).take q).flatMap fun j ↦ matchRow S (T j)).length := by
  unfold matchPrefixCount; rfl

/-- Every entry of `matchRow S x` is `< nS` and satisfies `S ⟨i, _⟩ = x`, and `matchRow S x` is
strictly decreasing. -/
theorem matchRow_spec {α : Type*} [DecidableEq α] {nS : ℕ} (S : Fin nS → α) (x : α) :
    (∀ i ∈ matchRow S x, ∃ hi : i < nS, S ⟨i, hi⟩ = x) ∧
    (∀ i : Fin nS, S i = x → i.val ∈ matchRow S x) ∧
    (matchRow S x).Pairwise (· > ·) ∧
    (matchRow S x).length ≤ nS := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · rcases List.mem_map.mp hi with ⟨k, hk, rfl⟩
    have hf := List.mem_filter.mp (List.mem_reverse.mp hk)
    exact ⟨k.isLt, of_decide_eq_true hf.2⟩
  · refine List.mem_map.mpr ⟨i, List.mem_reverse.mpr ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
  · unfold matchRow
    rw [List.pairwise_map, List.pairwise_reverse]
    have hlt : (List.finRange nS).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab; simp [hab]
    exact (hlt.filter _).imp fun h ↦ h
  · unfold matchRow
    rw [List.length_map, List.length_reverse]
    exact le_trans (List.length_filter_le _ _) (by simp)

/-- Length bound `(huntSzymanskiSeq S T).length ≤ nT * nS`. -/
theorem huntSzymanskiSeq_length_le {α : Type*} [DecidableEq α] {nS nT : ℕ}
    (S : Fin nS → α) (T : Fin nT → α) :
    (huntSzymanskiSeq S T).length ≤ nT * nS := by
  unfold huntSzymanskiSeq
  rw [List.length_flatMap]
  have haux : ∀ l : List (Fin nT),
      (l.map fun j ↦ (matchRow S (T j)).length).sum ≤ l.length * nS := by
    intro l; induction l with
    | nil => simp
    | cons j tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := (matchRow_spec S (T j)).2.2.2; omega
  simpa using haux (List.finRange nT)

/-- Monotonicity of `matchPrefixCount`. -/
theorem matchPrefixCount_mono {α : Type*} [DecidableEq α] {nS nT : ℕ}
    (S : Fin nS → α) (T : Fin nT → α) {l r : ℕ} (hlr : l ≤ r) :
    matchPrefixCount S T l ≤ matchPrefixCount S T r := by
  unfold matchPrefixCount
  have hsp : (List.finRange nT).take r =
      (List.finRange nT).take l ++ ((List.finRange nT).take r).drop l := by
    have := List.take_append_drop l ((List.finRange nT).take r)
    rw [List.take_take, min_eq_left hlr] at this; exact this.symm
  rw [hsp, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- Slicing `huntSzymanskiSeq S T` between `matchPrefixCount S T l` and `matchPrefixCount S T r`
recovers the `flatMap` over positions `j ∈ [l, r)`. -/
theorem huntSzymanskiSeq_subseg {α : Type*} [DecidableEq α] {nS nT : ℕ}
    (S : Fin nS → α) (T : Fin nT → α) {l r : ℕ} (hlr : l ≤ r) :
    ((huntSzymanskiSeq S T).drop (matchPrefixCount S T l)).take
        (matchPrefixCount S T r - matchPrefixCount S T l) =
      (((List.finRange nT).drop l).take (r - l)).flatMap fun j ↦ matchRow S (T j) := by
  have h1 : List.finRange nT = (List.finRange nT).take l ++ (List.finRange nT).drop l :=
    (List.take_append_drop l _).symm
  have h2 : (List.finRange nT).take r =
      (List.finRange nT).take l ++ ((List.finRange nT).drop l).take (r - l) := by
    have := List.take_append_drop l ((List.finRange nT).take r)
    rw [List.take_take, min_eq_left hlr, List.drop_take] at this; exact this.symm
  have h3 : (List.finRange nT).drop l =
      ((List.finRange nT).drop l).take (r - l) ++ ((List.finRange nT).drop l).drop (r - l) :=
    (List.take_append_drop (r - l) _).symm
  have hdrop : (huntSzymanskiSeq S T).drop (matchPrefixCount S T l) =
      ((List.finRange nT).drop l).flatMap fun j ↦ matchRow S (T j) := by
    unfold huntSzymanskiSeq matchPrefixCount
    conv_lhs => arg 2; rw [h1, List.flatMap_append]
    rw [List.drop_left]
  have hdiff : matchPrefixCount S T r - matchPrefixCount S T l =
      ((((List.finRange nT).drop l).take (r - l)).flatMap fun j ↦ matchRow S (T j)).length := by
    unfold matchPrefixCount
    rw [h2, List.flatMap_append, List.length_append, Nat.add_sub_cancel_left]
  rw [hdrop, hdiff]
  conv_lhs => arg 2; rw [h3, List.flatMap_append]
  rw [List.take_left]

private lemma getElem_cons_sub_one_lcs {α : Type*} (a : α) (tl : List α) {k : ℕ}
    (hk : k < (a :: tl).length) (hpos : 0 < k) :
    (a :: tl)[k] = tl[k - 1]'(by simp at hk; omega) := by
  cases k with
  | zero => omega
  | succ m => rfl

private lemma sublist_flatMap_of_strict_blocks {α β : Type*} (blocks : List α) (f : α → List β)
    (u : List β) (g : Fin u.length ↪o Fin blocks.length)
    (hmem : ∀ t : Fin u.length, u[t.val] ∈ f blocks[(g t).val]) :
    u <+ blocks.flatMap f := by
  induction blocks generalizing u with
  | nil =>
    cases u with
    | nil => simp
    | cons _ _ => exact Fin.elim0 (g ⟨0, Nat.zero_lt_succ _⟩)
  | cons a tl ih =>
    cases u with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      simp only [List.flatMap_cons]
      by_cases h0 : (g ⟨0, Nat.zero_lt_succ _⟩).val = 0
      · have hx : x ∈ f a := by
          have := hmem ⟨0, Nat.zero_lt_succ _⟩
          have hgt : (g ⟨0, Nat.zero_lt_succ _⟩).val = 0 := h0
          simp only [hgt] at this
          exact this
        have hxs_sub : xs <+ tl.flatMap f := by
          let g' : Fin xs.length ↪o Fin tl.length :=
            OrderEmbedding.ofStrictMono
              (fun t ↦ ⟨(g t.succ).val - 1, by
                have hgt : (g 0).val < (g t.succ).val := g.strictMono (Fin.succ_pos t)
                have hlt := (g t.succ).isLt; simp at hlt; omega⟩)
              (fun p q hpq ↦ by
                have hlt := g.strictMono (Fin.succ_lt_succ_iff.mpr hpq)
                have hgt : (g 0).val < (g p.succ).val := g.strictMono (Fin.succ_pos p)
                change (g p.succ).val - 1 < (g q.succ).val - 1; omega)
          refine ih xs g' fun t ↦ ?_
          have ht := hmem t.succ
          have hgt : (g 0).val < (g t.succ).val := g.strictMono (Fin.succ_pos t)
          change xs[t.val] ∈ f (a :: tl)[(g t.succ).val] at ht
          have hge : (a :: tl)[(g t.succ).val] = tl[(g' t).val] :=
            getElem_cons_sub_one_lcs a tl _ (by omega)
          rwa [← hge]
        exact (List.singleton_sublist.mpr hx).append hxs_sub
      · refine List.Sublist.trans ?_ (List.sublist_append_right (f a) _)
        have hge_all : ∀ t : Fin (x :: xs).length, 1 ≤ (g t).val := fun t ↦ by
          have hle : (g ⟨0, Nat.zero_lt_succ _⟩).val ≤ (g t).val :=
            g.monotone
              (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (x :: xs).length) ≤ t from Nat.zero_le _)
          omega
        let g' : Fin (x :: xs).length ↪o Fin tl.length :=
          OrderEmbedding.ofStrictMono
            (fun t ↦ ⟨(g t).val - 1, by
              have hge := hge_all t; have hlt := (g t).isLt; simp at hlt; omega⟩)
            (fun p q hpq ↦ by
              have hlt := g.strictMono hpq; have hge := hge_all p
              change (g p).val - 1 < (g q).val - 1; omega)
        refine ih (x :: xs) g' fun t ↦ ?_
        have ht := hmem t
        have hge := hge_all t
        have hEq : (a :: tl)[(g t).val] = tl[(g' t).val] :=
          getElem_cons_sub_one_lcs a tl _ (by omega)
        rwa [← hEq]

private lemma exists_strict_blocks_of_strictInc_sublist_flatMap {α : Type*}
    (blocks : List α) (f : α → List ℕ) (hdec : ∀ a ∈ blocks, (f a).Pairwise (· > ·))
    (u : List ℕ) (hsub : u <+ blocks.flatMap f) (hinc : u.Pairwise (· < ·)) :
    ∃ g : Fin u.length ↪o Fin blocks.length,
      ∀ t : Fin u.length, u[t.val] ∈ f blocks[(g t).val] := by
  induction blocks generalizing u with
  | nil =>
    simp only [List.flatMap_nil] at hsub
    rw [List.sublist_nil.mp hsub]
    exact ⟨RelEmbedding.refl _, fun t ↦ Fin.elim0 t⟩
  | cons a tl ih =>
    simp only [List.flatMap_cons] at hsub
    rcases List.sublist_append_iff.mp hsub with ⟨u₁, u₂, rfl, hu₁, hu₂⟩
    have hinc1 : u₁.Pairwise (· < ·) := (List.pairwise_append.mp hinc).1
    have hinc2 : u₂.Pairwise (· < ·) := (List.pairwise_append.mp hinc).2.1
    have hdec_a : (f a).Pairwise (· > ·) := hdec a (List.mem_cons_self ..)
    have hdec_u1 : u₁.Pairwise (· > ·) := hdec_a.sublist hu₁
    have hu1_len : u₁.length ≤ 1 := by
      cases u₁ with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys =>
          have hlt : x < y := (List.pairwise_cons.mp hinc1).1 y (List.mem_cons_self ..)
          have hgt : x > y := (List.pairwise_cons.mp hdec_u1).1 y (List.mem_cons_self ..)
          omega
    rcases ih (fun b hb ↦ hdec b (List.mem_cons_of_mem a hb)) u₂ hu₂ hinc2 with ⟨g₂, hg₂⟩
    cases u₁ with
    | nil =>
      simp only [List.nil_append]
      let g : Fin u₂.length ↪o Fin (a :: tl).length :=
        OrderEmbedding.ofStrictMono
          (fun t ↦ ⟨(g₂ t).val + 1, Nat.succ_lt_succ (g₂ t).isLt⟩)
          (fun p q hpq ↦ Nat.succ_lt_succ (g₂.strictMono hpq))
      exact ⟨g, fun t ↦ by
        have hg : (g t).val = (g₂ t).val + 1 := rfl
        simpa only [hg, List.getElem_cons_succ] using hg₂ t⟩
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x ∈ f a := hu₁.subset (List.mem_cons_self ..)
        simp only [List.cons_append, List.nil_append]
        let g : Fin (x :: u₂).length ↪o Fin (a :: tl).length :=
          OrderEmbedding.ofStrictMono
            (fun t ↦
              if h0 : t.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
              else ⟨(g₂ ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩).val + 1,
                Nat.succ_lt_succ (g₂ _).isLt⟩)
            (fun p q hpq ↦ by
              by_cases hp : p.val = 0
              · have hq : q.val ≠ 0 := by omega
                simp only [hp, ↓reduceDIte, hq]; exact Nat.zero_lt_succ _
              · have hq : q.val ≠ 0 := by omega
                simp only [hp, ↓reduceDIte, hq]
                exact Nat.succ_lt_succ (g₂.strictMono (show p.val - 1 < q.val - 1 by omega)))
        refine ⟨g, fun t ↦ ?_⟩
        have hg_eq : g t =
            if h0 : t.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
            else ⟨(g₂ ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩).val + 1,
              Nat.succ_lt_succ (g₂ _).isLt⟩ := rfl
        by_cases h0 : t.val = 0
        · have hg : (g t).val = 0 := by rw [hg_eq]; simp [h0]
          simpa [h0, hg] using hx
        · have hg : (g t).val =
              (g₂ ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩).val + 1 := by
            rw [hg_eq]; simp [h0]
          simp only [hg, List.getElem_cons_succ]
          have ht_eq :
              (x :: u₂)[t.val] = u₂[t.val - 1]'(by have := t.isLt; simp at this; omega) :=
            getElem_cons_sub_one_lcs x u₂ _ (by omega)
          rw [ht_eq]
          exact hg₂ ⟨t.val - 1, by have := t.isLt; simp at this; omega⟩
      | cons y ys => simp at hu1_len

/-- **Hunt–Szymanski semi-local LCS-to-LIS identity**: for any `S : Fin nS → α`, `T : Fin nT → α`,
and any subsegment `[l, r)` of `T` (`l ≤ r ≤ nT`), `lcsLength S (T[l..r))` equals `lisLength` of
the corresponding slice of `huntSzymanskiSeq S T`. -/
theorem semilocal_lcs_eq_lis {α : Type*} [DecidableEq α] {nS nT : ℕ}
    (S : Fin nS → α) (T : Fin nT → α) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ nT) :
    Cslib.Algorithms.Lean.EditDistance.lcsLength
        (List.ofFn S) (((List.ofFn T).drop l).take (r - l)) =
      lisLength (((huntSzymanskiSeq S T).drop (matchPrefixCount S T l)).take
        (matchPrefixCount S T r - matchPrefixCount S T l)) := by
  rw [huntSzymanskiSeq_subseg S T hlr]
  let idxSub := ((List.finRange nT).drop l).take (r - l)
  have hidx_len : idxSub.length = r - l := by simp [idxSub]; omega
  have hTsub : ((List.ofFn T).drop l).take (r - l) = idxSub.map T := by
    refine List.ext_getElem (by simp [idxSub]) fun i hi _ ↦ ?_
    simp [idxSub]
  apply le_antisymm
  · obtain ⟨hzS, hzT, hlen⟩ := Cslib.Algorithms.Lean.EditDistance.lcs_spec
      (List.ofFn S) (((List.ofFn T).drop l).take (r - l))
    generalize Cslib.Algorithms.Lean.EditDistance.lcs
      (List.ofFn S) (((List.ofFn T).drop l).take (r - l)) = z at hzS hzT hlen
    rw [← hlen]
    rw [hTsub] at hzT
    rcases exists_orderEmb_of_sublist hzS with ⟨fS, hfS⟩
    rcases exists_orderEmb_of_sublist hzT with ⟨fT, hfT⟩
    let u : List ℕ := List.ofFn fun t : Fin z.length ↦ (fS t).val
    have hu_len : u.length = z.length := by simp [u]
    have hu_inc : u.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [u, List.getElem_ofFn]
      exact fS.strictMono
        (show (⟨a, by simpa [u] using ha⟩ : Fin z.length) < ⟨b, by simpa [u] using hb⟩
          from hab)
    let g : Fin u.length ↪o Fin idxSub.length :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ ⟨(fT ⟨t.val, by have := t.isLt; omega⟩).val,
          by have := (fT ⟨t.val, by have := t.isLt; omega⟩).isLt; simpa using this⟩)
        (fun a b hab ↦ fT.strictMono hab)
    have hu_sub : u <+ idxSub.flatMap (fun j ↦ matchRow S (T j)) := by
      refine sublist_flatMap_of_strict_blocks idxSub (fun j ↦ matchRow S (T j)) u g fun t ↦ ?_
      have h1 := hfS ⟨t.val, by have := t.isLt; omega⟩
      have h2 := hfT ⟨t.val, by have := t.isLt; omega⟩
      simp only [List.getElem_ofFn] at h1
      simp only [List.getElem_map] at h2
      have hSeq : S ⟨(fS ⟨t.val, by have := t.isLt; omega⟩).val, by
          have := (fS ⟨t.val, by have := t.isLt; omega⟩).isLt; simpa using this⟩ =
          T idxSub[(g t).val] := h1.symm.trans h2
      have hu_t : u[t.val] = (fS ⟨t.val, by have := t.isLt; omega⟩).val := by simp [u]
      rw [hu_t]
      exact (matchRow_spec S (T idxSub[(g t).val])).2.1
        ⟨(fS ⟨t.val, by have := t.isLt; omega⟩).val, by
          have := (fS ⟨t.val, by have := t.isLt; omega⟩).isLt; simpa using this⟩ hSeq
    exact hu_len ▸ length_le_lisLength hu_sub hu_inc
  · rcases exists_lis_sublist (idxSub.flatMap fun j ↦ matchRow S (T j)) with ⟨u, hu, hinc, hlen⟩
    rw [← hlen]
    rcases exists_strict_blocks_of_strictInc_sublist_flatMap idxSub (fun j ↦ matchRow S (T j))
      (fun j _ ↦ (matchRow_spec S (T j)).2.2.1) u hu hinc with ⟨g, hg⟩
    have hu_lt : ∀ t : Fin u.length, ∃ hi : u[t.val] < nS, S ⟨u[t.val], hi⟩ = T idxSub[(g t).val] :=
      fun t ↦ (matchRow_spec S (T idxSub[(g t).val])).1 u[t.val] (hg t)
    let fS : Fin u.length ↪o Fin (List.ofFn S).length :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ ⟨u[t.val], by simp [(hu_lt t).1]⟩)
        (fun a b hab ↦ List.pairwise_iff_getElem.mp hinc a.val b.val a.isLt b.isLt hab)
    let z : List α := List.ofFn fun t : Fin u.length ↦ (List.ofFn S)[(fS t).val]
    have hzS : z <+ List.ofFn S := sublist_of_orderEmb (List.ofFn S) fS
    have hzT : z <+ ((List.ofFn T).drop l).take (r - l) := by
      rw [hTsub]
      let g' : Fin u.length ↪o Fin (idxSub.map T).length :=
        OrderEmbedding.ofStrictMono
          (fun t ↦ ⟨(g t).val, by simp⟩)
          (fun a b hab ↦ g.strictMono hab)
      have hz_eq : z = List.ofFn fun t : Fin u.length ↦ (idxSub.map T)[(g' t).val] := by
        refine List.ext_getElem (by simp [z]) fun i hi _ ↦ ?_
        simp only [z, List.getElem_ofFn, List.getElem_map]
        exact (hu_lt ⟨i, by simpa [z] using hi⟩).2
      rw [hz_eq]
      exact sublist_of_orderEmb (idxSub.map T) g'
    have hz_len : z.length = u.length := by simp [z]
    exact hz_len ▸ Cslib.Algorithms.Lean.EditDistance.length_le_lcsLength hzS hzT

/-- **Hunt–Szymanski global LCS-to-LIS identity**:
`lcsLength (List.ofFn S) (List.ofFn T) = lisLength (huntSzymanskiSeq S T)`. -/
theorem lcs_eq_lis {α : Type*} [DecidableEq α] {nS nT : ℕ} (S : Fin nS → α) (T : Fin nT → α) :
    Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn S) (List.ofFn T) =
      lisLength (huntSzymanskiSeq S T) := by
  have h := semilocal_lcs_eq_lis S T (Nat.zero_le nT) le_rfl
  have hm0 : matchPrefixCount S T 0 = 0 := by simp [matchPrefixCount]
  have hmn : matchPrefixCount S T nT = (huntSzymanskiSeq S T).length := by
    unfold matchPrefixCount huntSzymanskiSeq
    rw [List.take_of_length_le (by simp)]
  rw [hm0, hmn, Nat.sub_zero, Nat.sub_zero, List.drop_zero, List.drop_zero,
    List.take_of_length_le (by simp : (List.ofFn T).length ≤ nT), List.take_length] at h
  exact h

end HuntSzymanskiLCS

end Papers.arxiv_2404_13486
