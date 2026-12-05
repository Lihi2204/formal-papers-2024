module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.ZXDerived

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Scalable ZX Wire Rewiring, Matrix Stacking, and Single-Spider Helpers

This module provides the PROP rewiring utilities, binary matrix stacking primitives, and basic
single-spider / layer identities used throughout the scalable ZX formalization of Section 1.2
(`arXiv:2404.07828`):

* **Wire-routing equivalences & arithmetic value formulas**: `sumMidSwap`, `midSwap`,
  `finAddCongr_val`, `blockSwap_val`, `midSwap_val`, `midSwap_symm`, `midSwap_ones`, and
  naturality `midSwap_natural`.
* **Binary matrix stacking & permutation matrices**: `vstack`, `hstack`, `blockDiag`, `permMatrix`,
  with algebraic identities (`vstack_mul`, `mul_hstack`, `hstack_mul_vstack`, `permMatrix_mulVec`,
  `permMatrix_trans`, `permMatrix_finAddCongr`).
* **Semantic & single-spider helpers**: `sem_wire_comp`, `sem_comp_wire`, `sem_zEffectLayer_apply`,
  `sem_zStateLayer_apply`, `zEffect_copy_x`, `zState_copy_x`, `zSpider_delete_{right,left}`,
  `xSpider_zero_{left,right}`, `zSpider_copy_{comm,assoc}`, and `xSpider_add_{comm,assoc}`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

/-! ### 1. Wire-routing equivalences and value formulas -/

/-- Explicit middle-block swap `(A ⊕ B) ⊕ (C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D)`. -/
@[expose] def sumMidSwap (A B C D : Type*) : (A ⊕ B) ⊕ (C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl c) => .inl (.inr c)
    | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr c) => .inr (.inl c)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr d) => .inr (.inr d)
  left_inv x := by rcases x with (a | b) | (c | d) <;> rfl
  right_inv x := by rcases x with (a | c) | (b | d) <;> rfl

/-- Middle-block wire swap `Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d))`. -/
@[expose] def midSwap (a b c d : ℕ) : Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
    ((sumMidSwap (Fin a) (Fin b) (Fin c) (Fin d)).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv))

theorem finAddCongr_val {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂)
    (k : Fin (m₁ + m₂)) :
    (finAddCongr e₁ e₂ k).val =
      if h : k.val < m₁ then (e₁ ⟨k.val, h⟩).val
      else n₁ + (e₂ ⟨k.val - m₁, by omega⟩).val := by
  by_cases h : k.val < m₁
  · have hk : k = Fin.castAdd m₂ ⟨k.val, h⟩ := by ext; simp
    conv_lhs => rw [hk]
    rw [finAddCongr_castAdd]
    simp [h]
  · have hk : k = Fin.natAdd m₁ ⟨k.val - m₁, by omega⟩ := by ext; simp; omega
    conv_lhs => rw [hk]
    rw [finAddCongr_natAdd]
    simp [h]

theorem blockSwap_val (a b : ℕ) (k : Fin (a + b)) :
    (blockSwap a b k).val = if k.val < a then b + k.val else k.val - a := by
  by_cases h : k.val < a
  · have hk : k = Fin.castAdd b ⟨k.val, h⟩ := by ext; simp
    conv_lhs => rw [hk]
    rw [blockSwap_castAdd]
    simp [h]
  · have hk : k = Fin.natAdd a ⟨k.val - a, by omega⟩ := by ext; simp; omega
    conv_lhs => rw [hk]
    rw [blockSwap_natAdd]
    simp [h]

theorem midSwap_val (a b c d : ℕ) (k : Fin ((a + b) + (c + d))) :
    (midSwap a b c d k).val =
      if k.val < a then k.val
      else if k.val < a + b then k.val + c
      else if k.val < a + b + c then k.val - b
      else k.val := by
  by_cases h1 : k.val < a
  · have hk : k = Fin.castAdd (c + d) (Fin.castAdd b ⟨k.val, h1⟩) := by ext; simp
    conv_lhs => rw [hk]
    rw [midSwap, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_symm_apply_castAdd]
    simp only [sumMidSwap, Equiv.coe_fn_mk, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, h1, ↓reduceIte]
  · by_cases h2 : k.val < a + b
    · have hk : k = Fin.castAdd (c + d) (Fin.natAdd a ⟨k.val - a, by omega⟩) := by
        ext; simp; omega
      conv_lhs => rw [hk]
      rw [midSwap, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_symm_apply_natAdd]
      simp only [sumMidSwap, Equiv.coe_fn_mk, Sum.map_inr,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_castAdd,
        h1, h2, ↓reduceIte]
      omega
    · by_cases h3 : k.val < a + b + c
      · have hk : k = Fin.natAdd (a + b) (Fin.castAdd d ⟨k.val - (a + b), by omega⟩) := by
          ext; simp; omega
        conv_lhs => rw [hk]
        rw [midSwap, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Equiv.sumCongr_apply, Sum.map_inr,
          finSumFinEquiv_symm_apply_castAdd]
        simp only [sumMidSwap, Equiv.coe_fn_mk, Sum.map_inl,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_natAdd,
          h1, h2, h3, ↓reduceIte]
        omega
      · have hk : k = Fin.natAdd (a + b) (Fin.natAdd c ⟨k.val - (a + b + c), by omega⟩) := by
          ext; simp; omega
        conv_lhs => rw [hk]
        rw [midSwap, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Equiv.sumCongr_apply, Sum.map_inr,
          finSumFinEquiv_symm_apply_natAdd]
        simp only [sumMidSwap, Equiv.coe_fn_mk, Sum.map_inr,
          finSumFinEquiv_apply_right, Fin.val_natAdd, h1, h2, h3, ↓reduceIte]
        omega

theorem midSwap_symm (a b c d : ℕ) : (midSwap a b c d).symm = midSwap a c b d := by
  ext k
  apply congrArg Fin.val
  apply (midSwap a b c d).injective
  rw [Equiv.apply_symm_apply]
  ext
  simp only [midSwap_val]
  split_ifs <;> omega

theorem midSwap_ones : midSwap 1 1 1 1 = bialgPerm := by
  ext i; fin_cases i <;> decide

/-! ### 2. Matrix stacking and permutation matrices -/

/-- Vertical concatenation of two `ZMod 2` matrices with the same column count. -/
@[expose] def vstack {k₁ k₂ n : ℕ}
    (A : Matrix (Fin k₁) (Fin n) (ZMod 2)) (B : Matrix (Fin k₂) (Fin n) (ZMod 2)) :
    Matrix (Fin (k₁ + k₂)) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i

/-- Horizontal concatenation of two `ZMod 2` matrices with the same row count. -/
@[expose] def hstack {k n₁ n₂ : ℕ}
    (A : Matrix (Fin k) (Fin n₁) (ZMod 2)) (B : Matrix (Fin k) (Fin n₂) (ZMod 2)) :
    Matrix (Fin k) (Fin (n₁ + n₂)) (ZMod 2) :=
  Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) j

/-- Block-diagonal matrix `diag(A, B)` over `ZMod 2`. -/
@[expose] def blockDiag {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) (ZMod 2)) (B : Matrix (Fin n₂) (Fin m₂) (ZMod 2)) :
    Matrix (Fin (n₁ + n₂)) (Fin (m₁ + m₂)) (ZMod 2) :=
  vstack (hstack A 0) (hstack 0 B)

/-- Permutation matrix of a wire bijection `e : Fin m ≃ Fin n`, satisfying
`permMatrix e *ᵥ v = v ∘ e.symm`. -/
@[expose] def permMatrix {m n : ℕ} (e : Fin m ≃ Fin n) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦ if e j = i then 1 else 0

@[simp]
theorem vstack_castAdd {k₁ k₂ n : ℕ}
    (A : Matrix (Fin k₁) (Fin n) (ZMod 2)) (B : Matrix (Fin k₂) (Fin n) (ZMod 2))
    (i : Fin k₁) (j : Fin n) : vstack A B (Fin.castAdd k₂ i) j = A i j := by
  simp [vstack]

@[simp]
theorem vstack_natAdd {k₁ k₂ n : ℕ}
    (A : Matrix (Fin k₁) (Fin n) (ZMod 2)) (B : Matrix (Fin k₂) (Fin n) (ZMod 2))
    (i : Fin k₂) (j : Fin n) : vstack A B (Fin.natAdd k₁ i) j = B i j := by
  simp [vstack]

@[simp]
theorem hstack_castAdd {k n₁ n₂ : ℕ}
    (A : Matrix (Fin k) (Fin n₁) (ZMod 2)) (B : Matrix (Fin k) (Fin n₂) (ZMod 2))
    (i : Fin k) (j : Fin n₁) : hstack A B i (Fin.castAdd n₂ j) = A i j := by
  simp [hstack]

@[simp]
theorem hstack_natAdd {k n₁ n₂ : ℕ}
    (A : Matrix (Fin k) (Fin n₁) (ZMod 2)) (B : Matrix (Fin k) (Fin n₂) (ZMod 2))
    (i : Fin k) (j : Fin n₂) : hstack A B i (Fin.natAdd n₁ j) = B i j := by
  simp [hstack]

theorem blockDiag_eq_vstack {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) (ZMod 2)) (B : Matrix (Fin n₂) (Fin m₂) (ZMod 2)) :
    blockDiag A B = vstack (hstack A 0) (hstack 0 B) := rfl

@[simp]
theorem blockDiag_castAdd_castAdd {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) (ZMod 2)) (B : Matrix (Fin n₂) (Fin m₂) (ZMod 2))
    (i : Fin n₁) (j : Fin m₁) :
    blockDiag A B (Fin.castAdd n₂ i) (Fin.castAdd m₂ j) = A i j := by
  simp [blockDiag]

@[simp]
theorem blockDiag_castAdd_natAdd {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) (ZMod 2)) (B : Matrix (Fin n₂) (Fin m₂) (ZMod 2))
    (i : Fin n₁) (j : Fin m₂) :
    blockDiag A B (Fin.castAdd n₂ i) (Fin.natAdd m₁ j) = 0 := by
  simp [blockDiag]

@[simp]
theorem blockDiag_natAdd_castAdd {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) (ZMod 2)) (B : Matrix (Fin n₂) (Fin m₂) (ZMod 2))
    (i : Fin n₂) (j : Fin m₁) :
    blockDiag A B (Fin.natAdd n₁ i) (Fin.castAdd m₂ j) = 0 := by
  simp [blockDiag]

@[simp]
theorem blockDiag_natAdd_natAdd {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) (ZMod 2)) (B : Matrix (Fin n₂) (Fin m₂) (ZMod 2))
    (i : Fin n₂) (j : Fin m₂) :
    blockDiag A B (Fin.natAdd n₁ i) (Fin.natAdd m₁ j) = B i j := by
  simp [blockDiag]

theorem permMatrix_apply {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin n) (j : Fin m) :
    permMatrix e i j = if e j = i then 1 else 0 := rfl

theorem permMatrix_mulVec {m n : ℕ} (e : Fin m ≃ Fin n) (v : Fin m → ZMod 2) :
    permMatrix e *ᵥ v = v ∘ e.symm := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (e.symm i)]
  · simp [permMatrix]
  · intro j _ hj
    have hne : e j ≠ i := fun h ↦ hj (by simpa using congrArg e.symm h)
    simp [permMatrix, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem permMatrix_refl (n : ℕ) : permMatrix (Equiv.refl (Fin n)) = 1 := by
  ext i j
  simp only [permMatrix, Matrix.of_apply, Equiv.refl_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem permMatrix_trans {m k n : ℕ} (e₁ : Fin m ≃ Fin k) (e₂ : Fin k ≃ Fin n) :
    permMatrix (e₁.trans e₂) = permMatrix e₂ * permMatrix e₁ := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e₁ j)]
  · simp only [permMatrix, Matrix.of_apply, Equiv.trans_apply, ↓reduceIte, mul_one]
    by_cases h : e₂ (e₁ j) = i <;> simp [h]
  · intro t _ ht; simp [permMatrix, ht.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem permMatrix_finAddCongr {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    permMatrix (finAddCongr e₁ e₂) = blockDiag (permMatrix e₁) (permMatrix e₂) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · simp [permMatrix, blockDiag, finAddCongr_castAdd]
  · have hne : finAddCongr e₁ e₂ (Fin.natAdd m₁ j₂) ≠ Fin.castAdd n₂ i₁ := by
      rw [finAddCongr_natAdd]
      simp [Fin.ext_iff]; omega
    simp [permMatrix, blockDiag, hne]
  · have hne : finAddCongr e₁ e₂ (Fin.castAdd m₂ j₁) ≠ Fin.natAdd n₁ i₂ := by
      rw [finAddCongr_castAdd]
      simp [Fin.ext_iff]; omega
    simp [permMatrix, blockDiag, hne]
  · simp [permMatrix, blockDiag, finAddCongr_natAdd]

theorem vstack_mul {k₁ k₂ m n : ℕ}
    (A : Matrix (Fin k₁) (Fin m) (ZMod 2)) (B : Matrix (Fin k₂) (Fin m) (ZMod 2))
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) :
    vstack A B * C = vstack (A * C) (B * C) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp [Matrix.mul_apply, vstack]

theorem mul_hstack {k m n₁ n₂ : ℕ}
    (C : Matrix (Fin k) (Fin m) (ZMod 2))
    (A : Matrix (Fin m) (Fin n₁) (ZMod 2)) (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) :
    C * hstack A B = hstack (C * A) (C * B) := by
  ext i j
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp [Matrix.mul_apply, hstack]

theorem hstack_mul_vstack {k m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin k) (Fin m₁) (ZMod 2)) (A₂ : Matrix (Fin k) (Fin m₂) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n) (ZMod 2)) (B₂ : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    hstack A₁ A₂ * vstack B₁ B₂ = A₁ * B₁ + A₂ * B₂ := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_add, hstack, vstack]

theorem vecToZMod2_bitAppend {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    vecToZMod2 (bitAppend u v) = Fin.addCases (vecToZMod2 u) (vecToZMod2 v) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
    simp [vecToZMod2_apply, bitAppend_castAdd, bitAppend_natAdd]

theorem vecToZMod2_bitLeft {a b : ℕ} (w : Fin (a + b) → Bool) (i : Fin a) :
    vecToZMod2 (bitLeft w) i = vecToZMod2 w (Fin.castAdd b i) := by
  simp [vecToZMod2_apply, bitLeft_apply]

theorem vecToZMod2_bitRight {a b : ℕ} (w : Fin (a + b) → Bool) (j : Fin b) :
    vecToZMod2 (bitRight w) j = vecToZMod2 w (Fin.natAdd a j) := by
  simp [vecToZMod2_apply, bitRight_apply]

/-! ### 3. Semantic helpers and PROP rewiring lemmas -/

namespace ZXDiagram

theorem sem_wire_comp {m k n : ℕ} (e : Fin k ≃ Fin n) (f : ZXDiagram m k)
    (y : Fin n → Bool) (x : Fin m → Bool) :
    (comp (wire e) f).sem y x = f.sem (y ∘ e) x := by
  rw [sem_comp, Matrix.mul_apply, Finset.sum_eq_single (y ∘ e)]
  · simp [sem_wire]
  · intro z _ hz; simp [sem_wire, Ne.symm hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem sem_comp_wire {m k n : ℕ} (g : ZXDiagram k n) (e : Fin m ≃ Fin k)
    (y : Fin n → Bool) (x : Fin m → Bool) :
    (comp g (wire e)).sem y x = g.sem y (x ∘ e.symm) := by
  rw [sem_comp, Matrix.mul_apply, Finset.sum_eq_single (x ∘ e.symm)]
  · have h : (x ∘ e.symm) ∘ e = x := by ext i; simp
    simp [sem_wire, h]
  · intro z _ hz
    have hne : z ∘ e ≠ x := fun heq ↦ hz (by
      ext i
      have h := congrFun heq (e.symm i)
      simpa using h)
    simp [sem_wire, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem sem_zEffectLayer_apply (n : ℕ) (α : ℝ) (y : Fin 0 → Bool) (x : Fin n → Bool) :
    (zEffectLayer n α).sem y x =
      ∏ i : Fin n, if x i then Complex.exp (Complex.I * (α : ℂ)) else 1 := by
  induction n generalizing y with
  | zero =>
    have hy : y = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    have hx : x = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    subst hy; subst hx
    simp [zEffectLayer_zero, sem_id]
  | succ n ih =>
    rw [zEffectLayer_succ, sem_wire_comp, sem_tens_apply, ih, Fin.prod_univ_castSucc]
    congr 1
    rw [sem_zSpider_apply]
    simp only [Fin.forall_fin_one, Fin.isValue, Fin.forall_fin_zero, and_true]
    have hlast : bitRight x 0 = x (Fin.last n) := rfl
    rw [hlast]
    cases x (Fin.last n) <;> simp

theorem sem_zEffectLayer_zero (n : ℕ) (y : Fin 0 → Bool) (x : Fin n → Bool) :
    (zEffectLayer n 0).sem y x = 1 := by
  rw [sem_zEffectLayer_apply]; simp

theorem sem_zStateLayer_apply (n : ℕ) (α : ℝ) (y : Fin n → Bool) (x : Fin 0 → Bool) :
    (zStateLayer n α).sem y x =
      ∏ i : Fin n, if y i then Complex.exp (Complex.I * (α : ℂ)) else 1 := by
  induction n generalizing x with
  | zero =>
    have hy : y = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    have hx : x = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    subst hy; subst hx
    simp [zStateLayer_zero, sem_id]
  | succ n ih =>
    rw [zStateLayer_succ, sem_comp_wire, sem_tens_apply, ih, Fin.prod_univ_castSucc]
    congr 1
    rw [sem_zSpider_apply]
    simp only [Fin.forall_fin_one, Fin.isValue, Fin.forall_fin_zero, true_and]
    have hlast : bitRight y 0 = y (Fin.last n) := rfl
    rw [hlast]
    cases y (Fin.last n) <;> simp

theorem sem_zStateLayer_zero (n : ℕ) (y : Fin n → Bool) (x : Fin 0 → Bool) :
    (zStateLayer n 0).sem y x = 1 := by
  rw [sem_zStateLayer_apply]; simp

theorem CliffordZXEq.wire_congr {m n : ℕ} {e₁ e₂ : Fin m ≃ Fin n} (h : e₁ = e₂) :
    CliffordZXEq (wire e₁) (wire e₂) := by
  rw [h]; exact CliffordZXEq.refl _

theorem CliffordZXEq.wire_eq_id {n : ℕ} {e : Fin n ≃ Fin n} (h : e = Equiv.refl (Fin n)) :
    CliffordZXEq (wire e) (id n) := by
  rw [h]; exact CliffordZXEq.refl _

theorem CliffordZXEq.wire_comp_eq {m k n : ℕ} {e₁ : Fin m ≃ Fin k} {e₂ : Fin k ≃ Fin n}
    {e₃ : Fin m ≃ Fin n} (h : e₁.trans e₂ = e₃) :
    CliffordZXEq (comp (wire e₂) (wire e₁)) (wire e₃) := by
  rw [← h]; exact CliffordZXEq.wire_comp e₁ e₂

theorem CliffordZXEq.tens_zero_left_cancel {m n : ℕ} (f : ZXDiagram m n) :
    CliffordZXEq
      (comp (wire (finCongr (Nat.zero_add n)))
        (comp (tens (id 0) f) (wire (finCongr (Nat.zero_add m)).symm))) f := by
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.tens_zero_left f)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  exact CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_inv_right _))
    (CliffordZXEq.comp_id _)

theorem CliffordZXEq.tens_zero_right_cancel {m n : ℕ} (f : ZXDiagram m n) :
    CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero n)))
        (comp (tens f (id 0)) (wire (finCongr (Nat.add_zero m)).symm))) f := by
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.tens_zero_right f)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  exact CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_inv_right _))
    (CliffordZXEq.comp_id _)

/-- Naturality of the middle-block swap `midSwap`:
`wire (midSwap) ∘ ((f₁ ⊗ f₂) ⊗ (f₃ ⊗ f₄)) ≈ ((f₁ ⊗ f₃) ⊗ (f₂ ⊗ f₄)) ∘ wire (midSwap)`. -/
theorem CliffordZXEq.midSwap_natural {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ}
    (f₁ : ZXDiagram a₁ a₂) (f₂ : ZXDiagram b₁ b₂)
    (f₃ : ZXDiagram c₁ c₂) (f₄ : ZXDiagram d₁ d₂) :
    CliffordZXEq
      (comp (wire (midSwap a₂ b₂ c₂ d₂)) (tens (tens f₁ f₂) (tens f₃ f₄)))
      (comp (tens (tens f₁ f₃) (tens f₂ f₄)) (wire (midSwap a₁ b₁ c₁ d₁))) := by
  let e_step (a b c d : ℕ) : Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d)) :=
    (((((finCongr (Nat.add_assoc a b (c + d))).trans
        (finAddCongr (Equiv.refl (Fin a)) (finCongr (Nat.add_assoc b c d)).symm)).trans
      (finAddCongr (Equiv.refl (Fin a)) (finAddCongr (blockSwap b c) (Equiv.refl (Fin d))))).trans
      (finAddCongr (Equiv.refl (Fin a)) (finCongr (Nat.add_assoc c b d)))).trans
      (finCongr (Nat.add_assoc a c (b + d))).symm)
  have he_eq : ∀ a b c d, e_step a b c d = midSwap a b c d := by
    intro a b c d
    ext k
    simp only [e_step, Equiv.trans_apply, finCongr_apply, finCongr_symm, Fin.val_cast,
      finAddCongr_val, blockSwap_val, midSwap_val, Equiv.coe_refl, id_eq]
    split_ifs <;> omega
  have h1 := CliffordZXEq.tens_assoc f₁ f₂ (tens f₃ f₄)
  have h2 : CliffordZXEq
      (comp (tens (id a₂) (wire (finCongr (Nat.add_assoc b₂ c₂ d₂)).symm))
        (tens f₁ (tens f₂ (tens f₃ f₄))))
      (comp (tens f₁ (tens (tens f₂ f₃) f₄))
        (tens (id a₁) (wire (finCongr (Nat.add_assoc b₁ c₁ d₁)).symm))) := by
    have hinner : CliffordZXEq
        (comp (wire (finCongr (Nat.add_assoc b₂ c₂ d₂)).symm) (tens f₂ (tens f₃ f₄)))
        (comp (tens (tens f₂ f₃) f₄) (wire (finCongr (Nat.add_assoc b₁ c₁ d₁)).symm)) := by
      have ha := CliffordZXEq.tens_assoc f₂ f₃ f₄
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.wire_inv_right (finCongr (Nat.add_assoc b₁ c₁ d₁))))) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ha)))
        (CliffordZXEq.refl _)) ?_
      exact CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.trans
            (CliffordZXEq.comp_cong (CliffordZXEq.wire_inv_left _) (CliffordZXEq.refl _))
            (CliffordZXEq.id_comp _)))
        (CliffordZXEq.refl _)
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
    exact CliffordZXEq.tens_cong
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
      hinner
  have h3 : CliffordZXEq
      (comp (tens (id a₂) (tens (wire (blockSwap b₂ c₂)) (id d₂)))
        (tens f₁ (tens (tens f₂ f₃) f₄)))
      (comp (tens f₁ (tens (tens f₃ f₂) f₄))
        (tens (id a₁) (tens (wire (blockSwap b₁ c₁)) (id d₁)))) := by
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
    refine CliffordZXEq.tens_cong
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.symm (CliffordZXEq.comp_id _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
    exact CliffordZXEq.tens_cong (CliffordZXEq.tens_swap f₂ f₃)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
  have h4 : CliffordZXEq
      (comp (tens (id a₂) (wire (finCongr (Nat.add_assoc c₂ b₂ d₂))))
        (tens f₁ (tens (tens f₃ f₂) f₄)))
      (comp (tens f₁ (tens f₃ (tens f₂ f₄)))
        (tens (id a₁) (wire (finCongr (Nat.add_assoc c₁ b₁ d₁))))) := by
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans ?_ (CliffordZXEq.symm (CliffordZXEq.tens_comp _ _ _ _))
    exact CliffordZXEq.tens_cong
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
      (CliffordZXEq.tens_assoc f₃ f₂ f₄)
  have h5 : CliffordZXEq
      (comp (wire (finCongr (Nat.add_assoc a₂ c₂ (b₂ + d₂))).symm)
        (tens f₁ (tens f₃ (tens f₂ f₄))))
      (comp (tens (tens f₁ f₃) (tens f₂ f₄))
        (wire (finCongr (Nat.add_assoc a₁ c₁ (b₁ + d₁))).symm)) := by
    have ha := CliffordZXEq.tens_assoc f₁ f₃ (tens f₂ f₄)
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.wire_inv_right
        (finCongr (Nat.add_assoc a₁ c₁ (b₁ + d₁)))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ha)))
      (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.trans
          (CliffordZXEq.comp_cong (CliffordZXEq.wire_inv_left _) (CliffordZXEq.refl _))
          (CliffordZXEq.id_comp _)))
      (CliffordZXEq.refl _)
  have hw_exp : ∀ a b c d, CliffordZXEq (wire (midSwap a b c d))
      (comp (wire (finCongr (Nat.add_assoc a c (b + d))).symm)
        (comp (tens (id a) (wire (finCongr (Nat.add_assoc c b d))))
          (comp (tens (id a) (tens (wire (blockSwap b c)) (id d)))
            (comp (tens (id a) (wire (finCongr (Nat.add_assoc b c d)).symm))
              (wire (finCongr (Nat.add_assoc a b (c + d)))))))) := by
    intro a b c d
    rw [← he_eq a b c d]
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
        (CliffordZXEq.comp_cong
          (CliffordZXEq.trans
            (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_tens _ _))
            (CliffordZXEq.wire_tens _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _))))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp _ _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp _ _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.wire_comp _ _)) ?_
    exact CliffordZXEq.wire_comp _ _
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (hw_exp a₂ b₂ c₂ d₂) (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans ?_
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm (hw_exp a₁ b₁ c₁ d₁)))
  have push : ∀ {m₀ p q r s t : ℕ} {w₁ : ZXDiagram r s} {w₂ : ZXDiagram p q}
      {g : ZXDiagram q s} {f : ZXDiagram p r},
      CliffordZXEq (comp w₁ f) (comp g w₂) →
      ∀ (u : ZXDiagram s t) (v : ZXDiagram m₀ p),
        CliffordZXEq (comp u (comp w₁ (comp f v))) (comp u (comp g (comp w₂ v))) := by
    intro m₀ p q r s t w₁ w₂ g f hwf u v
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong hwf (CliffordZXEq.refl _))
        (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _) h1))))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (push h2 _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (push h3 _ _)) ?_
  refine CliffordZXEq.trans (push h4 _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong h5 (CliffordZXEq.refl _)) ?_
  exact CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)

/-! ### 4. Single-spider algebraic identities in `CliffordZXEq` -/

/-- Colour-reversed `copy_effect`: `Z_1^0 ∘ X_m^1 ≈ Z_1^0 ⊗ ... ⊗ Z_1^0`. -/
theorem CliffordZXEq.zEffect_copy_x (m : ℕ) (α : ℝ) :
    CliffordZXEq (comp (zSpider 1 0 0) (xSpider m 1 α)) (zEffectLayer m 0) := by
  have hL : CliffordZXEq (zSpider 1 0 0) (comp (xSpider 1 0 0) (hadamardLayer 1)) := by
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.color_change 1 0 0)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_comp _)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.hadamardLayer_cancel 1))
      (CliffordZXEq.comp_id _)
  have hxH : CliffordZXEq (comp (xEffectLayer m 0) (hadamardLayer m)) (zEffectLayer m 0) := by
    induction m with
    | zero => exact CliffordZXEq.id_comp _
    | succ m ih =>
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.tens_cong ih ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm CliffordZXEq.hadamardLayer_one)) (CliffordZXEq.symm hL)
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hL (CliffordZXEq.color_change m 1 α)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.hadamardLayer_cancel 1) (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.id_comp _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.copy_effect m α)
    (CliffordZXEq.refl _)) hxH

/-- Colour-reversed `copy_state`: `X_1^n ∘ Z_0^1 ≈ Z_0^1 ⊗ ... ⊗ Z_0^1`. -/
theorem CliffordZXEq.zState_copy_x (n : ℕ) (α : ℝ) :
    CliffordZXEq (comp (xSpider 1 n α) (zSpider 0 1 0)) (zStateLayer n 0) := by
  have hR : CliffordZXEq (zSpider 0 1 0) (comp (hadamardLayer 1) (xSpider 0 1 0)) := by
    refine CliffordZXEq.symm ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.color_change 0 1 0)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    exact CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.hadamardLayer_cancel 1) (CliffordZXEq.refl _))
      (CliffordZXEq.id_comp _)
  have hxH : CliffordZXEq (comp (hadamardLayer n) (xStateLayer n 0)) (zStateLayer n 0) := by
    induction n with
    | zero => exact CliffordZXEq.id_comp _
    | succ n ih =>
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
      refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
      refine CliffordZXEq.tens_cong ih ?_
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.symm CliffordZXEq.hadamardLayer_one) (CliffordZXEq.refl _))
        (CliffordZXEq.symm hR)
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.color_change 1 n α) hR) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.hadamardLayer_cancel 1) (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.id_comp _))) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.copy_state n α)) hxH

/-- `zSpider 1 0 0` deletes the right output of `zSpider 1 2 0`. -/
theorem CliffordZXEq.zSpider_delete_right :
    CliffordZXEq
      (comp (wire (finCongr (Nat.add_zero 1)))
        (comp (tens (id 1) (zSpider 1 0 0)) (zSpider 1 2 0)))
      (id 1) := by
  have hf := CliffordZXEq.zSpider_fuse 1 1 0 0 0 0
  have htz := CliffordZXEq.tens_zero_right (zSpider 1 2 0)
  have he1 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
  have he2 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
  have he3 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
  rw [he1, he2] at htz; rw [he3] at hf; rw [he2]
  refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
  refine CliffordZXEq.trans ?_ CliffordZXEq.zSpider_id
  refine CliffordZXEq.trans ?_ (by simpa using hf)
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ?_)
  exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))

/-- `zSpider 1 0 0` deletes the left output of `zSpider 1 2 0`. -/
theorem CliffordZXEq.zSpider_delete_left :
    CliffordZXEq
      (comp (wire (finCongr (Nat.zero_add 1)))
        (comp (tens (zSpider 1 0 0) (id 1)) (zSpider 1 2 0)))
      (id 1) := by
  have hsw := CliffordZXEq.tens_swap (id 1) (zSpider 1 0 0)
  have h12 : CliffordZXEq (comp (wire (blockSwap 1 1)) (zSpider 1 2 0)) (zSpider 1 2 0) :=
    CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
      (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 1 1) 0)
  have heq : (blockSwap 1 0).trans (finCongr (Nat.zero_add 1)) = finCongr (Nat.add_zero 1) := by
    ext i; fin_cases i; rfl
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm h12))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.symm hsw) (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.comp_assoc _ _ _)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp_eq heq) (CliffordZXEq.refl _))
    (CliffordZXEq.refl _)) ?_
  exact CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
    CliffordZXEq.zSpider_delete_right

/-- `xSpider 0 1 0` is the left unit of `xSpider 2 1 0`. -/
theorem CliffordZXEq.xSpider_zero_left :
    CliffordZXEq
      (comp (xSpider 2 1 0)
        (comp (tens (xSpider 0 1 0) (id 1)) (wire (finCongr (Nat.zero_add 1)).symm)))
      (id 1) := by
  have hfx := CliffordZXEq.xSpider_fuse 0 0 1 1 0 0
  have hz := CliffordZXEq.tens_zero_left (xSpider 2 1 0)
  have ha0 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have ha2 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  have ha_ass : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by
    ext i; fin_cases i <;> rfl
  rw [ha0, ha2] at hz; rw [ha_ass] at hfx; rw [ha0]
  have hfx' : CliffordZXEq
      (comp (tens (id 0) (xSpider 2 1 0)) (comp (wire (Equiv.refl (Fin 2)))
        (tens (xSpider 0 1 0) (id 1))))
      (xSpider 1 1 0) := by simpa using hfx
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_id _)) ?_
  refine CliffordZXEq.trans ?_ CliffordZXEq.xSpider_id
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _)) ?_
  exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.id_comp _))) hfx'

/-- `xSpider 0 1 0` is the right unit of `xSpider 2 1 0`. -/
theorem CliffordZXEq.xSpider_zero_right :
    CliffordZXEq
      (comp (xSpider 2 1 0)
        (comp (tens (id 1) (xSpider 0 1 0)) (wire (finCongr (Nat.add_zero 1)).symm)))
      (id 1) := by
  have hsw := CliffordZXEq.tens_swap (id 1) (xSpider 0 1 0)
  have hxsw : CliffordZXEq (comp (xSpider 2 1 0) (wire (blockSwap 1 1))) (xSpider 2 1 0) :=
    CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.xSpider_perm (blockSwap 1 1) (Equiv.refl (Fin 1)) 0)
  have heq : (finCongr (Nat.add_zero 1)).symm.trans (blockSwap 1 0) =
      (finCongr (Nat.zero_add 1)).symm := by ext i; fin_cases i; rfl
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hxsw)
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong hsw (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.wire_comp_eq heq))) ?_
  exact CliffordZXEq.xSpider_zero_left

/-- Commutativity of `zSpider 1 2 0`. -/
theorem CliffordZXEq.zSpider_copy_comm :
    CliffordZXEq (comp (wire (blockSwap 1 1)) (zSpider 1 2 0)) (zSpider 1 2 0) :=
  CliffordZXEq.trans
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
    (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 1 1) 0)

/-- Commutativity of `xSpider 2 1 0`. -/
theorem CliffordZXEq.xSpider_add_comm :
    CliffordZXEq (comp (xSpider 2 1 0) (wire (blockSwap 1 1))) (xSpider 2 1 0) :=
  CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
    (CliffordZXEq.xSpider_perm (blockSwap 1 1) (Equiv.refl (Fin 1)) 0)

/-- Associativity of `zSpider 1 2 0`. -/
theorem CliffordZXEq.zSpider_copy_assoc :
    CliffordZXEq
      (comp (wire (finCongr (Nat.add_assoc 1 1 1)))
        (comp (tens (zSpider 1 2 0) (id 1)) (zSpider 1 2 0)))
      (comp (tens (id 1) (zSpider 1 2 0)) (zSpider 1 2 0)) := by
  have hR : CliffordZXEq (comp (tens (id 1) (zSpider 1 2 0)) (zSpider 1 2 0))
      (zSpider 1 3 0) := by
    have hf := CliffordZXEq.zSpider_fuse 1 1 0 2 0 0
    have htz := CliffordZXEq.tens_zero_right (zSpider 1 2 0)
    have he1 : finCongr (Nat.add_zero 2) = Equiv.refl (Fin 2) := by ext i; rfl
    have he2 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
    have he3 : finCongr (Nat.add_assoc 1 1 0) = Equiv.refl (Fin 2) := by ext i; rfl
    rw [he1, he2] at htz; rw [he3] at hf
    refine CliffordZXEq.trans ?_ (by simpa using hf)
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.symm ?_)
    exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
  have hL : CliffordZXEq
      (comp (wire (finCongr (Nat.add_assoc 1 1 1)))
        (comp (tens (zSpider 1 2 0) (id 1)) (zSpider 1 2 0)))
      (zSpider 1 3 0) := by
    have hsw := CliffordZXEq.tens_swap (zSpider 1 2 0) (id 1)
    have hinv : CliffordZXEq (comp (wire (blockSwap 1 2)) (wire (blockSwap 2 1))) (id 3) :=
      CliffordZXEq.trans (CliffordZXEq.wire_comp _ _)
        (CliffordZXEq.wire_eq_id (by ext i; fin_cases i <;> decide))
    have hperm3 : CliffordZXEq (comp (wire (blockSwap 1 2)) (zSpider 1 3 0)) (zSpider 1 3 0) :=
      CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_id _)))
        (CliffordZXEq.zSpider_perm (Equiv.refl (Fin 1)) (blockSwap 1 2) 0)
    have he0 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by ext i; fin_cases i <;> rfl
    rw [he0]
    refine CliffordZXEq.trans (CliffordZXEq.id_comp _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm hinv)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
        (CliffordZXEq.comp_cong hsw (CliffordZXEq.refl _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
        (CliffordZXEq.comp_cong (CliffordZXEq.refl _) CliffordZXEq.zSpider_copy_comm))) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hR) hperm3
  exact CliffordZXEq.trans hL (CliffordZXEq.symm hR)

/-- Associativity of `xSpider 2 1 0`. -/
theorem CliffordZXEq.xSpider_add_assoc :
    CliffordZXEq
      (comp (xSpider 2 1 0) (tens (xSpider 2 1 0) (id 1)))
      (comp (xSpider 2 1 0)
        (comp (tens (id 1) (xSpider 2 1 0)) (wire (finCongr (Nat.add_assoc 1 1 1))))) := by
  have hL : CliffordZXEq (comp (xSpider 2 1 0) (tens (xSpider 2 1 0) (id 1)))
      (xSpider 3 1 0) := by
    have hf := CliffordZXEq.xSpider_fuse 2 0 1 1 0 0
    have hz := CliffordZXEq.tens_zero_left (xSpider 2 1 0)
    have ha0 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    have ha2 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
    have ha_ass : finCongr (Nat.add_assoc 0 1 1) = Equiv.refl (Fin 2) := by
      ext i; fin_cases i <;> rfl
    rw [ha0, ha2] at hz; rw [ha_ass] at hf
    have hfx' : CliffordZXEq
        (comp (tens (id 0) (xSpider 2 1 0)) (comp (wire (Equiv.refl (Fin 2)))
          (tens (xSpider 2 1 0) (id 1))))
        (xSpider 3 1 0) := by simpa using hf
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.symm (CliffordZXEq.trans
      (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans hz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.id_comp _))) hfx'
  have hR : CliffordZXEq
      (comp (xSpider 2 1 0)
        (comp (tens (id 1) (xSpider 2 1 0)) (wire (finCongr (Nat.add_assoc 1 1 1)))))
      (xSpider 3 1 0) := by
    have he0 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by ext i; fin_cases i <;> rfl
    rw [he0]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_id _)) ?_
    have hsw := CliffordZXEq.tens_swap (id 1) (xSpider 2 1 0)
    have hinv : CliffordZXEq (comp (wire (blockSwap 2 1)) (wire (blockSwap 1 2))) (id 3) :=
      CliffordZXEq.trans (CliffordZXEq.wire_comp _ _)
        (CliffordZXEq.wire_eq_id (by ext i; fin_cases i <;> decide))
    have hperm3 : CliffordZXEq (comp (xSpider 3 1 0) (wire (blockSwap 1 2))) (xSpider 3 1 0) :=
      CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.xSpider_perm (blockSwap 1 2) (Equiv.refl (Fin 1)) 0)
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm hinv)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans
          (CliffordZXEq.comp_cong (CliffordZXEq.symm CliffordZXEq.xSpider_add_comm)
            (CliffordZXEq.refl _))
          (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
            (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hsw)))
        (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))
            (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
                (CliffordZXEq.trans (CliffordZXEq.wire_comp _ _)
                  (CliffordZXEq.wire_eq_id (by ext i; fin_cases i <;> decide)))))
              (CliffordZXEq.comp_cong (CliffordZXEq.refl _) (CliffordZXEq.comp_id _))))))
      (CliffordZXEq.refl _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong hL (CliffordZXEq.refl _)) hperm3
  exact CliffordZXEq.trans hL (CliffordZXEq.symm hR)

end ZXDiagram

end Papers.arxiv_2404_07828
