module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08136.RingsAndGroups
public import Papers.arxiv_2405_08136.Generators
public import Papers.arxiv_2405_08136.CatalyticEmbeddings
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiqutrit Circuit Semantics (arXiv:2405.08136)

This module defines the multiqutrit circuit model and ancilla semantics used throughout
Glaudell–Ross–van de Wetering–Yeh (arXiv:2405.08136):

* `tritEquiv n : (Fin n → ZMod 3) ≃ Fin (3 ^ n)` — big-endian ternary computational-basis
  indexing compatible with `Fin.append` and `finProdFinEquiv`.
* `toTritMatrix` / `ofTritMatrix` — unitary- and multiplication-preserving reindexing between
  `Fin (3 ^ n)` and `Fin n → ZMod 3`.
* `placeQutrit` — embedding a `k`-qutrit operator onto `k` distinct wires of an `n`-qutrit
  register, with multiplicative, adjoint, unitary, ring-membership, and wire-composition API.
* `QutritCircuit`, `CircuitRepresentsBorrowed`, `RepresentsBorrowed`, `CircuitRepresentsFresh`,
  and `RepresentsFresh` — borrowed-ancilla and fresh-ancilla circuit representations.
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

/-! ### Big-Endian Ternary Basis Indexing -/

/-- Equivalence between `ZMod 3` and `Fin 3` sending `t ↦ ⟨t.val, t.val_lt⟩`. -/
def zmodThreeEquiv : ZMod 3 ≃ Fin 3 where
  toFun t := ⟨t.val, t.val_lt⟩
  invFun i := (i.1 : ZMod 3)
  left_inv t := by fin_cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Splitting `(Fin (n + 1) → ZMod 3)` into head and tail. -/
def headTailEquiv (n : ℕ) : (Fin (n + 1) → ZMod 3) ≃ ZMod 3 × (Fin n → ZMod 3) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext (by simp) (by ext i; simp)

/-- Big-endian equivalence `(Fin n → ZMod 3) ≃ Fin (3 ^ n)` where wire `0` is the most
significant trit and wire `n - 1` is the least significant trit. -/
def tritEquiv : (n : ℕ) → (Fin n → ZMod 3) ≃ Fin (3 ^ n)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by norm_num⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun x ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun j ↦ Fin.ext (by have := j.2; simp at this; omega) }
  | n + 1 =>
    (headTailEquiv n).trans
      ((zmodThreeEquiv.prodCongr (tritEquiv n)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 3 n).symm)))

/-- Explicit numerical formula for `tritEquiv (n + 1)`. -/
theorem tritEquiv_succ_val {n : ℕ} (x : Fin (n + 1) → ZMod 3) :
    (tritEquiv (n + 1) x).1 = 3 ^ n * (x 0).val + (tritEquiv n (Fin.tail x)).1 := by
  simp only [tritEquiv, Equiv.trans_apply, headTailEquiv, Equiv.prodCongr_apply, Prod.map_apply,
    zmodThreeEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, finProdFinEquiv]
  ring

/-- Explicit numerical formula for `tritEquiv 1`. -/
theorem tritEquiv_one_val (x : Fin 1 → ZMod 3) : (tritEquiv 1 x).1 = (x 0).val := by
  rw [tritEquiv_succ_val]
  have h0 : (tritEquiv 0 (Fin.tail x)).1 = 0 := rfl
  rw [h0]; simp

/-- `tritEquiv` sends the all-zero trit string to `0`. -/
theorem tritEquiv_zero_vec (n : ℕ) : (tritEquiv n (fun _ ↦ 0)).1 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tritEquiv_succ_val]
    have ht : Fin.tail (fun _ : Fin (n + 1) ↦ (0 : ZMod 3)) = fun _ ↦ 0 := rfl
    rw [ht, ih]; simp

/-- `tritEquiv` sends the all-two trit string to `3 ^ n - 1`. -/
theorem tritEquiv_two_vec (n : ℕ) : (tritEquiv n (fun _ ↦ (2 : ZMod 3))).1 = 3 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tritEquiv_succ_val]
    have ht : Fin.tail (fun _ : Fin (n + 1) ↦ (2 : ZMod 3)) = fun _ ↦ 2 := rfl
    have h2 : ((2 : ZMod 3)).val = 2 := rfl
    have hp : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [ht, ih, h2, pow_succ']; omega

private theorem append_apply_lt {n a : ℕ} (u : Fin n → ZMod 3) (v : Fin a → ZMod 3)
    {k : Fin (n + a)} (hk : k.1 < n) : Fin.append u v k = u ⟨k.1, hk⟩ := by
  have heq : k = Fin.castAdd a ⟨k.1, hk⟩ := Fin.ext rfl
  conv_lhs => rw [heq]
  exact Fin.append_left u v ⟨k.1, hk⟩

private theorem append_apply_ge {n a : ℕ} (u : Fin n → ZMod 3) (v : Fin a → ZMod 3)
    {k : Fin (n + a)} (hk : ¬ k.1 < n) : Fin.append u v k = v ⟨k.1 - n, by omega⟩ := by
  have heq : k = Fin.natAdd n ⟨k.1 - n, by omega⟩ := Fin.ext (by simp; omega)
  conv_lhs => rw [heq]
  exact Fin.append_right u v ⟨k.1 - n, by omega⟩

/-- `tritEquiv` turns wire concatenation `Fin.append` into big-endian `finProdFinEquiv`. -/
theorem tritEquiv_append_val {n a : ℕ} (u : Fin n → ZMod 3) (v : Fin a → ZMod 3) :
    (tritEquiv (n + a) (Fin.append u v)).1 =
      (tritEquiv n u).1 * 3 ^ a + (tritEquiv a v).1 := by
  induction n with
  | zero =>
    have h0 : (tritEquiv 0 u).1 = 0 := rfl
    conv_rhs => rw [h0, zero_mul, zero_add]
    have heq : ∀ (m : ℕ) (h : m = a) (w : Fin m → ZMod 3),
        (∀ i : Fin m, w i = v (Fin.cast h i)) →
        (tritEquiv m w).1 = (tritEquiv a v).1 := by
      rintro m rfl w hw; exact congrArg (fun f ↦ (tritEquiv _ f).1) (funext hw)
    exact heq (0 + a) (Nat.zero_add a) (Fin.append u v) fun i ↦ by
      rw [append_apply_ge u v (Nat.not_lt_zero i.1)]
      congr 1
  | succ n ih =>
    have hcast : ∀ (m : ℕ) (h : m = n + 1 + a) (w : Fin m → ZMod 3),
        (∀ i : Fin m, w i = Fin.append u v (Fin.cast h i)) →
        (tritEquiv m w).1 = (tritEquiv (n + 1 + a) (Fin.append u v)).1 := by
      rintro m rfl w hw; exact congrArg (fun f ↦ (tritEquiv _ f).1) (funext hw)
    have hstep : (tritEquiv (n + a + 1) (Fin.cons (u 0) (Fin.append (Fin.tail u) v))).1 =
        (tritEquiv (n + 1 + a) (Fin.append u v)).1 := by
      refine hcast (n + a + 1) (by omega) _ fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Fin.cons_zero, append_apply_lt u v (by simp)]
        rfl
      · rw [Fin.cons_succ]
        by_cases hj : j.1 < n
        · rw [append_apply_lt (Fin.tail u) v hj,
            append_apply_lt u v (show (Fin.cast (by omega) j.succ).1 < n + 1 by simp; omega)]
          rfl
        · rw [append_apply_ge (Fin.tail u) v hj,
            append_apply_ge u v (show ¬ (Fin.cast (by omega) j.succ).1 < n + 1 by simp; omega)]
          congr 1; apply Fin.ext; simp
    rw [← hstep, tritEquiv_succ_val, Fin.cons_zero, Fin.tail_cons, ih (Fin.tail u),
      tritEquiv_succ_val, pow_add]
    ring

/-- Exact `Fin` equality between `tritEquiv (n + a) (Fin.append u v)` and `finProdFinEquiv`. -/
theorem cast_tritEquiv_append {n a : ℕ} (u : Fin n → ZMod 3) (v : Fin a → ZMod 3) :
    Fin.cast (pow_add 3 n a) (tritEquiv (n + a) (Fin.append u v)) =
      finProdFinEquiv (tritEquiv n u, tritEquiv a v) := by
  apply Fin.ext
  simp only [Fin.val_cast, tritEquiv_append_val, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-- Splitting a tuple `x : Fin (n + a) → ZMod 3` into its prefix and suffix recovers `x`. -/
theorem append_prefix_suffix {n a : ℕ} (x : Fin (n + a) → ZMod 3) :
    Fin.append (fun i : Fin n ↦ x (Fin.castAdd a i)) (fun j : Fin a ↦ x (Fin.natAdd n j)) = x := by
  ext k
  by_cases hk : k.1 < n
  · rw [append_apply_lt _ _ hk]; congr 1
  · rw [append_apply_ge _ _ hk]; congr 1; apply Fin.ext; simp; omega

/-- Equivalence between `(Fin n → ZMod 3) × (Fin a → ZMod 3)` and `Fin (n + a) → ZMod 3`. -/
def splitTritEquiv (n a : ℕ) :
    (Fin n → ZMod 3) × (Fin a → ZMod 3) ≃ (Fin (n + a) → ZMod 3) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i ↦ x (Fin.castAdd a i), fun j ↦ x (Fin.natAdd n j))
  left_inv p := by
    apply Prod.ext
    · ext i; simp [Fin.append_left]
    · ext j; simp [Fin.append_right]
  right_inv x := append_prefix_suffix x

/-! ### Conjugating `Fin (3 ^ n)` Matrices to `(Fin n → ZMod 3)` Matrices -/

/-- Reindex a `3^n × 3^n` matrix onto computational-basis trit strings `Fin n → ZMod 3`. -/
def toTritMatrix {n : ℕ} (M : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) :
    Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ :=
  M.submatrix (tritEquiv n) (tritEquiv n)

/-- Reindex a `(Fin n → ZMod 3)` matrix onto `Fin (3 ^ n)`. -/
def ofTritMatrix {n : ℕ} (M : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) :
    Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ :=
  M.submatrix (tritEquiv n).symm (tritEquiv n).symm

/-- Entrywise evaluation of `toTritMatrix`. -/
@[simp]
theorem toTritMatrix_apply {n : ℕ} (M : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ)
    (x y : Fin n → ZMod 3) :
    toTritMatrix M x y = M (tritEquiv n x) (tritEquiv n y) := by
  rw [toTritMatrix]; rfl

/-- Entrywise evaluation of `ofTritMatrix`. -/
@[simp]
theorem ofTritMatrix_apply {n : ℕ} (M : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)
    (i j : Fin (3 ^ n)) :
    ofTritMatrix M i j = M ((tritEquiv n).symm i) ((tritEquiv n).symm j) := by
  rw [ofTritMatrix]; rfl

/-- `ofTritMatrix ∘ toTritMatrix = id`. -/
@[simp]
theorem ofTritMatrix_toTritMatrix {n : ℕ} (M : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) :
    ofTritMatrix (toTritMatrix M) = M := by
  ext i j; simp

/-- `toTritMatrix ∘ ofTritMatrix = id`. -/
@[simp]
theorem toTritMatrix_ofTritMatrix {n : ℕ}
    (M : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) :
    toTritMatrix (ofTritMatrix M) = M := by
  ext x y; simp

/-- `toTritMatrix` preserves the identity matrix. -/
@[simp]
theorem toTritMatrix_one (n : ℕ) :
    toTritMatrix (1 : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) = 1 := by
  ext x y; simp [Matrix.one_apply]

/-- `ofTritMatrix` preserves the identity matrix. -/
@[simp]
theorem ofTritMatrix_one (n : ℕ) :
    ofTritMatrix (1 : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- `toTritMatrix` preserves matrix multiplication. -/
theorem toTritMatrix_mul {n : ℕ} (A B : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) :
    toTritMatrix (A * B) = toTritMatrix A * toTritMatrix B := by
  ext x y
  simp only [toTritMatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (tritEquiv n) _).symm

/-- `ofTritMatrix` preserves matrix multiplication. -/
theorem ofTritMatrix_mul {n : ℕ}
    (A B : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) :
    ofTritMatrix (A * B) = ofTritMatrix A * ofTritMatrix B := by
  ext i j
  simp only [ofTritMatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (tritEquiv n).symm _).symm

/-- `toTritMatrix` commutes with conjugate transpose. -/
theorem toTritMatrix_conjTranspose {n : ℕ} (A : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) :
    toTritMatrix Aᴴ = (toTritMatrix A)ᴴ := by
  ext x y; simp [Matrix.conjTranspose_apply]

/-- `ofTritMatrix` preserves unitarity. -/
theorem ofTritMatrix_mem_unitaryGroup {n : ℕ}
    {A : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin n → ZMod 3) ℂ) :
    ofTritMatrix A ∈ Matrix.unitaryGroup (Fin (3 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hA ⊢
  have hct : (ofTritMatrix A)ᴴ = ofTritMatrix Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hct, ← ofTritMatrix_mul, hA, ofTritMatrix_one]

/-- `toTritMatrix` preserves unitarity. -/
theorem toTritMatrix_mem_unitaryGroup {n : ℕ}
    {A : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin (3 ^ n)) ℂ) :
    toTritMatrix A ∈ Matrix.unitaryGroup (Fin n → ZMod 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hA ⊢
  rw [← toTritMatrix_conjTranspose, ← toTritMatrix_mul, hA, toTritMatrix_one]

/-! ### Wire Placement and Qutrit Circuits -/

/-- A `k`-qutrit quantum gate is a unitary operator on `(Fin k → ZMod 3)`. -/
abbrev QutritGate (k : ℕ) : Type := Matrix.unitaryGroup (Fin k → ZMod 3) ℂ

/-- A gate set is a set of pairs `(k, U)` where `U` is a `k`-qutrit gate. -/
abbrev GateSet : Type := Set (Σ k : ℕ, QutritGate k)

/-- Patch a trit string `x : Fin n → ZMod 3` on the image of `wires : Fin k ↪ Fin n` using `w`. -/
noncomputable def patchWires {n k : ℕ} (x : Fin n → ZMod 3) (wires : Fin k ↪ Fin n)
    (w : Fin k → ZMod 3) : Fin n → ZMod 3 :=
  fun i ↦
    if h : ∃ a : Fin k, wires a = i then w (Classical.choose h) else x i

/-- `patchWires` restricted back to `wires` equals `w`. -/
theorem patchWires_comp {n k : ℕ} (x : Fin n → ZMod 3) (wires : Fin k ↪ Fin n)
    (w : Fin k → ZMod 3) : patchWires x wires w ∘ wires = w := by
  ext a
  have hex : ∃ b : Fin k, wires b = wires a := ⟨a, rfl⟩
  simp only [Function.comp_apply, patchWires, hex, ↓reduceDIte]
  exact congrArg w (wires.injective (Classical.choose_spec hex))

/-- `patchWires` leaves wires outside `wires` unchanged. -/
theorem patchWires_not_mem {n k : ℕ} (x : Fin n → ZMod 3) (wires : Fin k ↪ Fin n)
    (w : Fin k → ZMod 3) {i : Fin n} (hi : ∀ a : Fin k, wires a ≠ i) :
    patchWires x wires w i = x i := by
  have hnot : ¬ ∃ a : Fin k, wires a = i := fun ⟨a, ha⟩ ↦ hi a ha
  simp only [patchWires, hnot, ↓reduceDIte]

/-- Patching `x` with `y ∘ wires` recovers `y` whenever `x` and `y` agree off `wires`. -/
theorem patchWires_eq_self {n k : ℕ} {x y : Fin n → ZMod 3} (wires : Fin k ↪ Fin n)
    (h : ∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → x i = y i) :
    patchWires x wires (y ∘ wires) = y := by
  ext i
  by_cases hi : ∃ a : Fin k, wires a = i
  · obtain ⟨a, rfl⟩ := hi
    exact congrFun (patchWires_comp x wires (y ∘ wires)) a
  · push Not at hi
    rw [patchWires_not_mem x wires _ hi, h i hi]

/-- `patchWires x wires` is injective. -/
theorem patchWires_injective {n k : ℕ} (x : Fin n → ZMod 3) (wires : Fin k ↪ Fin n) :
    Function.Injective (patchWires x wires) := fun w₁ w₂ h ↦ by
  have := congrArg (· ∘ wires) h
  simpa [patchWires_comp] using this

/-- Place a `k`-qutrit matrix `U` onto `k` distinct wires `wires : Fin k ↪ Fin n` of an
`n`-qutrit register, acting as identity on all other wires. -/
def placeQutrit {n k : ℕ} (U : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ)
    (wires : Fin k ↪ Fin n) : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ :=
  Matrix.of fun x y ↦
    if ∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → x i = y i then U (x ∘ wires) (y ∘ wires) else 0

/-- Entrywise formula for `placeQutrit`. -/
theorem placeQutrit_apply {n k : ℕ} (U : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ)
    (wires : Fin k ↪ Fin n) (x y : Fin n → ZMod 3) :
    placeQutrit U wires x y =
      if ∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → x i = y i then U (x ∘ wires) (y ∘ wires)
      else 0 := by
  rw [placeQutrit]; rfl

/-- `placeQutrit 1 wires = 1`. -/
@[simp]
theorem placeQutrit_one {n k : ℕ} (wires : Fin k ↪ Fin n) :
    placeQutrit (1 : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) wires = 1 := by
  ext x y
  rw [placeQutrit_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [Matrix.one_apply, hxy, ↓reduceIte]
    split_ifs with hrest heq
    · exfalso; apply hxy; ext i
      by_cases hi : ∃ a : Fin k, wires a = i
      · obtain ⟨a, rfl⟩ := hi; exact congrFun heq a
      · push Not at hi; exact hrest i hi
    · rfl
    · rfl

/-- `placeQutrit` preserves matrix multiplication on the same wire tuple. -/
theorem placeQutrit_mul {n k : ℕ}
    (U V : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) (wires : Fin k ↪ Fin n) :
    placeQutrit (U * V) wires = placeQutrit U wires * placeQutrit V wires := by
  ext x z
  rw [placeQutrit_apply, Matrix.mul_apply]
  split_ifs with hxz
  · rw [Matrix.mul_apply]
    have hsub : (∑ y : Fin n → ZMod 3, placeQutrit U wires x y * placeQutrit V wires y z) =
        ∑ y ∈ Finset.univ.image (patchWires x wires),
          placeQutrit U wires x y * placeQutrit V wires y z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      have hnot : ¬ ∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → x i = y i := fun hall ↦
        hy (Finset.mem_image.mpr ⟨y ∘ wires, Finset.mem_univ _, patchWires_eq_self wires hall⟩)
      rw [placeQutrit_apply]; split_ifs; exact zero_mul _
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ patchWires_injective x wires h)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hxy : ∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → x i = patchWires x wires w i :=
      fun i hi ↦ (patchWires_not_mem x wires w hi).symm
    have hyz : ∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → patchWires x wires w i = z i :=
      fun i hi ↦ (patchWires_not_mem x wires w hi).trans (hxz i hi)
    rw [placeQutrit_apply, placeQutrit_apply]
    split_ifs
    rw [patchWires_comp]
  · symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    dsimp only
    by_cases hxy : ∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → x i = y i
    · have hyz : ¬ ∀ i : Fin n, (∀ a : Fin k, wires a ≠ i) → y i = z i := fun h ↦
        hxz fun i hi ↦ (hxy i hi).trans (h i hi)
      rw [placeQutrit_apply V]; split_ifs; exact mul_zero _
    · rw [placeQutrit_apply U]; split_ifs; exact zero_mul _

/-- `placeQutrit` commutes with conjugate transpose. -/
theorem placeQutrit_conjTranspose {n k : ℕ}
    (U : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) (wires : Fin k ↪ Fin n) :
    (placeQutrit U wires)ᴴ = placeQutrit Uᴴ wires := by
  ext x y
  simp only [Matrix.conjTranspose_apply, placeQutrit_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun i hi ↦ (h1 i hi).symm) h2
  · exact absurd (fun i hi ↦ (h2 i hi).symm) h1
  · exact star_zero ℂ

/-- `placeQutrit` preserves unitarity. -/
theorem placeQutrit_mem_unitaryGroup {n k : ℕ}
    {U : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin k → ZMod 3) ℂ) (wires : Fin k ↪ Fin n) :
    placeQutrit U wires ∈ Matrix.unitaryGroup (Fin n → ZMod 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  rw [placeQutrit_conjTranspose, ← placeQutrit_mul, hU, placeQutrit_one]

/-- `placeQutrit` preserves entrywise membership in `localizedCyclotomic r`. -/
theorem placeQutrit_mem_localizedCyclotomic {n k r : ℕ}
    {U : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ}
    (hU : ∀ a b, U a b ∈ localizedCyclotomic r) (wires : Fin k ↪ Fin n) (x y : Fin n → ZMod 3) :
    placeQutrit U wires x y ∈ localizedCyclotomic r := by
  rw [placeQutrit_apply]
  split_ifs
  · exact hU _ _
  · exact zero_mem _

/-- Nested `placeQutrit` composes wire embeddings:
`placeQutrit (placeQutrit U wires) emb = placeQutrit U (wires.trans emb)`. -/
theorem placeQutrit_placeQutrit {k n m : ℕ}
    (U : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ)
    (wires : Fin k ↪ Fin n) (emb : Fin n ↪ Fin m) :
    placeQutrit (placeQutrit U wires) emb = placeQutrit U (wires.trans emb) := by
  ext x y
  simp only [placeQutrit_apply]
  split_ifs with h1 h2 hall hall hall
  · rfl
  · exfalso; apply hall; intro i hi
    by_cases he : ∃ j : Fin n, emb j = i
    · obtain ⟨j, rfl⟩ := he; exact h2 j fun a ha ↦ hi a (congrArg emb ha)
    · push Not at he; exact h1 i he
  · exfalso; exact h2 fun j hj ↦ hall (emb j) fun a ha ↦ hj a (emb.injective ha)
  · rfl
  · exfalso; exact h1 fun i hi ↦ hall i fun a ha ↦ hi (wires a) ha
  · rfl

/-- Placing onto the identity embedding `Function.Embedding.refl` is the identity. -/
@[simp]
theorem placeQutrit_refl {n : ℕ} (U : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ) :
    placeQutrit U (Function.Embedding.refl (Fin n)) = U := by
  ext x y
  rw [placeQutrit_apply]
  split_ifs with h
  · rfl
  · exact absurd (fun i hi ↦ absurd rfl (hi i)) h

/-- `placeQutrit` onto `Fin.castAddEmb a` acts as `U ⊗ I_{3^a}` on appended trit strings. -/
theorem placeQutrit_castAddEmb_append {n a : ℕ}
    (U : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)
    (x y : Fin n → ZMod 3) (w₁ w₂ : Fin a → ZMod 3) :
    placeQutrit U (Fin.castAddEmb a) (Fin.append x w₁) (Fin.append y w₂) =
      if w₁ = w₂ then U x y else 0 := by
  rw [placeQutrit_apply]
  have hiff : (∀ i : Fin (n + a), (∀ k : Fin n, Fin.castAddEmb a k ≠ i) →
      Fin.append x w₁ i = Fin.append y w₂ i) ↔ w₁ = w₂ := by
    constructor
    · intro h; ext j
      have hnot : ∀ k : Fin n, Fin.castAddEmb a k ≠ Fin.natAdd n j := fun k hk ↦ by
        have := congrArg Fin.val hk
        simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      simpa [Fin.append_right] using h (Fin.natAdd n j) hnot
    · rintro rfl i hi
      by_cases hlt : i.1 < n
      · exact absurd (Fin.ext rfl) (hi ⟨i.1, hlt⟩)
      · rw [append_apply_ge x w₁ hlt, append_apply_ge y w₁ hlt]
  have hcomp₁ : Fin.append x w₁ ∘ Fin.castAddEmb a = x := funext fun i ↦ by
    simp [Fin.append_left]
  have hcomp₂ : Fin.append y w₂ ∘ Fin.castAddEmb a = y := funext fun i ↦ by
    simp [Fin.append_left]
  split_ifs with h1 h2 h2
  · rw [hcomp₁, hcomp₂]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- `placeQutrit` onto `Fin.natAddEmb n` acts as `I_{3^n} ⊗ V` on appended trit strings. -/
theorem placeQutrit_natAddEmb_append {n a : ℕ}
    (V : Matrix (Fin a → ZMod 3) (Fin a → ZMod 3) ℂ)
    (x y : Fin n → ZMod 3) (w₁ w₂ : Fin a → ZMod 3) :
    placeQutrit V (Fin.natAddEmb n) (Fin.append x w₁) (Fin.append y w₂) =
      if x = y then V w₁ w₂ else 0 := by
  rw [placeQutrit_apply]
  have hiff : (∀ i : Fin (n + a), (∀ k : Fin a, Fin.natAddEmb n k ≠ i) →
      Fin.append x w₁ i = Fin.append y w₂ i) ↔ x = y := by
    constructor
    · intro h; ext j
      have hnot : ∀ k : Fin a, Fin.natAddEmb n k ≠ Fin.castAdd a j := fun k hk ↦ by
        have := congrArg Fin.val hk
        simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simpa [Fin.append_left] using h (Fin.castAdd a j) hnot
    · rintro rfl i hi
      by_cases hlt : i.1 < n
      · rw [append_apply_lt x w₁ hlt, append_apply_lt x w₂ hlt]
      · exact absurd (Fin.ext (by simp [Fin.natAddEmb_apply]; omega)) (hi ⟨i.1 - n, by omega⟩)
  have hcomp₁ : Fin.append x w₁ ∘ Fin.natAddEmb n = w₁ := funext fun j ↦ by
    simp [Fin.append_right]
  have hcomp₂ : Fin.append y w₂ ∘ Fin.natAddEmb n = w₂ := funext fun j ↦ by
    simp [Fin.append_right]
  split_ifs with h1 h2 h2
  · rw [hcomp₁, hcomp₂]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Placing `U` on prefix `n` wires and `V` on suffix `a` wires equals `U ⊗ V`. -/
theorem placeQutrit_castAdd_mul_natAdd {n a : ℕ}
    (U : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ)
    (V : Matrix (Fin a → ZMod 3) (Fin a → ZMod 3) ℂ) :
    placeQutrit U (Fin.castAddEmb a) * placeQutrit V (Fin.natAddEmb n) =
      Matrix.of (fun x y ↦
        U (fun i ↦ x (Fin.castAdd a i)) (fun i ↦ y (Fin.castAdd a i)) *
        V (fun j ↦ x (Fin.natAdd n j)) (fun j ↦ y (Fin.natAdd n j))) := by
  ext x y
  rw [← append_prefix_suffix x, ← append_prefix_suffix y]
  set x₁ : Fin n → ZMod 3 := fun i ↦ x (Fin.castAdd a i)
  set x₂ : Fin a → ZMod 3 := fun j ↦ x (Fin.natAdd n j)
  set y₁ : Fin n → ZMod 3 := fun i ↦ y (Fin.castAdd a i)
  set y₂ : Fin a → ZMod 3 := fun j ↦ y (Fin.natAdd n j)
  rw [Matrix.mul_apply, ← Equiv.sum_comp (splitTritEquiv n a), Fintype.sum_prod_type]
  simp only [splitTritEquiv, Equiv.coe_fn_mk, placeQutrit_castAddEmb_append,
    placeQutrit_natAddEmb_append, Matrix.of_apply, Fin.append_left, Fin.append_right]
  rw [Finset.sum_eq_single y₁]
  · rw [Finset.sum_eq_single x₂]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a₁ _ ha₁
    refine Finset.sum_eq_zero fun b _ ↦ by simp [ha₁]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Compatibility of `matTensor` with `placeQutrit` via `toTritMatrix`. -/
theorem toTritMatrix_matTensor {n a : ℕ}
    (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ)
    (V : Matrix (Fin (3 ^ a)) (Fin (3 ^ a)) ℂ) :
    toTritMatrix ((matTensor U V).submatrix (Fin.cast (pow_add 3 n a)) (Fin.cast (pow_add 3 n a))) =
      placeQutrit (toTritMatrix U) (Fin.castAddEmb a) *
      placeQutrit (toTritMatrix V) (Fin.natAddEmb n) := by
  rw [placeQutrit_castAdd_mul_natAdd]
  ext x y
  rw [← append_prefix_suffix x, ← append_prefix_suffix y]
  simp only [toTritMatrix_apply, Matrix.submatrix_apply, cast_tritEquiv_append, matTensor_apply,
    Matrix.of_apply, Fin.append_left, Fin.append_right]

/-- A single gate placed onto wires of an `n`-qutrit circuit. -/
@[ext]
structure PlacedQutritGate (n : ℕ) where
  /-- Number of qutrits the gate acts on. -/
  arity : ℕ
  /-- The unitary gate matrix. -/
  gate : QutritGate arity
  /-- Distinct target wires in `Fin n`. -/
  wires : Fin arity ↪ Fin n

/-- Matrix denotation of a single placed gate on `Fin n → ZMod 3`. -/
def PlacedQutritGate.matrix {n : ℕ} (g : PlacedQutritGate n) :
    Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ :=
  placeQutrit (g.gate : Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) g.wires

/-- Evaluation of `PlacedQutritGate.matrix`. -/
theorem PlacedQutritGate.matrix_eq {n : ℕ} (g : PlacedQutritGate n) :
    g.matrix =
      placeQutrit (g.gate : Matrix (Fin g.arity → ZMod 3) (Fin g.arity → ZMod 3) ℂ) g.wires := by
  rw [PlacedQutritGate.matrix]

/-- Remap a placed gate along an injective wire embedding `emb : Fin n ↪ Fin m`. -/
def PlacedQutritGate.mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (g : PlacedQutritGate n) :
    PlacedQutritGate m :=
  ⟨g.arity, g.gate, g.wires.trans emb⟩

/-- A placed gate belongs to gate set `G` iff `⟨g.arity, g.gate⟩ ∈ G`. -/
def PlacedQutritGate.IsOver {n : ℕ} (G : GateSet) (g : PlacedQutritGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, QutritGate k) ∈ G

/-- Characterization of `PlacedQutritGate.IsOver`. -/
theorem PlacedQutritGate.isOver_iff {n : ℕ} {G : GateSet} {g : PlacedQutritGate n} :
    g.IsOver G ↔ (⟨g.arity, g.gate⟩ : Σ k, QutritGate k) ∈ G := by
  rw [PlacedQutritGate.IsOver]

/-- An `n`-qutrit circuit is a list of placed gates (applied right-to-left in matrix product). -/
abbrev QutritCircuit (n : ℕ) : Type := List (PlacedQutritGate n)

/-- Matrix denotation of an `n`-qutrit circuit on `Fin n → ZMod 3`. -/
def QutritCircuit.matrix {n : ℕ} (C : QutritCircuit n) :
    Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ :=
  (C.map PlacedQutritGate.matrix).prod

/-- Matrix denotation of a `cons` circuit. -/
@[simp]
theorem QutritCircuit.matrix_cons {n : ℕ} (g : PlacedQutritGate n) (gs : QutritCircuit n) :
    QutritCircuit.matrix (g :: gs) = g.matrix * QutritCircuit.matrix gs := by
  simp [QutritCircuit.matrix]

/-- A circuit is over gate set `G` iff every placed gate in it belongs to `G`. -/
def QutritCircuit.IsOver {n : ℕ} (G : GateSet) (C : QutritCircuit n) : Prop :=
  ∀ g ∈ C, g.IsOver G

/-- Characterization of `QutritCircuit.IsOver`. -/
theorem QutritCircuit.isOver_iff {n : ℕ} {G : GateSet} {C : QutritCircuit n} :
    QutritCircuit.IsOver G C ↔ ∀ g ∈ C, g.IsOver G := by
  rw [QutritCircuit.IsOver]

/-- Remap every gate of an `n`-qutrit circuit along `emb : Fin n ↪ Fin m`. -/
def QutritCircuit.mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (C : QutritCircuit n) :
    QutritCircuit m :=
  C.map (PlacedQutritGate.mapWires emb)

/-- Empty circuit has identity matrix. -/
@[simp]
theorem QutritCircuit.matrix_nil (n : ℕ) :
    QutritCircuit.matrix ([] : QutritCircuit n) = 1 := by
  simp [QutritCircuit.matrix]

/-- Singleton circuit has the gate's matrix. -/
theorem QutritCircuit.matrix_singleton {n : ℕ} (g : PlacedQutritGate n) :
    QutritCircuit.matrix [g] = g.matrix := by
  simp [QutritCircuit.matrix]

/-- Concatenating circuits multiplies their matrices. -/
@[simp]
theorem QutritCircuit.matrix_append {n : ℕ} (C₁ C₂ : QutritCircuit n) :
    QutritCircuit.matrix (C₁ ++ C₂) = QutritCircuit.matrix C₁ * QutritCircuit.matrix C₂ := by
  simp [QutritCircuit.matrix]

/-- `QutritCircuit.mapWires` preserves circuit length. -/
@[simp]
theorem QutritCircuit.length_mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (C : QutritCircuit n) :
    (QutritCircuit.mapWires emb C).length = C.length := by
  simp [QutritCircuit.mapWires]

/-- `QutritCircuit.mapWires` preserves `IsOver`. -/
theorem QutritCircuit.IsOver.mapWires {n m : ℕ} {G : GateSet} {C : QutritCircuit n}
    (hC : QutritCircuit.IsOver G C) (emb : Fin n ↪ Fin m) :
    QutritCircuit.IsOver G (QutritCircuit.mapWires emb C) := by
  intro g hg
  simp only [QutritCircuit.mapWires, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact hC g₀ hg₀

/-- `QutritCircuit.IsOver` for concatenation. -/
theorem QutritCircuit.IsOver.append {n : ℕ} {G : GateSet} {C₁ C₂ : QutritCircuit n}
    (h₁ : QutritCircuit.IsOver G C₁) (h₂ : QutritCircuit.IsOver G C₂) :
    QutritCircuit.IsOver G (C₁ ++ C₂) := fun g hg ↦ by
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

/-- `QutritCircuit.IsOver` is monotone in the gate set. -/
theorem QutritCircuit.IsOver.mono {n : ℕ} {G₁ G₂ : GateSet} {C : QutritCircuit n}
    (hG : G₁ ⊆ G₂) (hC : QutritCircuit.IsOver G₁ C) : QutritCircuit.IsOver G₂ C :=
  fun g hg ↦ hG (hC g hg)

/-- `QutritCircuit.mapWires` places the whole circuit's matrix onto `emb`. -/
theorem QutritCircuit.matrix_mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (C : QutritCircuit n) :
    QutritCircuit.matrix (QutritCircuit.mapWires emb C) =
      placeQutrit (QutritCircuit.matrix C) emb := by
  induction C with
  | nil => simp [QutritCircuit.mapWires]
  | cons g gs ih =>
    simp only [QutritCircuit.mapWires, List.map_cons, QutritCircuit.matrix, List.prod_cons]
    change (g.mapWires emb).matrix * QutritCircuit.matrix (QutritCircuit.mapWires emb gs) =
      placeQutrit (g.matrix * QutritCircuit.matrix gs) emb
    rw [ih, placeQutrit_mul]
    congr 1
    exact (placeQutrit_placeQutrit _ g.wires emb).symm

/-- Every qutrit circuit denotes a unitary matrix. -/
theorem QutritCircuit.matrix_mem_unitaryGroup {n : ℕ} (C : QutritCircuit n) :
    QutritCircuit.matrix C ∈ Matrix.unitaryGroup (Fin n → ZMod 3) ℂ := by
  induction C with
  | nil => simp
  | cons g gs ih =>
    simp only [QutritCircuit.matrix, List.map_cons, List.prod_cons]
    exact mul_mem (placeQutrit_mem_unitaryGroup g.gate.2 g.wires) ih

/-- If every gate in `G` has entries in `localizedCyclotomic r`, then so does any circuit over
`G`. -/
theorem QutritCircuit.entries_mem_localizedCyclotomic {n r : ℕ} {G : GateSet}
    (hG : ∀ p ∈ G, ∀ a b, (p.2 : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ) a b ∈
      localizedCyclotomic r)
    {C : QutritCircuit n} (hC : QutritCircuit.IsOver G C) (x y : Fin n → ZMod 3) :
    QutritCircuit.matrix C x y ∈ localizedCyclotomic r := by
  induction C generalizing x y with
  | nil =>
    rw [QutritCircuit.matrix_nil]
    by_cases h : x = y <;> simp [Matrix.one_apply, h]
  | cons g gs ih =>
    have hg : g.IsOver G := hC g (by simp)
    have hgs : QutritCircuit.IsOver G gs := fun g' hg' ↦ hC g' (by simp [hg'])
    change (g.matrix * QutritCircuit.matrix gs) x y ∈ localizedCyclotomic r
    rw [Matrix.mul_apply]
    exact sum_mem fun z _ ↦ mul_mem
      (placeQutrit_mem_localizedCyclotomic (hG ⟨g.arity, g.gate⟩ hg) g.wires x z)
      (ih hgs z y)

/-! ### Borrowed-Ancilla and Fresh-Ancilla Representations -/

/-- A circuit `C` on `n + a` qutrits represents `U` using `a` borrowed ancillae iff
`C.matrix = U ⊗ I_{3^a}`. -/
def CircuitRepresentsBorrowed {n a : ℕ} (C : QutritCircuit (n + a))
    (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) : Prop :=
  QutritCircuit.matrix C = placeQutrit (toTritMatrix U) (Fin.castAddEmb a)

/-- `U` is representable over gate set `G` using `a` borrowed ancillae. -/
def RepresentsBorrowed (G : GateSet) (n a : ℕ)
    (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) : Prop :=
  ∃ C : QutritCircuit (n + a), QutritCircuit.IsOver G C ∧ CircuitRepresentsBorrowed C U

/-- A circuit `C` on `n + a` qutrits represents `U` using `a` fresh (`|0⟩`) ancillae iff
`C (|y⟩ ⊗ |0^a⟩) = (U |y⟩) ⊗ |0^a⟩` for every computational basis state `|y⟩`. -/
def CircuitRepresentsFresh {n a : ℕ} (C : QutritCircuit (n + a))
    (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) : Prop :=
  ∀ (x : Fin n → ZMod 3) (w : Fin a → ZMod 3) (y : Fin n → ZMod 3),
    QutritCircuit.matrix C (Fin.append x w) (Fin.append y (fun _ ↦ 0)) =
      if w = fun _ ↦ 0 then toTritMatrix U x y else 0

/-- `U` is representable over gate set `G` using `a` fresh (`|0⟩`) ancillae. -/
def RepresentsFresh (G : GateSet) (n a : ℕ)
    (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) : Prop :=
  ∃ C : QutritCircuit (n + a), QutritCircuit.IsOver G C ∧ CircuitRepresentsFresh C U

/-- Characterization of `CircuitRepresentsBorrowed`. -/
theorem circuitRepresentsBorrowed_iff {n a : ℕ} {C : QutritCircuit (n + a)}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ} :
    CircuitRepresentsBorrowed C U ↔
      QutritCircuit.matrix C = placeQutrit (toTritMatrix U) (Fin.castAddEmb a) := by
  rw [CircuitRepresentsBorrowed]

/-- Characterization of `RepresentsBorrowed`. -/
theorem representsBorrowed_iff {G : GateSet} {n a : ℕ}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ} :
    RepresentsBorrowed G n a U ↔
      ∃ C : QutritCircuit (n + a), QutritCircuit.IsOver G C ∧ CircuitRepresentsBorrowed C U := by
  rw [RepresentsBorrowed]

/-- Characterization of `CircuitRepresentsFresh`. -/
theorem circuitRepresentsFresh_iff {n a : ℕ} {C : QutritCircuit (n + a)}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ} :
    CircuitRepresentsFresh C U ↔
      ∀ (x : Fin n → ZMod 3) (w : Fin a → ZMod 3) (y : Fin n → ZMod 3),
        QutritCircuit.matrix C (Fin.append x w) (Fin.append y (fun _ ↦ 0)) =
          if w = fun _ ↦ 0 then toTritMatrix U x y else 0 := by
  rw [CircuitRepresentsFresh]

/-- Characterization of `RepresentsFresh`. -/
theorem representsFresh_iff {G : GateSet} {n a : ℕ}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ} :
    RepresentsFresh G n a U ↔
      ∃ C : QutritCircuit (n + a), QutritCircuit.IsOver G C ∧ CircuitRepresentsFresh C U := by
  rw [RepresentsFresh]

/-- Vector characterization of `CircuitRepresentsBorrowed`:
`C_fin (|u⟩ ⊗ |w⟩) = (U |u⟩) ⊗ |w⟩` for all `|u⟩ ∈ ℂ^{3^n}` and `|w⟩ ∈ ℂ^{3^a}`. -/
theorem circuitRepresentsBorrowed_iff_mulVec {n a : ℕ} (C : QutritCircuit (n + a))
    (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) :
    CircuitRepresentsBorrowed C U ↔
      ∀ (u : Fin (3 ^ n) → ℂ) (w : Fin (3 ^ a) → ℂ) (idx : Fin (3 ^ n * 3 ^ a)),
        ((ofTritMatrix (QutritCircuit.matrix C)).submatrix
            (Fin.cast (pow_add 3 n a).symm) (Fin.cast (pow_add 3 n a).symm) *ᵥ
            vecTensor u w) idx =
          vecTensor (U *ᵥ u) w idx := by
  have hM : (ofTritMatrix (placeQutrit (toTritMatrix U) (Fin.castAddEmb a))).submatrix
      (Fin.cast (pow_add 3 n a).symm) (Fin.cast (pow_add 3 n a).symm) =
      matTensor U (1 : Matrix (Fin (3 ^ a)) (Fin (3 ^ a)) ℂ) := by
    ext idx₁ idx₂
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
    have heq : ∀ (p : Fin (3 ^ n)) (q : Fin (3 ^ a)),
        (tritEquiv (n + a)).symm (Fin.cast (pow_add 3 n a).symm (finProdFinEquiv (p, q))) =
          Fin.append ((tritEquiv n).symm p) ((tritEquiv a).symm q) := fun p q ↦ by
      apply (tritEquiv (n + a)).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.cast_injective (pow_add 3 n a)
      rw [cast_tritEquiv_append, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Fin.cast_cast, Fin.cast_eq_self]
    simp only [Matrix.submatrix_apply, ofTritMatrix_apply, heq,
      placeQutrit_castAddEmb_append, toTritMatrix_apply, Equiv.apply_symm_apply, matTensor_apply,
      Matrix.one_apply]
    by_cases h : i₂ = j₂ <;> simp [h]
  constructor
  · intro hC u w idx
    rw [CircuitRepresentsBorrowed] at hC
    rw [hC, hM, matTensor_mulVec_vecTensor, Matrix.one_mulVec]
  · intro hvec
    have hmat : (ofTritMatrix (QutritCircuit.matrix C)).submatrix
        (Fin.cast (pow_add 3 n a).symm) (Fin.cast (pow_add 3 n a).symm) =
        matTensor U (1 : Matrix (Fin (3 ^ a)) (Fin (3 ^ a)) ℂ) := by
      ext idx₁ idx₂
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
      have h1 := hvec (Pi.single j₁ 1) (Pi.single j₂ 1) (finProdFinEquiv (i₁, i₂))
      have hvt : vecTensor (Pi.single j₁ (1 : ℂ)) (Pi.single j₂ (1 : ℂ)) =
          Pi.single (finProdFinEquiv (j₁, j₂)) 1 := by
        ext k
        obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective k
        rw [vecTensor_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
        by_cases h₁ : a₁ = j₁ <;> by_cases h₂ : a₂ = j₂ <;> simp [h₁, h₂]
      have hmv : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (r c : Fin m),
          (M *ᵥ Pi.single c 1) r = M r c := fun M r c ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hvt, hmv, vecTensor_apply, hmv, Pi.single_apply] at h1
      rw [h1, matTensor_apply, Matrix.one_apply]
    rw [CircuitRepresentsBorrowed, ← toTritMatrix_ofTritMatrix (QutritCircuit.matrix C),
      ← toTritMatrix_ofTritMatrix (placeQutrit (toTritMatrix U) (Fin.castAddEmb a))]
    congr 1
    ext i j
    have := congrFun (congrFun (hmat.trans hM.symm) (Fin.cast (pow_add 3 n a) i))
      (Fin.cast (pow_add 3 n a) j)
    simpa [Matrix.submatrix_apply] using this

/-- Vector characterization of `CircuitRepresentsFresh`:
`C_fin (|u⟩ ⊗ |0^a⟩) = (U |u⟩) ⊗ |0^a⟩` for all `|u⟩ ∈ ℂ^{3^n}`. -/
theorem circuitRepresentsFresh_iff_mulVec {n a : ℕ} (C : QutritCircuit (n + a))
    (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ) :
    CircuitRepresentsFresh C U ↔
      ∀ (u : Fin (3 ^ n) → ℂ) (idx : Fin (3 ^ n * 3 ^ a)),
        ((ofTritMatrix (QutritCircuit.matrix C)).submatrix
            (Fin.cast (pow_add 3 n a).symm) (Fin.cast (pow_add 3 n a).symm) *ᵥ
            vecTensor u (Pi.single ⟨0, by positivity⟩ 1)) idx =
          vecTensor (U *ᵥ u) (Pi.single ⟨0, by positivity⟩ 1) idx := by
  let z0 : Fin (3 ^ a) := ⟨0, by positivity⟩
  let e0 : Fin (3 ^ a) → ℂ := Pi.single z0 (1 : ℂ)
  have hzero : (tritEquiv a).symm z0 = fun _ ↦ 0 := by
    apply (tritEquiv a).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (tritEquiv_zero_vec a).symm
  have hpair : ∀ (p : Fin (3 ^ n)) (q : Fin (3 ^ a)),
      (tritEquiv (n + a)).symm (Fin.cast (pow_add 3 n a).symm (finProdFinEquiv (p, q))) =
        Fin.append ((tritEquiv n).symm p) ((tritEquiv a).symm q) := fun p q ↦ by
    apply (tritEquiv (n + a)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.cast_injective (pow_add 3 n a)
    rw [cast_tritEquiv_append, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Fin.cast_cast, Fin.cast_eq_self]
  constructor
  · intro hC u idx
    rw [CircuitRepresentsFresh] at hC
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective idx
    change ((ofTritMatrix (QutritCircuit.matrix C)).submatrix
        (Fin.cast (pow_add 3 n a).symm) (Fin.cast (pow_add 3 n a).symm) *ᵥ
        vecTensor u e0) (finProdFinEquiv (i₁, i₂)) =
      vecTensor (U *ᵥ u) e0 (finProdFinEquiv (i₁, i₂))
    rw [vecTensor_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, ofTritMatrix_apply, hpair, vecTensor_apply]
    have hsum : ∀ j₁ : Fin (3 ^ n),
        (∑ j₂ : Fin (3 ^ a),
          QutritCircuit.matrix C
            (Fin.append ((tritEquiv n).symm i₁) ((tritEquiv a).symm i₂))
            (Fin.append ((tritEquiv n).symm j₁) ((tritEquiv a).symm j₂)) *
            (u j₁ * e0 j₂)) =
        QutritCircuit.matrix C
          (Fin.append ((tritEquiv n).symm i₁) ((tritEquiv a).symm i₂))
          (Fin.append ((tritEquiv n).symm j₁) (fun _ ↦ 0)) * u j₁ := fun j₁ ↦ by
      rw [Finset.sum_eq_single z0]
      · rw [hzero]; dsimp only [e0]; rw [Pi.single_eq_same, mul_one]
      · intro j₂ _ hj₂; dsimp only [e0]; rw [Pi.single_eq_of_ne hj₂, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum, hC]
    by_cases hi₂ : i₂ = z0
    · subst hi₂
      simp only [hzero, ↓reduceIte, toTritMatrix_apply, Equiv.apply_symm_apply]
      dsimp only [e0]; rw [Pi.single_eq_same, mul_one, Matrix.mulVec, dotProduct]
    · have hne : (tritEquiv a).symm i₂ ≠ fun _ ↦ 0 := fun heq ↦
        hi₂ (by rw [← hzero] at heq; exact (tritEquiv a).symm.injective heq)
      dsimp only [e0]
      rw [Pi.single_eq_of_ne hi₂, mul_zero]
      simp [hne]
  · intro hvec x w y
    have h1 := hvec (Pi.single (tritEquiv n y) 1) (finProdFinEquiv (tritEquiv n x, tritEquiv a w))
    have hvt : vecTensor (Pi.single (tritEquiv n y) (1 : ℂ)) e0 =
        Pi.single (finProdFinEquiv (tritEquiv n y, z0)) 1 := by
      ext k
      obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective k
      rw [vecTensor_apply]
      dsimp only [e0]
      rw [Pi.single_apply, Pi.single_apply, Pi.single_apply]
      by_cases h₁ : a₁ = tritEquiv n y <;> by_cases h₂ : a₂ = z0 <;> simp [h₁, h₂]
    have hmv : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (r c : Fin m),
        (M *ᵥ Pi.single c 1) r = M r c := fun M r c ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ((ofTritMatrix (QutritCircuit.matrix C)).submatrix
        (Fin.cast (pow_add 3 n a).symm) (Fin.cast (pow_add 3 n a).symm) *ᵥ
        vecTensor (Pi.single (tritEquiv n y) 1) e0)
        (finProdFinEquiv (tritEquiv n x, tritEquiv a w)) =
      vecTensor (U *ᵥ Pi.single (tritEquiv n y) 1) e0
        (finProdFinEquiv (tritEquiv n x, tritEquiv a w)) at h1
    rw [hvt, hmv, Matrix.submatrix_apply, ofTritMatrix_apply, hpair, hpair, hzero,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      vecTensor_apply, hmv] at h1
    rw [h1, toTritMatrix_apply]
    dsimp only [e0]
    by_cases hw : w = fun _ ↦ 0
    · subst hw
      have h0 : tritEquiv a (fun _ ↦ 0) = z0 := Fin.ext (tritEquiv_zero_vec a)
      rw [h0, Pi.single_eq_same, mul_one]; simp
    · have hne : tritEquiv a w ≠ z0 := fun heq ↦
        hw (by rw [← hzero, ← heq, Equiv.symm_apply_apply])
      rw [Pi.single_eq_of_ne hne, mul_zero]; simp [hw]

/-- Every borrowed-ancilla representation is in particular a fresh-ancilla representation. -/
theorem CircuitRepresentsBorrowed.toFresh {n a : ℕ} {C : QutritCircuit (n + a)}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (hC : CircuitRepresentsBorrowed C U) : CircuitRepresentsFresh C U := by
  intro x w y
  rw [hC, placeQutrit_castAddEmb_append]

/-- Every borrowed-ancilla representation yields a fresh-ancilla representation. -/
theorem RepresentsBorrowed.toFresh {G : GateSet} {n a : ℕ}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (h : RepresentsBorrowed G n a U) : RepresentsFresh G n a U :=
  let ⟨C, hG, hC⟩ := h; ⟨C, hG, hC.toFresh⟩

/-- Sequential composition of borrowed-ancilla representations multiplies matrices. -/
theorem CircuitRepresentsBorrowed.mul {n a : ℕ} {C₁ C₂ : QutritCircuit (n + a)}
    {U₁ U₂ : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (h₁ : CircuitRepresentsBorrowed C₁ U₁) (h₂ : CircuitRepresentsBorrowed C₂ U₂) :
    CircuitRepresentsBorrowed (C₁ ++ C₂) (U₁ * U₂) := by
  rw [CircuitRepresentsBorrowed, QutritCircuit.matrix_append, h₁, h₂, ← placeQutrit_mul,
    toTritMatrix_mul]

/-- Sequential composition of fresh-ancilla representations multiplies matrices. -/
theorem CircuitRepresentsFresh.mul {n a : ℕ} {C₁ C₂ : QutritCircuit (n + a)}
    {U₁ U₂ : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (h₁ : CircuitRepresentsFresh C₁ U₁) (h₂ : CircuitRepresentsFresh C₂ U₂) :
    CircuitRepresentsFresh (C₁ ++ C₂) (U₁ * U₂) := by
  rw [CircuitRepresentsFresh] at h₁ h₂ ⊢
  intro x w y
  rw [QutritCircuit.matrix_append, Matrix.mul_apply, ← Equiv.sum_comp (splitTritEquiv n a),
    Fintype.sum_prod_type]
  simp only [splitTritEquiv, Equiv.coe_fn_mk]
  have hsum : ∀ z : Fin n → ZMod 3,
      (∑ u : Fin a → ZMod 3,
        QutritCircuit.matrix C₁ (Fin.append x w) (Fin.append z u) *
          QutritCircuit.matrix C₂ (Fin.append z u) (Fin.append y (fun _ ↦ 0))) =
      QutritCircuit.matrix C₁ (Fin.append x w) (Fin.append z (fun _ ↦ 0)) *
        toTritMatrix U₂ z y := fun z ↦ by
    rw [Finset.sum_eq_single (fun _ ↦ (0 : ZMod 3))]
    · rw [h₂]; simp
    · intro u _ hu; rw [h₂]; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum, h₁]
  by_cases hw : w = fun _ ↦ 0
  · subst hw; simp only [↓reduceIte, toTritMatrix_mul, Matrix.mul_apply]
  · simp [hw]

/-- Empty circuit represents the identity with any number of borrowed ancillae. -/
theorem circuitRepresentsBorrowed_one (n a : ℕ) :
    CircuitRepresentsBorrowed ([] : QutritCircuit (n + a)) 1 := by
  rw [CircuitRepresentsBorrowed, QutritCircuit.matrix_nil, toTritMatrix_one, placeQutrit_one]

/-- Padding a borrowed-ancilla circuit with extra ancillae (`a ≤ b`). -/
theorem CircuitRepresentsBorrowed.pad {n a b : ℕ} (hab : a ≤ b) {C : QutritCircuit (n + a)}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (hC : CircuitRepresentsBorrowed C U) :
    CircuitRepresentsBorrowed
      (QutritCircuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left hab n)) C) U := by
  rw [CircuitRepresentsBorrowed, QutritCircuit.matrix_mapWires, hC, placeQutrit_placeQutrit]
  congr 1

/-- Padding a fresh-ancilla circuit with extra fresh ancillae (`a ≤ b`). -/
theorem CircuitRepresentsFresh.pad {n a b : ℕ} (hab : a ≤ b) {C : QutritCircuit (n + a)}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (hC : CircuitRepresentsFresh C U) :
    CircuitRepresentsFresh
      (QutritCircuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left hab n)) C) U := by
  intro x w y
  rw [QutritCircuit.matrix_mapWires, placeQutrit_apply]
  have hcomp₁ : Fin.append x w ∘ Fin.castLEEmb (Nat.add_le_add_left hab n) =
      Fin.append x (fun j : Fin a ↦ w (Fin.castLE hab j)) := by
    ext k; simp only [Function.comp_apply, Fin.castLEEmb_apply]
    by_cases hk : k.1 < n
    · rw [append_apply_lt x w (by simp only [Fin.val_castLE]; exact hk),
        append_apply_lt x _ hk]; rfl
    · rw [append_apply_ge x w (by simp only [Fin.val_castLE]; exact hk),
        append_apply_ge x _ hk]; rfl
  have hcomp₂ : Fin.append y (fun _ : Fin b ↦ (0 : ZMod 3)) ∘
      Fin.castLEEmb (Nat.add_le_add_left hab n) =
      Fin.append y (fun _ : Fin a ↦ (0 : ZMod 3)) := by
    ext k; simp only [Function.comp_apply, Fin.castLEEmb_apply]
    by_cases hk : k.1 < n
    · rw [append_apply_lt y _ (by simp only [Fin.val_castLE]; exact hk),
        append_apply_lt y _ hk]; rfl
    · rw [append_apply_ge y _ (by simp only [Fin.val_castLE]; exact hk),
        append_apply_ge y _ hk]
  by_cases htail : ∀ j : Fin b, a ≤ j.1 → w j = 0
  · have hrest : ∀ i : Fin (n + b),
        (∀ k : Fin (n + a), Fin.castLEEmb (Nat.add_le_add_left hab n) k ≠ i) →
        Fin.append x w i = Fin.append y (fun _ ↦ 0) i := by
      intro i hi
      have hge : n + a ≤ i.1 := by
        by_contra hlt; exact hi ⟨i.1, by omega⟩ (Fin.ext rfl)
      have hnotn : ¬ i.1 < n := by omega
      rw [append_apply_ge x w hnotn, append_apply_ge y _ hnotn]
      exact htail ⟨i.1 - n, by omega⟩ (by dsimp; omega)
    have hiff : (fun j : Fin a ↦ w (Fin.castLE hab j)) = (fun _ ↦ 0) ↔ w = fun _ ↦ 0 := by
      constructor
      · intro h; ext j
        by_cases hj : j.1 < a
        · exact congrFun h ⟨j.1, hj⟩
        · exact htail j (by omega)
      · rintro rfl; rfl
    split_ifs with hw
    · rw [hcomp₁, hcomp₂, hC]; simp only [hiff.mpr hw, ↓reduceIte]
    · rw [hcomp₁, hcomp₂, hC]; simp only [mt hiff.mp hw, ↓reduceIte]
  · have hnotrest : ¬ ∀ i : Fin (n + b),
        (∀ k : Fin (n + a), Fin.castLEEmb (Nat.add_le_add_left hab n) k ≠ i) →
        Fin.append x w i = Fin.append y (fun _ ↦ 0) i := by
      intro hall; apply htail; intro j hj
      have hnot : ∀ k : Fin (n + a),
          Fin.castLEEmb (Nat.add_le_add_left hab n) k ≠ Fin.natAdd n j := fun k hk ↦ by
        have := congrArg Fin.val hk
        simp only [Fin.castLEEmb_apply, Fin.val_castLE, Fin.val_natAdd] at this; omega
      simpa [Fin.append_right] using hall (Fin.natAdd n j) hnot
    have hne : w ≠ fun _ ↦ 0 := fun hw ↦ htail fun j _ ↦ by simp [hw]
    split_ifs; rfl

/-- `RepresentsBorrowed` is monotone in the ancilla count. -/
theorem RepresentsBorrowed.pad {G : GateSet} {n a b : ℕ} (hab : a ≤ b)
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (h : RepresentsBorrowed G n a U) : RepresentsBorrowed G n b U :=
  let ⟨C, hG, hC⟩ := h
  ⟨QutritCircuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left hab n)) C,
    hG.mapWires _, hC.pad hab⟩

/-- `RepresentsFresh` is monotone in the ancilla count. -/
theorem RepresentsFresh.pad {G : GateSet} {n a b : ℕ} (hab : a ≤ b)
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (h : RepresentsFresh G n a U) : RepresentsFresh G n b U :=
  let ⟨C, hG, hC⟩ := h
  ⟨QutritCircuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left hab n)) C,
    hG.mapWires _, hC.pad hab⟩

/-- `RepresentsBorrowed` is monotone in the gate set. -/
theorem RepresentsBorrowed.mono {G₁ G₂ : GateSet} (hG : G₁ ⊆ G₂) {n a : ℕ}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (h : RepresentsBorrowed G₁ n a U) : RepresentsBorrowed G₂ n a U :=
  let ⟨C, hC_G, hC⟩ := h; ⟨C, hC_G.mono hG, hC⟩

/-- `RepresentsFresh` is monotone in the gate set. -/
theorem RepresentsFresh.mono {G₁ G₂ : GateSet} (hG : G₁ ⊆ G₂) {n a : ℕ}
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (h : RepresentsFresh G₁ n a U) : RepresentsFresh G₂ n a U :=
  let ⟨C, hC_G, hC⟩ := h; ⟨C, hC_G.mono hG, hC⟩

/-- Embedding a borrowed-ancilla circuit `C` representing `U` on `m + a` wires along any wire
injection `emb : Fin (m + a) ↪ Fin N` places `toTritMatrix U` on `(castAddEmb a).trans emb`. -/
theorem CircuitRepresentsBorrowed.matrix_mapWires {m a N : ℕ} {C : QutritCircuit (m + a)}
    {U : Matrix (Fin (3 ^ m)) (Fin (3 ^ m)) ℂ}
    (hC : CircuitRepresentsBorrowed C U) (emb : Fin (m + a) ↪ Fin N) :
    QutritCircuit.matrix (QutritCircuit.mapWires emb C) =
      placeQutrit (toTritMatrix U) ((Fin.castAddEmb a).trans emb) := by
  rw [QutritCircuit.matrix_mapWires, hC, placeQutrit_placeQutrit]

end

end Papers.arxiv_2405_08136
