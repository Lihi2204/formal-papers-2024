module

public import Papers.arxiv_2407_14858.Algorithm1Star
public import Papers.arxiv_2407_14858.OrthogonalTQuasigroups

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Worked Example of Algorithm 1* over $\mathbb{Z}_{313}$

Formalizes Example 2.1 of Malyutina, Popov, and Shcherbacov (`arXiv:2407.14858v1`) over the
prime cyclic group $\mathbb{Z}_{313}$:
- constructs all six translation $T$-quasigroups `g₁, ..., g₆` and verifies their exact
  parastrophe formulas `(13)` and `(23)`;
- constructs all three orthogonal parastrophic $T$-quasigroup pairs `F₁, F₂, F₃`, verifies
  orthogonality via Corollary 1.1, and proves their exact inverse affine maps `F₁⁻¹, F₂⁻¹, F₃⁻¹`;
- instantiates `Algorithm1StarParams (ZMod 313) 3` with leaders `(110, 210)` and exponents
  `(3, 1, 2), (1, 3, 2), (3, 2, 1)`, verifying every intermediate step and full round-trip
  encryption/decryption between plaintext `(56, 43, 105, 59, 61, 19)` and ciphertext
  `(130, 44, 152, 282, 115, 118)`.

## Main declarations

- `instFactPrime313`: primality witness `Fact (Nat.Prime 313)`.
- `zmod313Quasigroup`: quasigroup structure on `ZMod 313` with `x * y = k * x + m * y + c`
  (`k, m ≠ 0`).
- `g1Op`, `g2Op`, `g3Op`, `g4Op`, `g5Op`, `g6Op` and `g1_parastrophe_p13`, `g2_parastrophe_p23`,
  `g3_parastrophe_p23`, `g4_parastrophe_p13`, `g5_parastrophe_p13`, `g6_parastrophe_p23`:
  the six translation $T$-quasigroups and their inverse parastrophes.
- `f1Perm`, `f2Perm`, `f3Perm`, `f1_orthogonal`, `f2_orthogonal`, `f3_orthogonal`,
  `f1Perm_symm_apply`, `f2Perm_symm_apply`, `f3Perm_symm_apply`: the three orthogonal
  parastrophic $T$-quasigroup permutations and their explicit inverses.
- `example313Params`, `example313Plaintext`, `example313Ciphertext`,
  `example313_step1_encrypt`, `example313_step2_encrypt`, `example313_step3_encrypt`,
  `example313_encrypt_eq`, `example313_decrypt_eq`: complete verification of Example 2.1.

## Source correspondence

`main.tex` (`arXiv:2407.14858v1`):
- Example 2.1 (`main.tex:312-641`): all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14858

/-! ### Prime Modulus $\mathbb{Z}_{313}$ and Affine Quasigroup Transport -/

/-- Primality of `313`. -/
instance instFactPrime313 : Fact (Nat.Prime 313) :=
  ⟨by norm_num⟩

/-- Quasigroup structure on `ZMod 313` with multiplication `x * y = k * x + m * y + c` for
nonzero `k, m : ZMod 313`. -/
@[instance_reducible]
def zmod313Quasigroup (k : ZMod 313) (hk : k ≠ 0) (m : ZMod 313) (hm : m ≠ 0) (c : ZMod 313) :
    Quasigroup (ZMod 313) where
  mul x y := k * x + m * y + c
  ldiv x z := m⁻¹ * (z - k * x - c)
  rdiv z y := k⁻¹ * (z - m * y - c)
  mul_ldiv_cancel x z := by
    change k * x + m * (m⁻¹ * (z - k * x - c)) + c = z
    rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    ring
  ldiv_mul_cancel x y := by
    change m⁻¹ * (k * x + m * y + c - k * x - c) = y
    have hsub : k * x + m * y + c - k * x - c = m * y := by ring
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  rdiv_mul_cancel z y := by
    change k * (k⁻¹ * (z - m * y - c)) + m * y + c = z
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    ring
  mul_rdiv_cancel x y := by
    change k⁻¹ * (k * x + m * y + c - m * y - c) = x
    have hsub : k * x + m * y + c - m * y - c = k * x := by ring
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

private theorem zmod313_rdiv_eq (k m c ik b d : ZMod 313)
    (hinv : k * ik = 1) (hb : -(ik * m) = b) (hd : -(ik * c) = d) (x y : ZMod 313) :
    k⁻¹ * (x - m * y - c) = ik * x + b * y + d := by
  rw [inv_eq_of_mul_eq_one_right hinv, ← hb, ← hd]
  ring

private theorem zmod313_ldiv_eq (k m c im a d : ZMod 313)
    (hinv : m * im = 1) (ha : -(im * k) = a) (hd : -(im * c) = d) (x y : ZMod 313) :
    m⁻¹ * (y - k * x - c) = a * x + im * y + d := by
  rw [inv_eq_of_mul_eq_one_right hinv, ← ha, ← hd]
  ring

private theorem zmod313_affine_comp
    (a₁ b₁ c₁ a₂ b₂ c₂ ia₁ ib₁ ic₁ ia₂ ib₂ ic₂ : ZMod 313)
    (h11 : ia₁ * a₁ + ib₁ * a₂ = 1) (h12 : ia₁ * b₁ + ib₁ * b₂ = 0)
    (h13 : ia₁ * c₁ + ib₁ * c₂ + ic₁ = 0)
    (h21 : ia₂ * a₁ + ib₂ * a₂ = 0) (h22 : ia₂ * b₁ + ib₂ * b₂ = 1)
    (h23 : ia₂ * c₁ + ib₂ * c₂ + ic₂ = 0)
    (p : ZMod 313 × ZMod 313) :
    (ia₁ * (a₁ * p.1 + b₁ * p.2 + c₁) + ib₁ * (a₂ * p.1 + b₂ * p.2 + c₂) + ic₁,
     ia₂ * (a₁ * p.1 + b₁ * p.2 + c₁) + ib₂ * (a₂ * p.1 + b₂ * p.2 + c₂) + ic₂) = p := by
  ext <;> dsimp only
  · calc ia₁ * (a₁ * p.1 + b₁ * p.2 + c₁) + ib₁ * (a₂ * p.1 + b₂ * p.2 + c₂) + ic₁
        = (ia₁ * a₁ + ib₁ * a₂) * p.1 + (ia₁ * b₁ + ib₁ * b₂) * p.2 +
            (ia₁ * c₁ + ib₁ * c₂ + ic₁) := by ring
      _ = 1 * p.1 + 0 * p.2 + 0 := by rw [h11, h12, h13]
      _ = p.1 := by ring
  · calc ia₂ * (a₁ * p.1 + b₁ * p.2 + c₁) + ib₂ * (a₂ * p.1 + b₂ * p.2 + c₂) + ic₂
        = (ia₂ * a₁ + ib₂ * a₂) * p.1 + (ia₂ * b₁ + ib₂ * b₂) * p.2 +
            (ia₂ * c₁ + ib₂ * c₂ + ic₂) := by ring
      _ = 0 * p.1 + 1 * p.2 + 0 := by rw [h21, h22, h23]
      _ = p.2 := by ring

/-- First translation $T$-quasigroup `g₁(x, y) = 25x + 37y + 11` on `ZMod 313`. -/
@[instance_reducible]
def g1Op : Quasigroup (ZMod 313) := zmod313Quasigroup 25 (by decide) 37 (by decide) 11

/-- Second translation $T$-quasigroup `g₂(x, y) = 75x + 39y + 100` on `ZMod 313`. -/
@[instance_reducible]
def g2Op : Quasigroup (ZMod 313) := zmod313Quasigroup 75 (by decide) 39 (by decide) 100

/-- Third translation $T$-quasigroup `g₃(x, y) = 127x + 213y + 19` on `ZMod 313`. -/
@[instance_reducible]
def g3Op : Quasigroup (ZMod 313) := zmod313Quasigroup 127 (by decide) 213 (by decide) 19

/-- Fourth translation $T$-quasigroup `g₄(x, y) = 151x + 301y + 199` on `ZMod 313`. -/
@[instance_reducible]
def g4Op : Quasigroup (ZMod 313) := zmod313Quasigroup 151 (by decide) 301 (by decide) 199

/-- Fifth translation $T$-quasigroup `g₅(x, y) = 213x + 3y + 9` on `ZMod 313`. -/
@[instance_reducible]
def g5Op : Quasigroup (ZMod 313) := zmod313Quasigroup 213 (by decide) 3 (by decide) 9

/-- Sixth translation $T$-quasigroup `g₆(x, y) = 303x + 200y + 99` on `ZMod 313`. -/
@[instance_reducible]
def g6Op : Quasigroup (ZMod 313) := zmod313Quasigroup 303 (by decide) 200 (by decide) 99

/-- Exact `(13)`-parastrophe formula for `g₁`: `x *^{(13)} y = 288 * x + 299 * y + 275`. -/
theorem g1_parastrophe_p13 (x y : ZMod 313) :
    @parastropheOp (ZMod 313) g1Op .p13 x y = 288 * x + 299 * y + 275 :=
  zmod313_rdiv_eq 25 37 11 288 299 275 (by decide) (by decide) (by decide) x y

/-- Exact `(23)`-parastrophe formula for `g₂`: `x ∘^{(23)} y = 287 * x + 305 * y + 174`. -/
theorem g2_parastrophe_p23 (x y : ZMod 313) :
    @parastropheOp (ZMod 313) g2Op .p23 x y = 287 * x + 305 * y + 174 :=
  zmod313_ldiv_eq 75 39 100 305 287 174 (by decide) (by decide) (by decide) x y

/-- Exact `(23)`-parastrophe formula for `g₃`: `x ⋆^{(23)} y = 67 * x + 241 * y + 116`. -/
theorem g3_parastrophe_p23 (x y : ZMod 313) :
    @parastropheOp (ZMod 313) g3Op .p23 x y = 67 * x + 241 * y + 116 :=
  zmod313_ldiv_eq 127 213 19 241 67 116 (by decide) (by decide) (by decide) x y

/-- Exact `(13)`-parastrophe formula for `g₄`: `x ⋄^{(13)} y = 199 * x + 197 * y + 150`. -/
theorem g4_parastrophe_p13 (x y : ZMod 313) :
    @parastropheOp (ZMod 313) g4Op .p13 x y = 199 * x + 197 * y + 150 :=
  zmod313_rdiv_eq 151 301 199 199 197 150 (by decide) (by decide) (by decide) x y

/-- Exact `(13)`-parastrophe formula for `g₅`: `x ⊙^{(13)} y = 241 * x + 216 * y + 22`. -/
theorem g5_parastrophe_p13 (x y : ZMod 313) :
    @parastropheOp (ZMod 313) g5Op .p13 x y = 241 * x + 216 * y + 22 :=
  zmod313_rdiv_eq 213 3 9 241 216 22 (by decide) (by decide) (by decide) x y

/-- Exact `(23)`-parastrophe formula for `g₆`: `x ⊕^{(23)} y = 47 * x + 36 * y + 192`. -/
theorem g6_parastrophe_p23 (x y : ZMod 313) :
    @parastropheOp (ZMod 313) g6Op .p23 x y = 47 * x + 36 * y + 192 :=
  zmod313_ldiv_eq 303 200 99 36 47 192 (by decide) (by decide) (by decide) x y

/-! ### The Three Orthogonal Parastrophic $T$-Quasigroup Pairs `F₁, F₂, F₃` -/

/-- Orthogonality of the first parastrophic $T$-quasigroup pair `(7x + 12y + 13, 182x + 287y + 25)`
via Corollary 1.1 (`main.tex:439-448`). -/
theorem f1_orthogonal :
    let _ := zmodPrimeTQuasigroup (7 : ZMod 313) (by decide) 12 (by decide) 13
    IsOrthogonalBinary
      (fun x y : zmodPrimeTQuasigroup (7 : ZMod 313) (by decide) 12 (by decide) 13 ↦ x * y)
      (parastropheOp .p23) :=
  (corollary_1_1 (7 : ZMod 313) (by decide) 12 (by decide) 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1

/-- First orthogonal-pair permutation `F₁(x, y) = (7x + 12y + 13, 182x + 287y + 25)` with
explicit inverse `F₁⁻¹(a, b) = (86a + 136b + 177, 289a + 25b)`. -/
def f1Perm : Equiv.Perm (ZMod 313 × ZMod 313) where
  toFun p := (7 * p.1 + 12 * p.2 + 13, 182 * p.1 + 287 * p.2 + 25)
  invFun q := (86 * q.1 + 136 * q.2 + 177, 289 * q.1 + 25 * q.2)
  left_inv p := by
    simpa only [add_zero] using zmod313_affine_comp 7 12 13 182 287 25 86 136 177 289 25 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p
  right_inv q := by
    simpa only [add_zero] using zmod313_affine_comp 86 136 177 289 25 0 7 12 13 182 287 25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q

@[simp]
theorem f1Perm_apply (p : ZMod 313 × ZMod 313) :
    f1Perm p = (7 * p.1 + 12 * p.2 + 13, 182 * p.1 + 287 * p.2 + 25) :=
  rfl

@[simp]
theorem f1Perm_symm_apply (q : ZMod 313 × ZMod 313) :
    f1Perm.symm q = (86 * q.1 + 136 * q.2 + 177, 289 * q.1 + 25 * q.2) :=
  rfl

/-- Orthogonality of the second parastrophic $T$-quasigroup pair
`(79x + 113y + 23, 27x + 277y + 202)` via Corollary 1.1 (`main.tex:474-483`). -/
theorem f2_orthogonal :
    let _ := zmodPrimeTQuasigroup (79 : ZMod 313) (by decide) 113 (by decide) 23
    IsOrthogonalBinary
      (fun x y : zmodPrimeTQuasigroup (79 : ZMod 313) (by decide) 113 (by decide) 23 ↦ x * y)
      (parastropheOp .p23) :=
  (corollary_1_1 (79 : ZMod 313) (by decide) 113 (by decide) 23
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1

/-- Second orthogonal-pair permutation `F₂(x, y) = (79x + 113y + 23, 27x + 277y + 202)` with
explicit inverse `F₂⁻¹(a, b) = (216a + 52b + 178, 162a + 152b)`. -/
def f2Perm : Equiv.Perm (ZMod 313 × ZMod 313) where
  toFun p := (79 * p.1 + 113 * p.2 + 23, 27 * p.1 + 277 * p.2 + 202)
  invFun q := (216 * q.1 + 52 * q.2 + 178, 162 * q.1 + 152 * q.2)
  left_inv p := by
    simpa only [add_zero] using zmod313_affine_comp 79 113 23 27 277 202 216 52 178 162 152 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p
  right_inv q := by
    simpa only [add_zero] using zmod313_affine_comp 216 52 178 162 152 0 79 113 23 27 277 202
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q

@[simp]
theorem f2Perm_apply (p : ZMod 313 × ZMod 313) :
    f2Perm p = (79 * p.1 + 113 * p.2 + 23, 27 * p.1 + 277 * p.2 + 202) :=
  rfl

@[simp]
theorem f2Perm_symm_apply (q : ZMod 313 × ZMod 313) :
    f2Perm.symm q = (216 * q.1 + 52 * q.2 + 178, 162 * q.1 + 152 * q.2) :=
  rfl

/-- Orthogonality of the third parastrophic $T$-quasigroup pair
`(81x + 101y + 99, 228x + 134y + 277)` via Corollary 1.1 (`main.tex:509-518`). -/
theorem f3_orthogonal :
    let _ := zmodPrimeTQuasigroup (81 : ZMod 313) (by decide) 101 (by decide) 99
    IsOrthogonalBinary
      (fun x y : zmodPrimeTQuasigroup (81 : ZMod 313) (by decide) 101 (by decide) 99 ↦ x * y)
      (parastropheOp .p13) :=
  (corollary_1_1 (81 : ZMod 313) (by decide) 101 (by decide) 99
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1

/-- Third orthogonal-pair permutation `F₃(x, y) = (81x + 101y + 99, 228x + 134y + 277)` with
explicit inverse `F₃⁻¹(a, b) = (42a + 272b, 50a + 287b + 61)`. -/
def f3Perm : Equiv.Perm (ZMod 313 × ZMod 313) where
  toFun p := (81 * p.1 + 101 * p.2 + 99, 228 * p.1 + 134 * p.2 + 277)
  invFun q := (42 * q.1 + 272 * q.2, 50 * q.1 + 287 * q.2 + 61)
  left_inv p := by
    simpa only [add_zero] using zmod313_affine_comp 81 101 99 228 134 277 42 272 0 50 287 61
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p
  right_inv q := by
    simpa only [add_zero] using zmod313_affine_comp 42 272 0 50 287 61 81 101 99 228 134 277
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q

@[simp]
theorem f3Perm_apply (p : ZMod 313 × ZMod 313) :
    f3Perm p = (81 * p.1 + 101 * p.2 + 99, 228 * p.1 + 134 * p.2 + 277) :=
  rfl

@[simp]
theorem f3Perm_symm_apply (q : ZMod 313 × ZMod 313) :
    f3Perm.symm q = (42 * q.1 + 272 * q.2, 50 * q.1 + 287 * q.2 + 61) :=
  rfl

/-! ### Complete Example 2.1 Instance and Step-by-Step Verification -/

/-- Complete `Algorithm1StarParams (ZMod 313) 3` instantiation for Example 2.1
(`main.tex:312-553`). -/
def example313Params : Algorithm1StarParams (ZMod 313) 3 where
  qOp i := match i.val with
    | 0 => g1Op
    | 1 => g2Op
    | 2 => g3Op
    | 3 => g4Op
    | 4 => g5Op
    | _ => g6Op
  tKind i := match i.val with
    | 0 => .right
    | 1 => .left
    | 2 => .left
    | 3 => .right
    | 4 => .right
    | _ => .left
  roundPerm i := match i.val with
    | 0 => f1Perm
    | 1 => f2Perm
    | _ => f3Perm
  leader1 := 110
  leader2 := 210
  exp1 i := match i.val with
    | 0 => 3
    | 1 => 1
    | _ => 3
  exp2 i := match i.val with
    | 0 => 1
    | 1 => 3
    | _ => 2
  exp3 i := match i.val with
    | 0 => 2
    | 1 => 2
    | _ => 1

/-- Plaintext `(56, 43, 105, 59, 61, 19)` in Example 2.1 (`main.tex:547`). -/
def example313Plaintext (j : Fin 6) : ZMod 313 :=
  match j.val with
  | 0 => 56
  | 1 => 43
  | 2 => 105
  | 3 => 59
  | 4 => 61
  | _ => 19

/-- Ciphertext `(130, 44, 152, 282, 115, 118)` in Example 2.1 (`main.tex:593`). -/
def example313Ciphertext (j : Fin 6) : ZMod 313 :=
  match j.val with
  | 0 => 130
  | 1 => 44
  | 2 => 152
  | 3 => 282
  | 4 => 115
  | _ => 118

private theorem perm_zpow_one_apply {α : Type*} (σ : Equiv.Perm α) (x : α) :
    (σ ^ (1 : ℤ)) x = σ x := by
  simp

private theorem perm_zpow_two_apply {α : Type*} (σ : Equiv.Perm α) (x : α) :
    (σ ^ (2 : ℤ)) x = σ (σ x) := by
  rw [zpow_two, Equiv.Perm.mul_apply]

private theorem perm_zpow_three_apply {α : Type*} (σ : Equiv.Perm α) (x : α) :
    (σ ^ (3 : ℤ)) x = σ (σ (σ x)) := by
  have h3 : (3 : ℤ) = 2 + 1 := rfl
  rw [h3, zpow_add, Equiv.Perm.mul_apply, perm_zpow_two_apply, perm_zpow_one_apply]

private theorem perm_zpow_neg_one_apply {α : Type*} (σ : Equiv.Perm α) (x : α) :
    (σ ^ (-1 : ℤ)) x = σ.symm x := by
  simp

private theorem perm_zpow_neg_two_apply {α : Type*} (σ : Equiv.Perm α) (x : α) :
    (σ ^ (-2 : ℤ)) x = σ.symm (σ.symm x) := by
  have h2 : (-2 : ℤ) = -1 + -1 := rfl
  rw [h2, zpow_add, Equiv.Perm.mul_apply, perm_zpow_neg_one_apply, perm_zpow_neg_one_apply]

private theorem perm_zpow_neg_three_apply {α : Type*} (σ : Equiv.Perm α) (x : α) :
    (σ ^ (-3 : ℤ)) x = σ.symm (σ.symm (σ.symm x)) := by
  have h3 : (-3 : ℤ) = -2 + -1 := rfl
  rw [h3, zpow_add, Equiv.Perm.mul_apply, perm_zpow_neg_two_apply, perm_zpow_neg_one_apply]

/-- Encryption Step 1 of Example 2.1 (`main.tex:556-566`): maps `(56, 43)` with leaders `(110, 210)`
to `(130, 44)`. -/
theorem example313_step1_encrypt :
    example313Params.stepEncrypt 0 (110, 210) (56, 43) = (130, 44) := by
  rw [Algorithm1StarParams.stepEncrypt_def]
  simp only [example313Params, Fin.val_zero]
  rw [perm_zpow_three_apply, perm_zpow_one_apply, perm_zpow_two_apply]
  rfl

/-- Encryption Step 2 of Example 2.1 (`main.tex:568-578`): maps `(105, 59)` with leaders
`(130, 44)` to `(152, 282)`. -/
theorem example313_step2_encrypt :
    example313Params.stepEncrypt 1 (130, 44) (105, 59) = (152, 282) := by
  rw [Algorithm1StarParams.stepEncrypt_def]
  simp only [example313Params, Fin.val_one, Nat.reduceMul, Nat.reduceAdd]
  rw [perm_zpow_one_apply, perm_zpow_three_apply, perm_zpow_two_apply]
  rfl

/-- Encryption Step 3 of Example 2.1 (`main.tex:580-590`): maps `(61, 19)` with leaders
`(152, 282)` to `(115, 118)`. -/
theorem example313_step3_encrypt :
    example313Params.stepEncrypt 2 (152, 282) (61, 19) = (115, 118) := by
  rw [Algorithm1StarParams.stepEncrypt_def]
  simp only [example313Params, Fin.val_two, Nat.reduceMul, Nat.reduceAdd]
  rw [perm_zpow_three_apply, perm_zpow_two_apply, perm_zpow_one_apply]
  rfl

/-- Decryption Step 1 of Example 2.1 (`main.tex:597-610`): maps `(130, 44)` with leaders
`(110, 210)` back to `(56, 43)`. -/
theorem example313_step1_decrypt :
    example313Params.stepDecrypt 0 (110, 210) (130, 44) = (56, 43) := by
  rw [Algorithm1StarParams.stepDecrypt_def]
  simp only [example313Params, Fin.val_zero]
  rw [perm_zpow_neg_two_apply, perm_zpow_neg_three_apply, perm_zpow_neg_one_apply]
  simp only [translationPerm_right, translationPerm_left, Quasigroup.rightMulPerm_symm_apply,
    Quasigroup.leftMulPerm_symm_apply]
  change (@parastropheOp (ZMod 313) g1Op .p13 (@parastropheOp (ZMod 313) g1Op .p13
      (@parastropheOp (ZMod 313) g1Op .p13 (f1Perm.symm (f1Perm.symm (130, 44))).1 110) 110) 110,
    @parastropheOp (ZMod 313) g2Op .p23 210 (f1Perm.symm (f1Perm.symm (130, 44))).2) = (56, 43)
  simp only [g1_parastrophe_p13, g2_parastrophe_p23]
  rfl

/-- Decryption Step 2 of Example 2.1 (`main.tex:611-624`): maps `(152, 282)` with leaders
`(130, 44)` back to `(105, 59)`. -/
theorem example313_step2_decrypt :
    example313Params.stepDecrypt 1 (130, 44) (152, 282) = (105, 59) := by
  rw [Algorithm1StarParams.stepDecrypt_def]
  simp only [example313Params, Fin.val_one, Nat.reduceMul, Nat.reduceAdd]
  rw [perm_zpow_neg_two_apply, perm_zpow_neg_one_apply, perm_zpow_neg_three_apply]
  simp only [translationPerm_right, translationPerm_left, Quasigroup.rightMulPerm_symm_apply,
    Quasigroup.leftMulPerm_symm_apply]
  change (@parastropheOp (ZMod 313) g3Op .p23 130 (f2Perm.symm (f2Perm.symm (152, 282))).1,
    @parastropheOp (ZMod 313) g4Op .p13 (@parastropheOp (ZMod 313) g4Op .p13
      (@parastropheOp (ZMod 313) g4Op .p13 (f2Perm.symm (f2Perm.symm (152, 282))).2 44) 44) 44) =
    (105, 59)
  simp only [g3_parastrophe_p23, g4_parastrophe_p13]
  rfl

/-- Decryption Step 3 of Example 2.1 (`main.tex:625-638`): maps `(115, 118)` with leaders
`(152, 282)` back to `(61, 19)`. -/
theorem example313_step3_decrypt :
    example313Params.stepDecrypt 2 (152, 282) (115, 118) = (61, 19) := by
  rw [Algorithm1StarParams.stepDecrypt_def]
  simp only [example313Params, Fin.val_two, Nat.reduceMul, Nat.reduceAdd]
  rw [perm_zpow_neg_one_apply, perm_zpow_neg_three_apply, perm_zpow_neg_two_apply]
  simp only [translationPerm_right, translationPerm_left, Quasigroup.rightMulPerm_symm_apply,
    Quasigroup.leftMulPerm_symm_apply]
  change (@parastropheOp (ZMod 313) g5Op .p13 (@parastropheOp (ZMod 313) g5Op .p13
      (@parastropheOp (ZMod 313) g5Op .p13 (f3Perm.symm (115, 118)).1 152) 152) 152,
    @parastropheOp (ZMod 313) g6Op .p23 282
      (@parastropheOp (ZMod 313) g6Op .p23 282 (f3Perm.symm (115, 118)).2)) = (61, 19)
  simp only [g5_parastrophe_p13, g6_parastrophe_p23]
  rfl

/-- Full encryption in Example 2.1 (`main.tex:554-593`):
`encrypt [56, 43, 105, 59, 61, 19] = [130, 44, 152, 282, 115, 118]`. -/
theorem example313_encrypt_eq :
    example313Params.encrypt example313Plaintext = example313Ciphertext := by
  have hs0 : (example313Params.encryptPrefix 1 (by omega) example313Plaintext).2 = (130, 44) :=
    example313_step1_encrypt
  have hs1 : (example313Params.encryptPrefix 2 (by omega) example313Plaintext).2 = (152, 282) := by
    change example313Params.stepEncrypt 1
      (example313Params.encryptPrefix 1 (by omega) example313Plaintext).2
      (example313Plaintext 2, example313Plaintext 3) = (152, 282)
    rw [hs0]
    exact example313_step2_encrypt
  have hs2 : (example313Params.encryptPrefix 3 (by omega) example313Plaintext).2 = (115, 118) := by
    change example313Params.stepEncrypt 2
      (example313Params.encryptPrefix 2 (by omega) example313Plaintext).2
      (example313Plaintext 4, example313Plaintext 5) = (115, 118)
    rw [hs1]
    exact example313_step3_encrypt
  ext j
  fin_cases j
  · exact congrArg Prod.fst hs0
  · exact congrArg Prod.snd hs0
  · exact congrArg Prod.fst hs1
  · exact congrArg Prod.snd hs1
  · exact congrArg Prod.fst hs2
  · exact congrArg Prod.snd hs2

/-- Full decryption in Example 2.1 (`main.tex:595-640`):
`decrypt [130, 44, 152, 282, 115, 118] = [56, 43, 105, 59, 61, 19]`. -/
theorem example313_decrypt_eq :
    example313Params.decrypt example313Ciphertext = example313Plaintext := by
  rw [← example313_encrypt_eq, Algorithm1StarParams.decrypt_encrypt]

end Papers.arxiv_2407_14858
