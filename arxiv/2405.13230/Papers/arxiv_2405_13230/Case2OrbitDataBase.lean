module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v1, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.SingerOrbits
public import Papers.arxiv_2405_13230.BadHyperplaneEquiv

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.FinCases

/-!
# Case 2 Orbit Base Geometry in $\mathrm{PG}(5, 2)$

Defines the bit-packed $\mathrm{GL}(5, 2)$ / $\mathrm{GL}(6, 2)$ arithmetic and the canonical
$\mathrm{PG}(4, 2) \hookrightarrow H_0 \le \mathrm{PG}(5, 2)$ hyperplane configuration
(`embed5to6`, `embed5to6Equiv`, `hyperplane6OfNormal`, `h0Sub`, `h1Sub`, `h2Sub`, `sigma0Sub`,
`r1Sub5`, `r1Sub6`, `ptR6`, `ptQ1_6`, `ptQ2_6`, `liftVertex5`, `badex6Lines`, `badex6Q`) for
the Case 2 classification in Crnković, De Boeck, Pavese, and Švob (`arXiv:2405.13230`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph
open scoped Matrix

section BitMachinery

/-- Bit-packed $5 \times 5$ matrix over $\mathbb{F}_2$ represented by 5 `Fin 32` rows. -/
structure BitMat5 where
  /-- Row 0 as a 5-bit mask. -/
  r0 : Fin 32
  /-- Row 1 as a 5-bit mask. -/
  r1 : Fin 32
  /-- Row 2 as a 5-bit mask. -/
  r2 : Fin 32
  /-- Row 3 as a 5-bit mask. -/
  r3 : Fin 32
  /-- Row 4 as a 5-bit mask. -/
  r4 : Fin 32
  deriving DecidableEq

/-- View a `BitMat5` as a function `Fin 5 → Fin 32`. -/
@[expose] def BitMat5.toFun (m : BitMat5) : Fin 5 → Fin 32
  | 0 => m.r0
  | 1 => m.r1
  | 2 => m.r2
  | 3 => m.r3
  | 4 => m.r4

/-- The $5 \times 5$ identity matrix in bit-packed form. -/
@[expose] def bitOneMat5 : BitMat5 := ⟨1, 2, 4, 8, 16⟩

/-- Bit-packed row-vector by matrix multiplication in dimension 5 over $\mathbb{F}_2$. -/
@[expose] def BitMat5.vecMul (v : Fin 32) (m : BitMat5) : Fin 32 :=
  ⟨(if v.1 % 2 = 1 then m.r0.1 else 0) ^^^ ((if (v.1 / 2) % 2 = 1 then m.r1.1 else 0) ^^^
    ((if (v.1 / 4) % 2 = 1 then m.r2.1 else 0) ^^^
      ((if (v.1 / 8) % 2 = 1 then m.r3.1 else 0) ^^^
        (if (v.1 / 16) % 2 = 1 then m.r4.1 else 0)))),
    Nat.xor_lt_two_pow (n := 5) (by split_ifs <;> simp [m.r0.2])
      (Nat.xor_lt_two_pow (n := 5) (by split_ifs <;> simp [m.r1.2])
        (Nat.xor_lt_two_pow (n := 5) (by split_ifs <;> simp [m.r2.2])
          (Nat.xor_lt_two_pow (n := 5) (by split_ifs <;> simp [m.r3.2])
            (by split_ifs <;> simp [m.r4.2]))))⟩

/-- Bit-packed $5 \times 5$ matrix multiplication over $\mathbb{F}_2$. -/
@[expose] def BitMat5.mul (a b : BitMat5) : BitMat5 :=
  ⟨b.vecMul a.r0, b.vecMul a.r1, b.vecMul a.r2, b.vecMul a.r3, b.vecMul a.r4⟩

lemma BitMat5.vecMul_eq (v : Fin 32) (m : BitMat5) :
    m.vecMul v = bitVec5Mul v m.toFun := by
  apply Fin.ext
  change _ = (bitAdd5 (bitAdd5 _ _) (bitAdd5 _ (bitAdd5 _ _))).1
  have hadd : ∀ a b : Fin 32, (bitAdd5 a b).1 = a.1 ^^^ b.1 := fun _ _ ↦ rfl
  simp only [hadd, pow_zero, Nat.div_one, apply_ite Fin.val,
    Fin.val_zero, Nat.xor_assoc]
  rfl

lemma BitMat5.mul_eq (a b : BitMat5) : (a.mul b).toFun = bitMatMul5 a.toFun b.toFun := by
  ext i; fin_cases i <;> exact congrArg Fin.val (BitMat5.vecMul_eq _ b)

/-- Convert a `BitMat5` to a `Matrix (Fin 5) (Fin 5) (ZMod 2)`. -/
def BitMat5.toMat (m : BitMat5) : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  fun i ↦ vec5Equiv.symm (m.toFun i)

lemma matrix5ToBit_toMat (m : BitMat5) : matrix5ToBit m.toMat = m.toFun := by
  ext i; rw [matrix5ToBit_apply]; simp [BitMat5.toMat]

/-- Construct a `GL (Fin 5) (ZMod 2)` element from a pair of mutually inverse `BitMat5`s. -/
def bitMat5ToGL (a b : BitMat5) (hab : a.mul b = bitOneMat5)
    (hba : b.mul a = bitOneMat5) : GL (Fin 5) (ZMod 2) where
  val := a.toMat
  inv := b.toMat
  val_inv := matrix5ToBit_injective (by
    rw [matrix5ToBit_mul, matrix5ToBit_toMat, matrix5ToBit_toMat, ← BitMat5.mul_eq, hab]
    ext i; fin_cases i <;> decide)
  inv_val := matrix5ToBit_injective (by
    rw [matrix5ToBit_mul, matrix5ToBit_toMat, matrix5ToBit_toMat, ← BitMat5.mul_eq, hba]
    ext i; fin_cases i <;> decide)

lemma matrix5ToBit_bitMat5ToGL (a b : BitMat5) (hab : a.mul b = bitOneMat5)
    (hba : b.mul a = bitOneMat5) : matrix5ToBit (bitMat5ToGL a b hab hba).1 = a.toFun :=
  matrix5ToBit_toMat a

lemma vec5Equiv_rowEquiv_bit (g : GL (Fin 5) (ZMod 2)) (m : BitMat5)
    (hm : matrix5ToBit g.1 = m.toFun) (v : Fin 5 → ZMod 2) :
    vec5Equiv (rowEquiv g v) = m.vecMul (vec5Equiv v) := by
  rw [rowEquiv_apply, vec5Equiv_vecMul, hm, BitMat5.vecMul_eq]

/-- Bit-packed $6 \times 6$ matrix over $\mathbb{F}_2$ represented by 6 `Fin 64` rows. -/
structure BitMat6 where
  /-- Row 0 as a 6-bit mask. -/
  r0 : Fin 64
  /-- Row 1 as a 6-bit mask. -/
  r1 : Fin 64
  /-- Row 2 as a 6-bit mask. -/
  r2 : Fin 64
  /-- Row 3 as a 6-bit mask. -/
  r3 : Fin 64
  /-- Row 4 as a 6-bit mask. -/
  r4 : Fin 64
  /-- Row 5 as a 6-bit mask. -/
  r5 : Fin 64
  deriving DecidableEq

/-- View a `BitMat6` as a function `Fin 6 → Fin 64`. -/
@[expose] def BitMat6.toFun (m : BitMat6) : Fin 6 → Fin 64
  | 0 => m.r0
  | 1 => m.r1
  | 2 => m.r2
  | 3 => m.r3
  | 4 => m.r4
  | 5 => m.r5

/-- The $6 \times 6$ identity matrix in bit-packed form. -/
@[expose] def bitOneMat6 : BitMat6 := ⟨1, 2, 4, 8, 16, 32⟩

/-- Bit-packed row-vector by matrix multiplication in dimension 6 over $\mathbb{F}_2$. -/
@[expose] def BitMat6.vecMul (v : Fin 64) (m : BitMat6) : Fin 64 :=
  ⟨(if v.1 % 2 = 1 then m.r0.1 else 0) ^^^ ((if (v.1 / 2) % 2 = 1 then m.r1.1 else 0) ^^^
    ((if (v.1 / 4) % 2 = 1 then m.r2.1 else 0) ^^^
      ((if (v.1 / 8) % 2 = 1 then m.r3.1 else 0) ^^^
        ((if (v.1 / 16) % 2 = 1 then m.r4.1 else 0) ^^^
          (if (v.1 / 32) % 2 = 1 then m.r5.1 else 0))))),
    Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r0.2])
      (Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r1.2])
        (Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r2.2])
          (Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r3.2])
            (Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r4.2])
              (by split_ifs <;> simp [m.r5.2])))))⟩

/-- Bit-packed $6 \times 6$ matrix multiplication over $\mathbb{F}_2$. -/
@[expose] def BitMat6.mul (a b : BitMat6) : BitMat6 :=
  ⟨b.vecMul a.r0, b.vecMul a.r1, b.vecMul a.r2,
    b.vecMul a.r3, b.vecMul a.r4, b.vecMul a.r5⟩

lemma BitMat6.vecMul_eq (v : Fin 64) (m : BitMat6) :
    m.vecMul v = bitVec6Mul v m.toFun := Fin.ext (by rw [bitVec6Mul_val]; rfl)

lemma BitMat6.mul_eq (a b : BitMat6) : (a.mul b).toFun = bitMatMul6 a.toFun b.toFun := by
  ext i; fin_cases i <;> rw [bitMatMul6_apply] <;> exact congrArg Fin.val (BitMat6.vecMul_eq _ b)

/-- Convert a `BitMat6` to a `Matrix (Fin 6) (Fin 6) (ZMod 2)`. -/
def BitMat6.toMat (m : BitMat6) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  fun i ↦ vec6Equiv.symm (m.toFun i)

lemma matrix6ToBit_toMat (m : BitMat6) : matrix6ToBit m.toMat = m.toFun := by
  ext i; rw [matrix6ToBit_apply]; simp [BitMat6.toMat]

/-- Construct a `GL (Fin 6) (ZMod 2)` element from a pair of mutually inverse `BitMat6`s. -/
def bitMat6ToGL (a b : BitMat6) (hab : a.mul b = bitOneMat6)
    (hba : b.mul a = bitOneMat6) : GL (Fin 6) (ZMod 2) where
  val := a.toMat
  inv := b.toMat
  val_inv := matrix6ToBit_injective (by
    rw [matrix6ToBit_mul, matrix6ToBit_toMat, matrix6ToBit_toMat, ← BitMat6.mul_eq, hab]
    ext i; fin_cases i <;> decide)
  inv_val := matrix6ToBit_injective (by
    rw [matrix6ToBit_mul, matrix6ToBit_toMat, matrix6ToBit_toMat, ← BitMat6.mul_eq, hba]
    ext i; fin_cases i <;> decide)

lemma matrix6ToBit_bitMat6ToGL (a b : BitMat6) (hab : a.mul b = bitOneMat6)
    (hba : b.mul a = bitOneMat6) : matrix6ToBit (bitMat6ToGL a b hab hba).1 = a.toFun :=
  matrix6ToBit_toMat a

lemma vec6Equiv_rowEquiv_bit (g : GL (Fin 6) (ZMod 2)) (m : BitMat6)
    (hm : matrix6ToBit g.1 = m.toFun) (v : Fin 6 → ZMod 2) :
    vec6Equiv (rowEquiv g v) = m.vecMul (vec6Equiv v) := by
  rw [rowEquiv_apply, vec6Equiv_vecMul, hm, BitMat6.vecMul_eq]

/-- Bit-packed $5 \times 6$ matrix over $\mathbb{F}_2$ represented by 5 `Fin 64` rows. -/
structure BitMat56 where
  /-- Row 0 as a 6-bit mask. -/
  r0 : Fin 64
  /-- Row 1 as a 6-bit mask. -/
  r1 : Fin 64
  /-- Row 2 as a 6-bit mask. -/
  r2 : Fin 64
  /-- Row 3 as a 6-bit mask. -/
  r3 : Fin 64
  /-- Row 4 as a 6-bit mask. -/
  r4 : Fin 64
  deriving DecidableEq

/-- View a `BitMat56` as a function `Fin 5 → Fin 64`. -/
@[expose] def BitMat56.toFun (m : BitMat56) : Fin 5 → Fin 64
  | 0 => m.r0
  | 1 => m.r1
  | 2 => m.r2
  | 3 => m.r3
  | 4 => m.r4

/-- Bit-packed row-vector by $5 \times 6$ matrix multiplication over $\mathbb{F}_2$. -/
@[expose] def BitMat56.vecMul (v : Fin 32) (m : BitMat56) : Fin 64 :=
  ⟨(if v.1 % 2 = 1 then m.r0.1 else 0) ^^^ ((if (v.1 / 2) % 2 = 1 then m.r1.1 else 0) ^^^
    ((if (v.1 / 4) % 2 = 1 then m.r2.1 else 0) ^^^
      ((if (v.1 / 8) % 2 = 1 then m.r3.1 else 0) ^^^
        (if (v.1 / 16) % 2 = 1 then m.r4.1 else 0)))),
    Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r0.2])
      (Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r1.2])
        (Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r2.2])
          (Nat.xor_lt_two_pow (n := 6) (by split_ifs <;> simp [m.r3.2])
            (by split_ifs <;> simp [m.r4.2]))))⟩

/-- Bit-packed product of a $5 \times 5$ matrix and a $5 \times 6$ matrix. -/
@[expose] def BitMat5.mul56 (a : BitMat5) (b : BitMat56) : BitMat56 :=
  ⟨b.vecMul a.r0, b.vecMul a.r1, b.vecMul a.r2, b.vecMul a.r3, b.vecMul a.r4⟩

/-- Bit-packed product of a $5 \times 6$ matrix and a $6 \times 6$ matrix. -/
@[expose] def BitMat56.mul6 (a : BitMat56) (b : BitMat6) : BitMat56 :=
  ⟨b.vecMul a.r0, b.vecMul a.r1, b.vecMul a.r2, b.vecMul a.r3, b.vecMul a.r4⟩

/-- Convert a `BitMat56` to a `Matrix (Fin 5) (Fin 6) (ZMod 2)`. -/
def BitMat56.toMat (m : BitMat56) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  fun i ↦ vec6Equiv.symm (m.toFun i)

/-- Linear map $(\mathbb{F}_2^5 \to \mathbb{F}_2^6)$ represented by a `BitMat56`. -/
def BitMat56.toLin (m : BitMat56) : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun v := ∑ i : Fin 5, v i • vec6Equiv.symm (m.toFun i)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma vec6Equiv_bitMat56_toLin (m : BitMat56) (v : Fin 5 → ZMod 2) :
    vec6Equiv (m.toLin v) = m.vecMul (vec5Equiv v) := by
  have hterm : ∀ i : Fin 5,
      vec6Equiv (v i • vec6Equiv.symm (m.toFun i)) =
        if ((vec5Equiv v).1 / 2 ^ i.1) % 2 = 1 then m.toFun i else 0 := by
    intro i
    have hbit : ((vec5Equiv v).1 / 2 ^ i.1) % 2 = (v i).val := by
      have h := vec5Equiv_symm_apply (vec5Equiv v) i
      rw [vec5Equiv.symm_apply_apply] at h; simpa using (congrArg ZMod.val h).symm
    rw [hbit]
    rcases zmod_two_eq_zero_or_one (v i) with h0 | h1
    · simp [h0, vec6Equiv_zero]
    · have hv1 : (1 : ZMod 2).val = 1 := rfl
      simp [h1, hv1]
  have hreassoc : ∀ a0 a1 a2 a3 a4 : Fin 6 → ZMod 2,
      vec6Equiv (a0 + a1 + a2 + a3 + a4) =
        bitAdd6 (bitAdd6 (vec6Equiv a0) (vec6Equiv a1))
          (bitAdd6 (vec6Equiv a2) (bitAdd6 (vec6Equiv a3) (vec6Equiv a4))) := by
    intro a0 a1 a2 a3 a4
    have heq : a0 + a1 + a2 + a3 + a4 = (a0 + a1) + (a2 + (a3 + a4)) := by ac_rfl
    rw [heq]; simp only [vec6Equiv_add]
  change vec6Equiv (∑ i : Fin 5, v i • vec6Equiv.symm (m.toFun i)) = _
  rw [Fin.sum_univ_five, hreassoc, hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]
  apply Fin.ext
  simp only [BitMat56.vecMul, BitMat56.toFun, bitAdd6_val, Fin.isValue, Fin.val_zero, Fin.val_one,
    pow_zero, Nat.div_one, pow_one, apply_ite Fin.val, Nat.xor_assoc]
  rfl

lemma BitMat56.vecMul_eq_vecMulLinear (m : BitMat56) (v : Fin 5 → ZMod 2) :
    vec6Equiv (v ᵥ* m.toMat) = m.vecMul (vec5Equiv v) := by
  rw [← vec6Equiv_bitMat56_toLin]
  apply congrArg vec6Equiv
  ext j
  simp [Matrix.vecMul, dotProduct, BitMat56.toLin, BitMat56.toMat, Finset.sum_apply]

lemma BitMat5.vecMul56_assoc (a : BitMat5) (b : BitMat56) (v : Fin 32) :
    (a.mul56 b).vecMul v = b.vecMul (a.vecMul v) := by
  have hmat : (a.mul56 b).toMat = a.toMat * b.toMat := by
    ext i j
    have hi : vec6Equiv ((a.mul56 b).toMat i) = vec6Equiv (fun k ↦ (a.toMat * b.toMat) i k) := by
      change vec6Equiv ((a.mul56 b).toMat i) = vec6Equiv ((a.toMat i) ᵥ* b.toMat)
      rw [BitMat56.vecMul_eq_vecMulLinear, BitMat56.toMat, vec6Equiv.apply_symm_apply,
        BitMat5.toMat, vec5Equiv.apply_symm_apply]
      fin_cases i <;> rfl
    exact congrFun (vec6Equiv.injective hi) j
  let w := vec5Equiv.symm v
  calc (a.mul56 b).vecMul v
      = (a.mul56 b).vecMul (vec5Equiv w) := by rw [vec5Equiv.apply_symm_apply]
    _ = vec6Equiv (w ᵥ* (a.mul56 b).toMat) := (BitMat56.vecMul_eq_vecMulLinear _ w).symm
    _ = vec6Equiv ((w ᵥ* a.toMat) ᵥ* b.toMat) := by rw [hmat, Matrix.vecMul_vecMul]
    _ = b.vecMul (vec5Equiv (w ᵥ* a.toMat)) := BitMat56.vecMul_eq_vecMulLinear b _
    _ = b.vecMul (a.vecMul v) := by
      rw [vec5Equiv_vecMul, matrix5ToBit_toMat, ← BitMat5.vecMul_eq, vec5Equiv.apply_symm_apply]

lemma BitMat56.vecMul6_assoc (a : BitMat56) (b : BitMat6) (v : Fin 32) :
    (a.mul6 b).vecMul v = b.vecMul (a.vecMul v) := by
  have hmat : (a.mul6 b).toMat = a.toMat * b.toMat := by
    ext i j
    have hi : vec6Equiv ((a.mul6 b).toMat i) = vec6Equiv (fun k ↦ (a.toMat * b.toMat) i k) := by
      change vec6Equiv ((a.mul6 b).toMat i) = vec6Equiv ((a.toMat i) ᵥ* b.toMat)
      rw [vec6Equiv_vecMul, matrix6ToBit_toMat, ← BitMat6.vecMul_eq]
      change vec6Equiv (vec6Equiv.symm ((a.mul6 b).toFun i)) =
        BitMat6.vecMul (vec6Equiv (vec6Equiv.symm (a.toFun i))) b
      rw [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
      fin_cases i <;> rfl
    exact congrFun (vec6Equiv.injective hi) j
  let w := vec5Equiv.symm v
  calc (a.mul6 b).vecMul v
      = (a.mul6 b).vecMul (vec5Equiv w) := by rw [vec5Equiv.apply_symm_apply]
    _ = vec6Equiv (w ᵥ* (a.mul6 b).toMat) := (BitMat56.vecMul_eq_vecMulLinear _ w).symm
    _ = vec6Equiv ((w ᵥ* a.toMat) ᵥ* b.toMat) := by rw [hmat, Matrix.vecMul_vecMul]
    _ = b.vecMul (vec6Equiv (w ᵥ* a.toMat)) := by
      rw [vec6Equiv_vecMul, matrix6ToBit_toMat, ← BitMat6.vecMul_eq]
    _ = b.vecMul (a.vecMul v) := by
      rw [BitMat56.vecMul_eq_vecMulLinear, vec5Equiv.apply_symm_apply]

/-- Boolean dot-product parity test (`c ⬝ᵥ k = 0`) on 6-bit integers. -/
@[expose] def dotZeroBit6 (c k : Fin 64) : Bool :=
  (List.finRange 6).foldl
    (fun acc i ↦ if (((c.1 &&& k.1) >>> i.1) &&& 1) == 1 then !acc else acc) true

lemma dotZeroBit6_eq_true_iff (c k : Fin 64) :
    dotZeroBit6 c k = true ↔ vec6Equiv.symm c ⬝ᵥ vec6Equiv.symm k = 0 := by
  revert c k; decide

/-- Projective line in $\mathrm{PG}(5, 2)$ spanned by two 6-bit vectors. -/
@[expose] def line6OfBits (a b : Fin 64) : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) {vec6Equiv.symm a, vec6Equiv.symm b}

lemma line6OfBits_def (a b : Fin 64) :
    line6OfBits a b = Submodule.span (ZMod 2) {vec6Equiv.symm a, vec6Equiv.symm b} := by
  unfold line6OfBits; rfl

/-- Projective line in $\mathrm{PG}(4, 2)$ spanned by two 5-bit vectors. -/
@[expose] def line5OfBits (a b : Fin 32) : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  Submodule.span (ZMod 2) {vec5Equiv.symm a, vec5Equiv.symm b}

lemma line5OfBits_def (a b : Fin 32) :
    line5OfBits a b = Submodule.span (ZMod 2) {vec5Equiv.symm a, vec5Equiv.symm b} := by
  unfold line5OfBits; rfl

lemma symm_bit5_eq {k : Fin 32} {v : Fin 5 → ZMod 2} (h : vec5Equiv v = k) :
    vec5Equiv.symm k = v := h ▸ vec5Equiv.symm_apply_apply v

lemma symm_bit6_eq {k : Fin 64} {v : Fin 6 → ZMod 2} (h : vec6Equiv v = k) :
    vec6Equiv.symm k = v := h ▸ vec6Equiv.symm_apply_apply v

lemma symm_bit5_ne_zero {a : Fin 32} (ha : a ≠ 0) : vec5Equiv.symm a ≠ 0 := fun h ↦
  ha ((vec5Equiv.apply_symm_apply a).symm.trans ((congrArg vec5Equiv h).trans vec5Equiv_zero))

lemma symm_bit6_ne_zero {a : Fin 64} (ha : a ≠ 0) : vec6Equiv.symm a ≠ 0 := fun h ↦
  ha ((vec6Equiv.apply_symm_apply a).symm.trans ((congrArg vec6Equiv h).trans vec6Equiv_zero))

/-- Canonical sorted pair of the two smallest nonzero points on a $\mathrm{PG}(5, 2)$ line. -/
@[expose] def canonPair (a b : Fin 64) : Fin 64 × Fin 64 :=
  let c := bitAdd6 a b
  let m1 := min a (min b c)
  let m2 := if m1 == a then min b c else if m1 == b then min a c else min a b
  (m1, m2)

/-- Membership of a 6-bit point `k` in the projective line defined by `p : Fin 64 × Fin 64`. -/
@[expose] def bitInLine6 (k : Fin 64) (p : Fin 64 × Fin 64) : Bool :=
  k == p.1 || k == p.2 || k == bitAdd6 p.1 p.2

private lemma canonPair_mem_and_ne {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ((canonPair a b).1 = a ∨ (canonPair a b).1 = b ∨ (canonPair a b).1 = bitAdd6 a b) ∧
      ((canonPair a b).2 = a ∨ (canonPair a b).2 = b ∨ (canonPair a b).2 = bitAdd6 a b) ∧
      (canonPair a b).1 ≠ (canonPair a b).2 ∧ bitAdd6 a b ≠ 0 := by
  revert a b ha hb hab
  decide

lemma mem_line6OfBits_iff {a b : Fin 64} (v : Fin 6 → ZMod 2) :
    v ∈ line6OfBits a b ↔
      vec6Equiv v = 0 ∨ bitInLine6 (vec6Equiv v) (a, b) = true := by
  rw [line6OfBits_def, mem_span_pair_zmod_two]
  have hadd : vec6Equiv.symm a + vec6Equiv.symm b = vec6Equiv.symm (bitAdd6 a b) :=
    vec6Equiv.injective (by simp)
  rw [hadd, bitInLine6]
  simp only [Bool.or_eq_true, beq_iff_eq]
  have hzero : ∀ x : Fin 6 → ZMod 2, x = 0 ↔ vec6Equiv x = 0 := fun x ↦ by
    rw [vec6Equiv_eq_zero_iff]
  have hsymm : ∀ x : Fin 6 → ZMod 2, ∀ k : Fin 64, x = vec6Equiv.symm k ↔ vec6Equiv x = k :=
    fun x k ↦ ⟨fun h ↦ h ▸ vec6Equiv.apply_symm_apply k,
      fun h ↦ vec6Equiv.injective (h.trans (vec6Equiv.apply_symm_apply k).symm)⟩
  rw [hzero, hsymm v a, hsymm v b, hsymm v (bitAdd6 a b), or_assoc]

lemma finrank_line6OfBits {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Module.finrank (ZMod 2) (line6OfBits a b) = 2 := by
  have ha' := symm_bit6_ne_zero ha
  have hb' := symm_bit6_ne_zero hb
  have hne : lineVertex (ZMod 2) ha' ≠ lineVertex (ZMod 2) hb' := fun h ↦ hab (by
    have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two ha' hb').mp h)
    rwa [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at h')
  rw [line6OfBits_def, ← span_pair_eq_sup_zmod_two ha' hb']
  exact finrank_sup_vertex hne

lemma line6OfBits_eq_canonPair {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    line6OfBits (canonPair a b).1 (canonPair a b).2 = line6OfBits a b := by
  obtain ⟨h1, h2, h12, hc⟩ := canonPair_mem_and_ne ha hb hab
  have hmem : ∀ z : Fin 64, z = a ∨ z = b ∨ z = bitAdd6 a b →
      vec6Equiv.symm z ∈ line6OfBits a b := fun z hz ↦ by
    rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply]
    right
    simp only [bitInLine6, Bool.or_eq_true, beq_iff_eq]
    simpa [or_assoc] using hz
  have h1nz : (canonPair a b).1 ≠ 0 := by rcases h1 with h | h | h <;> rw [h] <;> assumption
  have h2nz : (canonPair a b).2 ≠ 0 := by rcases h2 with h | h | h <;> rw [h] <;> assumption
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [line6OfBits_def, Submodule.span_le]
    rintro v (rfl | rfl)
    · exact hmem _ h1
    · exact hmem _ h2
  · rw [finrank_line6OfBits h1nz h2nz h12, finrank_line6OfBits ha hb hab]

lemma line6OfBits_canon_inj {p₁ p₂ : Fin 64 × Fin 64}
    (hp₁ : p₁.1 ≠ 0 ∧ p₁.2 ≠ 0 ∧ p₁.1 < p₁.2 ∧ p₁.2 < bitAdd6 p₁.1 p₁.2)
    (hp₂ : p₂.1 ≠ 0 ∧ p₂.2 ≠ 0 ∧ p₂.1 < p₂.2 ∧ p₂.2 < bitAdd6 p₂.1 p₂.2)
    (heq : line6OfBits p₁.1 p₁.2 = line6OfBits p₂.1 p₂.2) : p₁ = p₂ := by
  have h1 : bitInLine6 p₁.1 p₂ = true := by
    have hm : vec6Equiv.symm p₁.1 ∈ line6OfBits p₂.1 p₂.2 := by
      rw [← heq, line6OfBits_def]; exact Submodule.subset_span (Set.mem_insert _ _)
    rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply] at hm
    exact hm.resolve_left hp₁.1
  have h2 : bitInLine6 p₁.2 p₂ = true := by
    have hm : vec6Equiv.symm p₁.2 ∈ line6OfBits p₂.1 p₂.2 := by
      rw [← heq, line6OfBits_def]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply] at hm
    exact hm.resolve_left hp₁.2.1
  have h3 : bitInLine6 p₂.1 p₁ = true := by
    have hm : vec6Equiv.symm p₂.1 ∈ line6OfBits p₁.1 p₁.2 := by
      rw [heq, line6OfBits_def]; exact Submodule.subset_span (Set.mem_insert _ _)
    rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply] at hm
    exact hm.resolve_left hp₂.1
  have h4 : bitInLine6 p₂.2 p₁ = true := by
    have hm : vec6Equiv.symm p₂.2 ∈ line6OfBits p₁.1 p₁.2 := by
      rw [heq, line6OfBits_def]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply] at hm
    exact hm.resolve_left hp₂.2.1
  simp only [bitInLine6, Bool.or_eq_true, beq_iff_eq] at h1 h2 h3 h4
  ext1 <;> omega

/-- 64-bit incidence mask of the three nonzero points on a $\mathrm{PG}(5, 2)$ line. -/
@[expose] def lineMask64 (a b : Fin 64) : UInt64 :=
  ((1 : UInt64) <<< a.1.toUInt64) ||| ((1 : UInt64) <<< b.1.toUInt64) |||
    ((1 : UInt64) <<< (a.1 ^^^ b.1).toUInt64)

end BitMachinery

section HyperplaneConfigPG5

/-- Canonical $\mathbb{F}_2$-linear embedding of $\mathbb{F}_2^5$ into $\mathbb{F}_2^6$ by
appending a `0` coordinate. -/
def embed5to6 : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun v i := if h : i.1 < 5 then v ⟨i.1, h⟩ else 0
  map_add' u v := by ext i; dsimp; split_ifs <;> simp
  map_smul' c v := by ext i; dsimp; split_ifs <;> simp

lemma embed5to6_def :
    (embed5to6 : (Fin 5 → ZMod 2) → Fin 6 → ZMod 2) =
      fun v i ↦ if h : i.1 < 5 then v ⟨i.1, h⟩ else 0 := by
  unfold embed5to6; rfl

@[simp, grind =]
lemma embed5to6_apply (v : Fin 5 → ZMod 2) (i : Fin 6) :
    embed5to6 v i = if h : i.1 < 5 then v ⟨i.1, h⟩ else 0 := by
  unfold embed5to6; rfl

lemma embed5to6_apply_castSucc (v : Fin 5 → ZMod 2) (i : Fin 5) :
    embed5to6 v i.castSucc = v i := by
  rw [embed5to6_apply]; simp [i.isLt]

lemma embed5to6_apply_last (v : Fin 5 → ZMod 2) : embed5to6 v 5 = 0 := by
  rw [embed5to6_apply]; simp

lemma embed5to6_eq_snoc (v : Fin 5 → ZMod 2) :
    embed5to6 v = Fin.snoc (α := fun _ ↦ ZMod 2) v 0 := by
  ext i; fin_cases i <;> simp [embed5to6_apply, Fin.snoc] <;> rfl

lemma embed5to6_injective : Function.Injective embed5to6 := fun u v h ↦ by
  ext i
  have hi := congrFun h i.castSucc
  simpa using hi

lemma vec6Equiv_embed5to6 (v : Fin 5 → ZMod 2) :
    (vec6Equiv (embed5to6 v) : ℕ) = (vec5Equiv v : ℕ) := by
  simp only [vec6Equiv_apply, vec5Equiv_apply, Fin.sum_univ_six, Fin.sum_univ_five,
    embed5to6_apply]
  simp

lemma embed5to6_vec5Equiv_symm (k : Fin 32) :
    embed5to6 (vec5Equiv.symm k) = vec6Equiv.symm ⟨k.1, by omega⟩ := by
  apply vec6Equiv.injective
  ext1
  rw [vec6Equiv_embed5to6, vec5Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]

/-- Hyperplane of $\mathbb{F}_2^6$ orthogonal to a normal vector $c \in \mathbb{F}_2^6$. -/
def hyperplane6OfNormal (c : Fin 6 → ZMod 2) : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  LinearMap.ker
    ({ toFun := fun v ↦ c ⬝ᵥ v
       map_add' := fun u v ↦ by simp [dotProduct_add]
       map_smul' := fun a v ↦ by simp [dotProduct_smul, smul_eq_mul] } :
      (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2)

lemma hyperplane6OfNormal_def (c : Fin 6 → ZMod 2) :
    hyperplane6OfNormal c =
      LinearMap.ker
        ({ toFun := fun v ↦ c ⬝ᵥ v
           map_add' := fun u v ↦ by simp [dotProduct_add]
           map_smul' := fun a v ↦ by simp [dotProduct_smul, smul_eq_mul] } :
          (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
  unfold hyperplane6OfNormal; rfl

@[simp, grind =]
lemma mem_hyperplane6OfNormal_iff (c v : Fin 6 → ZMod 2) :
    v ∈ hyperplane6OfNormal c ↔ c ⬝ᵥ v = 0 := by
  rw [hyperplane6OfNormal_def]; rfl

theorem finrank_hyperplane6OfNormal {c : Fin 6 → ZMod 2} (hc : c ≠ 0) :
    Module.finrank (ZMod 2) (hyperplane6OfNormal c) = 5 := by
  let f : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ c ⬝ᵥ v
      map_add' := fun u v ↦ by simp [dotProduct_add]
      map_smul' := fun a v ↦ by simp [dotProduct_smul, smul_eq_mul] }
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hi1 : c i = 1 := (zmod_two_eq_zero_or_one (c i)).resolve_left hi
  have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun y ↦
    ⟨y • Pi.single i 1, by simp [f, hi1]⟩
  have hd := LinearMap.finrank_range_add_finrank_ker f
  have hker : LinearMap.ker f = hyperplane6OfNormal c := by rw [hyperplane6OfNormal_def]
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun, hker] at hd
  omega

theorem exists_hyperplane6OfNormal_eq {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hH : Module.finrank (ZMod 2) H = 5) :
    ∃ c : Fin 6 → ZMod 2, c ≠ 0 ∧ H = hyperplane6OfNormal c := by
  have hq := Submodule.finrank_quotient_add_finrank H (R := ZMod 2) (M := Fin 6 → ZMod 2)
  rw [hH, Module.finrank_fin_fun] at hq
  let e : ((Fin 6 → ZMod 2) ⧸ H) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)
  let g : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := e.toLinearMap.comp (Submodule.mkQ H)
  let c : Fin 6 → ZMod 2 := fun i ↦ g (Pi.single i 1)
  have hdot : ∀ v : Fin 6 → ZMod 2, g v = c ⬝ᵥ v := fun v ↦ by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, c, mul_comm]
  have hker : LinearMap.ker g = H := by ext v; simp [g]
  have hc : c ≠ 0 := fun hc0 ↦ by
    have htop : H = ⊤ := hker ▸ LinearMap.ker_eq_top.mpr (LinearMap.ext fun v ↦ by
      simp [hdot v, hc0])
    have h6 := congrArg (fun U : Submodule (ZMod 2) (Fin 6 → ZMod 2) ↦
      Module.finrank (ZMod 2) U) htop
    rw [hH, finrank_top, Module.finrank_fin_fun] at h6
    omega
  refine ⟨c, hc, ?_⟩
  rw [← hker]
  ext v
  rw [LinearMap.mem_ker, hdot v, mem_hyperplane6OfNormal_iff]

/-- Standard hyperplane $H_0 = \{v \in \mathbb{F}_2^6 : v_5 = 0\}$ (normal `32`). -/
def h0Sub : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  hyperplane6OfNormal (vec6Equiv.symm 32)

/-- Standard hyperplane $H_1$ through $\Sigma_0$ with normal `27`. -/
def h1Sub : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  hyperplane6OfNormal (vec6Equiv.symm 27)

/-- Standard hyperplane $H_2$ through $\Sigma_0$ with normal `59`. -/
def h2Sub : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  hyperplane6OfNormal (vec6Equiv.symm 59)

/-- Standard solid $\Sigma_0 = H_0 \cap H_1$. -/
def sigma0Sub : Submodule (ZMod 2) (Fin 6 → ZMod 2) := h0Sub ⊓ h1Sub

lemma h0Sub_def : h0Sub = hyperplane6OfNormal (vec6Equiv.symm 32) := by unfold h0Sub; rfl
lemma h1Sub_def : h1Sub = hyperplane6OfNormal (vec6Equiv.symm 27) := by unfold h1Sub; rfl
lemma h2Sub_def : h2Sub = hyperplane6OfNormal (vec6Equiv.symm 59) := by unfold h2Sub; rfl
lemma sigma0Sub_def : sigma0Sub = h0Sub ⊓ h1Sub := by unfold sigma0Sub; rfl

@[simp, grind =]
lemma mem_h0Sub_iff {v : Fin 6 → ZMod 2} : v ∈ h0Sub ↔ v 5 = 0 := by
  rw [h0Sub_def, mem_hyperplane6OfNormal_iff,
    symm_bit6_eq (by decide : vec6Equiv ![(0 : ZMod 2), 0, 0, 0, 0, 1] = 32)]
  simp [dotProduct, Fin.sum_univ_six]

@[simp, grind =]
lemma mem_h1Sub_iff {v : Fin 6 → ZMod 2} : v ∈ h1Sub ↔ v 0 + v 1 + v 3 + v 4 = 0 := by
  rw [h1Sub_def, mem_hyperplane6OfNormal_iff,
    symm_bit6_eq (by decide : vec6Equiv ![(1 : ZMod 2), 1, 0, 1, 1, 0] = 27)]
  simp [dotProduct, Fin.sum_univ_six, add_assoc]

@[simp, grind =]
lemma mem_h2Sub_iff {v : Fin 6 → ZMod 2} : v ∈ h2Sub ↔ v 0 + v 1 + v 3 + v 4 + v 5 = 0 := by
  rw [h2Sub_def, mem_hyperplane6OfNormal_iff,
    symm_bit6_eq (by decide : vec6Equiv ![(1 : ZMod 2), 1, 0, 1, 1, 1] = 59)]
  simp [dotProduct, Fin.sum_univ_six, add_assoc]

@[simp, grind =]
lemma mem_sigma0Sub_iff {v : Fin 6 → ZMod 2} :
    v ∈ sigma0Sub ↔ v 5 = 0 ∧ v 0 + v 1 + v 3 + v 4 = 0 := by
  rw [sigma0Sub_def, Submodule.mem_inf, mem_h0Sub_iff, mem_h1Sub_iff]

/-- Linear equivalence $\mathbb{F}_2^5 \simeq H_0$ induced by `embed5to6`. -/
def embed5to6Equiv : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] h0Sub where
  toFun v := ⟨embed5to6 v, mem_h0Sub_iff.mpr (embed5to6_apply_last v)⟩
  map_add' u v := Subtype.ext (embed5to6.map_add u v)
  map_smul' c v := Subtype.ext (embed5to6.map_smul c v)
  invFun u i := u.1 i.castSucc
  left_inv v := by ext i; simp
  right_inv u := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h5 : embed5to6 (fun j : Fin 5 ↦ u.1 j.castSucc) 5 = 0 := embed5to6_apply_last _
      change embed5to6 (fun j : Fin 5 ↦ u.1 j.castSucc) 5 = u.1 5
      rw [h5, mem_h0Sub_iff.mp u.2]
    · exact embed5to6_apply_castSucc (fun k : Fin 5 ↦ u.1 k.castSucc) j

lemma embed5to6Equiv_apply (v : Fin 5 → ZMod 2) :
    (embed5to6Equiv v : Fin 6 → ZMod 2) = embed5to6 v := by
  unfold embed5to6Equiv; rfl

lemma finrank_h0Sub : Module.finrank (ZMod 2) h0Sub = 5 := by
  rw [h0Sub_def]
  exact finrank_hyperplane6OfNormal (symm_bit6_ne_zero (by decide))

lemma finrank_h1Sub : Module.finrank (ZMod 2) h1Sub = 5 := by
  rw [h1Sub_def]
  exact finrank_hyperplane6OfNormal (symm_bit6_ne_zero (by decide))

lemma finrank_h2Sub : Module.finrank (ZMod 2) h2Sub = 5 := by
  rw [h2Sub_def]
  exact finrank_hyperplane6OfNormal (symm_bit6_ne_zero (by decide))

lemma h0Sub_inf_h1Sub : h0Sub ⊓ h1Sub = sigma0Sub := by
  rw [sigma0Sub_def]

lemma h0Sub_inf_h2Sub : h0Sub ⊓ h2Sub = sigma0Sub := by
  ext v
  simp only [Submodule.mem_inf, mem_h0Sub_iff, mem_h2Sub_iff, mem_sigma0Sub_iff]
  constructor
  · rintro ⟨hv5, hsum⟩
    exact ⟨hv5, by simpa [hv5] using hsum⟩
  · rintro ⟨hv5, hsum⟩
    exact ⟨hv5, by simp [hv5, hsum]⟩

lemma h1Sub_inf_h2Sub : h1Sub ⊓ h2Sub = sigma0Sub := by
  ext v
  simp only [Submodule.mem_inf, mem_h1Sub_iff, mem_h2Sub_iff, mem_sigma0Sub_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    have h2' : v 0 + v 1 + v 3 + v 4 + v 5 = 0 := h2
    rw [h1, zero_add] at h2'
    exact h2'
  · rintro ⟨hv5, h1⟩
    exact ⟨h1, by simp [hv5, h1]⟩

lemma mem_h0_or_h1_or_h2 (v : Fin 6 → ZMod 2) : v ∈ h0Sub ∨ v ∈ h1Sub ∨ v ∈ h2Sub := by
  simp only [mem_h0Sub_iff, mem_h1Sub_iff, mem_h2Sub_iff]
  rcases zmod_two_eq_zero_or_one (v 5) with h5 | h5
  · exact Or.inl h5
  · rcases zmod_two_eq_zero_or_one (v 0 + v 1 + v 3 + v 4) with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by rw [h1, h5]; decide))

/-- The unique line $r_1 = \{4, 10, 14\}$ of `badexLines` contained in `badexSolid1`. -/
def r1Sub5 : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  Submodule.span (ZMod 2) {vec5Equiv.symm 4, vec5Equiv.symm 10}

/-- The unique line $r_1 = \{4, 10, 14\}$ inside $\Sigma_0 \le \mathbb{F}_2^6$. -/
def r1Sub6 : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) {vec6Equiv.symm 4, vec6Equiv.symm 10}

lemma r1Sub5_def : r1Sub5 = Submodule.span (ZMod 2) {vec5Equiv.symm 4, vec5Equiv.symm 10} := by
  unfold r1Sub5; rfl

lemma r1Sub6_def : r1Sub6 = Submodule.span (ZMod 2) {vec6Equiv.symm 4, vec6Equiv.symm 10} := by
  unfold r1Sub6; rfl

lemma r1Sub5_eq_line5OfBits : r1Sub5 = line5OfBits 4 10 := by
  rw [r1Sub5_def, line5OfBits_def]

lemma r1Sub6_eq_line6OfBits : r1Sub6 = line6OfBits 4 10 := by
  rw [r1Sub6_def, line6OfBits_def]

lemma r1Sub6_eq_map_r1Sub5 : r1Sub6 = r1Sub5.map embed5to6 := by
  rw [r1Sub6_def, r1Sub5_def, Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
    embed5to6_vec5Equiv_symm, embed5to6_vec5Equiv_symm]
  rfl

lemma finrank_r1Sub5 : Module.finrank (ZMod 2) r1Sub5 = 2 := by
  have h4 := symm_bit5_ne_zero (by decide : (4 : Fin 32) ≠ 0)
  have h10 := symm_bit5_ne_zero (by decide : (10 : Fin 32) ≠ 0)
  have hne : lineVertex (ZMod 2) h4 ≠ lineVertex (ZMod 2) h10 := fun h ↦ by
    have h' := congrArg vec5Equiv ((lineVertex_eq_iff_zmod_two h4 h10).mp h)
    revert h'; decide
  rw [r1Sub5_def, ← span_pair_eq_sup_zmod_two h4 h10]
  exact finrank_sup_vertex hne

lemma finrank_r1Sub6 : Module.finrank (ZMod 2) r1Sub6 = 2 := by
  rw [r1Sub6_eq_line6OfBits]
  exact finrank_line6OfBits (by decide) (by decide) (by decide)

/-- The point $R = 4$ (`badexP3` embedded in $\mathrm{PG}(5, 2)$). -/
noncomputable def ptR6 : Vertex (ZMod 2) (Fin 6 → ZMod 2) :=
  lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (4 : Fin 64) ≠ 0))

/-- The point $Q_1 = 10$ on $r_1$. -/
noncomputable def ptQ1_6 : Vertex (ZMod 2) (Fin 6 → ZMod 2) :=
  lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (10 : Fin 64) ≠ 0))

/-- The point $Q_2 = 14$ on $r_1$. -/
noncomputable def ptQ2_6 : Vertex (ZMod 2) (Fin 6 → ZMod 2) :=
  lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (14 : Fin 64) ≠ 0))

lemma ptR6_def :
    ptR6 = lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (4 : Fin 64) ≠ 0)) := by
  unfold ptR6; rfl

lemma ptQ1_6_def :
    ptQ1_6 = lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (10 : Fin 64) ≠ 0)) := by
  unfold ptQ1_6; rfl

lemma ptQ2_6_def :
    ptQ2_6 = lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (14 : Fin 64) ≠ 0)) := by
  unfold ptQ2_6; rfl

@[simp, grind =] lemma coe_ptR6 :
    (ptR6 : Submodule (ZMod 2) (Fin 6 → ZMod 2)) = (ZMod 2) ∙ vec6Equiv.symm 4 := by
  rw [ptR6_def, coe_lineVertex]

@[simp, grind =] lemma coe_ptQ1_6 :
    (ptQ1_6 : Submodule (ZMod 2) (Fin 6 → ZMod 2)) = (ZMod 2) ∙ vec6Equiv.symm 10 := by
  rw [ptQ1_6_def, coe_lineVertex]

@[simp, grind =] lemma coe_ptQ2_6 :
    (ptQ2_6 : Submodule (ZMod 2) (Fin 6 → ZMod 2)) = (ZMod 2) ∙ vec6Equiv.symm 14 := by
  rw [ptQ2_6_def, coe_lineVertex]

lemma ptR6_ne_ptQ1_6 : ptR6 ≠ ptQ1_6 := fun h ↦ by
  rw [ptR6_def, ptQ1_6_def, lineVertex_eq_iff_zmod_two] at h
  exact absurd (congrArg vec6Equiv h) (by decide)

lemma ptR6_ne_ptQ2_6 : ptR6 ≠ ptQ2_6 := fun h ↦ by
  rw [ptR6_def, ptQ2_6_def, lineVertex_eq_iff_zmod_two] at h
  exact absurd (congrArg vec6Equiv h) (by decide)

lemma ptQ1_6_ne_ptQ2_6 : ptQ1_6 ≠ ptQ2_6 := fun h ↦ by
  rw [ptQ1_6_def, ptQ2_6_def, lineVertex_eq_iff_zmod_two] at h
  exact absurd (congrArg vec6Equiv h) (by decide)

lemma vertices_r1Sub6 :
    {P : Vertex (ZMod 2) (Fin 6 → ZMod 2) | P.1 ≤ r1Sub6} = {ptR6, ptQ1_6, ptQ2_6} := by
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, r1Sub6_eq_line6OfBits,
    vertex_le_iff_nonzeroVec6_mem]
  rw [mem_line6OfBits_iff]
  have hnz : vec6Equiv (nonzeroVec6EquivVertex.symm P).1 ≠ 0 :=
    mt (vec6Equiv_eq_zero_iff _).mp (nonzeroVec6EquivVertex.symm P).2
  simp only [hnz, false_or, bitInLine6, Bool.or_eq_true, beq_iff_eq,
    (by decide : bitAdd6 4 10 = 14)]
  have heq_bit : ∀ (Q : Vertex (ZMod 2) (Fin 6 → ZMod 2)) (k : Fin 64) (hk : k ≠ 0),
      Q = lineVertex (ZMod 2) (symm_bit6_ne_zero hk) ↔
        vec6Equiv (nonzeroVec6EquivVertex.symm Q).1 = k := fun Q k hk ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, nonzeroVec6EquivVertex_symm_lineVertex, vec6Equiv.apply_symm_apply]
    · apply nonzeroVec6_inj
      rw [nonzeroVec6EquivVertex_symm_lineVertex]
      exact vec6Equiv.injective (h.trans (vec6Equiv.apply_symm_apply k).symm)
  rw [ptR6_def, ptQ1_6_def, ptQ2_6_def, heq_bit P 4 (by decide), heq_bit P 10 (by decide),
    heq_bit P 14 (by decide), or_assoc]

lemma sigma0Sub_eq_map_badexSolid1 : sigma0Sub = badexSolid1.map embed5to6 := by
  ext v
  simp only [mem_sigma0Sub_iff, Submodule.mem_map, mem_badexSolid1_iff]
  constructor
  · rintro ⟨hv5, hsum⟩
    refine ⟨fun i ↦ v i.castSucc, hsum, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change embed5to6 (fun k : Fin 5 ↦ v k.castSucc) 5 = v 5
      rw [embed5to6_apply_last, hv5]
    · exact embed5to6_apply_castSucc (fun k : Fin 5 ↦ v k.castSucc) j
  · rintro ⟨w, hsum, rfl⟩
    refine ⟨embed5to6_apply_last w, ?_⟩
    simpa [embed5to6_apply] using hsum

lemma finrank_sigma0Sub : Module.finrank (ZMod 2) sigma0Sub = 4 := by
  rw [sigma0Sub_eq_map_badexSolid1,
    (Submodule.equivMapOfInjective embed5to6 embed5to6_injective _).symm.finrank_eq]
  have h := badexSolid_characterization.2 badexSolid1 (by simp)
  exact h.1

theorem hyperplanes_containing_sigma0Sub {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hH : Module.finrank (ZMod 2) H = 5) (hS : sigma0Sub ≤ H) :
    H = h0Sub ∨ H = h1Sub ∨ H = h2Sub := by
  obtain ⟨c, hc0, rfl⟩ := exists_hyperplane6OfNormal_eq hH
  let cb := vec6Equiv c
  have hcb0 : cb ≠ 0 := fun h ↦ hc0 ((vec6Equiv_eq_zero_iff c).mp h)
  have hcsymm : hyperplane6OfNormal c = hyperplane6OfNormal (vec6Equiv.symm cb) := by
    simp [cb, vec6Equiv.symm_apply_apply]
  have hle : ∀ v : Fin 64,
      dotZeroBit6 32 v = true → dotZeroBit6 27 v = true → dotZeroBit6 cb v = true := by
    intro v hv32 hv27
    rw [dotZeroBit6_eq_true_iff] at hv32 hv27 ⊢
    rw [← mem_hyperplane6OfNormal_iff, ← h0Sub_def] at hv32
    rw [← mem_hyperplane6OfNormal_iff, ← h1Sub_def] at hv27
    have hmem : vec6Equiv.symm v ∈ hyperplane6OfNormal c := hS ⟨hv32, hv27⟩
    rwa [hcsymm, mem_hyperplane6OfNormal_iff] at hmem
  have hdec : (List.finRange 64).all (fun k ↦ k == 0 ||
      !((List.finRange 64).all fun v ↦ !(dotZeroBit6 32 v && dotZeroBit6 27 v) ||
        dotZeroBit6 k v) || (k == 32 || k == 27 || k == 59)) = true := by decide
  have hk := List.all_eq_true.mp hdec cb (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    beq_iff_eq] at hk
  have hcb : cb = 32 ∨ cb = 27 ∨ cb = 59 := by
    rcases hk with (h0 | hnot) | ((h32 | h27) | h59)
    · exact absurd h0 hcb0
    · exfalso
      have hnot' : ((List.finRange 64).all fun v ↦
          !(dotZeroBit6 32 v && dotZeroBit6 27 v) || dotZeroBit6 cb v) = true :=
        List.all_eq_true.mpr fun v _ ↦ by
          by_cases h32 : dotZeroBit6 32 v = true <;>
            by_cases h27 : dotZeroBit6 27 v = true <;>
            simp [h32, h27, hle v]
      exact absurd hnot' (by simpa using hnot)
    · exact Or.inl h32
    · exact Or.inr (Or.inl h27)
    · exact Or.inr (Or.inr h59)
  rcases hcb with h | h | h
  · left; rw [hcsymm, h, ← h0Sub_def]
  · right; left; rw [hcsymm, h, ← h1Sub_def]
  · right; right; rw [hcsymm, h, ← h2Sub_def]

/-- Lift a vertex of $\mathrm{PG}(4, 2)$ along `embed5to6` to a vertex of $\mathrm{PG}(5, 2)$. -/
noncomputable def liftVertex5 (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) :
    Vertex (ZMod 2) (Fin 6 → ZMod 2) :=
  liftVertex h0Sub (mapVertex embed5to6Equiv P)

lemma liftVertex5_def (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) :
    liftVertex5 P = liftVertex h0Sub (mapVertex embed5to6Equiv P) := by
  unfold liftVertex5; rfl

@[simp, grind =]
lemma coe_liftVertex5 (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) :
    (liftVertex5 P : Submodule (ZMod 2) (Fin 6 → ZMod 2)) = P.1.map embed5to6 := by
  rw [liftVertex5_def, coe_liftVertex, coe_mapVertex, ← Submodule.map_comp]
  have hcomp : h0Sub.subtype.comp embed5to6Equiv.toLinearMap = embed5to6 := by
    ext v i; rfl
  rw [hcomp]

lemma liftVertex5_injective : Function.Injective liftVertex5 := by
  intro P Q h
  exact (mapVertex embed5to6Equiv).injective ((liftVertex_injective h0Sub) h)

/-- The embedded `badexLines` inside $H_0 \le \mathrm{PG}(5, 2)$. -/
def badex6Lines : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  (Submodule.map embed5to6) '' badexLines

/-- The embedded special points `badexQ` inside $H_0 \le \mathrm{PG}(5, 2)$. -/
noncomputable def badex6Q : Set (Vertex (ZMod 2) (Fin 6 → ZMod 2)) :=
  liftVertex5 '' badexQ

lemma badex6Lines_def : badex6Lines = (Submodule.map embed5to6) '' badexLines := by
  unfold badex6Lines; rfl

lemma badex6Q_def : badex6Q = liftVertex5 '' badexQ := by
  unfold badex6Q; rfl

lemma isSubspaceGraph_badex6Lines : IsSubspaceGraph badex6Lines := by
  refine isSubspaceGraph_iff.mpr ?_
  rintro _ ⟨e, he, rfl⟩
  rw [(Submodule.equivMapOfInjective embed5to6 embed5to6_injective e).symm.finrank_eq]
  exact isSubspaceGraph_badexLines.finrank_eq he

lemma ncard_badex6Lines : badex6Lines.ncard = 15 := by
  rw [badex6Lines_def, Set.ncard_image_of_injective _
    (Submodule.map_injective_of_injective embed5to6_injective), ncard_badexLines]

lemma ncard_badex6Q : badex6Q.ncard = 7 := by
  rw [badex6Q_def, Set.ncard_image_of_injective _ liftVertex5_injective, ncard_badexQ]

lemma badex6Lines_subset_le_h0Sub {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (he : e ∈ badex6Lines) : e ≤ h0Sub := by
  obtain ⟨e₀, _, rfl⟩ := he
  rintro _ ⟨v, _, rfl⟩
  exact mem_h0Sub_iff.mpr (embed5to6_apply_last v)

lemma badex6Q_subset_le_h0Sub {P : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (hP : P ∈ badex6Q) : P.1 ≤ h0Sub := by
  obtain ⟨Q, _, rfl⟩ := hP
  rw [coe_liftVertex5]
  rintro _ ⟨v, _, rfl⟩
  exact mem_h0Sub_iff.mpr (embed5to6_apply_last v)

lemma liftVertex5_badexP3 : liftVertex5 badexP3 = ptR6 := by
  apply Subtype.ext
  rw [coe_liftVertex5, coe_badexP3, coe_ptR6, Submodule.map_span, Set.image_singleton]
  have hv0 : vec5Equiv.symm 4 = (![(0 : ZMod 2), 0, 1, 0, 0] : Fin 5 → ZMod 2) :=
    symm_bit5_eq (by decide)
  have hv : embed5to6 ![0, 0, 1, 0, 0] = vec6Equiv.symm 4 := by
    rw [← hv0]; exact embed5to6_vec5Equiv_symm 4
  rw [hv]

lemma r1Sub5_mem_badexLines : r1Sub5 ∈ badexLines := by
  rw [r1Sub5_def,
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 1, 0] = 10),
    mem_badexLines_iff]
  right; right; right; right; right; right; right; right; left; rfl

lemma r1Sub6_mem_badex6Lines : r1Sub6 ∈ badex6Lines := by
  rw [r1Sub6_eq_map_r1Sub5]
  exact ⟨r1Sub5, r1Sub5_mem_badexLines, rfl⟩

lemma ptR6_mem_badex6Q : ptR6 ∈ badex6Q := by
  rw [← liftVertex5_badexP3]
  exact ⟨badexP3, by simp, rfl⟩

lemma hyperplaneLines_h0Sub_iff_comapLines (E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))) :
    comapLines h0Sub E = (Submodule.map embed5to6Equiv.toLinearMap) '' badexLines ↔
      hyperplaneLines E h0Sub = badex6Lines := by
  have hcomp : h0Sub.subtype.comp embed5to6Equiv.toLinearMap = embed5to6 := by
    ext v i; simp [embed5to6Equiv_apply]
  have himg : (Submodule.map h0Sub.subtype) ''
      ((Submodule.map embed5to6Equiv.toLinearMap) '' badexLines) = badex6Lines := by
    rw [badex6Lines_def, ← Set.image_comp]
    ext e
    simp only [Set.mem_image, Function.comp_apply, ← Submodule.map_comp, hcomp]
  have hcomap : (Submodule.map h0Sub.subtype) '' comapLines h0Sub E = hyperplaneLines E h0Sub := by
    ext e
    simp only [Set.mem_image, mem_comapLines_iff, mem_hyperplaneLines_iff]
    refine ⟨?_, fun ⟨heE, heH⟩ ↦ ⟨e.comap h0Sub.subtype, ?_, ?_⟩⟩
    · rintro ⟨e', he', rfl⟩
      exact ⟨he', Submodule.map_subtype_le h0Sub e'⟩
    · rwa [Submodule.map_comap_subtype, inf_eq_right.mpr heH]
    · rw [Submodule.map_comap_subtype, inf_eq_right.mpr heH]
  constructor
  · intro h
    rw [← hcomap, h, himg]
  · intro h
    have hinj : Function.Injective (Submodule.map h0Sub.subtype) :=
      Submodule.map_injective_of_injective h0Sub.injective_subtype
    exact Set.image_injective.mpr hinj (hcomap.trans (h.trans himg.symm))

/-- The 15 generator pairs `(a, b)` for `badexLines` in `Fin 32`. -/
@[expose] def badex5Pairs : List (Fin 32 × Fin 32) :=
  [(1, 2), (2, 4), (4, 8), (8, 16), (16, 1), (1, 19), (19, 12),
   (2, 5), (4, 10), (12, 23), (8, 20), (16, 9), (19, 13), (11, 22), (21, 26)]

/-- The 15 generator pairs `(a, b)` for `badex6Lines` in `Fin 64`. -/
@[expose] def badex6Pairs : List (Fin 64 × Fin 64) :=
  badex5Pairs.map (fun p ↦ (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩))

lemma badexLines_eq_badex5Pairs :
    badexLines = (fun p : Fin 32 × Fin 32 ↦ line5OfBits p.1 p.2) '' {p | p ∈ badex5Pairs} := by
  rw [badexLines_def]; ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq,
    badex5Pairs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, line5OfBits_def,
    symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 0, 0] = 1),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 0, 0] = 2),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
    symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 1, 0, 0] = 5),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8),
    symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 1, 0] = 9),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 1, 0] = 10),
    symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 1, 0] = 11),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 1, 0] = 12),
    symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 1, 1, 0] = 13),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 0, 1] = 16),
    symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 0, 1] = 19),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 1] = 20),
    symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 1, 0, 1] = 21),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 1, 0, 1] = 22),
    symm_bit5_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 1, 0, 1] = 23),
    symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 1, 1] = 26), eq_comm (a := e)]

lemma badex6Lines_eq_badex6Pairs :
    badex6Lines = (fun p : Fin 64 × Fin 64 ↦ line6OfBits p.1 p.2) '' {p | p ∈ badex6Pairs} := by
  rw [badex6Lines_def, badexLines_eq_badex5Pairs, ← Set.image_comp]
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq, badex6Pairs, List.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩), ⟨p, hp, rfl⟩, ?_⟩
    rw [line5OfBits_def, line6OfBits_def, Submodule.map_span, Set.image_insert_eq,
      Set.image_singleton, embed5to6_vec5Equiv_symm, embed5to6_vec5Equiv_symm]
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    rw [line5OfBits_def, line6OfBits_def, Submodule.map_span, Set.image_insert_eq,
      Set.image_singleton, embed5to6_vec5Equiv_symm, embed5to6_vec5Equiv_symm]

lemma badexLines_inter_badexSolid1 :
    {e ∈ badexLines | e ≤ badexSolid1} = {r1Sub5} := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he, hle⟩
    have huniq := (badexSolid_characterization.2 badexSolid1 (by simp)).2.1
    have hr : r1Sub5 ∈ {l ∈ badexLines | l ≤ badexSolid1} := by
      refine ⟨r1Sub5_mem_badexLines, ?_⟩
      rw [r1Sub5_def, Submodule.span_le]
      rintro x (rfl | rfl)
      · rw [SetLike.mem_coe, mem_badexSolid1_iff,
          symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4)]
        decide
      · rw [SetLike.mem_coe, mem_badexSolid1_iff,
          symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 1, 0] = 10)]
        decide
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp huniq
    have hae : e ∈ ({a} : Set _) := ha ▸ (⟨he, hle⟩ : e ∈ {l ∈ badexLines | l ≤ badexSolid1})
    have har : r1Sub5 ∈ ({a} : Set _) := ha ▸ hr
    exact (Set.mem_singleton_iff.mp hae).trans (Set.mem_singleton_iff.mp har).symm
  · rintro rfl
    refine ⟨r1Sub5_mem_badexLines, ?_⟩
    rw [r1Sub5_def, Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, mem_badexSolid1_iff,
        symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4)]
      decide
    · rw [SetLike.mem_coe, mem_badexSolid1_iff,
        symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 1, 0] = 10)]
      decide

lemma badexQ_inter_badexSolid1 :
    {P ∈ badexQ | P.1 ≤ badexSolid1} = {badexP3} := by
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hP, hle⟩
    have huniq := (badexSolid_characterization.2 badexSolid1 (by simp)).2.2.2.2.2.1
    have hp3 : badexP3 ∈ {Q ∈ badexQ | Q.1 ≤ badexSolid1} := by
      refine ⟨by simp, ?_⟩
      rw [coe_badexP3, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_badexSolid1_iff]
      decide
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp huniq
    have haP : P ∈ ({a} : Set _) := ha ▸ (⟨hP, hle⟩ : P ∈ {Q ∈ badexQ | Q.1 ≤ badexSolid1})
    have ha3 : badexP3 ∈ ({a} : Set _) := ha ▸ hp3
    exact (Set.mem_singleton_iff.mp haP).trans (Set.mem_singleton_iff.mp ha3).symm
  · rintro rfl
    refine ⟨by simp, ?_⟩
    rw [coe_badexP3, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_badexSolid1_iff]
    decide

lemma badex6Lines_inter_sigma0Sub :
    {e ∈ badex6Lines | e ≤ sigma0Sub} = {r1Sub6} := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, badex6Lines_def, Set.mem_image,
    sigma0Sub_eq_map_badexSolid1, r1Sub6_eq_map_r1Sub5]
  constructor
  · rintro ⟨⟨e₀, he₀, rfl⟩, hle⟩
    have hle5 : e₀ ≤ badexSolid1 := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hle (Submodule.mem_map_of_mem hx)
      exact embed5to6_injective hyx ▸ hy
    have heq : e₀ ∈ ({r1Sub5} : Set _) := badexLines_inter_badexSolid1 ▸ ⟨he₀, hle5⟩
    rw [Set.mem_singleton_iff] at heq
    rw [heq]
  · rintro rfl
    refine ⟨⟨r1Sub5, r1Sub5_mem_badexLines, rfl⟩, Submodule.map_mono ?_⟩
    exact (badexLines_inter_badexSolid1.symm.subset rfl).2

lemma badex6Q_inter_sigma0Sub :
    {P ∈ badex6Q | P.1 ≤ sigma0Sub} = {ptR6} := by
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, badex6Q_def, Set.mem_image,
    sigma0Sub_eq_map_badexSolid1, ← liftVertex5_badexP3]
  constructor
  · rintro ⟨⟨Q, hQ, rfl⟩, hle⟩
    rw [coe_liftVertex5] at hle
    have hle5 : Q.1 ≤ badexSolid1 := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hle (Submodule.mem_map_of_mem hx)
      exact embed5to6_injective hyx ▸ hy
    have heq : Q ∈ ({badexP3} : Set _) := badexQ_inter_badexSolid1 ▸ ⟨hQ, hle5⟩
    rw [Set.mem_singleton_iff] at heq
    rw [heq]
  · rintro rfl
    refine ⟨⟨badexP3, by simp, rfl⟩, ?_⟩
    rw [coe_liftVertex5]
    exact Submodule.map_mono (badexQ_inter_badexSolid1.symm.subset rfl).2

lemma ncard_badex6Lines_through_eq_three_iff {P : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (hP : P.1 ≤ h0Sub) :
    ({e ∈ badex6Lines | P.1 ≤ e}).ncard = 3 ↔ P ∈ badex6Q := by
  let Q : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
    (mapVertex embed5to6Equiv).symm (comapVertexH h0Sub hP)
  have hPQ : liftVertex5 Q = P := by
    rw [liftVertex5_def, Equiv.apply_symm_apply, liftVertex_comapVertexH]
  have hset : {e ∈ badex6Lines | P.1 ≤ e} =
      (Submodule.map embed5to6) '' {e₀ ∈ badexLines | Q.1 ≤ e₀} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_image, badex6Lines_def]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩, hPe⟩
      refine ⟨e₀, ⟨he₀, fun x hx ↦ ?_⟩, rfl⟩
      rw [← hPQ, coe_liftVertex5] at hPe
      obtain ⟨y, hy, hyx⟩ := hPe (Submodule.mem_map_of_mem hx)
      exact embed5to6_injective hyx ▸ hy
    · rintro ⟨e₀, ⟨he₀, hQe⟩, rfl⟩
      exact ⟨⟨e₀, he₀, rfl⟩, by rw [← hPQ, coe_liftVertex5]; exact Submodule.map_mono hQe⟩
  rw [hset, Set.ncard_image_of_injective _
    (Submodule.map_injective_of_injective embed5to6_injective)]
  have hQmem : P ∈ badex6Q ↔ Q ∈ badexQ := by
    rw [← hPQ, badex6Q_def, liftVertex5_injective.mem_set_image]
  rw [hQmem]
  constructor
  · intro h3
    by_contra hnot
    have h1 := ncard_badexLines_through_eq_one_of_notMem_badexQ hnot
    omega
  · intro hQ
    exact (ncard_badexLines_through_eq_three_of_mem_badexQ hQ).1

lemma ncard_badex6Lines_through_eq_one_of_notMem {P : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (hP : P.1 ≤ h0Sub) (hnot : P ∉ badex6Q) :
    ({e ∈ badex6Lines | P.1 ≤ e}).ncard = 1 := by
  let Q : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
    (mapVertex embed5to6Equiv).symm (comapVertexH h0Sub hP)
  have hPQ : liftVertex5 Q = P := by
    rw [liftVertex5_def, Equiv.apply_symm_apply, liftVertex_comapVertexH]
  have hnotQ : Q ∉ badexQ := fun h ↦ hnot (hPQ ▸ Set.mem_image_of_mem _ h)
  have hset : {e ∈ badex6Lines | P.1 ≤ e} =
      (Submodule.map embed5to6) '' {e₀ ∈ badexLines | Q.1 ≤ e₀} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_image, badex6Lines_def]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩, hPe⟩
      refine ⟨e₀, ⟨he₀, fun x hx ↦ ?_⟩, rfl⟩
      rw [← hPQ, coe_liftVertex5] at hPe
      obtain ⟨y, hy, hyx⟩ := hPe (Submodule.mem_map_of_mem hx)
      exact embed5to6_injective hyx ▸ hy
    · rintro ⟨e₀, ⟨he₀, hQe⟩, rfl⟩
      exact ⟨⟨e₀, he₀, rfl⟩, by rw [← hPQ, coe_liftVertex5]; exact Submodule.map_mono hQe⟩
  rw [hset, Set.ncard_image_of_injective _
    (Submodule.map_injective_of_injective embed5to6_injective)]
  exact ncard_badexLines_through_eq_one_of_notMem_badexQ hnotQ

lemma hyperplaneSpecialPts_h0Sub_eq_badex6Q
    {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))} (hE : IsQDeza E 2 1 0)
    (hH0 : hyperplaneLines E h0Sub = badex6Lines) :
    hyperplaneSpecialPts hE.isRegular h0Sub = badex6Q := by
  ext P
  have h6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := Module.finrank_fin_fun (ZMod 2)
  constructor
  · intro hP
    have hPH := hyperplaneSpecialPts_subset_le hP
    rw [← ncard_badex6Lines_through_eq_three_iff hPH, ← hH0]
    exact (ncard_hyperplaneLines_through_eq_three_iff h6 hE finrank_h0Sub hPH).mpr hP
  · intro hP
    have hPH := badex6Q_subset_le_h0Sub hP
    rw [← ncard_hyperplaneLines_through_eq_three_iff h6 hE finrank_h0Sub hPH, hH0]
    exact (ncard_badex6Lines_through_eq_three_iff hPH).mpr hP

end HyperplaneConfigPG5

end Papers.arxiv_2405_13230
