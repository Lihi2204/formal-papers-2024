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

public import Papers.arxiv_2405_13230.BitVecBridge
public import Papers.arxiv_2405_13230.DezaGeneral

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Singer Group and Normalizer Structure in $\mathrm{GL}(6, 2)$

Formalizes the subgroup structure of Example `\label{ex:singer}` (`lines 492–504`) of
Crnković, De Boeck, Pavese, and Švob, *$q$-Analogs of divisible design graphs and Deza graphs*
(`main.tex`), under standard Lean axioms; the $11$ line orbits,
three $(6, 2, 1, 0; 2)$ $q$-Deza graphs, stabilizers, and $(6t, 2, 1, 0; 2)$ corollary are in
`Papers.arxiv_2405_13230.SingerOrbits`.

## Main declarations

- `Papers.arxiv_2405_13230.singerMat`, `singerPhiMat`, `singerFrobMat`, `singerGL`,
  `singerPhiGL`, `singerFrobGL`: explicit $\sigma$, $\varphi$, and Frobenius $F$ in
  $\mathrm{GL}(6, 2)$.
- `Papers.arxiv_2405_13230.singerH`, `singerK`, `singerG0`, `singerG2`, `singerNormalizer`,
  `singerHPGL`, `singerKPGL`, `singerNormalizerPGL`: $H$, $N$ (order $378$), and the four
  order-$63$ subgroups in three conjugacy classes, plus point-transitivity results.
-/

public section
namespace Papers.arxiv_2405_13230
open PaperLib.SubspaceGraph
open scoped Matrix

section BitMatHelpers
private structure BitMat6 where (r0 r1 r2 r3 r4 r5 : Fin 64) deriving DecidableEq
private def BitMat6.toFun (m : BitMat6) : Fin 6 → Fin 64
  | 0 => m.r0 | 1 => m.r1 | 2 => m.r2 | 3 => m.r3 | 4 => m.r4 | 5 => m.r5
private def bitOneMat : BitMat6 := ⟨1, 2, 4, 8, 16, 32⟩
private lemma xor_lt64 {a b : ℕ} (ha : a < 64) (hb : b < 64) : a ^^^ b < 64 := by
  simpa using Nat.xor_lt_two_pow (n := 6) ha hb
private lemma ite_lt64 (p : Prop) [Decidable p] (r : Fin 64) : (if p then r.1 else 0) < 64 := by
  split_ifs <;> simp [r.2]
private def BitMat6.vecMul (v : Fin 64) (m : BitMat6) : Fin 64 :=
  ⟨(if v.1 % 2 = 1 then m.r0.1 else 0) ^^^ ((if (v.1 / 2) % 2 = 1 then m.r1.1 else 0) ^^^
    ((if (v.1 / 4) % 2 = 1 then m.r2.1 else 0) ^^^ ((if (v.1 / 8) % 2 = 1 then m.r3.1 else 0) ^^^
    ((if (v.1 / 16) % 2 = 1 then m.r4.1 else 0) ^^^
      (if (v.1 / 32) % 2 = 1 then m.r5.1 else 0))))),
    xor_lt64 (ite_lt64 _ m.r0) (xor_lt64 (ite_lt64 _ m.r1) (xor_lt64 (ite_lt64 _ m.r2)
      (xor_lt64 (ite_lt64 _ m.r3) (xor_lt64 (ite_lt64 _ m.r4) (ite_lt64 _ m.r5)))))⟩
private def BitMat6.mul (a b : BitMat6) : BitMat6 :=
  ⟨BitMat6.vecMul a.r0 b, BitMat6.vecMul a.r1 b, BitMat6.vecMul a.r2 b,
    BitMat6.vecMul a.r3 b, BitMat6.vecMul a.r4 b, BitMat6.vecMul a.r5 b⟩
private def bitToMatrix6 (B : Fin 6 → Fin 64) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  fun i ↦ vec6Equiv.symm (B i)
private lemma matrix6ToBit_bitToMatrix6 (B : Fin 6 → Fin 64) :
    matrix6ToBit (bitToMatrix6 B) = B :=
  funext fun i ↦ Fin.ext (congrArg Fin.val (vec6Equiv.apply_symm_apply (B i)))
private lemma BitMat6.toFun_inj {a b : BitMat6} (h : a.toFun = b.toFun) : a = b := by
  have h' := congrFun h; cases a; cases b; simp only [BitMat6.toFun] at h'
  have := h' 0; have := h' 1; have := h' 2; have := h' 3; have := h' 4; have := h' 5; simp_all
private lemma BitMat6.mul_eq (a b : BitMat6) : (a.mul b).toFun = bitMatMul6 a.toFun b.toFun := by
  ext i; fin_cases i <;> rw [bitMatMul6_apply] <;>
    exact congrArg Fin.val (Fin.ext (by rw [bitVec6Mul_val]; rfl))
private lemma bit_one : matrix6ToBit (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) = bitOneMat.toFun := by
  ext i; fin_cases i <;> decide
private def singerHTable : Array BitMat6 := #[
  ⟨1,2,4,8,16,32⟩,⟨2,4,8,16,32,27⟩,⟨4,8,16,32,27,54⟩,⟨8,16,32,27,54,55⟩,⟨16,32,27,54,55,53⟩,
  ⟨32,27,54,55,53,49⟩,⟨27,54,55,53,49,57⟩,⟨54,55,53,49,57,41⟩,⟨55,53,49,57,41,9⟩,
  ⟨53,49,57,41,9,18⟩,⟨49,57,41,9,18,36⟩,⟨57,41,9,18,36,19⟩,⟨41,9,18,36,19,38⟩,
  ⟨9,18,36,19,38,23⟩,⟨18,36,19,38,23,46⟩,⟨36,19,38,23,46,7⟩,⟨19,38,23,46,7,14⟩,
  ⟨38,23,46,7,14,28⟩,⟨23,46,7,14,28,56⟩,⟨46,7,14,28,56,43⟩,⟨7,14,28,56,43,13⟩,
  ⟨14,28,56,43,13,26⟩,⟨28,56,43,13,26,52⟩,⟨56,43,13,26,52,51⟩,⟨43,13,26,52,51,61⟩,
  ⟨13,26,52,51,61,33⟩,⟨26,52,51,61,33,25⟩,⟨52,51,61,33,25,50⟩,⟨51,61,33,25,50,63⟩,
  ⟨61,33,25,50,63,37⟩,⟨33,25,50,63,37,17⟩,⟨25,50,63,37,17,34⟩,⟨50,63,37,17,34,31⟩,
  ⟨63,37,17,34,31,62⟩,⟨37,17,34,31,62,39⟩,⟨17,34,31,62,39,21⟩,⟨34,31,62,39,21,42⟩,
  ⟨31,62,39,21,42,15⟩,⟨62,39,21,42,15,30⟩,⟨39,21,42,15,30,60⟩,⟨21,42,15,30,60,35⟩,
  ⟨42,15,30,60,35,29⟩,⟨15,30,60,35,29,58⟩,⟨30,60,35,29,58,47⟩,⟨60,35,29,58,47,5⟩,
  ⟨35,29,58,47,5,10⟩,⟨29,58,47,5,10,20⟩,⟨58,47,5,10,20,40⟩,⟨47,5,10,20,40,11⟩,
  ⟨5,10,20,40,11,22⟩,⟨10,20,40,11,22,44⟩,⟨20,40,11,22,44,3⟩,⟨40,11,22,44,3,6⟩,
  ⟨11,22,44,3,6,12⟩,⟨22,44,3,6,12,24⟩,⟨44,3,6,12,24,48⟩,⟨3,6,12,24,48,59⟩,
  ⟨6,12,24,48,59,45⟩,⟨12,24,48,59,45,1⟩,⟨24,48,59,45,1,2⟩,⟨48,59,45,1,2,4⟩,
  ⟨59,45,1,2,4,8⟩,⟨45,1,2,4,8,16⟩]
private def singerHMat (i : Fin 63) : BitMat6 :=
  singerHTable[i.1]'(by have : singerHTable.size = 63 := rfl; omega)
private def singerR0InvTable : Array (Fin 63) := #[
  0,0,1,56,2,49,57,20,3,13,50,53,58,25,21,42,4,35,14,16,51,40,54,18,59,31,26,6,22,46,43,37,5,
  30,36,45,15,34,17,39,52,12,41,24,55,62,19,48,60,10,32,28,27,9,7,8,23,11,47,61,44,29,38,33]
private def singerR0Inv (k : Fin 64) : Fin 63 :=
  singerR0InvTable[k.1]'(by have : singerR0InvTable.size = 64 := rfl; omega)
end BitMatHelpers

section ExplicitGenerators
/-- Explicit Singer matrix $\sigma$ in $\mathrm{GL}(6, 2)$ from `\label{ex:singer}`. -/
def singerMat : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,1,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1],![1,1,0,1,1,0]]
theorem singerMat_def : singerMat = ![![0,1,0,0,0,0],![0,0,1,0,0,0],![0,0,0,1,0,0],
    ![0,0,0,0,1,0],![0,0,0,0,0,1],![1,1,0,1,1,0]] := by unfold singerMat; rfl
@[simp, grind =] theorem matrix6ToBit_singerMat :
    matrix6ToBit singerMat = ![2, 4, 8, 16, 32, 27] := by unfold singerMat; decide
/-- Explicit matrix $\varphi$ in $\mathrm{GL}(6, 2)$ from `\label{ex:singer}`. -/
def singerPhiMat : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![0,0,0,1,0,1],![1,1,0,0,0,0],![0,0,0,0,1,1],![0,1,0,0,0,0],![0,0,0,0,0,1],![1,0,1,0,1,1]]
theorem singerPhiMat_def : singerPhiMat = ![![0,0,0,1,0,1],![1,1,0,0,0,0],![0,0,0,0,1,1],
    ![0,1,0,0,0,0],![0,0,0,0,0,1],![1,0,1,0,1,1]] := by unfold singerPhiMat; rfl
@[simp, grind =] theorem matrix6ToBit_singerPhiMat :
    matrix6ToBit singerPhiMat = ![40, 3, 48, 2, 32, 53] := by unfold singerPhiMat; decide
/-- Frobenius automorphism $F$ of $\mathbb{F}_{2^6}$ over $\mathbb{F}_2$ in the companion
basis, satisfying $\sigma F = F \sigma^2$. -/
def singerFrobMat : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,1,0],![1,1,0,1,1,0],![1,1,1,0,1,1],![1,0,0,0,1,1]]
theorem singerFrobMat_def : singerFrobMat = ![![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,1,0],
    ![1,1,0,1,1,0],![1,1,1,0,1,1],![1,0,0,0,1,1]] := by unfold singerFrobMat; rfl
@[simp, grind =] theorem matrix6ToBit_singerFrobMat :
    matrix6ToBit singerFrobMat = ![1, 4, 16, 27, 55, 49] := by unfold singerFrobMat; decide

private def singerBitMat : BitMat6 := ⟨2, 4, 8, 16, 32, 27⟩
private def singerPhiBitMat : BitMat6 := ⟨40, 3, 48, 2, 32, 53⟩
private def singerFrobBitMat : BitMat6 := ⟨1, 4, 16, 27, 55, 49⟩
private lemma bmFun {a b c d e f : Fin 64} {M : Matrix (Fin 6) (Fin 6) (ZMod 2)}
    (h : matrix6ToBit M = ![a, b, c, d, e, f]) :
    (⟨a, b, c, d, e, f⟩ : BitMat6).toFun = matrix6ToBit M := by rw [h]; ext i; fin_cases i <;> rfl
private def mkBitGL (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) (a b : BitMat6)
    (ha : a.toFun = matrix6ToBit M) (h1 : a.mul b = bitOneMat) (h2 : b.mul a = bitOneMat) :
    GL (Fin 6) (ZMod 2) :=
  ⟨M, bitToMatrix6 b.toFun,
    matrix6ToBit_injective (by rw [matrix6ToBit_mul, matrix6ToBit_bitToMatrix6, ← ha,
      ← BitMat6.mul_eq, h1, bit_one]),
    matrix6ToBit_injective (by rw [matrix6ToBit_mul, matrix6ToBit_bitToMatrix6, ← ha,
      ← BitMat6.mul_eq, h2, bit_one])⟩

/-- Singer generator $\sigma \in \mathrm{GL}(6, 2)$. -/
def singerGL : GL (Fin 6) (ZMod 2) := mkBitGL singerMat singerBitMat ⟨45, 1, 2, 4, 8, 16⟩
  (bmFun matrix6ToBit_singerMat) (by decide) (by decide)
@[simp, grind =] theorem coe_singerGL :
    (singerGL : Matrix (Fin 6) (Fin 6) (ZMod 2)) = singerMat := by unfold singerGL mkBitGL; rfl
/-- Generator $\varphi \in \mathrm{GL}(6, 2)$ of $K = \langle \sigma^3, \varphi \rangle$. -/
def singerPhiGL : GL (Fin 6) (ZMod 2) := mkBitGL singerPhiMat singerPhiBitMat
  ⟨10, 8, 46, 17, 20, 16⟩ (bmFun matrix6ToBit_singerPhiMat) (by decide) (by decide)
@[simp, grind =] theorem coe_singerPhiGL : (singerPhiGL : Matrix (Fin 6) (Fin 6) (ZMod 2)) =
    singerPhiMat := by unfold singerPhiGL mkBitGL; rfl
/-- Frobenius element $F \in \mathrm{GL}(6, 2)$ normalizing $H = \langle \sigma \rangle$. -/
def singerFrobGL : GL (Fin 6) (ZMod 2) := mkBitGL singerFrobMat singerFrobBitMat
  ⟨1, 50, 2, 63, 4, 37⟩ (bmFun matrix6ToBit_singerFrobMat) (by decide) (by decide)
@[simp, grind =] theorem coe_singerFrobGL : (singerFrobGL : Matrix (Fin 6) (Fin 6) (ZMod 2)) =
    singerFrobMat := by unfold singerFrobGL mkBitGL; rfl

private lemma bit_s : matrix6ToBit singerGL.1 = singerBitMat.toFun := by
  rw [coe_singerGL, ← bmFun matrix6ToBit_singerMat]; rfl
private lemma bit_p : matrix6ToBit singerPhiGL.1 = singerPhiBitMat.toFun := by
  rw [coe_singerPhiGL, ← bmFun matrix6ToBit_singerPhiMat]; rfl
private lemma bit_f : matrix6ToBit singerFrobGL.1 = singerFrobBitMat.toFun := by
  rw [coe_singerFrobGL, ← bmFun matrix6ToBit_singerFrobMat]; rfl
private lemma coe_mul_bit {a b : GL (Fin 6) (ZMod 2)} {A B : BitMat6}
    (ha : matrix6ToBit a.1 = A.toFun) (hb : matrix6ToBit b.1 = B.toFun) :
    matrix6ToBit (a * b).1 = (A.mul B).toFun := by
  rw [Matrix.GeneralLinearGroup.coe_mul, matrix6ToBit_mul, ha, hb, ← BitMat6.mul_eq]
private lemma gl_eq_of_bit {a b : GL (Fin 6) (ZMod 2)} {A B : BitMat6}
    (ha : matrix6ToBit a.1 = A.toFun) (hb : matrix6ToBit b.1 = B.toFun) (hab : A = B) : a = b :=
  Matrix.GeneralLinearGroup.ext fun i j ↦ congrFun (congrFun (matrix6ToBit_injective
    (ha.trans ((congrArg BitMat6.toFun hab).trans hb.symm))) i) j
private lemma orderOf_gl_of_bit {g : GL (Fin 6) (ZMod 2)} {n : ℕ} (hn : 0 < n) (hpow : g ^ n = 1)
    {f : ℕ → BitMat6} (hf : ∀ m, matrix6ToBit (g ^ m).1 = (f m).toFun)
    (hne : ∀ k : Fin n, 0 < k.1 → f k.1 ≠ bitOneMat) : orderOf g = n :=
  (orderOf_eq_iff hn).mpr ⟨hpow, fun m hm0 hmpos hm ↦ hne ⟨m, hm0⟩ hmpos (BitMat6.toFun_inj (by
    rw [← hf m, hm, Matrix.GeneralLinearGroup.coe_one, bit_one]))⟩
private lemma singerHMat_zero : singerHMat 0 = bitOneMat := by decide
private lemma singerHMat_succ (k : Fin 63) : (singerHMat k).mul singerBitMat =
    singerHMat ⟨(k.1 + 1) % 63, Nat.mod_lt _ (by decide)⟩ := by revert k; decide
private lemma matrix6ToBit_singerGL_pow (n : ℕ) : matrix6ToBit (singerGL ^ n).1 =
    (singerHMat ⟨n % 63, Nat.mod_lt n (by decide)⟩).toFun := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.GeneralLinearGroup.coe_one, bit_one]
    exact congrArg BitMat6.toFun singerHMat_zero.symm
  | succ n ih =>
    rw [pow_succ, coe_mul_bit ih bit_s, singerHMat_succ]
    exact congrArg (fun k ↦ (singerHMat k).toFun)
      (Fin.ext (by change (n % 63 + 1) % 63 = (n + 1) % 63; omega))

/-- $\sigma^{63} = 1$. -/
theorem singerGL_pow_63 : singerGL ^ 63 = 1 := gl_eq_of_bit (matrix6ToBit_singerGL_pow 63)
  (by rw [Matrix.GeneralLinearGroup.coe_one, bit_one]) singerHMat_zero
/-- The Singer element $\sigma$ has order $63$ in $\mathrm{GL}(6, 2)$. -/
theorem orderOf_singerGL : orderOf singerGL = 63 :=
  orderOf_gl_of_bit (by decide) singerGL_pow_63 matrix6ToBit_singerGL_pow (by decide)
private def frobBitPow : ℕ → BitMat6
  | 0 => bitOneMat | n + 1 => (frobBitPow n).mul singerFrobBitMat
private lemma matrix6ToBit_singerFrobGL_pow (n : ℕ) :
    matrix6ToBit (singerFrobGL ^ n).1 = (frobBitPow n).toFun := by
  induction n with
  | zero => rw [pow_zero, Matrix.GeneralLinearGroup.coe_one, bit_one]; rfl
  | succ n ih => rw [pow_succ, coe_mul_bit ih bit_f]; rfl
/-- The Frobenius element $F$ satisfies $F^6 = 1$. -/
theorem singerFrobGL_pow_6 : singerFrobGL ^ 6 = 1 := gl_eq_of_bit
  (matrix6ToBit_singerFrobGL_pow 6) (by rw [Matrix.GeneralLinearGroup.coe_one, bit_one])
  (by decide)
/-- The Frobenius element $F$ has order $6$ in $\mathrm{GL}(6, 2)$. -/
theorem orderOf_singerFrobGL : orderOf singerFrobGL = 6 :=
  orderOf_gl_of_bit (by decide) singerFrobGL_pow_6 matrix6ToBit_singerFrobGL_pow (by decide)
/-- Commutation relation $\sigma F = F \sigma^2$. -/
theorem singerGL_mul_singerFrobGL : singerGL * singerFrobGL = singerFrobGL * singerGL ^ 2 :=
  gl_eq_of_bit (coe_mul_bit bit_s bit_f) (coe_mul_bit bit_f (matrix6ToBit_singerGL_pow 2))
    (by decide)
/-- $\varphi = F^2 \sigma^{52}$. -/
theorem singerPhiGL_eq_frob_mul : singerPhiGL = singerFrobGL ^ 2 * singerGL ^ 52 :=
  gl_eq_of_bit bit_p
    (coe_mul_bit (matrix6ToBit_singerFrobGL_pow 2) (matrix6ToBit_singerGL_pow 52)) (by decide)
/-- $\varphi = \sigma^{13} F^2$. -/
theorem singerPhiGL_eq_mul_frob : singerPhiGL = singerGL ^ 13 * singerFrobGL ^ 2 :=
  gl_eq_of_bit bit_p
    (coe_mul_bit (matrix6ToBit_singerGL_pow 13) (matrix6ToBit_singerFrobGL_pow 2)) (by decide)
end ExplicitGenerators

section SingerSubgroups
/-- The Singer subgroup $H = \langle \sigma \rangle \le \mathrm{GL}(6, 2)$. -/
def singerH : Subgroup (GL (Fin 6) (ZMod 2)) := Subgroup.closure {singerGL}
theorem singerH_def : singerH = Subgroup.closure {singerGL} := by unfold singerH; rfl
/-- The subgroup $K = \langle \sigma^3, \varphi \rangle \le \mathrm{GL}(6, 2)$. -/
def singerK : Subgroup (GL (Fin 6) (ZMod 2)) := Subgroup.closure {singerGL ^ 3, singerPhiGL}
theorem singerK_def :
    singerK = Subgroup.closure {singerGL ^ 3, singerPhiGL} := by unfold singerK; rfl
/-- The subgroup $G_0 = \langle \sigma^3, F^2 \rangle \le \mathrm{GL}(6, 2)$. -/
def singerG0 : Subgroup (GL (Fin 6) (ZMod 2)) := Subgroup.closure {singerGL ^ 3, singerFrobGL ^ 2}
theorem singerG0_def :
    singerG0 = Subgroup.closure {singerGL ^ 3, singerFrobGL ^ 2} := by unfold singerG0; rfl
/-- The subgroup $G_2 = \langle \sigma^3, \sigma^2 F^2 \rangle \le \mathrm{GL}(6, 2)$. -/
def singerG2 : Subgroup (GL (Fin 6) (ZMod 2)) :=
  Subgroup.closure {singerGL ^ 3, singerGL ^ 2 * singerFrobGL ^ 2}
theorem singerG2_def : singerG2 =
    Subgroup.closure {singerGL ^ 3, singerGL ^ 2 * singerFrobGL ^ 2} := by unfold singerG2; rfl
/-- The normalizer $N = N_{\mathrm{GL}(6, 2)}(H)$ of the Singer subgroup $H$. -/
def singerNormalizer : Subgroup (GL (Fin 6) (ZMod 2)) := Subgroup.normalizer singerH
theorem singerNormalizer_def :
    singerNormalizer = Subgroup.normalizer singerH := by unfold singerNormalizer; rfl
private lemma mem_map_pgl_mk_iff (S : Subgroup (GL (Fin 6) (ZMod 2))) (g : GL (Fin 6) (ZMod 2)) :
    Matrix.ProjGenLinGroup.mk g ∈ S.map (glZMod2EquivPGL (Fin 6)).toMonoidHom ↔ g ∈ S := by
  rw [Subgroup.mem_map]; refine ⟨fun ⟨x, hx, hxg⟩ ↦ ?_, fun hg ↦ ⟨g, hg, glZMod2EquivPGL_apply g⟩⟩
  rw [MulEquiv.coe_toMonoidHom, glZMod2EquivPGL_apply] at hxg
  have hgx := (glZMod2EquivPGL (Fin 6)).injective (by simpa using hxg); rwa [← hgx]
private lemma natCard_map_pgl (S : Subgroup (GL (Fin 6) (ZMod 2))) :
    Nat.card (S.map (glZMod2EquivPGL (Fin 6)).toMonoidHom) = Nat.card S :=
  (Nat.card_congr ((glZMod2EquivPGL (Fin 6)).subgroupMap S).toEquiv).symm
/-- Image of the Singer subgroup $H$ in $\mathrm{PGL}(6, 2)$. -/
noncomputable def singerHPGL : Subgroup (Matrix.ProjGenLinGroup (Fin 6) (ZMod 2)) :=
  singerH.map (glZMod2EquivPGL (Fin 6)).toMonoidHom
theorem singerHPGL_def :
    singerHPGL = singerH.map (glZMod2EquivPGL (Fin 6)).toMonoidHom := by unfold singerHPGL; rfl
@[simp, grind =] theorem mem_singerHPGL_mk_iff {g : GL (Fin 6) (ZMod 2)} :
    Matrix.ProjGenLinGroup.mk g ∈ singerHPGL ↔ g ∈ singerH := mem_map_pgl_mk_iff singerH g
/-- Image of the subgroup $K$ in $\mathrm{PGL}(6, 2)$. -/
noncomputable def singerKPGL : Subgroup (Matrix.ProjGenLinGroup (Fin 6) (ZMod 2)) :=
  singerK.map (glZMod2EquivPGL (Fin 6)).toMonoidHom
theorem singerKPGL_def :
    singerKPGL = singerK.map (glZMod2EquivPGL (Fin 6)).toMonoidHom := by unfold singerKPGL; rfl
@[simp, grind =] theorem mem_singerKPGL_mk_iff {g : GL (Fin 6) (ZMod 2)} :
    Matrix.ProjGenLinGroup.mk g ∈ singerKPGL ↔ g ∈ singerK := mem_map_pgl_mk_iff singerK g
/-- Image of the normalizer $N$ in $\mathrm{PGL}(6, 2)$. -/
noncomputable def singerNormalizerPGL : Subgroup (Matrix.ProjGenLinGroup (Fin 6) (ZMod 2)) :=
  singerNormalizer.map (glZMod2EquivPGL (Fin 6)).toMonoidHom
theorem singerNormalizerPGL_def : singerNormalizerPGL =
    singerNormalizer.map (glZMod2EquivPGL (Fin 6)).toMonoidHom := by
  unfold singerNormalizerPGL; rfl
@[simp, grind =] theorem mem_singerNormalizerPGL_mk_iff {g : GL (Fin 6) (ZMod 2)} :
    Matrix.ProjGenLinGroup.mk g ∈ singerNormalizerPGL ↔ g ∈ singerNormalizer :=
  mem_map_pgl_mk_iff singerNormalizer g
private lemma closure_pair_eq_of_mul {G : Type*} [Group G] (x y z : G) (k : ℕ)
    (hz : z = x ^ k * y) : Subgroup.closure {x, y} = Subgroup.closure {x, z} := by
  have hx {a : G} : x ∈ Subgroup.closure {x, a} := Subgroup.subset_closure (Or.inl rfl)
  have hy : y = (x ^ k)⁻¹ * z := by rw [hz, inv_mul_cancel_left]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_) <;>
    rintro _ (rfl | rfl)
  exacts [hx, hy ▸ mul_mem (inv_mem (pow_mem hx _)) (Subgroup.subset_closure (Or.inr rfl)),
    hx, hz ▸ mul_mem (pow_mem hx _) (Subgroup.subset_closure (Or.inr rfl))]
/-- Alternative presentation $K = \langle \sigma^3, \sigma F^2 \rangle$. -/
theorem singerK_eq_closure_frob :
    singerK = Subgroup.closure {singerGL ^ 3, singerGL * singerFrobGL ^ 2} := by
  rw [singerK_def]; exact (closure_pair_eq_of_mul _ _ _ 4 (by
    rw [singerPhiGL_eq_mul_frob, ← pow_mul, ← mul_assoc, ← pow_succ])).symm
end SingerSubgroups

section AlgebraicRelationsAndCardinalities
private lemma natCard_eq_of_bij {α β : Type*} (f : α → β) (hi : Function.Injective f)
    (hs : Function.Surjective f) : Nat.card β = Nat.card α :=
  (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm
private lemma pow_mod_eq {G : Type*} [Monoid G] {x : G} {n : ℕ} (hx : x ^ n = 1) (m : ℕ) :
    x ^ m = x ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hx, one_pow, one_mul]
private def e0Vec6 : Fin 6 → ZMod 2 := ![1, 0, 0, 0, 0, 0]
private lemma e0Vec6_ne_zero : e0Vec6 ≠ 0 := by decide
private lemma e0Vec6_vecMul_eq_row0 (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    e0Vec6 ᵥ* M = M 0 := by
  rw [show e0Vec6 = Pi.single 0 1 by decide, Matrix.single_one_vecMul]; rfl
private lemma vec6Equiv_singerGL_pow_e0 (n : ℕ) : vec6Equiv (e0Vec6 ᵥ* (singerGL ^ n).1) =
    (singerHMat ⟨n % 63, Nat.mod_lt n (by decide)⟩).r0 := by
  rw [e0Vec6_vecMul_eq_row0]; exact (congrFun (matrix6ToBit_singerGL_pow n) 0 : _)
private lemma vec6Equiv_singerGL_pow_e0_fin (s : Fin 63) :
    vec6Equiv (e0Vec6 ᵥ* (singerGL ^ s.1).1) = (singerHMat s).r0 := by
  rw [vec6Equiv_singerGL_pow_e0]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt s.2)
private lemma singerGL_pow_mod (n : ℕ) : singerGL ^ n = singerGL ^ (n % 63) :=
  pow_mod_eq singerGL_pow_63 n
private lemma singerFrobGL_pow_mod (n : ℕ) : singerFrobGL ^ n = singerFrobGL ^ (n % 6) :=
  pow_mod_eq singerFrobGL_pow_6 n
private lemma e0Vec6_vecMul_singerFrobGL_pow (b : ℕ) :
    e0Vec6 ᵥ* (singerFrobGL ^ b).1 = e0Vec6 := by
  have h0 : e0Vec6 ᵥ* singerFrobGL.1 = e0Vec6 := by
    rw [e0Vec6_vecMul_eq_row0, coe_singerFrobGL]; decide
  induction b with | zero => simp | succ b ih =>
    rw [pow_succ, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul, ih, h0]
private lemma singerR0Inv_left : ∀ s : Fin 63, singerR0Inv (singerHMat s).r0 = s := by decide
private lemma singerR0Inv_right : ∀ k : Fin 64, k ≠ 0 → (singerHMat (singerR0Inv k)).r0 = k := by
  decide
private lemma singerHMat_r0_inj : Function.Injective (fun s : Fin 63 ↦ (singerHMat s).r0) :=
  fun _ _ h ↦ by simpa [singerR0Inv_left] using congrArg singerR0Inv h
private lemma singerGL_pow_inj_fin63 {x y : Fin 63} (h : singerGL ^ x.1 = singerGL ^ y.1) :
    x = y := singerHMat_r0_inj <| by
  have h0 := congrArg (fun g : GL (Fin 6) (ZMod 2) ↦ vec6Equiv (e0Vec6 ᵥ* g.1)) h
  rwa [vec6Equiv_singerGL_pow_e0_fin, vec6Equiv_singerGL_pow_e0_fin] at h0
private lemma frob_pow_inj_fin6 {a b : Fin 6} (h : singerFrobGL ^ a.1 = singerFrobGL ^ b.1) :
    a = b := (by decide : ∀ x y : Fin 6, frobBitPow x.1 = frobBitPow y.1 → x = y) a b <|
  BitMat6.toFun_inj (by rw [← matrix6ToBit_singerFrobGL_pow, ← matrix6ToBit_singerFrobGL_pow, h])
private lemma singerGL_pow_mul_singerFrobGL_pow (k b : ℕ) :
    singerGL ^ k * singerFrobGL ^ b = singerFrobGL ^ b * singerGL ^ (2 ^ b * k) := by
  have h1 (m : ℕ) : singerGL ^ m * singerFrobGL = singerFrobGL * singerGL ^ (2 * m) := by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ, mul_assoc, singerGL_mul_singerFrobGL, ← mul_assoc, ih, mul_assoc, ← pow_add,
        show 2 * m + 2 = 2 * (m + 1) by omega]
  induction b generalizing k with | zero => simp | succ b ih =>
    rw [pow_succ', ← mul_assoc, h1, mul_assoc, ih (2 * k), ← mul_assoc, ← pow_succ',
      ← mul_assoc _ 2 k, ← pow_succ]
private lemma singerFrobGL_pow_mul_singerGL_pow (b k : ℕ) :
    singerFrobGL ^ b * singerGL ^ k = singerGL ^ (32 ^ b * k) * singerFrobGL ^ b := by
  rw [singerGL_pow_mul_singerFrobGL_pow (32 ^ b * k) b, singerGL_pow_mod k,
    singerGL_pow_mod (2 ^ b * (32 ^ b * k)), show 2 ^ b * (32 ^ b * k) % 63 = k % 63 by
      rw [← mul_assoc, ← mul_pow, Nat.mul_mod, Nat.pow_mod (2 * 32) b 63,
        show (2 * 32) % 63 = 1 by decide, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 63),
        one_mul, Nat.mod_mod]]
private lemma frob_mul_singer_inj {b₁ b₂ : Fin 6} {s₁ s₂ : Fin 63}
    (h : singerFrobGL ^ b₁.1 * singerGL ^ s₁.1 = singerFrobGL ^ b₂.1 * singerGL ^ s₂.1) :
    b₁ = b₂ ∧ s₁ = s₂ := by
  have he := congrArg (fun g : GL (Fin 6) (ZMod 2) ↦ vec6Equiv (e0Vec6 ᵥ* g.1)) h
  simp only [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul,
    e0Vec6_vecMul_singerFrobGL_pow, vec6Equiv_singerGL_pow_e0_fin] at he
  have hs := singerHMat_r0_inj he; subst hs; exact ⟨frob_pow_inj_fin6 (mul_right_cancel h), rfl⟩
private lemma singer_mul_frob_inj {s₁ s₂ : Fin 63} {b₁ b₂ : Fin 6}
    (h : singerGL ^ s₁.1 * singerFrobGL ^ b₁.1 = singerGL ^ s₂.1 * singerFrobGL ^ b₂.1) :
    s₁ = s₂ ∧ b₁ = b₂ := by
  have h' := h; rw [singerGL_pow_mul_singerFrobGL_pow, singerGL_pow_mul_singerFrobGL_pow,
    singerGL_pow_mod (2 ^ b₁.1 * s₁.1), singerGL_pow_mod (2 ^ b₂.1 * s₂.1)] at h'
  have hb := (frob_mul_singer_inj (b₁ := b₁) (b₂ := b₂)
    (s₁ := ⟨_, Nat.mod_lt _ (by decide)⟩) (s₂ := ⟨_, Nat.mod_lt _ (by decide)⟩) h').1
  subst hb; exact ⟨singerGL_pow_inj_fin63 (mul_right_cancel h), rfl⟩
private lemma singerGL_pow_mul_frob2 (k : ℕ) :
    singerGL ^ k * singerFrobGL ^ 2 = singerFrobGL ^ 2 * singerGL ^ (4 * k) := by
  simpa using singerGL_pow_mul_singerFrobGL_pow k 2
private lemma frob2_mul_singerGL_pow (k : ℕ) :
    singerFrobGL ^ 2 * singerGL ^ k = singerGL ^ (16 * k) * singerFrobGL ^ 2 := by
  rw [singerFrobGL_pow_mul_singerGL_pow, singerGL_pow_mod (32 ^ 2 * k), singerGL_pow_mod (16 * k),
    show 32 ^ 2 * k % 63 = 16 * k % 63 by
      rw [Nat.mul_mod, show 32 ^ 2 % 63 = 16 by decide]; omega]
private lemma mul_frob2_pow_two (c : ℕ) :
    (singerGL ^ c * singerFrobGL ^ 2) ^ 2 = singerGL ^ (17 * c) * singerFrobGL ^ 4 := by
  rw [sq, mul_assoc (singerGL ^ c), ← mul_assoc (singerFrobGL ^ 2), frob2_mul_singerGL_pow,
    mul_assoc (singerGL ^ (16 * c)), ← mul_assoc (singerGL ^ c), ← pow_add, ← pow_add,
    show c + 16 * c = 17 * c by omega]
private lemma mul_frob2_pow_three (c : ℕ) :
    (singerGL ^ c * singerFrobGL ^ 2) ^ 3 = (singerGL ^ 3) ^ (7 * c) := by
  rw [pow_succ, mul_frob2_pow_two, mul_assoc, ← mul_assoc (singerFrobGL ^ 4),
    singerFrobGL_pow_mul_singerGL_pow, mul_assoc (singerGL ^ (32 ^ 4 * c)), ← pow_add,
    show 4 + 2 = 6 by rfl, singerFrobGL_pow_6, mul_one, ← pow_add, ← add_mul, ← pow_mul,
    singerGL_pow_mod, singerGL_pow_mod (3 * _), show (17 + 32 ^ 4) * c % 63 = 3 * (7 * c) % 63 by
      rw [Nat.mul_mod, show (17 + 32 ^ 4) % 63 = 21 by decide]; omega]
private lemma closure_le_of_submonoid {G : Type*} [Group G] [Finite G] {s : Set G}
    (M : Submonoid G) (hs : s ⊆ M) : (Subgroup.closure s : Set G) ⊆ M := by
  let S : Subgroup G :=
    { toSubmonoid := M
      inv_mem' := fun {x} hx ↦ by
        obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
        rw [show x⁻¹ = x ^ (n - 1) from mul_left_cancel (a := x)
          (by rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hn, hxn])]
        exact M.pow_mem hx (n - 1) }
  exact (Subgroup.closure_le S).mpr hs
private lemma mem_closure_singleton_iff_pow {G : Type*} [Group G] {x : G} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) (g : G) :
    g ∈ Subgroup.closure {x} ↔ ∃ i : Fin n, g = x ^ i.1 := by
  rw [Subgroup.mem_closure_singleton]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨⟨(m % (n : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg m
      (by omega))).mpr (Int.emod_lt_of_pos m (by omega))⟩, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i.1, by simp [hi]⟩⟩
  rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
  conv_lhs => rw [← Int.mul_ediv_add_emod m n, zpow_add, zpow_mul, zpow_natCast, hx, one_zpow,
    one_mul]

/-- Characterization of `singerH`: every element has the form $\sigma^i$ for
$i \in \mathrm{Fin}\,63$. -/
@[simp, grind =] theorem mem_singerH_iff {g : GL (Fin 6) (ZMod 2)} :
    g ∈ singerH ↔ ∃ i : Fin 63, g = singerGL ^ i.1 := by
  rw [singerH_def]; exact mem_closure_singleton_iff_pow (by decide) singerGL_pow_63 g
/-- Cardinality of the Singer subgroup $H$: $|H| = 63$. -/
theorem natCard_singerH : Nat.card singerH = 63 :=
  (natCard_eq_of_bij (fun i : Fin 63 ↦ (⟨singerGL ^ i.1, mem_singerH_iff.mpr ⟨i, rfl⟩⟩ : singerH))
    (fun _ _ h ↦ singerGL_pow_inj_fin63 (congrArg Subtype.val h)) fun ⟨_, hg⟩ ↦
      let ⟨i, hi⟩ := mem_singerH_iff.mp hg; ⟨i, Subtype.ext hi.symm⟩).trans (Nat.card_fin 63)
/-- Cardinality of $H$ in $\mathrm{PGL}(6, 2)$: $|H| = 63$. -/
theorem natCard_singerHPGL : Nat.card singerHPGL = 63 :=
  (natCard_map_pgl singerH).trans natCard_singerH

private def gfs (c : ℕ) : Subgroup (GL (Fin 6) (ZMod 2)) :=
  Subgroup.closure {singerGL ^ 3, singerGL ^ c * singerFrobGL ^ 2}
private lemma sigma3_pow_21 : (singerGL ^ 3) ^ 21 = 1 := by rw [← pow_mul]; exact singerGL_pow_63
private lemma sigma3_pow_mod (n : ℕ) : (singerGL ^ 3) ^ n = (singerGL ^ 3) ^ (n % 21) :=
  pow_mod_eq sigma3_pow_21 n
private lemma sigma3_pow_mul_frob2_pow (c a b : ℕ) :
    (singerGL ^ 3) ^ a * (singerGL ^ c * singerFrobGL ^ 2) ^ b =
      (singerGL ^ c * singerFrobGL ^ 2) ^ b * (singerGL ^ 3) ^ (4 ^ b * a) := by
  have ha (k : ℕ) : (singerGL ^ 3) ^ k * (singerGL ^ c * singerFrobGL ^ 2) =
      (singerGL ^ c * singerFrobGL ^ 2) * (singerGL ^ 3) ^ (4 * k) := by
    rw [← mul_assoc, ← pow_mul, ← pow_add, add_comm (3 * k) c, pow_add, mul_assoc,
      singerGL_pow_mul_frob2, ← mul_assoc, ← pow_mul, show 4 * (3 * k) = 3 * (4 * k) by omega,
      pow_mul]
  induction b generalizing a with | zero => simp | succ b ih =>
    rw [pow_succ' _ b, ← mul_assoc, ha a, mul_assoc, ih (4 * a), ← mul_assoc, ← pow_succ' _ b,
      ← mul_assoc (4 ^ b), ← pow_succ]
private lemma mem_gfs_iff (c : ℕ) (g : GL (Fin 6) (ZMod 2)) :
    g ∈ gfs c ↔ ∃ (b : Fin 3) (a : Fin 21),
      g = (singerGL ^ c * singerFrobGL ^ 2) ^ b.1 * (singerGL ^ 3) ^ a.1 := by
  set y := singerGL ^ c * singerFrobGL ^ 2; set x := singerGL ^ 3
  let M : Submonoid (GL (Fin 6) (ZMod 2)) :=
    { carrier := {h | ∃ (b : Fin 3) (a : Fin 21), h = y ^ b.1 * x ^ a.1}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := fun ⟨b₁, a₁, h₁⟩ ⟨b₂, a₂, h₂⟩ ↦ ⟨⟨(b₁.1 + b₂.1) % 3, Nat.mod_lt _ (by decide)⟩,
        ⟨(4 ^ b₂.1 * a₁.1 + 7 * c * ((b₁.1 + b₂.1) / 3) + a₂.1) % 21,
          Nat.mod_lt _ (by decide)⟩, by
        rw [h₁, h₂, mul_assoc, ← mul_assoc (x ^ a₁.1), sigma3_pow_mul_frob2_pow,
          mul_assoc (y ^ b₂.1), ← pow_add x, ← mul_assoc, ← pow_add y, show y ^ (b₁.1 + b₂.1) =
            y ^ ((b₁.1 + b₂.1) % 3) * x ^ (7 * c * ((b₁.1 + b₂.1) / 3)) by
              conv_lhs => rw [show b₁.1 + b₂.1 = (b₁.1 + b₂.1) % 3 + 3 * ((b₁.1 + b₂.1) / 3)
                by omega, pow_add, pow_mul, mul_frob2_pow_three, ← pow_mul],
          mul_assoc, ← pow_add, show 7 * c * ((b₁.1 + b₂.1) / 3) + (4 ^ b₂.1 * a₁.1 + a₂.1) =
            4 ^ b₂.1 * a₁.1 + 7 * c * ((b₁.1 + b₂.1) / 3) + a₂.1 by omega, sigma3_pow_mod]⟩ }
  refine ⟨fun hg ↦ closure_le_of_submonoid M (fun z hz ↦ ?_) hg, fun ⟨b, a, h⟩ ↦ h ▸
    mul_mem (pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)
      (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)⟩
  rcases hz with rfl | rfl; exacts [⟨0, 1, by simp [x]⟩, ⟨1, 0, by simp [y]⟩]
private lemma gfs_norm (c : ℕ) (b : Fin 3) (a : Fin 21) :
    ∃ s : Fin 63, (singerGL ^ c * singerFrobGL ^ 2) ^ b.1 * (singerGL ^ 3) ^ a.1 =
      singerGL ^ s.1 * singerFrobGL ^ (2 * b.1) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (singerGL ^ c * singerFrobGL ^ 2) ^ b.1 =
      singerGL ^ k * singerFrobGL ^ (2 * b.1) := by
    fin_cases b; exacts [⟨0, by simp⟩, ⟨c, by simp⟩, ⟨17 * c, by simpa using mul_frob2_pow_two c⟩]
  rw [hk, mul_assoc, ← pow_mul, singerFrobGL_pow_mul_singerGL_pow, ← mul_assoc, ← pow_add,
    singerGL_pow_mod]; exact ⟨⟨_, Nat.mod_lt _ (by decide)⟩, rfl⟩
private lemma gfs_inj (c : ℕ) {b₁ b₂ : Fin 3} {a₁ a₂ : Fin 21}
    (h : (singerGL ^ c * singerFrobGL ^ 2) ^ b₁.1 * (singerGL ^ 3) ^ a₁.1 =
      (singerGL ^ c * singerFrobGL ^ 2) ^ b₂.1 * (singerGL ^ 3) ^ a₂.1) : b₁ = b₂ ∧ a₁ = a₂ := by
  obtain ⟨s₁, hs₁⟩ := gfs_norm c b₁ a₁; obtain ⟨s₂, hs₂⟩ := gfs_norm c b₂ a₂
  have hb2 := (singer_mul_frob_inj (b₁ := ⟨2 * b₁.1, by omega⟩) (b₂ := ⟨2 * b₂.1, by omega⟩)
    (hs₁.symm.trans (h.trans hs₂))).2
  have hb : b₁ = b₂ := Fin.ext (by have := congrArg Fin.val hb2; dsimp at this; omega)
  subst hb; have ha := singerGL_pow_inj_fin63 (x := ⟨3 * a₁.1, by omega⟩)
    (y := ⟨3 * a₂.1, by omega⟩) (by rw [pow_mul, pow_mul]; exact mul_left_cancel h)
  exact ⟨rfl, Fin.ext (by have := congrArg Fin.val ha; dsimp at this; omega)⟩
private lemma nc_gfs (c : ℕ) : Nat.card (gfs c) = 63 :=
  (natCard_eq_of_bij (fun p : Fin 3 × Fin 21 ↦ (⟨(singerGL ^ c * singerFrobGL ^ 2) ^ p.1.1 *
    (singerGL ^ 3) ^ p.2.1, (mem_gfs_iff c _).mpr ⟨p.1, p.2, rfl⟩⟩ : gfs c))
    (fun _ _ h ↦ let ⟨hb, ha⟩ := gfs_inj c (congrArg Subtype.val h); Prod.ext hb ha)
    fun ⟨_, hg⟩ ↦ let ⟨b, a, h⟩ := (mem_gfs_iff c _).mp hg
      ⟨(b, a), Subtype.ext h.symm⟩).trans (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin])
private lemma gfs_mod3 (c : ℕ) : gfs c = gfs (c % 3) :=
  (closure_pair_eq_of_mul _ _ _ (c / 3) (by rw [← pow_mul, ← mul_assoc, ← pow_add,
    Nat.div_add_mod])).symm
private lemma sk_eq : singerK = gfs 13 := by rw [singerK_def, singerPhiGL_eq_mul_frob, gfs]
private lemma sg0_eq : singerG0 = gfs 0 := by rw [singerG0_def, gfs, pow_zero, one_mul]
private lemma sg2_eq : singerG2 = gfs 2 := by rw [singerG2_def, gfs]

/-- Explicit membership characterization of `singerG0`. -/
@[simp, grind =] theorem mem_singerG0_iff {g : GL (Fin 6) (ZMod 2)} : g ∈ singerG0 ↔
    ∃ (b : Fin 3) (a : Fin 21), g = (singerFrobGL ^ 2) ^ b.1 * (singerGL ^ 3) ^ a.1 := by
  rw [sg0_eq]; simpa using mem_gfs_iff 0 g
/-- Explicit membership characterization of `singerG2`. -/
@[simp, grind =] theorem mem_singerG2_iff {g : GL (Fin 6) (ZMod 2)} : g ∈ singerG2 ↔
    ∃ (b : Fin 3) (a : Fin 21),
      g = (singerGL ^ 2 * singerFrobGL ^ 2) ^ b.1 * (singerGL ^ 3) ^ a.1 := by
  rw [sg2_eq]; exact mem_gfs_iff 2 g
/-- Explicit membership characterization of `singerK`. -/
@[simp, grind =] theorem mem_singerK_iff {g : GL (Fin 6) (ZMod 2)} :
    g ∈ singerK ↔ ∃ (b : Fin 3) (a : Fin 21), g = singerPhiGL ^ b.1 * (singerGL ^ 3) ^ a.1 := by
  rw [sk_eq]; simpa [← singerPhiGL_eq_mul_frob] using mem_gfs_iff 13 g
/-- Cardinality of $G_0$: $|G_0| = 63$. -/
theorem natCard_singerG0 : Nat.card singerG0 = 63 := by rw [sg0_eq]; exact nc_gfs 0
/-- Cardinality of $K$: $|K| = 63$. -/
theorem natCard_singerK : Nat.card singerK = 63 := by rw [sk_eq]; exact nc_gfs 13
/-- Cardinality of $G_2$: $|G_2| = 63$. -/
theorem natCard_singerG2 : Nat.card singerG2 = 63 := by rw [sg2_eq]; exact nc_gfs 2
/-- Cardinality of $K$ in $\mathrm{PGL}(6, 2)$: $|K| = 63$. -/
theorem natCard_singerKPGL : Nat.card singerKPGL = 63 :=
  (natCard_map_pgl singerK).trans natCard_singerK
end AlgebraicRelationsAndCardinalities

section NormalizerSection
private lemma frob_conj_eq_singer (b i : Fin 6) : (frobBitPow b.1).toFun i =
    (singerHMat ⟨(2 ^ b.1 * i.1) % 63, Nat.mod_lt _ (by decide)⟩).r0 := by revert b i; decide
private lemma r_root_eq_pow_two (r : Fin 63)
    (hr : (singerHMat ⟨(6 * r.1) % 63, Nat.mod_lt _ (by decide)⟩).r0 =
      bitAdd6 (bitAdd6 (singerHMat 0).r0 (singerHMat r).r0)
        (bitAdd6 (singerHMat ⟨(3 * r.1) % 63, Nat.mod_lt _ (by decide)⟩).r0
          (singerHMat ⟨(4 * r.1) % 63, Nat.mod_lt _ (by decide)⟩).r0)) :
    ∃ b : Fin 6, r.1 = 2 ^ b.1 := by revert r; decide
private lemma e0Vec6_vecMul_singerGL_six : e0Vec6 ᵥ* (singerGL ^ 6).1 =
    (Pi.single 0 1 + Pi.single 1 1) + (Pi.single 3 1 + Pi.single 4 1) := by
  rw [e0Vec6_vecMul_eq_row0]; exact vec6Equiv.injective (by
    rw [← matrix6ToBit_apply, congrFun (matrix6ToBit_singerGL_pow 6) 0]; decide)
private lemma e0Vec6_vecMul_singerGL_basis (i : Fin 6) :
    e0Vec6 ᵥ* (singerGL ^ i.1).1 = Pi.single i 1 :=
  vec6Equiv.injective (by rw [vec6Equiv_singerGL_pow_e0]; revert i; decide)
private lemma normalizer_mul_norm (s₁ s₂ : Fin 63) (b₁ b₂ : Fin 6) :
    (singerGL ^ s₁.1 * singerFrobGL ^ b₁.1) * (singerGL ^ s₂.1 * singerFrobGL ^ b₂.1) =
      singerGL ^ ((s₁.1 + 32 ^ b₁.1 * s₂.1) % 63) * singerFrobGL ^ ((b₁.1 + b₂.1) % 6) := by
  rw [mul_assoc, ← mul_assoc (singerFrobGL ^ b₁.1), singerFrobGL_pow_mul_singerGL_pow,
    mul_assoc (singerGL ^ (32 ^ b₁.1 * s₂.1)), ← mul_assoc (singerGL ^ s₁.1), ← pow_add,
    ← pow_add, singerGL_pow_mod, singerFrobGL_pow_mod]

/-- The normalizer of $H$ in $\mathrm{GL}(6, 2)$ is $N = \langle \sigma, F \rangle$. -/
theorem singerNormalizer_eq_closure :
    singerNormalizer = Subgroup.closure {singerGL, singerFrobGL} := by
  refine le_antisymm (fun g hg ↦ ?_) ((Subgroup.closure_le singerNormalizer).mpr ?_)
  · have hg0 : e0Vec6 ᵥ* g.1 ≠ 0 :=
      fun h0 ↦ e0Vec6_ne_zero ((rowEquiv g).injective (by rw [rowEquiv_apply, map_zero, h0]))
    let s := singerR0Inv (vec6Equiv (e0Vec6 ᵥ* g.1)); let g' := g * (singerGL ^ s.1)⁻¹
    have hg'e0 : e0Vec6 ᵥ* g'.1 = e0Vec6 := by
      have hgs : e0Vec6 ᵥ* g.1 = e0Vec6 ᵥ* (singerGL ^ s.1).1 := vec6Equiv.injective <| by
        rw [vec6Equiv_singerGL_pow_e0_fin]
        exact (singerR0Inv_right _ fun h ↦ hg0 ((vec6Equiv_eq_zero_iff _).mp h)).symm
      rw [show g'.1 = g.1 * (singerGL ^ s.1)⁻¹.1 from rfl, ← Matrix.vecMul_vecMul, hgs,
        Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
    have hg'norm : g' ∈ singerNormalizer :=
      mul_mem hg (inv_mem (Subgroup.le_normalizer (mem_singerH_iff.mpr ⟨s, rfl⟩)))
    obtain ⟨r, hr⟩ := mem_singerH_iff.mp (by
      simpa [mul_assoc] using ((Subgroup.mem_normalizer_iff.mp (inv_mem hg'norm)) singerGL).mp
        (Subgroup.subset_closure rfl) : g'⁻¹ * singerGL * g' ∈ singerH)
    have hcomm (k : ℕ) : singerGL ^ k * g' = g' * singerGL ^ (r.1 * k) := by
      have h1 : singerGL * g' = g' * singerGL ^ r.1 := by rw [← hr]; group
      induction k with | zero => simp | succ k ih =>
        rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_add,
          show r.1 * k + r.1 = r.1 * (k + 1) by ring]
    have hrow (i : Fin 6) : Pi.single i 1 ᵥ* g'.1 = e0Vec6 ᵥ* (singerGL ^ (r.1 * i.1)).1 := by
      rw [← e0Vec6_vecMul_singerGL_basis i, Matrix.vecMul_vecMul,
        ← Matrix.GeneralLinearGroup.coe_mul, hcomm i.1, Matrix.GeneralLinearGroup.coe_mul,
        ← Matrix.vecMul_vecMul, hg'e0]
    have hpoly : e0Vec6 ᵥ* (singerGL ^ (6 * r.1)).1 =
        (e0Vec6 ᵥ* (singerGL ^ 0).1 + e0Vec6 ᵥ* (singerGL ^ r.1).1) +
          (e0Vec6 ᵥ* (singerGL ^ (3 * r.1)).1 + e0Vec6 ᵥ* (singerGL ^ (4 * r.1)).1) := by
      conv_lhs => rw [← hg'e0, Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul,
        mul_comm 6 r.1, ← hcomm 6, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul,
        e0Vec6_vecMul_singerGL_six]
      simp only [Matrix.add_vecMul, hrow, Fin.val_zero, mul_zero, Fin.val_one, mul_one,
        show (3 : Fin 6).1 = 3 by rfl, show (4 : Fin 6).1 = 4 by rfl, mul_comm r.1 3,
        mul_comm r.1 4]
    obtain ⟨b, hb⟩ := r_root_eq_pow_two r (by
      have hv := congrArg vec6Equiv hpoly
      simp only [vec6Equiv_add, vec6Equiv_singerGL_pow_e0, Nat.zero_mod] at hv
      rwa [show (⟨r.1 % 63, Nat.mod_lt r.1 (by decide)⟩ : Fin 63) = r from
        Fin.ext (Nat.mod_eq_of_lt r.2)] at hv)
    have hg'eq : g' = singerFrobGL ^ b.1 := gl_eq_of_bit (funext fun k ↦ by
      have hvec : (g'.1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) k = Pi.single k 1 ᵥ* g'.1 :=
        (Matrix.single_one_vecMul k g'.1).symm
      rw [matrix6ToBit_apply, hvec, hrow k, hb, vec6Equiv_singerGL_pow_e0,
        ← frob_conj_eq_singer b k]) (matrix6ToBit_singerFrobGL_pow b.1) rfl
    rw [show g = singerFrobGL ^ b.1 * singerGL ^ s.1 by rw [← hg'eq]; dsimp [g']; group]
    exact mul_mem (pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)
      (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
  · rintro _ (rfl | rfl)
    · exact Subgroup.le_normalizer (mem_singerH_iff.mpr ⟨1, by simp⟩)
    · change singerFrobGL ∈ singerNormalizer
      rw [singerNormalizer_def, Subgroup.mem_normalizer_iff]
      refine fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := mem_singerH_iff.mp hn
        rw [show singerFrobGL * singerGL ^ i.1 * singerFrobGL⁻¹ = singerGL ^ (32 * i.1) by
          have h := singerFrobGL_pow_mul_singerGL_pow 1 i.1; simp only [pow_one] at h
          rw [h, mul_inv_cancel_right], singerGL_pow_mod]
        exact mem_singerH_iff.mpr ⟨⟨_, Nat.mod_lt _ (by decide)⟩, rfl⟩
      · obtain ⟨j, hj⟩ := mem_singerH_iff.mp hn
        rw [show n = singerGL ^ (2 * j.1) by
          have h := singerGL_pow_mul_singerFrobGL_pow j.1 1; simp only [pow_one] at h
          rw [← inv_mul_cancel_left singerFrobGL (singerGL ^ (2 * j.1)), ← h, ← mul_assoc, ← hj]
          group, singerGL_pow_mod]
        exact mem_singerH_iff.mpr ⟨⟨_, Nat.mod_lt _ (by decide)⟩, rfl⟩

/-- Explicit normal form of elements of `singerNormalizer`. -/
@[simp, grind =] theorem mem_singerNormalizer_iff {g : GL (Fin 6) (ZMod 2)} :
    g ∈ singerNormalizer ↔
      ∃ (s : Fin 63) (b : Fin 6), g = singerGL ^ s.1 * singerFrobGL ^ b.1 := by
  let M : Submonoid (GL (Fin 6) (ZMod 2)) :=
    { carrier := {h | ∃ (s : Fin 63) (b : Fin 6), h = singerGL ^ s.1 * singerFrobGL ^ b.1}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := fun ⟨s₁, b₁, h₁⟩ ⟨s₂, b₂, h₂⟩ ↦ ⟨⟨_, Nat.mod_lt _ (by decide)⟩,
        ⟨_, Nat.mod_lt _ (by decide)⟩, h₁ ▸ h₂ ▸ normalizer_mul_norm s₁ s₂ b₁ b₂⟩ }
  refine ⟨fun hg ↦ closure_le_of_submonoid M (fun x hx ↦ by
      rcases hx with rfl | rfl; exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩])
      (singerNormalizer_eq_closure ▸ hg), fun ⟨s, b, h⟩ ↦ ?_⟩
  rw [h, singerNormalizer_eq_closure]; exact mul_mem
    (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
    (pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)

/-- Cardinality of the normalizer $N$: $|N| = 378$. -/
theorem natCard_singerNormalizer : Nat.card singerNormalizer = 378 :=
  (natCard_eq_of_bij (fun p : Fin 63 × Fin 6 ↦ (⟨singerGL ^ p.1.1 * singerFrobGL ^ p.2.1,
    mem_singerNormalizer_iff.mpr ⟨p.1, p.2, rfl⟩⟩ : singerNormalizer))
    (fun _ _ h ↦ let ⟨hs, hb⟩ := singer_mul_frob_inj (congrArg Subtype.val h); Prod.ext hs hb)
    fun ⟨_, hg⟩ ↦ let ⟨s, b, h⟩ := mem_singerNormalizer_iff.mp hg
      ⟨(s, b), Subtype.ext h.symm⟩).trans (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin])
/-- Cardinality of the normalizer $N$ in $\mathrm{PGL}(6, 2)$: $|N| = 378$. -/
theorem natCard_singerNormalizerPGL : Nat.card singerNormalizerPGL = 378 :=
  (natCard_map_pgl singerNormalizer).trans natCard_singerNormalizer
end NormalizerSection

section Order63SubgroupsAndConjugacy
private noncomputable def normProjFun (g : singerNormalizer) : Multiplicative (ZMod 6) :=
  Multiplicative.ofAdd ((mem_singerNormalizer_iff.mp g.2).choose_spec.choose.1 : ZMod 6)
private lemma normProjFun_eq {g : singerNormalizer} {s : Fin 63} {b : Fin 6}
    (h : g.1 = singerGL ^ s.1 * singerFrobGL ^ b.1) :
    normProjFun g = Multiplicative.ofAdd (b.1 : ZMod 6) :=
  congrArg (fun k : Fin 6 ↦ Multiplicative.ofAdd (k.1 : ZMod 6)) (singer_mul_frob_inj
    ((mem_singerNormalizer_iff.mp g.2).choose_spec.choose_spec.symm.trans h)).2
private noncomputable def normProj : singerNormalizer →* Multiplicative (ZMod 6) where
  toFun := normProjFun
  map_one' := normProjFun_eq (s := 0) (b := 0) (by simp)
  map_mul' g₁ g₂ := by
    obtain ⟨s₁, b₁, h₁⟩ := mem_singerNormalizer_iff.mp g₁.2
    obtain ⟨s₂, b₂, h₂⟩ := mem_singerNormalizer_iff.mp g₂.2
    rw [normProjFun_eq h₁, normProjFun_eq h₂,
      normProjFun_eq (s := ⟨_, Nat.mod_lt _ (by decide)⟩) (b := ⟨_, Nat.mod_lt _ (by decide)⟩)
        (by simpa [h₁, h₂] using normalizer_mul_norm s₁ s₂ b₁ b₂),
      ← ofAdd_add, ← Nat.cast_add, ZMod.natCast_mod]
private lemma eq_of_le_of_nc {A B : Subgroup (GL (Fin 6) (ZMod 2))} {n : ℕ}
    (hn : n ≠ 0) (hle : A ≤ B) (hA : Nat.card A = n) (hB : Nat.card B = n) : A = B := by
  have : Finite B := Nat.finite_of_card_ne_zero (hB ▸ hn)
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle (by
    rw [Set.ncard_def, Set.ncard_def]; change Nat.card B ≤ Nat.card A; rw [hA, hB])
    (Set.toFinite _))
private lemma fin6_zmod_zero {k : Fin 6} (h : (k.1 : ZMod 6) = 0) : k.1 = 0 := by
  revert k h; decide
private lemma natCard_C21 : Nat.card (Subgroup.closure {singerGL ^ 3}) = 21 :=
  (natCard_eq_of_bij (fun q : Fin 21 ↦ (⟨(singerGL ^ 3) ^ q.1,
    pow_mem (Subgroup.subset_closure rfl) q.1⟩ : Subgroup.closure {singerGL ^ 3}))
    (fun a b h ↦ Fin.ext <| by
      have h' := congrArg Fin.val <| singerGL_pow_inj_fin63 (x := ⟨3 * a.1, by omega⟩)
        (y := ⟨3 * b.1, by omega⟩) (by simpa [← pow_mul] using congrArg Subtype.val h)
      dsimp at h'; omega)
    fun ⟨_, hz⟩ ↦ let ⟨q, hq⟩ := (mem_closure_singleton_iff_pow (by decide) sigma3_pow_21 _).mp hz
      ⟨q, Subtype.ext hq.symm⟩).trans (Nat.card_fin 21)

/-- Classification of order-$63$ subgroups of `singerNormalizer`: there are exactly four such
subgroups, namely $H$, $G_0$, $K$, and $G_2$. -/
theorem le_singerNormalizer_order63_iff (S : Subgroup (GL (Fin 6) (ZMod 2)))
    (hS : S ≤ singerNormalizer) :
    Nat.card S = 63 ↔ S = singerH ∨ S = singerG0 ∨ S = singerK ∨ S = singerG2 := by
  refine ⟨fun hcard ↦ ?_, fun h ↦ ?_⟩
  · have : Finite S := Nat.finite_of_card_ne_zero (by omega)
    let φ : S →* Multiplicative (ZMod 6) := normProj.comp (Subgroup.inclusion hS)
    have hmul := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      hcard] at hmul
    have h13 : Nat.card φ.range = 1 ∨ Nat.card φ.range = 3 := by
      have hd6 : Nat.card φ.range ∣ 6 := by simpa using Subgroup.card_subgroup_dvd_card φ.range
      have hd63 : Nat.card φ.range ∣ 63 := ⟨Nat.card φ.ker, by rw [← hmul, mul_comm]⟩
      have := Nat.card_pos (α := φ.range); have := Nat.le_of_dvd (by decide) hd6
      interval_cases hn : Nat.card φ.range <;> simp_all
    rcases h13 with h1 | h3
    · refine Or.inl (eq_of_le_of_nc (by decide) (fun x hx ↦ ?_) hcard natCard_singerH)
      obtain ⟨s, b, hsb⟩ := mem_singerNormalizer_iff.mp (hS hx)
      have hfx : φ ⟨x, hx⟩ = 1 := by
        rw [← Subgroup.mem_bot, ← Subgroup.card_eq_one.mp h1]; exact ⟨⟨x, hx⟩, rfl⟩
      rw [hsb, fin6_zmod_zero (Multiplicative.ofAdd.injective
        ((normProjFun_eq (g := ⟨x, hS hx⟩) hsb).symm.trans hfx)), pow_zero, mul_one]
      exact mem_singerH_iff.mpr ⟨s, rfl⟩
    · have hker : Nat.card φ.ker = 21 := by rw [h3] at hmul; omega
      have hK0_eq : φ.ker.map S.subtype = Subgroup.closure {singerGL ^ 3} := eq_of_le_of_nc
        (by decide) (by
          rintro _ ⟨x, hx, rfl⟩; obtain ⟨t, b, htb⟩ := mem_singerNormalizer_iff.mp (hS x.2)
          have hxt : x.1 = singerGL ^ t.1 := by
            simpa [fin6_zmod_zero (Multiplicative.ofAdd.injective
              ((normProjFun_eq (g := ⟨x.1, hS x.2⟩) htb).symm.trans hx))] using htb
          have : Fintype φ.ker := Fintype.ofFinite _
          have hxp : (singerGL ^ t.1) ^ 21 = 1 := by
            rw [← hxt]; exact congrArg (fun z : φ.ker ↦ z.1.1)
              (by rw [← hker, Nat.card_eq_fintype_card]; exact pow_card_eq_one :
                (⟨x, hx⟩ : φ.ker) ^ 21 = 1)
          rw [← pow_mul, singerGL_pow_mod] at hxp
          have hm := congrArg Fin.val <| singerGL_pow_inj_fin63
            (x := ⟨_, Nat.mod_lt _ (by decide)⟩) (y := 0) hxp
          obtain ⟨q, hq⟩ : 3 ∣ t.1 := by dsimp at hm; omega
          change x.1 ∈ Subgroup.closure {singerGL ^ 3}
          rw [hxt, hq, pow_mul]; exact pow_mem (Subgroup.subset_closure rfl) q)
        ((Nat.card_congr
          (φ.ker.equivMapOfInjective S.subtype S.subtype_injective).toEquiv).symm.trans hker)
        natCard_C21
      have hsig3_S : singerGL ^ 3 ∈ S := by
        obtain ⟨x, -, hx⟩ := (hK0_eq ▸ Subgroup.subset_closure rfl :
          singerGL ^ 3 ∈ φ.ker.map S.subtype); exact hx ▸ x.2
      have h2_mem : Multiplicative.ofAdd (2 : ZMod 6) ∈ φ.range := by
        have : Fintype φ.range := Fintype.ofFinite _
        obtain ⟨⟨m, hm⟩, hm1⟩ := Fintype.exists_ne_of_one_lt_card
          (by rw [← Nat.card_eq_fintype_card, h3]; decide) (1 : φ.range)
        have hm3 : m ^ 3 = 1 := congrArg Subtype.val (by
          rw [← h3, Nat.card_eq_fintype_card]
          exact pow_card_eq_one : (⟨m, hm⟩ : φ.range) ^ 3 = 1)
        rcases (by decide : ∀ z : ZMod 6, z ≠ 0 → 3 • z = 0 → z = 2 ∨ 2 • z = 2)
            (Multiplicative.toAdd m)
            (fun h ↦ hm1 (Subtype.ext (Multiplicative.toAdd.injective (by simpa using h))))
            (by change Multiplicative.toAdd (m ^ 3) = 0; rw [hm3]; rfl) with h | h
        · exact (Multiplicative.toAdd.injective h : m = Multiplicative.ofAdd 2) ▸ hm
        · exact (Multiplicative.toAdd.injective (h : 2 • Multiplicative.toAdd m = 2) :
            m ^ 2 = Multiplicative.ofAdd 2) ▸ pow_mem hm 2
      obtain ⟨⟨g, hgS⟩, hg2⟩ := h2_mem; obtain ⟨s, b, hsb⟩ := mem_singerNormalizer_iff.mp (hS hgS)
      have hb2 : b.1 = 2 := (by decide : ∀ k : Fin 6, (k.1 : ZMod 6) = 2 → k.1 = 2) b <|
        Multiplicative.ofAdd.injective ((normProjFun_eq (g := ⟨g, hS hgS⟩) hsb).symm.trans hg2)
      have hrem : singerGL ^ (s.1 % 3) * singerFrobGL ^ 2 ∈ S := by
        rw [show singerGL ^ (s.1 % 3) * singerFrobGL ^ 2 = ((singerGL ^ 3) ^ (s.1 / 3))⁻¹ * g by
          rw [hsb, hb2, show singerGL ^ s.1 = (singerGL ^ 3) ^ (s.1 / 3) * singerGL ^ (s.1 % 3) by
            rw [← pow_mul, ← pow_add, Nat.div_add_mod], ← mul_assoc, ← mul_assoc,
            inv_mul_cancel, one_mul]]
        exact mul_mem (inv_mem (pow_mem hsig3_S _)) hgS
      have heq := (eq_of_le_of_nc (by decide) ((Subgroup.closure_le S).mpr (by
        rintro _ (rfl | rfl); exacts [hsig3_S, hrem])) (nc_gfs (s.1 % 3)) hcard).symm
      rcases (by omega : s.1 % 3 = 0 ∨ s.1 % 3 = 1 ∨ s.1 % 3 = 2) with h0 | h1 | h2
      · exact Or.inr (Or.inl (by rw [sg0_eq]; rwa [h0] at heq))
      · exact Or.inr (Or.inr (Or.inl (by rw [sk_eq, gfs_mod3 13]; rwa [h1] at heq)))
      · exact Or.inr (Or.inr (Or.inr (by rw [sg2_eq]; rwa [h2] at heq)))
  · rcases h with rfl | rfl | rfl | rfl
    exacts [natCard_singerH, natCard_singerG0, natCard_singerK, natCard_singerG2]

private lemma gfs_mod3_mem {c c' : ℕ} (h : singerGL ^ c' * singerFrobGL ^ 2 ∈ gfs c) :
    c' % 3 = c % 3 := by
  obtain ⟨b, a, hba⟩ := (mem_gfs_iff c _).mp h
  obtain ⟨s, hs⟩ := gfs_norm c b a; rw [singerGL_pow_mod c'] at hba
  have h2 := congrArg Fin.val (singer_mul_frob_inj (s₁ := ⟨c' % 63, Nat.mod_lt _ (by decide)⟩)
    (b₁ := 2) (s₂ := s) (b₂ := ⟨2 * b.1, by omega⟩) (hba.trans hs)).2
  have hb1 : b = 1 := Fin.ext (by dsimp at h2; omega)
  subst hb1; rw [Fin.val_one, pow_one, mul_assoc, ← pow_mul, frob2_mul_singerGL_pow,
    ← mul_assoc, ← pow_add, singerGL_pow_mod (c + 16 * (3 * a.1))] at hba
  have hv := congrArg Fin.val (singer_mul_frob_inj (s₁ := ⟨c' % 63, Nat.mod_lt _ (by decide)⟩)
    (b₁ := 2) (s₂ := ⟨_, Nat.mod_lt _ (by decide)⟩) (b₂ := 2) hba).1
  dsimp at hv; omega
private lemma h_ne_gfs (c : ℕ) : singerH ≠ gfs c := fun h ↦ by
  obtain ⟨i, hi⟩ := mem_singerH_iff.mp (by rw [h]; exact Subgroup.subset_closure (Or.inr rfl))
  rw [singerGL_pow_mod c] at hi
  exact absurd (congrArg Fin.val (singer_mul_frob_inj (s₁ := ⟨c % 63, Nat.mod_lt _ (by decide)⟩)
    (b₁ := 2) (s₂ := i) (b₂ := 0) (by simpa using hi)).2) (by decide)
private lemma gfs_ne {c c' : ℕ} (h : c' % 3 ≠ c % 3) : gfs c' ≠ gfs c := fun heq ↦
  h (gfs_mod3_mem (by rw [← heq]; exact Subgroup.subset_closure (Or.inr rfl)))

theorem singerH_ne_singerG0 : singerH ≠ singerG0 := by rw [sg0_eq]; exact h_ne_gfs 0
theorem singerH_ne_singerK : singerH ≠ singerK := by rw [sk_eq]; exact h_ne_gfs 13
theorem singerH_ne_singerG2 : singerH ≠ singerG2 := by rw [sg2_eq]; exact h_ne_gfs 2
theorem singerG0_ne_singerK : singerG0 ≠ singerK := by
  rw [sg0_eq, sk_eq]; exact gfs_ne (by decide)
theorem singerG0_ne_singerG2 : singerG0 ≠ singerG2 := by
  rw [sg0_eq, sg2_eq]; exact gfs_ne (by decide)
theorem singerK_ne_singerG2 : singerK ≠ singerG2 := by
  rw [sk_eq, sg2_eq]; exact gfs_ne (by decide)

/-- $H$ is normal in $N = N_{\mathrm{GL}(6, 2)}(H)$. -/
theorem singerH_conj_eq {n : GL (Fin 6) (ZMod 2)} (hn : n ∈ singerNormalizer) :
    Subgroup.map (MulAut.conj n).toMonoidHom singerH = singerH := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨a, ha, hae⟩ ↦ hae ▸ ((Subgroup.mem_normalizer_iff.mp hn) a).mp ha, fun hx ↦
    ⟨n⁻¹ * x * n,
      by simpa [mul_assoc] using ((Subgroup.mem_normalizer_iff.mp (inv_mem hn)) x).mp hx,
      by group⟩⟩
private lemma conj_gfs (s b c c' : ℕ) (hc : (32 ^ b * c) % 3 = c' % 3) :
    Subgroup.map (MulAut.conj (singerGL ^ s * singerFrobGL ^ b)).toMonoidHom (gfs c) =
      gfs c' := by
  refine eq_of_le_of_nc (by decide) (Subgroup.map_le_iff_le_comap.mpr <|
    (Subgroup.closure_le _).mpr ?_) ((Nat.card_congr ((MulAut.conj _).subgroupMap
      (gfs c)).toEquiv).symm.trans (nc_gfs c)) (nc_gfs c')
  rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Subgroup.mem_comap,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  · rw [mul_assoc (singerGL ^ s), singerFrobGL_pow_mul_singerGL_pow, ← mul_assoc (singerGL ^ s),
      ← pow_add, add_comm s, pow_add, mul_assoc (singerGL ^ (32 ^ b * 3)), mul_inv_cancel_right,
      mul_comm (32 ^ b) 3, pow_mul]
    exact pow_mem (Subgroup.subset_closure (Or.inl rfl)) _
  · have hsinv : (singerGL ^ s)⁻¹ = singerGL ^ (62 * s) := inv_eq_of_mul_eq_one_left (by
      rw [← pow_add, show 62 * s + s = 63 * s by omega, pow_mul, singerGL_pow_63, one_pow])
    rw [mul_inv_rev, mul_assoc (singerGL ^ s), ← mul_assoc (singerFrobGL ^ b),
      singerFrobGL_pow_mul_singerGL_pow, mul_assoc (singerGL ^ (32 ^ b * c)), ← pow_add,
      add_comm b 2, pow_add, ← mul_assoc]
    simp only [mul_assoc]
    rw [mul_inv_cancel_left, hsinv, frob2_mul_singerGL_pow, ← mul_assoc (singerGL ^ (32 ^ b * c)),
      ← mul_assoc (singerGL ^ s), ← pow_add, add_comm (32 ^ b * c), ← pow_add,
      show s + (16 * (62 * s) + 32 ^ b * c) = 3 * (331 * s) + 32 ^ b * c by omega,
      pow_add, pow_mul, mul_assoc]
    change _ ∈ gfs c'; rw [gfs_mod3 c', ← hc, ← gfs_mod3]
    exact mul_mem (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
      (Subgroup.subset_closure (Or.inr rfl))

/-- $G_0$ is normal in $N$. -/
theorem singerG0_conj_eq {n : GL (Fin 6) (ZMod 2)} (hn : n ∈ singerNormalizer) :
    Subgroup.map (MulAut.conj n).toMonoidHom singerG0 = singerG0 := by
  obtain ⟨s, b, rfl⟩ := mem_singerNormalizer_iff.mp hn
  rw [sg0_eq]; exact conj_gfs s.1 b.1 0 0 (by simp)
/-- Conjugation by $F$ sends $G_2$ onto $K$. -/
theorem singerG2_conj_frob :
    Subgroup.map (MulAut.conj singerFrobGL).toMonoidHom singerG2 = singerK := by
  rw [sg2_eq, sk_eq]; simpa using conj_gfs 0 1 2 13 (by decide)
/-- $K$ and $G_2$ are conjugate in $N$. -/
theorem singerK_conj_singerG2 :
    ∃ n ∈ singerNormalizer, Subgroup.map (MulAut.conj n).toMonoidHom singerG2 = singerK :=
  ⟨singerFrobGL, mem_singerNormalizer_iff.mpr ⟨0, 1, by simp⟩, singerG2_conj_frob⟩
/-- $H$ is not conjugate to $G_0$, $K$, or $G_2$ in $N$. -/
theorem singerH_not_conj_in_singerNormalizer :
    (∀ n ∈ singerNormalizer, Subgroup.map (MulAut.conj n).toMonoidHom singerH ≠ singerG0) ∧
    (∀ n ∈ singerNormalizer, Subgroup.map (MulAut.conj n).toMonoidHom singerH ≠ singerK) ∧
    (∀ n ∈ singerNormalizer, Subgroup.map (MulAut.conj n).toMonoidHom singerH ≠ singerG2) :=
  ⟨fun _ hn h ↦ singerH_ne_singerG0 ((singerH_conj_eq hn).symm.trans h),
   fun _ hn h ↦ singerH_ne_singerK ((singerH_conj_eq hn).symm.trans h),
   fun _ hn h ↦ singerH_ne_singerG2 ((singerH_conj_eq hn).symm.trans h)⟩
/-- $G_0$ is not conjugate to $K$ or $G_2$ in $N$. -/
theorem singerG0_not_conj_in_singerNormalizer :
    (∀ n ∈ singerNormalizer, Subgroup.map (MulAut.conj n).toMonoidHom singerG0 ≠ singerK) ∧
    (∀ n ∈ singerNormalizer, Subgroup.map (MulAut.conj n).toMonoidHom singerG0 ≠ singerG2) :=
  ⟨fun _ hn h ↦ singerG0_ne_singerK ((singerG0_conj_eq hn).symm.trans h),
   fun _ hn h ↦ singerG0_ne_singerG2 ((singerG0_conj_eq hn).symm.trans h)⟩
/-- The Singer generator $\sigma$ normalizes $K$. -/
theorem singerGL_conj_singerK :
    Subgroup.map (MulAut.conj singerGL).toMonoidHom singerK = singerK := by
  rw [sk_eq]; simpa using conj_gfs 1 0 13 13 (by simp)
end Order63SubgroupsAndConjugacy

section PointTransitivity
private lemma mapVertex_rowEquiv_e0 (g : GL (Fin 6) (ZMod 2)) (hg : e0Vec6 ᵥ* g.1 ≠ 0) :
    mapVertex (rowEquiv g) (lineVertex (ZMod 2) e0Vec6_ne_zero) = lineVertex (ZMod 2) hg :=
  Subtype.ext (by rw [coe_mapVertex, coe_lineVertex, coe_lineVertex, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe, rowEquiv_apply])
private lemma mapVertex_rowEquiv_mul (a b : GL (Fin 6) (ZMod 2))
    (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    mapVertex (rowEquiv (a * b)) X = mapVertex (rowEquiv b) (mapVertex (rowEquiv a) X) :=
  Subtype.ext (by ext z; simp [coe_mapVertex, Matrix.vecMul_vecMul])
private lemma transitive_of_e0_to (S : Subgroup (GL (Fin 6) (ZMod 2)))
    (h0 : ∀ X : Vertex (ZMod 2) (Fin 6 → ZMod 2),
      ∃ g ∈ S, mapVertex (rowEquiv g) (lineVertex (ZMod 2) e0Vec6_ne_zero) = X) :
    ∀ X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2), ∃ g ∈ S, mapVertex (rowEquiv g) X = Y := by
  intro X Y; obtain ⟨g₁, hg₁, rfl⟩ := h0 X; obtain ⟨g₂, hg₂, rfl⟩ := h0 Y
  refine ⟨g₁⁻¹ * g₂, mul_mem (inv_mem hg₁) hg₂, ?_⟩
  rw [mapVertex_rowEquiv_mul, ← mapVertex_rowEquiv_mul g₁ g₁⁻¹, mul_inv_cancel]
  exact Subtype.ext (by simp [coe_mapVertex, rowEquiv_one])
private lemma exists_singer_pow_e0 (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    ∃ s : Fin 63, e0Vec6 ᵥ* (singerGL ^ s.1).1 = (nonzeroVec6EquivVertex.symm X).1 := by
  let s := singerR0Inv (vec6Equiv (nonzeroVec6EquivVertex.symm X).1)
  have hs : (singerHMat s).r0 = vec6Equiv (nonzeroVec6EquivVertex.symm X).1 :=
    singerR0Inv_right _ fun h ↦ (nonzeroVec6EquivVertex.symm X).2 ((vec6Equiv_eq_zero_iff _).mp h)
  exact ⟨s, vec6Equiv.injective (by rw [vec6Equiv_singerGL_pow_e0_fin, hs])⟩
private lemma mapVertex_e0_of_vec {g : GL (Fin 6) (ZMod 2)} {X : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (h : e0Vec6 ᵥ* g.1 = (nonzeroVec6EquivVertex.symm X).1) :
    mapVertex (rowEquiv g) (lineVertex (ZMod 2) e0Vec6_ne_zero) = X :=
  Subtype.ext (by rw [coe_mapVertex, coe_lineVertex, Submodule.map_span, Set.image_singleton,
    LinearEquiv.coe_coe, rowEquiv_apply, h, span_nonzeroVec6EquivVertex_symm])

/-- The Singer subgroup $H$ acts transitively on the points of $\mathrm{PG}(5, 2)$. -/
theorem singerH_point_transitive :
    ∀ X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2), ∃ g ∈ singerH, mapVertex (rowEquiv g) X = Y :=
  transitive_of_e0_to singerH fun X ↦ let ⟨s, hs⟩ := exists_singer_pow_e0 X
    ⟨singerGL ^ s.1, mem_singerH_iff.mpr ⟨s, rfl⟩, mapVertex_e0_of_vec hs⟩

/-- The subgroup $K$ acts transitively on the points of $\mathrm{PG}(5, 2)$. -/
theorem singerK_point_transitive :
    ∀ X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2), ∃ g ∈ singerK, mapVertex (rowEquiv g) X = Y :=
  transitive_of_e0_to singerK fun X ↦ by
    obtain ⟨s, hs⟩ := exists_singer_pow_e0 X
    have hk (b a : ℕ) : (singerGL * singerFrobGL ^ 2) ^ b * (singerGL ^ 3) ^ a ∈ singerK := by
      rw [singerK_eq_closure_frob]; exact mul_mem
        (pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)
        (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
    rcases (by omega : s.1 % 3 = 0 ∨ s.1 % 3 = 1 ∨ s.1 % 3 = 2) with hm | hm | hm
    · exact ⟨_, hk 0 (s.1 / 3), mapVertex_e0_of_vec (by
        rw [pow_zero, one_mul, ← pow_mul, show 3 * (s.1 / 3) = s.1 by omega, hs])⟩
    · refine ⟨_, hk 1 ((s.1 / 3 + 20) % 21), mapVertex_e0_of_vec ?_⟩
      rw [pow_one, show singerGL * singerFrobGL ^ 2 = singerFrobGL ^ 2 * singerGL ^ 4 by
        simpa using singerGL_pow_mul_frob2 1, mul_assoc, ← pow_mul, ← pow_add,
        Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul,
        e0Vec6_vecMul_singerFrobGL_pow, singerGL_pow_mod,
        show (4 + 3 * _) % 63 = s.1 by omega, hs]
    · refine ⟨_, hk 2 ((s.1 / 3 + 15) % 21), mapVertex_e0_of_vec ?_⟩
      rw [show (singerGL * singerFrobGL ^ 2) ^ 2 = singerFrobGL ^ 4 * singerGL ^ 20 by
          rw [show (singerGL * singerFrobGL ^ 2) ^ 2 = singerGL ^ 17 * singerFrobGL ^ 4 by
              simpa using mul_frob2_pow_two 1, singerGL_pow_mul_singerFrobGL_pow,
            singerGL_pow_mod (2 ^ 4 * 17), show (2 ^ 4 * 17) % 63 = 20 by decide],
        mul_assoc, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul,
        e0Vec6_vecMul_singerFrobGL_pow, ← pow_mul, ← pow_add, singerGL_pow_mod,
        show (20 + 3 * _) % 63 = s.1 by omega, hs]

/-- The conjugate subgroup $G_2$ acts transitively on the points of $\mathrm{PG}(5, 2)$. -/
theorem singerG2_point_transitive :
    ∀ X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2), ∃ g ∈ singerG2, mapVertex (rowEquiv g) X = Y := by
  intro X Y; obtain ⟨k, hk, hkXY⟩ := singerK_point_transitive
    (mapVertex (rowEquiv singerFrobGL⁻¹) X) (mapVertex (rowEquiv singerFrobGL⁻¹) Y)
  rw [← singerG2_conj_frob, Subgroup.mem_map] at hk; obtain ⟨g, hgG2, hgk⟩ := hk
  refine ⟨singerFrobGL⁻¹ * k * singerFrobGL, by
    rwa [show singerFrobGL⁻¹ * k * singerFrobGL = g from by
      rw [← hgk]; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group], ?_⟩
  rw [mapVertex_rowEquiv_mul, mapVertex_rowEquiv_mul, hkXY, ← mapVertex_rowEquiv_mul,
    inv_mul_cancel]; exact Subtype.ext (by simp [coe_mapVertex, rowEquiv_one])

/-- The orbit of $\langle e_0 \rangle$ under $G_0$ has cardinality $21$. -/
theorem ncard_orbit_singerG0_e0 :
    ({X : Vertex (ZMod 2) (Fin 6 → ZMod 2) | ∃ g ∈ singerG0, mapVertex (rowEquiv g)
      (lineVertex (ZMod 2) (by decide : (![(1 : ZMod 2), 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) ≠ 0)) =
      X}).ncard = 21 := by
  let f : Fin 21 → Vertex (ZMod 2) (Fin 6 → ZMod 2) := fun a ↦
    lineVertex (ZMod 2) (fun h0 ↦ e0Vec6_ne_zero ((rowEquiv ((singerGL ^ 3) ^ a.1)).injective
      (by rw [rowEquiv_apply, map_zero, h0])) : e0Vec6 ᵥ* ((singerGL ^ 3) ^ a.1).1 ≠ 0)
  have heq : {X : Vertex (ZMod 2) (Fin 6 → ZMod 2) | ∃ g ∈ singerG0,
      mapVertex (rowEquiv g) (lineVertex (ZMod 2) e0Vec6_ne_zero) = X} = Set.range f := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_range]; refine ⟨?_, fun ⟨a, ha⟩ ↦ ha ▸
      ⟨(singerGL ^ 3) ^ a.1, pow_mem (Subgroup.subset_closure (Or.inl rfl)) a.1,
        mapVertex_rowEquiv_e0 _ _⟩⟩
    rintro ⟨g, hg, rfl⟩; obtain ⟨b, a, rfl⟩ := mem_singerG0_iff.mp hg; refine ⟨a, Subtype.ext ?_⟩
    rw [coe_mapVertex, coe_lineVertex, coe_lineVertex, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe, rowEquiv_apply, Matrix.GeneralLinearGroup.coe_mul,
      ← Matrix.vecMul_vecMul, ← pow_mul singerFrobGL 2 b.1, e0Vec6_vecMul_singerFrobGL_pow,
      ← pow_mul singerGL 3 a.1]
  change ({X : Vertex (ZMod 2) (Fin 6 → ZMod 2) | ∃ g ∈ singerG0, mapVertex (rowEquiv g)
    (lineVertex (ZMod 2) e0Vec6_ne_zero) = X}).ncard = 21
  rw [heq, Set.ncard_range_of_injective (fun a₁ a₂ ha ↦ by
    rw [lineVertex_eq_iff_zmod_two, ← pow_mul, ← pow_mul] at ha
    have h0 := congrArg vec6Equiv ha; rw [vec6Equiv_singerGL_pow_e0_fin ⟨3 * a₁.1, by omega⟩,
      vec6Equiv_singerGL_pow_e0_fin ⟨3 * a₂.1, by omega⟩] at h0
    have hxy := congrArg Fin.val (singerHMat_r0_inj h0); dsimp at hxy; exact Fin.ext (by omega)),
    Nat.card_fin]

/-- The subgroup $G_0$ does NOT act transitively on the points of $\mathrm{PG}(5, 2)$ (the orbit
of $\langle e_0 \rangle$ has size $21 < 63$). -/
theorem not_singerG0_point_transitive : ¬ (∀ X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2),
    ∃ g ∈ singerG0, mapVertex (rowEquiv g) X = Y) := fun htr ↦ by
  have hc := ncard_orbit_singerG0_e0
  have hall : {X : Vertex (ZMod 2) (Fin 6 → ZMod 2) | ∃ g ∈ singerG0, mapVertex (rowEquiv g)
      (lineVertex (ZMod 2) (by decide : (![(1 : ZMod 2), 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) ≠ 0)) =
      X} = Set.univ := Set.eq_univ_iff_forall.mpr fun Y ↦ htr _ Y
  rw [hall, Set.ncard_univ, natCard_vertex, ZMod.card, Module.finrank_fin_fun] at hc
  have h63 : qBinom 2 6 1 = 63 := by decide
  omega
end PointTransitivity

end Papers.arxiv_2405_13230
