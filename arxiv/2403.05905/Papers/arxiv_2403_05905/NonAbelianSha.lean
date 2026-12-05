module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Dietrich, Willem A. de Graaf, "A
   computational approach to almost-inner derivations", arXiv:2403.05905 (v1),
   https://arxiv.org/abs/2403.05905v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05905.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.FinCases

/-!
# Non-Abelian Tate–Shafarevich Lie Algebra $\Sha(\mathfrak{g}_3)$ in Characteristic $3$

This module formalizes Section 4 (`\label{secsha}`, `main.tex:428–473`, `Figure \ref{fig_g3}`, and
`Figure \ref{fig_2}`) of Dietrich–de Graaf (`arXiv:2403.05905v1`), constructing the
$15$-dimensional nilpotent Lie algebra $\mathfrak{g}_3$ over $\mathbb{F}_3 = \mathbb{Z}/3\mathbb{Z}$
and two explicit non-commuting almost-inner derivations $d_1, d_2 \in \mathrm{AID}(\mathfrak{g}_3)$
whose Lie bracket $[d_1, d_2]$ is not inner, thereby proving that the Tate–Shafarevich Lie algebra
$\Sha(\mathfrak{g}_3) = \mathrm{AID}(\mathfrak{g}_3) / \mathrm{Inn}(\mathfrak{g}_3)$ is
non-abelian.

## Main declarations

* `Papers.arxiv_2403_05905.G3`: the $15$-dimensional Lie algebra $\mathfrak{g}_3$ over
  $\mathbb{F}_3 = \mathrm{ZMod}\ 3$ with basis $\{v_1, \ldots, v_{15}\}$ (`g3Basis`) and
  structure constants from `Figure \ref{fig_g3}`.
* `Papers.arxiv_2403_05905.d1Der`, `Papers.arxiv_2403_05905.d2Der`: the two explicit Lie
  derivations $d_1, d_2 \in \mathrm{Der}(\mathfrak{g}_3)$ defined in `Figure \ref{fig_2}`.
* `Papers.arxiv_2403_05905.d1Der_mem_almostInnerDerivations`,
  `Papers.arxiv_2403_05905.d2Der_mem_almostInnerDerivations`: proof that
  $d_1, d_2 \in \mathrm{AID}(\mathfrak{g}_3)$.
* `Papers.arxiv_2403_05905.bracket_d1Der_d2Der_ne_zero`,
  `Papers.arxiv_2403_05905.bracket_d1Der_d2Der_not_mem_innerIdeal`: proof that
  $[d_1, d_2] \neq 0$ and $[d_1, d_2] \notin \mathrm{Inn}(\mathfrak{g}_3)$.
* `Papers.arxiv_2403_05905.tateShafarevich_g3_not_isLieAbelian`,
  `Papers.arxiv_2403_05905.exists_finite_lieAlgebra_nonAbelian_tateShafarevich_char3`:
  non-abelianity of $\Sha(\mathfrak{g}_3)$ answering Question 4.1(i) of Kunyavskii–Ostapenko in
  characteristic $3$.

## Source correspondence

In `main.tex` (`arXiv:2403.05905v1`):
* Section 4 (`\label{secsha}`, lines 387–389, 428–431): `G3`, `g3Basis`, `finrank_g3`,
  `tateShafarevich_g3_not_isLieAbelian`,
  `exists_finite_lieAlgebra_nonAbelian_tateShafarevich_char3`.
* `Figure \ref{fig_g3}` (lines 432–452): `g3UpperNat`, `g3Struct`, `instLieRingG3`,
  `instLieAlgebraZMod3G3`, `structureConstants_g3Basis`.
* `Figure \ref{fig_2}` (lines 459–472): `d1Mat`, `d2Mat`, `d1Der`, `d2Der`,
  `d1Der_mem_almostInnerDerivations`, `d2Der_mem_almostInnerDerivations`,
  `bracket_d1Der_d2Der_ne_zero`, `bracket_d1Der_d2Der_not_mem_innerIdeal`.

## Formalization Notes

None for $\mathfrak{g}_3$, $d_1$, $d_2$, and $\Sha(\mathfrak{g}_3)$ in `main.tex:428–473`.
-/

public section

namespace Papers.arxiv_2403_05905

/-! ### 1. The 15-dimensional Lie algebra $\mathfrak{g}_3$ over $\mathbb{F}_3$ -/

/-- Elements of the $15$-dimensional $\mathbb{F}_3$-Lie algebra $\mathfrak{g}_3$ represented by
their coordinate vectors in `(Fin 15 → ZMod 3)` relative to the ordered basis
`{v_1, ..., v_{15}}` (`0`-indexed as `0..14`). -/
@[ext]
structure G3 where
  /-- Coordinate vector in `Fin 15 → ZMod 3` relative to `(v_1, ..., v_{15})`. -/
  val : Fin 15 → ZMod 3
  deriving DecidableEq

instance : Zero G3 where zero := ⟨0⟩
instance : Add G3 where add x y := ⟨x.val + y.val⟩
instance : Neg G3 where neg x := ⟨-x.val⟩
instance : Sub G3 where sub x y := ⟨x.val - y.val⟩
instance : SMul ℕ G3 where smul n x := ⟨n • x.val⟩
instance : SMul ℤ G3 where smul n x := ⟨n • x.val⟩
instance : SMul (ZMod 3) G3 where smul c x := ⟨c • x.val⟩

@[simp] theorem G3.zero_val : (0 : G3).val = 0 := (rfl)
@[simp] theorem G3.add_val (x y : G3) : (x + y).val = x.val + y.val := (rfl)
@[simp] theorem G3.neg_val (x : G3) : (-x).val = -x.val := (rfl)
@[simp] theorem G3.sub_val (x y : G3) : (x - y).val = x.val - y.val := (rfl)
@[simp] theorem G3.nsmul_val (n : ℕ) (x : G3) : (n • x).val = n • x.val := (rfl)
@[simp] theorem G3.zsmul_val (n : ℤ) (x : G3) : (n • x).val = n • x.val := (rfl)
@[simp] theorem G3.smul_val (c : ZMod 3) (x : G3) : (c • x).val = c • x.val := (rfl)

instance : AddCommGroup G3 where
  add_assoc x y z := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add _
  add_zero x := by ext i; exact add_zero _
  nsmul n x := n • x
  nsmul_zero x := by ext i; exact zero_nsmul _
  nsmul_succ n x := by ext i; exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' x := by ext i; exact zero_zsmul _
  zsmul_succ' n x := by ext i; simp [Nat.cast_add, add_smul]
  zsmul_neg' n x := by ext i; simp [Int.negSucc_eq, add_smul]
  neg_add_cancel x := by ext i; exact neg_add_cancel _
  add_comm x y := by ext i; exact add_comm _ _
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg _ _

instance : Module (ZMod 3) G3 where
  one_smul x := by ext i; exact one_smul (ZMod 3) (x.val i)
  mul_smul c d x := by ext i; exact mul_smul c d (x.val i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c x y := by ext i; exact smul_add c (x.val i) (y.val i)
  add_smul c d x := by ext i; exact add_smul c d (x.val i)
  zero_smul x := by ext i; exact zero_smul (ZMod 3) (x.val i)

/-- Coordinate linear equivalence `G3 ≃ₗ[ZMod 3] (Fin 15 → ZMod 3)`. -/
def g3CoordEquiv : G3 ≃ₗ[ZMod 3] (Fin 15 → ZMod 3) where
  toFun := G3.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical ordered basis `{v_1, ..., v_{15}}` (`0`-indexed as `0..14`) of `G3`. -/
noncomputable def g3Basis : Module.Basis (Fin 15) (ZMod 3) G3 :=
  (Pi.basisFun (ZMod 3) (Fin 15)).map g3CoordEquiv.symm

/-- `G3` has dimension `15` over `ZMod 3`. -/
theorem finrank_g3 : Module.finrank (ZMod 3) G3 = 15 := by
  rw [Module.finrank_eq_card_basis g3Basis, Fintype.card_fin]

/-- `G3` is finite (of cardinality `3^15`). -/
instance : Finite G3 :=
  Finite.of_equiv (Fin 15 → ZMod 3) g3CoordEquiv.symm.toEquiv

/-- The `i`-th standard basis vector `v_{i+1}` of `G3` (computable, for `i : Fin 15`). -/
def g3Vec (i : Fin 15) : G3 where
  val k := if k = i then 1 else 0

@[simp]
theorem g3Vec_val (i k : Fin 15) : (g3Vec i).val k = if k = i then 1 else 0 :=
  (rfl)

theorem g3Basis_eq_g3Vec (i : Fin 15) : g3Basis i = g3Vec i := by
  ext k
  simp [g3Basis, g3CoordEquiv, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-! ### 2. Structure constants from `Figure \ref{fig_g3}` and Lie algebra structure -/

/-- Upper-triangular structure constants `σ_{i,j}^k` (`0 ≤ i < j < 15`) in `{0, 1, 2} ⊆ ℕ`
matching `Figure \ref{fig_g3}` (`main.tex:432–452`, with $v_m$ indexed as $m - 1$). -/
def g3UpperNat (i j k : ℕ) : ℕ :=
  match i, j, k with
  | 0, 1, 6 => 2
  | 0, 2, 6 => 1 | 0, 2, 7 => 2
  | 0, 3, 9 => 2
  | 0, 4, 10 => 1
  | 0, 5, 11 => 1
  | 0, 9, 12 => 2
  | 0, 10, 13 => 1 | 0, 10, 14 => 1
  | 0, 11, 14 => 2
  | 1, 2, 7 => 2 | 1, 2, 8 => 1
  | 1, 3, 11 => 2
  | 1, 4, 9 => 2 | 1, 4, 11 => 1
  | 1, 5, 10 => 1
  | 1, 9, 12 => 1 | 1, 9, 14 => 2
  | 1, 10, 12 => 1 | 1, 10, 13 => 2 | 1, 10, 14 => 1
  | 1, 11, 13 => 1 | 1, 11, 14 => 2
  | 2, 3, 10 => 2
  | 2, 4, 10 => 1 | 2, 4, 11 => 2
  | 2, 5, 9 => 2 | 2, 5, 11 => 1
  | 2, 9, 12 => 2 | 2, 9, 13 => 1
  | 2, 10, 12 => 1 | 2, 10, 13 => 2 | 2, 10, 14 => 2
  | 2, 11, 12 => 1 | 2, 11, 13 => 1 | 2, 11, 14 => 2
  | 3, 6, 12 => 1
  | 3, 7, 14 => 2
  | 3, 8, 13 => 1 | 3, 8, 14 => 1
  | 4, 6, 13 => 1 | 4, 6, 14 => 1
  | 4, 7, 12 => 2 | 4, 7, 14 => 1
  | 4, 8, 13 => 2 | 4, 8, 14 => 1
  | 5, 6, 14 => 2
  | 5, 7, 13 => 2 | 5, 7, 14 => 2
  | 5, 8, 12 => 2 | 5, 8, 14 => 1
  | _, _, _ => 0

/-- Full structure constants in `{0, 1, 2} ⊆ ℕ` (with `-1 ≡ 2`, `-2 ≡ 1 (mod 3)`). -/
def g3StructNat (i j k : ℕ) : ℕ :=
  if i < j then g3UpperNat i j k
  else if j < i then (3 - g3UpperNat j i k) % 3
  else 0

/-- Full skew-symmetric structure constants `σ_{i,j}^k` of $\mathfrak{g}_3$ on `Fin 15`. -/
def g3Struct (i j k : Fin 15) : ZMod 3 :=
  if i.1 < j.1 then (g3UpperNat i.1 j.1 k.1 : ZMod 3)
  else if j.1 < i.1 then -(g3UpperNat j.1 i.1 k.1 : ZMod 3)
  else 0

theorem g3Struct_eq_cast_g3StructNat (i j k : Fin 15) :
    g3Struct i j k = (g3StructNat i.1 j.1 k.1 : ZMod 3) := by
  revert i j k
  decide

theorem g3Struct_self (i k : Fin 15) : g3Struct i i k = 0 := by
  simp [g3Struct]

theorem g3Struct_swap (i j k : Fin 15) : g3Struct j i k = -g3Struct i j k := by
  unfold g3Struct
  rcases lt_trichotomy i.1 j.1 with hij | heq | hji
  · have hnot : ¬ j.1 < i.1 := Nat.not_lt.mpr (Nat.le_of_lt hij)
    simp [hij, hnot]
  · simp [heq]
  · have hnot : ¬ i.1 < j.1 := Nat.not_lt.mpr (Nat.le_of_lt hji)
    simp [hji, hnot]

/-- The bilinear Lie bracket on `G3` defined by `g3Struct`. -/
def g3Bracket (x y : G3) : G3 where
  val k := ∑ i : Fin 15, ∑ j : Fin 15, x.val i * y.val j * g3Struct i j k

instance : Bracket G3 G3 where
  bracket := g3Bracket

@[simp]
theorem g3Bracket_val (x y : G3) (k : Fin 15) :
    ⁅x, y⁆.val k = ∑ i : Fin 15, ∑ j : Fin 15, x.val i * y.val j * g3Struct i j k :=
  (rfl)

theorem g3Vec_bracket_val (i j k : Fin 15) :
    ⁅g3Vec i, g3Vec j⁆.val k = g3Struct i j k := by
  simp [g3Bracket_val]

theorem g3Vec_bracket_g3Vec_val (i j k l : Fin 15) :
    ⁅⁅g3Vec i, g3Vec j⁆, g3Vec k⁆.val l = ∑ m : Fin 15, g3Struct i j m * g3Struct m k l := by
  simp [g3Bracket_val, g3Vec_val]

/-- Pure-`Nat` Jacobi remainder mod 3 on `m ∈ {6..11}` (all other `m` vanish identically). -/
def g3JacobiNat (i j k l : ℕ) : ℕ :=
  (g3StructNat i j 6 * g3StructNat 6 k l +
   g3StructNat j k 6 * g3StructNat 6 i l +
   g3StructNat k i 6 * g3StructNat 6 j l +
   g3StructNat i j 7 * g3StructNat 7 k l +
   g3StructNat j k 7 * g3StructNat 7 i l +
   g3StructNat k i 7 * g3StructNat 7 j l +
   g3StructNat i j 8 * g3StructNat 8 k l +
   g3StructNat j k 8 * g3StructNat 8 i l +
   g3StructNat k i 8 * g3StructNat 8 j l +
   g3StructNat i j 9 * g3StructNat 9 k l +
   g3StructNat j k 9 * g3StructNat 9 i l +
   g3StructNat k i 9 * g3StructNat 9 j l +
   g3StructNat i j 10 * g3StructNat 10 k l +
   g3StructNat j k 10 * g3StructNat 10 i l +
   g3StructNat k i 10 * g3StructNat 10 j l +
   g3StructNat i j 11 * g3StructNat 11 k l +
   g3StructNat j k 11 * g3StructNat 11 i l +
   g3StructNat k i 11 * g3StructNat 11 j l) % 3

theorem g3JacobiNat_012 (i : Fin 3) (j k l : Fin 15) :
    g3JacobiNat i.1 j.1 k.1 l.1 = 0 := by
  revert k l
  fin_cases i <;> fin_cases j <;> decide

theorem g3JacobiNat_345 (i : Fin 3) (j k l : Fin 15) :
    g3JacobiNat (i.1 + 3) j.1 k.1 l.1 = 0 := by
  revert k l
  fin_cases i <;> fin_cases j <;> decide

theorem g3JacobiNat_of_lt_six (i j k l : Fin 15) (hi : i.1 < 6) :
    g3JacobiNat i.1 j.1 k.1 l.1 = 0 := by
  by_cases hi3 : i.1 < 3
  · exact g3JacobiNat_012 ⟨i.1, hi3⟩ j k l
  · have h345 := g3JacobiNat_345 ⟨i.1 - 3, by omega⟩ j k l
    have hidx : i.1 - 3 + 3 = i.1 := by omega
    rwa [hidx] at h345

theorem g3UpperNat_eq_zero_of_six_le (a b c : ℕ) (ha : 6 ≤ a) :
    g3UpperNat a b c = 0 := by
  unfold g3UpperNat
  split <;> omega

theorem g3StructNat_eq_zero_of_six_le (a b c : ℕ) (ha : 6 ≤ a) (hb : 6 ≤ b) :
    g3StructNat a b c = 0 := by
  unfold g3StructNat
  split_ifs <;> simp [g3UpperNat_eq_zero_of_six_le, ha, hb]

theorem g3JacobiNat_eq_zero (i j k l : Fin 15) :
    g3JacobiNat i.1 j.1 k.1 l.1 = 0 := by
  by_cases hi : i.1 < 6
  · exact g3JacobiNat_of_lt_six i j k l hi
  · by_cases hj : j.1 < 6
    · have h := g3JacobiNat_of_lt_six j k i l hj
      have hcyc : g3JacobiNat i.1 j.1 k.1 l.1 = g3JacobiNat j.1 k.1 i.1 l.1 := by
        unfold g3JacobiNat
        congr 1
        ring
      rw [hcyc, h]
    · by_cases hk : k.1 < 6
      · have h := g3JacobiNat_of_lt_six k i j l hk
        have hcyc : g3JacobiNat i.1 j.1 k.1 l.1 = g3JacobiNat k.1 i.1 j.1 l.1 := by
          unfold g3JacobiNat
          congr 1
          ring
        rw [hcyc, h]
      · unfold g3JacobiNat
        have hi' : 6 ≤ i.1 := by omega
        have hj' : 6 ≤ j.1 := by omega
        have hk' : 6 ≤ k.1 := by omega
        simp [g3StructNat_eq_zero_of_six_le, hi', hj', hk']

theorem g3StructNat_eq_zero_of_lt_six_fin (i j m : Fin 15) (hm : m.1 < 6) :
    g3StructNat i.1 j.1 m.1 = 0 := by
  revert j m hm
  fin_cases i <;> decide

theorem g3StructNat_eq_zero_of_lt_six (i j : Fin 15) (m : ℕ) (hm : m < 6) :
    g3StructNat i.1 j.1 m = 0 :=
  g3StructNat_eq_zero_of_lt_six_fin i j ⟨m, by omega⟩ hm

theorem g3StructNat_eq_zero_of_first_ge12_fin (m k l : Fin 15) (hm : 12 ≤ m.1) :
    g3StructNat m.1 k.1 l.1 = 0 := by
  revert k l hm
  fin_cases m <;> decide

theorem g3StructNat_eq_zero_of_first_ge12
    (m : ℕ) (hm0 : m < 15) (k l : Fin 15) (hm : 12 ≤ m) :
    g3StructNat m k.1 l.1 = 0 :=
  g3StructNat_eq_zero_of_first_ge12_fin ⟨m, hm0⟩ k l hm

theorem g3JacobiSum_mod_eq (i j k l : Fin 15) :
    (∑ m : Fin 15,
      (g3StructNat i.1 j.1 m.1 * g3StructNat m.1 k.1 l.1 +
       g3StructNat j.1 k.1 m.1 * g3StructNat m.1 i.1 l.1 +
       g3StructNat k.1 i.1 m.1 * g3StructNat m.1 j.1 l.1)) % 3 =
    g3JacobiNat i.1 j.1 k.1 l.1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd]
  rw [g3StructNat_eq_zero_of_lt_six i j 0 (by decide),
    g3StructNat_eq_zero_of_lt_six j k 0 (by decide),
    g3StructNat_eq_zero_of_lt_six k i 0 (by decide),
    g3StructNat_eq_zero_of_lt_six i j 1 (by decide),
    g3StructNat_eq_zero_of_lt_six j k 1 (by decide),
    g3StructNat_eq_zero_of_lt_six k i 1 (by decide),
    g3StructNat_eq_zero_of_lt_six i j 2 (by decide),
    g3StructNat_eq_zero_of_lt_six j k 2 (by decide),
    g3StructNat_eq_zero_of_lt_six k i 2 (by decide),
    g3StructNat_eq_zero_of_lt_six i j 3 (by decide),
    g3StructNat_eq_zero_of_lt_six j k 3 (by decide),
    g3StructNat_eq_zero_of_lt_six k i 3 (by decide),
    g3StructNat_eq_zero_of_lt_six i j 4 (by decide),
    g3StructNat_eq_zero_of_lt_six j k 4 (by decide),
    g3StructNat_eq_zero_of_lt_six k i 4 (by decide),
    g3StructNat_eq_zero_of_lt_six i j 5 (by decide),
    g3StructNat_eq_zero_of_lt_six j k 5 (by decide),
    g3StructNat_eq_zero_of_lt_six k i 5 (by decide),
    g3StructNat_eq_zero_of_first_ge12 12 (by decide) k l (by decide),
    g3StructNat_eq_zero_of_first_ge12 12 (by decide) i l (by decide),
    g3StructNat_eq_zero_of_first_ge12 12 (by decide) j l (by decide),
    g3StructNat_eq_zero_of_first_ge12 13 (by decide) k l (by decide),
    g3StructNat_eq_zero_of_first_ge12 13 (by decide) i l (by decide),
    g3StructNat_eq_zero_of_first_ge12 13 (by decide) j l (by decide),
    g3StructNat_eq_zero_of_first_ge12 14 (by decide) k l (by decide),
    g3StructNat_eq_zero_of_first_ge12 14 (by decide) i l (by decide),
    g3StructNat_eq_zero_of_first_ge12 14 (by decide) j l (by decide)]
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  unfold g3JacobiNat
  congr 1
  ring

theorem g3Struct_jacobi (i j k l : Fin 15) :
    ∑ m : Fin 15,
      (g3Struct i j m * g3Struct m k l +
       g3Struct j k m * g3Struct m i l +
       g3Struct k i m * g3Struct m j l) = 0 := by
  have hsum :
      (∑ m : Fin 15,
        (g3Struct i j m * g3Struct m k l +
         g3Struct j k m * g3Struct m i l +
         g3Struct k i m * g3Struct m j l)) =
      ((∑ m : Fin 15,
        (g3StructNat i.1 j.1 m.1 * g3StructNat m.1 k.1 l.1 +
         g3StructNat j.1 k.1 m.1 * g3StructNat m.1 i.1 l.1 +
         g3StructNat k.1 i.1 m.1 * g3StructNat m.1 j.1 l.1) : ℕ) : ZMod 3) := by
    simp only [g3Struct_eq_cast_g3StructNat, Nat.cast_sum, Nat.cast_add, Nat.cast_mul]
  rw [hsum, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero
    ((g3JacobiSum_mod_eq i j k l).trans (g3JacobiNat_eq_zero i j k l))

theorem g3Vec_jacobi (i j k : Fin 15) :
    ⁅⁅g3Vec i, g3Vec j⁆, g3Vec k⁆ + ⁅⁅g3Vec j, g3Vec k⁆, g3Vec i⁆ +
      ⁅⁅g3Vec k, g3Vec i⁆, g3Vec j⁆ = 0 := by
  ext l
  simp only [G3.add_val, Pi.add_apply, g3Vec_bracket_g3Vec_val, G3.zero_val, Pi.zero_apply,
    ← Finset.sum_add_distrib]
  exact g3Struct_jacobi i j k l

theorem g3_add_bracket (x y z : G3) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext k
  simp only [g3Bracket_val, G3.add_val, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem g3_bracket_add (x y z : G3) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext k
  simp only [g3Bracket_val, G3.add_val, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem g3_bracket_zero (y : G3) : ⁅y, (0 : G3)⁆ = 0 := by
  ext k
  simp [g3Bracket_val]

theorem g3_smul_bracket (c : ZMod 3) (x y : G3) : ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  ext k
  simp only [g3Bracket_val, G3.smul_val, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem g3_bracket_smul (c : ZMod 3) (x y : G3) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  ext k
  simp only [g3Bracket_val, G3.smul_val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem g3_sum_bracket {ι : Type*} (s : Finset ι) (f : ι → G3) (z : G3) :
    ⁅∑ i ∈ s, f i, z⁆ = ∑ i ∈ s, ⁅f i, z⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp [g3Bracket_val]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, g3_add_bracket, ih, Finset.sum_insert ha]

theorem g3_bracket_sum {ι : Type*} (x : G3) (s : Finset ι) (f : ι → G3) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp [g3Bracket_val]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, g3_bracket_add, ih, Finset.sum_insert ha]

theorem g3_bracket_self (x : G3) : ⁅x, x⁆ = 0 := by
  ext l
  simp only [g3Bracket_val, G3.zero_val, Pi.zero_apply]
  set S : ZMod 3 := ∑ i : Fin 15, ∑ j : Fin 15, x.val i * x.val j * g3Struct i j l
  have hswap : S + S = 0 := by
    conv_lhs =>
      arg 1
      dsimp [S]
      rw [Finset.sum_comm]
    dsimp [S]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [g3Struct_swap]
    ring
  have h2 : (2 : ZMod 3) * S = 0 := by
    rw [two_mul]
    exact hswap
  have h3 : (3 : ZMod 3) = 0 := rfl
  calc
    S = (3 : ZMod 3) * S - (2 : ZMod 3) * S := by ring
    _ = 0 * S - 0 := by rw [h3, h2]
    _ = 0 := by ring

theorem G3.sum_val {ι : Type*} (s : Finset ι) (f : ι → G3) (k : Fin 15) :
    (∑ i ∈ s, f i).val k = ∑ i ∈ s, (f i).val k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem g3_eq_sum_g3Vec (x : G3) : x = ∑ i : Fin 15, x.val i • g3Vec i := by
  ext k
  simp [G3.sum_val, g3Vec_val]

theorem g3_triple_bracket_expand (a b c : G3) :
    ⁅⁅a, b⁆, c⁆ =
      ∑ i : Fin 15, ∑ j : Fin 15, ∑ k : Fin 15,
        (a.val i * b.val j * c.val k) • ⁅⁅g3Vec i, g3Vec j⁆, g3Vec k⁆ := by
  conv_lhs => rw [g3_eq_sum_g3Vec a, g3_eq_sum_g3Vec b, g3_eq_sum_g3Vec c]
  simp only [g3_bracket_sum, g3_sum_bracket, g3_smul_bracket, g3_bracket_smul, Finset.smul_sum,
    smul_smul]
  have hswap1 :
      (∑ k : Fin 15, ∑ j : Fin 15, ∑ i : Fin 15,
        (c.val k * (b.val j * a.val i)) • ⁅⁅g3Vec i, g3Vec j⁆, g3Vec k⁆) =
      ∑ j : Fin 15, ∑ i : Fin 15, ∑ k : Fin 15,
        (c.val k * (b.val j * a.val i)) • ⁅⁅g3Vec i, g3Vec j⁆, g3Vec k⁆ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : c.val k * (b.val j * a.val i) = a.val i * b.val j * c.val k := by ring
  rw [hc]

theorem g3_triple_bracket_expand_val (a b c : G3) (l : Fin 15) :
    ⁅⁅a, b⁆, c⁆.val l =
      ∑ i : Fin 15, ∑ j : Fin 15, ∑ k : Fin 15,
        (a.val i * b.val j * c.val k) *
          (∑ m : Fin 15, g3Struct i j m * g3Struct m k l) := by
  rw [g3_triple_bracket_expand, G3.sum_val]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G3.sum_val]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [G3.sum_val]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [G3.smul_val, Pi.smul_apply, smul_eq_mul, g3Vec_bracket_g3Vec_val]

theorem g3_triple_bracket_expand_val_yzx (x y z : G3) (l : Fin 15) :
    ⁅⁅y, z⁆, x⁆.val l =
      ∑ i : Fin 15, ∑ j : Fin 15, ∑ k : Fin 15,
        (y.val j * z.val k * x.val i) *
          (∑ m : Fin 15, g3Struct j k m * g3Struct m i l) := by
  rw [g3_triple_bracket_expand_val]
  have h1 :
      (∑ p : Fin 15, ∑ q : Fin 15, ∑ r : Fin 15,
        (y.val p * z.val q * x.val r) *
          (∑ m : Fin 15, g3Struct p q m * g3Struct m r l)) =
      ∑ p : Fin 15, ∑ r : Fin 15, ∑ q : Fin 15,
        (y.val p * z.val q * x.val r) *
          (∑ m : Fin 15, g3Struct p q m * g3Struct m r l) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]

theorem g3_triple_bracket_expand_val_zxy (x y z : G3) (l : Fin 15) :
    ⁅⁅z, x⁆, y⁆.val l =
      ∑ i : Fin 15, ∑ j : Fin 15, ∑ k : Fin 15,
        (z.val k * x.val i * y.val j) *
          (∑ m : Fin 15, g3Struct k i m * g3Struct m j l) := by
  rw [g3_triple_bracket_expand_val, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem g3_jacobi (x y z : G3) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  ext l
  rw [G3.add_val, Pi.add_apply, G3.add_val, Pi.add_apply, G3.zero_val, Pi.zero_apply,
    g3_triple_bracket_expand_val x y z l, g3_triple_bracket_expand_val_yzx x y z l,
    g3_triple_bracket_expand_val_zxy x y z l]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hvec := g3Struct_jacobi i j k l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hvec
  calc
    x.val i * y.val j * z.val k * (∑ m : Fin 15, g3Struct i j m * g3Struct m k l) +
        y.val j * z.val k * x.val i * (∑ m : Fin 15, g3Struct j k m * g3Struct m i l) +
      z.val k * x.val i * y.val j * (∑ m : Fin 15, g3Struct k i m * g3Struct m j l)
        = (x.val i * y.val j * z.val k) *
            ((∑ m : Fin 15, g3Struct i j m * g3Struct m k l) +
             (∑ m : Fin 15, g3Struct j k m * g3Struct m i l) +
             (∑ m : Fin 15, g3Struct k i m * g3Struct m j l)) := by ring
    _ = (x.val i * y.val j * z.val k) * 0 := by rw [hvec]
    _ = 0 := mul_zero _

theorem g3_leibniz (x y z : G3) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have h := g3_jacobi x y z
  have h1 : ⁅⁅y, z⁆, x⁆ = -⁅x, ⁅y, z⁆⁆ := by
    have hs := g3_bracket_self (x + ⁅y, z⁆)
    rw [g3_add_bracket, g3_bracket_add, g3_bracket_add, g3_bracket_self, g3_bracket_self,
      zero_add, add_zero] at hs
    exact eq_neg_of_add_eq_zero_right hs
  have h2 : ⁅⁅z, x⁆, y⁆ = -⁅y, ⁅z, x⁆⁆ := by
    have hs := g3_bracket_self (y + ⁅z, x⁆)
    rw [g3_add_bracket, g3_bracket_add, g3_bracket_add, g3_bracket_self, g3_bracket_self,
      zero_add, add_zero] at hs
    exact eq_neg_of_add_eq_zero_right hs
  have h3 : ⁅z, x⁆ = -⁅x, z⁆ := by
    have hs := g3_bracket_self (x + z)
    rw [g3_add_bracket, g3_bracket_add, g3_bracket_add, g3_bracket_self, g3_bracket_self,
      zero_add, add_zero] at hs
    exact eq_neg_of_add_eq_zero_right hs
  have h4 : ⁅y, -⁅x, z⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by
    have h0 : ⁅y, ⁅x, z⁆ + -⁅x, z⁆⁆ = 0 := by rw [add_neg_cancel, g3_bracket_zero]
    rw [g3_bracket_add] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [h1, h2, h3, h4, neg_neg] at h
  exact eq_of_sub_eq_zero (by
    calc
      ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆)
          = -(⁅⁅x, y⁆, z⁆ + -⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅x, z⁆⁆) := by abel
      _ = -0 := by rw [h]
      _ = 0 := neg_zero)

instance : LieRing G3 where
  add_lie := g3_add_bracket
  lie_add := g3_bracket_add
  lie_self := g3_bracket_self
  leibniz_lie := g3_leibniz

instance : LieAlgebra (ZMod 3) G3 where
  lie_smul := g3_bracket_smul

theorem lie_g3Vec_val (i j k : Fin 15) :
    ⁅g3Vec i, g3Vec j⁆.val k = g3Struct i j k := by
  simp [g3Bracket_val]

/-- The structure constants of `G3` with respect to `g3Basis` equal `g3Struct`. -/
theorem structureConstants_g3Basis : structureConstants g3Basis = g3Struct := by
  ext i j k
  have h := congrArg (fun x : G3 ↦ g3Basis.repr x k) (basis_lie_eq_sum g3Basis i j)
  simp only [map_sum, map_smul, Module.Basis.repr_self] at h
  have hsum :
      (∑ x : Fin 15, structureConstants g3Basis i j x • (Finsupp.single x (1 : ZMod 3))) k =
      ∑ x : Fin 15, (structureConstants g3Basis i j x • (Finsupp.single x (1 : ZMod 3))) k := by
    induction (Finset.univ : Finset (Fin 15)) using Finset.induction_on with
    | empty => rfl
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum] at h
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [← h, g3Basis_eq_g3Vec, g3Basis_eq_g3Vec]
  exact lie_g3Vec_val i j k

/-! ### 3. Explicit derivations $d_1, d_2$ from `Figure \ref{fig_2}` -/

/-- `Nat` matrix entries of $d_1$ on `(0, ..., 14)` (`Figure \ref{fig_2}`). -/
def d1MatNat (j k : ℕ) : ℕ :=
  match j, k with
  | 1, 6 => 1
  | 2, 6 => 2
  | 2, 7 => 1
  | 3, 10 => 2
  | 3, 11 => 2
  | 4, 9 => 2
  | 5, 9 => 1
  | 9, 13 => 1
  | 10, 12 => 1
  | 11, 12 => 2
  | _, _ => 0

/-- `Nat` matrix entries of $d_2$ on `(0, ..., 14)` (`Figure \ref{fig_2}`). -/
def d2MatNat (j k : ℕ) : ℕ :=
  match j, k with
  | 1, 9 => 1
  | 6, 12 => 1
  | 7, 12 => 1
  | 8, 12 => 2
  | 8, 13 => 2
  | _, _ => 0

/-- Matrix entries of the derivation $d_1$ on `(v_1, ..., v_{15})` (`Figure \ref{fig_2}`,
`main.tex:462–469`). -/
def d1Mat (j k : Fin 15) : ZMod 3 := (d1MatNat j.1 k.1 : ZMod 3)

/-- Matrix entries of the derivation $d_2$ on `(v_1, ..., v_{15})` (`Figure \ref{fig_2}`,
`main.tex:462–465`). -/
def d2Mat (j k : Fin 15) : ZMod 3 := (d2MatNat j.1 k.1 : ZMod 3)

theorem d1Mat_eq_cast (j k : Fin 15) : d1Mat j k = (d1MatNat j.1 k.1 : ZMod 3) := (rfl)

theorem d2Mat_eq_cast (j k : Fin 15) : d2Mat j k = (d2MatNat j.1 k.1 : ZMod 3) := (rfl)

private theorem sum_fin15 (f : Fin 15 → ZMod 3) :
    ∑ m : Fin 15, f m =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- Linear endomorphism $d_1 : \mathfrak{g}_3 \to_{\mathbb{F}_3} \mathfrak{g}_3$. -/
def d1Lin : G3 →ₗ[ZMod 3] G3 where
  toFun x := ⟨fun k ↦ ∑ j : Fin 15, x.val j * d1Mat j k⟩
  map_add' x y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [mul_assoc, Finset.mul_sum]

/-- Linear endomorphism $d_2 : \mathfrak{g}_3 \to_{\mathbb{F}_3} \mathfrak{g}_3$. -/
def d2Lin : G3 →ₗ[ZMod 3] G3 where
  toFun x := ⟨fun k ↦ ∑ j : Fin 15, x.val j * d2Mat j k⟩
  map_add' x y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem d1Lin_val (x : G3) (k : Fin 15) :
    (d1Lin x).val k = ∑ j : Fin 15, x.val j * d1Mat j k :=
  (rfl)

@[simp]
theorem d2Lin_val (x : G3) (k : Fin 15) :
    (d2Lin x).val k = ∑ j : Fin 15, x.val j * d2Mat j k :=
  (rfl)

theorem bracket_g3Vec_left_val (x : G3) (j k : Fin 15) :
    ⁅x, g3Vec j⁆.val k = ∑ m : Fin 15, x.val m * g3Struct m j k := by
  simp only [g3Bracket_val, g3Vec_val, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem bracket_g3Vec_right_val (i : Fin 15) (y : G3) (k : Fin 15) :
    ⁅g3Vec i, y⁆.val k = ∑ m : Fin 15, y.val m * g3Struct i m k := by
  simp only [g3Bracket_val, g3Vec_val, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem d1Lin_leibniz_vec (i j : Fin 15) :
    d1Lin ⁅g3Vec i, g3Vec j⁆ = ⁅d1Lin (g3Vec i), g3Vec j⁆ + ⁅g3Vec i, d1Lin (g3Vec j)⁆ := by
  ext k
  simp only [G3.add_val, Pi.add_apply, d1Lin_val, lie_g3Vec_val]
  simp only [bracket_g3Vec_left_val, bracket_g3Vec_right_val, d1Lin_val, g3Vec_val, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [sum_fin15, d1Mat_eq_cast, g3Struct_eq_cast_g3StructNat, ← Nat.cast_mul,
    ← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  revert j k
  fin_cases i <;> decide

theorem d2Lin_leibniz_vec (i j : Fin 15) :
    d2Lin ⁅g3Vec i, g3Vec j⁆ = ⁅d2Lin (g3Vec i), g3Vec j⁆ + ⁅g3Vec i, d2Lin (g3Vec j)⁆ := by
  ext k
  simp only [G3.add_val, Pi.add_apply, d2Lin_val, lie_g3Vec_val]
  simp only [bracket_g3Vec_left_val, bracket_g3Vec_right_val, d2Lin_val, g3Vec_val, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [sum_fin15, d2Mat_eq_cast, g3Struct_eq_cast_g3StructNat, ← Nat.cast_mul,
    ← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  revert j k
  fin_cases i <;> decide

theorem leibniz_of_vec (f : G3 →ₗ[ZMod 3] G3)
    (hf : ∀ i j : Fin 15, f ⁅g3Vec i, g3Vec j⁆ = ⁅f (g3Vec i), g3Vec j⁆ + ⁅g3Vec i, f (g3Vec j)⁆)
    (x y : G3) : f ⁅x, y⁆ = ⁅x, f y⁆ + ⁅f x, y⁆ := by
  have h : f ⁅x, y⁆ = ⁅f x, y⁆ + ⁅x, f y⁆ := by
    conv_lhs => rw [g3_eq_sum_g3Vec x, g3_eq_sum_g3Vec y]
    conv_rhs => rw [g3_eq_sum_g3Vec x, g3_eq_sum_g3Vec y]
    rw [sum_lie, map_sum, map_sum, sum_lie, sum_lie, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sum, map_sum, lie_sum, map_sum, lie_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_lie, lie_smul, map_smul, map_smul, map_smul, map_smul, hf, smul_add,
      smul_add, smul_lie, lie_smul, smul_lie, lie_smul, smul_smul, smul_smul]
  exact h.trans (add_comm _ _)

/-- The explicit Lie derivation $d_1 \in \mathrm{Der}(\mathfrak{g}_3)$ from `Figure \ref{fig_2}`. -/
def d1Der : LieDerivation (ZMod 3) G3 G3 where
  toLinearMap := d1Lin
  leibniz' x y := by
    rw [sub_eq_add_neg, lie_skew]
    exact leibniz_of_vec d1Lin d1Lin_leibniz_vec x y

/-- The explicit Lie derivation $d_2 \in \mathrm{Der}(\mathfrak{g}_3)$ from `Figure \ref{fig_2}`. -/
def d2Der : LieDerivation (ZMod 3) G3 G3 where
  toLinearMap := d2Lin
  leibniz' x y := by
    rw [sub_eq_add_neg, lie_skew]
    exact leibniz_of_vec d2Lin d2Lin_leibniz_vec x y

@[simp] theorem d1Der_apply (x : G3) : d1Der x = d1Lin x := (rfl)
@[simp] theorem d2Der_apply (x : G3) : d2Der x = d2Lin x := (rfl)

/-! ### 4. Proof that $d_1, d_2 \in \mathrm{AID}(\mathfrak{g}_3)$ via 3-coordinate blocks -/

/-- Abbreviated triple over `ZMod 3` representing one 3-dimensional graded layer of `G3`. -/
abbrev Block3 := ZMod 3 × ZMod 3 × ZMod 3

/-- Assemble five 3-coordinate blocks (`0..2`, `3..5`, `6..8`, `9..11`, `12..14`) into `G3`. -/
def ofBlocks (b0 b1 b2 b3 b4 : Block3) : G3 where
  val k :=
    match k.1 with
    | 0 => b0.1 | 1 => b0.2.1 | 2 => b0.2.2
    | 3 => b1.1 | 4 => b1.2.1 | 5 => b1.2.2
    | 6 => b2.1 | 7 => b2.2.1 | 8 => b2.2.2
    | 9 => b3.1 | 10 => b3.2.1 | 11 => b3.2.2
    | 12 => b4.1 | 13 => b4.2.1 | 14 => b4.2.2
    | _ => 0

/-- Coordinates `(0, 1, 2)` of an element of `G3` (layer $V_1 = \mathrm{span}\{v_1, v_2, v_3\}$). -/
def G3.block0 (z : G3) : Block3 := (z.val 0, z.val 1, z.val 2)
/-- Coordinates `(3, 4, 5)` of an element of `G3` (layer $V_2 = \mathrm{span}\{v_4, v_5, v_6\}$). -/
def G3.block1 (z : G3) : Block3 := (z.val 3, z.val 4, z.val 5)
/-- Coordinates `(6, 7, 8)` of an element of `G3` (layer $V_3 = \mathrm{span}\{v_7, v_8, v_9\}$). -/
def G3.block2 (z : G3) : Block3 := (z.val 6, z.val 7, z.val 8)
/-- Coordinates `(9, 10, 11)` of `G3` (layer $V_4 = \mathrm{span}\{v_{10}, v_{11}, v_{12}\}$). -/
def G3.block3 (z : G3) : Block3 := (z.val 9, z.val 10, z.val 11)
/-- Coordinates `(12, 13, 14)` of `G3` (layer $V_5 = \mathrm{span}\{v_{13}, v_{14}, v_{15}\}$). -/
def G3.block4 (z : G3) : Block3 := (z.val 12, z.val 13, z.val 14)

theorem G3.eq_ofBlocks (z : G3) :
    z = ofBlocks z.block0 z.block1 z.block2 z.block3 z.block4 := by
  ext k; fin_cases k <;> rfl

theorem ofBlocks_eq_iff (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Block3) :
    ofBlocks a0 a1 a2 a3 a4 = ofBlocks b0 b1 b2 b3 b4 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
      first
      | exact congrFun (congrArg G3.val h) 0
      | exact congrFun (congrArg G3.val h) 1
      | exact congrFun (congrArg G3.val h) 2
      | exact congrFun (congrArg G3.val h) 3
      | exact congrFun (congrArg G3.val h) 4
      | exact congrFun (congrArg G3.val h) 5
      | exact congrFun (congrArg G3.val h) 6
      | exact congrFun (congrArg G3.val h) 7
      | exact congrFun (congrArg G3.val h) 8
      | exact congrFun (congrArg G3.val h) 9
      | exact congrFun (congrArg G3.val h) 10
      | exact congrFun (congrArg G3.val h) 11
      | exact congrFun (congrArg G3.val h) 12
      | exact congrFun (congrArg G3.val h) 13
      | exact congrFun (congrArg G3.val h) 14
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Embed `Block3` into coordinates `(0, 1, 2)` of `G3`. -/
def vB0 (u : Block3) : G3 := ofBlocks u 0 0 0 0
/-- Embed `Block3` into coordinates `(3, 4, 5)` of `G3`. -/
def vB1 (u : Block3) : G3 := ofBlocks 0 u 0 0 0
/-- Embed `Block3` into coordinates `(6, 7, 8)` of `G3`. -/
def vB2 (u : Block3) : G3 := ofBlocks 0 0 u 0 0
/-- Embed `Block3` into coordinates `(9, 10, 11)` of `G3`. -/
def vB3 (u : Block3) : G3 := ofBlocks 0 0 0 u 0
/-- Embed `Block3` into coordinates `(12, 13, 14)` of `G3`. -/
def vB4 (u : Block3) : G3 := ofBlocks 0 0 0 0 u

theorem vB0_eq_sum (u : Block3) :
    vB0 u = u.1 • g3Vec 0 + u.2.1 • g3Vec 1 + u.2.2 • g3Vec 2 := by
  ext k; fin_cases k <;> simp [vB0, ofBlocks]

theorem vB1_eq_sum (u : Block3) :
    vB1 u = u.1 • g3Vec 3 + u.2.1 • g3Vec 4 + u.2.2 • g3Vec 5 := by
  ext k; fin_cases k <;> simp [vB1, ofBlocks]

theorem vB2_eq_sum (u : Block3) :
    vB2 u = u.1 • g3Vec 6 + u.2.1 • g3Vec 7 + u.2.2 • g3Vec 8 := by
  ext k; fin_cases k <;> simp [vB2, ofBlocks]

theorem vB3_eq_sum (u : Block3) :
    vB3 u = u.1 • g3Vec 9 + u.2.1 • g3Vec 10 + u.2.2 • g3Vec 11 := by
  ext k; fin_cases k <;> simp [vB3, ofBlocks]

theorem vB4_eq_sum (u : Block3) :
    vB4 u = u.1 • g3Vec 12 + u.2.1 • g3Vec 13 + u.2.2 • g3Vec 14 := by
  ext k; fin_cases k <;> simp [vB4, ofBlocks]

theorem ofBlocks_eq_sum_vB (b0 b1 b2 b3 b4 : Block3) :
    ofBlocks b0 b1 b2 b3 b4 = vB0 b0 + vB1 b1 + vB2 b2 + vB3 b3 + vB4 b4 := by
  ext k; fin_cases k <;> simp [ofBlocks, vB0, vB1, vB2, vB3, vB4]

/-! #### Explicit bilinear block brackets -/

/-- `3 × 3` bracket map `(x, u) ↦` `block3` of `⁅vB1 x, vB0 u⁆`. -/
def map10 (u x : Block3) : Block3 :=
  (u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2,
   u.2.2 * x.1 + (2 * u.1 + 2 * u.2.2) * x.2.1 + 2 * u.2.1 * x.2.2,
   u.2.1 * x.1 + (2 * u.2.1 + u.2.2) * x.2.1 + (2 * u.1 + 2 * u.2.2) * x.2.2)

/-- `3 × 3` bracket map `(x, u) ↦` `block4` of `⁅vB3 x, vB0 u⁆`. -/
def map30 (u x : Block3) : Block3 :=
  (u.1 * x.1 + 2 * u.2.1 * (x.1 + x.2.1) + u.2.2 * (x.1 + 2 * x.2.1 + 2 * x.2.2),
   2 * u.1 * x.2.1 + u.2.1 * (x.2.1 + 2 * x.2.2) + u.2.2 * (2 * x.1 + x.2.1 + 2 * x.2.2),
   2 * u.1 * (x.2.1 + 2 * x.2.2) + u.2.1 * (x.1 + 2 * x.2.1 + x.2.2) + u.2.2 * (x.2.1 + x.2.2))

/-- `3 × 3` bracket map `(x, u) ↦` `block4` of `⁅vB2 x, vB1 u⁆`. -/
def map21 (u x : Block3) : Block3 :=
  (2 * u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2,
   2 * u.1 * x.2.2 + u.2.1 * (2 * x.1 + x.2.2) + u.2.2 * x.2.1,
   u.1 * (x.2.1 + 2 * x.2.2) + u.2.1 * (2 * x.1 + 2 * x.2.1 + 2 * x.2.2) +
     u.2.2 * (x.1 + x.2.1 + 2 * x.2.2))

theorem g3Vec_bracket_eq_of_eq (i j : Fin 15) (rhs : G3)
    (h : ∀ k : Fin 15, g3Struct i j k = rhs.val k) :
    ⁅g3Vec i, g3Vec j⁆ = rhs := by
  ext k
  rw [g3Vec_bracket_val, h k]

theorem lie_g3Vec_0_1 : ⁅g3Vec 0, g3Vec 1⁆ = (2 : ZMod 3) • g3Vec 6 :=
  g3Vec_bracket_eq_of_eq 0 1 _ (by decide)

theorem lie_g3Vec_0_2 : ⁅g3Vec 0, g3Vec 2⁆ = g3Vec 6 + (2 : ZMod 3) • g3Vec 7 :=
  g3Vec_bracket_eq_of_eq 0 2 _ (by decide)

theorem lie_g3Vec_1_2 : ⁅g3Vec 1, g3Vec 2⁆ = (2 : ZMod 3) • g3Vec 7 + g3Vec 8 :=
  g3Vec_bracket_eq_of_eq 1 2 _ (by decide)

theorem lie_vB0_vB0 (x u : Block3) :
    ⁅vB0 x, vB0 u⁆ =
      vB2 (2 * (x.1 * u.2.1 - x.2.1 * u.1) + (x.1 * u.2.2 - x.2.2 * u.1),
           2 * (x.1 * u.2.2 - x.2.2 * u.1) + 2 * (x.2.1 * u.2.2 - x.2.2 * u.2.1),
           x.2.1 * u.2.2 - x.2.2 * u.2.1) := by
  rw [vB0_eq_sum x, vB0_eq_sum u, vB2_eq_sum]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero]
  rw [← lie_skew (g3Vec 1) (g3Vec 0), ← lie_skew (g3Vec 2) (g3Vec 0),
    ← lie_skew (g3Vec 2) (g3Vec 1), lie_g3Vec_0_1, lie_g3Vec_0_2, lie_g3Vec_1_2]
  module

theorem lie_vB1_vB0 (x u : Block3) : ⁅vB1 x, vB0 u⁆ = vB3 (map10 u x) := by
  rw [vB1_eq_sum x, vB0_eq_sum u, vB3_eq_sum]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have h30 : ⁅g3Vec 3, g3Vec 0⁆ = g3Vec 9 :=
    g3Vec_bracket_eq_of_eq 3 0 _ (by decide)
  have h31 : ⁅g3Vec 3, g3Vec 1⁆ = g3Vec 11 :=
    g3Vec_bracket_eq_of_eq 3 1 _ (by decide)
  have h32 : ⁅g3Vec 3, g3Vec 2⁆ = g3Vec 10 :=
    g3Vec_bracket_eq_of_eq 3 2 _ (by decide)
  have h40 : ⁅g3Vec 4, g3Vec 0⁆ = (2 : ZMod 3) • g3Vec 10 :=
    g3Vec_bracket_eq_of_eq 4 0 _ (by decide)
  have h41 : ⁅g3Vec 4, g3Vec 1⁆ = g3Vec 9 + (2 : ZMod 3) • g3Vec 11 :=
    g3Vec_bracket_eq_of_eq 4 1 _ (by decide)
  have h42 : ⁅g3Vec 4, g3Vec 2⁆ = (2 : ZMod 3) • g3Vec 10 + g3Vec 11 :=
    g3Vec_bracket_eq_of_eq 4 2 _ (by decide)
  have h50 : ⁅g3Vec 5, g3Vec 0⁆ = (2 : ZMod 3) • g3Vec 11 :=
    g3Vec_bracket_eq_of_eq 5 0 _ (by decide)
  have h51 : ⁅g3Vec 5, g3Vec 1⁆ = (2 : ZMod 3) • g3Vec 10 :=
    g3Vec_bracket_eq_of_eq 5 1 _ (by decide)
  have h52 : ⁅g3Vec 5, g3Vec 2⁆ = g3Vec 9 + (2 : ZMod 3) • g3Vec 11 :=
    g3Vec_bracket_eq_of_eq 5 2 _ (by decide)
  rw [h30, h31, h32, h40, h41, h42, h50, h51, h52]
  ext k; fin_cases k <;> simp [map10] <;> ring

theorem lie_vB0_vB1 (x u : Block3) : ⁅vB0 x, vB1 u⁆ = vB3 (-map10 x u) := by
  rw [← lie_skew, lie_vB1_vB0]
  ext k; fin_cases k <;> simp [vB3, ofBlocks]

theorem lie_vB2_vB1 (x u : Block3) : ⁅vB2 x, vB1 u⁆ = vB4 (map21 u x) := by
  rw [vB2_eq_sum x, vB1_eq_sum u, vB4_eq_sum]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have h63 : ⁅g3Vec 6, g3Vec 3⁆ = (2 : ZMod 3) • g3Vec 12 :=
    g3Vec_bracket_eq_of_eq 6 3 _ (by decide)
  have h64 : ⁅g3Vec 6, g3Vec 4⁆ = (2 : ZMod 3) • g3Vec 13 + (2 : ZMod 3) • g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 6 4 _ (by decide)
  have h65 : ⁅g3Vec 6, g3Vec 5⁆ = g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 6 5 _ (by decide)
  have h73 : ⁅g3Vec 7, g3Vec 3⁆ = g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 7 3 _ (by decide)
  have h74 : ⁅g3Vec 7, g3Vec 4⁆ = g3Vec 12 + (2 : ZMod 3) • g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 7 4 _ (by decide)
  have h75 : ⁅g3Vec 7, g3Vec 5⁆ = g3Vec 13 + g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 7 5 _ (by decide)
  have h83 : ⁅g3Vec 8, g3Vec 3⁆ = (2 : ZMod 3) • g3Vec 13 + (2 : ZMod 3) • g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 8 3 _ (by decide)
  have h84 : ⁅g3Vec 8, g3Vec 4⁆ = g3Vec 13 + (2 : ZMod 3) • g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 8 4 _ (by decide)
  have h85 : ⁅g3Vec 8, g3Vec 5⁆ = g3Vec 12 + (2 : ZMod 3) • g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 8 5 _ (by decide)
  rw [h63, h64, h65, h73, h74, h75, h83, h84, h85]
  ext k; fin_cases k <;> simp [map21] <;> ring

theorem lie_vB1_vB2 (x u : Block3) : ⁅vB1 x, vB2 u⁆ = vB4 (-map21 x u) := by
  rw [← lie_skew, lie_vB2_vB1]
  ext k; fin_cases k <;> simp [vB4, ofBlocks]

theorem lie_vB3_vB0 (x u : Block3) : ⁅vB3 x, vB0 u⁆ = vB4 (map30 u x) := by
  rw [vB3_eq_sum x, vB0_eq_sum u, vB4_eq_sum]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have h90 : ⁅g3Vec 9, g3Vec 0⁆ = g3Vec 12 :=
    g3Vec_bracket_eq_of_eq 9 0 _ (by decide)
  have h91 : ⁅g3Vec 9, g3Vec 1⁆ = (2 : ZMod 3) • g3Vec 12 + g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 9 1 _ (by decide)
  have h92 : ⁅g3Vec 9, g3Vec 2⁆ = g3Vec 12 + (2 : ZMod 3) • g3Vec 13 :=
    g3Vec_bracket_eq_of_eq 9 2 _ (by decide)
  have h100 : ⁅g3Vec 10, g3Vec 0⁆ = (2 : ZMod 3) • g3Vec 13 + (2 : ZMod 3) • g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 10 0 _ (by decide)
  have h101 : ⁅g3Vec 10, g3Vec 1⁆ =
      (2 : ZMod 3) • g3Vec 12 + g3Vec 13 + (2 : ZMod 3) • g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 10 1 _ (by decide)
  have h102 : ⁅g3Vec 10, g3Vec 2⁆ =
      (2 : ZMod 3) • g3Vec 12 + g3Vec 13 + g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 10 2 _ (by decide)
  have h110 : ⁅g3Vec 11, g3Vec 0⁆ = g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 11 0 _ (by decide)
  have h111 : ⁅g3Vec 11, g3Vec 1⁆ = (2 : ZMod 3) • g3Vec 13 + g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 11 1 _ (by decide)
  have h112 : ⁅g3Vec 11, g3Vec 2⁆ =
      (2 : ZMod 3) • g3Vec 12 + (2 : ZMod 3) • g3Vec 13 + g3Vec 14 :=
    g3Vec_bracket_eq_of_eq 11 2 _ (by decide)
  rw [h90, h91, h92, h100, h101, h102, h110, h111, h112]
  ext k
  fin_cases k <;>
    simp only [G3.add_val, G3.smul_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, g3Vec_val, map30] <;>
    ring_nf <;>
    simp only [show (4 : ZMod 3) = 1 from rfl, mul_one]

theorem lie_vB0_vB3 (x u : Block3) : ⁅vB0 x, vB3 u⁆ = vB4 (-map30 x u) := by
  rw [← lie_skew, lie_vB3_vB0]
  ext k; fin_cases k <;> simp [vB4, ofBlocks]

theorem g3Struct_zero_of_layers (i j k : Fin 15)
    (hij : ((3 ≤ i.1 ∧ i.1 ≤ 5) ∧ (3 ≤ j.1 ∧ j.1 ≤ 5)) ∨
      ((6 ≤ i.1 ∧ i.1 ≤ 8) ∧ (j.1 ≤ 2 ∨ (6 ≤ j.1 ∧ j.1 ≤ 8))) ∨
      ((9 ≤ i.1 ∧ i.1 ≤ 11) ∧ (3 ≤ j.1 ∧ j.1 ≤ 11)) ∨
      12 ≤ j.1) :
    g3Struct i j k = 0 := by
  revert j k hij
  fin_cases i <;> decide

theorem g3Vec_bracket_zero_of_layers (i j : Fin 15)
    (hij : ((3 ≤ i.1 ∧ i.1 ≤ 5) ∧ (3 ≤ j.1 ∧ j.1 ≤ 5)) ∨
      ((6 ≤ i.1 ∧ i.1 ≤ 8) ∧ (j.1 ≤ 2 ∨ (6 ≤ j.1 ∧ j.1 ≤ 8))) ∨
      ((9 ≤ i.1 ∧ i.1 ≤ 11) ∧ (3 ≤ j.1 ∧ j.1 ≤ 11)) ∨
      12 ≤ j.1) :
    ⁅g3Vec i, g3Vec j⁆ = 0 := by
  ext k
  rw [g3Vec_bracket_val, g3Struct_zero_of_layers i j k hij, G3.zero_val, Pi.zero_apply]

theorem lie_vB1_vB1 (x u : Block3) : ⁅vB1 x, vB1 u⁆ = 0 := by
  rw [vB1_eq_sum x, vB1_eq_sum u]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have hz : ∀ i ∈ ({3, 4, 5} : Finset (Fin 15)), ∀ j ∈ ({3, 4, 5} : Finset (Fin 15)),
      ⁅g3Vec i, g3Vec j⁆ = 0 := by
    intro i hi j hj
    exact g3Vec_bracket_zero_of_layers i j (by revert i j hi hj; decide)
  simp [hz]

theorem lie_vB2_vB0 (x u : Block3) : ⁅vB2 x, vB0 u⁆ = 0 := by
  rw [vB2_eq_sum x, vB0_eq_sum u]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have hz : ∀ i ∈ ({6, 7, 8} : Finset (Fin 15)), ∀ j ∈ ({0, 1, 2} : Finset (Fin 15)),
      ⁅g3Vec i, g3Vec j⁆ = 0 := by
    intro i hi j hj
    exact g3Vec_bracket_zero_of_layers i j (by revert i j hi hj; decide)
  simp [hz]

theorem lie_vB0_vB2 (x u : Block3) : ⁅vB0 x, vB2 u⁆ = 0 := by
  rw [← lie_skew, lie_vB2_vB0, neg_zero]

theorem lie_vB2_vB2 (x u : Block3) : ⁅vB2 x, vB2 u⁆ = 0 := by
  rw [vB2_eq_sum x, vB2_eq_sum u]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have hz : ∀ i ∈ ({6, 7, 8} : Finset (Fin 15)), ∀ j ∈ ({6, 7, 8} : Finset (Fin 15)),
      ⁅g3Vec i, g3Vec j⁆ = 0 := by
    intro i hi j hj
    exact g3Vec_bracket_zero_of_layers i j (by revert i j hi hj; decide)
  simp [hz]

theorem lie_vB3_vB1 (x u : Block3) : ⁅vB3 x, vB1 u⁆ = 0 := by
  rw [vB3_eq_sum x, vB1_eq_sum u]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have hz : ∀ i ∈ ({9, 10, 11} : Finset (Fin 15)), ∀ j ∈ ({3, 4, 5} : Finset (Fin 15)),
      ⁅g3Vec i, g3Vec j⁆ = 0 := by
    intro i hi j hj
    exact g3Vec_bracket_zero_of_layers i j (by revert i j hi hj; decide)
  simp [hz]

theorem lie_vB1_vB3 (x u : Block3) : ⁅vB1 x, vB3 u⁆ = 0 := by
  rw [← lie_skew, lie_vB3_vB1, neg_zero]

theorem lie_vB3_vB2 (x u : Block3) : ⁅vB3 x, vB2 u⁆ = 0 := by
  rw [vB3_eq_sum x, vB2_eq_sum u]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have hz : ∀ i ∈ ({9, 10, 11} : Finset (Fin 15)), ∀ j ∈ ({6, 7, 8} : Finset (Fin 15)),
      ⁅g3Vec i, g3Vec j⁆ = 0 := by
    intro i hi j hj
    exact g3Vec_bracket_zero_of_layers i j (by revert i j hi hj; decide)
  simp [hz]

theorem lie_vB2_vB3 (x u : Block3) : ⁅vB2 x, vB3 u⁆ = 0 := by
  rw [← lie_skew, lie_vB3_vB2, neg_zero]

theorem lie_vB3_vB3 (x u : Block3) : ⁅vB3 x, vB3 u⁆ = 0 := by
  rw [vB3_eq_sum x, vB3_eq_sum u]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  have hz : ∀ i ∈ ({9, 10, 11} : Finset (Fin 15)), ∀ j ∈ ({9, 10, 11} : Finset (Fin 15)),
      ⁅g3Vec i, g3Vec j⁆ = 0 := by
    intro i hi j hj
    exact g3Vec_bracket_zero_of_layers i j (by revert i j hi hj; decide)
  simp [hz]

theorem lie_vB4_right (x : G3) (u : Block3) : ⁅x, vB4 u⁆ = 0 := by
  rw [g3_eq_sum_g3Vec x, vB4_eq_sum u, sum_lie]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [lie_add, smul_lie, lie_smul]
  have h12 : ⁅g3Vec i, g3Vec 12⁆ = 0 :=
    g3Vec_bracket_zero_of_layers i 12 (Or.inr (Or.inr (Or.inr (by decide))))
  have h13 : ⁅g3Vec i, g3Vec 13⁆ = 0 :=
    g3Vec_bracket_zero_of_layers i 13 (Or.inr (Or.inr (Or.inr (by decide))))
  have h14 : ⁅g3Vec i, g3Vec 14⁆ = 0 :=
    g3Vec_bracket_zero_of_layers i 14 (Or.inr (Or.inr (Or.inr (by decide))))
  simp only [h12, h13, h14, smul_zero, add_zero]

theorem lie_vB4_left (u : Block3) (y : G3) : ⁅vB4 u, y⁆ = 0 := by
  rw [← lie_skew, lie_vB4_right, neg_zero]

theorem vB3_add (a b : Block3) : vB3 a + vB3 b = vB3 (a + b) := by
  ext k; fin_cases k <;> simp [vB3, ofBlocks]

theorem vB4_add (a b : Block3) : vB4 a + vB4 b = vB4 (a + b) := by
  ext k; fin_cases k <;> simp [vB4, ofBlocks]

/-- Graded block expansion of `⁅ofBlocks x0 x1 x2 x3 0, z⁆`. -/
theorem lie_ofBlocks_eq (x0 x1 x2 x3 : Block3) (z : G3) :
    ⁅ofBlocks x0 x1 x2 x3 0, z⁆ =
      ofBlocks 0 0
        (2 * (x0.1 * z.block0.2.1 - x0.2.1 * z.block0.1) +
            (x0.1 * z.block0.2.2 - x0.2.2 * z.block0.1),
         2 * (x0.1 * z.block0.2.2 - x0.2.2 * z.block0.1) +
            2 * (x0.2.1 * z.block0.2.2 - x0.2.2 * z.block0.2.1),
         x0.2.1 * z.block0.2.2 - x0.2.2 * z.block0.2.1)
        (-map10 x0 z.block1 + map10 z.block0 x1)
        (-map30 x0 z.block3 - map21 x1 z.block2 + map21 z.block1 x2 + map30 z.block0 x3) := by
  have h1 : ofBlocks x0 x1 x2 x3 0 = vB0 x0 + vB1 x1 + vB2 x2 + vB3 x3 := by
    rw [ofBlocks_eq_sum_vB]; ext k; fin_cases k <;> simp [vB4, ofBlocks]
  have h2 : z = (vB0 z.block0 + vB1 z.block1 + vB2 z.block2 + vB3 z.block3) + vB4 z.block4 := by
    conv_lhs => rw [z.eq_ofBlocks]
    rw [ofBlocks_eq_sum_vB]
  conv_lhs => rw [h1, h2]
  rw [lie_add, lie_vB4_right, add_zero]
  simp only [add_lie, lie_add, lie_vB0_vB0, lie_vB0_vB1, lie_vB0_vB2, lie_vB0_vB3,
    lie_vB1_vB0, lie_vB1_vB1, lie_vB1_vB2, lie_vB1_vB3,
    lie_vB2_vB0, lie_vB2_vB1, lie_vB2_vB2, lie_vB2_vB3,
    lie_vB3_vB0, lie_vB3_vB1, lie_vB3_vB2, lie_vB3_vB3,
    add_zero, zero_add]
  have hv0 : vB0 (0 : Block3) = 0 := by ext k; fin_cases k <;> rfl
  have hv1 : vB1 (0 : Block3) = 0 := by ext k; fin_cases k <;> rfl
  rw [ofBlocks_eq_sum_vB, hv0, hv1, zero_add, zero_add]
  simp only [sub_eq_add_neg]
  rw [← vB3_add, ← vB4_add, ← vB4_add, ← vB4_add]
  abel

/-! #### Surjectivity of the four $3 \times 3$ non-degenerate blocks over $\mathbb{F}_3$ -/

theorem map10_surjective {u : Block3} (hu : u ≠ 0) (t : Block3) :
    ∃ x : Block3, map10 u x = t := by
  rcases u with ⟨a, b, c⟩
  revert b c hu t
  fin_cases a <;> decide

theorem map10_flip_surjective {u : Block3} (hu : u ≠ 0) (t : Block3) :
    ∃ x : Block3, -map10 x u = t := by
  rcases u with ⟨a, b, c⟩
  revert b c hu t
  fin_cases a <;> decide

theorem map30_surjective {u : Block3} (hu : u ≠ 0) (t : Block3) :
    ∃ x : Block3, map30 u x = t := by
  rcases u with ⟨a, b, c⟩
  revert b c hu t
  fin_cases a <;> decide

theorem map30_flip_surjective {u : Block3} (hu : u ≠ 0) (t : Block3) :
    ∃ x : Block3, -map30 x u = t := by
  rcases u with ⟨a, b, c⟩
  revert b c hu t
  fin_cases a <;> decide

theorem map21_surjective {u : Block3} (hu : u ≠ 0) (t : Block3) :
    ∃ x : Block3, map21 u x = t := by
  rcases u with ⟨a, b, c⟩
  revert b c hu t
  fin_cases a <;> decide

theorem map21_flip_surjective {u : Block3} (hu : u ≠ 0) (t : Block3) :
    ∃ x : Block3, -map21 x u = t := by
  rcases u with ⟨a, b, c⟩
  revert b c hu t
  fin_cases a <;> decide

/-- Unified 4-block solver for `ofBlocks 0 0 t2 t3 t4 ∈ ⁅G3, z⁆`. -/
theorem exists_bracket_eq_ofBlocks
    (z : G3) (t2 t3 t4 : Block3) (x0₀ : Block3)
    (hx0₀ :
      (2 * (x0₀.1 * z.block0.2.1 - x0₀.2.1 * z.block0.1) +
          (x0₀.1 * z.block0.2.2 - x0₀.2.2 * z.block0.1),
       2 * (x0₀.1 * z.block0.2.2 - x0₀.2.2 * z.block0.1) +
          2 * (x0₀.2.1 * z.block0.2.2 - x0₀.2.2 * z.block0.2.1),
       x0₀.2.1 * z.block0.2.2 - x0₀.2.2 * z.block0.2.1) = t2)
    (ht3 : z.block0 = 0 → z.block1 = 0 → t3 = 0)
    (ht4 : z.block0 = 0 → z.block1 = 0 → z.block2 = 0 → z.block3 = 0 → t4 = 0) :
    ∃ x : G3, ofBlocks 0 0 t2 t3 t4 = ⁅x, z⁆ := by
  by_cases h0 : z.block0 ≠ 0
  · obtain ⟨x1, hx1⟩ := map10_surjective h0 (t3 + map10 x0₀ z.block1)
    obtain ⟨x3, hx3⟩ := map30_surjective h0 (t4 + map30 x0₀ z.block3 + map21 x1 z.block2)
    refine ⟨ofBlocks x0₀ x1 0 x3 0, ?_⟩
    rw [lie_ofBlocks_eq, ofBlocks_eq_iff]
    refine ⟨by simp, by simp, hx0₀.symm, ?_, ?_⟩
    · calc
        t3 = (t3 + map10 x0₀ z.block1) - map10 x0₀ z.block1 := by abel
        _ = map10 z.block0 x1 - map10 x0₀ z.block1 := by rw [hx1]
        _ = -map10 x0₀ z.block1 + map10 z.block0 x1 := by abel
    · have h20 : map21 z.block1 (0 : Block3) = 0 := by simp [map21]
      calc
        t4 = (t4 + map30 x0₀ z.block3 + map21 x1 z.block2) -
              map30 x0₀ z.block3 - map21 x1 z.block2 := by abel
        _ = map30 z.block0 x3 - map30 x0₀ z.block3 - map21 x1 z.block2 := by rw [hx3]
        _ = -map30 x0₀ z.block3 - map21 x1 z.block2 +
              map21 z.block1 0 + map30 z.block0 x3 := by rw [h20]; abel
  · rw [not_ne_iff] at h0
    have ht2_zero : t2 = 0 := by rw [← hx0₀, h0]; simp
    by_cases h1 : z.block1 ≠ 0
    · obtain ⟨x0, hx0⟩ := map10_flip_surjective h1 t3
      obtain ⟨x2, hx2⟩ := map21_surjective h1 (t4 + map30 x0 z.block3)
      refine ⟨ofBlocks x0 0 x2 0 0, ?_⟩
      rw [lie_ofBlocks_eq, ofBlocks_eq_iff]
      have h10 : map10 z.block0 (0 : Block3) = 0 := by simp [map10]
      have h21 : map21 (0 : Block3) z.block2 = 0 := by simp [map21]
      have h30 : map30 z.block0 (0 : Block3) = 0 := by simp [map30]
      refine ⟨by simp, by simp, ?_, ?_, ?_⟩
      · rw [ht2_zero, h0]; ext <;> simp
      · rw [h10, add_zero, hx0]
      · calc
          t4 = (t4 + map30 x0 z.block3) - map30 x0 z.block3 := by abel
          _ = map21 z.block1 x2 - map30 x0 z.block3 := by rw [hx2]
          _ = -map30 x0 z.block3 - map21 0 z.block2 +
                map21 z.block1 x2 + map30 z.block0 0 := by rw [h21, h30]; abel
    · rw [not_ne_iff] at h1
      have ht3_zero : t3 = 0 := ht3 h0 h1
      by_cases h2 : z.block2 ≠ 0
      · obtain ⟨x1, hx1⟩ := map21_flip_surjective h2 t4
        refine ⟨ofBlocks 0 x1 0 0 0, ?_⟩
        rw [lie_ofBlocks_eq, ofBlocks_eq_iff]
        have h10a : map10 (0 : Block3) z.block1 = 0 := by simp [map10]
        have h10b : map10 z.block0 x1 = 0 := by rw [h0]; simp [map10]
        have h30a : map30 (0 : Block3) z.block3 = 0 := by simp [map30]
        have h21b : map21 z.block1 (0 : Block3) = 0 := by simp [map21]
        have h30b : map30 z.block0 (0 : Block3) = 0 := by simp [map30]
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        · rw [ht2_zero, h0]; ext <;> simp
        · rw [ht3_zero, h10a, h10b]; rfl
        · rw [h30a, h21b, h30b, neg_zero, zero_sub, add_zero, add_zero, hx1]
      · rw [not_ne_iff] at h2
        by_cases h3 : z.block3 ≠ 0
        · obtain ⟨x0, hx0⟩ := map30_flip_surjective h3 t4
          refine ⟨ofBlocks x0 0 0 0 0, ?_⟩
          rw [lie_ofBlocks_eq, ofBlocks_eq_iff]
          have h10a : map10 x0 z.block1 = 0 := by rw [h1]; simp [map10]
          have h10b : map10 z.block0 (0 : Block3) = 0 := by simp [map10]
          have h21a : map21 (0 : Block3) z.block2 = 0 := by simp [map21]
          have h21b : map21 z.block1 (0 : Block3) = 0 := by simp [map21]
          have h30b : map30 z.block0 (0 : Block3) = 0 := by simp [map30]
          refine ⟨by simp, by simp, ?_, ?_, ?_⟩
          · rw [ht2_zero, h0]; ext <;> simp
          · rw [ht3_zero, h10a, h10b]; rfl
          · rw [h21a, h21b, h30b, sub_zero, add_zero, add_zero, hx0]
        · rw [not_ne_iff] at h3
          refine ⟨0, ?_⟩
          rw [zero_lie, ht2_zero, ht3_zero, ht4 h0 h1 h2 h3]
          ext k; fin_cases k <;> rfl

theorem d1Der_eq_ofBlocks (z : G3) :
    d1Der z = ofBlocks 0 0
      (z.block0.2.1 + 2 * z.block0.2.2, z.block0.2.2, 0)
      (2 * z.block1.2.1 + z.block1.2.2, 2 * z.block1.1, 2 * z.block1.1)
      (z.block3.2.1 + 2 * z.block3.2.2, z.block3.1, 0) := by
  ext k
  simp only [d1Der_apply, d1Lin_val]
  fin_cases k <;>
    simp [d1Mat, d1MatNat, ofBlocks, G3.block0, G3.block1, G3.block3, Fin.sum_univ_succ] <;>
    ring

theorem d2Der_eq_ofBlocks (z : G3) :
    d2Der z = ofBlocks 0 0 0
      (z.block0.2.1, 0, 0)
      (z.block2.1 + z.block2.2.1 + 2 * z.block2.2.2, 2 * z.block2.2.2, 0) := by
  ext k
  simp only [d2Der_apply, d2Lin_val]
  fin_cases k <;>
    simp [d2Mat, d2MatNat, ofBlocks, G3.block0, G3.block2, Fin.sum_univ_succ] <;>
    ring

/-- The derivation $d_1$ is almost-inner ($d_1 \in \mathrm{AID}(\mathfrak{g}_3)$). -/
theorem d1Der_mem_almostInnerDerivations : d1Der ∈ almostInnerDerivations (ZMod 3) G3 := by
  rw [mem_almostInnerDerivations_iff, isAlmostInner_iff]
  intro z
  rw [d1Der_eq_ofBlocks z]
  refine exists_bracket_eq_ofBlocks z _ _ _ (2, 0, 0) ?_ ?_ ?_
  · ext
    · simp; ring_nf; simp only [show (4 : ZMod 3) = 1 from rfl, mul_one]
    · simp; ring_nf; simp only [show (4 : ZMod 3) = 1 from rfl, mul_one]
    · simp
  · intro _ h1; simp [h1]
  · intro _ _ _ h3; simp [h3]

/-- The derivation $d_2$ is almost-inner ($d_2 \in \mathrm{AID}(\mathfrak{g}_3)$). -/
theorem d2Der_mem_almostInnerDerivations : d2Der ∈ almostInnerDerivations (ZMod 3) G3 := by
  rw [mem_almostInnerDerivations_iff, isAlmostInner_iff]
  intro z
  rw [d2Der_eq_ofBlocks z]
  refine exists_bracket_eq_ofBlocks z _ _ _ 0 ?_ ?_ ?_
  · simp
  · intro h0 _; simp [h0]
  · intro _ _ h2 _; simp [h2]

/-! ### 5. Non-inner commutator $[d_1, d_2] \notin \mathrm{Inn}(\mathfrak{g}_3)$ -/

theorem bracket_d1Der_d2Der_g3Vec_0 : ⁅d1Der, d2Der⁆ (g3Vec 0) = 0 := by
  ext k
  rw [LieDerivation.commutator_apply]
  simp only [G3.sub_val, Pi.sub_apply, d1Der_apply, d2Der_apply, d1Lin_val, d2Lin_val, G3.zero_val,
    Pi.zero_apply]
  revert k
  decide

theorem bracket_d1Der_d2Der_g3Vec_1 :
    ⁅d1Der, d2Der⁆ (g3Vec 1) = (2 : ZMod 3) • g3Vec 12 + g3Vec 13 := by
  ext k
  rw [LieDerivation.commutator_apply]
  simp only [G3.sub_val, G3.add_val, G3.smul_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, d1Der_apply, d2Der_apply, d1Lin_val, d2Lin_val]
  revert k
  decide

theorem bracket_d1Der_d2Der_g3Vec_2 : ⁅d1Der, d2Der⁆ (g3Vec 2) = 0 := by
  ext k
  rw [LieDerivation.commutator_apply]
  simp only [G3.sub_val, Pi.sub_apply, d1Der_apply, d2Der_apply, d1Lin_val, d2Lin_val, G3.zero_val,
    Pi.zero_apply]
  revert k
  decide

/-- The derivations $d_1$ and $d_2$ do not commute (`main.tex:430`). -/
theorem bracket_d1Der_d2Der_ne_zero : ⁅d1Der, d2Der⁆ ≠ 0 := by
  intro h
  have hv : ⁅d1Der, d2Der⁆ (g3Vec 1) = (0 : LieDerivation (ZMod 3) G3 G3) (g3Vec 1) := by rw [h]
  rw [bracket_d1Der_d2Der_g3Vec_1, LieDerivation.zero_apply] at hv
  have hc : ((2 : ZMod 3) • g3Vec 12 + g3Vec 13).val 12 = (0 : G3).val 12 :=
    congrFun (congrArg G3.val hv) 12
  exact absurd hc (by decide)

theorem map30_system_impossible (u : Block3)
    (h0 : map30 (1, 0, 0) u = 0) (h1 : map30 (0, 1, 0) u = (2, 1, 0)) : False := by
  rcases u with ⟨a, b, c⟩
  revert a b c h0 h1
  decide

theorem ad_eq_bracket_d1Der_d2Der_impossible (x : G3)
    (h0 : ⁅x, g3Vec 0⁆ = 0)
    (h1 : ⁅x, g3Vec 1⁆ = (2 : ZMod 3) • g3Vec 12 + g3Vec 13) : False := by
  have hx_eq : x = ofBlocks x.block0 x.block1 x.block2 x.block3 0 + vB4 x.block4 := by
    conv_lhs => rw [x.eq_ofBlocks]
    rw [ofBlocks_eq_sum_vB, ofBlocks_eq_sum_vB]
    ext k; fin_cases k <;> simp [vB4, ofBlocks]
  have hv0 : g3Vec 0 = ofBlocks (1, 0, 0) 0 0 0 0 := by ext k; fin_cases k <;> decide
  have hv1 : g3Vec 1 = ofBlocks (0, 1, 0) 0 0 0 0 := by ext k; fin_cases k <;> decide
  have hrhs1 : (2 : ZMod 3) • g3Vec 12 + g3Vec 13 = ofBlocks 0 0 0 0 (2, 1, 0) := by
    ext k; fin_cases k <;> decide
  rw [hx_eq, hv0, add_lie, lie_vB4_left, add_zero, lie_ofBlocks_eq] at h0
  rw [hx_eq, hv1, add_lie, lie_vB4_left, add_zero, lie_ofBlocks_eq, hrhs1] at h1
  have hzero : (0 : G3) = ofBlocks 0 0 0 0 0 := by ext k; fin_cases k <;> rfl
  rw [hzero, ofBlocks_eq_iff] at h0
  rw [ofBlocks_eq_iff] at h1
  rcases h0 with ⟨_, _, h0_2, _, h0_4⟩
  rcases h1 with ⟨_, _, h1_2, _, h1_4⟩
  have hb0_0 : (ofBlocks (1, 0, 0) 0 0 0 0).block0 = (1, 0, 0) := rfl
  have hb0_1 : (ofBlocks (1, 0, 0) 0 0 0 0).block1 = (0, 0, 0) := rfl
  have hb0_2 : (ofBlocks (1, 0, 0) 0 0 0 0).block2 = (0, 0, 0) := rfl
  have hb0_3 : (ofBlocks (1, 0, 0) 0 0 0 0).block3 = (0, 0, 0) := rfl
  have hb1_0 : (ofBlocks (0, 1, 0) 0 0 0 0).block0 = (0, 1, 0) := rfl
  have hb1_1 : (ofBlocks (0, 1, 0) 0 0 0 0).block1 = (0, 0, 0) := rfl
  have hb1_2 : (ofBlocks (0, 1, 0) 0 0 0 0).block2 = (0, 0, 0) := rfl
  have hb1_3 : (ofBlocks (0, 1, 0) 0 0 0 0).block3 = (0, 0, 0) := rfl
  rw [hb0_0] at h0_2
  rw [hb0_0, hb0_1, hb0_2, hb0_3] at h0_4
  rw [hb1_0] at h1_2
  rw [hb1_0, hb1_1, hb1_2, hb1_3] at h1_4
  simp only [G3.block0, G3.block3] at h0_2 h0_4 h1_2 h1_4
  have h0_2_1 := congrArg Prod.fst h0_2
  have h1_2_1 := congrArg Prod.fst h1_2
  have h1_2_3 := congrArg (fun p : Block3 ↦ p.2.2) h1_2
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, sub_zero, zero_sub,
    add_zero] at h0_2_1 h1_2_1 h1_2_3
  have hx2 : x.val 2 = 0 := neg_eq_zero.mp h1_2_3
  have hx1 : x.val 1 = 0 := by
    rw [hx2, neg_zero, add_zero] at h0_2_1
    have h := congrArg (fun t : ZMod 3 ↦ (2 : ZMod 3) * t) h0_2_1
    simpa [← mul_assoc, show (2 : ZMod 3) * 2 = 1 from rfl] using h
  have hx0 : x.val 0 = 0 := by
    have h := congrArg (fun t : ZMod 3 ↦ (2 : ZMod 3) * t) h1_2_1
    simpa [← mul_assoc, show (2 : ZMod 3) * 2 = 1 from rfl] using h
  simp only [hx0, hx1, hx2] at h0_4 h1_4
  have hm30 : ∀ u : Block3, map30 (0, 0, 0) u = 0 := by
    intro u; ext <;> simp [map30]
  have hm21a : ∀ u : Block3, map21 (0, 0, 0) u = 0 := by
    intro u; ext <;> simp [map21]
  have hm21b : ∀ u : Block3, map21 u (0, 0, 0) = 0 := by
    intro u; ext <;> simp [map21]
  rw [hm30, hm21b, hm21a, neg_zero, sub_zero, zero_add, zero_add] at h0_4 h1_4
  exact map30_system_impossible x.block3 h0_4 h1_4

/-- The Lie bracket $[d_1, d_2]$ is not an inner derivation of $\mathfrak{g}_3$. -/
theorem bracket_d1Der_d2Der_not_mem_innerIdeal :
    ⁅d1Der, d2Der⁆ ∉ LieDerivation.innerIdeal (ZMod 3) G3 := by
  rw [LieDerivation.mem_innerIdeal_iff]
  rintro ⟨x, hx⟩
  have h0 : LieDerivation.ad (ZMod 3) G3 x (g3Vec 0) = ⁅d1Der, d2Der⁆ (g3Vec 0) :=
    congrFun (congrArg DFunLike.coe hx) (g3Vec 0)
  have h1 : LieDerivation.ad (ZMod 3) G3 x (g3Vec 1) = ⁅d1Der, d2Der⁆ (g3Vec 1) :=
    congrFun (congrArg DFunLike.coe hx) (g3Vec 1)
  rw [LieDerivation.ad_apply_apply, bracket_d1Der_d2Der_g3Vec_0] at h0
  rw [LieDerivation.ad_apply_apply, bracket_d1Der_d2Der_g3Vec_1] at h1
  exact ad_eq_bracket_d1Der_d2Der_impossible x h0 h1

/-- In particular, $d_1 \notin \mathrm{Inn}(\mathfrak{g}_3)$. -/
theorem d1Der_not_mem_innerIdeal : d1Der ∉ LieDerivation.innerIdeal (ZMod 3) G3 := by
  intro h1
  have hbr : ⁅d1Der, d2Der⁆ ∈ LieDerivation.innerIdeal (ZMod 3) G3 := by
    rw [← lie_skew d1Der d2Der]
    exact Submodule.neg_mem _ (LieSubmodule.lie_mem (LieDerivation.innerIdeal (ZMod 3) G3) h1)
  exact bracket_d1Der_d2Der_not_mem_innerIdeal hbr

/-- In particular, $d_2 \notin \mathrm{Inn}(\mathfrak{g}_3)$. -/
theorem d2Der_not_mem_innerIdeal : d2Der ∉ LieDerivation.innerIdeal (ZMod 3) G3 := by
  intro h2
  exact bracket_d1Der_d2Der_not_mem_innerIdeal
    (LieSubmodule.lie_mem (LieDerivation.innerIdeal (ZMod 3) G3) h2)

/-- **Main Theorem of Section 4** (`main.tex:387–389, 428–473`): the Tate–Shafarevich Lie algebra
$\Sha(\mathfrak{g}_3) = \mathrm{AID}(\mathfrak{g}_3) / \mathrm{Inn}(\mathfrak{g}_3)$ is
non-abelian. -/
theorem tateShafarevich_g3_not_isLieAbelian :
    ¬ IsLieAbelian (TateShafarevichAlgebra (ZMod 3) G3) :=
  not_isLieAbelian_tateShafarevichAlgebra_of_exists
    (mem_almostInnerDerivations_iff.mp d1Der_mem_almostInnerDerivations)
    (mem_almostInnerDerivations_iff.mp d2Der_mem_almostInnerDerivations)
    bracket_d1Der_d2Der_not_mem_innerIdeal

/-- Existence of a finite-dimensional Lie algebra over $\mathbb{F}_3$ (of dimension $15$) with
non-abelian Tate–Shafarevich Lie algebra, answering Kunyavskii–Ostapenko Question 4.1(i) in
characteristic $3$ (`main.tex:388–389`). -/
theorem exists_finite_lieAlgebra_nonAbelian_tateShafarevich_char3 :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra (ZMod 3) L),
      Finite L ∧ Module.finrank (ZMod 3) L = 15 ∧
        ¬ IsLieAbelian (TateShafarevichAlgebra (ZMod 3) L) :=
  ⟨G3, inferInstance, inferInstance, inferInstance, finrank_g3,
    tateShafarevich_g3_not_isLieAbelian⟩

end Papers.arxiv_2403_05905
