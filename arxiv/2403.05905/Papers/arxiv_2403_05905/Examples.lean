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

public import Papers.arxiv_2403_05905.MatrixAndMinors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Computational Examples of Almost-Inner Derivations via Minor Ideals

This module formalizes Section 3 (`\label{sec_ex}`, `main.tex:328–376`) of Dietrich–de Graaf
(`arXiv:2403.05905v1`), illustrating the polynomial minor-ideal radical criterion and the
Rabinowitsch witness refinement on two concrete finite-dimensional Lie algebras:

## Main declarations

* `Papers.arxiv_2403_05905.LieG623`, `Papers.arxiv_2403_05905.lieG623Basis`: the $6$-dimensional
  complex Lie algebra $\mathfrak{g}_{6,23}$ (`main.tex:328–349`) with nonzero brackets
  $[b_1, b_2] = b_3$, $[b_1, b_3] = b_5$, $[b_1, b_4] = b_6$, and $[b_2, b_4] = b_5$ (`0`-indexed
  as `b_0..b_5`).
* `Papers.arxiv_2403_05905.g623Delta1`, `Papers.arxiv_2403_05905.g623Delta2`,
  `Papers.arxiv_2403_05905.g623Delta1_not_mem_innerIdeal`,
  `Papers.arxiv_2403_05905.g623Delta2_not_mem_innerIdeal`,
  `Papers.arxiv_2403_05905.g623Delta_outer_linearIndependent`: two outer derivations
  $\delta_1, \delta_2 \in \mathrm{Der}(\mathfrak{g}_{6,23})$ whose outer classes are linearly
  independent.
* `Papers.arxiv_2403_05905.g623Delta1_augBracketMinorIdeal_le_radical`,
  `Papers.arxiv_2403_05905.g623Delta2_augBracketMinorIdeal_le_radical`,
  `Papers.arxiv_2403_05905.g623Delta1_mem_almostInner`,
  `Papers.arxiv_2403_05905.g623Delta2_mem_almostInner`,
  `Papers.arxiv_2403_05905.g623Delta_tateShafarevich_linearIndependent`: verification that
  $\mathcal{I}_{\delta_k, r}(z) \subseteq \sqrt{\mathcal{I}_r(z)}$ for all $r \ge 1$, deducing
  $\delta_1, \delta_2 \in \mathrm{AID}(\mathfrak{g}_{6,23})$ and linear independence of their
  cosets in $\Sha(\mathfrak{g}_{6,23})$.
* `Papers.arxiv_2403_05905.LieG5`, `Papers.arxiv_2403_05905.lieG5Basis`,
  `Papers.arxiv_2403_05905.g5Delta1`: the $5$-dimensional Lie algebra (`main.tex:352–376`) over a
  field $F$ with nonzero brackets $[b_1, b_4] = b_1$, $[b_1, b_5] = -b_2$, $[b_2, b_4] = b_2$,
  $[b_2, b_5] = b_1$, and $[b_4, b_5] = b_3$ (`0`-indexed as `b_0..b_4`), together with the
  derivation $\delta_1$ sending $b_0 \mapsto -b_0$ and $b_1 \mapsto -b_1$.
* `Papers.arxiv_2403_05905.g5WitnessC`,
  `Papers.arxiv_2403_05905.g5WitnessC_mem_zeroLocus`,
  `Papers.arxiv_2403_05905.g5_augMinor_det`,
  `Papers.arxiv_2403_05905.exists_g5_minor_witness`,
  `Papers.arxiv_2403_05905.g5Delta1_complex_not_mem_almostInner`,
  `Papers.arxiv_2403_05905.g5_no_real_rabinowitsch_witness`: over $\mathbb{C}$, the Rabinowitsch
  witness $\tilde{z} = (1, 1, 0, -i, 1)$ and $y = 1/2$ refutes
  $\delta_1 \in \mathrm{AID}(\mathfrak{g})$, whereas over $\mathbb{R}$ the minor polynomial
  $(z_1^2 + z_2^2) z_5$ admits no Rabinowitsch witness on the zero locus of $\mathcal{I}_3(z)$.

## Source correspondence

In `main.tex` (`arXiv:2403.05905v1`, Section 3 `\label{sec_ex}`,
lines 328–376):
* Example 1 (lines 328–349): `LieG623`, `lieG623Basis`, `g623Delta1`, `g623Delta2`,
  `g623Delta1_not_mem_innerIdeal`, `g623Delta2_not_mem_innerIdeal`,
  `g623Delta_outer_linearIndependent`, `g623Delta1_augBracketMinorIdeal_le_radical`,
  `g623Delta2_augBracketMinorIdeal_le_radical`, `g623Delta1_mem_almostInner`,
  `g623Delta2_mem_almostInner`, `g623Delta_tateShafarevich_linearIndependent`.
* Example 2 (lines 352–376): `LieG5`, `lieG5Basis`, `g5Delta1`, `g5WitnessC`,
  `g5WitnessC_mem_zeroLocus`, `g5_augMinor_det`, `exists_g5_minor_witness`,
  `g5Delta1_complex_not_mem_almostInner`, `g5_complex_pointwiseInner_strict_lt`,
  `g5_no_real_rabinowitsch_witness`.

## Formalization Notes

None in Section 3 (`main.tex:328–376`); note that in Example 1 (`main.tex:333`), the radical
inclusions $\mathcal{I}_{\delta, r}(z) \subseteq \sqrt{\mathcal{I}_r(z)}$ are checked for all
$r \ge 1$ (`r = 1, 2, 3` and `r ≥ 4` identically zero) in accordance with the repaired
$r \ge 1$ hypothesis of Corollary `\ref{cor}`.
-/

public section

namespace Papers.arxiv_2403_05905

section PrivateHelpers

private def jacobiTerm {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Fin n → Fin n → R) (i j k l : Fin n) : R :=
  ∑ m : Fin n, (S i j m * S m k l + S j k m * S m i l + S k i m * S m j l)

private lemma jacobiTerm_cyclic {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Fin n → Fin n → R) (i j k l : Fin n) :
    jacobiTerm S j k i l = jacobiTerm S i j k l := by
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma jacobiTerm_swap_ij {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Fin n → Fin n → R)
    (hswap : ∀ a b c, S b a c = -S a b c) (i j k l : Fin n) :
    jacobiTerm S j i k l = -jacobiTerm S i j k l := by
  dsimp only [jacobiTerm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hswap j i m, hswap i k m, hswap k j m]
  ring

private lemma jacobiTerm_self_ij {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Fin n → Fin n → R)
    (hself : ∀ a c, S a a c = 0) (hswap : ∀ a b c, S b a c = -S a b c)
    (i k l : Fin n) :
    jacobiTerm S i i k l = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [hself i m, hswap k i m]
  ring

private lemma jacobiTerm_eq_zero_of_lt {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Fin n → Fin n → R)
    (hself : ∀ a c, S a a c = 0) (hswap : ∀ a b c, S b a c = -S a b c)
    (hlt : ∀ a b c l : Fin n, a.1 < b.1 → b.1 < c.1 → jacobiTerm S a b c l = 0)
    (i j k l : Fin n) :
    jacobiTerm S i j k l = 0 := by
  have h_jik : jacobiTerm S j i k l = -jacobiTerm S i j k l :=
    jacobiTerm_swap_ij S hswap i j k l
  have h_jki : jacobiTerm S j k i l = jacobiTerm S i j k l :=
    jacobiTerm_cyclic S i j k l
  have h_kij : jacobiTerm S k i j l = jacobiTerm S i j k l :=
    (jacobiTerm_cyclic S j k i l).trans h_jki
  have h_ikj : jacobiTerm S i k j l = -jacobiTerm S i j k l :=
    (jacobiTerm_swap_ij S hswap k i j l).trans (congrArg Neg.neg h_kij)
  have h_kji : jacobiTerm S k j i l = -jacobiTerm S i j k l :=
    (jacobiTerm_swap_ij S hswap j k i l).trans (congrArg Neg.neg h_jki)
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · rcases lt_trichotomy j.1 k.1 with hjk | hjk | hkj
    · exact hlt i j k l hij hjk
    · have : j = k := Fin.ext hjk; subst this
      have h0 := jacobiTerm_self_ij S hself hswap j i l
      rw [h_jki] at h0; exact h0
    · rcases lt_trichotomy i.1 k.1 with hik | hik | hki
      · have h0 := hlt i k j l hik hkj
        rw [h_ikj] at h0; exact neg_eq_zero.mp h0
      · have : i = k := Fin.ext hik; subst this
        have h0 := jacobiTerm_self_ij S hself hswap i j l
        rw [h_kij] at h0; exact h0
      · have h0 := hlt k i j l hki hij
        rw [h_kij] at h0; exact h0
  · have : i = j := Fin.ext hij; subst this
    exact jacobiTerm_self_ij S hself hswap i k l
  · rcases lt_trichotomy i.1 k.1 with hik | hik | hki
    · have h0 := hlt j i k l hji hik
      rw [h_jik] at h0; exact neg_eq_zero.mp h0
    · have : i = k := Fin.ext hik; subst this
      have h0 := jacobiTerm_self_ij S hself hswap i j l
      rw [h_kij] at h0; exact h0
    · rcases lt_trichotomy j.1 k.1 with hjk | hjk | hkj
      · have h0 := hlt j k i l hjk hki
        rw [h_jki] at h0; exact h0
      · have : j = k := Fin.ext hjk; subst this
        have h0 := jacobiTerm_self_ij S hself hswap j i l
        rw [h_jki] at h0; exact h0
      · have h0 := hlt k j i l hkj hji
        rw [h_kji] at h0; exact neg_eq_zero.mp h0

private lemma skew_double_sum_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Fin n → Fin n → R)
    (hself : ∀ a c, S a a c = 0) (hswap : ∀ a b c, S b a c = -S a b c)
    (x : Fin n → R) (l : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, x i * x j * S i j l) = 0 := by
  have hsplit : ∀ i j : Fin n,
      x i * x j * S i j l =
        (if i.1 < j.1 then x i * x j * S i j l else 0) +
        (if j.1 < i.1 then x i * x j * S i j l else 0) := by
    intro i j
    rcases lt_trichotomy i.1 j.1 with hij | hij | hji
    · have hnot : ¬ j.1 < i.1 := Nat.not_lt.mpr (Nat.le_of_lt hij)
      simp [hij, hnot]
    · have : i = j := Fin.ext hij; subst this; simp [hself]
    · have hnot : ¬ i.1 < j.1 := Nat.not_lt.mpr (Nat.le_of_lt hji)
      simp [hji, hnot]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, x i * x j * S i j l) =
      (∑ i : Fin n, ∑ j : Fin n, if i.1 < j.1 then x i * x j * S i j l else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j.1 < i.1 then x i * x j * S i j l else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact hsplit i j
  rw [h1]
  have hcomm :
      (∑ i : Fin n, ∑ j : Fin n, if j.1 < i.1 then x i * x j * S i j l else 0) =
      -(∑ i : Fin n, ∑ j : Fin n, if i.1 < j.1 then x i * x j * S i j l else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [hswap j i l]; ring
    · ring
  rw [hcomm, add_neg_cancel]

private lemma basis_sum_jacobi {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Fin n → Fin n → R)
    (hjac : ∀ i j k l : Fin n, jacobiTerm S i j k l = 0)
    (x y z : Fin n → R) (l : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (x i * y j * z k) * jacobiTerm S i j k l) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hjac i j k l, mul_zero]

private lemma sum_swap_1_23 {n : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Fin n → Fin n → Fin n → R) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j k) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, f i j k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

private lemma sum_swap_12_3 {n : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Fin n → Fin n → Fin n → R) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j k) =
      ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, f i j k := by
  rw [sum_swap_1_23, sum_swap_1_23]

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset β) (f : β → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx => simp [Finset.sum_insert hx]

end PrivateHelpers

/-! ### 1. Example 1: Complex 6-dimensional Lie algebra $\mathfrak{g}_{6,23}$ -/

section ExampleG623

/-- Elements of the $6$-dimensional complex Lie algebra $\mathfrak{g}_{6,23}$ represented by
their coordinate vectors in `Fin 6 → ℂ` relative to `(b_0, ..., b_5)` (`b_1..b_6` in source). -/
@[ext]
structure LieG623 where
  /-- Coordinate vector in `Fin 6 → ℂ`. -/
  val : Fin 6 → ℂ

instance : Zero LieG623 where zero := ⟨0⟩
instance : Add LieG623 where add x y := ⟨x.val + y.val⟩
instance : Neg LieG623 where neg x := ⟨-x.val⟩
instance : Sub LieG623 where sub x y := ⟨x.val - y.val⟩
instance : SMul ℕ LieG623 where smul n x := ⟨n • x.val⟩
instance : SMul ℤ LieG623 where smul n x := ⟨n • x.val⟩
instance : SMul ℂ LieG623 where smul c x := ⟨c • x.val⟩

@[simp] theorem LieG623.zero_val : (0 : LieG623).val = 0 := (rfl)
@[simp] theorem LieG623.add_val (x y : LieG623) : (x + y).val = x.val + y.val := (rfl)
@[simp] theorem LieG623.neg_val (x : LieG623) : (-x).val = -x.val := (rfl)
@[simp] theorem LieG623.sub_val (x y : LieG623) : (x - y).val = x.val - y.val := (rfl)
@[simp] theorem LieG623.nsmul_val (n : ℕ) (x : LieG623) : (n • x).val = n • x.val := (rfl)
@[simp] theorem LieG623.zsmul_val (n : ℤ) (x : LieG623) : (n • x).val = n • x.val := (rfl)
@[simp] theorem LieG623.smul_val (c : ℂ) (x : LieG623) : (c • x).val = c • x.val := (rfl)

instance : AddCommGroup LieG623 where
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

instance : Module ℂ LieG623 where
  one_smul x := by ext i; exact one_smul ℂ (x.val i)
  mul_smul c d x := by ext i; exact mul_smul c d (x.val i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c x y := by ext i; exact smul_add c (x.val i) (y.val i)
  add_smul c d x := by ext i; exact add_smul c d (x.val i)
  zero_smul x := by ext i; exact zero_smul ℂ (x.val i)

/-- Coordinate linear equivalence `LieG623 ≃ₗ[ℂ] (Fin 6 → ℂ)`. -/
def g623CoordEquiv : LieG623 ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := LieG623.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard ordered basis `{b_0, ..., b_5}` (`{b_1, ..., b_6}` in `main.tex:328`) of
`LieG623`. -/
noncomputable def lieG623Basis : Module.Basis (Fin 6) ℂ LieG623 :=
  (Pi.basisFun ℂ (Fin 6)).map g623CoordEquiv.symm

/-- `LieG623` has complex dimension `6`. -/
theorem finrank_lieG623 : Module.finrank ℂ LieG623 = 6 := by
  rw [Module.finrank_eq_card_basis lieG623Basis, Fintype.card_fin]

/-- Computable `i`-th standard basis vector of `LieG623`. -/
def g623Vec (i : Fin 6) : LieG623 where
  val k := if k = i then 1 else 0

@[simp]
theorem g623Vec_val (i k : Fin 6) : (g623Vec i).val k = if k = i then 1 else 0 :=
  (rfl)

theorem lieG623Basis_eq_g623Vec (i : Fin 6) : lieG623Basis i = g623Vec i := by
  ext k
  simp [lieG623Basis, g623CoordEquiv, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- Integer upper-triangular structure constants `σ_{i,j}^k` (`0 ≤ i < j < 6`) of
$\mathfrak{g}_{6,23}$ (`main.tex:328`). -/
def g623UpperZ (i j k : ℕ) : ℤ :=
  match i, j, k with
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 0, 3, 5 => 1
  | 1, 3, 4 => 1
  | _, _, _ => 0

/-- Integer skew-symmetric structure constants of $\mathfrak{g}_{6,23}$ on `Fin 6`. -/
def g623StructZ (i j k : Fin 6) : ℤ :=
  if i.1 < j.1 then g623UpperZ i.1 j.1 k.1
  else if j.1 < i.1 then -g623UpperZ j.1 i.1 k.1
  else 0

/-- Complex skew-symmetric structure constants of $\mathfrak{g}_{6,23}$ on `Fin 6`. -/
def g623Struct (i j k : Fin 6) : ℂ :=
  (g623StructZ i j k : ℂ)

private lemma g623StructZ_jacobi :
    ∀ i j k l : Fin 6, jacobiTerm g623StructZ i j k l = 0 := by
  decide

private lemma g623Struct_self (i k : Fin 6) : g623Struct i i k = 0 := by
  simp [g623Struct, g623StructZ]

private lemma g623Struct_swap (i j k : Fin 6) : g623Struct j i k = -g623Struct i j k := by
  unfold g623Struct g623StructZ
  rcases lt_trichotomy i.1 j.1 with hij | heq | hji
  · have hnot : ¬ j.1 < i.1 := Nat.not_lt.mpr (Nat.le_of_lt hij)
    simp [hij, hnot]
  · simp [heq]
  · have hnot : ¬ i.1 < j.1 := Nat.not_lt.mpr (Nat.le_of_lt hji)
    simp [hji, hnot]

private lemma g623Struct_jacobi (i j k l : Fin 6) : jacobiTerm g623Struct i j k l = 0 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (g623StructZ_jacobi i j k l)
  simpa [jacobiTerm, g623Struct] using h

/-- Bilinear Lie bracket on `LieG623`. -/
def g623Bracket (x y : LieG623) : LieG623 where
  val k := ∑ i : Fin 6, ∑ j : Fin 6, x.val i * y.val j * g623Struct i j k

instance : Bracket LieG623 LieG623 where
  bracket := g623Bracket

@[simp]
theorem g623Bracket_val (x y : LieG623) (k : Fin 6) :
    ⁅x, y⁆.val k = ∑ i : Fin 6, ∑ j : Fin 6, x.val i * y.val j * g623Struct i j k :=
  (rfl)

private lemma g623_bracket_skew (u v : LieG623) : ⁅u, v⁆ = -⁅v, u⁆ := by
  ext k
  simp only [g623Bracket_val, LieG623.neg_val, Pi.neg_apply]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [g623Struct_swap j i k]
  ring

private lemma g623_bracket_bracket_val (u v w : LieG623) (l : Fin 6) :
    ⁅⁅u, v⁆, w⁆.val l =
      ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, ∑ m : Fin 6,
        u.val a * v.val b * w.val c * (g623Struct a b m * g623Struct m c l) := by
  simp only [g623Bracket_val, Finset.sum_mul]
  have h1 :
      (∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, ∑ m : Fin 6,
        u.val c * v.val m * g623Struct c m a * w.val b * g623Struct a b l) =
      ∑ c : Fin 6, ∑ a : Fin 6, ∑ b : Fin 6, ∑ m : Fin 6,
        u.val c * v.val m * g623Struct c m a * w.val b * g623Struct a b l :=
    sum_swap_12_3 _
  rw [h1]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sum_swap_12_3]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

instance : LieRing LieG623 where
  add_lie x y z := by
    ext k
    simp only [g623Bracket_val, LieG623.add_val, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  lie_add x y z := by
    ext k
    simp only [g623Bracket_val, LieG623.add_val, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
  lie_self x := by
    ext l
    exact skew_double_sum_eq_zero g623Struct g623Struct_self g623Struct_swap x.val l
  leibniz_lie x y z := by
    have hskew1 : ⁅x, ⁅y, z⁆⁆ = -⁅⁅y, z⁆, x⁆ := g623_bracket_skew x ⁅y, z⁆
    have hskew2 : ⁅y, ⁅x, z⁆⁆ = ⁅⁅z, x⁆, y⁆ := by
      rw [g623_bracket_skew y ⁅x, z⁆, g623_bracket_skew x z]
      ext k
      simp only [g623Bracket_val, LieG623.neg_val, Pi.neg_apply, neg_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    ext l
    have h0 := basis_sum_jacobi g623Struct g623Struct_jacobi x.val y.val z.val l
    simp only [jacobiTerm, mul_add, Finset.mul_sum, Finset.sum_add_distrib] at h0
    have ht1 :
        (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, ∑ m : Fin 6,
          x.val i * y.val j * z.val k * (g623Struct i j m * g623Struct m k l)) =
        ⁅⁅x, y⁆, z⁆.val l :=
      (g623_bracket_bracket_val x y z l).symm
    have ht2 :
        (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, ∑ m : Fin 6,
          x.val i * y.val j * z.val k * (g623Struct j k m * g623Struct m i l)) =
        ⁅⁅y, z⁆, x⁆.val l := by
      rw [sum_swap_1_23, g623_bracket_bracket_val y z x l]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have ht3 :
        (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, ∑ m : Fin 6,
          x.val i * y.val j * z.val k * (g623Struct k i m * g623Struct m j l)) =
        ⁅⁅z, x⁆, y⁆.val l := by
      rw [sum_swap_12_3, g623_bracket_bracket_val z x y l]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [ht1, ht2, ht3] at h0
    rw [hskew1, hskew2]
    simp only [LieG623.add_val, LieG623.neg_val, Pi.add_apply, Pi.neg_apply]
    linear_combination -h0

instance : LieAlgebra ℂ LieG623 where
  lie_smul c x y := by
    ext k
    simp only [g623Bracket_val, LieG623.smul_val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonzero basis bracket `[b_0, b_1] = b_2` (`[b_1, b_2] = b_3` in `main.tex:328`). -/
theorem lie_g623Basis_zero_one : ⁅lieG623Basis 0, lieG623Basis 1⁆ = lieG623Basis 2 := by
  ext k
  rw [lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec]
  fin_cases k <;> simp [g623Bracket_val, Fin.sum_univ_succ, g623Struct, g623StructZ, g623UpperZ]

/-- Nonzero basis bracket `[b_0, b_2] = b_4` (`[b_1, b_3] = b_5` in `main.tex:328`). -/
theorem lie_g623Basis_zero_two : ⁅lieG623Basis 0, lieG623Basis 2⁆ = lieG623Basis 4 := by
  ext k
  rw [lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec]
  fin_cases k <;> simp [g623Bracket_val, Fin.sum_univ_succ, g623Struct, g623StructZ, g623UpperZ]

/-- Nonzero basis bracket `[b_0, b_3] = b_5` (`[b_1, b_4] = b_6` in `main.tex:328`). -/
theorem lie_g623Basis_zero_three : ⁅lieG623Basis 0, lieG623Basis 3⁆ = lieG623Basis 5 := by
  ext k
  rw [lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec]
  fin_cases k <;> simp [g623Bracket_val, Fin.sum_univ_succ, g623Struct, g623StructZ, g623UpperZ]

/-- Nonzero basis bracket `[b_1, b_3] = b_4` (`[b_2, b_4] = b_5` in `main.tex:328`). -/
theorem lie_g623Basis_one_three : ⁅lieG623Basis 1, lieG623Basis 3⁆ = lieG623Basis 4 := by
  ext k
  rw [lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec]
  fin_cases k <;> simp [g623Bracket_val, Fin.sum_univ_succ, g623Struct, g623StructZ, g623UpperZ]

/-- Structure constants of `lieG623Basis` equal `g623Struct`. -/
@[simp]
theorem structureConstants_lieG623Basis (i j k : Fin 6) :
    structureConstants lieG623Basis i j k = g623Struct i j k := by
  have h := congrArg (fun x ↦ lieG623Basis.repr x k) (basis_lie_eq_sum lieG623Basis i j)
  have hrepr : ∀ x : LieG623, lieG623Basis.repr x k = x.val k := fun _ ↦ rfl
  simp only [Module.Basis.repr_self, finsupp_finset_sum_apply, Finsupp.single_apply, map_sum,
    map_smul, Finsupp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hrepr] at h
  rw [← h, lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec]
  simp [g623Bracket_val]

private def g623Delta1Lin : LieG623 →ₗ[ℂ] LieG623 where
  toFun x := ⟨fun k ↦ if k = 2 then -x.val 0 else 0⟩
  map_add' x y := by
    ext k
    simp only [LieG623.add_val, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    simp only [LieG623.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def g623Delta2Lin : LieG623 →ₗ[ℂ] LieG623 where
  toFun x := ⟨fun k ↦ if k = 4 then -x.val 1 else 0⟩
  map_add' x y := by
    ext k
    simp only [LieG623.add_val, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    simp only [LieG623.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- First outer almost-inner derivation $\delta_1$ of $\mathfrak{g}_{6,23}$ (`main.tex:328–332`),
sending `b_0 ↦ -b_2` and vanishing on `b_1..b_5`. -/
def g623Delta1 : LieDerivation ℂ LieG623 LieG623 where
  toLinearMap := g623Delta1Lin
  leibniz' x y := by
    ext k
    fin_cases k <;>
      simp [g623Delta1Lin, g623Bracket_val, Fin.sum_univ_succ, g623Struct, g623StructZ,
        g623UpperZ]; ring

/-- Second outer almost-inner derivation $\delta_2$ of $\mathfrak{g}_{6,23}$ (`main.tex:328, 337`),
sending `b_1 ↦ -b_4` and vanishing on `b_0, b_2..b_5`. -/
def g623Delta2 : LieDerivation ℂ LieG623 LieG623 where
  toLinearMap := g623Delta2Lin
  leibniz' x y := by
    ext k
    fin_cases k <;>
      simp [g623Delta2Lin, g623Bracket_val, Fin.sum_univ_succ, g623Struct, g623StructZ,
        g623UpperZ]

@[simp]
theorem g623Delta1_val (x : LieG623) (k : Fin 6) :
    (g623Delta1 x).val k = if k = 2 then -x.val 0 else 0 :=
  (rfl)

@[simp]
theorem g623Delta2_val (x : LieG623) (k : Fin 6) :
    (g623Delta2 x).val k = if k = 4 then -x.val 1 else 0 :=
  (rfl)

/-- `g623Delta1` maps `lieG623Basis 0` to `-lieG623Basis 2`. -/
theorem g623Delta1_basis_zero : g623Delta1 (lieG623Basis 0) = -lieG623Basis 2 := by
  ext k
  rw [lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec]
  fin_cases k <;> simp

/-- `g623Delta1` vanishes on `lieG623Basis i` for `i ≠ 0`. -/
theorem g623Delta1_basis_of_ne_zero {i : Fin 6} (hi : i ≠ 0) :
    g623Delta1 (lieG623Basis i) = 0 := by
  ext k
  rw [lieG623Basis_eq_g623Vec]
  fin_cases i <;> simp at hi <;> fin_cases k <;> simp

/-- `g623Delta2` maps `lieG623Basis 1` to `-lieG623Basis 4`. -/
theorem g623Delta2_basis_one : g623Delta2 (lieG623Basis 1) = -lieG623Basis 4 := by
  ext k
  rw [lieG623Basis_eq_g623Vec, lieG623Basis_eq_g623Vec]
  fin_cases k <;> simp

/-- `g623Delta2` vanishes on `lieG623Basis i` for `i ≠ 1`. -/
theorem g623Delta2_basis_of_ne_one {i : Fin 6} (hi : i ≠ 1) :
    g623Delta2 (lieG623Basis i) = 0 := by
  ext k
  rw [lieG623Basis_eq_g623Vec]
  fin_cases i <;> simp at hi <;> fin_cases k <;> simp

/-- Only the trivial linear combination of `g623Delta1` and `g623Delta2` is an inner derivation
of `LieG623`. -/
theorem g623Delta_linear_comb_not_inner (a b : ℂ)
    (h : a • g623Delta1 + b • g623Delta2 ∈ LieDerivation.innerIdeal ℂ LieG623) :
    a = 0 ∧ b = 0 := by
  rw [LieDerivation.mem_innerIdeal_iff] at h
  obtain ⟨x, hx⟩ := h
  have heval : ∀ v : LieG623, ⁅x, v⁆ = (a • g623Delta1 + b • g623Delta2) v := by
    intro v
    rw [← LieDerivation.ad_apply_apply ℂ LieG623 x v]
    exact congrFun (congrArg DFunLike.coe hx) v
  have h0_5 := congrFun (congrArg LieG623.val (heval (g623Vec 0))) 5
  have h1_4 := congrFun (congrArg LieG623.val (heval (g623Vec 1))) 4
  have h3_4 := congrFun (congrArg LieG623.val (heval (g623Vec 3))) 4
  have h0_2 := congrFun (congrArg LieG623.val (heval (g623Vec 0))) 2
  simp only [g623Bracket_val, g623Vec_val, LieDerivation.add_apply, LieDerivation.smul_apply,
    LieG623.add_val, LieG623.smul_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g623Delta1_val,
    g623Delta2_val, Fin.sum_univ_succ, g623Struct, g623StructZ, g623UpperZ] at h0_5 h1_4 h3_4 h0_2
  norm_num at h0_5 h1_4 h3_4 h0_2
  exact ⟨by linear_combination -h0_2 + h3_4, by linear_combination -h1_4 + h0_5⟩

/-- The derivation `g623Delta1` is not inner (`main.tex:328`). -/
theorem g623Delta1_not_mem_innerIdeal :
    g623Delta1 ∉ LieDerivation.innerIdeal ℂ LieG623 := by
  intro h
  have h1 : (1 : ℂ) • g623Delta1 + (0 : ℂ) • g623Delta2 ∈ LieDerivation.innerIdeal ℂ LieG623 := by
    simpa using h
  exact one_ne_zero (g623Delta_linear_comb_not_inner 1 0 h1).1

/-- The derivation `g623Delta2` is not inner (`main.tex:328`). -/
theorem g623Delta2_not_mem_innerIdeal :
    g623Delta2 ∉ LieDerivation.innerIdeal ℂ LieG623 := by
  intro h
  have h1 : (0 : ℂ) • g623Delta1 + (1 : ℂ) • g623Delta2 ∈ LieDerivation.innerIdeal ℂ LieG623 := by
    simpa using h
  exact one_ne_zero (g623Delta_linear_comb_not_inner 0 1 h1).2

/-- The outer classes of `g623Delta1` and `g623Delta2` in `OuterDerivation ℂ LieG623` are
linearly independent over `ℂ` (`main.tex:328`). -/
theorem g623Delta_outer_linearIndependent :
    LinearIndependent ℂ
      ![LieDerivation.outerMk ℂ LieG623 g623Delta1,
        LieDerivation.outerMk ℂ LieG623 g623Delta2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hcomb :
      LieDerivation.outerMk ℂ LieG623 (g 0 • g623Delta1 + g 1 • g623Delta2) = 0 := by
    rw [map_add, map_smul, map_smul]
    exact hg
  rw [LieDerivation.outerMk_eq_zero_iff, ← LieDerivation.mem_innerIdeal_iff] at hcomb
  obtain ⟨h0, h1⟩ := g623Delta_linear_comb_not_inner (g 0) (g 1) hcomb
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma lieG623Basis_repr_apply (x : LieG623) (k : Fin 6) :
    lieG623Basis.repr x k = x.val k :=
  (rfl)

private lemma basisVec_lieG623_val (z : Fin 6 → ℂ) (k : Fin 6) :
    (basisVec lieG623Basis z).val k = z k := by
  rw [basisVec_def]
  fin_cases k <;> simp [lieG623Basis_eq_g623Vec, Fin.sum_univ_succ]

private lemma g623Delta1_rank_eq (z : Fin 6 → ℂ) :
    (bracketMatrix lieG623Basis z).rank = (augBracketMatrix lieG623Basis g623Delta1 z).rank := by
  rw [rank_bracketMatrix_eq_augBracketMatrix_iff]
  by_cases hz0 : z 0 = 0
  · refine ⟨0, ?_⟩
    ext k
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, bracketMatrix_apply, derivVec_apply,
        lieG623Basis_repr_apply, basisVec_lieG623_val, Fin.sum_univ_succ, g623Struct,
        g623StructZ, g623UpperZ, hz0]
  · refine ⟨![0, -1, -(z 3 / z 0), 0, 0, 0], ?_⟩
    ext k
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, bracketMatrix_apply, derivVec_apply,
        lieG623Basis_repr_apply, basisVec_lieG623_val, Fin.sum_univ_succ, g623Struct,
        g623StructZ, g623UpperZ]
    field_simp [hz0]
    ring

private lemma g623Delta2_rank_eq (z : Fin 6 → ℂ) :
    (bracketMatrix lieG623Basis z).rank = (augBracketMatrix lieG623Basis g623Delta2 z).rank := by
  rw [rank_bracketMatrix_eq_augBracketMatrix_iff]
  by_cases hz0 : z 0 = 0
  · refine ⟨![0, 0, 0, -1, 0, 0], ?_⟩
    ext k
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, bracketMatrix_apply, derivVec_apply,
        lieG623Basis_repr_apply, basisVec_lieG623_val, Fin.sum_univ_succ, g623Struct,
        g623StructZ, g623UpperZ, hz0]
  · refine ⟨![0, 0, -(z 1 / z 0), 0, 0, 0], ?_⟩
    ext k
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, bracketMatrix_apply, derivVec_apply,
        lieG623Basis_repr_apply, basisVec_lieG623_val, Fin.sum_univ_succ, g623Struct,
        g623StructZ, g623UpperZ]
    field_simp [hz0]

/-- Minor ideal radical inclusion $\mathcal{I}_{\delta_1, r}(z) \subseteq \sqrt{\mathcal{I}_r(z)}$
for all $r \ge 1$ on $\mathfrak{g}_{6,23}$ (`main.tex:333–347`). -/
theorem g623Delta1_augBracketMinorIdeal_le_radical :
    ∀ r ≥ 1,
      augBracketMinorIdeal lieG623Basis g623Delta1 r ≤
        (bracketMinorIdeal lieG623Basis r).radical := by
  intro r _
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro p hp
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro z hz
  rw [mem_zeroLocus_bracketMinorIdeal_iff_rank_lt, g623Delta1_rank_eq,
    ← mem_zeroLocus_augBracketMinorIdeal_iff_rank_lt] at hz
  exact hz p hp

/-- Minor ideal radical inclusion $\mathcal{I}_{\delta_2, r}(z) \subseteq \sqrt{\mathcal{I}_r(z)}$
for all $r \ge 1$ on $\mathfrak{g}_{6,23}$ (`main.tex:333`). -/
theorem g623Delta2_augBracketMinorIdeal_le_radical :
    ∀ r ≥ 1,
      augBracketMinorIdeal lieG623Basis g623Delta2 r ≤
        (bracketMinorIdeal lieG623Basis r).radical := by
  intro r _
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro p hp
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro z hz
  rw [mem_zeroLocus_bracketMinorIdeal_iff_rank_lt, g623Delta2_rank_eq,
    ← mem_zeroLocus_augBracketMinorIdeal_iff_rank_lt] at hz
  exact hz p hp

/-- By the minor-ideal radical criterion, `g623Delta1` is almost-inner (`main.tex:333`). -/
theorem g623Delta1_mem_almostInner :
    g623Delta1 ∈ almostInnerDerivations ℂ LieG623 :=
  mem_almostInner_of_augBracketMinorIdeal_le_radical lieG623Basis
    g623Delta1_augBracketMinorIdeal_le_radical

/-- By the minor-ideal radical criterion, `g623Delta2` is almost-inner (`main.tex:333`). -/
theorem g623Delta2_mem_almostInner :
    g623Delta2 ∈ almostInnerDerivations ℂ LieG623 :=
  mem_almostInner_of_augBracketMinorIdeal_le_radical lieG623Basis
    g623Delta2_augBracketMinorIdeal_le_radical

/-- The cosets of `g623Delta1` and `g623Delta2` in the Tate–Shafarevich algebra
$\Sha(\mathfrak{g}_{6,23}) = \mathrm{AID}(\mathfrak{g}_{6,23}) / \mathrm{Inn}(\mathfrak{g}_{6,23})$
are linearly independent over `ℂ` (`main.tex:333`). -/
theorem g623Delta_tateShafarevich_linearIndependent :
    LinearIndependent ℂ
      ![tateShafarevichMk ℂ LieG623 ⟨g623Delta1, g623Delta1_mem_almostInner⟩,
        tateShafarevichMk ℂ LieG623 ⟨g623Delta2, g623Delta2_mem_almostInner⟩] := by
  let u : Fin 2 → TateShafarevichAlgebra ℂ LieG623 :=
    ![tateShafarevichMk ℂ LieG623 ⟨g623Delta1, g623Delta1_mem_almostInner⟩,
      tateShafarevichMk ℂ LieG623 ⟨g623Delta2, g623Delta2_mem_almostInner⟩]
  have hcomp :
      (tateShafarevichToOuter ℂ LieG623).toLinearMap ∘ u =
        ![LieDerivation.outerMk ℂ LieG623 g623Delta1,
          LieDerivation.outerMk ℂ LieG623 g623Delta2] := by
    ext i
    fin_cases i <;> simp [u]
  refine LinearIndependent.of_comp (tateShafarevichToOuter ℂ LieG623).toLinearMap ?_
  rw [hcomp]
  exact g623Delta_outer_linearIndependent

end ExampleG623

/-! ### 2. Example 2: 5-dimensional Lie algebra over `ℂ` and `ℝ` -/

section ExampleG5

/-- Elements of the $5$-dimensional Lie algebra of `main.tex:352–376` over a field `F`,
represented by coordinate vectors in `Fin 5 → F` relative to `(b_0, ..., b_4)` (`b_1..b_5` in
source). -/
@[ext]
structure LieG5 (F : Type*) [Field F] where
  /-- Coordinate vector in `Fin 5 → F`. -/
  val : Fin 5 → F

section LieG5Algebra

variable {F : Type*} [Field F]

instance : Zero (LieG5 F) where zero := ⟨0⟩
instance : Add (LieG5 F) where add x y := ⟨x.val + y.val⟩
instance : Neg (LieG5 F) where neg x := ⟨-x.val⟩
instance : Sub (LieG5 F) where sub x y := ⟨x.val - y.val⟩
instance : SMul ℕ (LieG5 F) where smul n x := ⟨n • x.val⟩
instance : SMul ℤ (LieG5 F) where smul n x := ⟨n • x.val⟩
instance : SMul F (LieG5 F) where smul c x := ⟨c • x.val⟩

@[simp] theorem LieG5.zero_val : (0 : LieG5 F).val = 0 := (rfl)
@[simp] theorem LieG5.add_val (x y : LieG5 F) : (x + y).val = x.val + y.val := (rfl)
@[simp] theorem LieG5.neg_val (x : LieG5 F) : (-x).val = -x.val := (rfl)
@[simp] theorem LieG5.sub_val (x y : LieG5 F) : (x - y).val = x.val - y.val := (rfl)
@[simp] theorem LieG5.nsmul_val (n : ℕ) (x : LieG5 F) : (n • x).val = n • x.val := (rfl)
@[simp] theorem LieG5.zsmul_val (n : ℤ) (x : LieG5 F) : (n • x).val = n • x.val := (rfl)
@[simp] theorem LieG5.smul_val (c : F) (x : LieG5 F) : (c • x).val = c • x.val := (rfl)

instance : AddCommGroup (LieG5 F) where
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

instance : Module F (LieG5 F) where
  one_smul x := by ext i; exact one_smul F (x.val i)
  mul_smul c d x := by ext i; exact mul_smul c d (x.val i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c x y := by ext i; exact smul_add c (x.val i) (y.val i)
  add_smul c d x := by ext i; exact add_smul c d (x.val i)
  zero_smul x := by ext i; exact zero_smul F (x.val i)

variable (F)

/-- Coordinate linear equivalence `LieG5 F ≃ₗ[F] (Fin 5 → F)`. -/
def g5CoordEquiv : LieG5 F ≃ₗ[F] (Fin 5 → F) where
  toFun := LieG5.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard ordered basis `{b_0, ..., b_4}` (`{b_1, ..., b_5}` in `main.tex:353`) of `LieG5 F`. -/
noncomputable def lieG5Basis : Module.Basis (Fin 5) F (LieG5 F) :=
  (Pi.basisFun F (Fin 5)).map (g5CoordEquiv F).symm

/-- Computable `i`-th standard basis vector of `LieG5 F`. -/
def g5Vec (i : Fin 5) : LieG5 F where
  val k := if k = i then 1 else 0

@[simp]
theorem g5Vec_val (i k : Fin 5) : (g5Vec F i).val k = if k = i then 1 else 0 :=
  (rfl)

theorem lieG5Basis_eq_g5Vec (i : Fin 5) : lieG5Basis F i = g5Vec F i := by
  ext k
  simp [lieG5Basis, g5CoordEquiv, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- Integer upper-triangular structure constants `σ_{i,j}^k` (`0 ≤ i < j < 5`) of `LieG5 F`
(`main.tex:353`). -/
def g5UpperZ (i j k : ℕ) : ℤ :=
  match i, j, k with
  | 0, 3, 0 => 1
  | 0, 4, 1 => -1
  | 1, 3, 1 => 1
  | 1, 4, 0 => 1
  | 3, 4, 2 => 1
  | _, _, _ => 0

/-- Integer skew-symmetric structure constants of `LieG5 F` on `Fin 5`. -/
def g5StructZ (i j k : Fin 5) : ℤ :=
  if i.1 < j.1 then g5UpperZ i.1 j.1 k.1
  else if j.1 < i.1 then -g5UpperZ j.1 i.1 k.1
  else 0

/-- Full skew-symmetric structure constants of `LieG5 F` on `Fin 5`. -/
def g5Struct (i j k : Fin 5) : F :=
  (g5StructZ i j k : F)

variable {F}

private lemma g5StructZ_jacobi :
    ∀ i j k l : Fin 5, jacobiTerm g5StructZ i j k l = 0 := by
  decide

private lemma g5Struct_self (i k : Fin 5) : g5Struct F i i k = 0 := by
  simp [g5Struct, g5StructZ]

private lemma g5Struct_swap (i j k : Fin 5) : g5Struct F j i k = -g5Struct F i j k := by
  unfold g5Struct g5StructZ
  rcases lt_trichotomy i.1 j.1 with hij | heq | hji
  · have hnot : ¬ j.1 < i.1 := Nat.not_lt.mpr (Nat.le_of_lt hij)
    simp [hij, hnot]
  · simp [heq]
  · have hnot : ¬ i.1 < j.1 := Nat.not_lt.mpr (Nat.le_of_lt hji)
    simp [hji, hnot]

private lemma g5Struct_jacobi (i j k l : Fin 5) : jacobiTerm (g5Struct F) i j k l = 0 := by
  have h := congrArg (Int.cast : ℤ → F) (g5StructZ_jacobi i j k l)
  simpa [jacobiTerm, g5Struct] using h

/-- Bilinear Lie bracket on `LieG5 F`. -/
def g5Bracket (x y : LieG5 F) : LieG5 F where
  val k := ∑ i : Fin 5, ∑ j : Fin 5, x.val i * y.val j * g5Struct F i j k

instance : Bracket (LieG5 F) (LieG5 F) where
  bracket := g5Bracket

@[simp]
theorem g5Bracket_val (x y : LieG5 F) (k : Fin 5) :
    ⁅x, y⁆.val k = ∑ i : Fin 5, ∑ j : Fin 5, x.val i * y.val j * g5Struct F i j k :=
  (rfl)

private lemma g5_bracket_skew (u v : LieG5 F) : ⁅u, v⁆ = -⁅v, u⁆ := by
  ext k
  simp only [g5Bracket_val, LieG5.neg_val, Pi.neg_apply]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [g5Struct_swap j i k]
  ring

private lemma g5_bracket_bracket_val (u v w : LieG5 F) (l : Fin 5) :
    ⁅⁅u, v⁆, w⁆.val l =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ m : Fin 5,
        u.val a * v.val b * w.val c * (g5Struct F a b m * g5Struct F m c l) := by
  simp only [g5Bracket_val, Finset.sum_mul]
  have h1 :
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ m : Fin 5,
        u.val c * v.val m * g5Struct F c m a * w.val b * g5Struct F a b l) =
      ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ m : Fin 5,
        u.val c * v.val m * g5Struct F c m a * w.val b * g5Struct F a b l :=
    sum_swap_12_3 _
  rw [h1]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sum_swap_12_3]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

instance : LieRing (LieG5 F) where
  add_lie x y z := by
    ext k
    simp only [g5Bracket_val, LieG5.add_val, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  lie_add x y z := by
    ext k
    simp only [g5Bracket_val, LieG5.add_val, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
  lie_self x := by
    ext l
    exact skew_double_sum_eq_zero (g5Struct F) g5Struct_self g5Struct_swap x.val l
  leibniz_lie x y z := by
    have hskew1 : ⁅x, ⁅y, z⁆⁆ = -⁅⁅y, z⁆, x⁆ := g5_bracket_skew x ⁅y, z⁆
    have hskew2 : ⁅y, ⁅x, z⁆⁆ = ⁅⁅z, x⁆, y⁆ := by
      rw [g5_bracket_skew y ⁅x, z⁆, g5_bracket_skew x z]
      ext k
      simp only [g5Bracket_val, LieG5.neg_val, Pi.neg_apply, neg_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    ext l
    have h0 := basis_sum_jacobi (g5Struct F) g5Struct_jacobi x.val y.val z.val l
    simp only [jacobiTerm, mul_add, Finset.mul_sum, Finset.sum_add_distrib] at h0
    have ht1 :
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ m : Fin 5,
          x.val i * y.val j * z.val k * (g5Struct F i j m * g5Struct F m k l)) =
        ⁅⁅x, y⁆, z⁆.val l :=
      (g5_bracket_bracket_val x y z l).symm
    have ht2 :
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ m : Fin 5,
          x.val i * y.val j * z.val k * (g5Struct F j k m * g5Struct F m i l)) =
        ⁅⁅y, z⁆, x⁆.val l := by
      rw [sum_swap_1_23, g5_bracket_bracket_val y z x l]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have ht3 :
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ m : Fin 5,
          x.val i * y.val j * z.val k * (g5Struct F k i m * g5Struct F m j l)) =
        ⁅⁅z, x⁆, y⁆.val l := by
      rw [sum_swap_12_3, g5_bracket_bracket_val z x y l]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [ht1, ht2, ht3] at h0
    rw [hskew1, hskew2]
    simp only [LieG5.add_val, LieG5.neg_val, Pi.add_apply, Pi.neg_apply]
    linear_combination -h0

instance : LieAlgebra F (LieG5 F) where
  lie_smul c x y := by
    ext k
    simp only [g5Bracket_val, LieG5.smul_val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

variable (F)

/-- Nonzero basis bracket `[b_0, b_3] = b_0` (`[b_1, b_4] = b_1` in `main.tex:353`). -/
theorem lie_g5Basis_zero_three : ⁅lieG5Basis F 0, lieG5Basis F 3⁆ = lieG5Basis F 0 := by
  ext k
  rw [lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec]
  fin_cases k <;> simp [g5Bracket_val, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]

/-- Nonzero basis bracket `[b_0, b_4] = -b_1` (`[b_1, b_5] = -b_2` in `main.tex:353`). -/
theorem lie_g5Basis_zero_four : ⁅lieG5Basis F 0, lieG5Basis F 4⁆ = -lieG5Basis F 1 := by
  ext k
  rw [lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec]
  fin_cases k <;> simp [g5Bracket_val, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]

/-- Nonzero basis bracket `[b_1, b_3] = b_1` (`[b_2, b_4] = b_2` in `main.tex:353`). -/
theorem lie_g5Basis_one_three : ⁅lieG5Basis F 1, lieG5Basis F 3⁆ = lieG5Basis F 1 := by
  ext k
  rw [lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec]
  fin_cases k <;> simp [g5Bracket_val, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]

/-- Nonzero basis bracket `[b_1, b_4] = b_0` (`[b_2, b_5] = b_1` in `main.tex:353`). -/
theorem lie_g5Basis_one_four : ⁅lieG5Basis F 1, lieG5Basis F 4⁆ = lieG5Basis F 0 := by
  ext k
  rw [lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec]
  fin_cases k <;> simp [g5Bracket_val, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]

/-- Nonzero basis bracket `[b_3, b_4] = b_2` (`[b_4, b_5] = b_3` in `main.tex:353`). -/
theorem lie_g5Basis_three_four : ⁅lieG5Basis F 3, lieG5Basis F 4⁆ = lieG5Basis F 2 := by
  ext k
  rw [lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec]
  fin_cases k <;> simp [g5Bracket_val, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]

/-- Structure constants of `lieG5Basis F` equal `g5Struct F`. -/
@[simp]
theorem structureConstants_lieG5Basis (i j k : Fin 5) :
    structureConstants (lieG5Basis F) i j k = g5Struct F i j k := by
  have h := congrArg (fun x ↦ (lieG5Basis F).repr x k) (basis_lie_eq_sum (lieG5Basis F) i j)
  have hrepr : ∀ x : LieG5 F, (lieG5Basis F).repr x k = x.val k := fun _ ↦ rfl
  simp only [Module.Basis.repr_self, finsupp_finset_sum_apply, Finsupp.single_apply, map_sum,
    map_smul, Finsupp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hrepr] at h
  rw [← h, lieG5Basis_eq_g5Vec, lieG5Basis_eq_g5Vec]
  simp [g5Bracket_val]

private def g5Delta1Lin : LieG5 F →ₗ[F] LieG5 F where
  toFun x := ⟨fun k ↦ if k = 0 then -x.val 0 else if k = 1 then -x.val 1 else 0⟩
  map_add' x y := by
    ext k
    simp only [LieG5.add_val, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    simp only [LieG5.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The derivation $\delta_1$ of `LieG5 F` (`main.tex:353, 360`), sending `b_0 ↦ -b_0`,
`b_1 ↦ -b_1`, and vanishing on `b_2, b_3, b_4`. -/
def g5Delta1 : LieDerivation F (LieG5 F) (LieG5 F) where
  toLinearMap := g5Delta1Lin F
  leibniz' x y := by
    ext k
    fin_cases k <;>
      simp [g5Delta1Lin, g5Bracket_val, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ] <;> ring

@[simp]
theorem g5Delta1_val (x : LieG5 F) (k : Fin 5) :
    (g5Delta1 F x).val k = if k = 0 then -x.val 0 else if k = 1 then -x.val 1 else 0 :=
  (rfl)

/-- `g5Delta1 F` sends `lieG5Basis F 0` to `-lieG5Basis F 0`. -/
theorem g5Delta1_basis_zero : g5Delta1 F (lieG5Basis F 0) = -lieG5Basis F 0 := by
  ext k
  rw [lieG5Basis_eq_g5Vec]
  fin_cases k <;> simp

/-- `g5Delta1 F` sends `lieG5Basis F 1` to `-lieG5Basis F 1`. -/
theorem g5Delta1_basis_one : g5Delta1 F (lieG5Basis F 1) = -lieG5Basis F 1 := by
  ext k
  rw [lieG5Basis_eq_g5Vec]
  fin_cases k <;> simp

/-- `g5Delta1 F` vanishes on `lieG5Basis F i` for `i = 2, 3, 4`. -/
theorem g5Delta1_basis_of_two_le {i : Fin 5} (hi : 2 ≤ i.1) :
    g5Delta1 F (lieG5Basis F i) = 0 := by
  ext k
  rw [lieG5Basis_eq_g5Vec]
  fin_cases i <;> simp at hi <;> fin_cases k <;> simp

private lemma polyBracketMatrix_lieG5_entry (k j : Fin 5) :
    polyBracketMatrix (lieG5Basis F) k j =
      ∑ i : Fin 5, MvPolynomial.C (g5Struct F i j k) * MvPolynomial.X i := by
  rw [polyBracketMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [structureConstants_lieG5Basis]

private lemma polyDerivVec_lieG5_delta1 (k : Fin 5) :
    polyDerivVec (lieG5Basis F) (g5Delta1 F) k =
      if k = 0 then -MvPolynomial.X 0 else if k = 1 then -MvPolynomial.X 1 else 0 := by
  rw [polyDerivVec_apply]
  have hentry : ∀ i : Fin 5,
      endMatrix (lieG5Basis F) (g5Delta1 F).toLinearMap i k =
        if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then -1 else 0 := by
    intro i
    have h := congrArg (fun x ↦ (lieG5Basis F).repr x k)
      (apply_basis_eq_sum (lieG5Basis F) (g5Delta1 F).toLinearMap i)
    have hrepr : ∀ x : LieG5 F, (lieG5Basis F).repr x k = x.val k := fun _ ↦ rfl
    simp only [Module.Basis.repr_self, finsupp_finset_sum_apply, Finsupp.single_apply, map_sum,
      map_smul, Finsupp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hrepr] at h
    rw [← h, lieG5Basis_eq_g5Vec]
    change (g5Delta1 F (g5Vec F i)).val k = _
    rw [g5Delta1_val, g5Vec_val]
    fin_cases i <;> fin_cases k <;> simp
  simp only [hentry, Fin.sum_univ_succ, Fin.isValue]
  fin_cases k <;> simp

/-- Over any field `F`, the `3 × 3` minor of `polyAugBracketMatrix (lieG5Basis F) (g5Delta1 F)` on
rows `{0, 1, 2}` and columns `{Sum.inl 3, Sum.inl 4, Sum.inr ()}` equals
`(X 0 ^ 2 + X 1 ^ 2) * X 4` (`(z_1^2 + z_2^2) z_5` in `main.tex:371`). -/
theorem g5_augMinor_det :
    let row : Fin 3 ↪ Fin 5 := ⟨![0, 1, 2], by decide⟩
    let col : Fin 3 ↪ Fin 5 ⊕ Unit := ⟨![Sum.inl 3, Sum.inl 4, Sum.inr ()], by decide⟩
    ((polyAugBracketMatrix (lieG5Basis F) (g5Delta1 F)).submatrix row col).det =
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) * MvPolynomial.X 4 := by
  intro row col
  set M := (polyAugBracketMatrix (lieG5Basis F) (g5Delta1 F)).submatrix row col
  have hrow0 : row 0 = 0 := rfl
  have hrow1 : row 1 = 1 := rfl
  have hrow2 : row 2 = 2 := rfl
  have hcol2 : col 2 = Sum.inr () := rfl
  have h00 : M 0 0 = MvPolynomial.X 0 := by
    simp [M, row, col, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
  have h01 : M 0 1 = MvPolynomial.X 1 := by
    simp [M, row, col, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
  have h02 : M 0 2 = -MvPolynomial.X 0 := by
    simp only [M, Matrix.submatrix_apply, hrow0, hcol2, polyAugBracketMatrix_apply_inr,
      polyDerivVec_lieG5_delta1, ↓reduceIte]
  have h10 : M 1 0 = MvPolynomial.X 1 := by
    simp [M, row, col, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
  have h11 : M 1 1 = -MvPolynomial.X 0 := by
    simp [M, row, col, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
  have h12 : M 1 2 = -MvPolynomial.X 1 := by
    simp only [M, Matrix.submatrix_apply, hrow1, hcol2, polyAugBracketMatrix_apply_inr,
      polyDerivVec_lieG5_delta1, one_ne_zero, ↓reduceIte]
  have h20 : M 2 0 = -MvPolynomial.X 4 := by
    simp [M, row, col, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
  have h21 : M 2 1 = MvPolynomial.X 3 := by
    simp [M, row, col, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
  have h22 : M 2 2 = 0 := by
    simp only [M, Matrix.submatrix_apply, hrow2, hcol2, polyAugBracketMatrix_apply_inr,
      polyDerivVec_lieG5_delta1, Fin.reduceEq, ↓reduceIte]
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

end LieG5Algebra

/-- Complex Rabinowitsch witness $\tilde{z} = (1, 1, 0, -i, 1)$ (`main.tex:372, 375`). -/
def g5WitnessC : Fin 5 → ℂ :=
  ![1, 1, 0, -Complex.I, 1]

private lemma bracketMatrix_g5WitnessC_row_decomp (k : Fin 5) :
    ∃ a b : ℂ, ∀ j : Fin 5,
      bracketMatrix (lieG5Basis ℂ) g5WitnessC k j =
        a * bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 j +
        b * bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 j := by
  fin_cases k
  · refine ⟨Complex.I, -1 + Complex.I, fun j ↦ ?_⟩
    fin_cases j
    · have h : bracketMatrix (lieG5Basis ℂ) g5WitnessC 0 0 =
          Complex.I * bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 0 +
          (-1 + Complex.I) * bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 0 := by
        simp [bracketMatrix_apply, g5WitnessC, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
      exact h
    · have h : bracketMatrix (lieG5Basis ℂ) g5WitnessC 0 1 = -1 ∧
          bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 1 = Complex.I ∧
          bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 1 = 0 := by
        simp [bracketMatrix_apply, g5WitnessC, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
      rcases h with ⟨h0, h1, h2⟩
      change bracketMatrix (lieG5Basis ℂ) g5WitnessC 0 1 =
        Complex.I * bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 1 +
        (-1 + Complex.I) * bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 1
      rw [h0, h1, h2]
      ring_nf
      simp [Complex.I_sq]
    · have h : bracketMatrix (lieG5Basis ℂ) g5WitnessC 0 2 =
          Complex.I * bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 2 +
          (-1 + Complex.I) * bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 2 := by
        simp [bracketMatrix_apply, g5WitnessC, g5Struct, g5StructZ, g5UpperZ]
      exact h
    · have h : bracketMatrix (lieG5Basis ℂ) g5WitnessC 0 3 = 1 ∧
          bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 3 = 1 ∧
          bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 3 = -1 := by
        simp [bracketMatrix_apply, g5WitnessC, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
      rcases h with ⟨h0, h1, h2⟩
      change bracketMatrix (lieG5Basis ℂ) g5WitnessC 0 3 =
        Complex.I * bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 3 +
        (-1 + Complex.I) * bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 3
      rw [h0, h1, h2]
      ring
    · have h : bracketMatrix (lieG5Basis ℂ) g5WitnessC 0 4 = 1 ∧
          bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 4 = -1 ∧
          bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 4 = -Complex.I := by
        simp [bracketMatrix_apply, g5WitnessC, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
      rcases h with ⟨h0, h1, h2⟩
      change bracketMatrix (lieG5Basis ℂ) g5WitnessC 0 4 =
        Complex.I * bracketMatrix (lieG5Basis ℂ) g5WitnessC 1 4 +
        (-1 + Complex.I) * bracketMatrix (lieG5Basis ℂ) g5WitnessC 2 4
      rw [h0, h1, h2]
      ring_nf
      simp [Complex.I_sq]
  · exact ⟨1, 0, fun j ↦ by simp⟩
  · exact ⟨0, 1, fun j ↦ by simp⟩
  · refine ⟨0, 0, fun j ↦ ?_⟩
    fin_cases j <;>
      simp [bracketMatrix_apply, g5WitnessC, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]
  · refine ⟨0, 0, fun j ↦ ?_⟩
    fin_cases j <;>
      simp [bracketMatrix_apply, g5WitnessC, Fin.sum_univ_succ, g5Struct, g5StructZ, g5UpperZ]

/-- The witness $\tilde{z} = (1, 1, 0, -i, 1)$ lies in the zero locus of
`bracketMinorIdeal (lieG5Basis ℂ) 3` (`main.tex:372–375`). -/
theorem g5WitnessC_mem_zeroLocus :
    g5WitnessC ∈ MvPolynomial.zeroLocus ℂ (bracketMinorIdeal (lieG5Basis ℂ) 3) := by
  rw [mem_zeroLocus_bracketMinorIdeal_iff_rank_lt, ← Nat.le_iff_lt_add_one,
    Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro row col
  obtain ⟨a0, b0, h0⟩ := bracketMatrix_g5WitnessC_row_decomp (row 0)
  obtain ⟨a1, b1, h1⟩ := bracketMatrix_g5WitnessC_row_decomp (row 1)
  obtain ⟨a2, b2, h2⟩ := bracketMatrix_g5WitnessC_row_decomp (row 2)
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.isValue, h0, h1, h2]
  ring

/-- Over `ℂ`, the derivation `g5Delta1 ℂ` is not almost-inner (`main.tex:375`). -/
theorem g5Delta1_complex_not_mem_almostInner :
    g5Delta1 ℂ ∉ almostInnerDerivations ℂ (LieG5 ℂ) := by
  rw [mem_almostInnerDerivations_iff_rank_eq (lieG5Basis ℂ)]
  intro hrk
  have hlt : (bracketMatrix (lieG5Basis ℂ) g5WitnessC).rank < 3 :=
    (mem_zeroLocus_bracketMinorIdeal_iff_rank_lt (lieG5Basis ℂ) 3 g5WitnessC).mp
      g5WitnessC_mem_zeroLocus
  let row : Fin 3 ↪ Fin 5 := ⟨![0, 1, 2], by decide⟩
  let col : Fin 3 ↪ Fin 5 ⊕ Unit := ⟨![Sum.inl 3, Sum.inl 4, Sum.inr ()], by decide⟩
  have hdet_ne :
      ((augBracketMatrix (lieG5Basis ℂ) (g5Delta1 ℂ) g5WitnessC).submatrix row col).det ≠ 0 := by
    rw [← eval_augBracketMinor_det, g5_augMinor_det ℂ]
    simp only [map_mul, map_add, map_pow, MvPolynomial.eval_X, g5WitnessC, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_four]
    norm_num
  have hge : 3 ≤ (augBracketMatrix (lieG5Basis ℂ) (g5Delta1 ℂ) g5WitnessC).rank :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero).mpr ⟨row, col, hdet_ne⟩
  have hsame := hrk g5WitnessC
  omega

/-- Over `ℂ`, there exists a minor polynomial $w \in \mathcal{I}_{\delta_1, 3}(z)$ such that
$w \notin \sqrt{\mathcal{I}_3(z)}$ (`main.tex:367–368, 375`). -/
theorem exists_g5_minor_witness :
    ∃ r ≥ 1, ∃ w ∈ augBracketMinorIdeal (lieG5Basis ℂ) (g5Delta1 ℂ) r,
      w ∉ (bracketMinorIdeal (lieG5Basis ℂ) r).radical :=
  exists_mem_augBracketMinorIdeal_not_mem_radical_of_not_mem_almostInner
    (lieG5Basis ℂ) g5Delta1_complex_not_mem_almostInner

/-- At $z = b_{\tilde{z}}$ over `ℂ`, the pointwise-inner subspace $D_{b_{\tilde{z}}}$ is a proper
subspace of $\mathrm{Der}(\mathfrak{g})$ (`main.tex:375`). -/
theorem g5_complex_pointwiseInner_strict_lt :
    pointwiseInnerSubspace (⊤ : Submodule ℂ (LieDerivation ℂ (LieG5 ℂ) (LieG5 ℂ)))
      (basisVec (lieG5Basis ℂ) g5WitnessC) < ⊤ := by
  have hnotmem : (⟨g5Delta1 ℂ, Submodule.mem_top⟩ :
      (⊤ : Submodule ℂ (LieDerivation ℂ (LieG5 ℂ) (LieG5 ℂ)))) ∉
      pointwiseInnerSubspace ⊤ (basisVec (lieG5Basis ℂ) g5WitnessC) := by
    rw [mem_pointwiseInnerSubspace_iff]
    rintro ⟨x, hx⟩
    have hlt : (bracketMatrix (lieG5Basis ℂ) g5WitnessC).rank < 3 :=
      (mem_zeroLocus_bracketMinorIdeal_iff_rank_lt (lieG5Basis ℂ) 3 g5WitnessC).mp
        g5WitnessC_mem_zeroLocus
    have hsol : ∃ v : Fin 5 → ℂ,
        (bracketMatrix (lieG5Basis ℂ) g5WitnessC).mulVec v =
          derivVec (lieG5Basis ℂ) (g5Delta1 ℂ) g5WitnessC := by
      refine ⟨(lieG5Basis ℂ).repr x, ?_⟩
      rw [← deriv_basisVec_eq_bracket_iff_mulVec_eq, basisVec_repr]
      exact hx
    have hrk := (rank_bracketMatrix_eq_augBracketMatrix_iff (lieG5Basis ℂ) (g5Delta1 ℂ)
      g5WitnessC).mpr hsol
    let row : Fin 3 ↪ Fin 5 := ⟨![0, 1, 2], by decide⟩
    let col : Fin 3 ↪ Fin 5 ⊕ Unit := ⟨![Sum.inl 3, Sum.inl 4, Sum.inr ()], by decide⟩
    have hdet_ne :
        ((augBracketMatrix (lieG5Basis ℂ) (g5Delta1 ℂ) g5WitnessC).submatrix row col).det ≠ 0 := by
      rw [← eval_augBracketMinor_det, g5_augMinor_det ℂ]
      simp only [map_mul, map_add, map_pow, MvPolynomial.eval_X, g5WitnessC, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_four]
      norm_num
    have hge : 3 ≤ (augBracketMatrix (lieG5Basis ℂ) (g5Delta1 ℂ) g5WitnessC).rank :=
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero).mpr ⟨row, col, hdet_ne⟩
    omega
  refine lt_of_le_of_ne le_top fun htop ↦ hnotmem ?_
  rw [htop]
  exact Submodule.mem_top

/-- Real obstruction over `ℝ` (`main.tex:375–376`): for the `3 × 3` augmented minor polynomial
$w = (z_1^2 + z_2^2) z_5$, no real point
$z \in \mathcal{V}(\mathcal{I}_3(z)) \subseteq \mathbb{R}^5$ and $y \in \mathbb{R}$ can satisfy
$w(z) y = 1$. -/
theorem g5_no_real_rabinowitsch_witness :
    let w : MvPolynomial (Fin 5) ℝ :=
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) * MvPolynomial.X 4
    ∀ (z : Fin 5 → ℝ) (y : ℝ),
      z ∈ MvPolynomial.zeroLocus ℝ (bracketMinorIdeal (lieG5Basis ℝ) 3) →
        MvPolynomial.eval z w * y ≠ 1 := by
  intro w z y hz hwy
  rw [mem_zeroLocus_bracketMinorIdeal_iff_rank_lt, ← Nat.le_iff_lt_add_one,
    Matrix.rank_le_iff_forall_det_submatrix_eq_zero] at hz
  let row : Fin 3 ↪ Fin 5 := ⟨![0, 1, 2], by decide⟩
  let col : Fin 3 ↪ Fin 5 := ⟨![0, 1, 3], by decide⟩
  have hdet0 := hz row col
  have hdet_eq :
      ((bracketMatrix (lieG5Basis ℝ) z).submatrix row col).det =
        -(z 3 ^ 2 + z 4 ^ 2) * z 4 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, row, col, Function.Embedding.coeFn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, bracketMatrix_apply,
      structureConstants_lieG5Basis, Fin.sum_univ_succ, Fin.isValue, g5Struct, g5StructZ,
      g5UpperZ]
    norm_num
    ring
  rw [hdet_eq] at hdet0
  simp only [w, map_mul, map_add, map_pow, MvPolynomial.eval_X] at hwy
  have hz4_ne : z 4 ≠ 0 := by
    intro hz4
    rw [hz4] at hwy
    norm_num at hwy
  have hsum_sq : z 3 ^ 2 + z 4 ^ 2 = 0 := by
    rcases mul_eq_zero.mp hdet0 with hneg | hz4
    · linarith
    · exact absurd hz4 hz4_ne
  have hz4_zero : z 4 = 0 := by
    nlinarith [sq_nonneg (z 3), sq_nonneg (z 4)]
  exact hz4_ne hz4_zero

end ExampleG5

end Papers.arxiv_2403_05905
