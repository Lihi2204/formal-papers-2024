module

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Algebra.Lie.Quotient
public import Papers.arxiv_2405_07014.Algebra

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Centreless Quotient, `\mathcal{W}(1/2, 0)`, Center, and Perfectness of `MHV`

Constructs the centreless mirror Heisenberg–Virasoro algebra `\widetilde{\mathfrak{D}}`
(`CenterlessMHV`) and `\mathcal{W}(1/2, 0)` (`WOneHalfZero`), establishes the canonical Lie
algebra isomorphism `centerlessMHVEquivWOneHalfZero : CenterlessMHV ≃ₗ⁅ℂ⁆ WOneHalfZero`, computes
the center `LieAlgebra.center ℂ MHV = \langle \mathbf{c}, \mathbf{l} \rangle`, constructs the
quotient isomorphism `(MHV ⧸ LieAlgebra.center ℂ MHV) ≃ₗ⁅ℂ⁆ CenterlessMHV`, and proves that both
`\mathfrak{D}` and `\widetilde{\mathfrak{D}}` are perfect.

## Main declarations

- `Papers.arxiv_2405_07014.CenterlessMHVBasis`, `Papers.arxiv_2405_07014.CenterlessMHV`,
  `Papers.arxiv_2405_07014.CenterlessMHV.d`, `Papers.arxiv_2405_07014.CenterlessMHV.h`:
  `\widetilde{\mathfrak{D}}` and its Lie algebra structure.
- `Papers.arxiv_2405_07014.WOneHalfZeroBasis`, `Papers.arxiv_2405_07014.WOneHalfZero`,
  `Papers.arxiv_2405_07014.centerlessMHVEquivWOneHalfZero`: `\mathcal{W}(1/2, 0)` and the
  isomorphism `\widetilde{\mathfrak{D}} \cong \mathcal{W}(1/2, 0)`.
- `Papers.arxiv_2405_07014.mhvToCenterless`, `Papers.arxiv_2405_07014.center_mhv_eq`,
  `Papers.arxiv_2405_07014.mhvQuotientCenterEquiv`,
  `Papers.arxiv_2405_07014.derivedSeries_mhv_eq_top`,
  `Papers.arxiv_2405_07014.derivedSeries_centerlessMHV_eq_top`: center, quotient, and
  perfectness of `\mathfrak{D}` and `\widetilde{\mathfrak{D}}`.

## Source correspondence

`arXiv:2405.07014` (`main.tex`):

- Section 1.1 (lines 196–209): `CenterlessMHV`, `WOneHalfZero`, `centerlessMHVEquivWOneHalfZero`,
  `center_mhv_eq`, `mhvQuotientCenterEquiv`, `derivedSeries_mhv_eq_top`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07014

/-! ### 1. The Centreless Mirror Heisenberg–Virasoro Algebra `\widetilde{\mathfrak{D}}` -/

/-- Basis indices for the centreless mirror Heisenberg–Virasoro algebra `\widetilde{\mathfrak{D}}`:
`d m` represents `d_m` and `h n` represents `h_{n + 1/2}`. -/
inductive CenterlessMHVBasis : Type
  | d : ℤ → CenterlessMHVBasis
  | h : ℤ → CenterlessMHVBasis
  deriving DecidableEq

/-- The centreless mirror Heisenberg–Virasoro Lie algebra `\widetilde{\mathfrak{D}}`. -/
@[ext]
structure CenterlessMHV where
  /-- Coordinate representation in the basis `CenterlessMHVBasis`. -/
  toFinsupp : CenterlessMHVBasis →₀ ℂ

namespace CenterlessMHV

instance : Zero CenterlessMHV := ⟨⟨0⟩⟩
instance : Inhabited CenterlessMHV := ⟨0⟩
instance : Add CenterlessMHV := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
instance : Neg CenterlessMHV := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
instance : Sub CenterlessMHV := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
instance : SMul ℕ CenterlessMHV := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
instance : SMul ℤ CenterlessMHV := ⟨fun z x ↦ ⟨z • x.toFinsupp⟩⟩
instance : SMul ℂ CenterlessMHV := ⟨fun a x ↦ ⟨a • x.toFinsupp⟩⟩

@[simp] theorem zero_toFinsupp : (0 : CenterlessMHV).toFinsupp = 0 := rfl
@[simp] theorem add_toFinsupp (x y : CenterlessMHV) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] theorem neg_toFinsupp (x : CenterlessMHV) : (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] theorem sub_toFinsupp (x y : CenterlessMHV) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] theorem nsmul_toFinsupp (n : ℕ) (x : CenterlessMHV) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl
@[simp] theorem zsmul_toFinsupp (z : ℤ) (x : CenterlessMHV) :
    (z • x).toFinsupp = z • x.toFinsupp := rfl
@[simp] theorem smul_toFinsupp (a : ℂ) (x : CenterlessMHV) :
    (a • x).toFinsupp = a • x.toFinsupp := rfl

instance : AddCommGroup CenterlessMHV where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  nsmul n x := n • x
  nsmul_zero x := by ext; simp
  nsmul_succ n x := by ext; simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' x := by ext; simp
  zsmul_succ' n x := by ext; simp [add_smul]
  zsmul_neg' n x := by ext; simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]

instance : Module ℂ CenterlessMHV where
  one_smul x := by ext; simp
  mul_smul a b x := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a x y := by ext; simp
  add_smul a b x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

/-- Basis element `d_m` of `\widetilde{\mathfrak{D}}`. -/
def d (m : ℤ) : CenterlessMHV := ⟨Finsupp.single (.d m) 1⟩

/-- Basis element `h_{n + 1/2}` of `\widetilde{\mathfrak{D}}`. -/
def h (n : ℤ) : CenterlessMHV := ⟨Finsupp.single (.h n) 1⟩

/-- Basis element corresponding to `b : CenterlessMHVBasis`. -/
def basis : CenterlessMHVBasis → CenterlessMHV
  | .d m => d m
  | .h n => h n

@[simp] theorem basis_d (m : ℤ) : basis (.d m) = d m := rfl
@[simp] theorem basis_h (n : ℤ) : basis (.h n) = h n := rfl

theorem basis_toFinsupp (b : CenterlessMHVBasis) :
    (basis b).toFinsupp = Finsupp.single b 1 := by
  cases b <;> rfl

/-- Finite-support basis decomposition of an element `x : CenterlessMHV`. -/
theorem eq_sum_basis (x : CenterlessMHV) : x = x.toFinsupp.sum fun b a ↦ a • basis b := by
  ext i
  have hsum : ∀ s : Finset CenterlessMHVBasis,
      (∑ b ∈ s, x.toFinsupp b • basis b).toFinsupp i =
        ∑ b ∈ s, (x.toFinsupp b • basis b).toFinsupp i := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_toFinsupp,
        Finsupp.add_apply, ih]
  rw [Finsupp.sum, hsum]
  have hterm : ∀ b : CenterlessMHVBasis,
      (x.toFinsupp b • basis b).toFinsupp i = if b = i then x.toFinsupp i else 0 := by
    intro b
    rw [smul_toFinsupp, basis_toFinsupp, Finsupp.smul_apply, smul_eq_mul]
    split_ifs with hbi
    · subst hbi; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hbi)]
  simp only [hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · exact not_not.mp hs

/-- Lie bracket of basis elements of `\widetilde{\mathfrak{D}}`. -/
def bracketBasis : CenterlessMHVBasis → CenterlessMHVBasis → CenterlessMHV
  | .d m, .d n => ((m - n : ℤ) : ℂ) • d (m + n)
  | .d m, .h n => -((n : ℂ) + 1 / 2) • h (m + n)
  | .h m, .d n => ((m : ℂ) + 1 / 2) • h (m + n)
  | .h _, .h _ => 0

/-- Bilinear Lie bracket on `\widetilde{\mathfrak{D}}`. -/
def bracket (x y : CenterlessMHV) : CenterlessMHV :=
  x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦ (a * b) • bracketBasis i j

instance : Bracket CenterlessMHV CenterlessMHV := ⟨bracket⟩

theorem bracket_def (x y : CenterlessMHV) :
    ⁅x, y⁆ = x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦ (a * b) • bracketBasis i j :=
  rfl

@[simp]
theorem bracket_basis (i j : CenterlessMHVBasis) : ⁅basis i, basis j⁆ = bracketBasis i j := by
  rw [bracket_def, basis_toFinsupp, basis_toFinsupp]
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem bracket_d_d (m n : ℤ) : ⁅d m, d n⁆ = ((m - n : ℤ) : ℂ) • d (m + n) :=
  bracket_basis (.d m) (.d n)

@[simp]
theorem bracket_d_h (m n : ℤ) : ⁅d m, h n⁆ = -((n : ℂ) + 1 / 2) • h (m + n) :=
  bracket_basis (.d m) (.h n)

@[simp]
theorem bracket_h_d (m n : ℤ) : ⁅h m, d n⁆ = ((m : ℂ) + 1 / 2) • h (m + n) :=
  bracket_basis (.h m) (.d n)

@[simp]
theorem bracket_h_h (m n : ℤ) : ⁅h m, h n⁆ = 0 :=
  bracket_basis (.h m) (.h n)

theorem bracket_add_left (x y z : CenterlessMHV) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [bracket_def, add_toFinsupp]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp [Finsupp.sum]) (fun i a b ↦ by
    simp only [add_mul, add_smul, Finsupp.sum_add])]

theorem bracket_add_right (x y z : CenterlessMHV) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [bracket_def, add_toFinsupp]
  have h1 : ∀ i a, (y.toFinsupp + z.toFinsupp).sum (fun j b ↦ (a * b) • bracketBasis i j) =
      y.toFinsupp.sum (fun j b ↦ (a * b) • bracketBasis i j) +
      z.toFinsupp.sum (fun j b ↦ (a * b) • bracketBasis i j) := by
    intro i a
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun j b₁ b₂ ↦ by simp [mul_add, add_smul])
  simp only [h1, Finsupp.sum_add]

theorem bracket_smul_left (r : ℂ) (x y : CenterlessMHV) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  simp only [bracket_def, smul_toFinsupp]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp [Finsupp.sum])]
  simp only [smul_eq_mul, mul_assoc, mul_smul, Finsupp.smul_sum]

theorem bracket_smul_right (r : ℂ) (x y : CenterlessMHV) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  simp only [bracket_def, smul_toFinsupp]
  have h1 : ∀ i a, (r • y.toFinsupp).sum (fun j b ↦ (a * b) • bracketBasis i j) =
      r • y.toFinsupp.sum (fun j b ↦ (a * b) • bracketBasis i j) := by
    intro i a
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp only [smul_eq_mul, mul_left_comm a r, mul_smul, Finsupp.smul_sum]
  simp only [h1, Finsupp.smul_sum]

theorem bracket_zero_left (y : CenterlessMHV) : ⁅(0 : CenterlessMHV), y⁆ = 0 := by
  simpa using bracket_smul_left 0 0 y

theorem bracket_zero_right (x : CenterlessMHV) : ⁅x, (0 : CenterlessMHV)⁆ = 0 := by
  simpa using bracket_smul_right 0 x 0

theorem bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → CenterlessMHV)
    (y : CenterlessMHV) : ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [bracket_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bracket_add_left, ih]

theorem bracket_sum_right {ι : Type*} (s : Finset ι) (x : CenterlessMHV)
    (f : ι → CenterlessMHV) : ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [bracket_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bracket_add_right, ih]

private lemma bracketBasis_skew (i j : CenterlessMHVBasis) :
    bracketBasis j i = -bracketBasis i j := by
  cases i <;> cases j
  · rename_i m n
    simp only [bracketBasis, Int.cast_sub, ← neg_smul]
    rw [add_comm n m]
    congr 1; ring
  · rename_i m n
    simp only [bracketBasis, ← neg_smul, neg_neg]
    rw [add_comm n m]
  · rename_i m n
    simp only [bracketBasis, ← neg_smul]
    rw [add_comm n m]
  · simp [bracketBasis]

private lemma finset_sum_neg {α : Type*} (s : Finset α) (f : α → CenterlessMHV) :
    (∑ a ∈ s, -f a) = -(∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, add_comm]

/-- Skew-symmetry `⁅x, y⁆ = -⁅y, x⁆` for `CenterlessMHV`. -/
theorem bracket_skew_aux (x y : CenterlessMHV) : ⁅x, y⁆ = -⁅y, x⁆ := by
  conv_lhs => rw [bracket_def]
  conv_rhs => rw [bracket_def]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm, ← finset_sum_neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← finset_sum_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bracketBasis_skew j i, smul_neg, mul_comm]

/-- Alternating property `⁅x, x⁆ = 0` for `CenterlessMHV`. -/
theorem bracket_self_aux (x : CenterlessMHV) : ⁅x, x⁆ = 0 := by
  have h2 : (2 : ℂ) • ⁅x, x⁆ = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (bracket_skew_aux x x)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma bracketBasis_jacobi (i j k : CenterlessMHVBasis) :
    ⁅basis i, ⁅basis j, basis k⁆⁆ =
      ⁅⁅basis i, basis j⁆, basis k⁆ + ⁅basis j, ⁅basis i, basis k⁆⁆ := by
  cases i with
  | d m =>
    cases j with
    | d n =>
      cases k with
      | d p =>
        simp only [basis_d, bracket_d_d, bracket_smul_right, bracket_smul_left]
        have hmn : m + (n + p) = m + n + p := by omega
        have hnp : n + (m + p) = m + n + p := by omega
        rw [hmn, hnp, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      | h p =>
        simp only [basis_d, basis_h, bracket_d_h, bracket_d_d, bracket_smul_right,
          bracket_smul_left]
        have hmn : m + (n + p) = m + n + p := by omega
        have hnp : n + (m + p) = m + n + p := by omega
        rw [hmn, hnp, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
    | h n =>
      cases k with
      | d p =>
        simp only [basis_d, basis_h, bracket_h_d, bracket_d_h, bracket_d_d, bracket_smul_right,
          bracket_smul_left]
        have hmn : m + (n + p) = m + n + p := by omega
        have hnp : n + (m + p) = m + n + p := by omega
        rw [hmn, hnp, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      | h p => simp [basis, bracket_smul_left, bracket_smul_right, bracket_zero_right]
  | h m =>
    cases j with
    | d n =>
      cases k with
      | d p =>
        simp only [basis_d, basis_h, bracket_d_d, bracket_h_d, bracket_d_h, bracket_smul_right,
          bracket_smul_left]
        have hmn : m + (n + p) = m + n + p := by omega
        have hnp : n + (m + p) = m + n + p := by omega
        rw [hmn, hnp, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      | h p => simp [basis, bracket_smul_left, bracket_smul_right, bracket_zero_right]
    | h n =>
      cases k with
      | d p => simp [basis, bracket_smul_right, bracket_zero_left]
      | h p => simp [basis, bracket_zero_left, bracket_zero_right]

/-- Jacobi identity in Leibniz form for `CenterlessMHV`. -/
theorem bracket_leibniz_aux (x y z : CenterlessMHV) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have h1 : ∀ (i : CenterlessMHVBasis) (y z : CenterlessMHV),
      ⁅basis i, ⁅y, z⁆⁆ = ⁅⁅basis i, y⁆, z⁆ + ⁅y, ⁅basis i, z⁆⁆ := by
    intro i y z
    have h2 : ∀ (j : CenterlessMHVBasis) (z : CenterlessMHV),
        ⁅basis i, ⁅basis j, z⁆⁆ = ⁅⁅basis i, basis j⁆, z⁆ + ⁅basis j, ⁅basis i, z⁆⁆ := by
      intro j z
      conv_lhs => rw [eq_sum_basis z]
      conv_rhs => rw [eq_sum_basis z]
      simp only [Finsupp.sum, bracket_sum_right, bracket_smul_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [bracketBasis_jacobi i j k, smul_add]
    conv_lhs => rw [eq_sum_basis y]
    conv_rhs => rw [eq_sum_basis y]
    simp only [Finsupp.sum, bracket_sum_left, bracket_sum_right, bracket_smul_left,
      bracket_smul_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h2 j z, smul_add]
  conv_lhs => rw [eq_sum_basis x]
  conv_rhs => rw [eq_sum_basis x]
  simp only [Finsupp.sum, bracket_sum_left, bracket_sum_right, bracket_smul_left,
    bracket_smul_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h1 i y z, smul_add]

instance : LieRing CenterlessMHV where
  add_lie := bracket_add_left
  lie_add := bracket_add_right
  lie_self := bracket_self_aux
  leibniz_lie := bracket_leibniz_aux

instance : LieAlgebra ℂ CenterlessMHV where
  lie_smul := bracket_smul_right

end CenterlessMHV

/-! ### 2. The Lie Algebra `\mathcal{W}(1/2, 0)` and Isomorphism `\widetilde{\mathfrak{D}} \cong
`\mathcal{W}(1/2, 0)` -/

/-- Basis indices for the Lie algebra `\mathcal{W}(1/2, 0)`: `d m` represents `d_m` and `h n`
represents `h_n`. -/
inductive WOneHalfZeroBasis : Type
  | d : ℤ → WOneHalfZeroBasis
  | h : ℤ → WOneHalfZeroBasis
  deriving DecidableEq

/-- The complex Lie algebra `\mathcal{W}(1/2, 0)` with `[d_m, d_n] = (m - n) d_{m+n}` and
`[d_m, h_n] = -(n + 1/2) h_{m+n}`. -/
@[ext]
structure WOneHalfZero where
  /-- Coordinate representation in the basis `WOneHalfZeroBasis`. -/
  toFinsupp : WOneHalfZeroBasis →₀ ℂ

namespace WOneHalfZero

instance : Zero WOneHalfZero := ⟨⟨0⟩⟩
instance : Inhabited WOneHalfZero := ⟨0⟩
instance : Add WOneHalfZero := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
instance : Neg WOneHalfZero := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
instance : Sub WOneHalfZero := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
instance : SMul ℕ WOneHalfZero := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
instance : SMul ℤ WOneHalfZero := ⟨fun z x ↦ ⟨z • x.toFinsupp⟩⟩
instance : SMul ℂ WOneHalfZero := ⟨fun a x ↦ ⟨a • x.toFinsupp⟩⟩

@[simp] theorem zero_toFinsupp : (0 : WOneHalfZero).toFinsupp = 0 := rfl
@[simp] theorem add_toFinsupp (x y : WOneHalfZero) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] theorem neg_toFinsupp (x : WOneHalfZero) : (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] theorem sub_toFinsupp (x y : WOneHalfZero) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] theorem nsmul_toFinsupp (n : ℕ) (x : WOneHalfZero) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl
@[simp] theorem zsmul_toFinsupp (z : ℤ) (x : WOneHalfZero) :
    (z • x).toFinsupp = z • x.toFinsupp := rfl
@[simp] theorem smul_toFinsupp (a : ℂ) (x : WOneHalfZero) :
    (a • x).toFinsupp = a • x.toFinsupp := rfl

instance : AddCommGroup WOneHalfZero where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  nsmul n x := n • x
  nsmul_zero x := by ext; simp
  nsmul_succ n x := by ext; simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' x := by ext; simp
  zsmul_succ' n x := by ext; simp [add_smul]
  zsmul_neg' n x := by ext; simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]

instance : Module ℂ WOneHalfZero where
  one_smul x := by ext; simp
  mul_smul a b x := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a x y := by ext; simp
  add_smul a b x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

/-- Basis element `d_m` of `\mathcal{W}(1/2, 0)`. -/
def d (m : ℤ) : WOneHalfZero := ⟨Finsupp.single (.d m) 1⟩

/-- Basis element `h_n` of `\mathcal{W}(1/2, 0)`. -/
def h (n : ℤ) : WOneHalfZero := ⟨Finsupp.single (.h n) 1⟩

/-- Index bijection between `CenterlessMHVBasis` and `WOneHalfZeroBasis`. -/
def basisEquiv : CenterlessMHVBasis ≃ WOneHalfZeroBasis where
  toFun | .d m => .d m | .h n => .h n
  invFun | .d m => .d m | .h n => .h n
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- Underlying `ℂ`-linear equivalence between `\widetilde{\mathfrak{D}}` and `\mathcal{W}(1/2, 0)`
sending `d_m ↦ d_m` and `h_{n + 1/2} ↦ h_n`. -/
def centerlessLinearEquiv : CenterlessMHV ≃ₗ[ℂ] WOneHalfZero where
  toFun x := ⟨x.toFinsupp.mapDomain basisEquiv⟩
  invFun y := ⟨y.toFinsupp.mapDomain basisEquiv.symm⟩
  left_inv x := by ext b; simp [Finsupp.mapDomain_equiv_apply]
  right_inv y := by ext b; simp [Finsupp.mapDomain_equiv_apply]
  map_add' x y := by ext b; simp [Finsupp.mapDomain_add]
  map_smul' r x := by ext b; simp [Finsupp.mapDomain_smul]

/-- Lie bracket on `\mathcal{W}(1/2, 0)` transported from `\widetilde{\mathfrak{D}}`. -/
def bracket (x y : WOneHalfZero) : WOneHalfZero :=
  centerlessLinearEquiv ⁅centerlessLinearEquiv.symm x, centerlessLinearEquiv.symm y⁆

instance : Bracket WOneHalfZero WOneHalfZero := ⟨bracket⟩

theorem bracket_def (x y : WOneHalfZero) :
    ⁅x, y⁆ = centerlessLinearEquiv ⁅centerlessLinearEquiv.symm x, centerlessLinearEquiv.symm y⁆ :=
  rfl

instance : LieRing WOneHalfZero where
  add_lie x y z := by
    simp only [bracket_def, map_add, add_lie]
  lie_add x y z := by
    simp only [bracket_def, map_add, lie_add]
  lie_self x := by
    simp only [bracket_def, lie_self, map_zero]
  leibniz_lie x y z := by
    repeat rw [bracket_def]
    simp only [LinearEquiv.symm_apply_apply]
    rw [leibniz_lie, map_add]

instance : LieAlgebra ℂ WOneHalfZero where
  lie_smul r x y := by
    rw [bracket_def, bracket_def, map_smul, lie_smul, map_smul]

@[simp]
theorem centerlessLinearEquiv_d (m : ℤ) :
    centerlessLinearEquiv (CenterlessMHV.d m) = d m := by
  ext b; cases b <;> simp [centerlessLinearEquiv, CenterlessMHV.d, d, basisEquiv,
    Finsupp.mapDomain_single]

@[simp]
theorem centerlessLinearEquiv_h (n : ℤ) :
    centerlessLinearEquiv (CenterlessMHV.h n) = h n := by
  ext b; cases b <;> simp [centerlessLinearEquiv, CenterlessMHV.h, h, basisEquiv,
    Finsupp.mapDomain_single]

@[simp]
theorem bracket_d_d (m n : ℤ) : ⁅d m, d n⁆ = ((m - n : ℤ) : ℂ) • d (m + n) := by
  simp only [bracket_def, ← centerlessLinearEquiv_d, LinearEquiv.symm_apply_apply,
    CenterlessMHV.bracket_d_d, map_smul]

@[simp]
theorem bracket_d_h (m n : ℤ) : ⁅d m, h n⁆ = -((n : ℂ) + 1 / 2) • h (m + n) := by
  simp only [bracket_def, ← centerlessLinearEquiv_d, ← centerlessLinearEquiv_h,
    LinearEquiv.symm_apply_apply, CenterlessMHV.bracket_d_h, map_smul]

@[simp]
theorem bracket_h_d (m n : ℤ) : ⁅h m, d n⁆ = ((m : ℂ) + 1 / 2) • h (m + n) := by
  simp only [bracket_def, ← centerlessLinearEquiv_h, ← centerlessLinearEquiv_d,
    LinearEquiv.symm_apply_apply, CenterlessMHV.bracket_h_d, map_smul]

@[simp]
theorem bracket_h_h (m n : ℤ) : ⁅h m, h n⁆ = 0 := by
  simp only [bracket_def, ← centerlessLinearEquiv_h, LinearEquiv.symm_apply_apply,
    CenterlessMHV.bracket_h_h, map_zero]

end WOneHalfZero

/-- Canonical Lie algebra isomorphism `\widetilde{\mathfrak{D}} \cong \mathcal{W}(1/2, 0)`. -/
def centerlessMHVEquivWOneHalfZero : CenterlessMHV ≃ₗ⁅ℂ⁆ WOneHalfZero :=
  { WOneHalfZero.centerlessLinearEquiv with
    map_lie' := fun {x y} ↦ by
      change WOneHalfZero.centerlessLinearEquiv ⁅x, y⁆ =
        WOneHalfZero.centerlessLinearEquiv
          ⁅WOneHalfZero.centerlessLinearEquiv.symm (WOneHalfZero.centerlessLinearEquiv x),
           WOneHalfZero.centerlessLinearEquiv.symm (WOneHalfZero.centerlessLinearEquiv y)⁆
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] }

/-! ### 3. Center, Quotient, and Perfectness of `MHV` and `CenterlessMHV` -/

/-- Basis projection from `MHVBasis` to `CenterlessMHV`. -/
def projBasis : MHVBasis → CenterlessMHV
  | .d m => CenterlessMHV.d m
  | .h n => CenterlessMHV.h n
  | .c => 0
  | .l => 0

/-- Linear projection from `MHV` to `CenterlessMHV`. -/
def projLinear : MHV →ₗ[ℂ] CenterlessMHV :=
  { toFun := fun x ↦ x.toFinsupp.sum fun b a ↦ a • projBasis b
    map_add' := fun x y ↦ by
      simp only [MHV.add_toFinsupp]
      exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)
    map_smul' := fun r x ↦ by
      simp only [MHV.smul_toFinsupp, RingHom.id_apply]
      by_cases hr : r = 0
      · subst hr; simp [Finsupp.sum]
      · simp [Finsupp.sum, Finsupp.support_smul_eq hr, Finset.smul_sum, mul_smul] }

private lemma projLinear_basis (b : MHVBasis) : projLinear (MHV.basis b) = projBasis b := by
  change (MHV.basis b).toFinsupp.sum (fun i a ↦ a • projBasis i) = projBasis b
  simp [MHV.basis_toFinsupp, Finsupp.sum_single_index]

/-- Canonical Lie algebra projection `\mathfrak{D} \to \widetilde{\mathfrak{D}}` killing
`\mathbf{c}` and `\mathbf{l}`. -/
def mhvToCenterless : MHV →ₗ⁅ℂ⁆ CenterlessMHV :=
  { projLinear with
    map_lie' := fun {x y} ↦ by
      change projLinear ⁅x, y⁆ = ⁅projLinear x, projLinear y⁆
      have hd : ∀ m : ℤ, projLinear (MHV.d m) = CenterlessMHV.d m :=
        fun m ↦ projLinear_basis (.d m)
      have hh : ∀ n : ℤ, projLinear (MHV.h n) = CenterlessMHV.h n :=
        fun n ↦ projLinear_basis (.h n)
      have hc : projLinear MHV.c = 0 := projLinear_basis .c
      have hl : projLinear MHV.l = 0 := projLinear_basis .l
      have hbasis : ∀ i j : MHVBasis,
          projLinear ⁅MHV.basis i, MHV.basis j⁆ = ⁅projBasis i, projBasis j⁆ := by
        intro i j
        rw [MHV.bracket_basis]
        cases i <;> cases j <;>
          simp [projBasis, hd, hh, hc, hl, map_add, map_smul]
      have h1 : ∀ (i : MHVBasis) (y : MHV),
          projLinear ⁅MHV.basis i, y⁆ = ⁅projLinear (MHV.basis i), projLinear y⁆ := by
        intro i y
        conv_lhs => rw [MHV.eq_sum_basis y]
        conv_rhs => rw [MHV.eq_sum_basis y]
        simp only [Finsupp.sum, map_sum, map_smul, MHV.bracket_sum_right, MHV.bracket_smul_right,
          CenterlessMHV.bracket_sum_right, CenterlessMHV.bracket_smul_right, projLinear_basis,
          hbasis]
      conv_lhs => rw [MHV.eq_sum_basis x]
      conv_rhs => rw [MHV.eq_sum_basis x]
      simp only [Finsupp.sum, map_sum, map_smul, MHV.bracket_sum_left, MHV.bracket_smul_left,
        CenterlessMHV.bracket_sum_left, CenterlessMHV.bracket_smul_left, h1] }

theorem mhvToCenterless_apply (x : MHV) :
    mhvToCenterless x = x.toFinsupp.sum fun b a ↦ a • projBasis b :=
  rfl

@[simp] theorem mhvToCenterless_d (m : ℤ) :
    mhvToCenterless (MHV.d m) = CenterlessMHV.d m := projLinear_basis (.d m)

@[simp] theorem mhvToCenterless_h (n : ℤ) :
    mhvToCenterless (MHV.h n) = CenterlessMHV.h n := projLinear_basis (.h n)

@[simp] theorem mhvToCenterless_c : mhvToCenterless MHV.c = 0 := projLinear_basis .c

@[simp] theorem mhvToCenterless_l : mhvToCenterless MHV.l = 0 := projLinear_basis .l

/-- Basis section from `CenterlessMHVBasis` to `MHV`. -/
def centerlessToMHVBasis : CenterlessMHVBasis → MHV
  | .d m => MHV.d m
  | .h n => MHV.h n

/-- Right-inverse linear section `\widetilde{\mathfrak{D}} \to \mathfrak{D}`. -/
def centerlessToMHVLinear : CenterlessMHV →ₗ[ℂ] MHV :=
  { toFun := fun x ↦ x.toFinsupp.sum fun b a ↦ a • centerlessToMHVBasis b
    map_add' := fun x y ↦ by
      simp only [CenterlessMHV.add_toFinsupp]
      exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)
    map_smul' := fun r x ↦ by
      simp only [CenterlessMHV.smul_toFinsupp, RingHom.id_apply]
      by_cases hr : r = 0
      · subst hr; simp [Finsupp.sum]
      · simp [Finsupp.sum, Finsupp.support_smul_eq hr, Finset.smul_sum, mul_smul] }

theorem centerlessToMHVLinear_apply (x : CenterlessMHV) :
    centerlessToMHVLinear x = x.toFinsupp.sum fun b a ↦ a • centerlessToMHVBasis b :=
  rfl

@[simp]
theorem mhvToCenterless_centerlessToMHVLinear (y : CenterlessMHV) :
    mhvToCenterless (centerlessToMHVLinear y) = y := by
  rw [centerlessToMHVLinear_apply]
  conv_rhs => rw [CenterlessMHV.eq_sum_basis y]
  simp only [Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  cases b <;> simp [centerlessToMHVBasis]

private lemma half_int_ne_zero (n : ℤ) : ((n : ℂ) + 1 / 2) ≠ 0 := by
  intro h
  have h2 : (2 : ℂ) * ((n : ℂ) + 1 / 2) = 0 := by rw [h, mul_zero]
  have h3 : ((2 * n + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination h2
  have h4 : 2 * n + 1 = 0 := Int.cast_eq_zero.mp h3
  omega

private lemma bracket_d_zero_toFinsupp_d (x : MHV) (m : ℤ) :
    ⁅x, MHV.d 0⁆.toFinsupp (.d m) = x.toFinsupp (.d m) * (m : ℂ) := by
  conv_lhs => rw [MHV.eq_sum_basis x]
  simp only [Finsupp.sum, MHV.bracket_sum_left, MHV.bracket_smul_left]
  have hcoord : ∀ s : Finset MHVBasis,
      (∑ i ∈ s, x.toFinsupp i • ⁅MHV.basis i, MHV.d 0⁆).toFinsupp (.d m) =
        ∑ i ∈ s, (x.toFinsupp i • ⁅MHV.basis i, MHV.d 0⁆).toFinsupp (.d m) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, MHV.add_toFinsupp,
        Finsupp.add_apply, ih]
  rw [hcoord]
  have hsub : ∀ i : MHVBasis,
      (x.toFinsupp i • ⁅MHV.basis i, MHV.d 0⁆).toFinsupp (.d m) =
        if i = .d m then x.toFinsupp (.d m) * (m : ℂ) else 0 := by
    intro i
    cases i with
    | d k =>
      simp only [MHV.basis_d, MHV.bracket_d_d, add_zero, sub_zero, MHV.smul_toFinsupp,
        MHV.add_toFinsupp, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        MHV.d_toFinsupp, MHV.c_toFinsupp, MHVBasis.d.injEq]
      rw [MHV.virasoroCocycle_def]
      split_ifs with hkm hk0 hk1
      · subst hk0; simp
      · simp [hk0]
      · subst hk1; simp
      · simp [hk1]
    | h k => simp [Finsupp.single_eq_of_ne]
    | c => simp
    | l => simp
  simp only [hsub, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · simp [not_not.mp hs]

private lemma bracket_d_zero_toFinsupp_h (x : MHV) (n : ℤ) :
    ⁅x, MHV.d 0⁆.toFinsupp (.h n) = x.toFinsupp (.h n) * ((n : ℂ) + 1 / 2) := by
  conv_lhs => rw [MHV.eq_sum_basis x]
  simp only [Finsupp.sum, MHV.bracket_sum_left, MHV.bracket_smul_left]
  have hcoord : ∀ s : Finset MHVBasis,
      (∑ i ∈ s, x.toFinsupp i • ⁅MHV.basis i, MHV.d 0⁆).toFinsupp (.h n) =
        ∑ i ∈ s, (x.toFinsupp i • ⁅MHV.basis i, MHV.d 0⁆).toFinsupp (.h n) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, MHV.add_toFinsupp,
        Finsupp.add_apply, ih]
  rw [hcoord]
  have hsub : ∀ i : MHVBasis,
      (x.toFinsupp i • ⁅MHV.basis i, MHV.d 0⁆).toFinsupp (.h n) =
        if i = .h n then x.toFinsupp (.h n) * ((n : ℂ) + 1 / 2) else 0 := by
    intro i
    cases i with
    | d k =>
      simp only [MHV.basis_d, MHV.bracket_d_d, add_zero, MHV.smul_toFinsupp,
        MHV.add_toFinsupp, Finsupp.add_apply, Finsupp.smul_apply, MHV.d_toFinsupp, MHV.c_toFinsupp]
      simp [Finsupp.single_eq_of_ne]
    | h k =>
      simp only [MHV.basis_h, MHV.bracket_h_d, add_zero, MHV.smul_toFinsupp,
        Finsupp.smul_apply, smul_eq_mul, MHV.h_toFinsupp, MHVBasis.h.injEq]
      split_ifs with hkn
      · subst hkn; simp
      · simp [hkn]
    | c => simp
    | l => simp
  simp only [hsub, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · simp [not_not.mp hs]

private lemma bracket_d_one_toFinsupp_d_one (x : MHV)
    (hd : ∀ m : ℤ, m ≠ 0 → x.toFinsupp (.d m) = 0)
    (hh : ∀ n : ℤ, x.toFinsupp (.h n) = 0) :
    ⁅x, MHV.d 1⁆.toFinsupp (.d 1) = -x.toFinsupp (.d 0) := by
  conv_lhs => rw [MHV.eq_sum_basis x]
  simp only [Finsupp.sum, MHV.bracket_sum_left, MHV.bracket_smul_left]
  have hcoord : ∀ s : Finset MHVBasis,
      (∑ i ∈ s, x.toFinsupp i • ⁅MHV.basis i, MHV.d 1⁆).toFinsupp (.d 1) =
        ∑ i ∈ s, (x.toFinsupp i • ⁅MHV.basis i, MHV.d 1⁆).toFinsupp (.d 1) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, MHV.add_toFinsupp,
        Finsupp.add_apply, ih]
  rw [hcoord]
  have hsub : ∀ i : MHVBasis,
      (x.toFinsupp i • ⁅MHV.basis i, MHV.d 1⁆).toFinsupp (.d 1) =
        if i = .d 0 then -x.toFinsupp (.d 0) else 0 := by
    intro i
    cases i with
    | d k =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [MHV.basis_d, MHV.bracket_d_d, MHV.virasoroCocycle_def]
        simp
      · simp [hd k hk0, hk0]
    | h k => simp [hh k]
    | c => simp
    | l => simp
  simp only [hsub, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · simp [not_not.mp hs]

/-- The center `Z(\mathfrak{D})` is spanned over `ℂ` by `\mathbf{c}` and `\mathbf{l}`. -/
theorem center_mhv_eq :
    (LieAlgebra.center ℂ MHV : Submodule ℂ MHV) = Submodule.span ℂ {MHV.c, MHV.l} := by
  apply le_antisymm
  · intro x hx
    have h0 : ⁅x, MHV.d 0⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℂ MHV MHV x).mp hx (MHV.d 0), neg_zero]
    have h1 : ⁅x, MHV.d 1⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℂ MHV MHV x).mp hx (MHV.d 1), neg_zero]
    have hd : ∀ m : ℤ, m ≠ 0 → x.toFinsupp (.d m) = 0 := by
      intro m hm
      have hc := congrArg (fun z : MHV ↦ z.toFinsupp (.d m)) h0
      rw [bracket_d_zero_toFinsupp_d] at hc
      exact (mul_eq_zero.mp hc).resolve_right (Int.cast_ne_zero.mpr hm)
    have hh : ∀ n : ℤ, x.toFinsupp (.h n) = 0 := by
      intro n
      have hc := congrArg (fun z : MHV ↦ z.toFinsupp (.h n)) h0
      rw [bracket_d_zero_toFinsupp_h] at hc
      exact (mul_eq_zero.mp hc).resolve_right (half_int_ne_zero n)
    have hd0 : x.toFinsupp (.d 0) = 0 := by
      have hc := congrArg (fun z : MHV ↦ z.toFinsupp (.d 1)) h1
      rw [bracket_d_one_toFinsupp_d_one x hd hh] at hc
      exact neg_eq_zero.mp hc
    have hxcl : x = x.toFinsupp .c • MHV.c + x.toFinsupp .l • MHV.l := by
      ext b
      cases b with
      | d m =>
        by_cases hm : m = 0
        · subst hm; simp [hd0, Finsupp.single_eq_of_ne]
        · simp [hd m hm, Finsupp.single_eq_of_ne]
      | h n => simp [hh n, Finsupp.single_eq_of_ne]
      | c => simp [Finsupp.single_eq_of_ne]
      | l => simp [Finsupp.single_eq_of_ne]
    rw [hxcl]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change MHV.c ∈ LieAlgebra.center ℂ MHV
      rw [LieModule.mem_maxTrivSubmodule]
      intro y; exact MHV.bracket_c_right y
    · change MHV.l ∈ LieAlgebra.center ℂ MHV
      rw [LieModule.mem_maxTrivSubmodule]
      intro y; exact MHV.bracket_l_right y

private lemma mhvToCenterless_toFinsupp_d (x : MHV) (m : ℤ) :
    (mhvToCenterless x).toFinsupp (.d m) = x.toFinsupp (.d m) := by
  rw [mhvToCenterless_apply]
  simp only [Finsupp.sum]
  have hcoord : ∀ s : Finset MHVBasis,
      (∑ i ∈ s, x.toFinsupp i • projBasis i).toFinsupp (.d m) =
        ∑ i ∈ s, (x.toFinsupp i • projBasis i).toFinsupp (.d m) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
        CenterlessMHV.add_toFinsupp, Finsupp.add_apply, ih]
  rw [hcoord]
  have hsub : ∀ i : MHVBasis,
      (x.toFinsupp i • projBasis i).toFinsupp (.d m) =
        if i = .d m then x.toFinsupp (.d m) else 0 := by
    intro i
    cases i with
    | d k =>
      simp only [projBasis, CenterlessMHV.d, CenterlessMHV.smul_toFinsupp,
        Finsupp.smul_apply, smul_eq_mul, MHVBasis.d.injEq]
      split_ifs with hkm
      · subst hkm; simp
      · simp [Finsupp.single_eq_of_ne (fun h ↦ hkm (CenterlessMHVBasis.d.inj h).symm)]
    | h k => simp [projBasis, CenterlessMHV.h, Finsupp.single_eq_of_ne]
    | c => simp [projBasis]
    | l => simp [projBasis]
  simp only [hsub, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · exact (not_not.mp hs).symm

private lemma mhvToCenterless_toFinsupp_h (x : MHV) (n : ℤ) :
    (mhvToCenterless x).toFinsupp (.h n) = x.toFinsupp (.h n) := by
  rw [mhvToCenterless_apply]
  simp only [Finsupp.sum]
  have hcoord : ∀ s : Finset MHVBasis,
      (∑ i ∈ s, x.toFinsupp i • projBasis i).toFinsupp (.h n) =
        ∑ i ∈ s, (x.toFinsupp i • projBasis i).toFinsupp (.h n) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
        CenterlessMHV.add_toFinsupp, Finsupp.add_apply, ih]
  rw [hcoord]
  have hsub : ∀ i : MHVBasis,
      (x.toFinsupp i • projBasis i).toFinsupp (.h n) =
        if i = .h n then x.toFinsupp (.h n) else 0 := by
    intro i
    cases i with
    | d k => simp [projBasis, CenterlessMHV.d, Finsupp.single_eq_of_ne]
    | h k =>
      simp only [projBasis, CenterlessMHV.h, CenterlessMHV.smul_toFinsupp,
        Finsupp.smul_apply, smul_eq_mul, MHVBasis.h.injEq]
      split_ifs with hkn
      · subst hkn; simp
      · simp [Finsupp.single_eq_of_ne (fun h ↦ hkn (CenterlessMHVBasis.h.inj h).symm)]
    | c => simp [projBasis]
    | l => simp [projBasis]
  simp only [hsub, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · exact (not_not.mp hs).symm

/-- The kernel of `mhvToCenterless` equals the center `LieAlgebra.center ℂ MHV`. -/
theorem ker_mhvToCenterless_eq_center :
    mhvToCenterless.ker = LieAlgebra.center ℂ MHV := by
  ext x
  rw [LieHom.mem_ker]
  change mhvToCenterless x = 0 ↔ x ∈ (LieAlgebra.center ℂ MHV : Submodule ℂ MHV)
  rw [center_mhv_eq]
  constructor
  · intro hx
    have hd : ∀ m : ℤ, x.toFinsupp (.d m) = 0 := fun m ↦ by
      rw [← mhvToCenterless_toFinsupp_d, hx]; rfl
    have hh : ∀ n : ℤ, x.toFinsupp (.h n) = 0 := fun n ↦ by
      rw [← mhvToCenterless_toFinsupp_h, hx]; rfl
    have hxcl : x = x.toFinsupp .c • MHV.c + x.toFinsupp .l • MHV.l := by
      ext b; cases b <;> simp [hd, hh, Finsupp.single_eq_of_ne]
    rw [hxcl]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hx
    induction hx using Submodule.span_induction with
    | mem w hw =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> simp
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul r u _ hu => simp [hu]

/-- Canonical Lie algebra isomorphism
`\mathfrak{D} / Z(\mathfrak{D}) \cong \widetilde{\mathfrak{D}}`. -/
def mhvQuotientCenterEquiv :
    (MHV ⧸ LieAlgebra.center ℂ MHV) ≃ₗ⁅ℂ⁆ CenterlessMHV :=
  LieEquiv.ofBijective
    (_root_.LieIdeal.liftQ (LieAlgebra.center ℂ MHV) mhvToCenterless
      (by rw [ker_mhvToCenterless_eq_center]))
    ⟨(_root_.LieIdeal.liftQ_injective_iff _ _ _).mpr (by rw [ker_mhvToCenterless_eq_center]),
     (_root_.LieIdeal.liftQ_surjective_iff _ _ _).mpr fun y ↦
       ⟨centerlessToMHVLinear y, mhvToCenterless_centerlessToMHVLinear y⟩⟩

/-- The complex mirror Heisenberg–Virasoro algebra `\mathfrak{D}` is perfect:
`[\mathfrak{D}, \mathfrak{D}] = \mathfrak{D}`. -/
theorem derivedSeries_mhv_eq_top : LieAlgebra.derivedSeries ℂ MHV 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  change x ∈ (LieAlgebra.derivedSeries ℂ MHV 1 : Submodule ℂ MHV)
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  have mem_br : ∀ u v : MHV, ⁅u, v⁆ ∈ Submodule.span ℂ {⁅a, b⁆ | (a : MHV) (b : MHV)} :=
    fun u v ↦ Submodule.subset_span ⟨u, v, rfl⟩
  have hd0 : MHV.d 0 ∈ Submodule.span ℂ {⁅a, b⁆ | (a : MHV) (b : MHV)} := by
    have h1 : ⁅MHV.d 1, MHV.d (-1)⁆ = (2 : ℂ) • MHV.d 0 := by
      rw [MHV.bracket_d_d, MHV.virasoroCocycle_def]; simp
    have h2 : MHV.d 0 = ((1 / 2 : ℂ)) • ⁅MHV.d 1, MHV.d (-1)⁆ := by
      rw [h1, smul_smul]; norm_num
    rw [h2]; exact Submodule.smul_mem _ _ (mem_br _ _)
  have hc : MHV.c ∈ Submodule.span ℂ {⁅a, b⁆ | (a : MHV) (b : MHV)} := by
    have h1 : ⁅MHV.d 2, MHV.d (-2)⁆ = (4 : ℂ) • MHV.d 0 + (1 / 2 : ℂ) • MHV.c := by
      rw [MHV.bracket_d_d, MHV.virasoroCocycle_def]; simp; norm_num
    have h2 : MHV.c = (2 : ℂ) • (⁅MHV.d 2, MHV.d (-2)⁆ - (4 : ℂ) • MHV.d 0) := by
      rw [h1]; ext b; cases b <;> simp
    rw [h2]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (mem_br _ _) (Submodule.smul_mem _ _ hd0))
  have hl : MHV.l ∈ Submodule.span ℂ {⁅a, b⁆ | (a : MHV) (b : MHV)} := by
    have h1 : ⁅MHV.h 0, MHV.h (-1)⁆ = (1 / 2 : ℂ) • MHV.l := by
      rw [MHV.bracket_h_h, MHV.heisenbergCocycle_def]; simp
    have h2 : MHV.l = (2 : ℂ) • ⁅MHV.h 0, MHV.h (-1)⁆ := by
      rw [h1, smul_smul]; norm_num
    rw [h2]; exact Submodule.smul_mem _ _ (mem_br _ _)
  have hd : ∀ m : ℤ, MHV.d m ∈ Submodule.span ℂ {⁅a, b⁆ | (a : MHV) (b : MHV)} := by
    intro m
    by_cases hm : m = -2
    · subst hm
      have h1 : ⁅MHV.d 0, MHV.d (-2)⁆ = (2 : ℂ) • MHV.d (-2) := by
        rw [MHV.bracket_d_d, MHV.virasoroCocycle_def]; simp
      have h2 : MHV.d (-2) = (1 / 2 : ℂ) • ⁅MHV.d 0, MHV.d (-2)⁆ := by
        rw [h1, smul_smul]; norm_num
      rw [h2]; exact Submodule.smul_mem _ _ (mem_br _ _)
    · have hne : ((m + 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have h1 : ⁅MHV.d (m + 1), MHV.d (-1)⁆ =
          ((m + 2 : ℤ) : ℂ) • MHV.d m + MHV.virasoroCocycle (m + 1) (-1) • MHV.c := by
        simp only [MHV.bracket_d_d]
        have hi1 : m + 1 + -1 = m := by omega
        have hi2 : ((m + 1 - -1 : ℤ) : ℂ) = ((m + 2 : ℤ) : ℂ) := by push_cast; ring
        rw [hi1, hi2]
      have h2 : MHV.d m = (((m + 2 : ℤ) : ℂ)⁻¹) •
          (⁅MHV.d (m + 1), MHV.d (-1)⁆ - MHV.virasoroCocycle (m + 1) (-1) • MHV.c) := by
        rw [h1, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (mem_br _ _) (Submodule.smul_mem _ _ hc))
  have hh : ∀ n : ℤ, MHV.h n ∈ Submodule.span ℂ {⁅a, b⁆ | (a : MHV) (b : MHV)} := by
    intro n
    have hne := half_int_ne_zero n
    have h1 : ⁅MHV.d 0, MHV.h n⁆ = -((n : ℂ) + 1 / 2) • MHV.h n := by simp
    have h2 : MHV.h n = (-((n : ℂ) + 1 / 2)⁻¹) • ⁅MHV.d 0, MHV.h n⁆ := by
      rw [h1, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h2]; exact Submodule.smul_mem _ _ (mem_br _ _)
  rw [MHV.eq_sum_basis x]
  refine Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ?_
  cases b with
  | d m => exact hd m
  | h n => exact hh n
  | c => exact hc
  | l => exact hl

/-- The centreless mirror Heisenberg–Virasoro algebra `\widetilde{\mathfrak{D}}` is perfect:
`[\widetilde{\mathfrak{D}}, \widetilde{\mathfrak{D}}] = \widetilde{\mathfrak{D}}`. -/
theorem derivedSeries_centerlessMHV_eq_top :
    LieAlgebra.derivedSeries ℂ CenterlessMHV 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  change x ∈ (LieAlgebra.derivedSeries ℂ CenterlessMHV 1 : Submodule ℂ CenterlessMHV)
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  have mem_br : ∀ u v : CenterlessMHV,
      ⁅u, v⁆ ∈ Submodule.span ℂ {⁅a, b⁆ | (a : CenterlessMHV) (b : CenterlessMHV)} :=
    fun u v ↦ Submodule.subset_span ⟨u, v, rfl⟩
  have hd : ∀ m : ℤ,
      CenterlessMHV.d m ∈ Submodule.span ℂ {⁅a, b⁆ | (a : CenterlessMHV) (b : CenterlessMHV)} := by
    intro m
    by_cases hm : m = -2
    · subst hm
      have h1 : ⁅CenterlessMHV.d 0, CenterlessMHV.d (-2)⁆ = (2 : ℂ) • CenterlessMHV.d (-2) := by
        simp
      have h2 : CenterlessMHV.d (-2) = (1 / 2 : ℂ) • ⁅CenterlessMHV.d 0, CenterlessMHV.d (-2)⁆ := by
        rw [h1, smul_smul]; norm_num
      rw [h2]; exact Submodule.smul_mem _ _ (mem_br _ _)
    · have hne : ((m + 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have h1 : ⁅CenterlessMHV.d (m + 1), CenterlessMHV.d (-1)⁆ =
          ((m + 2 : ℤ) : ℂ) • CenterlessMHV.d m := by
        simp only [CenterlessMHV.bracket_d_d]
        have hi1 : m + 1 + -1 = m := by omega
        have hi2 : ((m + 1 - -1 : ℤ) : ℂ) = ((m + 2 : ℤ) : ℂ) := by push_cast; ring
        rw [hi1, hi2]
      have h2 : CenterlessMHV.d m =
          (((m + 2 : ℤ) : ℂ)⁻¹) • ⁅CenterlessMHV.d (m + 1), CenterlessMHV.d (-1)⁆ := by
        rw [h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [h2]; exact Submodule.smul_mem _ _ (mem_br _ _)
  have hh : ∀ n : ℤ,
      CenterlessMHV.h n ∈ Submodule.span ℂ {⁅a, b⁆ | (a : CenterlessMHV) (b : CenterlessMHV)} := by
    intro n
    have hne := half_int_ne_zero n
    have h1 : ⁅CenterlessMHV.d 0, CenterlessMHV.h n⁆ =
        -((n : ℂ) + 1 / 2) • CenterlessMHV.h n := by simp
    have h2 : CenterlessMHV.h n =
        (-((n : ℂ) + 1 / 2)⁻¹) • ⁅CenterlessMHV.d 0, CenterlessMHV.h n⁆ := by
      rw [h1, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h2]; exact Submodule.smul_mem _ _ (mem_br _ _)
  rw [CenterlessMHV.eq_sum_basis x]
  refine Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ?_
  cases b with
  | d m => exact hd m
  | h n => exact hh n

end Papers.arxiv_2405_07014
