module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Complex Mirror Heisenberg–Virasoro Algebra

Constructs the complex mirror Heisenberg–Virasoro Lie algebra `\mathfrak{D}` (`MHV`) with basis
`\{d_m, h_{n + 1/2}, \mathbf{c}, \mathbf{l} \mid m, n \in \mathbb{Z}\}`, verifies its `LieRing`
and `LieAlgebra ℂ` instances, and establishes its `\mathbb{Z}`-grading `mhvGrading`.

## Main declarations

- `Papers.arxiv_2405_07014.MHVBasis`, `Papers.arxiv_2405_07014.MHV`,
  `Papers.arxiv_2405_07014.MHV.d`, `Papers.arxiv_2405_07014.MHV.h`,
  `Papers.arxiv_2405_07014.MHV.c`, `Papers.arxiv_2405_07014.MHV.l`: carrier and basis elements
  of `\mathfrak{D}`.
- `Papers.arxiv_2405_07014.mhvGrading`, `Papers.arxiv_2405_07014.lie_mem_mhvGrading`: the
  `\mathbb{Z}`-grading on `\mathfrak{D}`.

## Source correspondence

`arXiv:2405.07014` (`main.tex`):

- Introduction (lines 128–137): `MHVBasis`, `MHV`, `MHV.d`, `MHV.h`, `MHV.c`, `MHV.l`, Lie bracket
  table on `\mathfrak{D}`.
- Section 2 (lines 366–372): `mhvGrading`, `lie_mem_mhvGrading`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07014

/-- Basis indices for the complex mirror Heisenberg–Virasoro algebra `\mathfrak{D}`:
`d m` represents `d_m`, `h n` represents `h_{n + 1/2}`, and `c, l` represent the central
generators `\mathbf{c}, \mathbf{l}`. -/
inductive MHVBasis : Type
  | d : ℤ → MHVBasis
  | h : ℤ → MHVBasis
  | c : MHVBasis
  | l : MHVBasis
  deriving DecidableEq

/-- The complex mirror Heisenberg–Virasoro Lie algebra `\mathfrak{D}`. -/
@[ext]
structure MHV where
  /-- Coordinate representation in the basis `MHVBasis`. -/
  toFinsupp : MHVBasis →₀ ℂ

namespace MHV

instance : Zero MHV := ⟨⟨0⟩⟩
instance : Inhabited MHV := ⟨0⟩
instance : Add MHV := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
instance : Neg MHV := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
instance : Sub MHV := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
instance : SMul ℕ MHV := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
instance : SMul ℤ MHV := ⟨fun z x ↦ ⟨z • x.toFinsupp⟩⟩
instance : SMul ℂ MHV := ⟨fun a x ↦ ⟨a • x.toFinsupp⟩⟩

@[simp] theorem zero_toFinsupp : (0 : MHV).toFinsupp = 0 := rfl
@[simp] theorem add_toFinsupp (x y : MHV) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] theorem neg_toFinsupp (x : MHV) : (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] theorem sub_toFinsupp (x y : MHV) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] theorem nsmul_toFinsupp (n : ℕ) (x : MHV) : (n • x).toFinsupp = n • x.toFinsupp := rfl
@[simp] theorem zsmul_toFinsupp (z : ℤ) (x : MHV) : (z • x).toFinsupp = z • x.toFinsupp := rfl
@[simp] theorem smul_toFinsupp (a : ℂ) (x : MHV) : (a • x).toFinsupp = a • x.toFinsupp := rfl

instance : AddCommGroup MHV where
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

instance : Module ℂ MHV where
  one_smul x := by ext; simp
  mul_smul a b x := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a x y := by ext; simp
  add_smul a b x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

/-- Basis element `d_m` of `\mathfrak{D}`. -/
def d (m : ℤ) : MHV := ⟨Finsupp.single (.d m) 1⟩

/-- Basis element `h_{n + 1/2}` of `\mathfrak{D}`. -/
def h (n : ℤ) : MHV := ⟨Finsupp.single (.h n) 1⟩

/-- Central basis element `\mathbf{c}` of `\mathfrak{D}`. -/
def c : MHV := ⟨Finsupp.single .c 1⟩

/-- Central basis element `\mathbf{l}` of `\mathfrak{D}`. -/
def l : MHV := ⟨Finsupp.single .l 1⟩

@[simp] theorem d_toFinsupp (m : ℤ) : (d m).toFinsupp = Finsupp.single (.d m) 1 := rfl
@[simp] theorem h_toFinsupp (n : ℤ) : (h n).toFinsupp = Finsupp.single (.h n) 1 := rfl
@[simp] theorem c_toFinsupp : c.toFinsupp = Finsupp.single .c 1 := rfl
@[simp] theorem l_toFinsupp : l.toFinsupp = Finsupp.single .l 1 := rfl

/-- Basis element corresponding to `b : MHVBasis`. -/
def basis : MHVBasis → MHV
  | .d m => d m
  | .h n => h n
  | .c => c
  | .l => l

@[simp] theorem basis_d (m : ℤ) : basis (.d m) = d m := rfl
@[simp] theorem basis_h (n : ℤ) : basis (.h n) = h n := rfl
@[simp] theorem basis_c : basis .c = c := rfl
@[simp] theorem basis_l : basis .l = l := rfl

theorem basis_toFinsupp (b : MHVBasis) : (basis b).toFinsupp = Finsupp.single b 1 := by
  cases b <;> rfl

/-- Finite-support basis decomposition of an element `x : MHV`. -/
theorem eq_sum_basis (x : MHV) : x = x.toFinsupp.sum fun b a ↦ a • basis b := by
  ext i
  have hsum : ∀ s : Finset MHVBasis,
      (∑ b ∈ s, x.toFinsupp b • basis b).toFinsupp i =
        ∑ b ∈ s, (x.toFinsupp b • basis b).toFinsupp i := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_toFinsupp,
        Finsupp.add_apply, ih]
  rw [Finsupp.sum, hsum]
  have hterm : ∀ b : MHVBasis,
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

/-- Virasoro central cocycle coefficient `\frac{m^3 - m}{12}\delta_{m+n,0}`. -/
def virasoroCocycle (m n : ℤ) : ℂ :=
  if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) / 12) else 0

theorem virasoroCocycle_def (m n : ℤ) :
    virasoroCocycle m n = if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) / 12) else 0 :=
  rfl

/-- Heisenberg central cocycle coefficient `(m + 1/2)\delta_{m+n+1,0}`. -/
def heisenbergCocycle (m n : ℤ) : ℂ :=
  if m + n + 1 = 0 then ((m : ℂ) + 1 / 2) else 0

theorem heisenbergCocycle_def (m n : ℤ) :
    heisenbergCocycle m n = if m + n + 1 = 0 then ((m : ℂ) + 1 / 2) else 0 :=
  rfl

/-- Lie bracket of basis elements of `\mathfrak{D}`. -/
def bracketBasis : MHVBasis → MHVBasis → MHV
  | .d m, .d n => ((m - n : ℤ) : ℂ) • d (m + n) + virasoroCocycle m n • c
  | .d m, .h n => -((n : ℂ) + 1 / 2) • h (m + n)
  | .h m, .d n => ((m : ℂ) + 1 / 2) • h (m + n)
  | .h m, .h n => heisenbergCocycle m n • l
  | _, _ => 0

@[simp] theorem bracketBasis_d_d (m n : ℤ) :
    bracketBasis (.d m) (.d n) = ((m - n : ℤ) : ℂ) • d (m + n) + virasoroCocycle m n • c := rfl
@[simp] theorem bracketBasis_d_h (m n : ℤ) :
    bracketBasis (.d m) (.h n) = -((n : ℂ) + 1 / 2) • h (m + n) := rfl
@[simp] theorem bracketBasis_h_d (m n : ℤ) :
    bracketBasis (.h m) (.d n) = ((m : ℂ) + 1 / 2) • h (m + n) := rfl
@[simp] theorem bracketBasis_h_h (m n : ℤ) :
    bracketBasis (.h m) (.h n) = heisenbergCocycle m n • l := rfl
@[simp] theorem bracketBasis_c_left (j : MHVBasis) : bracketBasis .c j = 0 := by cases j <;> rfl
@[simp] theorem bracketBasis_c_right (i : MHVBasis) : bracketBasis i .c = 0 := by cases i <;> rfl
@[simp] theorem bracketBasis_l_left (j : MHVBasis) : bracketBasis .l j = 0 := by cases j <;> rfl
@[simp] theorem bracketBasis_l_right (i : MHVBasis) : bracketBasis i .l = 0 := by cases i <;> rfl

/-- Bilinear Lie bracket on `\mathfrak{D}`. -/
def bracket (x y : MHV) : MHV :=
  x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦ (a * b) • bracketBasis i j

instance : Bracket MHV MHV := ⟨bracket⟩

theorem bracket_def (x y : MHV) :
    ⁅x, y⁆ = x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦ (a * b) • bracketBasis i j :=
  rfl

@[simp]
theorem bracket_basis (i j : MHVBasis) : ⁅basis i, basis j⁆ = bracketBasis i j := by
  rw [bracket_def, basis_toFinsupp, basis_toFinsupp]
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem bracket_d_d (m n : ℤ) :
    ⁅d m, d n⁆ = ((m - n : ℤ) : ℂ) • d (m + n) + virasoroCocycle m n • c :=
  bracket_basis (.d m) (.d n)

@[simp]
theorem bracket_d_h (m n : ℤ) : ⁅d m, h n⁆ = -((n : ℂ) + 1 / 2) • h (m + n) :=
  bracket_basis (.d m) (.h n)

@[simp]
theorem bracket_h_d (m n : ℤ) : ⁅h m, d n⁆ = ((m : ℂ) + 1 / 2) • h (m + n) :=
  bracket_basis (.h m) (.d n)

@[simp]
theorem bracket_h_h (m n : ℤ) : ⁅h m, h n⁆ = heisenbergCocycle m n • l :=
  bracket_basis (.h m) (.h n)

@[simp] theorem bracket_c_left (y : MHV) : ⁅c, y⁆ = 0 := by
  rw [bracket_def]; change (Finsupp.single MHVBasis.c 1).sum _ = 0
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
  apply Finset.sum_eq_zero; intro j _; cases j <;> simp [bracketBasis]

@[simp] theorem bracket_c_right (x : MHV) : ⁅x, c⁆ = 0 := by
  rw [bracket_def]
  apply Finset.sum_eq_zero; intro i _
  change (Finsupp.single MHVBasis.c 1).sum _ = 0
  rw [Finsupp.sum_single_index (by simp)]
  cases i <;> simp [bracketBasis]

@[simp] theorem bracket_l_left (y : MHV) : ⁅l, y⁆ = 0 := by
  rw [bracket_def]; change (Finsupp.single MHVBasis.l 1).sum _ = 0
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
  apply Finset.sum_eq_zero; intro j _; cases j <;> simp [bracketBasis]

@[simp] theorem bracket_l_right (x : MHV) : ⁅x, l⁆ = 0 := by
  rw [bracket_def]
  apply Finset.sum_eq_zero; intro i _
  change (Finsupp.single MHVBasis.l 1).sum _ = 0
  rw [Finsupp.sum_single_index (by simp)]
  cases i <;> simp [bracketBasis]

theorem bracket_add_left (x y z : MHV) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [bracket_def, add_toFinsupp]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp [Finsupp.sum]) (fun i a b ↦ by
    simp only [add_mul, add_smul, Finsupp.sum_add])]

theorem bracket_add_right (x y z : MHV) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [bracket_def, add_toFinsupp]
  have h1 : ∀ i a, (y.toFinsupp + z.toFinsupp).sum (fun j b ↦ (a * b) • bracketBasis i j) =
      y.toFinsupp.sum (fun j b ↦ (a * b) • bracketBasis i j) +
      z.toFinsupp.sum (fun j b ↦ (a * b) • bracketBasis i j) := by
    intro i a
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun j b₁ b₂ ↦ by simp [mul_add, add_smul])
  simp only [h1, Finsupp.sum_add]

theorem bracket_smul_left (r : ℂ) (x y : MHV) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  simp only [bracket_def, smul_toFinsupp]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp [Finsupp.sum])]
  simp only [smul_eq_mul, mul_assoc, mul_smul, Finsupp.smul_sum]

theorem bracket_smul_right (r : ℂ) (x y : MHV) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  simp only [bracket_def, smul_toFinsupp]
  have h1 : ∀ i a, (r • y.toFinsupp).sum (fun j b ↦ (a * b) • bracketBasis i j) =
      r • y.toFinsupp.sum (fun j b ↦ (a * b) • bracketBasis i j) := by
    intro i a
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp only [smul_eq_mul, mul_left_comm a r, mul_smul, Finsupp.smul_sum]
  simp only [h1, Finsupp.smul_sum]

theorem bracket_zero_left (y : MHV) : ⁅(0 : MHV), y⁆ = 0 := by
  simpa using bracket_smul_left 0 0 y

theorem bracket_zero_right (x : MHV) : ⁅x, (0 : MHV)⁆ = 0 := by
  simpa using bracket_smul_right 0 x 0

theorem bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → MHV) (y : MHV) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [bracket_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bracket_add_left, ih]

theorem bracket_sum_right {ι : Type*} (s : Finset ι) (x : MHV) (f : ι → MHV) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [bracket_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bracket_add_right, ih]

private lemma bracketBasis_self (i : MHVBasis) : bracketBasis i i = 0 := by
  cases i with
  | d m =>
    simp only [bracketBasis, virasoroCocycle, sub_self, Int.cast_zero, zero_smul, zero_add]
    split_ifs with h
    · have hm : m = 0 := by omega
      subst hm; simp
    · simp
  | h n =>
    simp only [bracketBasis, heisenbergCocycle]
    split_ifs with h
    · omega
    · simp
  | c => rfl
  | l => rfl

private lemma bracketBasis_skew (i j : MHVBasis) : bracketBasis j i = -bracketBasis i j := by
  cases i <;> cases j
  · rename_i m n
    simp only [bracketBasis, virasoroCocycle]
    rw [add_comm n m]
    split_ifs with h
    · have hn : n = -m := by omega
      subst hn
      simp only [Int.cast_sub, Int.cast_neg, sub_neg_eq_add]
      rw [neg_add, ← neg_smul, ← neg_smul]
      congr 1
      · congr 1
        exact_mod_cast (by ring : (-m - m : ℤ) = -(m + m))
      · congr 1; push_cast; ring
    · simp only [zero_smul, add_zero, Int.cast_sub, ← neg_smul]
      congr 1; ring
  · rename_i m n
    simp only [bracketBasis]
    rw [add_comm n m, neg_smul, neg_neg]
  · simp [bracketBasis]
  · simp [bracketBasis]
  · rename_i m n
    simp only [bracketBasis]
    rw [add_comm n m, neg_smul]
  · rename_i m n
    simp only [bracketBasis, heisenbergCocycle]
    have hiff : n + m + 1 = 0 ↔ m + n + 1 = 0 := by omega
    simp only [hiff]
    split_ifs with h
    · have hn : (n : ℂ) = -(m : ℂ) - 1 := by
        have : n = -m - 1 := by omega
        exact_mod_cast this
      rw [hn, ← neg_smul]
      congr 1; ring
    · simp
  all_goals simp [bracketBasis]

private lemma finset_sum_neg {α : Type*} (s : Finset α) (f : α → MHV) :
    (∑ a ∈ s, -f a) = -(∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, add_comm]

/-- Skew-symmetry `⁅x, y⁆ = -⁅y, x⁆` for `MHV`. -/
theorem bracket_skew_aux (x y : MHV) : ⁅x, y⁆ = -⁅y, x⁆ := by
  conv_lhs => rw [bracket_def]
  conv_rhs => rw [bracket_def]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm, ← finset_sum_neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← finset_sum_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bracketBasis_skew j i, smul_neg, mul_comm]

/-- Alternating property `⁅x, x⁆ = 0` for `MHV`. -/
theorem bracket_self_aux (x : MHV) : ⁅x, x⁆ = 0 := by
  have h2 : (2 : ℂ) • ⁅x, x⁆ = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (bracket_skew_aux x x)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma virasoro_jacobi_coeff (m n k : ℤ) :
    ((n - k : ℤ) : ℂ) * virasoroCocycle m (n + k) +
      ((k - m : ℤ) : ℂ) * virasoroCocycle n (k + m) +
      ((m - n : ℤ) : ℂ) * virasoroCocycle k (m + n) = 0 := by
  simp only [virasoroCocycle]
  have h1 : m + (n + k) = 0 ↔ m + n + k = 0 := by omega
  have h2 : n + (k + m) = 0 ↔ m + n + k = 0 := by omega
  have h3 : k + (m + n) = 0 ↔ m + n + k = 0 := by omega
  simp only [h1, h2, h3]
  split_ifs with h
  · have hk : (k : ℂ) = -(m : ℂ) - (n : ℂ) := by
      have : k = -m - n := by omega
      exact_mod_cast this
    push_cast
    rw [hk]
    ring
  · ring

attribute [local simp] bracket_zero_left bracket_zero_right in
private lemma bracketBasis_jacobi (i j k : MHVBasis) :
    ⁅basis i, ⁅basis j, basis k⁆⁆ =
      ⁅⁅basis i, basis j⁆, basis k⁆ + ⁅basis j, ⁅basis i, basis k⁆⁆ := by
  cases i with
  | c => simp [basis]
  | l => simp [basis]
  | d m =>
    cases j with
    | c => simp [basis]
    | l => simp [basis]
    | d n =>
      cases k with
      | c => simp [basis]
      | l => simp [basis]
      | d p =>
        simp only [basis_d, bracket_d_d, bracket_add_right, bracket_smul_right, bracket_c_right,
          smul_zero, add_zero, bracket_add_left, bracket_smul_left, bracket_c_left]
        have hmn : m + (n + p) = m + n + p := by omega
        have hnp : n + (m + p) = m + n + p := by omega
        have hd_coeff :
            ((n - p : ℤ) : ℂ) * ((m - (n + p) : ℤ) : ℂ) =
              ((m - n : ℤ) : ℂ) * ((m + n - p : ℤ) : ℂ) +
                ((m - p : ℤ) : ℂ) * ((n - (m + p) : ℤ) : ℂ) := by
          push_cast; ring
        have hc_coeff :
            ((n - p : ℤ) : ℂ) * virasoroCocycle m (n + p) =
              ((m - n : ℤ) : ℂ) * virasoroCocycle (m + n) p +
                ((m - p : ℤ) : ℂ) * virasoroCocycle n (m + p) := by
          have hcyc := virasoro_jacobi_coeff m n p
          have hskew : virasoroCocycle p (m + n) = -virasoroCocycle (m + n) p := by
            simp only [virasoroCocycle]
            have hiff : p + (m + n) = 0 ↔ m + n + p = 0 := by omega
            simp only [hiff]
            split_ifs with h
            · have hp : (p : ℂ) = -((m + n : ℤ) : ℂ) := by
                have : p = -(m + n) := by omega
                exact_mod_cast this
              push_cast at hp ⊢
              rw [hp]; ring
            · simp
          have hpm : virasoroCocycle n (p + m) = virasoroCocycle n (m + p) := by
            rw [add_comm p m]
          have hsub : ((p - m : ℤ) : ℂ) = -((m - p : ℤ) : ℂ) := by
            push_cast; ring
          rw [hskew, hpm, hsub] at hcyc
          linear_combination hcyc
        calc
          ((n - p : ℤ) : ℂ) •
              (((m - (n + p) : ℤ) : ℂ) • d (m + (n + p)) + virasoroCocycle m (n + p) • c)
            = (((n - p : ℤ) : ℂ) * ((m - (n + p) : ℤ) : ℂ)) • d (m + n + p) +
                (((n - p : ℤ) : ℂ) * virasoroCocycle m (n + p)) • c := by
              rw [hmn, smul_add, smul_smul, smul_smul]
          _ = (((m - n : ℤ) : ℂ) * ((m + n - p : ℤ) : ℂ)) • d (m + n + p) +
                (((m - n : ℤ) : ℂ) * virasoroCocycle (m + n) p) • c +
                ((((m - p : ℤ) : ℂ) * ((n - (m + p) : ℤ) : ℂ)) • d (m + n + p) +
                  (((m - p : ℤ) : ℂ) * virasoroCocycle n (m + p)) • c) := by
              rw [hd_coeff, hc_coeff, add_smul, add_smul]
              abel
          _ = ((m - n : ℤ) : ℂ) •
                (((m + n - p : ℤ) : ℂ) • d ((m + n) + p) + virasoroCocycle (m + n) p • c) +
              ((m - p : ℤ) : ℂ) •
                (((n - (m + p) : ℤ) : ℂ) • d (n + (m + p)) + virasoroCocycle n (m + p) • c) := by
              rw [hnp, add_assoc m n p, smul_add, smul_add, smul_smul, smul_smul,
                smul_smul, smul_smul]
      | h p =>
        simp only [basis_d, basis_h, bracket_d_h, bracket_d_d, bracket_smul_right,
          bracket_add_left, bracket_smul_left, bracket_c_left, smul_zero, add_zero]
        have hmn : m + (n + p) = m + n + p := by omega
        have hnp : n + (m + p) = m + n + p := by omega
        rw [hmn, hnp, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
    | h n =>
      cases k with
      | c => simp [basis]
      | l => simp [basis]
      | d p =>
        simp only [basis_d, basis_h, bracket_h_d, bracket_d_h, bracket_d_d, bracket_smul_right,
          bracket_add_right, bracket_c_right, smul_zero, add_zero, bracket_smul_left]
        have hmn : m + (n + p) = m + n + p := by omega
        have hnp : n + (m + p) = m + n + p := by omega
        rw [hmn, hnp, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      | h p =>
        simp only [basis_d, basis_h, bracket_h_h, bracket_d_h, bracket_smul_right,
          bracket_smul_left, bracket_l_right, smul_zero, heisenbergCocycle]
        have h1 : n + (m + p) + 1 = 0 ↔ m + n + p + 1 = 0 := by omega
        simp only [h1]
        split_ifs with h
        · have hp : (p : ℂ) = -(m : ℂ) - (n : ℂ) - 1 := by
            have : p = -m - n - 1 := by omega
            exact_mod_cast this
          simp only [smul_smul, ← add_smul]
          have hzero : (-((n : ℂ) + 1 / 2) * (((m + n : ℤ) : ℂ) + 1 / 2) +
              -((p : ℂ) + 1 / 2) * ((n : ℂ) + 1 / 2)) = 0 := by
            push_cast; rw [hp]; ring
          rw [hzero, zero_smul]
        · simp
  | h m =>
    cases j with
    | c => simp [basis]
    | l => simp [basis]
    | d n =>
      cases k with
      | c => simp [basis]
      | l => simp [basis]
      | d p =>
        simp only [basis_d, basis_h, bracket_d_d, bracket_h_d, bracket_d_h, bracket_add_right,
          bracket_smul_right, bracket_c_right, smul_zero, add_zero, bracket_smul_left]
        have hmn : m + (n + p) = m + n + p := by omega
        have hnp : n + (m + p) = m + n + p := by omega
        rw [hmn, hnp, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      | h p =>
        simp only [basis_d, basis_h, bracket_d_h, bracket_h_d, bracket_h_h, bracket_smul_right,
          bracket_l_right, bracket_smul_left, smul_zero, add_zero, heisenbergCocycle]
        have h1 : m + (n + p) + 1 = 0 ↔ m + n + p + 1 = 0 := by omega
        simp only [h1]
        split_ifs with h
        · have hp : (p : ℂ) = -(m : ℂ) - (n : ℂ) - 1 := by
            have : p = -m - n - 1 := by omega
            exact_mod_cast this
          simp only [smul_smul]
          congr 1; push_cast; rw [hp]; ring
        · simp
    | h n =>
      cases k with
      | c => simp [basis]
      | l => simp [basis]
      | d p =>
        simp only [basis_d, basis_h, bracket_h_d, bracket_h_h, bracket_smul_right,
          bracket_smul_left, bracket_l_left, smul_zero, zero_add, heisenbergCocycle]
        have h1 : m + (n + p) + 1 = 0 ↔ m + n + p + 1 = 0 := by omega
        have h2 : n + (m + p) + 1 = 0 ↔ m + n + p + 1 = 0 := by omega
        simp only [h1, h2]
        split_ifs with h
        · simp only [smul_smul]
          congr 1; ring
        · simp
      | h p =>
        simp [basis, bracket_smul_left, bracket_smul_right]

/-- Jacobi identity in Leibniz form for `MHV`. -/
theorem bracket_leibniz_aux (x y z : MHV) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have h1 : ∀ (i : MHVBasis) (y z : MHV),
      ⁅basis i, ⁅y, z⁆⁆ = ⁅⁅basis i, y⁆, z⁆ + ⁅y, ⁅basis i, z⁆⁆ := by
    intro i y z
    have h2 : ∀ (j : MHVBasis) (z : MHV),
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

instance : LieRing MHV where
  add_lie := bracket_add_left
  lie_add := bracket_add_right
  lie_self := bracket_self_aux
  leibniz_lie := bracket_leibniz_aux

instance : LieAlgebra ℂ MHV where
  lie_smul := bracket_smul_right

end MHV

/-- The `\mathbb{Z}`-grading `\mathfrak{D} = \bigoplus_{n \in \mathbb{Z}} \mathfrak{D}_n`, where
`\mathfrak{D}_0 = \langle d_0, h_{1/2}, \mathbf{c} \rangle`,
`\mathfrak{D}_{-1} = \langle d_{-1}, h_{-1/2}, \mathbf{l} \rangle`, and
`\mathfrak{D}_n = \langle d_n, h_{n + 1/2} \rangle` for `n \notin \{0, -1\}`. -/
def mhvGrading (n : ℤ) : Submodule ℂ MHV :=
  if n = 0 then Submodule.span ℂ {MHV.d 0, MHV.h 0, MHV.c}
  else if n = -1 then Submodule.span ℂ {MHV.d (-1), MHV.h (-1), MHV.l}
  else Submodule.span ℂ {MHV.d n, MHV.h n}

private lemma mem_mhvGrading_iff (k : ℤ) (z : MHV) :
    z ∈ mhvGrading k ↔
      z ∈ Submodule.span ℂ {u | u = MHV.d k ∨ u = MHV.h k ∨
        (k = 0 ∧ u = MHV.c) ∨ (k = -1 ∧ u = MHV.l)} := by
  have hset : (if k = 0 then ({MHV.d 0, MHV.h 0, MHV.c} : Set MHV)
      else if k = -1 then {MHV.d (-1), MHV.h (-1), MHV.l}
      else {MHV.d k, MHV.h k}) =
      {u | u = MHV.d k ∨ u = MHV.h k ∨ (k = 0 ∧ u = MHV.c) ∨ (k = -1 ∧ u = MHV.l)} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp
    · simp [h0, h1]
  rw [← hset]
  unfold mhvGrading
  split_ifs <;> rfl

/-- `mhvGrading` is a Lie algebra `\mathbb{Z}`-grading on `\mathfrak{D}`. -/
theorem lie_mem_mhvGrading {m n : ℤ} {x y : MHV}
    (hx : x ∈ mhvGrading m) (hy : y ∈ mhvGrading n) :
    ⁅x, y⁆ ∈ mhvGrading (m + n) := by
  have hd_mem : ∀ k : ℤ, MHV.d k ∈ mhvGrading k := fun k ↦
    (mem_mhvGrading_iff k _).2 (Submodule.subset_span (Or.inl rfl))
  have hh_mem : ∀ k : ℤ, MHV.h k ∈ mhvGrading k := fun k ↦
    (mem_mhvGrading_iff k _).2 (Submodule.subset_span (Or.inr (Or.inl rfl)))
  rw [mem_mhvGrading_iff] at hx hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hu with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hv with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp only [MHV.bracket_d_d, MHV.virasoroCocycle]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hd_mem (m + n))) ?_
        split_ifs with hmn
        · rw [hmn]
          refine Submodule.smul_mem _ _ ((mem_mhvGrading_iff 0 _).2 ?_)
          exact Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · simp
      · simp only [MHV.bracket_d_h]; exact Submodule.smul_mem _ _ (hh_mem (m + n))
      · simp
      · simp
      · simp only [MHV.bracket_h_d]; exact Submodule.smul_mem _ _ (hh_mem (m + n))
      · simp only [MHV.bracket_h_h, MHV.heisenbergCocycle]
        split_ifs with hmn
        · have hmn1 : m + n = -1 := by omega
          rw [hmn1]
          refine Submodule.smul_mem _ _ ((mem_mhvGrading_iff (-1) _).2 ?_)
          exact Submodule.subset_span (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · simp
      · simp
      · simp
      all_goals simp
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ _ ha

end Papers.arxiv_2405_07014
