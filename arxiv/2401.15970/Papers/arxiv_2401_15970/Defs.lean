module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshi Xu, Meng Li, Runsheng Wang,
   "HEQuant: Marrying Homomorphic Encryption and Quantization for Communication-Efficient
   Private Inference", arXiv:2401.15970, https://arxiv.org/abs/2401.15970. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# HEQuant: Core Parameters and Convolution Encodings

Core shared structures and polynomial coefficient encodings for `arXiv:2401.15970`
(*HEQuant: Marrying Homomorphic Encryption and Quantization for Communication-Efficient Private
Inference*, Tianshi Xu, Meng Li, Runsheng Wang, 2024).

## Main definitions

- `ConvDims`, `HEParams`, `BitWidths`: convolution tensor dimensions, HE modulus/degree
  parameters, and quantization bit widths (Table 1, `main.tex:228-237`).
- `conv1D`, `conv2D`: 1D and multi-channel 2D valid convolutions over a commutative semiring.
- `encode1DInput`, `encode1DKernel`, `encodeConvInput`, `encodeConvFilter`, `convOutputIndex`:
  Cheetah-style polynomial coefficient encodings for 1D and 2D multi-channel convolutions
  (Section 2.2, `main.tex:330`).
-/

public section

namespace Papers.arxiv_2401_15970

open Polynomial

/-- Dimensions of a 2D multi-channel convolution layer (Table 1, `main.tex:235-237`):
input height `H`, input width `W`, input channels `C`, output kernels `K`, and kernel height/width
`Rh`, `Rw` (taking `Rh = Rw = R` for square kernels). -/
@[ext]
structure ConvDims where
  /-- Input feature-map height `H`. -/
  H : ℕ
  /-- Input feature-map width `W`. -/
  W : ℕ
  /-- Number of input channels `C`. -/
  C : ℕ
  /-- Number of output kernels `K`. -/
  K : ℕ
  /-- Filter kernel height `R_h`. -/
  Rh : ℕ
  /-- Filter kernel width `R_w`. -/
  Rw : ℕ
  deriving DecidableEq, Repr

/-- Positivity and valid kernel-fit condition for a 2D convolution layer. -/
def ConvDims.Valid (d : ConvDims) : Prop :=
  0 < d.H ∧ 0 < d.W ∧ 0 < d.C ∧ 0 < d.K ∧ 0 < d.Rh ∧ 0 < d.Rw ∧ d.Rh ≤ d.H ∧ d.Rw ≤ d.W

/-- Characterization of `ConvDims.Valid`. -/
theorem ConvDims.valid_iff (d : ConvDims) :
    d.Valid ↔
      0 < d.H ∧ 0 < d.W ∧ 0 < d.C ∧ 0 < d.K ∧ 0 < d.Rh ∧ 0 < d.Rw ∧ d.Rh ≤ d.H ∧ d.Rw ≤ d.W :=
  Iff.rfl

/-- Total number of scalar input activations `H * W * C`. -/
def ConvDims.inputSize (d : ConvDims) : ℕ := d.H * d.W * d.C

/-- Semantic product formula for `ConvDims.inputSize`. -/
theorem ConvDims.inputSize_eq_mul (d : ConvDims) : d.inputSize = d.H * d.W * d.C := by rfl

/-- Total number of scalar output activations `H * W * K` (same-padded convention used in the
paper's communication complexity formulas, Tables 2–3, `main.tex:363`, `main.tex:690-697`). -/
def ConvDims.outputSize (d : ConvDims) : ℕ := d.H * d.W * d.K

/-- Semantic product formula for `ConvDims.outputSize`. -/
theorem ConvDims.outputSize_eq_mul (d : ConvDims) : d.outputSize = d.H * d.W * d.K := by rfl

/-- Homomorphic encryption parameters (Table 1, `main.tex:228-231`): polynomial degree `N`,
plaintext modulus `P`, ciphertext modulus `Q`, and their bit widths `p`, `q`. -/
@[ext]
structure HEParams where
  /-- RLWE polynomial degree `N` (e.g. `4096`). -/
  N : ℕ
  /-- Plaintext modulus `P`. -/
  P : ℕ
  /-- Ciphertext modulus `Q`. -/
  Q : ℕ
  /-- Plaintext bit width `p = ⌈log₂ P⌉`. -/
  p : ℕ
  /-- Ciphertext bit width `q = ⌈log₂ Q⌉`. -/
  q : ℕ
  deriving DecidableEq, Repr

/-- Soundness predicate for HE parameters: positive degree and moduli with `1 < P ≤ Q` and
bit-width consistency `p = ⌈log₂ P⌉`, `q = ⌈log₂ Q⌉`. -/
def HEParams.Valid (hp : HEParams) : Prop :=
  0 < hp.N ∧ 1 < hp.P ∧ hp.P ≤ hp.Q ∧
    hp.p = ⌈Real.logb 2 (hp.P : ℝ)⌉₊ ∧ hp.q = ⌈Real.logb 2 (hp.Q : ℝ)⌉₊

/-- Characterization of `HEParams.Valid`. -/
theorem HEParams.valid_iff (hp : HEParams) :
    hp.Valid ↔
      0 < hp.N ∧ 1 < hp.P ∧ hp.P ≤ hp.Q ∧
        hp.p = ⌈Real.logb 2 (hp.P : ℝ)⌉₊ ∧ hp.q = ⌈Real.logb 2 (hp.Q : ℝ)⌉₊ :=
  Iff.rfl

/-- Quantization bit widths for a linear layer (Table 1, `main.tex:233`). -/
@[ext]
structure BitWidths where
  /-- Activation bit width `b_x`. -/
  bx : ℕ
  /-- Weight bit width `b_w`. -/
  bw : ℕ
  /-- Accumulation bit width `b_acc`. -/
  bacc : ℕ
  deriving DecidableEq, Repr

/-! ### Multi-channel 2D Convolution and Polynomial Coefficient Packing -/

/-- 1D valid convolution (correlation) of input `a : Fin L → R` with filter `w : Fin Rk → R`. -/
def conv1D {R : Type*} [Semiring R] {L Rk : ℕ}
    (a : Fin L → R) (w : Fin Rk → R) (j : ℕ) (hj : j + Rk ≤ L) : R :=
  ∑ r : Fin Rk, a ⟨j + r.1, by omega⟩ * w r

/-- Summation expansion of `conv1D`. -/
theorem conv1D_eq_sum {R : Type*} [Semiring R] {L Rk : ℕ}
    (a : Fin L → R) (w : Fin Rk → R) (j : ℕ) (hj : j + Rk ≤ L) :
    conv1D a w j hj = ∑ r : Fin Rk, a ⟨j + r.1, by omega⟩ * w r := by rfl

/-- Multi-channel 2D valid convolution (correlation, stride 1) over a semiring `R`:
`∑ c, ∑ r, ∑ t, x c (h + r) (u + t) * w c r t`. -/
def conv2D {R : Type*} [Semiring R] {C H W Rh Rw : ℕ}
    (x : Fin C → Fin H → Fin W → R) (w : Fin C → Fin Rh → Fin Rw → R)
    (h u : ℕ) (hh : h + Rh ≤ H) (hu : u + Rw ≤ W) : R :=
  ∑ c : Fin C, ∑ r : Fin Rh, ∑ t : Fin Rw,
    x c ⟨h + r.1, by omega⟩ ⟨u + t.1, by omega⟩ * w c r t

/-- Summation expansion of `conv2D`. -/
theorem conv2D_eq_sum {R : Type*} [Semiring R] {C H W Rh Rw : ℕ}
    (x : Fin C → Fin H → Fin W → R) (w : Fin C → Fin Rh → Fin Rw → R)
    (h u : ℕ) (hh : h + Rh ≤ H) (hu : u + Rw ≤ W) :
    conv2D x w h u hh hu =
      ∑ c : Fin C, ∑ r : Fin Rh, ∑ t : Fin Rw,
        x c ⟨h + r.1, by omega⟩ ⟨u + t.1, by omega⟩ * w c r t := by rfl

/-- Specialization of `conv2D` to `1 × 1` kernels: reduces to a channel inner product. -/
theorem conv2D_one_one {R : Type*} [Semiring R] {C H W : ℕ}
    (x : Fin C → Fin H → Fin W → R) (w : Fin C → Fin 1 → Fin 1 → R)
    (h u : ℕ) (hh : h + 1 ≤ H) (hu : u + 1 ≤ W) :
    conv2D x w h u hh hu =
      ∑ c : Fin C, x c ⟨h, by omega⟩ ⟨u, by omega⟩ * w c 0 0 := by
  simp only [conv2D, Fin.sum_univ_one, Fin.val_zero, add_zero]

/-- Polynomial coefficient encoding of a 1D input vector `a : Fin L → R` (`main.tex:330`):
`∑ i, a i * X ^ i`. -/
noncomputable def encode1DInput {R : Type*} [Semiring R] {L : ℕ} (a : Fin L → R) : R[X] :=
  ∑ i : Fin L, monomial i.1 (a i)

/-- Reversed polynomial coefficient encoding of a 1D kernel `w : Fin Rk → R` (`main.tex:330`):
`∑ r, w r * X ^ (Rk - 1 - r)`. -/
noncomputable def encode1DKernel {R : Type*} [Semiring R] {Rk : ℕ} (w : Fin Rk → R) : R[X] :=
  ∑ r : Fin Rk, monomial (Rk - 1 - r.1) (w r)

/-- Cheetah-style polynomial coefficient encoding of a 3D input tensor
`x : Fin C → Fin H → Fin W → R` (`main.tex:330`):
channel `c`, row `h`, column `u` is placed at degree `c * (H * W) + h * W + u`. -/
noncomputable def encodeConvInput {R : Type*} [Semiring R] {C H W : ℕ}
    (x : Fin C → Fin H → Fin W → R) : R[X] :=
  ∑ c : Fin C, ∑ h : Fin H, ∑ u : Fin W,
    monomial (c.1 * (H * W) + h.1 * W + u.1) (x c h u)

/-- Cheetah-style reversed polynomial coefficient encoding of a 3D convolution filter
`w : Fin C → Fin Rh → Fin Rw → R` for input spatial dimensions `(H, W)` (`main.tex:330`):
placed at degree `(C - 1 - c) * (H * W) + (Rh - 1 - r) * W + (Rw - 1 - t)`. -/
noncomputable def encodeConvFilter {R : Type*} [Semiring R] {C Rh Rw : ℕ}
    (H W : ℕ) (w : Fin C → Fin Rh → Fin Rw → R) : R[X] :=
  ∑ c : Fin C, ∑ r : Fin Rh, ∑ t : Fin Rw,
    monomial ((C - 1 - c.1) * (H * W) + (Rh - 1 - r.1) * W + (Rw - 1 - t.1)) (w c r t)

/-- Output coefficient index `(C - 1) * (H * W) + (h + Rh - 1) * W + (u + Rw - 1)` where the
`(h, u)` output of `conv2D` appears in `encodeConvInput x * encodeConvFilter H W w`. -/
def convOutputIndex (C H W Rh Rw h u : ℕ) : ℕ :=
  (C - 1) * (H * W) + (h + Rh - 1) * W + (u + Rw - 1)

/-- Arithmetic identity matching a filter monomial degree and a flattened input index to
`convOutputIndex`. -/
theorem filterDeg_add_flat3D_eq_convOutputIndex {C H W Rh Rw : ℕ}
    (c : Fin C) (r : Fin Rh) (t : Fin Rw) (h u : ℕ) :
    ((C - 1 - c.1) * (H * W) + (Rh - 1 - r.1) * W + (Rw - 1 - t.1)) +
      (c.1 * (H * W) + (h + r.1) * W + (u + t.1)) =
      convOutputIndex C H W Rh Rw h u := by
  have hc : c.1 ≤ C - 1 := by omega
  have hr : r.1 ≤ Rh - 1 := by omega
  have ht : t.1 ≤ Rw - 1 := by omega
  unfold convOutputIndex
  have hC1 : C - 1 - c.1 + c.1 = C - 1 := Nat.sub_add_cancel hc
  have hR1 : Rh - 1 - r.1 + (h + r.1) = h + Rh - 1 := by omega
  have hW1 : Rw - 1 - t.1 + (u + t.1) = u + Rw - 1 := by omega
  calc ((C - 1 - c.1) * (H * W) + (Rh - 1 - r.1) * W + (Rw - 1 - t.1)) +
        (c.1 * (H * W) + (h + r.1) * W + (u + t.1))
      = (C - 1 - c.1 + c.1) * (H * W) + (Rh - 1 - r.1 + (h + r.1)) * W +
          (Rw - 1 - t.1 + (u + t.1)) := by ring
    _ = (C - 1) * (H * W) + (h + Rh - 1) * W + (u + Rw - 1) := by rw [hC1, hR1, hW1]

/-- Lower bound `(C - 1) * (H * W) + (Rh - 1) * W + (Rw - 1) ≤ convOutputIndex C H W Rh Rw h u`. -/
theorem filterMaxDeg_le_convOutputIndex (C H W Rh Rw h u : ℕ) :
    (C - 1) * (H * W) + (Rh - 1) * W + (Rw - 1) ≤ convOutputIndex C H W Rh Rw h u := by
  unfold convOutputIndex
  have h1 : (Rh - 1) * W ≤ (h + Rh - 1) * W := Nat.mul_le_mul_right W (by omega)
  have h2 : Rw - 1 ≤ u + Rw - 1 := by omega
  omega

/-- Strict upper bound on maximum filter degree:
`(C - 1) * (H * W) + (Rh - 1) * W + (Rw - 1) < C * (H * W)`. -/
theorem filterMaxDeg_lt {C H W Rh Rw : ℕ}
    (hC : 0 < C) (hRh : 0 < Rh) (hRw : 0 < Rw) (hRhH : Rh ≤ H) (hRwW : Rw ≤ W) :
    (C - 1) * (H * W) + (Rh - 1) * W + (Rw - 1) < C * (H * W) := by
  have hrow : (Rh - 1) * W + (Rw - 1) < H * W := by
    have h1 : Rw - 1 < W := by omega
    have h2 : Rh - 1 + 1 ≤ H := by omega
    calc (Rh - 1) * W + (Rw - 1)
        < (Rh - 1) * W + W := Nat.add_lt_add_left h1 _
      _ = (Rh - 1 + 1) * W := by ring
      _ ≤ H * W := Nat.mul_le_mul_right W h2
  have hCeq : (C - 1) * (H * W) + H * W = C * (H * W) := by
    calc (C - 1) * (H * W) + H * W = (C - 1 + 1) * (H * W) := by ring
      _ = C * (H * W) := by rw [Nat.sub_add_cancel hC]
  omega

/-! ### Coefficient Extraction and Structural Lemmas -/

/-- The `k`-th coefficient of `encode1DInput a` is `a k` when `k < L` and `0` otherwise. -/
theorem coeff_encode1DInput {R : Type*} [Semiring R] {L : ℕ} (a : Fin L → R) (k : ℕ) :
    (encode1DInput a).coeff k = if h : k < L then a ⟨k, h⟩ else 0 := by
  classical
  simp only [encode1DInput, finsetSum_coeff, coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · exact Finsupp.single_eq_same
    · intro i _ hi
      exact Finsupp.single_eq_of_ne fun h ↦ hi (Fin.ext h.symm)
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro i _
    exact Finsupp.single_eq_of_ne fun h ↦ hk (h ▸ i.2)

/-- The `k`-th coefficient of `encode1DKernel w` is `w (Rk - 1 - k)` when `k < Rk` and `0`
otherwise. -/
theorem coeff_encode1DKernel {R : Type*} [Semiring R] {Rk : ℕ} (w : Fin Rk → R) (k : ℕ) :
    (encode1DKernel w).coeff k = if h : k < Rk then w ⟨Rk - 1 - k, by omega⟩ else 0 := by
  classical
  simp only [encode1DKernel, finsetSum_coeff, coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨Rk - 1 - k, by omega⟩]
    · have heq : Rk - 1 - (Rk - 1 - k) = k := by omega
      rw [heq]
      exact Finsupp.single_eq_same
    · intro r _ hr
      have hne : Rk - 1 - r.1 ≠ k := by
        intro heq
        apply hr
        apply Fin.ext
        have hr2 := r.2
        dsimp only
        omega
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro r _
    have hr2 := r.2
    exact Finsupp.single_eq_of_ne (by omega)

/-- Mixed-radix index uniqueness for 3D tensor flattening `(c, h, u) ↦ c * (H * W) + h * W + u`. -/
theorem flat3D_injective {C H W : ℕ} {c₁ c₂ : Fin C} {h₁ h₂ : Fin H} {u₁ u₂ : Fin W}
    (heq : c₁.1 * (H * W) + h₁.1 * W + u₁.1 = c₂.1 * (H * W) + h₂.1 * W + u₂.1) :
    c₁ = c₂ ∧ h₁ = h₂ ∧ u₁ = u₂ := by
  have hW : 0 < W := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 u₁)
  have hH : 0 < H := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 h₁)
  have hu : u₁.1 = u₂.1 := by
    have hmod1 : (c₁.1 * (H * W) + h₁.1 * W + u₁.1) % W = u₁.1 := by
      have : c₁.1 * (H * W) + h₁.1 * W + u₁.1 = u₁.1 + (c₁.1 * H + h₁.1) * W := by ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u₁.2]
    have hmod2 : (c₂.1 * (H * W) + h₂.1 * W + u₂.1) % W = u₂.1 := by
      have : c₂.1 * (H * W) + h₂.1 * W + u₂.1 = u₂.1 + (c₂.1 * H + h₂.1) * W := by ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u₂.2]
    rw [← hmod1, heq, hmod2]
  have hch : c₁.1 * H + h₁.1 = c₂.1 * H + h₂.1 := by
    have hdiv : (c₁.1 * H + h₁.1) * W = (c₂.1 * H + h₂.1) * W := by
      have h1 : c₁.1 * (H * W) + h₁.1 * W = (c₁.1 * H + h₁.1) * W := by ring
      have h2 : c₂.1 * (H * W) + h₂.1 * W = (c₂.1 * H + h₂.1) * W := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_right hW hdiv
  have hh : h₁.1 = h₂.1 := by
    have h1 : (c₁.1 * H + h₁.1) % H = h₁.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.2]
    have h2 : (c₂.1 * H + h₂.1) % H = h₂.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.2]
    rw [← h1, hch, h2]
  have hc : c₁.1 = c₂.1 := Nat.eq_of_mul_eq_mul_right hH (by omega)
  exact ⟨Fin.ext hc, Fin.ext hh, Fin.ext hu⟩

/-- Upper bound on the flattened 3D index: `c * (H * W) + h * W + u < C * H * W`. -/
theorem flat3D_lt {C H W : ℕ} (c : Fin C) (h : Fin H) (u : Fin W) :
    c.1 * (H * W) + h.1 * W + u.1 < C * (H * W) := by
  have h1 : h.1 * W + u.1 < H * W := by
    calc h.1 * W + u.1 < h.1 * W + W := Nat.add_lt_add_left u.2 _
      _ = (h.1 + 1) * W := by ring
      _ ≤ H * W := Nat.mul_le_mul_right W h.2
  calc c.1 * (H * W) + h.1 * W + u.1
      < c.1 * (H * W) + H * W := by omega
    _ = (c.1 + 1) * (H * W) := by ring
    _ ≤ C * (H * W) := Nat.mul_le_mul_right (H * W) c.2

/-- Exact coefficient of `encodeConvInput x` at degree `c * (H * W) + h * W + u`. -/
theorem coeff_encodeConvInput_flat {R : Type*} [Semiring R] {C H W : ℕ}
    (x : Fin C → Fin H → Fin W → R) (c : Fin C) (h : Fin H) (u : Fin W) :
    (encodeConvInput x).coeff (c.1 * (H * W) + h.1 * W + u.1) = x c h u := by
  classical
  simp only [encodeConvInput, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single h]
    · rw [Finset.sum_eq_single u]
      · exact Finsupp.single_eq_same
      · intro u' _ hu'
        exact Finsupp.single_eq_of_ne fun heq ↦ hu' (flat3D_injective heq).2.2.symm
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro h' _ hh'
      apply Finset.sum_eq_zero; intro u' _
      exact Finsupp.single_eq_of_ne fun heq ↦ hh' (flat3D_injective heq).2.1.symm
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro c' _ hc'
    apply Finset.sum_eq_zero; intro h' _
    apply Finset.sum_eq_zero; intro u' _
    exact Finsupp.single_eq_of_ne fun heq ↦ hc' (flat3D_injective heq).1.symm
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Every coefficient of `encodeConvInput x` at degree `≥ C * (H * W)` vanishes. -/
theorem coeff_encodeConvInput_eq_zero_of_ge {R : Type*} [Semiring R] {C H W : ℕ}
    (x : Fin C → Fin H → Fin W → R) {k : ℕ} (hk : C * (H * W) ≤ k) :
    (encodeConvInput x).coeff k = 0 := by
  simp only [encodeConvInput, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero; intro c _
  apply Finset.sum_eq_zero; intro h _
  apply Finset.sum_eq_zero; intro u _
  have hlt := flat3D_lt c h u
  exact Finsupp.single_eq_of_ne (by omega)

/-- Every coefficient of `encodeConvFilter H W w` at degree strictly above
`(C - 1) * (H * W) + (Rh - 1) * W + (Rw - 1)` vanishes. -/
theorem coeff_encodeConvFilter_eq_zero_of_gt {R : Type*} [Semiring R] {C Rh Rw : ℕ}
    {H W : ℕ} (w : Fin C → Fin Rh → Fin Rw → R) {k : ℕ}
    (hk : (C - 1) * (H * W) + (Rh - 1) * W + (Rw - 1) < k) :
    (encodeConvFilter H W w).coeff k = 0 := by
  simp only [encodeConvFilter, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero; intro c _
  apply Finset.sum_eq_zero; intro r _
  apply Finset.sum_eq_zero; intro t _
  have hle1 : (C - 1 - c.1) * (H * W) ≤ (C - 1) * (H * W) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hle2 : (Rh - 1 - r.1) * W ≤ (Rh - 1) * W :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hle3 : Rw - 1 - t.1 ≤ Rw - 1 := Nat.sub_le _ _
  exact Finsupp.single_eq_of_ne (by omega)

private theorem coeff_mul_monomial_ite {R : Type*} [Semiring R] (p : R[X]) (d : ℕ) (a : R)
    (k : ℕ) :
    (p * monomial d a).coeff k = if d ≤ k then p.coeff (k - d) * a else 0 := by
  split_ifs with hdk
  · have hk : k = k - d + d := (Nat.sub_add_cancel hdk).symm
    conv_lhs => rw [hk]
    exact coeff_mul_monomial p d (k - d) a
  · rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega), mul_zero]

/-- Product-of-monomials expansion of `p * encodeConvFilter H W w` at degree `k`. -/
theorem coeff_mul_encodeConvFilter {R : Type*} [Semiring R] {C Rh Rw H W : ℕ}
    (p : R[X]) (w : Fin C → Fin Rh → Fin Rw → R) (k : ℕ) :
    (p * encodeConvFilter H W w).coeff k =
      ∑ c : Fin C, ∑ r : Fin Rh, ∑ t : Fin Rw,
        let d := (C - 1 - c.1) * (H * W) + (Rh - 1 - r.1) * W + (Rw - 1 - t.1)
        if d ≤ k then p.coeff (k - d) * w c r t else 0 := by
  simp only [encodeConvFilter, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  exact coeff_mul_monomial_ite p _ _ k

/-- Additivity of `encodeConvInput` in the input tensor. -/
theorem encodeConvInput_add {R : Type*} [Semiring R] {C H W : ℕ}
    (x y : Fin C → Fin H → Fin W → R) :
    encodeConvInput (fun c h u ↦ x c h u + y c h u) =
      encodeConvInput x + encodeConvInput y := by
  simp only [encodeConvInput, map_add, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `encodeConvInput`. -/
theorem encodeConvInput_smul {R : Type*} [CommSemiring R] {C H W : ℕ}
    (a : R) (x : Fin C → Fin H → Fin W → R) :
    encodeConvInput (fun c h u ↦ a * x c h u) = Polynomial.C a * encodeConvInput x := by
  simp only [encodeConvInput, Finset.mul_sum, C_mul_monomial]

/-- Every output index of a valid convolution lies strictly below `C * (H * W)`. -/
theorem convOutputIndex_lt {C H W Rh Rw h u : ℕ}
    (hC : 0 < C) (hRh : 0 < Rh) (hRw : 0 < Rw) (hh : h + Rh ≤ H) (hu : u + Rw ≤ W) :
    convOutputIndex C H W Rh Rw h u < C * (H * W) := by
  have hrow : (h + Rh - 1) * W + (u + Rw - 1) < H * W := by
    have h1 : u + Rw - 1 < W := by omega
    have h2 : h + Rh - 1 + 1 ≤ H := by omega
    calc (h + Rh - 1) * W + (u + Rw - 1)
        < (h + Rh - 1) * W + W := Nat.add_lt_add_left h1 _
      _ = (h + Rh - 1 + 1) * W := by ring
      _ ≤ H * W := Nat.mul_le_mul_right W h2
  have hCeq : (C - 1) * (H * W) + H * W = C * (H * W) := by
    calc (C - 1) * (H * W) + H * W = (C - 1 + 1) * (H * W) := by ring
      _ = C * (H * W) := by rw [Nat.sub_add_cancel hC]
  unfold convOutputIndex
  omega

/-- Additivity of `conv2D` in the input tensor. -/
theorem conv2D_add_left {R : Type*} [Semiring R] {C H W Rh Rw : ℕ}
    (x y : Fin C → Fin H → Fin W → R) (w : Fin C → Fin Rh → Fin Rw → R)
    (h u : ℕ) (hh : h + Rh ≤ H) (hu : u + Rw ≤ W) :
    conv2D (fun c i j ↦ x c i j + y c i j) w h u hh hu =
      conv2D x w h u hh hu + conv2D y w h u hh hu := by
  simp only [conv2D, add_mul, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `conv2D` in the input tensor. -/
theorem conv2D_smul_left {R : Type*} [CommSemiring R] {C H W Rh Rw : ℕ}
    (a : R) (x : Fin C → Fin H → Fin W → R) (w : Fin C → Fin Rh → Fin Rw → R)
    (h u : ℕ) (hh : h + Rh ≤ H) (hu : u + Rw ≤ W) :
    conv2D (fun c i j ↦ a * x c i j) w h u hh hu = a * conv2D x w h u hh hu := by
  simp only [conv2D, Finset.mul_sum, mul_assoc]

end Papers.arxiv_2401_15970
