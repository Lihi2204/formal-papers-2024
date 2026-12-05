module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dr Chandra Sekhar Sanaboina, Tejaswini
   Yadla, "An Effective Approach to Scramble Multiple Diagnostic Imageries Using Chaos-Based
   Cryptography", arXiv:2406.07560, https://arxiv.org/abs/2406.07560, DOI:
   https://doi.org/10.47164/ijngc.v13i4.867. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2406_07560.Cipher
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation Metrics of `arXiv:2406.07560` (Section 4.2: MSE & PSNR)

This module formalizes the Mean Square Error (`MSE`) and Peak Signal-to-Noise Ratio (`PSNR`)
evaluation metrics from Section 4.2 (`paper.md`, lines 220–228) of Dr Chandra Sekhar Sanaboina
and Tejaswini Yadla, *"An Effective Approach to Scramble Multiple Diagnostic Imageries Using
Chaos-Based Cryptography"* (`arXiv:2406.07560`), together with exact metric, invariance,
monotonicity, and lossless-decryption theorems proved under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2406_07560.mse`: Mean Square Error between two `m × n` real-valued images
- `Papers.arxiv_2406_07560.mseGray`: MSE specialized to 8-bit grayscale images (`GrayImage H W`)
- `Papers.arxiv_2406_07560.psnr`: Peak Signal-to-Noise Ratio `10 * log₁₀(255² / MSE)`

## Main results

- `mse_nonneg`, `mse_comm`, `mse_self`, `mse_eq_zero_iff`: basic metric properties of MSE
- `mseGray_eq_zero_iff`, `mseGray_le_sq_max`: identity of indiscernibles and exact 8-bit upper
  bound `MSE ≤ 255²`
- `mse_perm_invariant`: invariance of MSE under simultaneous pixel permutations
- `rmse_triangle`: triangle inequality for `√MSE` via Cauchy–Schwarz
- `mseGray_decrypt_encrypt`: exact zero-MSE lossless recovery for the Section 3.2 cipher
- `psnr_at_max_mse`, `psnr_nonneg`, `psnr_strictAntiOn`, `psnr_eq_sub`: exact properties and
  strict antitonicity of PSNR on `(0, ∞)`
-/

public section

namespace Papers.arxiv_2406_07560

/-! ### Mean Square Error (Section 4.2, `paper.md` line 222) -/

/-- Mean Square Error between two `m × n` real-valued images (Section 4.2, `paper.md` line 222):
`MSE(I₁, I₂) = (∑_{i,j} (I₁(i,j) - I₂(i,j))²) / (m * n)`. -/
noncomputable def mse {m n : ℕ} (I₁ I₂ : Fin m → Fin n → ℝ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin n, (I₁ i j - I₂ i j) ^ 2) / ((m * n : ℕ) : ℝ)

/-- MSE specialized to 8-bit grayscale images `GrayImage H W` via pixel values in `[0, 255]`. -/
noncomputable def mseGray {H W : ℕ} (I₁ I₂ : GrayImage H W) : ℝ :=
  mse (fun i j ↦ ((I₁ (0, i, j)).toNat : ℝ)) (fun i j ↦ ((I₂ (0, i, j)).toNat : ℝ))

/-- MSE is always nonnegative. -/
theorem mse_nonneg {m n : ℕ} (I₁ I₂ : Fin m → Fin n → ℝ) : 0 ≤ mse I₁ I₂ := by
  unfold mse
  positivity

/-- MSE is symmetric in its two image arguments. -/
theorem mse_comm {m n : ℕ} (I₁ I₂ : Fin m → Fin n → ℝ) : mse I₁ I₂ = mse I₂ I₁ := by
  unfold mse
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The MSE of an image with itself is zero. -/
@[simp]
theorem mse_self {m n : ℕ} (I : Fin m → Fin n → ℝ) : mse I I = 0 := by
  simp only [mse, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_div]

/-- For non-empty dimensions (`0 < m`, `0 < n`), `mse I₁ I₂ = 0` iff `I₁ = I₂`. -/
theorem mse_eq_zero_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (I₁ I₂ : Fin m → Fin n → ℝ) :
    mse I₁ I₂ = 0 ↔ I₁ = I₂ := by
  constructor
  · intro hzero
    have hden : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by positivity
    have hsum : ∑ i : Fin m, ∑ j : Fin n, (I₁ i j - I₂ i j) ^ 2 = 0 := by
      unfold mse at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right hden.ne'
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ∑ j : Fin n, (I₁ i j - I₂ i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hsum
    funext i j
    have hj : (I₁ i j - I₂ i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
        (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp hj]
  · rintro rfl
    exact mse_self I₁

/-- For non-empty grayscale images (`0 < H`, `0 < W`), `mseGray I₁ I₂ = 0` iff `I₁ = I₂`. -/
theorem mseGray_eq_zero_iff {H W : ℕ} (hH : 0 < H) (hW : 0 < W) (I₁ I₂ : GrayImage H W) :
    mseGray I₁ I₂ = 0 ↔ I₁ = I₂ := by
  constructor
  · intro hzero
    have hfn := (mse_eq_zero_iff hH hW _ _).mp hzero
    funext ⟨d, i, j⟩
    have hd : d = 0 := Fin.eq_zero d
    subst hd
    have hij : ((I₁ (0, i, j)).toNat : ℝ) = ((I₂ (0, i, j)).toNat : ℝ) :=
      congrFun (congrFun hfn i) j
    exact BitVec.eq_of_toNat_eq (Nat.cast_injective hij)
  · rintro rfl
    exact mse_self _

/-- Every pair of 8-bit grayscale images satisfies `mseGray I₁ I₂ ≤ 255 ^ 2`. -/
theorem mseGray_le_sq_max {H W : ℕ} (I₁ I₂ : GrayImage H W) :
    mseGray I₁ I₂ ≤ (255 : ℝ) ^ 2 := by
  unfold mseGray mse
  by_cases hHW : H * W = 0
  · simp only [hHW, Nat.cast_zero, div_zero]
    positivity
  · have hpos : (0 : ℝ) < ((H * W : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hHW)
    rw [div_le_iff₀ hpos]
    have hterm : ∀ (i : Fin H) (j : Fin W),
        (((I₁ (0, i, j)).toNat : ℝ) - ((I₂ (0, i, j)).toNat : ℝ)) ^ 2 ≤ (255 : ℝ) ^ 2 := by
      intro i j
      have h1 : ((I₁ (0, i, j)).toNat : ℝ) ≤ 255 := by
        have hlt : (I₁ (0, i, j)).toNat ≤ 255 := Nat.lt_succ_iff.mp (I₁ (0, i, j)).isLt
        exact_mod_cast hlt
      have h2 : ((I₂ (0, i, j)).toNat : ℝ) ≤ 255 := by
        have hlt : (I₂ (0, i, j)).toNat ≤ 255 := Nat.lt_succ_iff.mp (I₂ (0, i, j)).isLt
        exact_mod_cast hlt
      have h1_nn : (0 : ℝ) ≤ ((I₁ (0, i, j)).toNat : ℝ) := Nat.cast_nonneg _
      have h2_nn : (0 : ℝ) ≤ ((I₂ (0, i, j)).toNat : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      ∑ i : Fin H, ∑ j : Fin W,
          (((I₁ (0, i, j)).toNat : ℝ) - ((I₂ (0, i, j)).toNat : ℝ)) ^ 2
        ≤ ∑ _i : Fin H, ∑ _j : Fin W, (255 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (255 : ℝ) ^ 2 * ((H * W : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          ring

/-- MSE is invariant under any simultaneous permutation `σ` of pixel coordinates. -/
theorem mse_perm_invariant {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (I₁ I₂ : Fin m → Fin n → ℝ) :
    mse (fun i j ↦ I₁ (σ (i, j)).1 (σ (i, j)).2)
        (fun i j ↦ I₂ (σ (i, j)).1 (σ (i, j)).2) = mse I₁ I₂ := by
  unfold mse
  congr 1
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- **RMSE triangle inequality**: `√(mse I₁ I₃) ≤ √(mse I₁ I₂) + √(mse I₂ I₃)` via
Cauchy–Schwarz. -/
theorem rmse_triangle {m n : ℕ} (I₁ I₂ I₃ : Fin m → Fin n → ℝ) :
    Real.sqrt (mse I₁ I₃) ≤ Real.sqrt (mse I₁ I₂) + Real.sqrt (mse I₂ I₃) := by
  by_cases hmn : m * n = 0
  · simp only [mse, hmn, Nat.cast_zero, div_zero, Real.sqrt_zero, add_zero, le_rfl]
  · have hpos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn)
    let f : Fin m × Fin n → ℝ := fun p ↦ I₁ p.1 p.2 - I₂ p.1 p.2
    let g : Fin m × Fin n → ℝ := fun p ↦ I₂ p.1 p.2 - I₃ p.1 p.2
    have hcs : ∑ p : Fin m × Fin n, f p * g p ≤
        Real.sqrt (∑ p : Fin m × Fin n, f p ^ 2) *
          Real.sqrt (∑ p : Fin m × Fin n, g p ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
    have hsum_eq : ∑ p : Fin m × Fin n, (I₁ p.1 p.2 - I₃ p.1 p.2) ^ 2 =
        (∑ p : Fin m × Fin n, f p ^ 2) +
          2 * (∑ p : Fin m × Fin n, f p * g p) +
          (∑ p : Fin m × Fin n, g p ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [f, g]
      ring
    have hsf_nn : 0 ≤ ∑ p : Fin m × Fin n, f p ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsg_nn : 0 ≤ ∑ p : Fin m × Fin n, g p ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq_bound : ∑ p : Fin m × Fin n, (I₁ p.1 p.2 - I₃ p.1 p.2) ^ 2 ≤
        (Real.sqrt (∑ p : Fin m × Fin n, f p ^ 2) +
          Real.sqrt (∑ p : Fin m × Fin n, g p ^ 2)) ^ 2 := by
      rw [hsum_eq, add_sq, Real.sq_sqrt hsf_nn, Real.sq_sqrt hsg_nn]
      linarith
    have hdiv : mse I₁ I₃ ≤ (Real.sqrt (mse I₁ I₂) + Real.sqrt (mse I₂ I₃)) ^ 2 := by
      have hm12 : mse I₁ I₂ = (∑ p : Fin m × Fin n, f p ^ 2) / ((m * n : ℕ) : ℝ) := by
        unfold mse; rw [← Fintype.sum_prod_type']
      have hm23 : mse I₂ I₃ = (∑ p : Fin m × Fin n, g p ^ 2) / ((m * n : ℕ) : ℝ) := by
        unfold mse; rw [← Fintype.sum_prod_type']
      have hm13 : mse I₁ I₃ =
          (∑ p : Fin m × Fin n, (I₁ p.1 p.2 - I₃ p.1 p.2) ^ 2) / ((m * n : ℕ) : ℝ) := by
        unfold mse; rw [← Fintype.sum_prod_type']
      rw [hm13, hm12, hm23, Real.sqrt_div hsf_nn, Real.sqrt_div hsg_nn, ← add_div, div_pow,
        Real.sq_sqrt hpos.le]
      exact div_le_div_of_nonneg_right hsq_bound hpos.le
    have hrhs_nn : 0 ≤ Real.sqrt (mse I₁ I₂) + Real.sqrt (mse I₂ I₃) := by positivity
    calc
      Real.sqrt (mse I₁ I₃)
        ≤ Real.sqrt ((Real.sqrt (mse I₁ I₂) + Real.sqrt (mse I₂ I₃)) ^ 2) :=
          Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (mse I₁ I₂) + Real.sqrt (mse I₂ I₃) := Real.sqrt_sq hrhs_nn

/-- Lossless recovery: decrypting an encrypted grayscale image yields `mseGray = 0`. -/
theorem mseGray_decrypt_encrypt {H W m : ℕ} (h : 1 * H * W = 2 * m) (key : SchemeKey m)
    (P : GrayImage H W) :
    mseGray (decrypt h key (encrypt h key P)) P = 0 := by
  rw [decrypt_encrypt]
  exact mse_self _

/-! ### Peak Signal-to-Noise Ratio (Section 4.2, `paper.md` line 227) -/

/-- Peak Signal-to-Noise Ratio (Section 4.2, `paper.md` line 227):
`PSNR(MSE) = 10 * log₁₀(255² / MSE)`. -/
noncomputable def psnr (mseVal : ℝ) : ℝ :=
  10 * Real.logb 10 ((255 : ℝ) ^ 2 / mseVal)

/-- At the maximum possible 8-bit MSE (`255²`), `PSNR` vanishes identically. -/
theorem psnr_at_max_mse : psnr ((255 : ℝ) ^ 2) = 0 := by
  simp only [psnr, div_self (show (255 : ℝ) ^ 2 ≠ 0 by norm_num), Real.logb_one, mul_zero]

/-- For every `MSE ∈ (0, 255²]`, `PSNR(MSE) ≥ 0`. -/
theorem psnr_nonneg {x : ℝ} (hxpos : 0 < x) (hxle : x ≤ (255 : ℝ) ^ 2) :
    0 ≤ psnr x := by
  unfold psnr
  have hge : 1 ≤ (255 : ℝ) ^ 2 / x := (one_le_div hxpos).mpr hxle
  have hlog : 0 ≤ Real.logb 10 ((255 : ℝ) ^ 2 / x) :=
    Real.logb_nonneg (by norm_num) hge
  linarith

/-- `PSNR` is strictly decreasing on `(0, ∞)`: larger MSE yields strictly lower PSNR. -/
theorem psnr_strictAntiOn : StrictAntiOn psnr (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  unfold psnr
  have hdiv : (255 : ℝ) ^ 2 / y < (255 : ℝ) ^ 2 / x :=
    div_lt_div_of_pos_left (by norm_num) hxpos hxy
  have hlog : Real.logb 10 ((255 : ℝ) ^ 2 / y) < Real.logb 10 ((255 : ℝ) ^ 2 / x) :=
    Real.strictMonoOn_logb (by norm_num) (div_pos (by norm_num) hypos)
      (div_pos (by norm_num) hxpos) hdiv
  linarith

/-- Additive decibel decomposition: for `x > 0`,
`psnr x = 20 * log₁₀(255) - 10 * log₁₀(x)`. -/
theorem psnr_eq_sub {x : ℝ} (hx : 0 < x) :
    psnr x = 20 * Real.logb 10 255 - 10 * Real.logb 10 x := by
  unfold psnr
  rw [Real.logb_div (by norm_num) hx.ne', Real.logb_pow]
  norm_num
  ring

/-! ### Non-Degenerate Concrete Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness on two distinct `2 × 2` grayscale images (`H = W = 2`,
`m = 2`) with `mseGray = 100 ∈ (0, 255²]`, `psnr ≥ 0`, and zero decryption MSE. -/
theorem metrics_nonvacuity_witness :
    let h : 1 * 2 * 2 = 2 * 2 := rfl
    let key : SchemeKey 2 :=
      ⟨(fun _ ↦ 37#8, fun _ ↦ 83#8), (Equiv.swap 0 1, Equiv.refl _),
       (fun _ ↦ 129#8, fun _ ↦ 19#8), (Equiv.refl _, Equiv.swap 0 1)⟩
    let I₁ : GrayImage 2 2 := fun _ ↦ 100#8
    let I₂ : GrayImage 2 2 := fun _ ↦ 110#8
    mseGray I₁ I₂ = 100 ∧
      0 ≤ psnr (mseGray I₁ I₂) ∧
      mseGray (decrypt h key (encrypt h key I₁)) I₁ = 0 := by
  intro h key I₁ I₂
  have hmse : mseGray I₁ I₂ = 100 := by
    simp only [mseGray, mse, I₁, I₂, Fin.sum_univ_two]
    norm_num
  refine ⟨hmse, ?_, mseGray_decrypt_encrypt h key I₁⟩
  rw [hmse]
  exact psnr_nonneg (by norm_num) (by norm_num)

end Papers.arxiv_2406_07560
