module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg A. Gottwald, Sebastian Reich,
   "Localized Schr\"odinger Bridge Sampler", arXiv:2409.07968 (v1),
   https://arxiv.org/abs/2409.07968v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motivational Gaussian Setting and Schur Complement Localization

Formalizes Section 3.1 of Gottwald and Reich (`arXiv:2409.07968v1`):
the periodic discrete Laplacian $\Delta_h \in \mathbb{R}^{d \times d}$ on a periodic grid of
length $L > 0$ with mesh size $h = L / d$, the precision matrix $C^{-1} = I - \Delta_h$, the
componentwise Euler--Maruyama drift weights $(w_{-1}, w_0, w_1)$, and the Schur-complement
invariance of the central row and column of the reduced precision matrix $C_{\mathrm{r}}^{-1}$
under marginalization onto a 3-point local stencil $[\alpha] = \{\alpha - 1, \alpha, \alpha + 1\}$.

## Main declarations

* `Papers.arxiv_2409_07968.periodicLaplacian`: 3-point periodic discrete Laplacian $\Delta_h$
  on `ZMod d`.
* `Papers.arxiv_2409_07968.periodicPrecision`: precision matrix $I - \Delta_h$.
* `Papers.arxiv_2409_07968.periodicPrecision_posDef`: positive definiteness of $I - \Delta_h$
  for $d \ge 3$ and $h > 0$.
* `Papers.arxiv_2409_07968.emLeftWeight`, `emCenterWeight`, `emRightWeight`: Euler--Maruyama
  stencil weights $w_{-1}, w_0, w_1$ and step-size nonnegativity threshold.
* `Papers.arxiv_2409_07968.periodicEMDrift_apply`: componentwise Euler--Maruyama drift formula.
* `Papers.arxiv_2409_07968.schurComplement_mid_row_eq`, `schurComplement_mid_col_eq`,
  `marginalPrecision_eq_schurComplement`, `marginalPrecision_mid_row_eq`,
  `marginalPrecision_mid_col_eq`: exact preservation of the central row and column in the
  marginal precision matrix $C_{\mathrm{r}}^{-1} = P_{AA} - P_{AB} P_{BB}^{-1} P_{BA}$ of the
  marginal covariance $C_{\mathrm{r}} = (C)_{[\alpha], [\alpha]}$.

## Source correspondence

* Equations `(346)`--`(405)` in `main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_07968

open Matrix

noncomputable section

public section

/-- Three-point discrete periodic Laplacian $\Delta_h \in \mathbb{R}^{d \times d}$ indexed by
`ZMod d` (`d ≥ 3`) with mesh spacing `h > 0`, having diagonal entries `-1 / h ^ 2` and cyclic
nearest-neighbor entries `1 / (2 * h ^ 2)`. -/
@[nolint defsWithUnderscore]
def periodicLaplacian (d : ℕ) (h : ℝ) : Matrix (ZMod d) (ZMod d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(1 / h ^ 2)
    else if j = i - 1 ∨ j = i + 1 then 1 / (2 * h ^ 2)
    else 0

/-- Entry formula for `periodicLaplacian`. -/
theorem periodicLaplacian_apply (d : ℕ) (h : ℝ) (i j : ZMod d) :
    periodicLaplacian d h i j =
      if i = j then -(1 / h ^ 2)
      else if j = i - 1 ∨ j = i + 1 then 1 / (2 * h ^ 2)
      else 0 := by
  simp [periodicLaplacian]

/-- Diagonal entries of `periodicLaplacian` equal `-1 / h ^ 2`. -/
@[simp]
theorem periodicLaplacian_diag (d : ℕ) (h : ℝ) (i : ZMod d) :
    periodicLaplacian d h i i = -(1 / h ^ 2) := by
  simp [periodicLaplacian_apply]

/-- `periodicLaplacian` is symmetric (`Δ_hᵀ = Δ_h`). -/
theorem periodicLaplacian_transpose (d : ℕ) (h : ℝ) :
    (periodicLaplacian d h)ᵀ = periodicLaplacian d h := by
  ext i j
  simp only [Matrix.transpose_apply, periodicLaplacian_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have hiff : (i = j - 1 ∨ i = j + 1) ↔ (j = i - 1 ∨ j = i + 1) := by
      constructor <;> rintro (h1 | h1)
      · right; linear_combination -h1
      · left; linear_combination -h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    by_cases hnbr : i = j - 1 ∨ i = j + 1
    · have hnbr' : j = i - 1 ∨ j = i + 1 := hiff.mp hnbr
      simp only [hnbr, hnbr', ↓reduceIte]
    · have hnbr' : ¬(j = i - 1 ∨ j = i + 1) := mt hiff.mpr hnbr
      simp only [hnbr, hnbr', ↓reduceIte]

/-- Precision matrix $C^{-1} = I - \Delta_h \in \mathbb{R}^{d \times d}$ for the motivational
Gaussian distribution $\mathrm{N}(0, C)$. -/
@[nolint defsWithUnderscore]
def periodicPrecision (d : ℕ) (h : ℝ) : Matrix (ZMod d) (ZMod d) ℝ :=
  1 - periodicLaplacian d h

/-- Definitional formula for `periodicPrecision`. -/
theorem periodicPrecision_def (d : ℕ) (h : ℝ) :
    periodicPrecision d h = 1 - periodicLaplacian d h := by
  simp [periodicPrecision]

/-- Entry formula for `periodicPrecision`. -/
theorem periodicPrecision_apply (d : ℕ) (h : ℝ) (i j : ZMod d) :
    periodicPrecision d h i j =
      if i = j then 1 + 1 / h ^ 2
      else if j = i - 1 ∨ j = i + 1 then -(1 / (2 * h ^ 2))
      else 0 := by
  rw [periodicPrecision_def, Matrix.sub_apply, Matrix.one_apply, periodicLaplacian_apply]
  split_ifs <;> ring

/-- `periodicPrecision` is symmetric. -/
theorem periodicPrecision_transpose (d : ℕ) (h : ℝ) :
    (periodicPrecision d h)ᵀ = periodicPrecision d h := by
  simp [periodicPrecision_def, periodicLaplacian_transpose]

/-- `periodicPrecision` is Hermitian over `ℝ`. -/
theorem periodicPrecision_isHermitian (d : ℕ) (h : ℝ) :
    (periodicPrecision d h).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, periodicPrecision_transpose]

private lemma zmod_two_ne_zero {d : ℕ} (hd : 3 ≤ d) : (2 : ZMod d) ≠ 0 := by
  intro h2
  have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp (by exact_mod_cast h2)
  have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

private lemma periodicPrecision_mulVec_apply (d : ℕ) [NeZero d] (hd : 3 ≤ d) (h : ℝ)
    (x : ZMod d → ℝ) (i : ZMod d) :
    (periodicPrecision d h *ᵥ x) i =
      (1 + 1 / h ^ 2) * x i - (1 / (2 * h ^ 2)) * x (i - 1) -
        (1 / (2 * h ^ 2)) * x (i + 1) := by
  have : Fact (1 < d) := ⟨by omega⟩
  have hne_one : (1 : ZMod d) ≠ 0 := one_ne_zero
  have hne_two : (2 : ZMod d) ≠ 0 := zmod_two_ne_zero hd
  have hdiff_sub : i - 1 ≠ i := fun h0 ↦ hne_one (by linear_combination -h0)
  have hdiff_add : i + 1 ≠ i := fun h0 ↦ hne_one (by linear_combination h0)
  have hsub_ne_add : i - 1 ≠ i + 1 := fun h0 ↦
    hne_two (by linear_combination -h0)
  simp only [mulVec, dotProduct, periodicPrecision_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : (if i = i then 1 + 1 / h ^ 2
    else if i = i - 1 ∨ i = i + 1 then -(1 / (2 * h ^ 2)) else 0) * x i =
    (1 + 1 / h ^ 2) * x i := by simp
  rw [hdiag]
  have hmem1 : i - 1 ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hdiff_sub, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem1]
  have ht1 : (if i = i - 1 then 1 + 1 / h ^ 2
    else if i - 1 = i - 1 ∨ i - 1 = i + 1 then -(1 / (2 * h ^ 2)) else 0) * x (i - 1) =
    -(1 / (2 * h ^ 2)) * x (i - 1) := by
    simp only [Ne.symm hdiff_sub, ↓reduceIte, true_or]
  rw [ht1]
  have hmem2 : i + 1 ∈ (Finset.univ.erase i).erase (i - 1) :=
    Finset.mem_erase.mpr ⟨Ne.symm hsub_ne_add,
      Finset.mem_erase.mpr ⟨hdiff_add, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem2]
  have ht2 : (if i = i + 1 then 1 + 1 / h ^ 2
    else if i + 1 = i - 1 ∨ i + 1 = i + 1 then -(1 / (2 * h ^ 2)) else 0) * x (i + 1) =
    -(1 / (2 * h ^ 2)) * x (i + 1) := by
    simp only [Ne.symm hdiff_add, ↓reduceIte, or_true]
  rw [ht2]
  have hrest : ∑ j ∈ ((Finset.univ.erase i).erase (i - 1)).erase (i + 1),
      (if i = j then 1 + 1 / h ^ 2
       else if j = i - 1 ∨ j = i + 1 then -(1 / (2 * h ^ 2))
       else 0) * x j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_erase] at hj
    rcases hj with ⟨hj_add, hj_sub, hj_i, _⟩
    simp only [Ne.symm hj_i, hj_sub, hj_add, or_self, ↓reduceIte, zero_mul]
  rw [hrest]
  ring

/-- Quadratic form of `periodicPrecision` written as a sum of nearest-neighbor squared differences
plus the `ℓ²` norm squared:
`xᵀ (I - Δ_h) x = ∑ i, x i ^ 2 + (1 / (2 * h ^ 2)) * ∑ i, (x (i + 1) - x i) ^ 2`. -/
theorem periodicPrecision_quadForm (d : ℕ) [NeZero d] (hd : 3 ≤ d) (h : ℝ) (x : ZMod d → ℝ) :
    dotProduct x (periodicPrecision d h *ᵥ x) =
      (∑ i : ZMod d, x i ^ 2) + (1 / (2 * h ^ 2)) * ∑ i : ZMod d, (x (i + 1) - x i) ^ 2 := by
  simp only [dotProduct, periodicPrecision_mulVec_apply d hd h x]
  have hshift1 : ∑ i : ZMod d, x i * x (i - 1) = ∑ i : ZMod d, x (i + 1) * x i := by
    refine Fintype.sum_bijective (fun i : ZMod d ↦ i - 1) (Equiv.subRight 1).bijective _ _ ?_
    intro i
    simp only [sub_add_cancel]
  have hshift2 : ∑ i : ZMod d, x (i + 1) ^ 2 = ∑ i : ZMod d, x i ^ 2 :=
    Fintype.sum_bijective (fun i : ZMod d ↦ i + 1) (Equiv.addRight 1).bijective _ _ (fun _ ↦ rfl)
  have hcomm : ∑ i : ZMod d, x i * x (i + 1) = ∑ i : ZMod d, x (i + 1) * x i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hterm : ∀ i : ZMod d,
      x i * ((1 + 1 / h ^ 2) * x i - (1 / (2 * h ^ 2)) * x (i - 1) -
        (1 / (2 * h ^ 2)) * x (i + 1)) =
      (1 + 1 / h ^ 2) * x i ^ 2 - (1 / (2 * h ^ 2)) * (x i * x (i - 1)) -
        (1 / (2 * h ^ 2)) * (x i * x (i + 1)) := fun i ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hshift1, hcomm]
  have hsq : ∑ i : ZMod d, (x (i + 1) - x i) ^ 2 =
      (∑ i : ZMod d, x (i + 1) ^ 2) - 2 * (∑ i : ZMod d, x (i + 1) * x i) +
        (∑ i : ZMod d, x i ^ 2) := by
    have hsq_i : ∀ i : ZMod d,
        (x (i + 1) - x i) ^ 2 = x (i + 1) ^ 2 - 2 * (x (i + 1) * x i) + x i ^ 2 := fun i ↦ by ring
    simp_rw [hsq_i]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsq, hshift2]
  ring

/-- For `d ≥ 3` and `h > 0`, the precision matrix `I - Δ_h` is positive definite (`PosDef`). -/
theorem periodicPrecision_posDef (d : ℕ) [NeZero d] (hd : 3 ≤ d) {h : ℝ} (hh : 0 < h) :
    (periodicPrecision d h).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨periodicPrecision_isHermitian d h, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [periodicPrecision_quadForm d hd h x]
  have hsum_pos : 0 < ∑ i : ZMod d, x i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hdiff_nonneg : 0 ≤ (1 / (2 * h ^ 2)) * ∑ i : ZMod d, (x (i + 1) - x i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Left nearest-neighbor Euler--Maruyama weight $w_{-1} = \epsilon / (2 h^2)$. -/
@[nolint defsWithUnderscore]
def emLeftWeight (ε h : ℝ) : ℝ := ε / (2 * h ^ 2)

/-- Diagonal Euler--Maruyama weight $w_0 = 1 - \epsilon (1 + 1 / h^2)$. -/
@[nolint defsWithUnderscore]
def emCenterWeight (ε h : ℝ) : ℝ := 1 - ε * (1 + 1 / h ^ 2)

/-- Right nearest-neighbor Euler--Maruyama weight $w_1 = \epsilon / (2 h^2)$. -/
@[nolint defsWithUnderscore]
def emRightWeight (ε h : ℝ) : ℝ := ε / (2 * h ^ 2)

/-- The three stencil weights sum to `1 - ε`. -/
theorem emWeights_sum (ε h : ℝ) :
    emLeftWeight ε h + emCenterWeight ε h + emRightWeight ε h = 1 - ε := by
  simp only [emLeftWeight, emCenterWeight, emRightWeight]
  ring

/-- Step-size condition ensuring $w_0 \ge 0$ (`line 372`): $\epsilon (1 + 1 / h^2) \le 1$. -/
theorem emCenterWeight_nonneg_iff (ε h : ℝ) :
    0 ≤ emCenterWeight ε h ↔ ε * (1 + 1 / h ^ 2) ≤ 1 := by
  simp [emCenterWeight, sub_nonneg]

/-- Componentwise Euler--Maruyama drift `((1 - ε • (I - Δ_h)) *ᵥ x) α` equals
`w_{-1} x_{α-1} + w_0 x_α + w_1 x_{α+1}`. -/
theorem periodicEMDrift_apply (d : ℕ) [NeZero d] (hd : 3 ≤ d) (ε h : ℝ) (x : ZMod d → ℝ)
    (α : ZMod d) :
    ((1 - ε • periodicPrecision d h) *ᵥ x) α =
      emLeftWeight ε h * x (α - 1) + emCenterWeight ε h * x α +
        emRightWeight ε h * x (α + 1) := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    periodicPrecision_mulVec_apply d hd h x α]
  simp only [emLeftWeight, emCenterWeight, emRightWeight]
  ring

/-- **Schur complement precision preservation (`eq. (402)`)**: for any symmetric block matrix
`P = fromBlocks P_AA P_AB P_ABᵀ P_BB` whose middle row `1 : Fin 3` of `P_AB` vanishes
identically (`∀ j, P_AB 1 j = 0`), the Schur complement `P_AA - P_AB * P_BB⁻¹ * P_ABᵀ` (which
equals the inverse $C_{\mathrm{r}}^{-1}$ of the marginal covariance block $(P^{-1})_{AA}$) has
identical middle row and middle column to `P_AA`. -/
theorem schurComplement_mid_row_eq {β : Type*} [Fintype β] [DecidableEq β]
    (P_AA : Matrix (Fin 3) (Fin 3) ℝ) (P_AB : Matrix (Fin 3) β ℝ) (P_BB : Matrix β β ℝ)
    (hmid : ∀ j : β, P_AB 1 j = 0) (k : Fin 3) :
    (P_AA - P_AB * P_BB⁻¹ * P_ABᵀ) 1 k = P_AA 1 k := by
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have hzero : ∑ j : β, (P_AB * P_BB⁻¹) 1 j * P_ABᵀ j k = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.mul_apply]
    have hinner : ∑ l : β, P_AB 1 l * P_BB⁻¹ l j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [hmid l, zero_mul]
    rw [hinner, zero_mul]
  rw [hzero, sub_zero]

/-- Column counterpart of `schurComplement_mid_row_eq`: the middle column of
`P_AA - P_AB * P_BB⁻¹ * P_ABᵀ` equals the middle column of `P_AA`. -/
theorem schurComplement_mid_col_eq {β : Type*} [Fintype β] [DecidableEq β]
    (P_AA : Matrix (Fin 3) (Fin 3) ℝ) (P_AB : Matrix (Fin 3) β ℝ) (P_BB : Matrix β β ℝ)
    (hmid : ∀ j : β, P_AB 1 j = 0) (i : Fin 3) :
    (P_AA - P_AB * P_BB⁻¹ * P_ABᵀ) i 1 = P_AA i 1 := by
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have hzero : ∑ j : β, (P_AB * P_BB⁻¹) i j * P_ABᵀ j 1 = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.transpose_apply, hmid j, mul_zero]
  rw [hzero, sub_zero]

/-- Stencil map `Fin 3 → ZMod d` sending `(0, 1, 2)` to `(α - 1, α, α + 1)`. -/
@[nolint defsWithUnderscore]
def stencilIndex (d : ℕ) (α : ZMod d) : Fin 3 → ZMod d
  | 0 => α - 1
  | 1 => α
  | 2 => α + 1

/-- In `periodicPrecision d h`, any site `j` outside `{α - 1, α, α + 1}` has zero coupling to the
center site `α = stencilIndex d α 1`. -/
theorem periodicPrecision_mid_offStencil_eq_zero (d : ℕ) (h : ℝ) (α j : ZMod d)
    (hj : j ∉ Set.range (stencilIndex d α)) :
    periodicPrecision d h (stencilIndex d α 1) j = 0 := by
  rw [periodicPrecision_apply]
  have h1 : stencilIndex d α 1 ≠ j := fun heq ↦ hj ⟨1, heq⟩
  have h0 : j ≠ stencilIndex d α 1 - 1 := fun heq ↦ hj ⟨0, heq.symm⟩
  have h2 : j ≠ stencilIndex d α 1 + 1 := fun heq ↦ hj ⟨2, heq.symm⟩
  simp only [h1, h0, h2, or_self, ↓reduceIte]

/-- The middle row of the `3 × 3` local submatrix of `periodicPrecision d h` on `(α - 1, α, α + 1)`
equals `(-1 / (2 * h ^ 2), 1 + 1 / h ^ 2, -1 / (2 * h ^ 2))` (eq. `(39)`, `main.tex:345`, `402`). -/
theorem periodicPrecision_submatrix_mid_row (d : ℕ) (hd : 3 ≤ d) (h : ℝ)
    (α : ZMod d) :
    (fun k : Fin 3 ↦ (periodicPrecision d h).submatrix (stencilIndex d α) (stencilIndex d α) 1 k) =
      ![-(1 / (2 * h ^ 2)), 1 + 1 / h ^ 2, -(1 / (2 * h ^ 2))] := by
  have : Fact (1 < d) := ⟨by omega⟩
  have hne_one : (1 : ZMod d) ≠ 0 := one_ne_zero
  have hdiff_sub : α ≠ α - 1 := fun h0 ↦ hne_one (by linear_combination h0)
  have hdiff_add : α ≠ α + 1 := fun h0 ↦ hne_one (by linear_combination -h0)
  ext k
  fin_cases k
  · simp [submatrix_apply, stencilIndex, periodicPrecision_apply, hdiff_sub]
  · simp [submatrix_apply, stencilIndex, periodicPrecision_apply]
  · simp [submatrix_apply, stencilIndex, periodicPrecision_apply, hdiff_add]

/-- For `d ≥ 3`, the stencil map `stencilIndex d α : Fin 3 → ZMod d` is injective. -/
theorem stencilIndex_injective (d : ℕ) (hd : 3 ≤ d) (α : ZMod d) :
    Function.Injective (stencilIndex d α) := by
  have : Fact (1 < d) := ⟨by omega⟩
  have h1 : (1 : ZMod d) ≠ 0 := one_ne_zero
  have h2 : (2 : ZMod d) ≠ 0 := zmod_two_ne_zero hd
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [stencilIndex] at hij
  · rfl
  · exact absurd (by linear_combination -hij : (1 : ZMod d) = 0) h1
  · exact absurd (by linear_combination -hij : (2 : ZMod d) = 0) h2
  · exact absurd (by linear_combination hij : (1 : ZMod d) = 0) h1
  · rfl
  · exact absurd (by linear_combination -hij : (1 : ZMod d) = 0) h1
  · exact absurd (by linear_combination hij : (2 : ZMod d) = 0) h2
  · exact absurd (by linear_combination hij : (1 : ZMod d) = 0) h1
  · rfl

/-- Complement of the 3-point local stencil `Set.range (stencilIndex d α)` in `ZMod d`. -/
@[nolint defsWithUnderscore]
abbrev stencilCompl (d : ℕ) (α : ZMod d) :=
  {j : ZMod d // j ∉ Set.range (stencilIndex d α)}

/-- Block decomposition equivalence `Fin 3 ⊕ stencilCompl d α ≃ ZMod d` for `d ≥ 3`. -/
@[nolint defsWithUnderscore]
def stencilEquiv (d : ℕ) (hd : 3 ≤ d) (α : ZMod d) :
    Fin 3 ⊕ stencilCompl d α ≃ ZMod d :=
  ((Equiv.ofInjective (stencilIndex d α) (stencilIndex_injective d hd α)).sumCongr
    (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range (stencilIndex d α)))

@[simp]
theorem stencilEquiv_inl (d : ℕ) (hd : 3 ≤ d) (α : ZMod d) (i : Fin 3) :
    stencilEquiv d hd α (Sum.inl i) = stencilIndex d α i := by
  simp [stencilEquiv]; rfl

@[simp]
theorem stencilEquiv_inr (d : ℕ) (hd : 3 ≤ d) (α : ZMod d) (j : stencilCompl d α) :
    stencilEquiv d hd α (Sum.inr j) = j.1 := by
  simp [stencilEquiv]; rfl

/-- **Block-inverse Schur complement identity (`main.tex:401-405`)**: for `d ≥ 3` and `h > 0`,
letting $C = (\text{periodicPrecision } d\, h)^{-1}$ and
$C_{\mathrm{r}} = C_{[\alpha], [\alpha]}$ be the $3 \times 3$ marginal covariance submatrix on the
stencil $(\alpha - 1, \alpha, \alpha + 1)$, the marginal precision matrix $C_{\mathrm{r}}^{-1}$
equals the Schur complement $P_{AA} - P_{AB} P_{BB}^{-1} P_{AB}^\top$ of `periodicPrecision d h`.
-/
theorem marginalPrecision_eq_schurComplement (d : ℕ) [NeZero d] (hd : 3 ≤ d) {h : ℝ} (hh : 0 < h)
    (α : ZMod d) :
    ((periodicPrecision d h)⁻¹.submatrix (stencilIndex d α) (stencilIndex d α))⁻¹ =
      (periodicPrecision d h).submatrix (stencilIndex d α) (stencilIndex d α) -
        (periodicPrecision d h).submatrix (stencilIndex d α) (Subtype.val : stencilCompl d α → _) *
          ((periodicPrecision d h).submatrix
            (Subtype.val : stencilCompl d α → _) (Subtype.val : stencilCompl d α → _))⁻¹ *
          ((periodicPrecision d h).submatrix (stencilIndex d α)
            (Subtype.val : stencilCompl d α → _))ᵀ := by
  let P := periodicPrecision d h
  let e := stencilEquiv d hd α
  let P_AA := P.submatrix (stencilIndex d α) (stencilIndex d α)
  let P_AB := P.submatrix (stencilIndex d α) (Subtype.val : stencilCompl d α → _)
  let P_BB := P.submatrix (Subtype.val : stencilCompl d α → _) (Subtype.val : stencilCompl d α → _)
  have hP_pos : P.PosDef := periodicPrecision_posDef d hd hh
  have hP_unit : IsUnit P.det := hP_pos.det_pos.ne'.isUnit
  let _instP : Invertible P := Matrix.invertibleOfIsUnitDet P hP_unit
  have hP_BB_pos : P_BB.PosDef := hP_pos.submatrix Subtype.val_injective
  have hP_BB_unit : IsUnit P_BB.det := hP_BB_pos.det_pos.ne'.isUnit
  let _instBB : Invertible P_BB := Matrix.invertibleOfIsUnitDet P_BB hP_BB_unit
  have hP_perm_pos : (P.submatrix e e).PosDef := hP_pos.submatrix e.injective
  have hP_perm_unit : IsUnit (P.submatrix e e).det := hP_perm_pos.det_pos.ne'.isUnit
  let _instPerm : Invertible (P.submatrix e e) := Matrix.invertibleOfIsUnitDet _ hP_perm_unit
  have hblock : P.submatrix e e = Matrix.fromBlocks P_AA P_AB P_ABᵀ P_BB := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [P_AA, e]
    · simp [P_AB, e]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        stencilEquiv_inl, stencilEquiv_inr, P_AB, e]
      exact congr_fun (congr_fun (periodicPrecision_transpose d h).symm i.1) (stencilIndex d α j)
    · simp [P_BB, e]
  let _instBlock : Invertible (Matrix.fromBlocks P_AA P_AB P_ABᵀ P_BB) := by
    rw [← hblock]
    infer_instance
  let _instSchur : Invertible (P_AA - P_AB * ⅟P_BB * P_ABᵀ) :=
    Matrix.invertibleOfFromBlocks₂₂Invertible P_AA P_AB P_ABᵀ P_BB
  have hinv_perm : (P.submatrix e e)⁻¹ = P⁻¹.submatrix e e := by
    have hmul : (P.submatrix e e) * (P⁻¹.submatrix e e) = 1 := by
      rw [Matrix.submatrix_mul_equiv P P⁻¹ e e e, Matrix.mul_nonsing_inv P hP_unit,
        Matrix.submatrix_one_equiv]
    exact Matrix.inv_eq_right_inv hmul
  have hinv_block : (Matrix.fromBlocks P_AA P_AB P_ABᵀ P_BB)⁻¹ =
      Matrix.fromBlocks (P_AA - P_AB * P_BB⁻¹ * P_ABᵀ)⁻¹
        (-((P_AA - P_AB * P_BB⁻¹ * P_ABᵀ)⁻¹ * P_AB * P_BB⁻¹))
        (-(P_BB⁻¹ * P_ABᵀ * (P_AA - P_AB * P_BB⁻¹ * P_ABᵀ)⁻¹))
        (P_BB⁻¹ + P_BB⁻¹ * P_ABᵀ * (P_AA - P_AB * P_BB⁻¹ * P_ABᵀ)⁻¹ * P_AB * P_BB⁻¹) := by
    rw [← Matrix.invOf_eq_nonsing_inv, ← Matrix.invOf_eq_nonsing_inv P_BB,
      ← Matrix.invOf_eq_nonsing_inv (P_AA - P_AB * ⅟P_BB * P_ABᵀ)]
    exact Matrix.invOf_fromBlocks₂₂_eq P_AA P_AB P_ABᵀ P_BB
  have hsub_eq : P⁻¹.submatrix (stencilIndex d α) (stencilIndex d α) =
      (P_AA - P_AB * P_BB⁻¹ * P_ABᵀ)⁻¹ := by
    have h11 := congr_arg Matrix.toBlocks₁₁ hinv_block
    rw [← hblock, hinv_perm, Matrix.toBlocks_fromBlocks₁₁] at h11
    have h11_lhs : (P⁻¹.submatrix e e).toBlocks₁₁ =
        P⁻¹.submatrix (stencilIndex d α) (stencilIndex d α) := by
      ext k l
      simp [Matrix.toBlocks₁₁, e]
    rwa [h11_lhs] at h11
  have hS_unit : IsUnit (P_AA - P_AB * P_BB⁻¹ * P_ABᵀ).det := by
    rw [← Matrix.invOf_eq_nonsing_inv P_BB]
    exact Matrix.isUnit_det_of_invertible _
  rw [hsub_eq, Matrix.nonsing_inv_nonsing_inv _ hS_unit]

/-- **Schur complement precision preservation (`main.tex:401-405`, central row)**: the middle row
of the marginal precision matrix $C_{\mathrm{r}}^{-1} = (C_{[\alpha], [\alpha]})^{-1}$ equals
$(-1/(2h^2),\, 1 + 1/h^2,\, -1/(2h^2))$, invariant under Schur complementation. -/
theorem marginalPrecision_mid_row_eq (d : ℕ) [NeZero d] (hd : 3 ≤ d) {h : ℝ} (hh : 0 < h)
    (α : ZMod d) :
    (fun k : Fin 3 ↦
        ((periodicPrecision d h)⁻¹.submatrix (stencilIndex d α) (stencilIndex d α))⁻¹ 1 k) =
      ![-(1 / (2 * h ^ 2)), 1 + 1 / h ^ 2, -(1 / (2 * h ^ 2))] := by
  ext k
  rw [marginalPrecision_eq_schurComplement d hd hh α]
  rw [schurComplement_mid_row_eq _ _ _
    (fun j ↦ periodicPrecision_mid_offStencil_eq_zero d h α j.1 j.2)]
  exact congr_fun (periodicPrecision_submatrix_mid_row d hd h α) k

/-- **Schur complement precision preservation (`main.tex:401-405`, central column)**: the middle
column of the marginal precision matrix $C_{\mathrm{r}}^{-1} = (C_{[\alpha], [\alpha]})^{-1}$
equals $(-1/(2h^2),\, 1 + 1/h^2,\, -1/(2h^2))^\top$, invariant under Schur complementation. -/
theorem marginalPrecision_mid_col_eq (d : ℕ) [NeZero d] (hd : 3 ≤ d) {h : ℝ} (hh : 0 < h)
    (α : ZMod d) :
    (fun i : Fin 3 ↦
        ((periodicPrecision d h)⁻¹.submatrix (stencilIndex d α) (stencilIndex d α))⁻¹ i 1) =
      ![-(1 / (2 * h ^ 2)), 1 + 1 / h ^ 2, -(1 / (2 * h ^ 2))] := by
  ext i
  rw [marginalPrecision_eq_schurComplement d hd hh α]
  rw [schurComplement_mid_col_eq _ _ _
    (fun j ↦ periodicPrecision_mid_offStencil_eq_zero d h α j.1 j.2)]
  have hsym : ((periodicPrecision d h).submatrix (stencilIndex d α) (stencilIndex d α))ᵀ =
      (periodicPrecision d h).submatrix (stencilIndex d α) (stencilIndex d α) := by
    rw [Matrix.transpose_submatrix, periodicPrecision_transpose]
  have hcol : (periodicPrecision d h).submatrix (stencilIndex d α) (stencilIndex d α) i 1 =
      (periodicPrecision d h).submatrix (stencilIndex d α) (stencilIndex d α) 1 i := by
    conv_lhs => rw [← hsym]
    rfl
  rw [hcol]
  exact congr_fun (periodicPrecision_submatrix_mid_row d hd h α) i

end

end

end Papers.arxiv_2409_07968
