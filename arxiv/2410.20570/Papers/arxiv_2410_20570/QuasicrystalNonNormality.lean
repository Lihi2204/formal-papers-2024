module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v1), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20570.QuasicrystalBenchmarks

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quantitative Non-Normality of $9 \times 9$ Quasicrystal Evolution Matrices

Quantitative scalar measures of departure from normality (`MB_DLP_PMM.tex`, Sections 7.3–7.4,
lines 987–990 and 1086–1091) for the SI Al-Pd-Mn wave-diffusion matrices
`alPdMnWaveMatrix9Complete` across $\chi \in [0, 1.5]\ \mathrm{GPa}$, $k_0 \in [0, 1]\
\mathrm{GPa/m^2}$, and $\phi \in [15, 20]$ ($\varsigma = e^\phi$), under standard Lean axioms:

- Henrici Frobenius departure $\Delta_{\mathrm{F}}(A) \in [4.584 \times 10^7, 4.586 \times 10^7]$,
- Frobenius distance to normal matrices $\mathrm{dist}_{\mathrm{F}}(A, \mathfrak{K}) \in
  [1.52 \times 10^7, 4.48 \times 10^7]$,
- Euclidean self-commutator departure $\mathrm{dep}^c(A) \in [0.999999, 1]$.

## Main declarations

- `Papers.arxiv_2410_20570.alPdMn_henrici_and_frobeniusDistToNormal_bounds`: uniform Henrici
  and Elsner–László Frobenius distance bounds across Sections 7.3–7.4 parameter ranges.
- `Papers.arxiv_2410_20570.alPdMn_commutatorDeparture_bounds`: $\mathrm{dep}^c(A) \in
  [0.999999, 1]$ across Sections 7.3–7.4 parameter ranges.

## Source correspondence

- `MB_DLP_PMM.tex` (`arXiv:2410.20570v1`), Sections 7.3–7.4 (lines 987–990 and 1086–1091).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20570

open Matrix Polynomial Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Exponential Bounds and Modal Characteristic Root Bounds -/

/-- Coarse bounds $3 \times 10^6 \le e^\phi \le 485165198$ for $\phi \in [15, 20]$. -/
theorem exp_bounds_of_15_le_le_20 {phi : ℝ} (h15 : 15 ≤ phi) (h20 : phi ≤ 20) :
    (3000000 : ℝ) ≤ Real.exp phi ∧ Real.exp phi ≤ (485165198 : ℝ) := by
  have hexp1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlo15 : (3000000 : ℝ) ≤ Real.exp 15 := by
    have hpow : (3000000 : ℝ) ≤ (2718281828 / 1000000000 : ℝ) ^ (15 : ℕ) := by norm_num
    have h15e : Real.exp (15 : ℝ) = Real.exp 1 ^ (15 : ℕ) := by
      rw [← Real.exp_nat_mul, mul_one]; norm_num
    rw [h15e]
    exact hpow.trans (pow_le_pow_left₀ (by norm_num) hexp1.le 15)
  have hhi20 : Real.exp 20 ≤ (485165198 : ℝ) := by
    have hpow : (2718281829 / 1000000000 : ℝ) ^ (20 : ℕ) ≤ (485165198 : ℝ) := by norm_num
    have h20e : Real.exp (20 : ℝ) = Real.exp 1 ^ (20 : ℕ) := by
      rw [← Real.exp_nat_mul, mul_one]; norm_num
    rw [h20e]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le hexp2.le 20).trans hpow
  exact ⟨hlo15.trans (Real.exp_le_exp.mpr h15), (Real.exp_le_exp.mpr h20).trans hhi20⟩

/-- Tight enclosure $178482300 \le e^{19} \le 178482302$. -/
theorem exp19_bounds_nn :
    (178482300 : ℝ) ≤ Real.exp 19 ∧ Real.exp 19 ≤ (178482302 : ℝ) := by
  have hexp1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h19e : Real.exp (19 : ℝ) = Real.exp 1 ^ (19 : ℕ) := by
    rw [← Real.exp_nat_mul, mul_one]; norm_num
  rw [h19e]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hexp1.le 19),
    (pow_le_pow_left₀ (Real.exp_pos 1).le hexp2.le 19).trans (by norm_num)⟩

private lemma frobenius_sq_quasicrystalModeBlock (c₁ c₂ c₃ rho ς : ℝ) :
    (open scoped Matrix.Norms.Frobenius in
      ‖(quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex‖ ^ 2) =
      1 + c₁ ^ 2 + (c₂ / rho) ^ 2 + (c₂ / ς) ^ 2 + c₃ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Fin.sum_univ_three, Matrix.toComplex_real, Matrix.map_apply,
    quasicrystalModeBlock_apply, Complex.normSq_ofReal, sq]
  ring

private lemma quadratic_factor_complex (B D : ℝ) (hdisc : B ^ 2 < 4 * D) :
    let s : ℝ := Real.sqrt (4 * D - B ^ 2) / 2
    let zPlus : ℂ := ⟨-B / 2, s⟩
    let zMinus : ℂ := ⟨-B / 2, -s⟩
    X ^ 2 + C (B : ℂ) * X + C (D : ℂ) = (X - C zPlus) * (X - C zMinus) := by
  dsimp only
  set s : ℝ := Real.sqrt (4 * D - B ^ 2) / 2
  set zPlus : ℂ := ⟨-B / 2, s⟩
  set zMinus : ℂ := ⟨-B / 2, -s⟩
  have hs_sq : s ^ 2 = (4 * D - B ^ 2) / 4 := by
    have h4 : Real.sqrt (4 * D - B ^ 2) ^ 2 = 4 * D - B ^ 2 := Real.sq_sqrt (by linarith)
    dsimp [s]; nlinarith
  have hsum : zPlus + zMinus = -(B : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, zPlus, zMinus]; ring
    · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, zPlus, zMinus]; ring
  have hprod : zPlus * zMinus = (D : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, zPlus, zMinus]; nlinarith
    · simp only [Complex.mul_im, Complex.ofReal_im, zPlus, zMinus]; ring
  calc X ^ 2 + C (B : ℂ) * X + C (D : ℂ)
      = X ^ 2 - C (zPlus + zMinus) * X + C (zPlus * zMinus) := by
          rw [hsum, hprod, map_neg, neg_mul, sub_neg_eq_add]
    _ = (X - C zPlus) * (X - C zMinus) := by
          simp only [map_add, map_mul]; ring

/-- Every Hurwitz-stable $3 \times 3$ modal block has a real characteristic root in $[c_3, 0]$. -/
theorem exists_modeBlock_real_root_in_Icc {c₁ c₂ c₃ rho ς : ℝ}
    (hrho : 0 < rho) (hς : 0 < ς) (hc₃ : c₃ < 0)
    (hrouth : c₂ ^ 2 / (rho * ς) < c₁ * c₃) :
    ∃ r ∈ Set.Icc c₃ 0,
      (cubicCharPoly (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (rho * ς))).eval r = 0 := by
  by_cases hc₂ : c₂ = 0
  · refine ⟨c₃, ⟨le_rfl, hc₃.le⟩, ?_⟩
    rw [eval_cubicCharPoly, hc₂]; ring
  · have hp₃ : 0 < -c₃ := neg_pos.mpr hc₃
    have hp₀ : 0 < c₁ * c₃ - c₂ ^ 2 / (rho * ς) := sub_pos.mpr hrouth
    have hpos : 0 < c₂ ^ 2 / (rho * ς) :=
      div_pos (sq_pos_of_ne_zero hc₂) (mul_pos hrho hς)
    have hlt : c₁ * c₃ - c₂ ^ 2 / (rho * ς) < (-c₃) * (-c₁) := by linarith
    obtain ⟨r, hr, hrev⟩ := cubicCharPoly_exists_real_root_in_Ioo hp₃ hp₀ hlt
    exact ⟨r, ⟨by linarith [hr.1], hr.2.le⟩, hrev⟩

private lemma modeBlock_roots_sq_sum_bounds {c₁ c₂ c₃ rho ς : ℝ}
    (hrho : 0 < rho) (hς : 0 < ς) (hc₃ : c₃ < 0)
    (hrouth : c₂ ^ 2 / (rho * ς) < c₁ * c₃)
    (hdisc : ∀ r ∈ Set.Icc c₃ 0, (r - c₃) ^ 2 < 4 * (-c₁ + r * (r - c₃))) :
    -2 * c₁ - c₃ ^ 2 / 2 ≤
        ((quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.charpoly.roots.map
          (fun z : ℂ ↦ ‖z‖ ^ 2)).sum ∧
      ((quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.charpoly.roots.map
        (fun z : ℂ ↦ ‖z‖ ^ 2)).sum ≤ c₃ ^ 2 - 2 * c₁ := by
  obtain ⟨r, hr_icc, hr_ev⟩ := exists_modeBlock_real_root_in_Icc hrho hς hc₃ hrouth
  set B : ℝ := r - c₃
  set D : ℝ := -c₁ + r * (r - c₃)
  have hBD : B ^ 2 < 4 * D := hdisc r hr_icc
  set s : ℝ := Real.sqrt (4 * D - B ^ 2) / 2
  set zPlus : ℂ := ⟨-B / 2, s⟩
  set zMinus : ℂ := ⟨-B / 2, -s⟩
  have hchar : (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.charpoly =
      (X - C (r : ℂ)) * ((X - C zPlus) * (X - C zMinus)) := by
    have hreal : (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly =
        (X - C r) * (X ^ 2 + C B * X + C D) := by
      rw [charpoly_quasicrystalModeBlock_eq_cubicCharPoly]
      have hB : -c₃ + r = B := by dsimp [B]; ring
      have hD : -c₁ + r * (-c₃ + r) = D := by dsimp [D]; ring
      rw [← hB, ← hD]
      exact cubicCharPoly_factor (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (rho * ς)) r hr_ev
    have hof : (Complex.ofReal : ℝ → ℂ) = algebraMap ℝ ℂ := rfl
    rw [Matrix.toComplex_real, hof, Matrix.charpoly_map, hreal, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_add,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C]
    exact congrArg ((X - C (r : ℂ)) * ·) (quadratic_factor_complex B D hBD)
  have hroots : (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.charpoly.roots =
      {(r : ℂ), zPlus, zMinus} := by
    rw [hchar, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _)
        (X_sub_C_ne_zero _))),
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    rfl
  have hz_sq : ‖zPlus‖ ^ 2 = D ∧ ‖zMinus‖ ^ 2 = D := by
    have hs_sq : Real.sqrt (4 * D - B ^ 2) ^ 2 = 4 * D - B ^ 2 := Real.sq_sqrt (by linarith)
    constructor <;> rw [Complex.sq_norm, Complex.normSq_apply] <;> dsimp [zPlus, zMinus, s] <;>
      nlinarith
  have hsum : ((quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.charpoly.roots.map
      (fun z : ℂ ↦ ‖z‖ ^ 2)).sum = r ^ 2 + 2 * D := by
    rw [hroots]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      hz_sq.1, hz_sq.2]
    ring
  rw [hsum]
  rcases hr_icc with ⟨hr_lo, hr_hi⟩
  have hr2 : r ^ 2 ≤ c₃ ^ 2 := by nlinarith
  have hprod_le : r * (r - c₃) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr_hi (sub_nonneg.mpr hr_lo)
  have hquad_ge : -(c₃ ^ 2) ≤ 4 * (r * (r - c₃)) := by nlinarith [sq_nonneg (2 * r - c₃)]
  exact ⟨by dsimp [D]; linarith [sq_nonneg r], by dsimp [D]; linarith⟩

/-! ### Unitary Conjugation, Reindexing, and Block Norms -/

private lemma frobenius_norm_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (open scoped Matrix.Norms.Frobenius in ‖Matrix.reindex e e M‖ = ‖M‖) := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.symm.sum_comp]

private lemma frobenius_norm_sq_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A₁ : Matrix ι ι ℂ) (A₂ : Matrix κ κ ℂ) :
    (open scoped Matrix.Norms.Frobenius in
      ‖Matrix.fromBlocks A₁ 0 0 A₂‖ ^ 2 = ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  simp only [Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Complex.normSq_zero, Finset.sum_const_zero,
    add_zero, zero_add]

private lemma frobeniusDistToNormal_le_half_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M.frobeniusDistToNormal ≤ (open scoped Matrix.Norms.Frobenius in ‖M - Mᴴ‖ / 2) := by
  open scoped Matrix.Norms.Frobenius in
  let N : Matrix ι ι ℂ := (1 / 2 : ℂ) • (M + Mᴴ)
  have hN_herm : N.IsHermitian := by
    ext i j
    simp only [N, conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', star_add, RCLike.star_def, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  have hN_norm : IsStarNormal N :=
    ⟨by rw [Commute, SemiconjBy, star_eq_conjTranspose, hN_herm.eq]⟩
  have hdiff : M - N = (1 / 2 : ℂ) • (M - Mᴴ) := by
    ext i j; simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  refine (M.frobeniusDistToNormal_le_of_isStarNormal hN_norm).trans ?_
  rw [hdiff, norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_div, inv_mul_eq_div]

private lemma l2_opNorm_reindex_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α ≃ β) (A : Matrix α α ℂ) :
    ‖Matrix.reindex f f A‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex f f A)).opNorm_le_bound (norm_nonneg A)
    fun x ↦ ?_
  let y : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i ↦ x.ofLp (f i))
  have hny : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact f.sum_comp fun k ↦ ‖x.ofLp k‖ ^ 2
  have hact : ‖toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex f f A) x‖ =
      ‖toEuclideanCLM (𝕜 := ℂ) A y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← f.sum_comp fun b ↦ ‖(toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex f f A) x).ofLp b‖ ^ 2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpt : (toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex f f A) x).ofLp (f a) =
        (toEuclideanCLM (𝕜 := ℂ) A y).ofLp a := by
      change ((Matrix.reindex f f A) *ᵥ x.ofLp) (f a) = (A *ᵥ y.ofLp) a
      simp only [mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, y]
      rw [← f.sum_comp]
      exact Finset.sum_congr rfl fun b _ ↦ by simp only [Equiv.symm_apply_apply]
    rw [hpt]
  calc ‖toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex f f A) x‖
      = ‖toEuclideanCLM (𝕜 := ℂ) A y‖ := hact
    _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) A‖ * ‖y‖ := (toEuclideanCLM (𝕜 := ℂ) A).le_opNorm y
    _ = ‖A‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hny]

/-- Reindexing rows and columns by a bijection preserves the Euclidean operator $2$-norm. -/
theorem l2_opNorm_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  have hge := l2_opNorm_reindex_le e.symm (Matrix.reindex e e M)
  have hinv : Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rw [hinv] at hge
  exact le_antisymm (l2_opNorm_reindex_le e M) hge

private lemma selfCommutator_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (Matrix.reindex e e M).selfCommutator = Matrix.reindex e e M.selfCommutator := by
  ext i j
  simp only [Matrix.selfCommutator_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp]

private lemma commutatorDeparture_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (Matrix.reindex e e M).commutatorDeparture = M.commutatorDeparture := by
  rw [Matrix.commutatorDeparture_def, Matrix.commutatorDeparture_def,
    selfCommutator_reindex, l2_opNorm_reindex, l2_opNorm_reindex]

/-- The Euclidean operator $2$-norm of a block-diagonal matrix is at most the maximum of its block
norms. -/
theorem l2_opNorm_fromBlocks_zero_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M₁ : Matrix ι ι ℂ) (M₂ : Matrix κ κ ℂ) :
    ‖Matrix.fromBlocks M₁ 0 0 M₂‖ ≤ max ‖M₁‖ ‖M₂‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (toEuclideanCLM (𝕜 := ℂ) (Matrix.fromBlocks M₁ 0 0 M₂)).opNorm_le_bound
    (le_trans (norm_nonneg _) (le_max_left _ _)) fun x ↦ ?_
  let x₁ : EuclideanSpace ℂ ι := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
  let x₂ : EuclideanSpace ℂ κ := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
  have hx_sq : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂]
  have hact_sq : ‖toEuclideanCLM (𝕜 := ℂ) (Matrix.fromBlocks M₁ 0 0 M₂) x‖ ^ 2 =
      ‖toEuclideanCLM (𝕜 := ℂ) M₁ x₁‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℂ) M₂ x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · change ‖((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ x.ofLp) (.inl i)‖ ^ 2 =
        ‖(M₁ *ᵥ x₁.ofLp) i‖ ^ 2
      rw [Matrix.fromBlocks_mulVec]; simp [x₁]
    · change ‖((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ x.ofLp) (.inr i)‖ ^ 2 =
        ‖(M₂ *ᵥ x₂.ofLp) i‖ ^ 2
      rw [Matrix.fromBlocks_mulVec]; simp [x₂]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h1 : ‖toEuclideanCLM (𝕜 := ℂ) M₁ x₁‖ ≤ max ‖M₁‖ ‖M₂‖ * ‖x₁‖ :=
    ((toEuclideanCLM (𝕜 := ℂ) M₁).le_opNorm x₁).trans <|
      mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) M₁).symm ▸ le_max_left _ _) (norm_nonneg _)
  have h2 : ‖toEuclideanCLM (𝕜 := ℂ) M₂ x₂‖ ≤ max ‖M₁‖ ‖M₂‖ * ‖x₂‖ :=
    ((toEuclideanCLM (𝕜 := ℂ) M₂).le_opNorm x₂).trans <|
      mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) M₂).symm ▸ le_max_right _ _) (norm_nonneg _)
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [hact_sq, mul_pow, ← hx_sq]
  nlinarith [sq_nonneg (max ‖M₁‖ ‖M₂‖)]

private lemma toComplex_reindex {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (Matrix.reindex e e M).toComplex = Matrix.reindex e e M.toComplex := by
  ext i j; simp [Matrix.toComplex_real, Matrix.reindex_apply]

private lemma reindex_conjTranspose {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (Matrix.reindex e e M)ᴴ = Matrix.reindex e e Mᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma reindex_sub {ι κ : Type*} (e : ι ≃ κ) (M N : Matrix ι ι ℂ) :
    Matrix.reindex e e (M - N) = Matrix.reindex e e M - Matrix.reindex e e N := by
  ext i j; simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma modeBlock_skew_frobenius_sq (a₁ a₂ a₃ rho ς : ℝ) :
    (open scoped Matrix.Norms.Frobenius in
      ‖(quasicrystalModeBlock a₁ a₂ a₃ rho ς).toComplex -
        (quasicrystalModeBlock a₁ a₂ a₃ rho ς).toComplexᴴ‖ ^ 2 =
      2 * ((1 - a₁) ^ 2 + (a₂ / rho) ^ 2 + (a₂ / ς) ^ 2)) := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.toComplex_real, Matrix.map_apply, quasicrystalModeBlock_apply,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
  ring

private lemma fromBlocks_sub_conjTranspose {ι κ : Type*} (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    Matrix.fromBlocks X 0 0 Y - (Matrix.fromBlocks X 0 0 Y)ᴴ =
      Matrix.fromBlocks (X - Xᴴ) 0 0 (Y - Yᴴ) := by
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

/-- Unitary block-diagonalization of the complexified SI Al-Pd-Mn $9 \times 9$ evolution matrix
into one longitudinal and two transverse $3 \times 3$ modal blocks. -/
theorem alPdMn_unitary_conj_block {chiGPa k0GPa ς : ℝ} {n : Vec3} (hn : ‖n‖ = 1) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    let M_L := quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100))
      (-((10 ^ 9 : ℝ) * chiGPa)) (-((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς) 5100 ς
    let M_T := quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100))
      (-((10 ^ 9 : ℝ) * chiGPa)) (-((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς) 5100 ς
    let uQ : unitaryGroup Idx9 ℂ :=
      ⟨(unitVecOrthogonalFrame9 hn).toComplex,
        unitVecOrthogonalFrame9_toComplex_mem_unitaryGroup hn⟩
    Matrix.reindex idx9BlockEquiv idx9BlockEquiv
        (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ)) =
      Matrix.fromBlocks M_L.toComplex 0 0 (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex) := by
  dsimp only
  have hconj := waveMatrix9Complete_orth_conj_blockDiag
    ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
    ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0 ((10 ^ 9 : ℝ) * k0GPa)
    5100 ς 1 hn
  have hA : alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n =
      waveMatrix9Complete ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
        ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0 ((10 ^ 9 : ℝ) * k0GPa)
        5100 ς 1 n := by
    rw [alPdMnWaveMatrix9Complete_def]
    simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma,
      alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_k0, alPdMnRho_eq, mul_zero]
  rw [hA]
  have hstar : star (unitVecOrthogonalFrame9 hn).toComplex =
      (unitVecOrthogonalFrame9 hn)ᵀ.toComplex := by
    ext i j; simp [Matrix.toComplex_real]
  rw [hstar, ← Matrix.toComplex_mul, ← Matrix.toComplex_mul, ← toComplex_reindex, hconj]
  have hML : quasicrystalModeBlock (-1 ^ 2 * (((10 ^ 9 : ℝ) * 85 + 2 * ((10 ^ 9 : ℝ) * 65)) /
      5100)) (-1 ^ 2 * ((10 ^ 9 : ℝ) * chiGPa + 0))
      (-1 ^ 2 * (((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * (198 / 10000) +
        (10 ^ 9 : ℝ) * k0GPa / 1 ^ 2) / ς)) 5100 ς =
      quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
        (-((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς) 5100 ς := by
    congr 1 <;> ring
  have hMT : quasicrystalModeBlock (-1 ^ 2 * ((10 ^ 9 : ℝ) * 65 / 5100))
      (-1 ^ 2 * ((10 ^ 9 : ℝ) * chiGPa))
      (-1 ^ 2 * (((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * k0GPa / 1 ^ 2) / ς)) 5100 ς =
      quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
        (-((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς) 5100 ς := by
    congr 1 <;> ring
  rw [hML, hMT]
  ext (i | (i | i)) (j | (j | j)) <;> simp [Matrix.fromBlocks, Matrix.toComplex_real]

/-- Complex characteristic polynomial splitting of the SI Al-Pd-Mn $9 \times 9$ evolution matrix
into one longitudinal and two transverse $3 \times 3$ modal cubics. -/
theorem alPdMn_charpoly_split {chiGPa k0GPa ς : ℝ} {n : Vec3} (hn : ‖n‖ = 1) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    let M_L := quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100))
      (-((10 ^ 9 : ℝ) * chiGPa)) (-((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς) 5100 ς
    let M_T := quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100))
      (-((10 ^ 9 : ℝ) * chiGPa)) (-((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς) 5100 ς
    A.toComplex.charpoly = M_L.toComplex.charpoly * M_T.toComplex.charpoly ^ 2 := by
  dsimp only
  have hsp := (waveMatrix9Complete_spectral_and_pseudospectrum_split
    ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
    ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0 ((10 ^ 9 : ℝ) * k0GPa)
    5100 ς 1 hn 1).1
  have hA : alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n =
      waveMatrix9Complete ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
        ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0 ((10 ^ 9 : ℝ) * k0GPa)
        5100 ς 1 n := by
    rw [alPdMnWaveMatrix9Complete_def]
    simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma,
      alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_k0, alPdMnRho_eq, mul_zero]
  rw [hA]
  have hreal : (waveMatrix9Complete ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65)
      ((10 ^ 9 : ℝ) * (44 / 1000)) ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0
      ((10 ^ 9 : ℝ) * k0GPa) 5100 ς 1 n).charpoly =
      (quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
        (-((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς) 5100 ς).charpoly *
      (quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
        (-((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς) 5100 ς).charpoly ^ 2 := by
    rw [hsp]
    congr 1
    · congr 2 <;> ring
    · congr 3 <;> ring
  have hof : (Complex.ofReal : ℝ → ℂ) = algebraMap ℝ ℂ := rfl
  rw [Matrix.toComplex_real, Matrix.toComplex_real, Matrix.toComplex_real, hof,
    Matrix.charpoly_map, Matrix.charpoly_map, Matrix.charpoly_map,
    hreal, Polynomial.map_mul, Polynomial.map_pow]

/-! ### Henrici Departure, Frobenius Distance to Normal, and Commutator Departure -/

private lemma alPdMn_frobeniusDistToNormal_le
    {chiGPa ς c₃L c₃T : ℝ} (hchi0 : 0 ≤ chiGPa) (hchi1 : chiGPa ≤ 3 / 2)
    (hς_pos : 0 < ς) (hς_lo : (3000000 : ℝ) ≤ ς)
    {A : Mat9} {uQ : unitaryGroup Idx9 ℂ}
    (hB : Matrix.reindex idx9BlockEquiv idx9BlockEquiv
      (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ)) =
      Matrix.fromBlocks
        (quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
          c₃L 5100 ς).toComplex 0 0
        (Matrix.fromBlocks
          (quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
            c₃T 5100 ς).toComplex 0 0
          (quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
            c₃T 5100 ς).toComplex)) :
    A.toComplex.frobeniusDistToNormal ≤ (44800000 : ℝ) := by
  let c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
  let c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
  let c₂ : ℝ := -((10 ^ 9 : ℝ) * chiGPa)
  let M_L := quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
  let M_T := quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
  let B : Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) ℂ :=
    Matrix.fromBlocks M_L.toComplex 0 0 (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex)
  have hB' : Matrix.reindex idx9BlockEquiv idx9BlockEquiv
      (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ)) = B := hB
  refine (frobeniusDistToNormal_le_half_skew A.toComplex).trans ?_
  open scoped Matrix.Norms.Frobenius in
  have hconj_sub : Matrix.reindex idx9BlockEquiv idx9BlockEquiv
      (star (uQ : Matrix Idx9 Idx9 ℂ) * (A.toComplex - A.toComplexᴴ) *
        (uQ : Matrix Idx9 Idx9 ℂ)) = B - Bᴴ := by
    have hB_star : Matrix.reindex idx9BlockEquiv idx9BlockEquiv
        (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplexᴴ * (uQ : Matrix Idx9 Idx9 ℂ)) = Bᴴ := by
      rw [← hB', reindex_conjTranspose]
      congr 1
      simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, reindex_sub, hB', hB_star]
  have hB_skew_sq : ‖B - Bᴴ‖ ^ 2 =
      2 * ((1 - c₁L) ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2) +
        4 * ((1 - c₁T) ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2) := by
    have hB_eq : B - Bᴴ = Matrix.fromBlocks (M_L.toComplex - M_L.toComplexᴴ) 0 0
        (Matrix.fromBlocks (M_T.toComplex - M_T.toComplexᴴ) 0 0
          (M_T.toComplex - M_T.toComplexᴴ)) := by
      dsimp only [B]
      rw [fromBlocks_sub_conjTranspose, fromBlocks_sub_conjTranspose]
    rw [hB_eq, frobenius_norm_sq_fromBlocks_zero, frobenius_norm_sq_fromBlocks_zero,
      modeBlock_skew_frobenius_sq c₁L c₂ c₃L 5100 ς,
      modeBlock_skew_frobenius_sq c₁T c₂ c₃T 5100 ς]
    ring
  have hnorm_eq : ‖A.toComplex - A.toComplexᴴ‖ ^ 2 = ‖B - Bᴴ‖ ^ 2 := by
    rw [← hconj_sub, frobenius_norm_reindex]
    have hconj := Matrix.frobenius_norm_sq_conj_unitary (uQ : Matrix Idx9 Idx9 ℂ)
      (A.toComplex - A.toComplexᴴ) uQ.2
    simpa only [Matrix.star_eq_conjTranspose] using hconj.symm
  have hdiff_le : (‖A.toComplex - A.toComplexᴴ‖ / 2) ^ 2 ≤ (44800000 : ℝ) ^ 2 := by
    rw [div_pow, hnorm_eq, hB_skew_sq]
    have hcr : (c₂ / 5100) ^ 2 ≤ (((10 ^ 9 : ℝ) * (3 / 2)) / 5100) ^ 2 := by
      dsimp [c₂]; nlinarith only [hchi0, hchi1]
    have hcς : (c₂ / ς) ^ 2 ≤ (((10 ^ 9 : ℝ) * (3 / 2)) / 3000000) ^ 2 := by
      have h1 : |c₂ / ς| ≤ ((10 ^ 9 : ℝ) * (3 / 2)) / 3000000 := by
        rw [abs_div, abs_of_pos hς_pos]
        dsimp [c₂]; rw [abs_neg, abs_of_nonneg (by positivity)]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hchi1 (by positivity))
          (by positivity) hς_lo
      rw [← sq_abs (c₂ / ς)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    dsimp [c₁L, c₁T] at hcr hcς ⊢
    linarith only [hcr, hcς]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hdiff_le

/-- Uniform Henrici departure from normality and Elsner–László Frobenius distance bounds across
Sections 7.3–7.4 (`MB_DLP_PMM.tex`, lines 987–990 and 1086–1091): for all
$\chi \in [0, 1.5]\ \mathrm{GPa}$, $k_0 \in [0, 1]\ \mathrm{GPa/m^2}$, $\phi \in [15, 20]$,
and unit direction `‖n‖ = 1`, `henriciDeparture ∈ [4.584 × 10⁷, 4.586 × 10⁷]` and
`frobeniusDistToNormal ∈ [1.52 × 10⁷, 4.48 × 10⁷]`. -/
theorem alPdMn_henrici_and_frobeniusDistToNormal_bounds
    {chiGPa k0GPa phi : ℝ} (hchi0 : 0 ≤ chiGPa) (hchi1 : chiGPa ≤ 3 / 2)
    (hk00 : 0 ≤ k0GPa) (hk01 : k0GPa ≤ 1) (hphi15 : 15 ≤ phi) (hphi20 : phi ≤ 20)
    {n : Vec3} (hn : ‖n‖ = 1) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa (Real.exp phi) 1 n
    (45840000 : ℝ) ≤ A.toComplex.henriciDeparture ∧
      A.toComplex.henriciDeparture ≤ (45860000 : ℝ) ∧
      (15200000 : ℝ) ≤ A.toComplex.frobeniusDistToNormal ∧
      A.toComplex.frobeniusDistToNormal ≤ (44800000 : ℝ) := by
  dsimp only
  set ς := Real.exp phi
  have hς_pos : 0 < ς := Real.exp_pos phi
  obtain ⟨hς_lo, _⟩ := exp_bounds_of_15_le_le_20 hphi15 hphi20
  set A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
  set c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
  set c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
  set c₂ : ℝ := -((10 ^ 9 : ℝ) * chiGPa)
  set c₃L : ℝ := -((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς
  set c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς
  set M_L := quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
  set M_T := quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
  set uQ : unitaryGroup Idx9 ℂ :=
    ⟨(unitVecOrthogonalFrame9 hn).toComplex, unitVecOrthogonalFrame9_toComplex_mem_unitaryGroup hn⟩
  set B : Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) ℂ :=
    Matrix.fromBlocks M_L.toComplex 0 0 (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex)
  have hB : Matrix.reindex idx9BlockEquiv idx9BlockEquiv
      (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ)) = B :=
    alPdMn_unitary_conj_block hn
  have hfrob_A : (open scoped Matrix.Norms.Frobenius in
      ‖A.toComplex‖ ^ 2 = ‖M_L.toComplex‖ ^ 2 + 2 * ‖M_T.toComplex‖ ^ 2) := by
    open scoped Matrix.Norms.Frobenius in
    have h1 : ‖A.toComplex‖ ^ 2 = ‖B‖ ^ 2 := by
      rw [← hB, frobenius_norm_reindex]
      have hconj := Matrix.frobenius_norm_sq_conj_unitary (uQ : Matrix Idx9 Idx9 ℂ) A.toComplex uQ.2
      simpa only [Matrix.star_eq_conjTranspose] using hconj.symm
    rw [h1]
    have h2 := frobenius_norm_sq_fromBlocks_zero M_L.toComplex
      (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex)
    have h3 := frobenius_norm_sq_fromBlocks_zero M_T.toComplex M_T.toComplex
    change ‖B‖ ^ 2 = _
    linarith
  have hc₂_bd : c₂ ^ 2 ≤ ((10 ^ 9 : ℝ) * (3 / 2)) ^ 2 := by
    dsimp [c₂]; nlinarith
  have hc₃L_neg : c₃L < 0 := by dsimp [c₃L]; rw [neg_div, neg_lt_zero]; positivity
  have hc₃T_neg : c₃T < 0 := by dsimp [c₃T]; rw [neg_div, neg_lt_zero]; positivity
  have hc₃L_lo : (-360 : ℝ) ≤ c₃L := by
    dsimp [c₃L]; rw [neg_div, le_neg, div_le_iff₀ hς_pos]; nlinarith
  have hc₃T_lo : (-360 : ℝ) ≤ c₃T := by
    dsimp [c₃T]; rw [neg_div, le_neg, div_le_iff₀ hς_pos]; nlinarith
  have hc₃L_sq : c₃L ^ 2 ≤ 360 ^ 2 := by nlinarith
  have hc₃T_sq : c₃T ^ 2 ≤ 360 ^ 2 := by nlinarith
  have hrouthL : c₂ ^ 2 / (5100 * ς) < c₁L * c₃L := by
    have hnum : (10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100 <
        ((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 0)) := by norm_num
    have h1 : c₂ ^ 2 / (5100 * ς) ≤ ((10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100) / ς := by
      rw [show ((10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100) / ς =
        ((10 ^ 9 : ℝ) * (3 / 2)) ^ 2 / (5100 * ς) by ring]
      exact div_le_div_of_nonneg_right hc₂_bd (mul_pos (by norm_num) hς_pos).le
    have h2 : (((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 0))) / ς ≤
        c₁L * c₃L := by
      rw [show c₁L * c₃L =
          (((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa))) / ς by
        dsimp [c₁L, c₃L]; ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hς_pos.le
    exact h1.trans_lt ((div_lt_div_of_pos_right hnum hς_pos).trans_le h2)
  have hrouthT : c₂ ^ 2 / (5100 * ς) < c₁T * c₃T := by
    have hnum : (10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100 <
        ((10 ^ 9 : ℝ) * 65 / 5100) * ((10 ^ 9 : ℝ) * (44 / 1000 + 0)) := by norm_num
    have h1 : c₂ ^ 2 / (5100 * ς) ≤ ((10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100) / ς := by
      rw [show ((10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100) / ς =
        ((10 ^ 9 : ℝ) * (3 / 2)) ^ 2 / (5100 * ς) by ring]
      exact div_le_div_of_nonneg_right hc₂_bd (mul_pos (by norm_num) hς_pos).le
    have h2 : (((10 ^ 9 : ℝ) * 65 / 5100) * ((10 ^ 9 : ℝ) * (44 / 1000 + 0))) / ς ≤
        c₁T * c₃T := by
      rw [show c₁T * c₃T =
          (((10 ^ 9 : ℝ) * 65 / 5100) * ((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa))) / ς by
        dsimp [c₁T, c₃T]; ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hς_pos.le
    exact h1.trans_lt ((div_lt_div_of_pos_right hnum hς_pos).trans_le h2)
  have hdiscL : ∀ r ∈ Set.Icc c₃L 0, (r - c₃L) ^ 2 < 4 * (-c₁L + r * (r - c₃L)) := by
    rintro r ⟨hr0, hr1⟩
    have h1 : (r - c₃L) ^ 2 ≤ c₃L ^ 2 := by nlinarith
    have h2 : -(c₃L ^ 2) ≤ 4 * (r * (r - c₃L)) := by nlinarith [sq_nonneg (2 * r - c₃L)]
    dsimp [c₁L] at *; linarith
  have hdiscT : ∀ r ∈ Set.Icc c₃T 0, (r - c₃T) ^ 2 < 4 * (-c₁T + r * (r - c₃T)) := by
    rintro r ⟨hr0, hr1⟩
    have h1 : (r - c₃T) ^ 2 ≤ c₃T ^ 2 := by nlinarith
    have h2 : -(c₃T ^ 2) ≤ 4 * (r * (r - c₃T)) := by nlinarith [sq_nonneg (2 * r - c₃T)]
    dsimp [c₁T] at *; linarith
  obtain ⟨hRL_lo, hRL_hi⟩ := modeBlock_roots_sq_sum_bounds (by norm_num) hς_pos
    hc₃L_neg hrouthL hdiscL
  obtain ⟨hRT_lo, hRT_hi⟩ := modeBlock_roots_sq_sum_bounds (by norm_num) hς_pos
    hc₃T_neg hrouthT hdiscT
  have hroots_A : (A.toComplex.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
      (M_L.toComplex.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum +
      2 * (M_T.toComplex.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := by
    have hcp : A.toComplex.charpoly = M_L.toComplex.charpoly * M_T.toComplex.charpoly ^ 2 :=
      alPdMn_charpoly_split hn
    have hmL : M_L.toComplex.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hmT : M_T.toComplex.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    rw [hcp, sq, roots_mul (mul_ne_zero hmL (mul_ne_zero hmT hmT)),
      roots_mul (mul_ne_zero hmT hmT)]
    simp only [Multiset.map_add, Multiset.sum_add]; ring
  have hfrob_lo : (3 + c₁L ^ 2 + 2 * c₁T ^ 2 : ℝ) ≤
      (open scoped Matrix.Norms.Frobenius in ‖A.toComplex‖ ^ 2) := by
    rw [hfrob_A, frobenius_sq_quasicrystalModeBlock, frobenius_sq_quasicrystalModeBlock]
    nlinarith [sq_nonneg (c₂ / 5100), sq_nonneg (c₂ / ς), sq_nonneg c₃L, sq_nonneg c₃T]
  have hfrob_hi : (open scoped Matrix.Norms.Frobenius in ‖A.toComplex‖ ^ 2) ≤
      3 + c₁L ^ 2 + 2 * c₁T ^ 2 +
        3 * ((((10 ^ 9 : ℝ) * (3 / 2)) / 5100) ^ 2 + (((10 ^ 9 : ℝ) * (3 / 2)) / 3000000) ^ 2) +
        360 ^ 2 + 2 * 360 ^ 2 := by
    rw [hfrob_A, frobenius_sq_quasicrystalModeBlock, frobenius_sq_quasicrystalModeBlock]
    have hcr : (c₂ / 5100) ^ 2 ≤ (((10 ^ 9 : ℝ) * (3 / 2)) / 5100) ^ 2 := by
      dsimp [c₂]; nlinarith
    have hcς : (c₂ / ς) ^ 2 ≤ (((10 ^ 9 : ℝ) * (3 / 2)) / 3000000) ^ 2 := by
      have h1 : |c₂ / ς| ≤ ((10 ^ 9 : ℝ) * (3 / 2)) / 3000000 := by
        rw [abs_div, abs_of_pos hς_pos]
        dsimp [c₂]; rw [abs_neg, abs_of_nonneg (by positivity)]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hchi1 (by positivity))
          (by positivity) hς_lo
      rw [← sq_abs (c₂ / ς)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hhen_eq := A.toComplex.henriciDeparture_eq_sqrt_frobenius_sub_roots
  have hhen_lo : (45840000 : ℝ) ≤ A.toComplex.henriciDeparture := by
    rw [hhen_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 45840000)]
    refine Real.sqrt_le_sqrt ?_
    rw [hroots_A]
    have hRL' : (M_L.toComplex.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum ≤
        c₃L ^ 2 - 2 * c₁L := hRL_hi
    have hRT' : (M_T.toComplex.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum ≤
        c₃T ^ 2 - 2 * c₁T := hRT_hi
    have hnum : (45840000 : ℝ) ^ 2 + (c₃L ^ 2 - 2 * c₁L) + 2 * (c₃T ^ 2 - 2 * c₁T) ≤
        3 + c₁L ^ 2 + 2 * c₁T ^ 2 := by
      dsimp [c₁L, c₁T]; linarith only [hc₃L_sq, hc₃T_sq]
    linarith only [hfrob_lo, hRL', hRT', hnum]
  have hhen_hi : A.toComplex.henriciDeparture ≤ (45860000 : ℝ) := by
    rw [hhen_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 45860000)]
    refine Real.sqrt_le_sqrt ?_
    rw [hroots_A]
    have hRL' : -2 * c₁L - c₃L ^ 2 / 2 ≤
        (M_L.toComplex.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := hRL_lo
    have hRT' : -2 * c₁T - c₃T ^ 2 / 2 ≤
        (M_T.toComplex.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := hRT_lo
    have hnum : 3 + c₁L ^ 2 + 2 * c₁T ^ 2 +
        3 * ((((10 ^ 9 : ℝ) * (3 / 2)) / 5100) ^ 2 +
          (((10 ^ 9 : ℝ) * (3 / 2)) / 3000000) ^ 2) + 360 ^ 2 + 2 * 360 ^ 2 -
        (-2 * c₁L - c₃L ^ 2 / 2) - 2 * (-2 * c₁T - c₃T ^ 2 / 2) ≤ (45860000 : ℝ) ^ 2 := by
      dsimp [c₁L, c₁T]; linarith only [hc₃L_sq, hc₃T_sq]
    linarith only [hfrob_hi, hRL', hRT', hnum]
  have hdist_lo : (15200000 : ℝ) ≤ A.toComplex.frobeniusDistToNormal := by
    have hdiv := A.toComplex.div_sqrt_card_henriciDeparture_le_frobeniusDistToNormal
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at hdiv
    have h9 : Real.sqrt ((3 + 3 + 3 : ℕ) : ℝ) = 3 := by
      rw [show ((3 + 3 + 3 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9] at hdiv
    linarith only [hdiv, hhen_lo]
  exact ⟨hhen_lo, hhen_hi, hdist_lo,
    alPdMn_frobeniusDistToNormal_le hchi0 hchi1 hς_pos hς_lo hB⟩

/-- Uniform Euclidean operator-norm commutator departure $\mathrm{dep}^c(A) \in [0.999999, 1]$
across Sections 7.3–7.4 parameter ranges (`MB_DLP_PMM.tex`, lines 987–990 and 1086–1091). -/
theorem alPdMn_commutatorDeparture_bounds
    {chiGPa k0GPa phi : ℝ} (hchi0 : 0 ≤ chiGPa) (hchi1 : chiGPa ≤ 3 / 2)
    (hk00 : 0 ≤ k0GPa) (hk01 : k0GPa ≤ 1) (hphi15 : 15 ≤ phi) (hphi20 : phi ≤ 20)
    {n : Vec3} (hn : ‖n‖ = 1) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa (Real.exp phi) 1 n
    (0.999999 : ℝ) ≤ A.toComplex.commutatorDeparture ∧
      A.toComplex.commutatorDeparture ≤ 1 := by
  dsimp only
  set ς := Real.exp phi
  have hς_pos : 0 < ς := Real.exp_pos phi
  obtain ⟨hς_lo, _⟩ := exp_bounds_of_15_le_le_20 hphi15 hphi20
  set A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
  set c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
  set c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
  set c₂ : ℝ := -((10 ^ 9 : ℝ) * chiGPa)
  set c₃L : ℝ := -((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς
  set c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς
  set M_L := quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
  set M_T := quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
  set uQ : unitaryGroup Idx9 ℂ :=
    ⟨(unitVecOrthogonalFrame9 hn).toComplex, unitVecOrthogonalFrame9_toComplex_mem_unitaryGroup hn⟩
  set B : Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) ℂ :=
    Matrix.fromBlocks M_L.toComplex 0 0 (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex)
  have hB : Matrix.reindex idx9BlockEquiv idx9BlockEquiv
      (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ)) = B :=
    alPdMn_unitary_conj_block hn
  have hcomm_eq : A.toComplex.commutatorDeparture = B.commutatorDeparture := by
    rw [← Matrix.commutatorDeparture_conj_unitary uQ.2 A.toComplex,
      ← commutatorDeparture_reindex idx9BlockEquiv, hB]
  rw [hcomm_eq]
  refine ⟨?_, B.commutatorDeparture_le_one⟩
  have hfrobL_le : ‖M_L.toComplex‖ ≤
      Real.sqrt (1 + c₁L ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2 + c₃L ^ 2) := by
    have h := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul M_L.toComplex).1
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖M_L.toComplex i j‖ ^ 2 =
        1 + c₁L ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2 + c₃L ^ 2 := by
      simpa only [Matrix.frobenius_norm_sq_eq_sum_normSq, Complex.sq_norm] using
        frobenius_sq_quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
    rwa [hsum] at h
  have hfrobT_le : ‖M_T.toComplex‖ ≤
      Real.sqrt (1 + c₁L ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2 + c₃L ^ 2) := by
    have h := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul M_T.toComplex).1
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖M_T.toComplex i j‖ ^ 2 =
        1 + c₁T ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2 + c₃T ^ 2 := by
      simpa only [Matrix.frobenius_norm_sq_eq_sum_normSq, Complex.sq_norm] using
        frobenius_sq_quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
    have hc1 : c₁T ^ 2 ≤ c₁L ^ 2 := by dsimp [c₁T, c₁L]; norm_num
    have hc3 : c₃T ^ 2 ≤ c₃L ^ 2 := by
      have hc3_nonneg : -c₃T ≤ -c₃L := by
        dsimp [c₃T, c₃L]; rw [neg_div, neg_neg, neg_div, neg_neg]
        exact div_le_div_of_nonneg_right (by linarith) hς_pos.le
      have hnnT : 0 ≤ -c₃T := by dsimp [c₃T]; rw [neg_div, neg_neg]; positivity
      nlinarith
    exact h.trans (Real.sqrt_le_sqrt (by rw [hsum]; linarith))
  have hB_norm_sq : ‖B‖ ^ 2 ≤ 1 + c₁L ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2 + c₃L ^ 2 := by
    have h1 := l2_opNorm_fromBlocks_zero_le M_L.toComplex
      (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex)
    have h2 := l2_opNorm_fromBlocks_zero_le M_T.toComplex M_T.toComplex
    rw [max_self] at h2
    have hB_le : ‖B‖ ≤ Real.sqrt (1 + c₁L ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2 + c₃L ^ 2) :=
      h1.trans (max_le hfrobL_le (h2.trans hfrobT_le))
    have hnn : 0 ≤ 1 + c₁L ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2 + c₃L ^ 2 := by positivity
    exact (pow_le_pow_left₀ (norm_nonneg _) hB_le 2).trans_eq (Real.sq_sqrt hnn)
  have hsc11 : (B.selfCommutator) (.inl 1) (.inl 1) =
      (((1 : ℝ) - (c₁L ^ 2 + (c₂ / 5100) ^ 2) : ℝ) : ℂ) := by
    rw [Matrix.selfCommutator_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [B, Fintype.sum_sum_type, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_three, Matrix.toComplex_real,
      Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, quasicrystalModeBlock_apply, M_L]
    push_cast; ring
  have hsc_ge : c₁L ^ 2 + (c₂ / 5100) ^ 2 - 1 ≤ ‖B.selfCommutator‖ := by
    have h := Matrix.norm_apply_le_l2_opNorm B.selfCommutator (.inl 1) (.inl 1)
    rw [hsc11, Complex.norm_real,
      Real.norm_of_nonpos (by dsimp [c₁L]; nlinarith [sq_nonneg (c₂ / 5100)])] at h
    linarith
  have hB_pos : 0 < ‖B‖ ^ 2 := by
    have h1 : (1 : ℝ) ≤ ‖B‖ := by
      have h := Matrix.norm_apply_le_l2_opNorm B (.inl 0) (.inl 1)
      simpa [B, M_L, quasicrystalModeBlock_apply] using h
    positivity
  rw [Matrix.commutatorDeparture_def, le_div_iff₀ hB_pos]
  have hc₂_bd : (c₂ / ς) ^ 2 ≤ (((10 ^ 9 : ℝ) * (3 / 2)) / 3000000) ^ 2 := by
    have h1 : |c₂ / ς| ≤ ((10 ^ 9 : ℝ) * (3 / 2)) / 3000000 := by
      rw [abs_div, abs_of_pos hς_pos]
      dsimp [c₂]; rw [abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hς_lo
    rw [← sq_abs (c₂ / ς)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hc₃_bd : c₃L ^ 2 ≤ (((10 ^ 9 : ℝ) * (638 / 10000 + 1)) / 3000000) ^ 2 := by
    have h1 : |c₃L| ≤ ((10 ^ 9 : ℝ) * (638 / 10000 + 1)) / 3000000 := by
      rw [abs_of_neg (by dsimp [c₃L]; rw [neg_div, neg_lt_zero]; positivity)]
      dsimp [c₃L]; rw [neg_div, neg_neg]
      exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hς_lo
    rw [← sq_abs c₃L]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hnum : (0.999999 : ℝ) * (1 + c₁L ^ 2 + (c₂ / 5100) ^ 2 + (c₂ / ς) ^ 2 + c₃L ^ 2) ≤
      c₁L ^ 2 + (c₂ / 5100) ^ 2 - 1 := by
    dsimp [c₁L] at *; linarith [sq_nonneg (c₂ / 5100)]
  exact (mul_le_mul_of_nonneg_left hB_norm_sq (by norm_num)).trans (hnum.trans hsc_ge)

end Papers.arxiv_2410_20570

end
