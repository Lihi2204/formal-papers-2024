module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890v3,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.Defs
public import Papers.arxiv_2411_19890.ComparisonCriteria
public import PaperLib.InformationTheory.QuantumChannel.BkmMetric
public import PaperLib.InformationTheory.QuantumChannel.DataProcessing
public import PaperLib.InformationTheory.QuantumChannel.HilbertSchmidt
public import PaperLib.InformationTheory.QuantumChannel.HockeyStickIntegral
public import PaperLib.Analysis.Matrix.SchattenNorm

import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Contraction Coefficient Bounds via Trace Distance (`arXiv:2411.19890v3`, Lemma 6.2 & Appendix A.2)

Formalization of the two-sided comparison between the Umegaki relative entropy contraction
coefficient $\eta_{\mathcal{N}}$ and the trace-distance contraction coefficient
$\eta_{\mathcal{N}}^{\mathrm{tr}}$:
$$(\eta_{\mathcal{N}}^{\mathrm{tr}})^2 \le \eta_{\mathcal{N}} \le
\eta_{\mathcal{N}}^{\mathrm{tr}}.$$

- `contractionCoeff_le_traceContractCoeff`: upper bound via Frenkel's Hockey–Stick integral
  representation and `hockeyStick_le_mul_of_traceContractCoeff`.
- `bkmMetric_ge_traceNorm_sq`: lower bound $g_\tau(Y) \ge (\mathrm{Tr}|Y|)^2$ via spectral
  pinching onto the eigenbasis of Hermitian $Y$ and Cauchy–Schwarz (`Final.tex:1787-1796`).
- `traceContractCoeff_sq_le_contractionCoeff`: lower bound via the normalizing state
  $\sigma_0 = |X| / \mathrm{Tr}|X|$ (`Final.tex:1804-1811`) and
  `relContractionCoeff_le_iff_bkmMetric`.
- `contractionCoeff_between_traceContractCoeff`: combined two-sided bound (Lemma 6.2).

## Source correspondence

- `Final.tex:1602-1614`:
  `contractionCoeff_between_traceContractCoeff`.
- `Final.tex:1779-1836`:
  `contractionCoeff_le_traceContractCoeff`, `bkmMetric_ge_traceNorm_sq`,
  `traceContractCoeff_sq_le_contractionCoeff`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Upper Bound via Hockey–Stick Integral Representation -/

section UpperBound

/-- **Lemma 6.2 (upper bound)** (`Final.tex:1609, 1813-1836`):
$\eta_{\mathcal{N}} \le \eta_{\mathcal{N}}^{\mathrm{tr}}$. -/
theorem contractionCoeff_le_traceContractCoeff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) :
    contractionCoeff N ≤ ENNReal.ofReal (traceContractCoeff N) := by
  rw [contractionCoeff_def]
  refine relContractionCoeff_le_of_forall N (QuantumChannel.id m) (traceContractCoeff_nonneg N) ?_
  intro ρ σ hρ hσ _
  rw [QuantumChannel.id_apply, QuantumChannel.id_apply,
    (N.map_isDensityMatrix hρ).relativeEntropy_eq_lintegral_hockeyStick (N.map_isDensityMatrix hσ),
    hρ.relativeEntropy_eq_lintegral_hockeyStick hσ, ← EReal.coe_ennreal_mul,
    EReal.coe_ennreal_le_coe_ennreal_iff, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun s hs ↦ ?_)
  have hs_pos : 0 < s := by linarith [hs.out]
  have h1 := hockeyStick_le_mul_of_traceContractCoeff N hs.out.le hρ hσ
  have h2 := hockeyStick_le_mul_of_traceContractCoeff N hs.out.le hσ hρ
  rw [← ENNReal.ofReal_mul (traceContractCoeff_nonneg N)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd1 := div_le_div_of_nonneg_right h1 hs_pos.le
  have hd2 := div_le_div_of_nonneg_right h2 (sq_nonneg s)
  linarith [show traceContractCoeff N *
      (Matrix.hockeyStick s ρ σ / s + Matrix.hockeyStick s σ ρ / s ^ 2) =
      traceContractCoeff N * Matrix.hockeyStick s ρ σ / s +
        traceContractCoeff N * Matrix.hockeyStick s σ ρ / s ^ 2 by ring]

end UpperBound

/-! ### Lower Bound via Spectral Pinching and BKM Metric (Appendix A.2) -/

section LowerBound

private lemma bkmMetric_diagonal_eq_sum {m : Type*} [Fintype m] [DecidableEq m]
    (p l : m → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Matrix.bkmMetric (Matrix.diagonal fun i ↦ (p i : ℂ))
        (Matrix.diagonal fun i ↦ (l i : ℂ)) =
      ∑ i : m, ENNReal.ofReal (l i ^ 2) * Matrix.bkmWeight (p i) (p i) := by
  let D : Matrix m m ℂ := Matrix.diagonal fun i ↦ (p i : ℂ)
  let L : Matrix m m ℂ := Matrix.diagonal fun i ↦ (l i : ℂ)
  have hL_herm : Lᴴ = L := by
    ext i j; by_cases hij : i = j <;> simp [L, hij, Matrix.conjTranspose_apply, eq_comm]
  have hint_eq (r : ℝ) (hr : 0 < r) :
      Matrix.bkmIntegrand D L r = ∑ i : m, l i ^ 2 * ((p i + r) * (p i + r))⁻¹ := by
    have hinv : (D + (r : ℂ) • (1 : Matrix m m ℂ))⁻¹ =
        Matrix.diagonal fun i ↦ (((p i + r)⁻¹ : ℝ) : ℂ) := by
      have hadd : D + (r : ℂ) • (1 : Matrix m m ℂ) =
          Matrix.diagonal fun i ↦ ((p i + r : ℝ) : ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [D, hij, Complex.real_smul]
      rw [hadd]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      exact_mod_cast mul_inv_cancel₀ (by linarith [hp i] : p i + r ≠ 0)
    have hprod : Lᴴ * (D + (r : ℂ) • 1)⁻¹ * L * (D + (r : ℂ) • 1)⁻¹ =
        Matrix.diagonal fun i ↦ ((l i ^ 2 * ((p i + r) * (p i + r))⁻¹ : ℝ) : ℂ) := by
      rw [hL_herm, hinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext i; push_cast; rw [mul_inv]; ring
    rw [Matrix.bkmIntegrand_def, hprod, Matrix.trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hcongr : Matrix.bkmMetric D L = ∫⁻ r in Set.Ioi (0 : ℝ), ∑ i : m,
      ENNReal.ofReal (l i ^ 2) * ENNReal.ofReal (((p i + r) * (p i + r))⁻¹) := by
    rw [Matrix.bkmMetric_def]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hnn (i : m) : 0 ≤ l i ^ 2 * ((p i + r) * (p i + r))⁻¹ := by
      have hpr : 0 < p i + r := by linarith [hp i, hr.out]
      positivity
    rw [hint_eq r hr, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_mul (sq_nonneg _)]
  have hmeas (i : m) : Measurable fun r : ℝ ↦
      ENNReal.ofReal (l i ^ 2) * ENNReal.ofReal (((p i + r) * (p i + r))⁻¹) :=
    measurable_const.mul (((measurable_const.add measurable_id).mul
      (measurable_const.add measurable_id)).inv.ennreal_ofReal)
  rw [hcongr, lintegral_finsetSum _ fun i _ ↦ hmeas i]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Matrix.lintegral_inv_mul_add_eq_bkmWeight (hp i) (hp i)]

private lemma eigenvectorBasis_dot {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) (i j : m) :
    star (hY.eigenvectorBasis i).ofLp ⬝ᵥ (hY.eigenvectorBasis j).ofLp =
      if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hY.eigenvectorBasis.orthonormal i j
  rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h

private def spectralPinchingProj {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) (i : m) : Matrix m m ℂ :=
  Matrix.vecMulVec (hY.eigenvectorBasis i).ofLp (star (hY.eigenvectorBasis i).ofLp)

private lemma spectralPinchingProj_kraus_sum {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) :
    ∑ i : m, (spectralPinchingProj hY i)ᴴ * spectralPinchingProj hY i = 1 := by
  have hPherm (i : m) : (spectralPinchingProj hY i)ᴴ = spectralPinchingProj hY i := by
    ext a b; simp [spectralPinchingProj, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]; ring
  have hPsq (i : m) : spectralPinchingProj hY i * spectralPinchingProj hY i =
      spectralPinchingProj hY i := by
    ext a b
    simp only [spectralPinchingProj, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hfact : ∑ k : m, (hY.eigenvectorBasis i).ofLp a *
        star ((hY.eigenvectorBasis i).ofLp k) *
        ((hY.eigenvectorBasis i).ofLp k * star ((hY.eigenvectorBasis i).ofLp b)) =
        (hY.eigenvectorBasis i).ofLp a *
          (star (hY.eigenvectorBasis i).ofLp ⬝ᵥ (hY.eigenvectorBasis i).ofLp) *
          star ((hY.eigenvectorBasis i).ofLp b) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfact, eigenvectorBasis_dot hY i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  simp_rw [hPherm, hPsq]
  let U : Matrix m m ℂ := ↑hY.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hY.eigenvectorUnitary
  ext a b
  rw [← hUU, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [spectralPinchingProj, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, U,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

private lemma spectralPinching_conj {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) (A : Matrix m m ℂ) :
    (↑hY.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
        QuantumChannel.ofKraus (spectralPinchingProj hY) (spectralPinchingProj_kraus_sum hY) A *
        (↑hY.eigenvectorUnitary : Matrix m m ℂ) =
      Matrix.diagonal fun i ↦
        ((↑hY.eigenvectorUnitary : Matrix m m ℂ)ᴴ * A *
          (↑hY.eigenvectorUnitary : Matrix m m ℂ)) i i := by
  set U : Matrix m m ℂ := ↑hY.eigenvectorUnitary
  set E : QuantumChannel m m :=
    QuantumChannel.ofKraus (spectralPinchingProj hY) (spectralPinchingProj_kraus_sum hY)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have hPU (i : m) : Uᴴ * spectralPinchingProj hY i * U = Matrix.single i i (1 : ℂ) := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, spectralPinchingProj,
      Matrix.vecMulVec_apply, Matrix.single_apply, Pi.star_apply, U,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
    have hsplit : ∑ x : m, (∑ y : m, star ((hY.eigenvectorBasis j).ofLp y) *
          ((hY.eigenvectorBasis i).ofLp y * star ((hY.eigenvectorBasis i).ofLp x))) *
          (hY.eigenvectorBasis k).ofLp x =
        (star (hY.eigenvectorBasis j).ofLp ⬝ᵥ (hY.eigenvectorBasis i).ofLp) *
          (star (hY.eigenvectorBasis i).ofLp ⬝ᵥ (hY.eigenvectorBasis k).ofLp) := by
      calc ∑ x : m, (∑ y : m, star ((hY.eigenvectorBasis j).ofLp y) *
              ((hY.eigenvectorBasis i).ofLp y * star ((hY.eigenvectorBasis i).ofLp x))) *
              (hY.eigenvectorBasis k).ofLp x
          = ∑ x : m, (∑ y : m, star ((hY.eigenvectorBasis j).ofLp y) *
                (hY.eigenvectorBasis i).ofLp y) *
              (star ((hY.eigenvectorBasis i).ofLp x) * (hY.eigenvectorBasis k).ofLp x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = (star (hY.eigenvectorBasis j).ofLp ⬝ᵥ (hY.eigenvectorBasis i).ofLp) *
              (star (hY.eigenvectorBasis i).ofLp ⬝ᵥ (hY.eigenvectorBasis k).ofLp) := by
            simp only [dotProduct, Pi.star_apply, ← Finset.mul_sum]
    rw [hsplit, eigenvectorBasis_dot hY j i, eigenvectorBasis_dot hY i k]
    by_cases hij : j = i <;> by_cases hik : i = k <;> simp [hij, hik, eq_comm]
  have hPherm (i : m) : (spectralPinchingProj hY i)ᴴ = spectralPinchingProj hY i := by
    ext a b; simp [spectralPinchingProj, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]; ring
  rw [show E A = ∑ i : m, spectralPinchingProj hY i * A * spectralPinchingProj hY i by
    simp [E, QuantumChannel.ofKraus_apply, hPherm]]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm (i : m) : Uᴴ * (spectralPinchingProj hY i * A * spectralPinchingProj hY i) * U =
      Matrix.single i i (1 : ℂ) * (Uᴴ * A * U) * Matrix.single i i (1 : ℂ) := by
    calc Uᴴ * (spectralPinchingProj hY i * A * spectralPinchingProj hY i) * U
        = (Uᴴ * spectralPinchingProj hY i * (U * Uᴴ)) * A *
            ((U * Uᴴ) * spectralPinchingProj hY i * U) := by
          rw [hUU, Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * spectralPinchingProj hY i * U) * (Uᴴ * A * U) *
            (Uᴴ * spectralPinchingProj hY i * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPU i]
  have hsingle (i : m) (M : Matrix m m ℂ) (a b : m) :
      (Matrix.single i i (1 : ℂ) * M * Matrix.single i i (1 : ℂ)) a b =
        if a = i ∧ b = i then M i i else 0 := by
    simp only [Matrix.mul_apply, Matrix.single_apply]
    by_cases hai : a = i <;> by_cases hbi : b = i
    · simp [hai, hbi]
    · simp [hai, hbi, Ne.symm hbi]
    · simp [hai, hbi, Ne.symm hai]
    · simp [hai, hbi, Ne.symm hai, Ne.symm hbi]
  simp_rw [hterm]
  ext a b
  rw [Matrix.sum_apply]
  simp_rw [hsingle]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a
      (fun i _ hia ↦ ite_eq_right_iff.mpr fun ⟨ha, _⟩ ↦ absurd ha.symm hia) (by simp)]
    simp
  · rw [Matrix.diagonal_apply_ne _ hab]
    exact Finset.sum_eq_zero fun i _ ↦
      ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ absurd (ha.trans hb.symm) hab

private lemma spectral_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) :
    (↑hY.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Y * (↑hY.eigenvectorUnitary : Matrix m m ℂ) =
      Matrix.diagonal fun i ↦ (hY.eigenvalues i : ℂ) := by
  set U : Matrix m m ℂ := ↑hY.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hY.eigenvectorUnitary
  calc Uᴴ * Y * U
      = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hY.eigenvalues) * Uᴴ) * U := by
        conv_lhs => enter [1, 2]; rw [hY.spectral_theorem, Unitary.conjStarAlgAut_apply]
        rfl
    _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hY.eigenvalues) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal fun i ↦ (hY.eigenvalues i : ℂ) := by
        rw [hU'U, Matrix.one_mul, Matrix.mul_one]; rfl

/-- **BKM metric lower bound via spectral pinching** (`Final.tex:1787-1796`): for any density
matrix $\tau$ and Hermitian operator $Y$, $(\mathrm{Tr}|Y|)^2 \le g_\tau(Y)$. -/
theorem bkmMetric_ge_traceNorm_sq {m : Type*} [Fintype m] [DecidableEq m]
    {τ : Matrix m m ℂ} (hτ : τ.IsDensityMatrix) {Y : Matrix m m ℂ} (hY : Y.IsHermitian) :
    ENNReal.ofReal (Matrix.traceNorm Y ^ 2) ≤ Matrix.bkmMetric τ Y := by
  let E : QuantumChannel m m :=
    QuantumChannel.ofKraus (spectralPinchingProj hY) (spectralPinchingProj_kraus_sum hY)
  let U : Matrix m m ℂ := ↑hY.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have hEY : E Y = Y := by
    have hc := spectralPinching_conj hY Y
    rw [spectral_conj_diagonal hY] at hc
    have hdiag : (Matrix.diagonal fun i ↦ (Matrix.diagonal fun k ↦ (hY.eigenvalues k : ℂ)) i i) =
        Uᴴ * Y * U := by
      rw [spectral_conj_diagonal hY]; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag] at hc
    calc E Y = U * (Uᴴ * E Y * U) * Uᴴ := by
          simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      _ = U * (Uᴴ * Y * U) * Uᴴ := by rw [hc]
      _ = Y := by
          simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hdpi : Matrix.bkmMetric (E τ) Y ≤ Matrix.bkmMetric τ Y := by
    simpa [hEY] using E.bkmMetric_map_le hτ.posSemidef Y
  let τ' : Matrix m m ℂ := Uᴴ * τ * U
  have hτ' : τ'.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨hτ.posSemidef.conjTranspose_mul_mul_same U, ?_⟩
    rw [show τ' = Uᴴ * τ * U from rfl, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hτ.trace]
  let p : m → ℝ := fun i ↦ (τ' i i).re
  have hp_nn (i : m) : 0 ≤ p i := by
    have h := (Complex.nonneg_iff.mp (hτ'.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1))).1
    simpa [p, dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hp_im (i : m) : (τ' i i).im = 0 := by
    have h := (Complex.nonneg_iff.mp (hτ'.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1))).2
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.symm
  have hp_sum : ∑ i : m, p i = 1 := by
    have htr := congrArg Complex.re hτ'.trace
    simpa [p, Matrix.trace, Complex.re_sum] using htr
  have hEτ_conj : Uᴴ * E τ * U = Matrix.diagonal fun i ↦ (p i : ℂ) := by
    rw [spectralPinching_conj hY τ]
    ext i j; by_cases hij : i = j
    · subst hij
      refine Complex.ext ?_ ?_
      · simp [p, τ', U]
      · simpa [U] using hp_im i
    · simp [hij]
  have hU_star_mem : Uᴴ ∈ Matrix.unitaryGroup m ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hU'U)
  have hbkm_eq : Matrix.bkmMetric (E τ) Y =
      ∑ i : m, ENNReal.ofReal (hY.eigenvalues i ^ 2) * Matrix.bkmWeight (p i) (p i) := by
    rw [← Matrix.bkmMetric_unitary_conj hU_star_mem (E τ) Y,
      show Uᴴᴴ = U from Matrix.conjTranspose_conjTranspose U,
      hEτ_conj, spectral_conj_diagonal hY]
    exact bkmMetric_diagonal_eq_sum p hY.eigenvalues hp_nn
  refine le_trans ?_ (hbkm_eq ▸ hdpi)
  by_cases hzero : ∃ i : m, p i = 0 ∧ hY.eigenvalues i ≠ 0
  · obtain ⟨i₀, hpi₀, hli₀⟩ := hzero
    have hpos : 0 < hY.eigenvalues i₀ ^ 2 := sq_pos_of_ne_zero hli₀
    have htop : ENNReal.ofReal (hY.eigenvalues i₀ ^ 2) * Matrix.bkmWeight (p i₀) (p i₀) = ⊤ := by
      rw [hpi₀, Matrix.bkmWeight_of_le_zero_left le_rfl,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    have hle_sum : ⊤ ≤ ∑ i : m, ENNReal.ofReal (hY.eigenvalues i ^ 2) *
        Matrix.bkmWeight (p i) (p i) :=
      htop ▸ Finset.single_le_sum (f := fun i : m ↦
        ENNReal.ofReal (hY.eigenvalues i ^ 2) * Matrix.bkmWeight (p i) (p i))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
    exact le_top.trans hle_sum
  · push Not at hzero
    have hterm (i : m) :
        ENNReal.ofReal (hY.eigenvalues i ^ 2) * Matrix.bkmWeight (p i) (p i) =
          ENNReal.ofReal (hY.eigenvalues i ^ 2 / p i) := by
      rcases (hp_nn i).eq_or_lt with hpi0 | hpi_pos
      · have hli0 : hY.eigenvalues i = 0 := hzero i hpi0.symm
        simp [hli0]
      · rw [Matrix.bkmWeight_self hpi_pos, ← ENNReal.ofReal_mul (sq_nonneg _), div_eq_mul_inv]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp_nn i)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : m ↦ Real.sqrt (p i)) (fun i : m ↦ |hY.eigenvalues i| / Real.sqrt (p i))
    have hprod_eq (i : m) : Real.sqrt (p i) * (|hY.eigenvalues i| / Real.sqrt (p i)) =
        |hY.eigenvalues i| := by
      rcases (hp_nn i).eq_or_lt with hpi0 | hpi_pos
      · have hli0 : hY.eigenvalues i = 0 := hzero i hpi0.symm
        simp [← hpi0, hli0]
      · exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpi_pos).ne'
    have hsq1 (i : m) : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp_nn i)
    have hsq2 (i : m) :
        (|hY.eigenvalues i| / Real.sqrt (p i)) ^ 2 = hY.eigenvalues i ^ 2 / p i := by
      rw [div_pow, sq_abs, Real.sq_sqrt (hp_nn i)]
    simp_rw [hprod_eq, hsq1, hsq2, hp_sum, one_mul, ← hY.traceNorm_eq_sum_abs_eigenvalues] at hcs
    exact hcs

private lemma bkmMetric_normalized_abs {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℂ} (hX : X.IsHermitian) (hne : X ≠ 0) :
    let σ₀ : Matrix m m ℂ := (Matrix.traceNorm X)⁻¹ • CFC.abs X
    σ₀.IsDensityMatrix ∧ LinearMap.ker σ₀.mulVecLin ≤ LinearMap.ker X.mulVecLin ∧
      Matrix.bkmMetric σ₀ X = ENNReal.ofReal (Matrix.traceNorm X ^ 2) := by
  intro σ₀
  have htn_pos : 0 < Matrix.traceNorm X := Matrix.traceNorm_pos_iff_ne_zero.mpr hne
  have habs_cfc : CFC.abs X = cfc (abs : ℝ → ℝ) X := by
    have h := CFC.abs_eq_cfc_norm X hX.isSelfAdjoint
    simpa only [Real.norm_eq_abs] using h
  have habs_tr : (CFC.abs X).trace = (Matrix.traceNorm X : ℂ) := by
    rw [habs_cfc, hX.trace_cfc (abs : ℝ → ℝ), hX.traceNorm_eq_sum_abs_eigenvalues]
    simp
  have hσ₀ : σ₀.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨(Matrix.posSemidef_abs X).smul (inv_nonneg.mpr htn_pos.le), ?_⟩
    rw [Matrix.trace_smul, habs_tr, Complex.real_smul]
    exact_mod_cast inv_mul_cancel₀ htn_pos.ne'
  have hker : LinearMap.ker σ₀.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    intro v hv
    have hv1 : (Matrix.traceNorm X)⁻¹ • (CFC.abs X *ᵥ v) = 0 := by
      simpa [σ₀, Matrix.smul_mulVec] using hv
    have habsv : (CFC.abs X) *ᵥ v = 0 :=
      (smul_eq_zero.mp hv1).resolve_left (inv_ne_zero htn_pos.ne')
    have hnorm : ‖X.toEuclideanLin (WithLp.toLp 2 v)‖ = 0 := by
      rw [← Matrix.norm_toEuclideanLin_abs X (WithLp.toLp 2 v)]
      have h0 : (CFC.abs X).toEuclideanLin (WithLp.toLp 2 v) = 0 := by
        ext i; exact congrFun habsv i
      rw [h0, norm_zero]
    have hXv : X.toEuclideanLin (WithLp.toLp 2 v) = 0 := norm_eq_zero.mp hnorm
    ext i; exact congrFun (congrArg WithLp.ofLp hXv) i
  let U : Matrix m m ℂ := ↑hX.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hU_star_mem : Uᴴ ∈ Matrix.unitaryGroup m ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hU'U)
  have hσ₀_conj : Uᴴ * σ₀ * U =
      Matrix.diagonal fun i ↦ (((Matrix.traceNorm X)⁻¹ * |hX.eigenvalues i| : ℝ) : ℂ) := by
    have habs_diag : Uᴴ * cfc (abs : ℝ → ℝ) X * U =
        Matrix.diagonal fun i ↦ ((|hX.eigenvalues i| : ℝ) : ℂ) := by
      calc Uᴴ * cfc (abs : ℝ → ℝ) X * U
          = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ (abs : ℝ → ℝ) ∘ hX.eigenvalues) * Uᴴ) *
              U := by
            conv_lhs => enter [1, 2]; rw [hX.cfc_eq, Matrix.IsHermitian.cfc,
              Unitary.conjStarAlgAut_apply]
            rfl
        _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ (abs : ℝ → ℝ) ∘ hX.eigenvalues) *
              (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal fun i ↦ ((|hX.eigenvalues i| : ℝ) : ℂ) := by
            rw [hU'U, Matrix.one_mul, Matrix.mul_one]; rfl
    rw [show σ₀ = (Matrix.traceNorm X)⁻¹ • cfc (abs : ℝ → ℝ) X by rw [← habs_cfc],
      Matrix.mul_smul, Matrix.smul_mul, habs_diag]
    ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  have hbkm : Matrix.bkmMetric σ₀ X = ENNReal.ofReal (Matrix.traceNorm X ^ 2) := by
    rw [← Matrix.bkmMetric_unitary_conj hU_star_mem σ₀ X,
      show Uᴴᴴ = U from Matrix.conjTranspose_conjTranspose U,
      hσ₀_conj, spectral_conj_diagonal hX,
      bkmMetric_diagonal_eq_sum _ _ fun i ↦ mul_nonneg (inv_nonneg.mpr htn_pos.le) (abs_nonneg _)]
    have hterm (i : m) :
        ENNReal.ofReal (hX.eigenvalues i ^ 2) *
          Matrix.bkmWeight ((Matrix.traceNorm X)⁻¹ * |hX.eigenvalues i|)
            ((Matrix.traceNorm X)⁻¹ * |hX.eigenvalues i|) =
          ENNReal.ofReal (|hX.eigenvalues i| * Matrix.traceNorm X) := by
      rcases eq_or_ne (hX.eigenvalues i) 0 with hli0 | hli_ne
      · simp [hli0]
      · have hpi_pos : 0 < (Matrix.traceNorm X)⁻¹ * |hX.eigenvalues i| :=
          mul_pos (inv_pos.mpr htn_pos) (abs_pos.mpr hli_ne)
        rw [Matrix.bkmWeight_self hpi_pos, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        rw [← sq_abs (hX.eigenvalues i), mul_inv, inv_inv, sq]
        field_simp [abs_ne_zero.mpr hli_ne]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) htn_pos.le,
      ← Finset.sum_mul, ← hX.traceNorm_eq_sum_abs_eigenvalues, sq]
  exact ⟨hσ₀, hker, hbkm⟩

/-- **Lemma 6.2 (lower bound)** (`Final.tex:1609, 1781-1812`):
$(\eta_{\mathcal{N}}^{\mathrm{tr}})^2 \le \eta_{\mathcal{N}}$. -/
theorem traceContractCoeff_sq_le_contractionCoeff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) :
    ENNReal.ofReal (traceContractCoeff N ^ 2) ≤ contractionCoeff N := by
  have hη_ne_top : contractionCoeff N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (contractionCoeff_le_one N)
  set C₀ : ℝ := (contractionCoeff N).toReal
  have hC₀_eq : ENNReal.ofReal C₀ = contractionCoeff N := ENNReal.ofReal_toReal hη_ne_top
  have hpair (ρ σ : Matrix m m ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hne : ρ ≠ σ) :
      Matrix.traceNorm (N (ρ - σ)) ≤ Real.sqrt C₀ * Matrix.traceNorm (ρ - σ) := by
    let X : Matrix m m ℂ := ρ - σ
    have hX : X.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
    have hXtr : X.trace = 0 := by rw [Matrix.trace_sub, hρ.trace, hσ.trace, sub_self]
    have hXne : X ≠ 0 := sub_ne_zero.mpr hne
    have hXtn_pos : 0 < Matrix.traceNorm X := Matrix.traceNorm_pos_iff_ne_zero.mpr hXne
    obtain ⟨hσ₀, hker, hbkm⟩ := bkmMetric_normalized_abs hX hXne
    set σ₀ : Matrix m m ℂ := (Matrix.traceNorm X)⁻¹ • CFC.abs X
    have hbound (C : ℝ) (hC : C₀ < C) :
        Matrix.traceNorm (N X) ^ 2 ≤ C * Matrix.traceNorm X ^ 2 := by
      have hC_pos : 0 < C := lt_of_le_of_lt ENNReal.toReal_nonneg hC
      have hη_le : contractionCoeff N ≤ ENNReal.ofReal C :=
        hC₀_eq ▸ ENNReal.ofReal_le_ofReal hC.le
      have hbkm_cmp := (relContractionCoeff_le_iff_bkmMetric N (QuantumChannel.id m) hC_pos).mp
        (contractionCoeff_def N ▸ hη_le) σ₀ X hσ₀ hX hXtr hker
      simp only [QuantumChannel.id_apply] at hbkm_cmp
      rw [hbkm, ← ENNReal.ofReal_mul hC_pos.le] at hbkm_cmp
      have hfin := (bkmMetric_ge_traceNorm_sq (N.map_isDensityMatrix hσ₀)
        (N.map_isHermitian hX)).trans hbkm_cmp
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (sq_nonneg _))).mp hfin
    have hsq_le : Matrix.traceNorm (N X) ^ 2 ≤ C₀ * Matrix.traceNorm X ^ 2 := by
      by_contra hgt
      push Not at hgt
      have hC_lt : C₀ < (C₀ + Matrix.traceNorm (N X) ^ 2 / Matrix.traceNorm X ^ 2) / 2 := by
        have hlt : C₀ < Matrix.traceNorm (N X) ^ 2 / Matrix.traceNorm X ^ 2 :=
          (lt_div_iff₀ (sq_pos_of_pos hXtn_pos)).mpr hgt
        linarith
      have h1 := hbound _ hC_lt
      have h2 : (C₀ + Matrix.traceNorm (N X) ^ 2 / Matrix.traceNorm X ^ 2) / 2 *
          Matrix.traceNorm X ^ 2 < Matrix.traceNorm (N X) ^ 2 := by
        have hsq_ne : Matrix.traceNorm X ^ 2 ≠ 0 := (sq_pos_of_pos hXtn_pos).ne'
        calc (C₀ + Matrix.traceNorm (N X) ^ 2 / Matrix.traceNorm X ^ 2) / 2 *
              Matrix.traceNorm X ^ 2
            = (C₀ * Matrix.traceNorm X ^ 2 + Matrix.traceNorm (N X) ^ 2) / 2 := by
              field_simp [hsq_ne]
          _ < Matrix.traceNorm (N X) ^ 2 := by linarith
      linarith
    have hdiv_sq : (Matrix.traceNorm (N X) / Matrix.traceNorm X) ^ 2 ≤ C₀ := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hXtn_pos)]
      exact hsq_le
    exact (div_le_iff₀ hXtn_pos).mp (Real.le_sqrt_of_sq_le hdiv_sq)
  have htr_le := traceContractCoeff_le_of_bound N (Real.sqrt_nonneg C₀) hpair
  have hsq : traceContractCoeff N ^ 2 ≤ C₀ := by
    calc traceContractCoeff N ^ 2 ≤ Real.sqrt C₀ ^ 2 :=
          pow_le_pow_left₀ (traceContractCoeff_nonneg N) htr_le 2
      _ = C₀ := Real.sq_sqrt ENNReal.toReal_nonneg
  exact hC₀_eq ▸ ENNReal.ofReal_le_ofReal hsq

/-- **Lemma 6.2** (`Final.tex:1609`):
$(\eta_{\mathcal{N}}^{\mathrm{tr}})^2 \le \eta_{\mathcal{N}} \le
\eta_{\mathcal{N}}^{\mathrm{tr}}$. -/
theorem contractionCoeff_between_traceContractCoeff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) :
    ENNReal.ofReal (traceContractCoeff N ^ 2) ≤ contractionCoeff N ∧
      contractionCoeff N ≤ ENNReal.ofReal (traceContractCoeff N) :=
  ⟨traceContractCoeff_sq_le_contractionCoeff N, contractionCoeff_le_traceContractCoeff N⟩

end LowerBound

end Papers.arxiv_2411_19890

end
