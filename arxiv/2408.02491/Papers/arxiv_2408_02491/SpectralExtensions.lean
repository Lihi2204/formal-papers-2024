module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil,
   "Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
   space", arXiv:2408.02491 (v1), https://arxiv.org/abs/2408.02491v1, DOI:
   https://doi.org/10.1016/j.physleta.2024.129782. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02491.DysonMetrics
public import Papers.arxiv_2408_02491.TwoLevelUnfoldings
public import Papers.arxiv_2408_02491.FourLevelModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Extensions, Odd-Exponent Unfoldings, and Eigenvalue Bounds

Formalization of complementary spectral results across Sections 2, 4.3, and 5 of Miloslav Znojil,
*Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
space*, `arXiv:2408.02491v1`, complementing `DysonMetrics`, `TwoLevelUnfoldings`, and
`FourLevelModel` (with minimal anisotropy, non-analyticity, and near-EP regularity in
`MetricRegularity`).

## Main declarations

* Section 2 (converse Dyson factorization, repeated positive eigenvalue positivity, and Hilbert
  unitary equivalence): `exists_dysonMap_of_posDef`, `isQuasiHermitianWith_dysonAvatar_exists`,
  `isQuasiHermitianWith_hamiltonianMetric_of_pos_eigenvalues`,
  `inner_dysonUnitary_eq_dysonDoubleBra`.
* Section 4.3 & Figure `zacal5x` (general odd-$\rho$ two-level unfolding and near-EP flatness):
  `twoLevelRealCharpoly_disc_eq`, `twoLevelRealCharpoly_disc_pos_of_abs_lt_two`,
  `twoLevelRealCharpoly_pos_roots_of_abs_lt_two`, `twoLevelRealCharpoly_odd_disc_nonneg`,
  `twoLevelRealCharpoly_odd_all_roots_pos_iff`,
  `twoLevelRealCharpoly_odd_indefinite_of_two_lt_abs`,
  `twoLevelMetric_rescaled_trace_hasDerivAt_zero`, `twoLevelMetric_rescaled_det_hasDerivAt_zero`,
  `twoLevelMetric_rescaled_even_in_t`.
* Section 5 (`Figure zacal0` and `Figure sizacali`, four-level spectral factorization, rescaling at
  $t = 1$, and prolongation bounds):
  `fourLevelMetric0_charpoly_factor_of_abs_le_one`, `fourLevelMetric0_root_le_eight`,
  `fourLevelMetric0_root_eq_eight_iff`, `fourLevelMetric0_no_real_root_of_one_lt_abs_ne_two`,
  `fourLevelMetric0_isRoot_neg_eight_of_abs_eq_two`, `fourLevelMetric_rescaled_one`,
  `fourLevelRealCharpoly_two_smaller_roots_pos_beyond_threshold`.

## Source correspondence (`13arev.tex`, `arXiv:2408.02491v1`)

* Section 2 (Eq. `equus`, `esa`, `psoucin`, `phyr`): `exists_dysonMap_of_posDef`,
  `isQuasiHermitianWith_dysonAvatar_exists`,
  `isQuasiHermitianWith_hamiltonianMetric_of_pos_eigenvalues`,
  `inner_dysonUnitary_eq_dysonDoubleBra`.
* Section 4.3 & Figure `zacal5x`: `twoLevelRealCharpoly_disc_eq` ..
  `twoLevelMetric_rescaled_even_in_t`.
* Section 5.1 (`Figure zacal0`) & Section 5.2 (`Figure sizacali`):
  `fourLevelMetric0_charpoly_factor_of_abs_le_one` ..
  `fourLevelRealCharpoly_two_smaller_roots_pos_beyond_threshold`.

## Formalization Notes

See `Papers/arxiv_2408_02491/TwoLevelUnfoldings.lean`,
`Papers/arxiv_2408_02491/FourLevelModel.lean`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_02491

open Matrix Polynomial PaperLib PaperLib.Matrix
open scoped ComplexOrder

/-! ### Part 1: Converse Dyson Factorization and Repeated-Eigenvalue Positivity -/

section DysonConverse

private lemma mulVec_injective_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : Function.Injective A.mulVec := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  intro u v huv
  have h1 := congrArg (A⁻¹ *ᵥ ·) huv
  simpa only [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec] using h1

private lemma posDef_pow_of_posDef {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) (ρ : ℕ) : (A ^ ρ).PosDef := by
  have hA_unit : IsUnit A := hA.isUnit
  have hA_herm : Aᴴ = A := hA.isHermitian.eq
  have hpow_herm : ∀ k : ℕ, (A ^ k)ᴴ = A ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (A ^ (k + 1))ᴴ = (A ^ k * A)ᴴ := by rw [pow_succ]
        _ = Aᴴ * (A ^ k)ᴴ := conjTranspose_mul _ _
        _ = A * A ^ k := by rw [ih, hA_herm]
        _ = A ^ (k + 1) := (pow_succ' A k).symm
  rcases Nat.even_or_odd ρ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hinj := mulVec_injective_of_isUnit (hA_unit.pow k)
    rw [show A ^ (k + k) = (A ^ k)ᴴ * 1 * (A ^ k) by rw [pow_add, hpow_herm, Matrix.mul_one]]
    exact Matrix.PosDef.one.conjTranspose_mul_mul_same hinj
  · have hinj := mulVec_injective_of_isUnit (hA_unit.pow k)
    rw [show A ^ (2 * k + 1) = (A ^ k)ᴴ * A * (A ^ k) by
      rw [show 2 * k + 1 = k + 1 + k by omega, pow_add, pow_add, pow_one, hpow_herm]]
    exact hA.conjTranspose_mul_mul_same hinj

/-- Converse Dyson factorization (`Eq. equus`): every strictly positive-definite matrix
$\Theta > 0$ over an `RCLike` scalar field factors as $\Theta = \Omega^* \Omega$ for an
invertible matrix $\Omega$. -/
theorem exists_dysonMap_of_posDef {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {Θ : Matrix n n 𝕜} (hΘ : Θ.PosDef) :
    ∃ Ω : Matrix n n 𝕜, IsUnit Ω ∧ dysonMetric Ω = Θ := by
  let hHerm := hΘ.isHermitian
  let U : Matrix n n 𝕜 := (hHerm.eigenvectorUnitary : Matrix n n 𝕜)
  let D : Matrix n n 𝕜 := Matrix.diagonal (fun i ↦ (Real.sqrt (hHerm.eigenvalues i) : 𝕜))
  let Ω : Matrix n n 𝕜 := D * star U
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun i _ ↦ RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hΘ.eigenvalues_pos i)).ne'
  have hU_unit : IsUnit (star U) :=
    isUnit_iff_exists.mpr ⟨U, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩
  have hD_herm : Dᴴ = D := by ext i j; by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    change (Real.sqrt (hHerm.eigenvalues i) : 𝕜) * (Real.sqrt (hHerm.eigenvalues i) : 𝕜) =
      (hHerm.eigenvalues i : 𝕜)
    norm_cast; exact Real.mul_self_sqrt (hΘ.eigenvalues_pos i).le
  refine ⟨Ω, hD_unit.mul hU_unit, ?_⟩
  rw [dysonMetric_def]
  calc Ωᴴ * Ω
      = ((star U)ᴴ * Dᴴ) * (D * star U) := by simp only [Ω, conjTranspose_mul]
    _ = U * (D * D) * star U := by
        rw [hD_herm, star_eq_conjTranspose, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = Unitary.conjStarAlgAut 𝕜 _ hHerm.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)) := by
        rw [hD_sq, Unitary.conjStarAlgAut_apply]
    _ = Θ := hHerm.spectral_theorem.symm

/-- Existence of a Hermitianizing Dyson map (`Eq. equus` and `Eq. esa`): whenever $H$ is
$\Theta$-quasi-Hermitian, there exists an invertible Dyson map $\Omega$ with
$\Omega^* \Omega = \Theta$ and $\mathfrak{h} = \Omega H \Omega^{-1}$ Hermitian. -/
theorem isQuasiHermitianWith_dysonAvatar_exists {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {H Θ : Matrix n n 𝕜} (hH : H.IsQuasiHermitianWith Θ) :
    ∃ Ω : Matrix n n 𝕜, IsUnit Ω ∧ dysonMetric Ω = Θ ∧ (dysonAvatar Ω H).IsHermitian := by
  obtain ⟨Ω, hΩ, rfl⟩ := exists_dysonMap_of_posDef hH.posDef_metric
  exact ⟨Ω, hΩ, rfl, (isHermitian_dysonAvatar_iff_isQuasiHermitianWith hΩ).mpr hH⟩

/-- Unconditional positivity of Hamiltonian-generated metrics (`Eq. psoucin`) for arbitrary
positive-spectrum quasi-Hermitian matrices without eigenvalue distinctness assumptions: if
$H$ is $\Theta_0$-quasi-Hermitian and every characteristic root of $H$ is strictly positive real,
then $H$ is quasi-Hermitian with respect to $\Theta_\rho = \Theta_0 H^\rho$ for all
$\rho \in \mathbb{N}$. -/
theorem isQuasiHermitianWith_hamiltonianMetric_of_pos_eigenvalues {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {H Θ₀ : Matrix n n 𝕜} (hH : H.IsQuasiHermitianWith Θ₀)
    (hpos : ∀ μ : 𝕜, H.charpoly.IsRoot μ → ∃ r : ℝ, 0 < r ∧ μ = (r : 𝕜)) :
    ∀ ρ : ℕ, H.IsQuasiHermitianWith (hamiltonianMetric Θ₀ H ρ) := by
  obtain ⟨Ω, hΩ, hΘ₀, hHerm⟩ := isQuasiHermitianWith_dysonAvatar_exists hH
  have hdet : IsUnit Ω.det := (Matrix.isUnit_iff_isUnit_det Ω).mp hΩ
  have hinjΩ := mulVec_injective_of_isUnit hΩ
  have hcp : (dysonAvatar Ω H).charpoly = H.charpoly := by
    rw [dysonAvatar_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Ω hdet, Matrix.one_mul]
  have heig_pos : ∀ i : n, 0 < hHerm.eigenvalues i := fun i ↦ by
    have hroot : (dysonAvatar Ω H).charpoly.IsRoot (hHerm.eigenvalues i : 𝕜) := by
      rw [hHerm.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨r, hr_pos, hr_eq⟩ := hpos _ (hcp ▸ hroot)
    rwa [RCLike.ofReal_injective hr_eq]
  have hAv_pos : (dysonAvatar Ω H).PosDef := hHerm.posDef_iff_eigenvalues_pos.mpr heig_pos
  have hpow_conj : ∀ ρ : ℕ, Ω * H ^ ρ = (dysonAvatar Ω H) ^ ρ * Ω := fun ρ ↦ by
    induction ρ with
    | zero => simp
    | succ ρ ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
      calc (dysonAvatar Ω H) ^ ρ * (Ω * H)
          = (dysonAvatar Ω H) ^ ρ * (Ω * H * (Ω⁻¹ * Ω)) := by
              rw [Matrix.nonsing_inv_mul Ω hdet, Matrix.mul_one]
        _ = (dysonAvatar Ω H) ^ ρ * dysonAvatar Ω H * Ω := by
            rw [dysonAvatar_def]; simp only [Matrix.mul_assoc]
  intro ρ
  have hmet_eq : hamiltonianMetric Θ₀ H ρ = Ωᴴ * (dysonAvatar Ω H) ^ ρ * Ω := by
    rw [hamiltonianMetric_def, ← hΘ₀, dysonMetric_def, Matrix.mul_assoc, hpow_conj ρ,
      ← Matrix.mul_assoc]
  exact isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq.mpr
    ⟨hmet_eq ▸ (posDef_pow_of_posDef hAv_pos ρ).conjTranspose_mul_mul_same hinjΩ,
      conjTranspose_mul_hamiltonianMetric hH.conjTranspose_mul_eq ρ⟩

/-- Hilbert-space Dyson unitary correspondence (`Eq. phyr` and `Eq. equus`): the inner product in
the target Hilbert space under `InnerProductSpace.MetricAmended.dysonUnitary` coincides with the
metric-amended double-bra pairing `ContinuousLinearMap.dysonDoubleBra`. -/
theorem inner_dysonUnitary_eq_dysonDoubleBra {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (Ω : E ≃L[ℂ] F) (u v : E) :
    inner ℂ (InnerProductSpace.MetricAmended.dysonUnitary Ω ⟨u⟩)
        (InnerProductSpace.MetricAmended.dysonUnitary Ω ⟨v⟩) =
      ContinuousLinearMap.dysonDoubleBra (ContinuousLinearMap.dysonMetric Ω) u v := by
  rw [InnerProductSpace.MetricAmended.dysonUnitary_apply,
    InnerProductSpace.MetricAmended.dysonUnitary_apply,
    ContinuousLinearMap.dysonDoubleBra_apply, ContinuousLinearMap.inner_dysonMetric]

end DysonConverse

/-! ### Part 2: General Odd-`ρ` Two-Level Unfoldings and Near-EP Behaviour -/

section TwoLevelOddUnfolding

/-- Exact discriminant identity for `twoLevelRealCharpoly ρ t`:
`(2 * B_ρ(t))^2 - 4 * t^2 * (4 - t^2)^ρ = 4 * (D_ρ(t)^2 + B_ρ(t)^2 * (1 - t^2))`. -/
theorem twoLevelRealCharpoly_disc_eq (ρ : ℕ) (t : ℝ) :
    (2 * twoLevelB ρ t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ ρ) =
      4 * (twoLevelD ρ t ^ 2 + twoLevelB ρ t ^ 2 * (1 - t ^ 2)) := by
  rw [twoLevelB_def, twoLevelD_def]
  have hprod : (2 + t) ^ ρ * (2 - t) ^ ρ = (4 - t ^ 2) ^ ρ := by
    rw [← mul_pow]; ring_nf
  linear_combination 4 * t ^ 2 * hprod

private lemma pow_add_pow_sq_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (m : ℕ) :
    (u ^ 2 + v ^ 2) ^ 2 * (u * v) ^ m ≤ (u ^ (m + 2) + v ^ (m + 2)) ^ 2 := by
  have hid : (u ^ (m + 2) + v ^ (m + 2)) ^ 2 - (u ^ 2 + v ^ 2) ^ 2 * (u * v) ^ m =
      (u ^ m - v ^ m) * (u ^ (m + 4) - v ^ (m + 4)) := by ring
  have hnn : 0 ≤ (u ^ m - v ^ m) * (u ^ (m + 4) - v ^ (m + 4)) := by
    rcases le_total u v with huv | hvu
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ hu huv m))
        (sub_nonpos.mpr (pow_le_pow_left₀ hu huv (m + 4)))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu m))
        (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu (m + 4)))
  linarith

/-- For every exponent $\rho \ge 2$ and every $|t| < 2$, the discriminant of
`twoLevelRealCharpoly ρ t` is strictly positive. -/
theorem twoLevelRealCharpoly_disc_pos_of_abs_lt_two {ρ : ℕ} (hρ : 2 ≤ ρ) {t : ℝ}
    (ht : |t| < 2) :
    0 < (2 * twoLevelB ρ t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ht
  have ht2 : t ^ 2 < 4 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  set u : ℝ := 2 + t; set v : ℝ := 2 - t
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have huv : u * v = 4 - t ^ 2 := by dsimp [u, v]; ring
  have hbase : 0 < (u ^ 2 + v ^ 2) ^ 2 - 4 * t ^ 2 * (u * v) ^ 2 := by
    rw [show (u ^ 2 + v ^ 2) ^ 2 - 4 * t ^ 2 * (u * v) ^ 2 =
      4 * ((4 - t ^ 2) ^ 2 + t ^ 4 * (8 - t ^ 2)) by dsimp [u, v]; ring]
    have h4 : 0 < 4 - t ^ 2 := by linarith
    have h8 : 0 < 8 - t ^ 2 := by linarith
    positivity
  have hmon := pow_add_pow_sq_ge hu.le hv.le m
  have hmul := mul_pos (pow_pos (mul_pos hu hv) m) hbase
  have hexp : (2 * twoLevelB (m + 2) t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ (m + 2)) =
      (u ^ (m + 2) + v ^ (m + 2)) ^ 2 - 4 * t ^ 2 * (u * v) ^ (m + 2) := by
    rw [twoLevelB_def, huv]; dsimp [u, v]; ring
  have hid : (u * v) ^ m * ((u ^ 2 + v ^ 2) ^ 2 - 4 * t ^ 2 * (u * v) ^ 2) =
      (u ^ 2 + v ^ 2) ^ 2 * (u * v) ^ m - 4 * t ^ 2 * (u * v) ^ (m + 2) := by
    rw [pow_add]; ring
  linarith

/-- For every $\rho \ge 1$ and $0 < |t| < 2$, `twoLevelRealCharpoly ρ t` splits over $\mathbb{R}$
with two strictly positive roots. -/
theorem twoLevelRealCharpoly_pos_roots_of_abs_lt_two {ρ : ℕ} (hρ : 1 ≤ ρ) {t : ℝ}
    (ht0 : t ≠ 0) (ht2 : |t| < 2) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      twoLevelRealCharpoly ρ t = (X - C r₁) * (X - C r₂) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ2
  · have ht2_sq : t ^ 2 < 4 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    exact ⟨4 - t ^ 2, t ^ 2, by linarith, sq_pos_iff.mpr ht0, twoLevelRealCharpoly_one t⟩
  · have hdisc : 0 ≤ (2 * twoLevelB ρ t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ ρ) :=
      (twoLevelRealCharpoly_disc_pos_of_abs_lt_two hρ2 ht2).le
    have htr : 0 < 2 * twoLevelB ρ t := mul_pos two_pos (twoLevelB_pos ρ t)
    have h4 : 0 < 4 - t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    have hdet : 0 < t ^ 2 * (4 - t ^ 2) ^ ρ := mul_pos (sq_pos_iff.mpr ht0) (pow_pos h4 ρ)
    have hr1 : 0 < (2 * twoLevelB ρ t + Real.sqrt ((2 * twoLevelB ρ t) ^ 2 -
        4 * (t ^ 2 * (4 - t ^ 2) ^ ρ))) / 2 := by
      linarith [Real.sqrt_nonneg ((2 * twoLevelB ρ t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ ρ))]
    exact ⟨_, _, hr1, (quad_lower_root_pos_iff htr hdisc).mpr hdet,
      by rw [twoLevelRealCharpoly_def]; exact quad_factor_of_disc_nonneg hdisc⟩

/-- For every odd exponent $\rho = 2k + 1$ and every $t \in \mathbb{R}$, the discriminant of
`twoLevelRealCharpoly (2 * k + 1) t` is nonnegative (all eigenvalues are real globally). -/
theorem twoLevelRealCharpoly_odd_disc_nonneg (k : ℕ) (t : ℝ) :
    0 ≤ (2 * twoLevelB (2 * k + 1) t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ (2 * k + 1)) := by
  rcases lt_or_ge |t| 2 with ht2 | ht2
  · cases k with
    | zero =>
      rw [Nat.mul_zero, zero_add, twoLevelB_one, pow_one,
        show (2 * 2 : ℝ) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2)) = 4 * (2 - t ^ 2) ^ 2 by ring]
      positivity
    | succ k => exact (twoLevelRealCharpoly_disc_pos_of_abs_lt_two (by omega) ht2).le
  · have h4 : 4 - t ^ 2 ≤ 0 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    have hdet : t ^ 2 * (4 - t ^ 2) ^ (2 * k + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (Odd.pow_nonpos ⟨k, rfl⟩ h4)
    linarith [sq_nonneg (2 * twoLevelB (2 * k + 1) t)]

/-- For every odd exponent $\rho = 2k + 1$, all real eigenvalues of `twoLevelRealCharpoly` are
strictly positive if and only if $0 < |t| < 2$ (`13arev.tex:983-985`). -/
theorem twoLevelRealCharpoly_odd_all_roots_pos_iff (k : ℕ) (t : ℝ) :
    (∀ r : ℝ, (twoLevelRealCharpoly (2 * k + 1) t).IsRoot r → 0 < r) ↔
      0 < |t| ∧ |t| < 2 := by
  constructor
  · intro hall
    have hdisc := twoLevelRealCharpoly_odd_disc_nonneg k t
    have hfac := quad_factor_of_disc_nonneg hdisc
    rw [← twoLevelRealCharpoly_def] at hfac
    set d := (2 * twoLevelB (2 * k + 1) t) ^ 2 - 4 * (t ^ 2 * (4 - t ^ 2) ^ (2 * k + 1))
    let r₁ : ℝ := (2 * twoLevelB (2 * k + 1) t + Real.sqrt d) / 2
    let r₂ : ℝ := (2 * twoLevelB (2 * k + 1) t - Real.sqrt d) / 2
    have hr1 : 0 < r₁ := hall r₁ (by rw [hfac, Polynomial.IsRoot.def, eval_mul]; simp [r₁])
    have hr2 : 0 < r₂ := hall r₂ (by rw [hfac, Polynomial.IsRoot.def, eval_mul]; simp [r₂])
    have hprod : r₁ * r₂ = t ^ 2 * (4 - t ^ 2) ^ (2 * k + 1) := by
      have hid : r₁ * r₂ = ((2 * twoLevelB (2 * k + 1) t) ^ 2 - (Real.sqrt d) ^ 2) / 4 := by
        dsimp [r₁, r₂]; ring
      rw [hid, Real.sq_sqrt hdisc]; dsimp [d]; ring
    have hdet_pos : 0 < t ^ 2 * (4 - t ^ 2) ^ (2 * k + 1) := hprod ▸ mul_pos hr1 hr2
    have ht0 : t ≠ 0 := fun h0 ↦ by subst h0; simp at hdet_pos
    have h4_pos : 0 < 4 - t ^ 2 := by
      by_contra hle; rw [not_lt] at hle
      have : t ^ 2 * (4 - t ^ 2) ^ (2 * k + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (Odd.pow_nonpos ⟨k, rfl⟩ hle)
      linarith
    refine ⟨abs_pos.mpr ht0, ?_⟩
    rw [← sq_abs t] at h4_pos; nlinarith [abs_nonneg t]
  · rintro ⟨ht0, ht2⟩ r hr
    obtain ⟨r₁, r₂, hr₁, hr₂, hfac⟩ :=
      twoLevelRealCharpoly_pos_roots_of_abs_lt_two (by omega : 1 ≤ 2 * k + 1)
        (abs_pos.mp ht0) ht2
    rw [hfac, Polynomial.IsRoot.def] at hr
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with rfl | rfl <;> assumption

/-- Indefinite Krein regime for general odd $\rho = 2k + 1$ when $|t| > 2$: one real root is
strictly negative and the other is strictly positive. -/
theorem twoLevelRealCharpoly_odd_indefinite_of_two_lt_abs (k : ℕ) {t : ℝ} (ht : 2 < |t|) :
    ∃ r₁ r₂ : ℝ, r₁ < 0 ∧ 0 < r₂ ∧
      twoLevelRealCharpoly (2 * k + 1) t = (X - C r₁) * (X - C r₂) := by
  have hdisc := twoLevelRealCharpoly_odd_disc_nonneg k t
  have htr : 0 < 2 * twoLevelB (2 * k + 1) t := mul_pos two_pos (twoLevelB_pos (2 * k + 1) t)
  have h4 : 4 - t ^ 2 < 0 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have ht2_pos : 0 < t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hdet_neg := mul_neg_of_pos_of_neg ht2_pos (Odd.pow_neg ⟨k, rfl⟩ h4)
  have hr₂ : 0 < (2 * twoLevelB (2 * k + 1) t + Real.sqrt ((2 * twoLevelB (2 * k + 1) t) ^ 2 -
      4 * (t ^ 2 * (4 - t ^ 2) ^ (2 * k + 1)))) / 2 := by
    linarith [Real.sqrt_nonneg ((2 * twoLevelB (2 * k + 1) t) ^ 2 -
      4 * (t ^ 2 * (4 - t ^ 2) ^ (2 * k + 1)))]
  exact ⟨_, _, (quad_lower_root_neg_iff htr hdisc).mpr hdet_neg, hr₂,
    by rw [twoLevelRealCharpoly_def, quad_factor_of_disc_nonneg hdisc, mul_comm]⟩

/-- Vanishing first derivative at $t = 0$ of the rescaled two-level metric trace
(`Figure zacal5x`). -/
theorem twoLevelMetric_rescaled_trace_hasDerivAt_zero (ρ : ℕ) :
    HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (-(ρ : ℤ)) * (2 * twoLevelB ρ s)) 0 0 := by
  have h1 := ((hasDerivAt_id' (0 : ℝ)).const_add 2).pow ρ
  have h2 := (show HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) 0 by
    simpa using (hasDerivAt_const (0 : ℝ) 2).fun_sub (hasDerivAt_id' (0 : ℝ))).pow ρ
  have hsum := h1.add h2
  rw [show (ρ : ℝ) * (2 + 0) ^ (ρ - 1) * 1 + (ρ : ℝ) * (2 - 0) ^ (ρ - 1) * (-1) = 0 by ring]
    at hsum
  have hscaled := hsum.const_mul ((2 : ℝ) ^ (-(ρ : ℤ)))
  rw [mul_zero] at hscaled
  refine hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, Pi.pow_apply]; rw [twoLevelB_def]; ring

/-- Vanishing first derivative at $t = 0$ of the rescaled two-level metric determinant
(`Figure zacal5x`). -/
theorem twoLevelMetric_rescaled_det_hasDerivAt_zero (ρ : ℕ) :
    HasDerivAt (fun s : ℝ ↦ (4 : ℝ) ^ (-(ρ : ℤ)) * (s ^ 2 * (4 - s ^ 2) ^ ρ)) 0 0 := by
  have hsq := (hasDerivAt_id (0 : ℝ)).pow 2
  have hpow := ((hasDerivAt_const (0 : ℝ) 4).sub hsq).pow ρ
  simpa using (hsq.mul hpow).const_mul ((4 : ℝ) ^ (-(ρ : ℤ)))

/-- Even symmetry in $t$ and flat $O(t^2)$ behaviour near $t = 0$ for the rescaled two-level
metric trace and determinant (`Figure zacal5x`, `13arev.tex:1032-1040, 1063-1070`). -/
theorem twoLevelMetric_rescaled_even_in_t (ρ : ℕ) (t : ℝ) :
    ((2 : ℝ) ^ (-(ρ : ℤ)) * (2 * twoLevelB ρ (-t)) =
      (2 : ℝ) ^ (-(ρ : ℤ)) * (2 * twoLevelB ρ t)) ∧
    ((4 : ℝ) ^ (-(ρ : ℤ)) * ((-t) ^ 2 * (4 - (-t) ^ 2) ^ ρ) =
      (4 : ℝ) ^ (-(ρ : ℤ)) * (t ^ 2 * (4 - t ^ 2) ^ ρ)) ∧
    HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (-(ρ : ℤ)) * (2 * twoLevelB ρ s)) 0 0 ∧
    HasDerivAt (fun s : ℝ ↦ (4 : ℝ) ^ (-(ρ : ℤ)) * (s ^ 2 * (4 - s ^ 2) ^ ρ)) 0 0 :=
  ⟨by rw [twoLevelB_neg], by rw [neg_sq],
    twoLevelMetric_rescaled_trace_hasDerivAt_zero ρ,
    twoLevelMetric_rescaled_det_hasDerivAt_zero ρ⟩

end TwoLevelOddUnfolding

/-! ### Part 3: Four-Level Spectral Bounds, Rescaling, and Prolongation (`Section 5`) -/

section FourLevelExtensions

/-- Exact four-root factorization of `(fourLevelMetric0 t).charpoly` for $|t| \le 1$
(`Figure zacal0`, `13arev.tex:1220-1255`): $(1 - u)^3$, $(1 - u)^2 (1 + u)$,
$(1 - u)(1 + u)^2$, and $(1 + u)^3$ where $u = \sqrt{1 - t^2}$. -/
theorem fourLevelMetric0_charpoly_factor_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    (fourLevelMetric0 t).charpoly =
      (X - C (((1 - Real.sqrt (1 - t ^ 2)) ^ 3 : ℝ) : ℂ)) *
        (X - C (((1 - Real.sqrt (1 - t ^ 2)) ^ 2 * (1 + Real.sqrt (1 - t ^ 2)) : ℝ) : ℂ)) *
        (X - C (((1 - Real.sqrt (1 - t ^ 2)) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 : ℝ) : ℂ)) *
        (X - C (((1 + Real.sqrt (1 - t ^ 2)) ^ 3 : ℝ) : ℂ)) := by
  have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hu_sq : (Real.sqrt (1 - t ^ 2) : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by
    norm_cast; exact Real.sq_sqrt (sub_nonneg.mpr ht2)
  have htC : (t : ℂ) ^ 2 = 1 - (Real.sqrt (1 - t ^ 2) : ℂ) ^ 2 := by linear_combination hu_sq
  have ht6 : (t : ℂ) ^ 6 = (1 - (Real.sqrt (1 - t ^ 2) : ℂ) ^ 2) ^ 3 := by
    rw [show (t : ℂ) ^ 6 = ((t : ℂ) ^ 2) ^ 3 by ring, htC]
  rw [fourLevelMetric0_charpoly]; push_cast; rw [ht6, htC]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]; ring

/-- Global eigenvalue bound $0 \le r \le 8$ on $|t| \le 1$ for `fourLevelMetric0 t`
(`Figure zacal0`, `13arev.tex:1220-1223`). -/
theorem fourLevelMetric0_root_le_eight {t : ℝ} (ht : |t| ≤ 1) {r : ℝ}
    (hr : (fourLevelMetric0 t).charpoly.IsRoot (r : ℂ)) : 0 ≤ r ∧ r ≤ 8 := by
  set u : ℝ := Real.sqrt (1 - t ^ 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg t])
  rw [fourLevelMetric0_charpoly_factor_of_abs_le_one ht, Polynomial.IsRoot.def] at hr
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hr
  rcases hr with ((h1 | h2) | h3) | h4
  · obtain rfl := Complex.ofReal_injective h1
    have hpow : (1 - u) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    exact ⟨by positivity, by linarith⟩
  · obtain rfl := Complex.ofReal_injective h2
    exact ⟨mul_nonneg (sq_nonneg _) (by linarith), by nlinarith⟩
  · obtain rfl := Complex.ofReal_injective h3
    exact ⟨mul_nonneg (by linarith) (sq_nonneg _), by nlinarith⟩
  · obtain rfl := Complex.ofReal_injective h4
    have hpow : (1 + u) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    exact ⟨by positivity, by linarith⟩

/-- Uniqueness of the global maximum eigenvalue $8$ at the exceptional point $t = 0$
(`Figure zacal0`, `13arev.tex:1220-1223`): for $|t| \le 1$, $8$ is a characteristic root of
$\Theta_0^{(4)}(t)$ if and only if $t = 0$. -/
theorem fourLevelMetric0_root_eq_eight_iff {t : ℝ} (ht : |t| ≤ 1) :
    (fourLevelMetric0 t).charpoly.IsRoot (8 : ℂ) ↔ t = 0 := by
  have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  set u : ℝ := Real.sqrt (1 - t ^ 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg t])
  have hu_sq : u ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht2)
  constructor
  · intro hr
    rw [fourLevelMetric0_charpoly_factor_of_abs_le_one ht, Polynomial.IsRoot.def] at hr
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hr
    rw [← show ((8 : ℝ) : ℂ) = (8 : ℂ) by norm_num] at hr
    rcases hr with ((h1 | h2) | h3) | h4
    · have := Complex.ofReal_injective h1; exfalso; nlinarith
    · have := Complex.ofReal_injective h2; exfalso; nlinarith
    · have := Complex.ofReal_injective h3; exfalso; nlinarith
    · have hpow : (1 + u) ^ 3 = 8 := (Complex.ofReal_injective h4).symm
      have hu_eq : u = 1 := by nlinarith
      rw [hu_eq] at hu_sq; nlinarith
  · rintro rfl; rw [fourLevelMetric0_zero_spectrum.1, Polynomial.IsRoot.def]; simp

/-- Absence of real eigenvalues of `fourLevelMetric0 t` for $|t| > 1$, $|t| \neq 2$
(`Figure zacal0`, `13arev.tex:1243-1255`). -/
theorem fourLevelMetric0_no_real_root_of_one_lt_abs_ne_two {t : ℝ} (ht1 : 1 < |t|)
    (ht2 : |t| ≠ 2) (r : ℝ) :
    ¬ (fourLevelMetric0 t).charpoly.IsRoot (r : ℂ) := by
  have ht2_gt : 1 < t ^ 2 := by rw [← sq_abs t] at *; nlinarith [abs_nonneg t]
  have ht2_ne : t ^ 2 ≠ 4 := fun h ↦ ht2 (by rw [← sq_abs t] at h; nlinarith [abs_nonneg t])
  have hdisc1 : (2 * t ^ 2) ^ 2 - 4 * t ^ 6 < 0 := by
    nlinarith [sq_pos_of_pos (zero_lt_one.trans ht2_gt)]
  have hdisc2 : (-(6 * t ^ 2 - 8)) ^ 2 - 4 * t ^ 6 < 0 := by
    rw [show (-(6 * t ^ 2 - 8)) ^ 2 - 4 * t ^ 6 = -4 * (t ^ 2 - 1) * (t ^ 2 - 4) ^ 2 by ring]
    nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr ht2_ne)]
  intro hr
  rw [fourLevelMetric0_charpoly, Polynomial.IsRoot.def, eval_mul] at hr
  rcases mul_eq_zero.mp hr with hq1 | hq2
  · apply quad_no_real_root_of_disc_neg hdisc1 r
    rw [Polynomial.IsRoot.def]; simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      at hq1 ⊢
    exact Complex.ofReal_injective (by push_cast; exact hq1)
  · apply quad_no_real_root_of_disc_neg hdisc2 r
    rw [Polynomial.IsRoot.def]; simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      at hq2 ⊢
    exact Complex.ofReal_injective (by push_cast; linear_combination hq2)

/-- At the exceptional boundary $|t| = 2$, `-8` is a real characteristic root of
`fourLevelMetric0 t`. -/
theorem fourLevelMetric0_isRoot_neg_eight_of_abs_eq_two {t : ℝ} (ht : |t| = 2) :
    (fourLevelMetric0 t).charpoly.IsRoot (-8 : ℂ) := by
  have hsq : (t : ℂ) ^ 2 = 4 := by
    exact_mod_cast (show t ^ 2 = 4 by rw [← sq_abs t, ht]; norm_num)
  rw [fourLevelMetric0_charpoly, Polynomial.IsRoot.def, eval_mul]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  rw [show (t : ℂ) ^ 6 = ((t : ℂ) ^ 2) ^ 3 by ring, hsq]; norm_num

/-- Exact rescaled diagonalization at $t = 1$ (`Figure sizacali`, `13arev.tex:1321-1328`):
$4^{-\rho} \Theta_\rho^{(4)}(1) = \mathrm{diag}((1/4)^\rho, (3/4)^\rho, (5/4)^\rho, (7/4)^\rho)$.
-/
theorem fourLevelMetric_rescaled_one (ρ : ℕ) :
    ((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ 1 =
      Matrix.diagonal (vec4 (((1 / 4 : ℝ) ^ ρ : ℝ) : ℂ) (((3 / 4 : ℝ) ^ ρ : ℝ) : ℂ)
        (((5 / 4 : ℝ) ^ ρ : ℝ) : ℂ) (((7 / 4 : ℝ) ^ ρ : ℝ) : ℂ)) := by
  have hH1 : fourLevelH 1 = Matrix.diagonal (vec4 (1 : ℂ) 3 5 7) := by
    rw [fourLevelH_def, twoLevelSqrt_eq_zero_iff.mpr (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat4_def, vec4_def]
  have hmet1 : fourLevelMetric ρ 1 =
      Matrix.diagonal (vec4 ((1 : ℂ) ^ ρ) ((3 : ℂ) ^ ρ) ((5 : ℂ) ^ ρ) ((7 : ℂ) ^ ρ)) := by
    rw [fourLevelMetric_def, hamiltonianMetric_def, fourLevelMetric0_one.1, Matrix.one_mul, hH1,
      Matrix.diagonal_pow]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_); fin_cases i <;> simp [vec4_def]
  rw [hmet1]; ext i j; fin_cases i <;> fin_cases j <;> simp [vec4_def, inv_mul_eq_div, div_pow]

private lemma two_pos_roots_of_sign_alt {p : ℝ[X]} {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀)
    (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂) (hp₀ : 0 < p.eval a₀) (hp₁ : p.eval a₁ < 0)
    (hp₂ : 0 < p.eval a₂) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ p.IsRoot r₁ ∧ p.IsRoot r₂ := by
  obtain ⟨r₁, hr₁, hroot₁⟩ := intermediate_value_Icc' h₀₁.le p.continuous.continuousOn
    ⟨hp₁.le, hp₀.le⟩
  obtain ⟨r₂, hr₂, hroot₂⟩ := intermediate_value_Icc h₁₂.le p.continuous.continuousOn
    ⟨hp₁.le, hp₂.le⟩
  exact ⟨r₁, r₂, ha₀.trans_lt (lt_of_le_of_ne hr₁.1 fun h ↦ by linarith [h ▸ hroot₁]),
    (lt_of_le_of_ne hr₁.2 fun h ↦ by linarith [h ▸ hroot₁]).trans
      (lt_of_le_of_ne hr₂.1 fun h ↦ by linarith [h ▸ hroot₂]), hroot₁, hroot₂⟩

/-- Survival of the two smaller strictly positive real roots past the complexification thresholds
$t_1, t_2, t_3$ (`Figure sizacali`, `13arev.tex:1351-1354`): at $t = 101/100$ ($\rho = 1$),
$t = 1035/1000$ ($\rho = 2$), and $t = 1085/1000$ ($\rho = 3$), each quartic characteristic
polynomial retains at least two distinct strictly positive real roots $0 < r_1 < r_2$. -/
theorem fourLevelRealCharpoly_two_smaller_roots_pos_beyond_threshold :
    (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
      (fourLevelRealCharpoly₁ (101 / 100)).IsRoot r₁ ∧
      (fourLevelRealCharpoly₁ (101 / 100)).IsRoot r₂) ∧
    (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
      (fourLevelRealCharpoly₂ (1035 / 1000)).IsRoot r₁ ∧
      (fourLevelRealCharpoly₂ (1035 / 1000)).IsRoot r₂) ∧
    (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
      (fourLevelRealCharpoly₃ (1085 / 1000)).IsRoot r₁ ∧
      (fourLevelRealCharpoly₃ (1085 / 1000)).IsRoot r₂) := by
  refine ⟨?_, ?_, ?_⟩
  · refine two_pos_roots_of_sign_alt (a₀ := 0) (a₁ := 2) (a₂ := 4)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
      · simp only [fourLevelRealCharpoly₁_def, quarticPoly_def, eval_add, eval_mul, eval_pow,
          eval_C, eval_X]; norm_num
  · refine two_pos_roots_of_sign_alt (a₀ := 0) (a₁ := 4) (a₂ := 20)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
      · simp only [fourLevelRealCharpoly₂_def, quarticPoly_def, eval_add, eval_mul, eval_pow,
          eval_C, eval_X]; norm_num
  · refine two_pos_roots_of_sign_alt (a₀ := 0) (a₁ := 10) (a₂ := 100)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
      · simp only [fourLevelRealCharpoly₃_def, quarticPoly_def, eval_add, eval_mul, eval_pow,
          eval_C, eval_X]; norm_num

end FourLevelExtensions

end Papers.arxiv_2408_02491
