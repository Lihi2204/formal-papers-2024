module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16394.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Optimal Radar Receive Combiner, `(\mathcal{P}3)`–`(\mathcal{P}4)` Reduction, and Helpers

Formalization of the joint sum-SE maximization feasibility sets `(\mathcal{P}1)`,
`(\mathcal{P}3)`, and `(\mathcal{P}4)`, multi-user reduction from downlink sum spectral efficiency
to the radar interference trace `radarInterfTerm`, radar-free upper bounds, Rayleigh-quotient
optimality of `\mathbf{w}_z^\star` (Proposition 2 Part A), Sherman–Morrison rank-one reduction
(Appendix D), and shared quadratic-form identities for Papazafeiropoulos, Kourtessis, and
Chatzinotas (`arXiv:2404.16394v1`).

## Main declarations

- `IsFeasibleP3`, `IsFeasibleP1`, `IsFeasibleP4`: feasible sets for `(\mathcal{P}3)`,
  `(\mathcal{P}1)`, and `(\mathcal{P}4)`.
- `quadForm_re_nonneg_of_posSemidef`, `quadForm_eq_ofReal_re_of_posSemidef`,
  `quadForm_pos_of_posDef`, `mul_inv_mulVec_of_posDef`, `star_dotProduct_swap`,
  `vecMulVec_mulVec_eq`, `posDef_cauchy_schwarz`, `vecNormSq_eq_zero_iff`, `vecNormSq_star`,
  `vecNormSq_smul`, `hermitian_dotProduct_mulVec_symm`: quadratic-form and norm identities.
- `radarInterfTerm_nonneg`, `radarInterfTerm_covRSk`, `commSINRGauss_anti_of_radarInterfTerm_le`,
  `commSINRGauss_strictAnti_of_radarInterfTerm_lt`,
  `sumSE_commSINRGauss_anti_of_radarInterfTerm_le`, `commSINRGauss_le_commSINRNoRadarGauss`,
  `commSINRGauss_eq_commSINRNoRadarGauss_iff`, `sumSE_commSINRGauss_le_noRadar`: multi-user
  monotonicity reduction and radar-free SINR/SE bounds.
- `radarTotalCov`, `posDef_radarTotalCov`, `isUnit_radarTotalCov`, `optRadarCombiner`,
  `closedFormRadarSINR_le_rayleigh`, `closedFormRadarSINR_optRadarCombiner`, `radarGainThreshold`,
  `exists_closedFormRadarSINR_ge_iff`, `isFeasibleP3_optRadarCombiner_of_isFeasibleP4`,
  `radarTotalCov_inv_quadForm_vecMulVec`, `radarTotalCov_inv_quadForm_vecMulVec_of_unit`:
  Rayleigh-quotient combiner optimality and Sherman–Morrison specialization.

## Source correspondence

- Section IV (`\label{SumSEMaximizationDesign}`): problem `(\mathcal{P}1)`
  (`\label{Maximization1}`–`\label{Maximization30}`).
- Section IV.B (`\label{ProblemFormulation3}`): problem `(\mathcal{P}3)`
  (`\label{Maximization3}`–`\label{Maximization213}`), Proposition 2 (`\label{Proposition1}`),
  and radar-free SINR (`\label{maxsinr1}`).
- Appendix D (`\label{Prop1}`): Rayleigh-quotient optimal combiner `\mathbf{w}_z^\star` and
  Sherman–Morrison reduction to `(\mathcal{P}4)`.
-/

public section

namespace Papers.arxiv_2404_16394

open scoped Matrix ComplexOrder MatrixOrder BigOperators

noncomputable section

/-! ### Section IV & IV.B: Optimization Problems `(P1)`, `(P3)`, `(P4)` -/

/-- Feasibility of `(w, uBar)` for radar subproblem `(\mathcal{P}3)`. -/
def IsFeasibleP3 {Z Q : ℕ} (γr pMax σrSq : ℝ) (a : Fin Z → Fin Q → ℂ) (α : Fin Z → ℂ)
    (Arad : Matrix (Fin Q) (Fin Q) ℂ) (w uBar : Fin Z → Fin Q → ℂ) : Prop :=
  (∀ z : Fin Z, γr ≤ closedFormRadarSINR (w z) (uBar z) (a z) (α z) σrSq Arad) ∧
    (∑ z : Fin Z, vecNormSq (uBar z)) ≤ pMax
@[simp] theorem isFeasibleP3_iff {Z Q : ℕ} {γr pMax σrSq : ℝ} {a : Fin Z → Fin Q → ℂ}
    {α : Fin Z → ℂ} {Arad : Matrix (Fin Q) (Fin Q) ℂ} {w uBar : Fin Z → Fin Q → ℂ} :
    IsFeasibleP3 γr pMax σrSq a α Arad w uBar ↔
      (∀ z : Fin Z, γr ≤ closedFormRadarSINR (w z) (uBar z) (a z) (α z) σrSq Arad) ∧
        (∑ z : Fin Z, vecNormSq (uBar z)) ≤ pMax := by rfl

/-- Joint feasibility for problem `(\mathcal{P}1)` combining `(\mathcal{P}3)` and STAR-RIS ES. -/
def IsFeasibleP1 {N Z Q : ℕ} (γr pMax σrSq : ℝ) (a : Fin Z → Fin Q → ℂ) (α : Fin Z → ℂ)
    (Arad : Matrix (Fin Q) (Fin Q) ℂ) (w uBar : Fin Z → Fin Q → ℂ)
    (θt θr : Fin N → ℂ) (βt βr : Fin N → ℝ) : Prop :=
  IsFeasibleP3 γr pMax σrSq a α Arad w uBar ∧
    IsStarRisPhase θt θr ∧ IsEnergySplittingAmplitude βt βr
@[simp] theorem isFeasibleP1_iff {N Z Q : ℕ} {γr pMax σrSq : ℝ} {a : Fin Z → Fin Q → ℂ}
    {α : Fin Z → ℂ} {Arad : Matrix (Fin Q) (Fin Q) ℂ} {w uBar : Fin Z → Fin Q → ℂ}
    {θt θr : Fin N → ℂ} {βt βr : Fin N → ℝ} :
    IsFeasibleP1 γr pMax σrSq a α Arad w uBar θt θr βt βr ↔
      IsFeasibleP3 γr pMax σrSq a α Arad w uBar ∧
        IsStarRisPhase θt θr ∧ IsEnergySplittingAmplitude βt βr := by rfl

/-- Feasibility of `uBar` for reduced radar transmit subproblem `(\mathcal{P}4)`. -/
def IsFeasibleP4 {Z Q : ℕ} (γBar : Fin Z → ℝ) (pMax : ℝ) (a uBar : Fin Z → Fin Q → ℂ) : Prop :=
  (∀ z : Fin Z, γBar z ≤ ‖a z ⬝ᵥ uBar z‖ ^ 2) ∧ (∑ z : Fin Z, vecNormSq (uBar z)) ≤ pMax
@[simp] theorem isFeasibleP4_iff {Z Q : ℕ} {γBar : Fin Z → ℝ} {pMax : ℝ}
    {a uBar : Fin Z → Fin Q → ℂ} :
    IsFeasibleP4 γBar pMax a uBar ↔
      (∀ z : Fin Z, γBar z ≤ ‖a z ⬝ᵥ uBar z‖ ^ 2) ∧ (∑ z : Fin Z, vecNormSq (uBar z)) ≤ pMax := by
  rfl

/-! ### Shared Quadratic-Form, Matrix, and Vector Norm Identities -/

/-- For positive-semidefinite `R`, every quadratic form `(star u ⬝ᵥ (R *ᵥ u)).re` is
nonnegative. -/
theorem quadForm_re_nonneg_of_posSemidef {Q : ℕ} {R : Matrix (Fin Q) (Fin Q) ℂ}
    (hR : R.PosSemidef) (u : Fin Q → ℂ) : 0 ≤ (star u ⬝ᵥ (R *ᵥ u)).re :=
  (Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg u)).1

/-- For positive-semidefinite `M`, the quadratic form `star x ⬝ᵥ (M *ᵥ x)` is real-valued. -/
theorem quadForm_eq_ofReal_re_of_posSemidef {Q : ℕ} {M : Matrix (Fin Q) (Fin Q) ℂ}
    (hM : M.PosSemidef) (x : Fin Q → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = ((star x ⬝ᵥ (M *ᵥ x)).re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).2.symm

/-- For positive-definite `M` and nonzero `x`, `(star x ⬝ᵥ (M *ᵥ x)).re` is strictly positive. -/
theorem quadForm_pos_of_posDef {Q : ℕ} {M : Matrix (Fin Q) (Fin Q) ℂ}
    (hM : M.PosDef) {x : Fin Q → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hx)).1

/-- Left multiplication by `M` cancels `M⁻¹ *ᵥ y` when `M` is positive definite. -/
theorem mul_inv_mulVec_of_posDef {Q : ℕ} {M : Matrix (Fin Q) (Fin Q) ℂ}
    (hM : M.PosDef) (y : Fin Q → ℂ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mulVec]

/-- Conjugate symmetry `star (star u ⬝ᵥ v) = star v ⬝ᵥ u` for complex dot products. -/
theorem star_dotProduct_swap {Q : ℕ} (u v : Fin Q → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by simp [dotProduct, mul_comm]

/-- Action of a rank-one outer product `Matrix.vecMulVec u v` on a vector `x`. -/
theorem vecMulVec_mulVec_eq {Q : ℕ} (u v x : Fin Q → ℂ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem star_inv_mulVec_dotProduct_mulVec {Q : ℕ} {M : Matrix (Fin Q) (Fin Q) ℂ}
    (hM : M.PosDef) (x y : Fin Q → ℂ) :
    star (M⁻¹ *ᵥ y) ⬝ᵥ (M *ᵥ x) = star y ⬝ᵥ x := by
  rw [Matrix.star_mulVec, hM.inv.isHermitian.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.vecMul_one]

/-- Positive-definite Cauchy–Schwarz inequality
`‖star x ⬝ᵥ y‖^2 ≤ Re(xᴴ M x) * Re(yᴴ M⁻¹ y)`. -/
theorem posDef_cauchy_schwarz {Q : ℕ} {M : Matrix (Fin Q) (Fin Q) ℂ}
    (hM : M.PosDef) (x y : Fin Q → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ (M *ᵥ x)).re * (star y ⬝ᵥ (M⁻¹ *ᵥ y)).re := by
  by_cases hy : y = 0
  · subst hy; simp
  · set c : ℂ := star x ⬝ᵥ y
    set d : ℝ := (star y ⬝ᵥ (M⁻¹ *ᵥ y)).re
    have hd_pos : 0 < d := quadForm_pos_of_posDef hM.inv hy
    set z : Fin Q → ℂ := (d : ℂ) • x - star c • (M⁻¹ *ᵥ y)
    have hz_nonneg := quadForm_re_nonneg_of_posSemidef hM.posSemidef z
    have hMy := mul_inv_mulVec_of_posDef hM y
    have hyM : star (M⁻¹ *ᵥ y) ⬝ᵥ y = (d : ℂ) := by
      rw [← star_dotProduct_swap y (M⁻¹ *ᵥ y),
        quadForm_eq_ofReal_re_of_posSemidef hM.inv.posSemidef y]
      exact Complex.conj_ofReal d
    have hcross : star (M⁻¹ *ᵥ y) ⬝ᵥ (M *ᵥ x) = star c := by
      rw [star_inv_mulVec_dotProduct_mulVec hM x y, ← star_dotProduct_swap x y]
    have hcalc : star z ⬝ᵥ (M *ᵥ z) =
        ((d : ℂ) ^ 2) * (star x ⬝ᵥ (M *ᵥ x)) - (d : ℂ) * (c * star c) := by
      have hd_star : star (d : ℂ) = (d : ℂ) := Complex.conj_ofReal d
      simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hMy, star_sub, star_smul, star_star,
        sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hyM, hcross, hd_star]
      change (d : ℂ) * ((d : ℂ) * (star x ⬝ᵥ (M *ᵥ x)) - c * star c) -
          star c * ((d : ℂ) * c - c * (d : ℂ)) = _
      ring
    have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hexp : (star z ⬝ᵥ (M *ᵥ z)).re = d ^ 2 * (star x ⬝ᵥ (M *ᵥ x)).re - d * ‖c‖ ^ 2 := by
      rw [hcalc, quadForm_eq_ofReal_re_of_posSemidef hM.posSemidef x, hcc]; norm_cast
    rw [hexp] at hz_nonneg
    nlinarith [hz_nonneg, hd_pos]

/-- `vecNormSq v = 0` if and only if `v = 0`. -/
theorem vecNormSq_eq_zero_iff {n : ℕ} {v : Fin n → ℂ} : vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h
    simpa using h i (Finset.mem_univ i)
  · rintro rfl; simp [vecNormSq_def]

/-- Entrywise conjugation preserves `vecNormSq`. -/
theorem vecNormSq_star {n : ℕ} (v : Fin n → ℂ) : vecNormSq (star v) = vecNormSq v := by
  simp [vecNormSq_def]

/-- Scalar multiplication scales `vecNormSq` by `‖c‖ ^ 2`. -/
theorem vecNormSq_smul {n : ℕ} (c : ℂ) (v : Fin n → ℂ) :
    vecNormSq (c • v) = ‖c‖ ^ 2 * vecNormSq v := by
  simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

/-- Hermitian sesquilinear symmetry `star x ⬝ᵥ (M *ᵥ y) = star (star y ⬝ᵥ (M *ᵥ x))`. -/
theorem hermitian_dotProduct_mulVec_symm {Q : ℕ} {M : Matrix (Fin Q) (Fin Q) ℂ}
    (hM : M.IsHermitian) (x y : Fin Q → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (star y ⬝ᵥ (M *ᵥ x)) := by
  symm
  rw [star_dotProduct_swap, Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]

/-! ### Multi-User Monotonicity Reduction from `sumSE` to `radarInterfTerm` -/

/-- For positive-semidefinite `R`, `radarInterfTerm uBar R` is nonnegative. -/
theorem radarInterfTerm_nonneg {Q Z : ℕ} {R : Matrix (Fin Q) (Fin Q) ℂ} (hR : R.PosSemidef)
    (uBar : Fin Z → Fin Q → ℂ) : 0 ≤ radarInterfTerm uBar R := by
  rw [radarInterfTerm_def]
  exact Finset.sum_nonneg fun z _ ↦ quadForm_re_nonneg_of_posSemidef hR (uBar z)

/-- Scaling identity `radarInterfTerm uBar (covRSk ...) = c_k * radarInterfTerm uBar Rr`. -/
theorem radarInterfTerm_covRSk {N Q Z : ℕ} (βRk βRSk : ℝ) (Rr : Matrix (Fin Q) (Fin Q) ℂ)
    (Rris Φ : Matrix (Fin N) (Fin N) ℂ) (uBar : Fin Z → Fin Q → ℂ) :
    radarInterfTerm uBar (covRSk βRk βRSk Rr Rris Φ) =
      (βRk + βRSk * risQuadTrace Rris Φ) * radarInterfTerm uBar Rr := by
  rw [radarInterfTerm_def, radarInterfTerm_def, covRSk_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Smaller `radarInterfTerm uBar Rr` yields larger `commSINRGauss` for every UE `k`. -/
theorem commSINRGauss_anti_of_radarInterfTerm_le {K M N Q Z L : ℕ}
    {Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ} {βRk βRSk : ℝ} {Rr : Matrix (Fin Q) (Fin Q) ℂ}
    {Rris Φ : Matrix (Fin N) (Fin N) ℂ} {uBar₁ uBar₂ : Fin Z → Fin Q → ℂ}
    {lamBar ρ σcSq : ℝ} {k : Fin K}
    (hlam : 0 < lamBar) (hρ : 0 < ρ) (hZ : 0 < Z) (hL : 0 < L)
    (hck : 0 ≤ βRk + βRSk * risQuadTrace Rris Φ)
    (hbase : 0 < ((Rbsi k * Rbsi k).trace).re +
      (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ))
    (hI₁ : 0 ≤ radarInterfTerm uBar₁ Rr)
    (hle : radarInterfTerm uBar₁ Rr ≤ radarInterfTerm uBar₂ Rr) :
    commSINRGauss Rbsi (covRSk βRk βRSk Rr Rris Φ) uBar₂ lamBar ρ σcSq L k ≤
      commSINRGauss Rbsi (covRSk βRk βRSk Rr Rris Φ) uBar₁ lamBar ρ σcSq L k := by
  rw [commSINRGauss_def, commSINRGauss_def, interfPowerGauss_def, interfPowerGauss_def,
    radarInterfTerm_covRSk, radarInterfTerm_covRSk]
  have hcoef : 0 ≤ (K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ)) :=
    div_nonneg (Nat.cast_nonneg K) (by positivity)
  have h₁ := mul_nonneg hcoef (mul_nonneg hck hI₁)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hck) hcoef
  exact div_le_div_of_nonneg_left (sigPower_nonneg (Rbsi k)) (by linarith) (by linarith)

/-- Strict monotonicity of `commSINRGauss` under strictly smaller `radarInterfTerm`. -/
theorem commSINRGauss_strictAnti_of_radarInterfTerm_lt {K M N Q Z L : ℕ}
    {Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ} {βRk βRSk : ℝ} {Rr : Matrix (Fin Q) (Fin Q) ℂ}
    {Rris Φ : Matrix (Fin N) (Fin N) ℂ} {uBar₁ uBar₂ : Fin Z → Fin Q → ℂ}
    {lamBar ρ σcSq : ℝ} {k : Fin K}
    (hK : 0 < K) (hlam : 0 < lamBar) (hρ : 0 < ρ) (hZ : 0 < Z) (hL : 0 < L)
    (hck : 0 < βRk + βRSk * risQuadTrace Rris Φ) (hsig : 0 < sigPower (Rbsi k))
    (hbase : 0 < ((Rbsi k * Rbsi k).trace).re +
      (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ))
    (hI₁ : 0 ≤ radarInterfTerm uBar₁ Rr)
    (hlt : radarInterfTerm uBar₁ Rr < radarInterfTerm uBar₂ Rr) :
    commSINRGauss Rbsi (covRSk βRk βRSk Rr Rris Φ) uBar₂ lamBar ρ σcSq L k <
      commSINRGauss Rbsi (covRSk βRk βRSk Rr Rris Φ) uBar₁ lamBar ρ σcSq L k := by
  rw [commSINRGauss_def, commSINRGauss_def, interfPowerGauss_def, interfPowerGauss_def,
    radarInterfTerm_covRSk, radarInterfTerm_covRSk]
  have hcoef : 0 < (K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ)) :=
    div_pos (Nat.cast_pos.mpr hK) (by positivity)
  have h₁ := mul_nonneg hcoef.le (mul_nonneg hck.le hI₁)
  have h₂ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hck) hcoef
  exact div_lt_div_of_pos_left hsig (by linarith) (by linarith)

/-- Multi-user reduction of `(\mathcal{P}3)` to `(\mathcal{P}4)`: minimizing `radarInterfTerm uBar
Rr` simultaneously maximizes `sumSE` across all `K` users. -/
theorem sumSE_commSINRGauss_anti_of_radarInterfTerm_le {K M N Q Z L : ℕ}
    {τc : ℝ} (hτ : 0 < τc)
    {Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ} {βRk βRSk : Fin K → ℝ}
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    {Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ} {wRegion : Fin K → RisRegion}
    {uBar₁ uBar₂ : Fin Z → Fin Q → ℂ} {lamBar ρ σcSq : ℝ}
    (hlam : 0 < lamBar) (hρ : 0 < ρ) (hZ : 0 < Z) (hL : 0 < L)
    (hck : ∀ k, 0 ≤ βRk k + βRSk k * risQuadTrace Rris (Φ (wRegion k)))
    (hbase : ∀ k, 0 < ((Rbsi k * Rbsi k).trace).re +
      (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ))
    (hI₁ : 0 ≤ radarInterfTerm uBar₁ Rr)
    (hle : radarInterfTerm uBar₁ Rr ≤ radarInterfTerm uBar₂ Rr) :
    sumSE τc (fun k ↦ commSINRGauss Rbsi
      (covRSk (βRk k) (βRSk k) Rr Rris (Φ (wRegion k))) uBar₂ lamBar ρ σcSq L k) ≤
    sumSE τc (fun k ↦ commSINRGauss Rbsi
      (covRSk (βRk k) (βRSk k) Rr Rris (Φ (wRegion k))) uBar₁ lamBar ρ σcSq L k) := by
  rw [sumSE_def, sumSE_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (one_div_nonneg.mpr hτ.le)
  have hγ₂ : 0 ≤ commSINRGauss Rbsi
      (covRSk (βRk k) (βRSk k) Rr Rris (Φ (wRegion k))) uBar₂ lamBar ρ σcSq L k := by
    rw [commSINRGauss_def, interfPowerGauss_def, radarInterfTerm_covRSk]
    have hcoef : 0 ≤ (K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ)) :=
      div_nonneg (Nat.cast_nonneg K) (by positivity)
    have ht := mul_nonneg hcoef (mul_nonneg (hck k) (hI₁.trans hle))
    exact div_nonneg (sigPower_nonneg (Rbsi k)) (by linarith [hbase k])
  have hk := commSINRGauss_anti_of_radarInterfTerm_le hlam hρ hZ hL (hck k) (hbase k) hI₁ hle
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Downlink `commSINRGauss` is bounded above by the radar-free `commSINRNoRadarGauss`. -/
theorem commSINRGauss_le_commSINRNoRadarGauss {K M Q Z : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) {Rrsk : Matrix (Fin Q) (Fin Q) ℂ}
    (hRrsk : Rrsk.PosSemidef) (uBar : Fin Z → Fin Q → ℂ) {lamBar ρ : ℝ}
    (hlam : 0 ≤ lamBar) (hρ : 0 ≤ ρ) (σcSq : ℝ) (L : ℕ) (k : Fin K)
    (hbase : 0 < ((Rbsi k * Rbsi k).trace).re +
      (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ)) :
    commSINRGauss Rbsi Rrsk uBar lamBar ρ σcSq L k ≤
      commSINRNoRadarGauss Rbsi lamBar ρ σcSq k := by
  rw [commSINRGauss_def, interfPowerGauss_def, commSINRNoRadarGauss_def]
  have hcoef : 0 ≤ (K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ)) :=
    div_nonneg (Nat.cast_nonneg K) (by positivity)
  have hextra : 0 ≤ ((K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ))) * radarInterfTerm uBar Rrsk :=
    mul_nonneg hcoef (radarInterfTerm_nonneg hRrsk uBar)
  exact div_le_div_of_nonneg_left (sigPower_nonneg (Rbsi k)) hbase (by linarith)

/-- Equality `commSINRGauss = commSINRNoRadarGauss` holds iff `radarInterfTerm uBar Rr = 0` under
positive link gain and signal power (`\label{maxsinr1}`). -/
theorem commSINRGauss_eq_commSINRNoRadarGauss_iff {K M N Q Z L : ℕ}
    {Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ} {βRk βRSk : ℝ} {Rr : Matrix (Fin Q) (Fin Q) ℂ}
    (hRr : Rr.PosSemidef) {Rris Φ : Matrix (Fin N) (Fin N) ℂ} (uBar : Fin Z → Fin Q → ℂ)
    {lamBar ρ σcSq : ℝ} {k : Fin K} (hK : 0 < K) (hlam : 0 < lamBar) (hρ : 0 < ρ)
    (hZ : 0 < Z) (hL : 0 < L) (hck : 0 < βRk + βRSk * risQuadTrace Rris Φ)
    (hsig : 0 < sigPower (Rbsi k))
    (hbase : 0 < ((Rbsi k * Rbsi k).trace).re +
      (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ)) :
    commSINRGauss Rbsi (covRSk βRk βRSk Rr Rris Φ) uBar lamBar ρ σcSq L k =
        commSINRNoRadarGauss Rbsi lamBar ρ σcSq k ↔
      radarInterfTerm uBar Rr = 0 := by
  rw [commSINRGauss_def, interfPowerGauss_def, commSINRNoRadarGauss_def, radarInterfTerm_covRSk]
  have hcoef : 0 < (K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ)) :=
    div_pos (Nat.cast_pos.mpr hK) (by positivity)
  constructor
  · intro heq; by_contra hne
    have hpos : 0 < radarInterfTerm uBar Rr :=
      lt_of_le_of_ne (radarInterfTerm_nonneg hRr uBar) (Ne.symm hne)
    have hextra : 0 < ((K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ))) *
        ((βRk + βRSk * risQuadTrace Rris Φ) * radarInterfTerm uBar Rr) :=
      mul_pos hcoef (mul_pos hck hpos)
    exact absurd heq (div_lt_div_of_pos_left hsig hbase (by linarith)).ne
  · intro h0; simp [h0]

/-- Sum spectral efficiency under radar coexistence is bounded above by the radar-free sum SE. -/
theorem sumSE_commSINRGauss_le_noRadar {K M Q Z : ℕ} {τc : ℝ} (hτ : 0 ≤ τc)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) {Rrsk : Fin K → Matrix (Fin Q) (Fin Q) ℂ}
    (hRrsk : ∀ k, (Rrsk k).PosSemidef) (uBar : Fin Z → Fin Q → ℂ) {lamBar ρ : ℝ}
    (hlam : 0 ≤ lamBar) (hρ : 0 ≤ ρ) (σcSq : ℝ) (L : ℕ)
    (hbase : ∀ k, 0 < ((Rbsi k * Rbsi k).trace).re +
      (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ)) :
    sumSE τc (fun k ↦ commSINRGauss Rbsi (Rrsk k) uBar lamBar ρ σcSq L k) ≤
      sumSE τc (fun k ↦ commSINRNoRadarGauss Rbsi lamBar ρ σcSq k) := by
  rw [sumSE_def, sumSE_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (one_div_nonneg.mpr hτ)
  have hk := commSINRGauss_le_commSINRNoRadarGauss Rbsi (hRrsk k) uBar hlam hρ σcSq L k (hbase k)
  have hnonneg : 0 ≤ commSINRGauss Rbsi (Rrsk k) uBar lamBar ρ σcSq L k := by
    rw [commSINRGauss_def, interfPowerGauss_def]
    have hcoef : 0 ≤ (K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ)) :=
      div_nonneg (Nat.cast_nonneg K) (by positivity)
    have hrad := radarInterfTerm_nonneg (hRrsk k) uBar
    exact div_nonneg (sigPower_nonneg (Rbsi k)) (by linarith [hbase k, mul_nonneg hcoef hrad])
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-! ### Section IV.B & Appendix D: Proposition 2 Part A — Optimal Radar Receive Combiner -/

/-- Total radar interference-plus-noise covariance `\sigma_r^2 \mathbf{I}_Q + \mathbf{A}` on the
`Q`-antenna radar array. -/
def radarTotalCov {Q : ℕ} (σrSq : ℝ) (Arad : Matrix (Fin Q) (Fin Q) ℂ) :
    Matrix (Fin Q) (Fin Q) ℂ :=
  (σrSq : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ) + Arad
theorem radarTotalCov_def {Q : ℕ} (σrSq : ℝ) (Arad : Matrix (Fin Q) (Fin Q) ℂ) :
    radarTotalCov σrSq Arad = (σrSq : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ) + Arad := by rfl

/-- `radarTotalCov σrSq Arad` is Hermitian positive definite for `0 < σrSq` and PSD `Arad`. -/
theorem posDef_radarTotalCov {Q : ℕ} {σrSq : ℝ} (hσ : 0 < σrSq)
    {Arad : Matrix (Fin Q) (Fin Q) ℂ} (hA : Arad.PosSemidef) :
    (radarTotalCov σrSq Arad).PosDef := by
  rw [radarTotalCov_def]
  exact ((Matrix.PosDef.one (n := Fin Q) (R := ℂ)).smul
    (Complex.pos_iff.mpr ⟨hσ, rfl⟩)).add_posSemidef hA

/-- `radarTotalCov σrSq Arad` is nonsingular whenever `0 < σrSq` and `Arad` is PSD. -/
theorem isUnit_radarTotalCov {Q : ℕ} {σrSq : ℝ} (hσ : 0 < σrSq)
    {Arad : Matrix (Fin Q) (Fin Q) ℂ} (hA : Arad.PosSemidef) :
    IsUnit (radarTotalCov σrSq Arad) :=
  (posDef_radarTotalCov hσ hA).isUnit

/-- Optimal radar receive combiner
`\mathbf{w}_z^\star = (\sigma_r^2 \mathbf{I}_Q + \mathbf{A})^{-1}
\alpha_z \mathbf{a}(\bar{\theta}_z)\mathbf{a}^{\mathsf{T}}(\bar{\theta}_z)\bar{\mathbf{u}}_z`. -/
def optRadarCombiner {Q : ℕ} (σrSq : ℝ) (Arad : Matrix (Fin Q) (Fin Q) ℂ)
    (αz : ℂ) (az uBarz : Fin Q → ℂ) : Fin Q → ℂ :=
  (radarTotalCov σrSq Arad)⁻¹ *ᵥ (αz • (radarTargetMatrix az *ᵥ uBarz))
theorem optRadarCombiner_def {Q : ℕ} (σrSq : ℝ) (Arad : Matrix (Fin Q) (Fin Q) ℂ)
    (αz : ℂ) (az uBarz : Fin Q → ℂ) :
    optRadarCombiner σrSq Arad αz az uBarz =
      (radarTotalCov σrSq Arad)⁻¹ *ᵥ (αz • (radarTargetMatrix az *ᵥ uBarz)) := by rfl

private theorem closedFormRadarSINR_denom_eq {Q : ℕ} (wz : Fin Q → ℂ) (σrSq : ℝ)
    (Arad : Matrix (Fin Q) (Fin Q) ℂ) :
    (star wz ⬝ᵥ (Arad *ᵥ wz)).re + σrSq * vecNormSq wz =
      (star wz ⬝ᵥ (radarTotalCov σrSq Arad *ᵥ wz)).re := by
  rw [radarTotalCov_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← ofReal_vecNormSq wz, ← Complex.ofReal_mul, Complex.add_re,
    Complex.ofReal_re, add_comm]

private theorem closedFormRadarSINR_num_eq {Q : ℕ} (wz uBarz az : Fin Q → ℂ) (αz : ℂ) :
    ‖star wz ⬝ᵥ (αz • (radarTargetMatrix az *ᵥ uBarz))‖ ^ 2 =
      ‖αz‖ ^ 2 * ‖az ⬝ᵥ uBarz‖ ^ 2 * ‖star wz ⬝ᵥ az‖ ^ 2 := by
  rw [radarTargetMatrix_mulVec, smul_smul, dotProduct_smul, smul_eq_mul, norm_mul, norm_mul]; ring

/-- Global Rayleigh-quotient upper bound on `closedFormRadarSINR` over all combiners `wz`. -/
theorem closedFormRadarSINR_le_rayleigh {Q : ℕ} {σrSq : ℝ} (hσ : 0 < σrSq)
    {Arad : Matrix (Fin Q) (Fin Q) ℂ} (hA : Arad.PosSemidef)
    (wz uBarz az : Fin Q → ℂ) (αz : ℂ) :
    closedFormRadarSINR wz uBarz az αz σrSq Arad ≤
      ‖αz‖ ^ 2 * (star az ⬝ᵥ ((radarTotalCov σrSq Arad)⁻¹ *ᵥ az)).re * ‖az ⬝ᵥ uBarz‖ ^ 2 := by
  have hM := posDef_radarTotalCov hσ hA
  rw [closedFormRadarSINR_def, closedFormRadarSINR_num_eq, closedFormRadarSINR_denom_eq]
  by_cases hw : wz = 0
  · subst hw
    simp only [star_zero, zero_dotProduct, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div]
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (quadForm_re_nonneg_of_posSemidef hM.inv.posSemidef az)) (sq_nonneg _)
  · rw [div_le_iff₀ (quadForm_pos_of_posDef hM hw)]
    linarith [mul_le_mul_of_nonneg_left (posDef_cauchy_schwarz hM wz az)
      (mul_nonneg (sq_nonneg ‖αz‖) (sq_nonneg ‖az ⬝ᵥ uBarz‖))]

/-- Under `αz ≠ 0`, `az ≠ 0`, and `az ⬝ᵥ uBarz ≠ 0`, `optRadarCombiner` is nonzero and attains the
exact Rayleigh-quotient maximum of `closedFormRadarSINR`. -/
theorem closedFormRadarSINR_optRadarCombiner {Q : ℕ} {σrSq : ℝ} (hσ : 0 < σrSq)
    {Arad : Matrix (Fin Q) (Fin Q) ℂ} (hA : Arad.PosSemidef)
    {αz : ℂ} {az uBarz : Fin Q → ℂ} (hα : αz ≠ 0) (ha : az ≠ 0) (hau : az ⬝ᵥ uBarz ≠ 0) :
    optRadarCombiner σrSq Arad αz az uBarz ≠ 0 ∧
      closedFormRadarSINR (optRadarCombiner σrSq Arad αz az uBarz) uBarz az αz σrSq Arad =
        ‖αz‖ ^ 2 * (star az ⬝ᵥ ((radarTotalCov σrSq Arad)⁻¹ *ᵥ az)).re * ‖az ⬝ᵥ uBarz‖ ^ 2 := by
  have hM := posDef_radarTotalCov hσ hA
  set M := radarTotalCov σrSq Arad
  set c : ℂ := αz * (az ⬝ᵥ uBarz)
  have hw_eq : optRadarCombiner σrSq Arad αz az uBarz = c • (M⁻¹ *ᵥ az) := by
    rw [optRadarCombiner_def, radarTargetMatrix_mulVec, smul_smul, Matrix.mulVec_smul]
  have hMinv_ne : M⁻¹ *ᵥ az ≠ 0 := fun h0 ↦ ha (hM.inv.mulVec_injective (by simpa using h0))
  refine ⟨hw_eq ▸ smul_ne_zero (mul_ne_zero hα hau) hMinv_ne, ?_⟩
  set q : ℝ := (star az ⬝ᵥ (M⁻¹ *ᵥ az)).re
  have hq_pos : 0 < q := quadForm_pos_of_posDef hM.inv ha
  have hsymm : star (M⁻¹ *ᵥ az) ⬝ᵥ az = (q : ℂ) := by
    rw [← star_dotProduct_swap az (M⁻¹ *ᵥ az),
      quadForm_eq_ofReal_re_of_posSemidef hM.inv.posSemidef az]
    exact Complex.conj_ofReal q
  rw [closedFormRadarSINR_def, closedFormRadarSINR_num_eq, closedFormRadarSINR_denom_eq, hw_eq]
  have hnum : ‖star (c • (M⁻¹ *ᵥ az)) ⬝ᵥ az‖ ^ 2 = ‖c‖ ^ 2 * q ^ 2 := by
    rw [star_smul, smul_dotProduct, hsymm, smul_eq_mul, norm_mul, norm_star,
      Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; ring
  have hden : (star (c • (M⁻¹ *ᵥ az)) ⬝ᵥ (M *ᵥ (c • (M⁻¹ *ᵥ az)))).re = ‖c‖ ^ 2 * q := by
    rw [Matrix.mulVec_smul, mul_inv_mulVec_of_posDef hM az, star_smul, smul_dotProduct,
      dotProduct_smul, hsymm, smul_eq_mul, smul_eq_mul]
    have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_assoc, hcc, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hnum, hden, show ‖c‖ ^ 2 = ‖αz‖ ^ 2 * ‖az ⬝ᵥ uBarz‖ ^ 2 by simp [c, mul_pow]]
  field_simp [hq_pos.ne', (norm_pos_iff.mpr hα).ne', (norm_pos_iff.mpr hau).ne']

/-- Reduced radar array-gain threshold `\bar{\gamma}_z^r` for subproblem `(\mathcal{P}4)`. -/
def radarGainThreshold {Q : ℕ} (γr : ℝ) (αz : ℂ) (σrSq : ℝ)
    (Arad : Matrix (Fin Q) (Fin Q) ℂ) (az : Fin Q → ℂ) : ℝ :=
  (γr / ‖αz‖ ^ 2) * ((star az ⬝ᵥ ((radarTotalCov σrSq Arad)⁻¹ *ᵥ az)).re)⁻¹
theorem radarGainThreshold_def {Q : ℕ} (γr : ℝ) (αz : ℂ) (σrSq : ℝ)
    (Arad : Matrix (Fin Q) (Fin Q) ℂ) (az : Fin Q → ℂ) :
    radarGainThreshold γr αz σrSq Arad az =
      (γr / ‖αz‖ ^ 2) * ((star az ⬝ᵥ ((radarTotalCov σrSq Arad)⁻¹ *ᵥ az)).re)⁻¹ := by rfl

/-- Exact equivalence between the `(\mathcal{P}3)` radar SINR constraint and the `(\mathcal{P}4)`
array-gain constraint `radarGainThreshold ≤ ‖az ⬝ᵥ uBarz‖^2`. -/
theorem exists_closedFormRadarSINR_ge_iff {Q : ℕ} {γr σrSq : ℝ} (hγ : 0 < γr) (hσ : 0 < σrSq)
    {Arad : Matrix (Fin Q) (Fin Q) ℂ} (hA : Arad.PosSemidef)
    {αz : ℂ} {az : Fin Q → ℂ} (hα : αz ≠ 0) (ha : az ≠ 0) (uBarz : Fin Q → ℂ) :
    (∃ wz : Fin Q → ℂ, γr ≤ closedFormRadarSINR wz uBarz az αz σrSq Arad) ↔
      radarGainThreshold γr αz σrSq Arad az ≤ ‖az ⬝ᵥ uBarz‖ ^ 2 := by
  have hM := posDef_radarTotalCov hσ hA
  set q : ℝ := (star az ⬝ᵥ ((radarTotalCov σrSq Arad)⁻¹ *ᵥ az)).re
  have hq : 0 < q := quadForm_pos_of_posDef hM.inv ha
  have hα_ne : ‖αz‖ ≠ 0 := (norm_pos_iff.mpr hα).ne'
  constructor
  · rintro ⟨wz, hwz⟩
    have hle := hwz.trans (closedFormRadarSINR_le_rayleigh hσ hA wz uBarz az αz)
    rw [radarGainThreshold_def]
    calc (γr / ‖αz‖ ^ 2) * q⁻¹ ≤ (‖αz‖ ^ 2 * q * ‖az ⬝ᵥ uBarz‖ ^ 2 / ‖αz‖ ^ 2) * q⁻¹ := by gcongr
      _ = ‖az ⬝ᵥ uBarz‖ ^ 2 := by field_simp [hα_ne, hq.ne']
  · intro hth
    have hth_pos : 0 < radarGainThreshold γr αz σrSq Arad az := by
      rw [radarGainThreshold_def]; positivity
    have hau_pos : 0 < ‖az ⬝ᵥ uBarz‖ ^ 2 := hth_pos.trans_le hth
    have hau : az ⬝ᵥ uBarz ≠ 0 := fun h0 ↦ by simp [h0] at hau_pos
    refine ⟨optRadarCombiner σrSq Arad αz az uBarz, ?_⟩
    rw [(closedFormRadarSINR_optRadarCombiner hσ hA hα ha hau).2]
    rw [radarGainThreshold_def] at hth
    calc γr = (‖αz‖ ^ 2 * q) * ((γr / ‖αz‖ ^ 2) * q⁻¹) := by field_simp [hα_ne, hq.ne']
      _ ≤ (‖αz‖ ^ 2 * q) * ‖az ⬝ᵥ uBarz‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hth (mul_nonneg (sq_nonneg _) hq.le)
      _ = ‖αz‖ ^ 2 * q * ‖az ⬝ᵥ uBarz‖ ^ 2 := by ring

/-- Lifting a `(\mathcal{P}4)`-feasible radar transmit beamformer `uBar` together with the
Proposition 2 optimal receive combiner `optRadarCombiner` to `(\mathcal{P}3)` feasibility. -/
theorem isFeasibleP3_optRadarCombiner_of_isFeasibleP4 {Z Q : ℕ} {γr pMax σrSq : ℝ}
    (hγ : 0 < γr) (hσ : 0 < σrSq) {a : Fin Z → Fin Q → ℂ} (ha : ∀ z, a z ≠ 0)
    {α : Fin Z → ℂ} (hα : ∀ z, α z ≠ 0) {Arad : Matrix (Fin Q) (Fin Q) ℂ} (hA : Arad.PosSemidef)
    {uBar : Fin Z → Fin Q → ℂ}
    (hP4 : IsFeasibleP4 (fun z ↦ radarGainThreshold γr (α z) σrSq Arad (a z)) pMax a uBar) :
    IsFeasibleP3 γr pMax σrSq a α Arad
      (fun z ↦ optRadarCombiner σrSq Arad (α z) (a z) (uBar z)) uBar := by
  have hP4' := isFeasibleP4_iff.mp hP4
  refine isFeasibleP3_iff.mpr ⟨fun z ↦ ?_, hP4'.2⟩
  have hM := posDef_radarTotalCov hσ hA
  set q : ℝ := (star (a z) ⬝ᵥ ((radarTotalCov σrSq Arad)⁻¹ *ᵥ a z)).re
  have hq : 0 < q := quadForm_pos_of_posDef hM.inv (ha z)
  have hα_ne : ‖α z‖ ≠ 0 := (norm_pos_iff.mpr (hα z)).ne'
  have hth_pos : 0 < radarGainThreshold γr (α z) σrSq Arad (a z) := by
    rw [radarGainThreshold_def]; positivity
  have hau : a z ⬝ᵥ uBar z ≠ 0 := fun h0 ↦ by
    have hlt := hth_pos.trans_le (hP4'.1 z); simp [h0] at hlt
  rw [(closedFormRadarSINR_optRadarCombiner hσ hA (hα z) (ha z) hau).2]
  have hth := hP4'.1 z; rw [radarGainThreshold_def] at hth
  calc γr = (‖α z‖ ^ 2 * q) * ((γr / ‖α z‖ ^ 2) * q⁻¹) := by field_simp [hα_ne, hq.ne']
    _ ≤ (‖α z‖ ^ 2 * q) * ‖a z ⬝ᵥ uBar z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hth (mul_nonneg (sq_nonneg _) hq.le)
    _ = ‖α z‖ ^ 2 * q * ‖a z ⬝ᵥ uBar z‖ ^ 2 := by ring

/-- **Sherman–Morrison rank-one specialization**: for rank-one `\mathbf{A} =
\mathbf{c}\mathbf{c}^{\mathsf{H}}` and `0 < σrSq`, `Matrix.PosDef.inv_add_vecMulVec_self_star`
gives the closed-form inverse quadratic form with `\sigma_r^{-2}` and
`\sigma_r^2 + \|\mathbf{c}\|^2`. -/
theorem radarTotalCov_inv_quadForm_vecMulVec {Q : ℕ} {σrSq : ℝ} (hσ : 0 < σrSq)
    (az c : Fin Q → ℂ) :
    (star az ⬝ᵥ ((radarTotalCov σrSq (Matrix.vecMulVec c (star c)))⁻¹ *ᵥ az)).re =
      σrSq⁻¹ * (vecNormSq az - ‖star az ⬝ᵥ c‖ ^ 2 / (σrSq + vecNormSq c)) := by
  set P : Matrix (Fin Q) (Fin Q) ℂ := (σrSq : ℂ) • (1 : Matrix (Fin Q) (Fin Q) ℂ)
  have hσC : (σrSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hP : P.PosDef :=
    (Matrix.PosDef.one (n := Fin Q) (R := ℂ)).smul (Complex.pos_iff.mpr ⟨hσ, rfl⟩)
  have hPinv : P⁻¹ = (σrSq : ℂ)⁻¹ • (1 : Matrix (Fin Q) (Fin Q) ℂ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hσC, one_smul])
  rw [radarTotalCov_def]
  change (star az ⬝ᵥ ((P + Matrix.vecMulVec c (star c))⁻¹ *ᵥ az)).re = _
  rw [hP.inv_add_vecMulVec_self_star c, hPinv, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    ← ofReal_vecNormSq az, ← ofReal_vecNormSq c]
  simp only [smul_eq_mul]
  have hac : (star c ⬝ᵥ az) * (star az ⬝ᵥ c) = ((‖star az ⬝ᵥ c‖ ^ 2 : ℝ) : ℂ) := by
    rw [← star_dotProduct_swap az c, mul_comm, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hdenC : (σrSq : ℂ) + (vecNormSq c : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos_of_pos_of_nonneg hσ (vecNormSq_nonneg c)).ne'
  have hcomb : (σrSq : ℂ)⁻¹ * (vecNormSq az : ℂ) -
      (1 + (σrSq : ℂ)⁻¹ * (vecNormSq c : ℂ))⁻¹ *
        ((σrSq : ℂ)⁻¹ * (star c ⬝ᵥ az) * ((σrSq : ℂ)⁻¹ * (star az ⬝ᵥ c))) =
      ((σrSq⁻¹ * (vecNormSq az - ‖star az ⬝ᵥ c‖ ^ 2 / (σrSq + vecNormSq c)) : ℝ) : ℂ) := by
    rw [show (σrSq : ℂ)⁻¹ * (star c ⬝ᵥ az) * ((σrSq : ℂ)⁻¹ * (star az ⬝ᵥ c)) =
      (σrSq : ℂ)⁻¹ * (σrSq : ℂ)⁻¹ * ((star c ⬝ᵥ az) * (star az ⬝ᵥ c)) by ring, hac]
    push_cast; field_simp [hσC, hdenC]
  rw [hcomb, Complex.ofReal_re]

/-- Unit-norm steering specialization of `radarTotalCov_inv_quadForm_vecMulVec`. -/
theorem radarTotalCov_inv_quadForm_vecMulVec_of_unit {Q : ℕ} {σrSq : ℝ} (hσ : 0 < σrSq)
    {az : Fin Q → ℂ} (haz : vecNormSq az = 1) (c : Fin Q → ℂ) :
    (star az ⬝ᵥ ((radarTotalCov σrSq (Matrix.vecMulVec c (star c)))⁻¹ *ᵥ az)).re =
      σrSq⁻¹ * (1 - (star az ⬝ᵥ (Matrix.vecMulVec c (star c) *ᵥ az)).re / (σrSq + vecNormSq c))
    := by
  have hquad : (star az ⬝ᵥ (Matrix.vecMulVec c (star c) *ᵥ az)).re = ‖star az ⬝ᵥ c‖ ^ 2 := by
    rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, ← star_dotProduct_swap az c, mul_comm,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [radarTotalCov_inv_quadForm_vecMulVec hσ az c, haz, hquad]

end

end Papers.arxiv_2404_16394
