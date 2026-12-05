module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Eleutério, R. Vilela Mendes,
   "Brownian and fractional polymers with self-repulsion", arXiv:2408.11503 (v1),
   https://arxiv.org/abs/2408.11503v1, DOI: https://doi.org/10.1063/5.0234625. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11503.GaussianPolymer
public import Papers.arxiv_2408_11503.GibbsComparison
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Monotonicity, Cutoff Correspondence, and Closed-Form Brownian Benchmarks (`arXiv:2408.11503v1`)

Formalizes the monotonicity properties of the Gaussian Gibbs factor with respect to separation
norm and inverse-range parameter `β` (`Poly_repul_F.tex:405-418`, Fig. 1), the excluded-volume
cutoff correspondence `β ~ 1 / ε` (`Poly_repul_F.tex:444-445`), and exact closed-form evaluations
of Eqs. `(GF5)`–`(GF6)` for `L = 1` and `L = 2` Brownian (`H = 1/2`) polymers across all spatial
dimensions `n ≥ 1` (including concrete `n = 2` and `n = 3` instances).

All results are proved strictly under standard Lean axioms.

## Main declarations

- `gaussianGibbsFactor_strictMono_norm`, `gaussianGibbsFactor_strictMono_beta` — strict
  monotonicity of `1 - exp(-β^2 ‖x‖^2)` in `‖x‖` and `β ≥ 0` (`Poly_repul_F.tex:405-418`, Fig. 1).
- `gibbsBallVolumeRatio_stepGibbsFactor_matched` — exact matching of the step excluded ball
  volume ratio `γ(ε)` with the asymptotic Gaussian ratio `1 - Γ(n/2 + 1) / (R β)^n` at
  `ε = Γ(n/2 + 1)^{1/n} / β` (`Poly_repul_F.tex:444-445`).
- `normalizedGaussianPartition_one`, `gaussianAvgSqLength_half_one` — exact `L = 1` partition
  function `Z = 1` and free-walk mean squared length `𝔼[x^2(1)]_G = n`.
- `normalizedGaussianPartition_half_two`, `gaussianAvgSqLength_half_two`,
  `gaussianAvgSqLength_half_two_dim2`, `gaussianAvgSqLength_half_two_dim3` — exact closed-form
  `L = 2` Brownian partition function and average squared length from Eqs. `(GF5)`–`(GF6)`.

## Source correspondence

- `Poly_repul_F.tex`: Section 4 Fig. 1 (`Poly_repul_F.tex:405-418`),
  cutoff correspondence `β ~ 1/ε` (`Poly_repul_F.tex:444-445`), and Section 4.1
  Eqs. `(GF5)`–`(GF6)` (`Poly_repul_F.tex:599-624`).
-/

namespace Papers.arxiv_2408_11503

open scoped InnerProductSpace Real Topology
open MeasureTheory

public section

/-! ### Section 4: Monotonicity of the Gaussian Gibbs Factor (Fig. 1) -/

/-- For any `β ≠ 0`, `gaussianGibbsFactor β x` is strictly increasing in the Euclidean norm `‖x‖`
(`Poly_repul_F.tex:405-418`, Fig. 1). -/
theorem gaussianGibbsFactor_strictMono_norm {β : ℝ} (hβ : β ≠ 0) {n : ℕ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : ‖x₁‖ < ‖x₂‖) :
    gaussianGibbsFactor β x₁ < gaussianGibbsFactor β x₂ := by
  rw [gaussianGibbsFactor_def, gaussianGibbsFactor_def, sub_lt_sub_iff_left, Real.exp_lt_exp]
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hsq : ‖x₁‖ ^ 2 < ‖x₂‖ ^ 2 := by nlinarith [norm_nonneg x₁]
  nlinarith

/-- For any nonzero separation `x ≠ 0`, `gaussianGibbsFactor β x` is strictly increasing in
`β ≥ 0` (`Poly_repul_F.tex:405-418`, Fig. 1 for `β = 1, 3, 10`). -/
theorem gaussianGibbsFactor_strictMono_beta {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    gaussianGibbsFactor β₁ x < gaussianGibbsFactor β₂ x := by
  rw [gaussianGibbsFactor_def, gaussianGibbsFactor_def, sub_lt_sub_iff_left, Real.exp_lt_exp]
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsq : β₁ ^ 2 < β₂ ^ 2 := by nlinarith
  nlinarith

/-! ### Section 4: Excluded-Volume Cutoff Correspondence `β ~ 1 / ε` -/

/-- Setting `ε = Γ(n/2 + 1)^{1/n} / β` (`0 < β`, `0 < n`) matches the step-factor excluded ball
volume fraction `γ(ε) = 1 - (ε / R)^n` identically to the asymptotic Gaussian excluded volume
fraction `1 - Γ(n/2 + 1) / (R β)^n` (`Poly_repul_F.tex:444-445`). -/
theorem gibbsBallVolumeRatio_stepGibbsFactor_matched {n : ℕ} (hn : 0 < n) {β R : ℝ}
    (hβ : 0 < β) (hR : Real.Gamma ((n : ℝ) / 2 + 1) ^ ((n : ℝ)⁻¹) / β ≤ R) :
    gibbsBallVolumeRatio R
        (stepGibbsFactor (n := n) (Real.Gamma ((n : ℝ) / 2 + 1) ^ ((n : ℝ)⁻¹) / β)) =
      1 - Real.Gamma ((n : ℝ) / 2 + 1) / (R * β) ^ n := by
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hε : 0 < Real.Gamma ((n : ℝ) / 2 + 1) ^ ((n : ℝ)⁻¹) / β := by positivity
  rw [gibbsBallVolumeRatio_stepGibbsFactor hn hε hR]
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiv : Real.Gamma ((n : ℝ) / 2 + 1) ^ ((n : ℝ)⁻¹) / β / R =
      Real.Gamma ((n : ℝ) / 2 + 1) ^ ((n : ℝ)⁻¹) / (R * β) := by
    field_simp
  rw [hdiv, div_pow, ← Real.rpow_natCast (Real.Gamma ((n : ℝ) / 2 + 1) ^ ((n : ℝ)⁻¹)) n,
    ← Real.rpow_mul hgam.le, inv_mul_cancel₀ hn_ne, Real.rpow_one]

/-! ### Section 4.1: Exact Closed-Form Brownian Benchmarks (`L = 1` and `L = 2`) -/

/-- For a 1-monomer chain (`L = 1`), `InteractionPair 1` is empty (`M = 0`) and
`normalizedGaussianPartition H β 1 n = 1` for all `H`, `β`, and `n` (Eq. `(GF6)`). -/
theorem normalizedGaussianPartition_one (H β : ℝ) (n : ℕ) :
    normalizedGaussianPartition H β 1 n = 1 := by
  rw [normalizedGaussianPartition_eq_one_add_sum_powersetCard]
  simp

private lemma endToEndMatrix_half_one (n : ℕ) :
    endToEndMatrix (1 / 2) 1 n = 1 := by
  ext p q
  rw [endToEndMatrix_apply, Matrix.one_apply]
  have hp0 : p.1 = ⟨0, Nat.one_pos⟩ := Subsingleton.elim p.1 _
  have hq0 : q.1 = ⟨0, Nat.one_pos⟩ := Subsingleton.elim q.1 _
  rw [hp0, hq0]
  have hk : discreteMolchanKernel (1 / 2) 1 0 = 1 := by
    rw [discreteMolchanKernel_half]
    exact brownianDiscreteKernel_of_lt Nat.one_pos
  rw [hk, mul_one]
  by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext (hp0.trans hq0.symm) h2
    simp [hpq]
  · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
    simp [h2, hpq]

/-- For a 1-monomer Brownian chain (`H = 1/2`, `L = 1`), `gaussianAvgSqLength (1/2) β 1 n = n`
for every `β : ℝ` and `n : ℕ` (Eq. `(GF5)`). -/
theorem gaussianAvgSqLength_half_one (β : ℝ) (n : ℕ) :
    gaussianAvgSqLength (1 / 2) β 1 n = (n : ℝ) := by
  rw [gaussianAvgSqLength_eq_deriv_one_add_sum_powersetCard (1 / 2) β Nat.one_pos n,
    normalizedGaussianPartition_one, div_one, endToEndMatrix_half_one]
  have hev : (fun γ : ℝ ↦
      ((1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ) -
        (2 * γ) • (1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ)).det ^ (-(1 / 2 : ℝ)) +
        ∑ p ∈ Finset.Icc 1 (1 * (1 - 1) / 2),
          (-1 : ℝ) ^ p *
            ∑ S ∈ (Finset.univ : Finset (InteractionPair 1)).powersetCard p,
              ((1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix (1 / 2) 1 n e) -
                (2 * γ) • (1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ)).det ^
                (-(1 / 2 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      fun γ : ℝ ↦ (1 - 2 * γ) ^ (-((n : ℝ) / 2)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with γ hγ
    have hγ_abs : |γ| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hγ
    have hγ_bounds : -(1 / 4 : ℝ) < γ ∧ γ < 1 / 4 := abs_lt.mp hγ_abs
    have ha : 0 ≤ 1 - 2 * γ := by linarith
    have hmat : (1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ) -
        (2 * γ) • (1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ) =
        (1 - 2 * γ) • (1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ) := by
      rw [sub_smul, one_smul]
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, Finset.Icc_eq_empty_of_lt Nat.one_pos,
      Finset.sum_empty, add_zero]
    rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    congr 1
    ring
  rw [hev.deriv_eq]
  have hlin : HasDerivAt (fun γ : ℝ ↦ 1 - 2 * γ) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub (1 : ℝ)
  have hrpow : HasDerivAt (fun γ : ℝ ↦ (1 - 2 * γ) ^ (-((n : ℝ) / 2)))
      ((-2) * (-((n : ℝ) / 2)) * (1 - 2 * (0 : ℝ)) ^ (-((n : ℝ) / 2) - 1)) 0 :=
    hlin.rpow_const (Or.inl (by norm_num))
  rw [hrpow.deriv]
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one]
  ring

private def pairTwo : InteractionPair 2 :=
  ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩

private lemma univ_interactionPair_two :
    (Finset.univ : Finset (InteractionPair 2)) = {pairTwo} := by
  ext e
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  rcases e with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b
  · exact absurd hab (by decide)
  · rfl
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)

private lemma pairWeight_half_pairTwo (k : Fin 2) :
    pairWeight (1 / 2) 2 pairTwo k = if k = ⟨1, by decide⟩ then -1 else 0 := by
  rw [pairWeight_def, discreteMolchanKernel_half, discreteMolchanKernel_half]
  fin_cases k
  · simp [pairTwo]
  · simp [pairTwo]

private lemma pairWeight_inv_two_pairTwo (k : Fin 2) :
    pairWeight 2⁻¹ 2 pairTwo k = if k = ⟨1, by decide⟩ then -1 else 0 := by
  simpa only [one_div] using pairWeight_half_pairTwo k

private lemma pairMatrix_half_pairTwo (n : ℕ) :
    pairMatrix (1 / 2) 2 n pairTwo =
      Matrix.diagonal fun p : Fin 2 × Fin n ↦ if p.1 = ⟨1, by decide⟩ then (1 : ℝ) else 0 := by
  ext p q
  rw [pairMatrix_apply, Matrix.diagonal_apply]
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, m⟩
  by_cases hjm : j = m
  · subst hjm
    fin_cases i <;> fin_cases k <;> simp [pairWeight_inv_two_pairTwo]
  · have hpq : ((i, j) : Fin 2 × Fin n) ≠ (k, m) := fun h ↦ hjm (Prod.mk.inj h).2
    simp [hjm, hpq]

/-- Exact closed-form normalized partition function `Z` for a 2-monomer Brownian chain (`H = 1/2`,
`L = 2`) in dimension `n`: `Z = 1 - (1 + 2 β^2)^{-n/2}` (Eq. `(GF6)`). -/
theorem normalizedGaussianPartition_half_two (β : ℝ) (n : ℕ) :
    normalizedGaussianPartition (1 / 2) β 2 n =
      1 - (1 + 2 * β ^ 2) ^ (-((n : ℝ) / 2)) := by
  rw [normalizedGaussianPartition_eq_one_add_sum_powersetCard]
  have hIcc : Finset.Icc 1 (2 * (2 - 1) / 2) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, pow_one, neg_one_mul, univ_interactionPair_two,
    Finset.powersetCard_one, Finset.map_singleton, Function.Embedding.coeFn_mk,
    Finset.sum_singleton, Finset.sum_singleton, pairMatrix_half_pairTwo]
  have hdiag : (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) +
      (2 * β ^ 2) •
        Matrix.diagonal (fun p : Fin 2 × Fin n ↦ if p.1 = ⟨1, by decide⟩ then (1 : ℝ) else 0) =
      Matrix.diagonal fun p : Fin 2 × Fin n ↦
        if p.1 = ⟨1, by decide⟩ then 1 + 2 * β ^ 2 else 1 := by
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      split_ifs <;> ring
    · simp [hpq]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, ↓reduceIte,
    Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbase : 0 ≤ 1 + 2 * β ^ 2 := by positivity
  rw [← Real.rpow_natCast (1 + 2 * β ^ 2) n, ← Real.rpow_mul hbase]
  have hexp : (n : ℝ) * -((1 / 2 : ℝ)) = -((n : ℝ) / 2) := by ring
  rw [hexp]
  ring

private lemma det_perturbation_half_two (β γ : ℝ) (n : ℕ) :
    ((1 + (2 * β ^ 2) • pairMatrix (1 / 2) 2 n pairTwo) -
      (2 * γ) • endToEndMatrix (1 / 2) 2 n).det =
      (1 + 2 * β ^ 2 - 4 * (1 + β ^ 2) * γ) ^ n := by
  let block2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k : Fin 2 ↦
    (if i = k then 1 else 0) +
      (if i = k ∧ i = ⟨1, by decide⟩ then 2 * β ^ 2 else 0) - 2 * γ
  have hblock : (1 + (2 * β ^ 2) • pairMatrix (1 / 2) 2 n pairTwo) -
      (2 * γ) • endToEndMatrix (1 / 2) 2 n =
      Matrix.blockDiagonal (fun _ : Fin n ↦ block2) := by
    ext p q
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, m⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, pairMatrix_half_pairTwo, Matrix.diagonal_apply, endToEndMatrix_apply,
      Matrix.blockDiagonal_apply, block2, Matrix.of_apply, smul_eq_mul]
    have hk_i : discreteMolchanKernel (1 / 2) 2 i.1 = 1 := by
      rw [discreteMolchanKernel_half]
      exact brownianDiscreteKernel_of_lt i.2
    have hk_k : discreteMolchanKernel (1 / 2) 2 k.1 = 1 := by
      rw [discreteMolchanKernel_half]
      exact brownianDiscreteKernel_of_lt k.2
    rw [hk_i, hk_k, mul_one]
    by_cases hjm : j = m
    · subst hjm
      simp only [↓reduceIte]
      by_cases hik : i = k
      · subst hik
        by_cases hi1 : i = ⟨1, by decide⟩ <;> simp [hi1]
      · have hpq : ((i, j) : Fin 2 × Fin n) ≠ (k, j) := fun h ↦ hik (Prod.mk.inj h).1
        simp [hik, hpq]
    · have hpq : ((i, j) : Fin 2 × Fin n) ≠ (k, m) := fun h ↦ hjm (Prod.mk.inj h).2
      simp [hjm, hpq]
  rw [hblock, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Matrix.det_fin_two]
  simp [block2]
  ring

/-- Exact closed-form average squared end-to-end length `𝔼[x^2(2)]_G` for a 2-monomer Brownian
chain (`H = 1/2`, `L = 2`) in spatial dimension `n` (Eq. `(GF5)`). -/
theorem gaussianAvgSqLength_half_two (β : ℝ) (n : ℕ) :
    gaussianAvgSqLength (1 / 2) β 2 n =
      (2 * (n : ℝ) * (1 - (1 + β ^ 2) * (1 + 2 * β ^ 2) ^ (-((n : ℝ) / 2 + 1)))) /
        (1 - (1 + 2 * β ^ 2) ^ (-((n : ℝ) / 2))) := by
  rw [gaussianAvgSqLength_eq_deriv_one_add_sum_powersetCard (1 / 2) β (by decide) n,
    normalizedGaussianPartition_half_two]
  congr 1
  have hIcc : Finset.Icc 1 (2 * (2 - 1) / 2) = {1} := by decide
  have hev : (fun γ : ℝ ↦
      (1 - (2 * γ) • endToEndMatrix (1 / 2) 2 n).det ^ (-(1 / 2 : ℝ)) +
        ∑ p ∈ Finset.Icc 1 (2 * (2 - 1) / 2),
          (-1 : ℝ) ^ p *
            ∑ S ∈ (Finset.univ : Finset (InteractionPair 2)).powersetCard p,
              ((1 + (2 * β ^ 2) • ∑ e ∈ S, pairMatrix (1 / 2) 2 n e) -
                (2 * γ) • endToEndMatrix (1 / 2) 2 n).det ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      fun γ : ℝ ↦
        (1 - 4 * γ) ^ (-((n : ℝ) / 2)) -
          (1 + 2 * β ^ 2 - 4 * (1 + β ^ 2) * γ) ^ (-((n : ℝ) / 2)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with γ hγ
    have hγ_abs : |γ| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using hγ
    have hγ_bounds : -(1 / 8 : ℝ) < γ ∧ γ < 1 / 8 := abs_lt.mp hγ_abs
    rw [hIcc, Finset.sum_singleton, pow_one, neg_one_mul, univ_interactionPair_two,
      Finset.powersetCard_one, Finset.map_singleton, Function.Embedding.coeFn_mk,
      Finset.sum_singleton, Finset.sum_singleton]
    have h0 : ((1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) -
        (2 * γ) • endToEndMatrix (1 / 2) 2 n).det = (1 - 4 * γ) ^ n := by
      have hsub0 : (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) -
          (2 * γ) • endToEndMatrix (1 / 2) 2 n =
          (1 + (2 * (0 : ℝ) ^ 2) • pairMatrix (1 / 2) 2 n pairTwo) -
            (2 * γ) • endToEndMatrix (1 / 2) 2 n := by
        simp
      rw [hsub0, det_perturbation_half_two]
      ring_nf
    rw [h0, det_perturbation_half_two]
    have ha1 : 0 ≤ 1 - 4 * γ := by linarith
    have ha2 : 0 ≤ 1 + 2 * β ^ 2 - 4 * (1 + β ^ 2) * γ := by
      nlinarith [sq_nonneg β]
    rw [← Real.rpow_natCast (1 - 4 * γ) n, ← Real.rpow_mul ha1,
      ← Real.rpow_natCast (1 + 2 * β ^ 2 - 4 * (1 + β ^ 2) * γ) n, ← Real.rpow_mul ha2]
    have hexp : (n : ℝ) * -((1 / 2 : ℝ)) = -((n : ℝ) / 2) := by ring
    rw [hexp]
    ring
  rw [hev.deriv_eq]
  have hd1 : HasDerivAt (fun γ : ℝ ↦ (1 - 4 * γ) ^ (-((n : ℝ) / 2)))
      ((-4) * (-((n : ℝ) / 2)) * (1 - 4 * (0 : ℝ)) ^ (-((n : ℝ) / 2) - 1)) 0 := by
    have hlin : HasDerivAt (fun γ : ℝ ↦ 1 - 4 * γ) (-4) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)).const_sub (1 : ℝ)
    exact hlin.rpow_const (Or.inl (by norm_num))
  have hd2 : HasDerivAt (fun γ : ℝ ↦ (1 + 2 * β ^ 2 - 4 * (1 + β ^ 2) * γ) ^ (-((n : ℝ) / 2)))
      ((-4 * (1 + β ^ 2)) * (-((n : ℝ) / 2)) *
        (1 + 2 * β ^ 2 - 4 * (1 + β ^ 2) * (0 : ℝ)) ^ (-((n : ℝ) / 2) - 1)) 0 := by
    have hlin : HasDerivAt (fun γ : ℝ ↦ 1 + 2 * β ^ 2 - 4 * (1 + β ^ 2) * γ)
        (-4 * (1 + β ^ 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 * (1 + β ^ 2))).const_sub (1 + 2 * β ^ 2)
    exact hlin.rpow_const (Or.inl (by norm_num; positivity))
  rw [(hd1.fun_sub hd2).deriv]
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one]
  have hexp_sub : -((n : ℝ) / 2) - 1 = -((n : ℝ) / 2 + 1) := by ring
  rw [hexp_sub]
  ring

/-- Concrete `n = 2` specialization of `gaussianAvgSqLength_half_two`:
`𝔼[x^2(2)]_G = 4 (1 - (1 + β^2) (1 + 2 β^2)^{-2}) / (1 - (1 + 2 β^2)^{-1})`. -/
theorem gaussianAvgSqLength_half_two_dim2 (β : ℝ) :
    gaussianAvgSqLength (1 / 2) β 2 2 =
      (4 * (1 - (1 + β ^ 2) * (1 + 2 * β ^ 2) ^ (-(2 : ℝ)))) /
        (1 - (1 + 2 * β ^ 2) ^ (-(1 : ℝ))) := by
  rw [gaussianAvgSqLength_half_two]
  norm_num

/-- Concrete `n = 3` specialization of `gaussianAvgSqLength_half_two`:
`𝔼[x^2(2)]_G = 6 (1 - (1 + β^2) (1 + 2 β^2)^{-5/2}) / (1 - (1 + 2 β^2)^{-3/2})`. -/
theorem gaussianAvgSqLength_half_two_dim3 (β : ℝ) :
    gaussianAvgSqLength (1 / 2) β 2 3 =
      (6 * (1 - (1 + β ^ 2) * (1 + 2 * β ^ 2) ^ (-(5 / 2 : ℝ)))) /
        (1 - (1 + 2 * β ^ 2) ^ (-(3 / 2 : ℝ))) := by
  rw [gaussianAvgSqLength_half_two]
  norm_num

end

end Papers.arxiv_2408_11503
