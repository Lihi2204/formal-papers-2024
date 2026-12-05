module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Wada, "Exponential decay property
   for eigenfunctions of quantum walks", arXiv:2403.04214 (v1),
   https://arxiv.org/abs/2403.04214. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04214.MainTheorem
public import Papers.arxiv_2403_04214.QuantumWalk
public import Papers.arxiv_2403_04214.DiscreteSpectrum

import PaperLib.Analysis.Fredholm.EssentialSpectrum
import PaperLib.Analysis.NormaloidOperator.IsolatedEigenvalue

/-!
# Exponential Decay for Multi-Dimensional Quantum Walk Eigenfunctions

Applies the abstract finite-propagation exponential decay theorem (`MainTheorem`) and discrete
spectrum existence theorem (`DiscreteSpectrum`) to the multi-dimensional split-step quantum walk
with a single-site coin defect (`arXiv:2403.04214v1`, Section 3, lines 451–473):

* `mem_domain_exp_absPosOp_of_mem_ker_discreteSpectrum` and
  `mem_domain_exp_absPosOp_of_mem_ker_discreteSpectrum_dist` (`\label{Thm:exp}`): any
  eigenfunction belonging to `discreteSpectrum ℂ U` of a quantum walk `U = S * C` lies in the
  domain of `expMulOp (absPosOp d) _ δ` whenever `2 * sinh δ < spectralDist U lam` (or in the
  `ENNReal` `spectralGap` formulation).
* `pointwise_exp_decay_of_mem_domain_exp_absPosOp`, `coro_FFS_pointwise_exp_decay`,
  `coro_FFS_pointwise_exp_decay_dist`, and `coro_FFS_pointwise_exp_decay_euclid`
  (`\label{Coro:FFS}`): pointwise exponential bound `‖ψ x‖ ≤ C * Real.exp (-δ * latticeNorm d x)`.
* Explicit `d = 2` intended-domain witness (`witnessPhi`, `witnessOmega`, `witnessC0`,
  `witnessC1`, `witnessP0`, and `exists_concrete_quantumWalk_exp_decay`) verifying joint
  satisfiability of all assumptions together with existence of a decaying nonzero eigenfunction.

## Source correspondence

Corresponds to `ExpdecayQW2.tex` (`arXiv:2403.04214v1`,
lines 451–473): `\label{Thm:exp}` and `\label{Coro:FFS}`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2403_04214

section QuantumWalkExpDecay

/-- Every unitary operator on a complex Hilbert space has operator norm at most `1`. -/
theorem unitary_norm_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} (hK : K ∈ unitary (E →L[ℂ] E)) : ‖K‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v ↦ by rw [norm_map_of_mem_unitary hK, one_mul]

/-- Exponential domain membership (`\label{Thm:exp}`, `spectralGap` form) for eigenfunctions
of a multi-dimensional quantum walk `U = shiftOp d p q * coinOp C`. -/
theorem mem_domain_exp_absPosOp_of_mem_ker_discreteSpectrum {d : ℕ}
    (p : Fin d → ℝ) (q : Fin d → ℂ) (hpq : (p, q) ∈ UnitShiftDomain d)
    (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d)
    (hC : ∀ x, C x ∈ unitary (WalkCell d →L[ℂ] WalkCell d))
    {lam : ℂ} (hlam : lam ∈ discreteSpectrum ℂ
      (walkOp (shiftOp d p q) (coinOp C fun x ↦ unitary_norm_le_one (hC x))))
    {ψ : WalkHilbert d} (hψ : ψ ∈ (walkOp (shiftOp d p q)
      (coinOp C fun x ↦ unitary_norm_le_one (hC x)) - lam • 1).ker)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ENNReal.ofReal (2 * Real.sinh δ) < spectralGap
      (walkOp (shiftOp d p q) (coinOp C fun x ↦ unitary_norm_le_one (hC x))) lam) :
    ψ ∈ (expMulOp (absPosOp d) (isSelfAdjoint_absPosOp d) δ).domain := by
  let hC_le : ∀ x, ‖C x‖ ≤ 1 := fun x ↦ unitary_norm_le_one (hC x)
  have hU_unit := walkOp_mem_unitary (shiftOp_mem_unitary d p q (mem_unitShiftDomain_iff.mp hpq))
    (coinOp_mem_unitary C hC_le hC)
  have hprop := walkOp_finitelyPropagatesAt_one p q C hC_le
  refine mem_domain_exp_of_mem_ker_discreteSpectrum hU_unit (isNonnegative_absPosOp d)
    hprop hlam hψ hδ ?_
  simpa only [mul_one] using hgap

/-- Exponential domain membership (`\label{Thm:exp}`, `spectralDist` form for `1 ≤ d`). -/
theorem mem_domain_exp_absPosOp_of_mem_ker_discreteSpectrum_dist {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → ℝ) (q : Fin d → ℂ) (hpq : (p, q) ∈ UnitShiftDomain d)
    (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d)
    (hC : ∀ x, C x ∈ unitary (WalkCell d →L[ℂ] WalkCell d))
    {lam : ℂ} (hlam : lam ∈ discreteSpectrum ℂ
      (walkOp (shiftOp d p q) (coinOp C fun x ↦ unitary_norm_le_one (hC x))))
    {ψ : WalkHilbert d} (hψ : ψ ∈ (walkOp (shiftOp d p q)
      (coinOp C fun x ↦ unitary_norm_le_one (hC x)) - lam • 1).ker)
    {δ : ℝ} (hδ : 0 < δ)
    (hdist : 2 * Real.sinh δ < spectralDist
      (walkOp (shiftOp d p q) (coinOp C fun x ↦ unitary_norm_le_one (hC x))) lam) :
    ψ ∈ (expMulOp (absPosOp d) (isSelfAdjoint_absPosOp d) δ).domain := by
  let hC_le : ∀ x, ‖C x‖ ≤ 1 := fun x ↦ unitary_norm_le_one (hC x)
  let U := walkOp (shiftOp d p q) (coinOp C hC_le)
  have hU_unit := walkOp_mem_unitary (shiftOp_mem_unitary d p q (mem_unitShiftDomain_iff.mp hpq))
    (coinOp_mem_unitary C hC_le hC)
  have hess : (essentialSpectrum ℂ U).Nonempty :=
    essentialSpectrum_nonempty (infiniteDimensional_walkHilbert hd) U
  refine mem_domain_exp_of_mem_ker_discreteSpectrum_dist hU_unit (isNonnegative_absPosOp d)
    (walkOp_finitelyPropagatesAt_one p q C hC_le) hlam hess hψ hδ ?_
  simpa only [mul_one] using hdist

/-- Pointwise exponential decay estimate derived from membership in the domain of
`e^{\delta |Q|}` (`\label{Coro:FFS}`). -/
theorem pointwise_exp_decay_of_mem_domain_exp_absPosOp {d : ℕ} {δ : ℝ} {ψ : WalkHilbert d}
    (hψ : ψ ∈ (expMulOp (absPosOp d) (isSelfAdjoint_absPosOp d) δ).domain) :
    ∃ C > 0, ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ C * Real.exp (-δ * latticeNorm d x) := by
  have hg : Measurable (fun r : ℝ ↦ Real.exp (δ * r)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hψ_dom : ψ ∈ (LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d)
      (fun r : ℝ ↦ Real.exp (δ * r)) hg).domain := by
    rw [expMulOp_def] at hψ; exact hψ
  let u : (LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d)
      (fun r : ℝ ↦ Real.exp (δ * r)) hg).domain := ⟨ψ, hψ_dom⟩
  have hsum : Summable fun x : Fin d → ℤ ↦
      Real.exp (δ * latticeNorm d x) ^ 2 * ‖ψ x‖ ^ 2 :=
    (mem_borelFunc_absPosOp_domain_iff d hg ψ).mp hψ_dom
  have hnorm_sq := norm_sq_borelFunc_absPosOp_apply d hg u
  let C : ℝ := max ‖LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d)
    (fun r : ℝ ↦ Real.exp (δ * r)) hg u‖ 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
  have hpt : (Real.exp (δ * latticeNorm d x) * ‖ψ x‖) ^ 2 ≤ C ^ 2 := by
    rw [mul_pow]
    calc Real.exp (δ * latticeNorm d x) ^ 2 * ‖ψ x‖ ^ 2
        ≤ ∑' y : Fin d → ℤ, Real.exp (δ * latticeNorm d y) ^ 2 * ‖ψ y‖ ^ 2 :=
          hsum.le_tsum x fun y _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = ‖LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d)
            (fun r : ℝ ↦ Real.exp (δ * r)) hg u‖ ^ 2 := hnorm_sq.symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hmul : Real.exp (δ * latticeNorm d x) * ‖ψ x‖ ≤ C :=
    (sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (le_trans zero_le_one (le_max_right _ _))).mp hpt
  have hexp_pos : 0 < Real.exp (δ * latticeNorm d x) := Real.exp_pos _
  have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hexp_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul, mul_comm, ← Real.exp_neg, ← neg_mul]
    at hinv
  exact hinv

private lemma defectCoinFn_mem_unitary {d : ℕ} {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d}
    (hcoin : IsCoinAssump C₀ C₁) (x : Fin d → ℤ) :
    defectCoinFn C₀ C₁ x ∈ unitary (WalkCell d →L[ℂ] WalkCell d) := by
  rw [isCoinAssump_iff] at hcoin
  rw [defectCoinFn_apply]; split_ifs; exacts [hcoin.1, hcoin.2.2.2.1]

/-- Extended-real `spectralGap` formulation of `\label{Coro:FFS}`. -/
theorem coro_FFS_pointwise_exp_decay {d : ℕ} (hd : 2 ≤ d)
    {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d} (hcoin : IsCoinAssump C₀ C₁)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1) (hΦ_ker : Φ ∈ (C₁ - 1).ker)
    (hΩ_unit : ‖Ω‖ = 1) (hΩ_ker : Ω ∈ (C₀ - 1).ker)
    {l : Fin d} (hffs2 : IsFFS2Assump Φ Ω l) {p₀ : Fin d → ℝ} (hffs3 : IsFFS3Assump Φ Ω p₀) :
    ∃ ρ > 0, ∀ (p : Fin d → ℝ) (q : Fin d → ℂ),
      (p, q) ∈ DirUnitShiftDomain d l → (∀ j : Fin d, |p j - p₀ j| < ρ ∧ ‖q j‖ < ρ) →
      let U := walkOp (shiftOp d p q) (coinOp (defectCoinFn C₀ C₁) (defectCoinFn_norm_le_one hcoin))
      (discreteSpectrum ℂ U).Nonempty ∧ ∀ {lam : ℂ}, lam ∈ discreteSpectrum ℂ U →
        ∀ {ψ : WalkHilbert d}, ψ ∈ (U - lam • 1).ker → ∀ {δ : ℝ}, 0 < δ →
          ENNReal.ofReal (2 * Real.sinh δ) < spectralGap U lam →
          ∃ C > 0, ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ C * Real.exp (-δ * latticeNorm d x) := by
  obtain ⟨ρ, hρ, hex⟩ :=
    exists_discreteSpectrum_near_unperturbed hd hcoin hΦ_unit hΦ_ker hΩ_unit hΩ_ker hffs2 hffs3
  refine ⟨ρ, hρ, fun p q hpq hball ↦
    ⟨hex p q hpq hball, fun {lam} hlam {ψ} hψ {δ} hδ hgap ↦
      pointwise_exp_decay_of_mem_domain_exp_absPosOp <|
        mem_domain_exp_absPosOp_of_mem_ker_discreteSpectrum p q
          (mem_unitShiftDomain_of_mem_dirUnitShiftDomain hpq) (defectCoinFn C₀ C₁)
          (defectCoinFn_mem_unitary hcoin) hlam hψ hδ hgap⟩⟩

/-- Pointwise exponential decay near the unperturbed parameters (`\label{Coro:FFS}`,
`spectralDist` form under the hypotheses of `\label{Thm:FFS}`). -/
theorem coro_FFS_pointwise_exp_decay_dist {d : ℕ} (hd : 2 ≤ d)
    {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d} (hcoin : IsCoinAssump C₀ C₁)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1) (hΦ_ker : Φ ∈ (C₁ - 1).ker)
    (hΩ_unit : ‖Ω‖ = 1) (hΩ_ker : Ω ∈ (C₀ - 1).ker)
    {l : Fin d} (hffs2 : IsFFS2Assump Φ Ω l) {p₀ : Fin d → ℝ} (hffs3 : IsFFS3Assump Φ Ω p₀) :
    ∃ ρ > 0, ∀ (p : Fin d → ℝ) (q : Fin d → ℂ),
      (p, q) ∈ DirUnitShiftDomain d l → (∀ j : Fin d, |p j - p₀ j| < ρ ∧ ‖q j‖ < ρ) →
      let U := walkOp (shiftOp d p q) (coinOp (defectCoinFn C₀ C₁) (defectCoinFn_norm_le_one hcoin))
      (discreteSpectrum ℂ U).Nonempty ∧ ∀ {lam : ℂ}, lam ∈ discreteSpectrum ℂ U →
        ∀ {ψ : WalkHilbert d}, ψ ∈ (U - lam • 1).ker → ∀ {δ : ℝ}, 0 < δ →
          2 * Real.sinh δ < spectralDist U lam →
          ∃ C > 0, ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ C * Real.exp (-δ * latticeNorm d x) := by
  obtain ⟨ρ, hρ, hgap_cor⟩ :=
    coro_FFS_pointwise_exp_decay hd hcoin hΦ_unit hΦ_ker hΩ_unit hΩ_ker hffs2 hffs3
  refine ⟨ρ, hρ, fun p q hpq hball ↦ ?_⟩
  obtain ⟨hnon, hdecay⟩ := hgap_cor p q hpq hball
  refine ⟨hnon, fun {lam} hlam {ψ} hψ {δ} hδ hdist ↦ hdecay hlam hψ hδ ?_⟩
  have hess : (essentialSpectrum ℂ (walkOp (shiftOp d p q)
      (coinOp (defectCoinFn C₀ C₁) (defectCoinFn_norm_le_one hcoin)))).Nonempty :=
    essentialSpectrum_nonempty (infiniteDimensional_walkHilbert (by omega)) _
  rw [← ofReal_spectralDist_eq_spectralGap hess lam]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (spectralDist_pos_of_mem_discreteSpectrum hess hlam)).mpr hdist

/-- Euclidean norm-ball variant of `\label{Coro:FFS}` (`spectralDist` form). -/
theorem coro_FFS_pointwise_exp_decay_euclid {d : ℕ} (hd : 2 ≤ d)
    {C₀ C₁ : WalkCell d →L[ℂ] WalkCell d} (hcoin : IsCoinAssump C₀ C₁)
    {Φ Ω : WalkCell d} (hΦ_unit : ‖Φ‖ = 1) (hΦ_ker : Φ ∈ (C₁ - 1).ker)
    (hΩ_unit : ‖Ω‖ = 1) (hΩ_ker : Ω ∈ (C₀ - 1).ker)
    {l : Fin d} (hffs2 : IsFFS2Assump Φ Ω l) {p₀ : Fin d → ℝ} (hffs3 : IsFFS3Assump Φ Ω p₀) :
    ∃ ρ > 0, ∀ (p : Fin d → ℝ) (q : Fin d → ℂ), (p, q) ∈ DirUnitShiftDomain d l →
      ‖((WithLp.toLp 2 p, WithLp.toLp 2 q) :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℂ (Fin d)) -
        (WithLp.toLp 2 p₀, (0 : EuclideanSpace ℂ (Fin d)))‖ < ρ →
      let U := walkOp (shiftOp d p q) (coinOp (defectCoinFn C₀ C₁) (defectCoinFn_norm_le_one hcoin))
      (discreteSpectrum ℂ U).Nonempty ∧ ∀ {lam : ℂ}, lam ∈ discreteSpectrum ℂ U →
        ∀ {ψ : WalkHilbert d}, ψ ∈ (U - lam • 1).ker → ∀ {δ : ℝ}, 0 < δ →
          2 * Real.sinh δ < spectralDist U lam →
          ∃ C > 0, ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ C * Real.exp (-δ * latticeNorm d x) := by
  obtain ⟨ρ, hρ, hdist_cor⟩ :=
    coro_FFS_pointwise_exp_decay_dist hd hcoin hΦ_unit hΦ_ker hΩ_unit hΩ_ker hffs2 hffs3
  refine ⟨ρ, hρ, fun p q hpq hnorm ↦ hdist_cor p q hpq fun j ↦ ⟨?_, ?_⟩⟩
  · simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (WithLp.toLp 2 p - WithLp.toLp 2 p₀) j).trans_lt
        ((le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using hnorm))
  · exact (PiLp.norm_apply_le (WithLp.toLp 2 q) j).trans_lt
      ((le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using hnorm))

end QuantumWalkExpDecay

section IntendedDomainWitness

private def invSqrt2 : ℝ := (Real.sqrt 2)⁻¹

private lemma invSqrt2_sq : invSqrt2 ^ 2 = 1 / 2 := by
  dsimp only [invSqrt2]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma invSqrt2_pos : 0 < invSqrt2 := by
  dsimp only [invSqrt2]; positivity

/-- Concrete background coin vector `Φ` in dimension `d = 2`: `Φ₀ = Φ₁ = (1/2, 1/2)`. -/
def witnessPhi : WalkCell 2 :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ WithLp.toLp 2 ![(1 / 2 : ℂ), (1 / 2 : ℂ)])

/-- Concrete defect coin vector `Ω` in dimension `d = 2`:
`Ω₀ = (1/2, 1/2)` and `Ω₁ = (0, 1/√2)`. -/
def witnessOmega : WalkCell 2 :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![(1 / 2 : ℂ), (1 / 2 : ℂ)],
    WithLp.toLp 2 ![(0 : ℂ), (invSqrt2 : ℂ)]]

/-- Concrete defect coin operator `C₀ = 2 |Ω⟩⟨Ω| - 1` on `WalkCell 2`. -/
def witnessC0 : WalkCell 2 →L[ℂ] WalkCell 2 :=
  (2 : ℂ) • ((innerSL ℂ witnessOmega).smulRight witnessOmega) - 1

/-- Concrete background coin operator `C₁ = 2 |Φ⟩⟨Φ| - 1` on `WalkCell 2`. -/
def witnessC1 : WalkCell 2 →L[ℂ] WalkCell 2 :=
  (2 : ℂ) • ((innerSL ℂ witnessPhi).smulRight witnessPhi) - 1

/-- Concrete sign vector `p₀ = (1, 1) ∈ {-1, 1}²`. -/
def witnessP0 : Fin 2 → ℝ := ![1, 1]

/-- `witnessPhi` is a unit vector in `WalkCell 2`. -/
theorem witnessPhi_norm : ‖witnessPhi‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [walkCell_norm_sq, Fin.sum_univ_two, one_pow]
  have hc : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  change ‖(1 / 2 : ℂ)‖ ^ 2 + ‖(1 / 2 : ℂ)‖ ^ 2 +
    (‖(1 / 2 : ℂ)‖ ^ 2 + ‖(1 / 2 : ℂ)‖ ^ 2) = 1
  rw [hc]; norm_num

/-- `witnessOmega` is a unit vector in `WalkCell 2`. -/
theorem witnessOmega_norm : ‖witnessOmega‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [walkCell_norm_sq, Fin.sum_univ_two, one_pow]
  have h1 : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  have h2 : ‖(invSqrt2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg invSqrt2_pos.le, invSqrt2_sq]
  change ‖(1 / 2 : ℂ)‖ ^ 2 + ‖(1 / 2 : ℂ)‖ ^ 2 +
    (‖(0 : ℂ)‖ ^ 2 + ‖(invSqrt2 : ℂ)‖ ^ 2) = 1
  rw [h1, h2, norm_zero, zero_pow two_ne_zero]; norm_num

private lemma rankOneReflection_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (v : E) (hv : ‖v‖ = 1) :
    let K : E →L[ℂ] E := (2 : ℂ) • ((innerSL ℂ v).smulRight v) - 1
    K ∈ unitary (E →L[ℂ] E) ∧ IsSelfAdjoint K ∧ Module.finrank ℂ (K - 1).ker = 1 ∧
      v ∈ (K - 1).ker := by
  intro K
  let P : E →L[ℂ] E := (innerSL ℂ v).smulRight v
  have hP_apply (x : E) : P x = ⟪v, x⟫_ℂ • v := rfl
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hPP : P * P = P := by
    ext x; change P (P x) = P x; rw [hP_apply, hP_apply, inner_smul_right, hvv, mul_one]
  have hP_sa : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; change ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
    simp only [hP_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  have hK_sa : IsSelfAdjoint K := by
    rw [isSelfAdjoint_iff]
    change star ((2 : ℂ) • P - 1) = (2 : ℂ) • P - 1
    rw [star_sub, star_smul, hP_sa.star_eq, star_one]; norm_num
  have hKK : K * K = 1 := by
    calc K * K = ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) := rfl
      _ = (4 : ℂ) • (P * P) - (4 : ℂ) • P + 1 := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      _ = 1 := by rw [hPP]; module
  have hK_u : K ∈ unitary (E →L[ℂ] E) := by
    rw [Unitary.mem_iff, hK_sa.star_eq, hKK]; exact ⟨rfl, rfl⟩
  have hker_eq : (K - 1).ker = Submodule.span ℂ {v} := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change (K - 1) x = 0 ↔ _
    have hKsub : (K - 1) x = (2 : ℂ) • (P x - x) := by
      calc (K - 1) x = K x - x := rfl
        _ = ((2 : ℂ) • P x - x) - x := rfl
        _ = (2 : ℂ) • (P x - x) := by module
    rw [hKsub, smul_eq_zero]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases h with h2 | hx
      · norm_num at h2
      · exact ⟨⟪v, x⟫_ℂ, sub_eq_zero.mp hx⟩
    · rintro ⟨c, rfl⟩
      refine Or.inr ?_
      rw [hP_apply, inner_smul_right, hvv, mul_one, sub_self]
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; norm_num at hv
  have hdim : Module.finrank ℂ (K - 1).ker = 1 := by
    rw [hker_eq, finrank_span_singleton hv_ne]
  have hv_mem : v ∈ (K - 1).ker := by rw [hker_eq]; exact Submodule.subset_span rfl
  exact ⟨hK_u, hK_sa, hdim, hv_mem⟩

/-- The concrete `d = 2` coin operators `witnessC0` and `witnessC1` satisfy `IsCoinAssump`. -/
theorem witness_isCoinAssump : IsCoinAssump witnessC0 witnessC1 := by
  have h0 := rankOneReflection_props witnessOmega witnessOmega_norm
  have h1 := rankOneReflection_props witnessPhi witnessPhi_norm
  rw [isCoinAssump_iff]
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h1.1, h1.2.1, h1.2.2.1⟩

/-- `witnessOmega` lies in `(witnessC0 - 1).ker` and `witnessPhi` lies in `(witnessC1 - 1).ker`.
-/
theorem witness_ker_mem :
    witnessOmega ∈ (witnessC0 - 1).ker ∧ witnessPhi ∈ (witnessC1 - 1).ker :=
  ⟨(rankOneReflection_props witnessOmega witnessOmega_norm).2.2.2,
    (rankOneReflection_props witnessPhi witnessPhi_norm).2.2.2⟩

/-- The concrete `d = 2` vectors satisfy `IsFFS2Assump witnessPhi witnessOmega 0`. -/
theorem witness_isFFS2Assump : IsFFS2Assump witnessPhi witnessOmega 0 := by
  rw [isFFS2Assump_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j
    · change (1 / 2 : ℂ) * (1 / 2 : ℂ) + (1 / 2 : ℂ) * (1 / 2 : ℂ) ≠ 0
      norm_num
    · change (1 / 2 : ℂ) * (invSqrt2 : ℂ) + (1 / 2 : ℂ) * (0 : ℂ) ≠ 0
      rw [mul_zero, add_zero]
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr invSqrt2_pos.ne')
  · rw [inner_sigmaPlus_eq]
    change star (1 / 2 : ℂ) * (1 / 2 : ℂ) ≠ 0
    norm_num

/-- The concrete `d = 2` vectors satisfy `IsFFS3Assump witnessPhi witnessOmega witnessP0`. -/
theorem witness_isFFS3Assump : IsFFS3Assump witnessPhi witnessOmega witnessP0 := by
  rw [isFFS3Assump_iff]
  refine ⟨fun j ↦ by fin_cases j <;> simp [witnessP0], ?_⟩
  rw [siteSpinExpect_eq_sum_norm_sq, siteSpinExpect_eq_sum_norm_sq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have h1 : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
  have h2 : ‖(invSqrt2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg invSqrt2_pos.le, invSqrt2_sq]
  change (1 : ℝ) * (‖(1 / 2 : ℂ)‖ ^ 2 - ‖(1 / 2 : ℂ)‖ ^ 2) +
      (1 : ℝ) * (‖(0 : ℂ)‖ ^ 2 - ‖(invSqrt2 : ℂ)‖ ^ 2) ≠
    (1 : ℝ) * (‖(1 / 2 : ℂ)‖ ^ 2 - ‖(1 / 2 : ℂ)‖ ^ 2) +
      (1 : ℝ) * (‖(1 / 2 : ℂ)‖ ^ 2 - ‖(1 / 2 : ℂ)‖ ^ 2)
  rw [h1, h2, norm_zero, zero_pow two_ne_zero]
  norm_num

private lemma mem_pointSpectrum_of_mem_discreteSpectrum_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsStarNormal T) {lam : ℂ} (hlam : lam ∈ discreteSpectrum ℂ T) :
    lam ∈ ContinuousLinearMap.pointSpectrum ℂ T := by
  rw [mem_discreteSpectrum_iff] at hlam
  let S : H →L[ℂ] H := T - lam • (1 : H →L[ℂ] H)
  have hS_norm : IsStarNormal S := by
    refine ⟨?_⟩
    rw [show star S = star T - star lam • (1 : H →L[ℂ] H) by simp [S]]
    exact (hT.star_comm_self.sub_right ((Commute.one_right _).smul_right lam)).sub_left
      (((Commute.one_left T).sub_right ((Commute.one_right _).smul_right lam)).smul_left
        (star lam))
  have hnot_weyl : lam ∉ weylSpectrum ℂ T := by
    rw [mem_weylSpectrum_iff, not_not, isWeyl_iff]
    have hF : S.IsFredholm := not_not.mp ((mem_essentialSpectrum_iff).not.mp hlam.2)
    refine ⟨hF, ?_⟩
    have hfin_eq : Module.finrank ℂ (H ⧸ LinearMap.range (S : H →ₗ[ℂ] H)) =
        Module.finrank ℂ S.ker := by
      have heqv := (S.cokerEquivKerAdjoint hF.isClosed_range).toLinearEquiv
      rw [heqv.finrank_eq, hS_norm.ker_adjoint_eq_ker]
    rw [S.index_eq_finrank_sub, hfin_eq, sub_self]
  have hiso : lam ∈ isolatedFiniteEigenvalues ℂ T := by
    rw [← hT.isQuasinormal.isHyponormal.sdiff_weylSpectrum_eq_isolatedFiniteEigenvalues]
    exact ⟨hlam.1, hnot_weyl⟩
  rw [ContinuousLinearMap.mem_pointSpectrum_iff]
  exact hiso.2.2.1

/-- Concrete intended-domain non-vacuity witness on `WalkHilbert 2`: there exist shift
parameters `(p, q) ∈ DirUnitShiftDomain 2 0` arbitrarily close to `(witnessP0, 0)`, an eigenvalue
`lam ∈ discreteSpectrum ℂ U`, a nonzero eigenfunction `ψ ∈ ker(U - lam • 1)`, and a decay rate
`δ > 0` satisfying `2 * sinh δ < spectralDist U lam`, `ψ ∈ dom(e^{\delta |Q|})`, and pointwise
exponential decay `‖ψ x‖ ≤ C * Real.exp (-δ * latticeNorm 2 x)`. -/
theorem exists_concrete_quantumWalk_exp_decay :
    ∃ (p : Fin 2 → ℝ) (q : Fin 2 → ℂ) (lam : ℂ) (ψ : WalkHilbert 2) (δ C : ℝ),
      (p, q) ∈ DirUnitShiftDomain 2 0 ∧
      let U := walkOp (shiftOp 2 p q)
        (coinOp (defectCoinFn witnessC0 witnessC1)
          (defectCoinFn_norm_le_one witness_isCoinAssump))
      lam ∈ discreteSpectrum ℂ U ∧ ψ ≠ 0 ∧ ψ ∈ (U - lam • 1).ker ∧
      0 < δ ∧ 2 * Real.sinh δ < spectralDist U lam ∧
      ψ ∈ (expMulOp (absPosOp 2) (isSelfAdjoint_absPosOp 2) δ).domain ∧
      0 < C ∧ ∀ x : Fin 2 → ℤ, ‖ψ x‖ ≤ C * Real.exp (-δ * latticeNorm 2 x) := by
  obtain ⟨ρ, hρ, hcor⟩ := coro_FFS_pointwise_exp_decay_dist (le_refl 2)
    witness_isCoinAssump witnessPhi_norm witness_ker_mem.2 witnessOmega_norm witness_ker_mem.1
    witness_isFFS2Assump witness_isFFS3Assump
  let r : ℝ := min (1 / 2) (min (ρ / 4) (Real.sqrt (ρ / 4)))
  have hr_pos : 0 < r :=
    lt_min (by norm_num) (lt_min (by linarith) (Real.sqrt_pos.mpr (by linarith)))
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_le_ρ4 : r ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_sqrt : r ≤ Real.sqrt (ρ / 4) := (min_le_right _ _).trans (min_le_right _ _)
  have hr_sq : r ^ 2 ≤ ρ / 4 := by
    calc r ^ 2 ≤ Real.sqrt (ρ / 4) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le_sqrt 2
      _ = ρ / 4 := Real.sq_sqrt (by linarith)
  let pval : ℝ := (1 - r ^ 2) / (1 + r ^ 2)
  let qval : ℝ := 2 * r / (1 + r ^ 2)
  let p : Fin 2 → ℝ := fun _ ↦ pval
  let q : Fin 2 → ℂ := fun _ ↦ (qval : ℂ)
  have hden_pos : 0 < 1 + r ^ 2 := by positivity
  have hp_pos : 0 < pval := div_pos (by nlinarith) hden_pos
  have hq_pos : 0 < qval := div_pos (by linarith) hden_pos
  have hunit : pval ^ 2 + qval ^ 2 = 1 := by
    dsimp only [pval, qval]; field_simp [hden_pos.ne']; ring
  have hpq : (p, q) ∈ DirUnitShiftDomain 2 0 := by
    rw [mem_dirUnitShiftDomain_iff, mem_unitShiftDomain_iff]
    refine ⟨fun j ↦ ?_, hp_pos.ne', Complex.ofReal_ne_zero.mpr hq_pos.ne'⟩
    simpa [p, q, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hunit
  have hball : ∀ j : Fin 2, |p j - witnessP0 j| < ρ ∧ ‖q j‖ < ρ := fun j ↦ by
    have hp0_j : witnessP0 j = 1 := by fin_cases j <;> rfl
    have hp_err : |pval - 1| < ρ := by
      have heq : pval - 1 = -(2 * r ^ 2 / (1 + r ^ 2)) := by
        dsimp only [pval]; field_simp [hden_pos.ne']; ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      have hdiv : 2 * r ^ 2 / (1 + r ^ 2) ≤ 2 * r ^ 2 :=
        div_le_self (by positivity) (by nlinarith [sq_nonneg r])
      linarith
    have hq_err : ‖(qval : ℂ)‖ < ρ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
      have hdiv : 2 * r / (1 + r ^ 2) ≤ 2 * r :=
        div_le_self (by positivity) (by nlinarith [sq_nonneg r])
      linarith
    exact ⟨by simp only [p, hp0_j]; exact hp_err, hq_err⟩
  obtain ⟨hnonempty, hdecay⟩ := hcor p q hpq hball
  obtain ⟨lam, hlam⟩ := hnonempty
  let U := walkOp (shiftOp 2 p q)
    (coinOp (defectCoinFn witnessC0 witnessC1)
      (defectCoinFn_norm_le_one witness_isCoinAssump))
  have hpq_unit := mem_unitShiftDomain_iff.mp (mem_unitShiftDomain_of_mem_dirUnitShiftDomain hpq)
  have hU_unit : U ∈ unitary (WalkHilbert 2 →L[ℂ] WalkHilbert 2) :=
    walkOp_mem_unitary (shiftOp_mem_unitary 2 p q hpq_unit)
      (coinOp_mem_unitary (defectCoinFn witnessC0 witnessC1)
        (defectCoinFn_norm_le_one witness_isCoinAssump)
        (defectCoinFn_mem_unitary witness_isCoinAssump))
  have hker_ne : (U - lam • (1 : WalkHilbert 2 →L[ℂ] WalkHilbert 2)).ker ≠ ⊥ := by
    rw [← ContinuousLinearMap.mem_pointSpectrum_iff]
    exact mem_pointSpectrum_of_mem_discreteSpectrum_of_isStarNormal
      (isStarNormal_of_mem_unitary hU_unit) hlam
  obtain ⟨ψ, hψ_ker, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hess : (essentialSpectrum ℂ U).Nonempty :=
    essentialSpectrum_nonempty (infiniteDimensional_walkHilbert (by norm_num)) U
  have hs_pos : 0 < spectralDist U lam := spectralDist_pos_of_mem_discreteSpectrum hess hlam
  let t : ℝ := min (spectralDist U lam) 1 / 4
  have ht_pos : 0 < t := div_pos (lt_min hs_pos zero_lt_one) (by norm_num)
  have ht_le_quarter : t ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let δ : ℝ := Real.log (1 + t)
  have hδ_pos : 0 < δ := Real.log_pos (by linarith)
  have hsinh : 2 * Real.sinh δ < spectralDist U lam := by
    rw [Real.sinh_eq, mul_div_cancel₀ _ two_ne_zero, Real.exp_neg,
      Real.exp_log (by linarith)]
    have h1t_pos : (0 : ℝ) < 1 + t := by linarith
    have hinv : 1 + t - (1 + t)⁻¹ < 4 * t := by
      rw [← mul_lt_mul_iff_left₀ h1t_pos]
      have hmul : (1 + t) * (1 + t - (1 + t)⁻¹) = (1 + t) ^ 2 - 1 := by field_simp [h1t_pos.ne']
      nlinarith [sq_nonneg t]
    have h4t : 4 * t ≤ spectralDist U lam := by
      dsimp only [t]; linarith [min_le_left (spectralDist U lam) 1]
    linarith
  have hψ_dom : ψ ∈ (expMulOp (absPosOp 2) (isSelfAdjoint_absPosOp 2) δ).domain :=
    mem_domain_exp_absPosOp_of_mem_ker_discreteSpectrum_dist (by norm_num) p q
      (mem_unitShiftDomain_of_mem_dirUnitShiftDomain hpq)
      (defectCoinFn witnessC0 witnessC1) (defectCoinFn_mem_unitary witness_isCoinAssump)
      hlam hψ_ker hδ_pos hsinh
  obtain ⟨C, hC_pos, hC_bd⟩ := hdecay hlam hψ_ker hδ_pos hsinh
  exact ⟨p, q, lam, ψ, δ, C, hpq, hlam, hψ_ne, hψ_ker, hδ_pos, hsinh, hψ_dom, hC_pos, hC_bd⟩

end IntendedDomainWitness

end Papers.arxiv_2403_04214

end
