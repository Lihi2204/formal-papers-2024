module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Near-Field
   Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks", arXiv:2408.01684
   (v1), https://arxiv.org/abs/2408.01684v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01684.PhaseGradient

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Diagonal Power Feasibility and Unconditional WMMSE Capacity Upper Bounds

This module formalizes the full-matrix SIM cascade compatibility with `bsLayerSlice`, diagonal and
nonnegative square-root diagonal power feasibility sets (`diagPowerFeasibleSet` and
`nonnegDiagPowerFeasibleSet`) with existence and uniqueness of global minimizers for $(\mathcal{P}
2.1)$, and unconditional Frobenius-norm upper bounds on achievable rates and the weighted WMMSE
objective via `InformationTheory.mimoInstCapacityNats_eq_sum_eigenvalues` and
`frobenius_norm_simChain_le`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for `arXiv:2408.01684v1`.

## Main declarations

* `Papers.arxiv_2408_01684.bsLayerSlice_mul`,
  `Papers.arxiv_2408_01684.simChain_mul_bsLayerSlice`: compatibility of `bsLayerSlice` with Eq.
  (14b) cascaded wave-domain products `simChain m Φ W * W1_full`.
* `Papers.arxiv_2408_01684.IsDiagPowerTuple`,
  `Papers.arxiv_2408_01684.diagPowerFeasibleSet`,
  `Papers.arxiv_2408_01684.exists_isMinOn_powerSubproblemObj_diag`,
  `Papers.arxiv_2408_01684.unique_isMinOn_powerSubproblemObj_diag`,
  `Papers.arxiv_2408_01684.nonnegDiagPowerFeasibleSet`,
  `Papers.arxiv_2408_01684.exists_isMinOn_powerSubproblemObj_nonnegDiag`,
  `Papers.arxiv_2408_01684.unique_isMinOn_powerSubproblemObj_nonnegDiag`: compactness, convexity,
  existence, and strict-convexity uniqueness for $(\mathcal{P}2.1)$ over diagonal and
  nonnegative square-root diagonal allocations $\mathbf{P}_k = \mathrm{diag}(\sqrt{p_{k,m}})$.
* `Papers.arxiv_2408_01684.norm_inv_le_of_posSemidef_add_smul`,
  `Papers.arxiv_2408_01684.achievableRateFromCov_le_frobenius`,
  `Papers.arxiv_2408_01684.userAchievableRate_le_frobenius`,
  `Papers.arxiv_2408_01684.simMimoRateUpperBound`,
  `Papers.arxiv_2408_01684.weightedSumRate_le_simMimoRateUpperBound`,
  `Papers.arxiv_2408_01684.weightedWmmseObj_le_simMimoRateUpperBound`: unconditional
  power-budget upper bounds on rates and WMMSE objectives.

## Source correspondence

* Section III.A & Section IV.A, Eq. (14b) & Eq. (11): `bsLayerSlice_mul`,
  `simChain_mul_bsLayerSlice`, `IsDiagPowerTuple`, `diagPowerFeasibleSet`,
  `nonnegDiagPowerFeasibleSet`.
* Section IV.A.3 & IV.A.5 (Algorithm 1): existence/uniqueness on diagonal power constraints
  and boundedness of the achievable weighted sum rate under transmit power constraint `P_max`.
-/

public section

namespace Papers.arxiv_2408_01684

open Matrix PaperLib
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### Full-Matrix SIM Cascade Bridge and Diagonal Power Feasibility -/

/-- Left multiplication by any wave-domain matrix commutes with `bsLayerSlice`. -/
theorem bsLayerSlice_mul {K M N P : ℕ} (A : Matrix (Fin P) (Fin N) ℂ)
    (W1_full : Matrix (Fin N) (Fin (K * M)) ℂ) (k : Fin K) :
    bsLayerSlice (A * W1_full) k = A * bsLayerSlice W1_full k := by
  ext p m
  simp only [bsLayerSlice_apply, Matrix.mul_apply]

/-- Slicing the Eq. (14b) matrix product `simChain m Φ W * W1_full` recovers
`simChain m Φ W * bsLayerSlice W1_full k` for each user `k`. -/
theorem simChain_mul_bsLayerSlice {K M N m : ℕ} (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1_full : Matrix (Fin N) (Fin (K * M)) ℂ)
    (k : Fin K) :
    bsLayerSlice (simChain m Φ W * W1_full) k = simChain m Φ W * bsLayerSlice W1_full k :=
  bsLayerSlice_mul (simChain m Φ W) W1_full k

/-- Predicate that every per-user transmit power matrix $\mathbf{P}_k$ is diagonal. -/
def IsDiagPowerTuple {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∀ (k : Fin K) (i j : Fin M), i ≠ j → P k i j = 0

/-- Equivalence characterizing `IsDiagPowerTuple`. -/
@[simp, grind =]
theorem isDiagPowerTuple_iff {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    IsDiagPowerTuple P ↔ ∀ (k : Fin K) (i j : Fin M), i ≠ j → P k i j = 0 := by rfl

/-- Diagonal power feasible set `{P ∈ powerFeasibleSet K M P_max | IsDiagPowerTuple P}`. -/
def diagPowerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    Set (Fin K → Matrix (Fin M) (Fin M) ℂ) :=
  {P | P ∈ powerFeasibleSet K M P_max ∧ IsDiagPowerTuple P}

/-- Membership characterization for `diagPowerFeasibleSet`. -/
@[simp, grind =]
theorem mem_diagPowerFeasibleSet_iff {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (P_max : ℝ) :
    P ∈ diagPowerFeasibleSet K M P_max ↔
      SatisfiesPowerConstraint P P_max ∧ IsDiagPowerTuple P := by
  rw [diagPowerFeasibleSet, Set.mem_ofPred_eq, mem_powerFeasibleSet_iff]

/-- `diagPowerFeasibleSet` is closed in the Frobenius product topology. -/
theorem isClosed_diagPowerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    IsClosed (diagPowerFeasibleSet K M P_max) := by
  have hdiag : IsClosed {P : Fin K → Matrix (Fin M) (Fin M) ℂ | IsDiagPowerTuple P} := by
    have heq : {P : Fin K → Matrix (Fin M) (Fin M) ℂ | IsDiagPowerTuple P} =
        ⋂ (k : Fin K) (i : Fin M) (j : Fin M) (_ : i ≠ j), {P | P k i j = 0} := by
      ext P; simp [isDiagPowerTuple_iff]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))
  exact (isClosed_powerFeasibleSet K M P_max).inter hdiag

/-- `diagPowerFeasibleSet` is compact. -/
theorem isCompact_diagPowerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    IsCompact (diagPowerFeasibleSet K M P_max) :=
  (isCompact_powerFeasibleSet K M P_max).of_isClosed_subset
    (isClosed_diagPowerFeasibleSet K M P_max) (fun _ h ↦ h.1)

/-- `diagPowerFeasibleSet` is convex over $\mathbb{R}$. -/
theorem convex_diagPowerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    Convex ℝ (diagPowerFeasibleSet K M P_max) := by
  have heq : diagPowerFeasibleSet K M P_max =
      powerFeasibleSet K M P_max ∩ {P | IsDiagPowerTuple P} := rfl
  rw [heq]
  refine (convex_powerFeasibleSet K M P_max).inter ?_
  intro P hP Q hQ a b _ _ _ k i j hij
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply]
  rw [hP k i j hij, hQ k i j hij, smul_zero, smul_zero, add_zero]

/-- Existence of a minimizer of `powerSubproblemObj` over `diagPowerFeasibleSet`. -/
theorem exists_isMinOn_powerSubproblemObj_diag {K M : ℕ} {P_max : ℝ} (hP_max : 0 ≤ P_max)
    (A B : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    ∃ P_opt ∈ diagPowerFeasibleSet K M P_max,
      IsMinOn (powerSubproblemObj A B) (diagPowerFeasibleSet K M P_max) P_opt := by
  have hne : (diagPowerFeasibleSet K M P_max).Nonempty :=
    ⟨0, by simp [mem_diagPowerFeasibleSet_iff, satisfiesPowerConstraint_iff, hP_max]⟩
  exact (isCompact_diagPowerFeasibleSet K M P_max).exists_isMinOn hne
    (continuous_powerSubproblemObj A B).continuousOn

/-- Uniqueness of the minimizer of `powerSubproblemObj` over `diagPowerFeasibleSet` when
$\mathbf{A}_i \succ \mathbf{0}$. -/
theorem unique_isMinOn_powerSubproblemObj_diag {K M : ℕ} {P_max : ℝ}
    {A : Fin K → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ i, (A i).PosDef)
    (B : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {P₁ P₂ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hP₁ : P₁ ∈ diagPowerFeasibleSet K M P_max)
    (hmin₁ : IsMinOn (powerSubproblemObj A B) (diagPowerFeasibleSet K M P_max) P₁)
    (hP₂ : P₂ ∈ diagPowerFeasibleSet K M P_max)
    (hmin₂ : IsMinOn (powerSubproblemObj A B) (diagPowerFeasibleSet K M P_max) P₂) :
    P₁ = P₂ := by
  by_contra hneq
  have hhalf : (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂ ∈ diagPowerFeasibleSet K M P_max :=
    convex_diagPowerFeasibleSet K M P_max hP₁ hP₂ (by norm_num) (by norm_num) (by norm_num)
  have hconv := strictConvexOn_powerFeasibleSet_powerSubproblemObj P_max A B hA
  have hlt := hconv.2 hP₁.1 hP₂.1 hneq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 := hmin₁ hhalf
  simp only [Set.mem_ofPred_eq] at hle1
  have heq : powerSubproblemObj A B P₁ = powerSubproblemObj A B P₂ :=
    le_antisymm (hmin₁ hP₂) (hmin₂ hP₁)
  simp only [smul_eq_mul] at hlt
  linarith

/-- Nonnegative square-root diagonal power feasible set from Section III.A, consisting of tuples
$\mathbf{P}_k = \mathrm{diag}(\sqrt{p_{k,1}}, \dots, \sqrt{p_{k,M}})$ with $p_{k,m} \ge 0$ and
$\sum_{k,m} p_{k,m} \le P_{\max}$. -/
def nonnegDiagPowerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    Set (Fin K → Matrix (Fin M) (Fin M) ℂ) :=
  {P | ∃ p : Fin K → Fin M → ℝ, (∀ k m, 0 ≤ p k m) ∧
    (∀ k, P k = powerAllocMatrix (p k)) ∧ (∑ k : Fin K, ∑ m : Fin M, p k m ≤ P_max)}

/-- Characterization of `nonnegDiagPowerFeasibleSet` as nonnegative real diagonal entries inside
`diagPowerFeasibleSet`. -/
theorem nonnegDiagPowerFeasibleSet_eq {K M : ℕ} (P_max : ℝ) :
    nonnegDiagPowerFeasibleSet K M P_max =
      {P ∈ diagPowerFeasibleSet K M P_max |
        ∀ k m, 0 ≤ (P k m m).re ∧ (P k m m).im = 0} := by
  ext P
  constructor
  · rintro ⟨p, hp_nn, hp_eq, hp_sum⟩
    refine ⟨⟨?_, fun k i j hij ↦ by rw [hp_eq k, powerAllocMatrix_apply_ne _ hij]⟩, fun k m ↦ ?_⟩
    · rw [mem_powerFeasibleSet_iff, satisfiesPowerConstraint_iff]
      simpa [hp_eq, norm_sq_powerAllocMatrix (hp_nn _)] using hp_sum
    · rw [hp_eq k, powerAllocMatrix_apply_same]
      exact ⟨Real.sqrt_nonneg _, Complex.ofReal_im _⟩
  · rintro ⟨⟨hfeas, hdiag⟩, hnonneg⟩
    refine ⟨fun k m ↦ ((P k m m).re) ^ 2, fun k m ↦ sq_nonneg _, fun k ↦ ?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij
        rw [powerAllocMatrix_apply_same, Real.sqrt_sq (hnonneg k i).1]
        exact Complex.ext rfl (hnonneg k i).2
      · rw [powerAllocMatrix_apply_ne _ hij, hdiag k i j hij]
    · have hnorm (k : Fin K) : ‖P k‖ ^ 2 = ∑ m : Fin M, (P k m m).re ^ 2 := by
        have heq : P k = Matrix.diagonal fun m ↦ ((P k m m).re : ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij; exact Complex.ext (by simp) (by simp [(hnonneg k i).2])
          · simp [hdiag k i j hij, hij]
        conv_lhs => rw [heq, norm_sq_diagonal_real]
      rw [mem_powerFeasibleSet_iff, satisfiesPowerConstraint_iff] at hfeas
      simpa only [hnorm] using hfeas

/-- `nonnegDiagPowerFeasibleSet` is closed. -/
theorem isClosed_nonnegDiagPowerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    IsClosed (nonnegDiagPowerFeasibleSet K M P_max) := by
  rw [nonnegDiagPowerFeasibleSet_eq]
  have hreal : IsClosed {P : Fin K → Matrix (Fin M) (Fin M) ℂ |
      ∀ k m, 0 ≤ (P k m m).re ∧ (P k m m).im = 0} := by
    have heq : {P : Fin K → Matrix (Fin M) (Fin M) ℂ |
        ∀ k m, 0 ≤ (P k m m).re ∧ (P k m m).im = 0} =
        ⋂ (k : Fin K) (m : Fin M),
          {P | 0 ≤ (P k m m).re} ∩ {P | (P k m m).im = 0} := by
      ext P; simp
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun m ↦ ?_
    have hcont : Continuous fun P : Fin K → Matrix (Fin M) (Fin M) ℂ ↦ P k m m :=
      (continuous_apply m).comp ((continuous_apply m).comp (continuous_apply k))
    exact (isClosed_Ici.preimage (Complex.continuous_re.comp hcont)).inter
      (isClosed_singleton.preimage (Complex.continuous_im.comp hcont))
  exact (isClosed_diagPowerFeasibleSet K M P_max).inter hreal

/-- `nonnegDiagPowerFeasibleSet` is compact. -/
theorem isCompact_nonnegDiagPowerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    IsCompact (nonnegDiagPowerFeasibleSet K M P_max) := by
  refine (isCompact_diagPowerFeasibleSet K M P_max).of_isClosed_subset
    (isClosed_nonnegDiagPowerFeasibleSet K M P_max) ?_
  rw [nonnegDiagPowerFeasibleSet_eq]
  exact fun _ h ↦ h.1

/-- `nonnegDiagPowerFeasibleSet` is convex over $\mathbb{R}$. -/
theorem convex_nonnegDiagPowerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    Convex ℝ (nonnegDiagPowerFeasibleSet K M P_max) := by
  have heq : {P : Fin K → Matrix (Fin M) (Fin M) ℂ |
      P ∈ diagPowerFeasibleSet K M P_max ∧ ∀ k m, 0 ≤ (P k m m).re ∧ (P k m m).im = 0} =
      diagPowerFeasibleSet K M P_max ∩ {P | ∀ k m, 0 ≤ (P k m m).re ∧ (P k m m).im = 0} := rfl
  rw [nonnegDiagPowerFeasibleSet_eq, heq]
  refine (convex_diagPowerFeasibleSet K M P_max).inter ?_
  intro P hP Q hQ a b ha hb _ k m
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨by nlinarith [(hP k m).1, (hQ k m).1], by rw [(hP k m).2, (hQ k m).2]; ring⟩

/-- Existence of a minimizer of `powerSubproblemObj` over `nonnegDiagPowerFeasibleSet`. -/
theorem exists_isMinOn_powerSubproblemObj_nonnegDiag {K M : ℕ} {P_max : ℝ} (hP_max : 0 ≤ P_max)
    (A B : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    ∃ P_opt ∈ nonnegDiagPowerFeasibleSet K M P_max,
      IsMinOn (powerSubproblemObj A B) (nonnegDiagPowerFeasibleSet K M P_max) P_opt := by
  have hne : (nonnegDiagPowerFeasibleSet K M P_max).Nonempty :=
    ⟨0, ⟨0, fun _ _ ↦ le_rfl, fun _ ↦ by ext i j; by_cases hij : i = j <;> simp [hij],
      by simpa using hP_max⟩⟩
  exact (isCompact_nonnegDiagPowerFeasibleSet K M P_max).exists_isMinOn hne
    (continuous_powerSubproblemObj A B).continuousOn

/-- Uniqueness of the minimizer of `powerSubproblemObj` over `nonnegDiagPowerFeasibleSet`
when $\mathbf{A}_i \succ \mathbf{0}$. -/
theorem unique_isMinOn_powerSubproblemObj_nonnegDiag {K M : ℕ} {P_max : ℝ}
    {A : Fin K → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ i, (A i).PosDef)
    (B : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {P₁ P₂ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hP₁ : P₁ ∈ nonnegDiagPowerFeasibleSet K M P_max)
    (hmin₁ : IsMinOn (powerSubproblemObj A B) (nonnegDiagPowerFeasibleSet K M P_max) P₁)
    (hP₂ : P₂ ∈ nonnegDiagPowerFeasibleSet K M P_max)
    (hmin₂ : IsMinOn (powerSubproblemObj A B) (nonnegDiagPowerFeasibleSet K M P_max) P₂) :
    P₁ = P₂ := by
  by_contra hneq
  have hhalf : (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂ ∈ nonnegDiagPowerFeasibleSet K M P_max :=
    convex_nonnegDiagPowerFeasibleSet K M P_max hP₁ hP₂ (by norm_num) (by norm_num) (by norm_num)
  have h1 : P₁ ∈ powerFeasibleSet K M P_max := by
    rw [nonnegDiagPowerFeasibleSet_eq] at hP₁; exact hP₁.1.1
  have h2 : P₂ ∈ powerFeasibleSet K M P_max := by
    rw [nonnegDiagPowerFeasibleSet_eq] at hP₂; exact hP₂.1.1
  have hconv := strictConvexOn_powerFeasibleSet_powerSubproblemObj P_max A B hA
  have hlt := hconv.2 h1 h2 hneq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 := hmin₁ hhalf
  simp only [Set.mem_ofPred_eq] at hle1
  have heq : powerSubproblemObj A B P₁ = powerSubproblemObj A B P₂ :=
    le_antisymm (hmin₁ hP₂) (hmin₂ hP₁)
  simp only [smul_eq_mul] at hlt
  linarith

/-! ### Unconditional Transmit-Power Capacity and WMMSE Upper Bounds -/

private lemma posDef_posSemidef_add_smul {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) {σ : ℝ} (hσ : 0 < σ) :
    (S + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
  have hsmul : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      (σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    ext i j; simp [Algebra.smul_def]
  rw [hsmul]
  exact PosDef.posSemidef_add hS (PosDef.one.smul (sq_pos_of_pos hσ))

private lemma re_dotProduct_inv_mulVec_le {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) {σ : ℝ} (hσ : 0 < σ) (v : Fin M → ℂ) :
    let Q := S + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
    (star v ⬝ᵥ (Q⁻¹ *ᵥ v)).re ≤ (1 / σ ^ 2) * (star v ⬝ᵥ v).re := by
  classical
  intro Q
  have hQ : Q.PosDef := posDef_posSemidef_add_smul hS hσ
  have hR_psd : (CFC.sqrt Q).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt Q) := hQ.isStrictlyPositive.isUnit_cfcSqrt Q
  generalize CFC.sqrt Q = R at hR_psd hsq hunit
  have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv_sq : R⁻¹ * R⁻¹ = Q⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc Q * (R⁻¹ * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by rw [hsq]
      _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
  let y : Fin M → ℂ := R⁻¹ *ᵥ v
  have hRy : R *ᵥ y = v := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hquad_inv : star v ⬝ᵥ (Q⁻¹ *ᵥ v) = star y ⬝ᵥ y := by
    calc star v ⬝ᵥ (Q⁻¹ *ᵥ v)
        = star (R *ᵥ y) ⬝ᵥ (R⁻¹ *ᵥ (R⁻¹ *ᵥ v)) := by
            rw [hRy, ← hinv_sq, ← Matrix.mulVec_mulVec]
      _ = star y ⬝ᵥ (R *ᵥ (R⁻¹ *ᵥ (R⁻¹ *ᵥ v))) := by
            rw [Matrix.star_mulVec, hR_herm, ← Matrix.dotProduct_mulVec]
      _ = star y ⬝ᵥ y := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hquad_v : star v ⬝ᵥ v = star y ⬝ᵥ (Q *ᵥ y) := by
    calc star v ⬝ᵥ v
        = star (R *ᵥ y) ⬝ᵥ (R *ᵥ y) := by rw [hRy]
      _ = star y ⬝ᵥ (R *ᵥ (R *ᵥ y)) := by
            rw [Matrix.star_mulVec, hR_herm, ← Matrix.dotProduct_mulVec]
      _ = star y ⬝ᵥ (Q *ᵥ y) := by rw [Matrix.mulVec_mulVec, hsq]
  have hS_nn : 0 ≤ (star y ⬝ᵥ (S *ᵥ y)).re :=
    (Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg y)).1
  have hdecomp : (star v ⬝ᵥ v).re = (star y ⬝ᵥ (S *ᵥ y)).re + σ ^ 2 * (star y ⬝ᵥ y).re := by
    rw [hquad_v]
    simp only [Q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hσ_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hle : σ ^ 2 * (star y ⬝ᵥ y).re ≤ (star v ⬝ᵥ v).re := by
    rw [hdecomp]; exact le_add_of_nonneg_left hS_nn
  rw [hquad_inv]
  calc (star y ⬝ᵥ y).re
      = (1 / σ ^ 2) * (σ ^ 2 * (star y ⬝ᵥ y).re) := by field_simp [hσ_pos.ne']
    _ ≤ (1 / σ ^ 2) * (star v ⬝ᵥ v).re := mul_le_mul_of_nonneg_left hle (by positivity)

private lemma re_trace_mul_inv_le {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) {σ : ℝ} (hσ : 0 < σ) (F : Matrix (Fin M) (Fin M) ℂ) :
    let Q := S + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
    ((Fᴴ * Q⁻¹ * F).trace).re ≤ (1 / σ ^ 2) * ‖F‖ ^ 2 := by
  intro Q
  have hcol (j : Fin M) :
      ((Fᴴ * Q⁻¹ * F) j j).re ≤ (1 / σ ^ 2) * ((Fᴴ * F) j j).re := by
    let v : Fin M → ℂ := fun i ↦ F i j
    have hL : (Fᴴ * Q⁻¹ * F) j j = star v ⬝ᵥ (Q⁻¹ *ᵥ v) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, v]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Pi.star_apply, mul_assoc]
    have hR : (Fᴴ * F) j j = star v ⬝ᵥ v := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, v]
    rw [hL, hR]
    exact re_dotProduct_inv_mulVec_le hS hσ v
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  calc ∑ j : Fin M, ((Fᴴ * Q⁻¹ * F) j j).re
      ≤ ∑ j : Fin M, (1 / σ ^ 2) * ((Fᴴ * F) j j).re := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (1 / σ ^ 2) * ∑ j : Fin M, ((Fᴴ * F) j j).re := by rw [Finset.mul_sum]
    _ = (1 / σ ^ 2) * ((Fᴴ * F).trace).re := by
        simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    _ = (1 / σ ^ 2) * ‖F‖ ^ 2 := by rw [norm_sq_eq_re_trace_conjTranspose_mul]

private lemma norm_le_re_trace_of_posSemidef {M : ℕ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : B.PosSemidef) : ‖B‖ ≤ (B.trace).re := by
  classical
  let U : Matrix (Fin M) (Fin M) ℂ := hB.isHermitian.eigenvectorUnitary
  have hU2 : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hB.isHermitian.eigenvectorUnitary.prop
  let lam : Fin M → ℝ := hB.isHermitian.eigenvalues
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hspec : B = U * D * star U := hB.isHermitian.spectral_theorem
  have htr : (B.trace).re = ∑ i : Fin M, lam i := by
    rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
      Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hsq : ‖B‖ ^ 2 = ∑ i : Fin M, lam i ^ 2 := by
    rw [norm_sq_eq_re_trace_conjTranspose_mul, hB.isHermitian.eq, hspec]
    have hmul : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
      calc (U * D * star U) * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  have hlam_nn : ∀ i : Fin M, 0 ≤ lam i := fun i ↦ hB.eigenvalues_nonneg i
  have hsum_le : ∑ i : Fin M, lam i ^ 2 ≤ (∑ i : Fin M, lam i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hlam_nn i
  have htr_nn : 0 ≤ (B.trace).re := by rw [htr]; exact Finset.sum_nonneg fun i _ ↦ hlam_nn i
  nlinarith [norm_nonneg B]

/-- Frobenius-norm upper bound on $(\mathbf{S} + \sigma^2 \mathbf{I}_M)^{-1}$ for any
positive semidefinite $\mathbf{S} \succeq \mathbf{0}$ and $\sigma > 0$. -/
theorem norm_inv_le_of_posSemidef_add_smul {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) {σ : ℝ} (hσ : 0 < σ) :
    let Q := S + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
    ‖Q⁻¹‖ ≤ (M : ℝ) / σ ^ 2 := by
  intro Q
  have hQ : Q.PosDef := posDef_posSemidef_add_smul hS hσ
  have htr : (Q⁻¹.trace).re ≤ (M : ℝ) / σ ^ 2 := by
    have h1 := re_trace_mul_inv_le hS hσ (1 : Matrix (Fin M) (Fin M) ℂ)
    have hnorm1 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ^ 2 = (M : ℝ) := by
      simpa using norm_sq_diagonal_real (fun _ : Fin M ↦ (1 : ℝ))
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hnorm1] at h1
    rw [one_div, inv_mul_eq_div] at h1
    exact h1
  exact (norm_le_re_trace_of_posSemidef hQ.inv.posSemidef).trans htr

/-- Frobenius upper bound on `achievableRateFromCov Q F` when $\mathbf{Q} = \mathbf{S} +
\sigma^2 \mathbf{I}_M$ with $\mathbf{S} \succeq \mathbf{0}$ and $\sigma > 0$. -/
theorem achievableRateFromCov_le_frobenius {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) {σ : ℝ} (hσ : 0 < σ) (F : Matrix (Fin M) (Fin M) ℂ) :
    achievableRateFromCov (S + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) F ≤
      (1 / σ ^ 2) * ‖F‖ ^ 2 := by
  classical
  set Q := S + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hQ : Q.PosDef := posDef_posSemidef_add_smul hS hσ
  let R : Matrix (Fin M) (Fin M) ℂ := CFC.sqrt Q
  let Γ : Matrix (Fin M) (Fin M) ℂ := R⁻¹ * (F * Fᴴ) * R⁻¹
  have hRinv_H : R⁻¹ᴴ = R⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose,
      (CFC.sqrt_nonneg Q).star_eq]
  have hΓ : Γ.PosSemidef := by
    rw [show Γ = (R⁻¹ * F) * (R⁻¹ * F)ᴴ by
      simp [Γ, Matrix.conjTranspose_mul, hRinv_H, Matrix.mul_assoc]]
    exact posSemidef_self_mul_conjTranspose _
  have hdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)
  have hsq : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hinv_sq : R⁻¹ * R⁻¹ = Q⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc Q * (R⁻¹ * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by rw [hsq]
      _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
  have hΓ_tr : (Γ.trace).re = ((Fᴴ * Q⁻¹ * F).trace).re := by
    have h1 : Γ.trace = (Fᴴ * Q⁻¹ * F).trace := by
      calc Γ.trace = (R⁻¹ * (F * Fᴴ * R⁻¹)).trace := by simp only [Γ, Matrix.mul_assoc]
        _ = (F * Fᴴ * R⁻¹ * R⁻¹).trace := Matrix.trace_mul_comm _ _
        _ = (F * (Fᴴ * Q⁻¹)).trace := by simp only [Matrix.mul_assoc, hinv_sq]
        _ = (Fᴴ * Q⁻¹ * F).trace := Matrix.trace_mul_comm _ _
    rw [h1]
  have htr_eig : (Γ.trace).re = ∑ i : Fin M, hΓ.isHermitian.eigenvalues i := by
    rw [hΓ.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [achievableRateFromCov_eq_mimoInstCapacityNats_sqrt hQ F]
  change InformationTheory.mimoInstCapacityNats Γ ≤ _
  rw [InformationTheory.mimoInstCapacityNats_eq_sum_eigenvalues hΓ]
  have hlog : ∑ i : Fin M, Real.log (1 + hΓ.isHermitian.eigenvalues i) ≤
      ∑ i : Fin M, hΓ.isHermitian.eigenvalues i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : 0 ≤ hΓ.isHermitian.eigenvalues i := hΓ.eigenvalues_nonneg i
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + hΓ.isHermitian.eigenvalues i)]
  have htr_le := re_trace_mul_inv_le hS hσ F
  exact hlog.trans (htr_eig.symm.trans_le (hΓ_tr.symm ▸ htr_le))

/-- Explicit Frobenius-norm upper bound on each user's achievable rate. -/
theorem userAchievableRate_le_frobenius {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    userAchievableRate H G W1 P σ k ≤
      (1 / σ ^ 2) * ‖H k‖ ^ 2 * ‖G‖ ^ 2 * ‖W1 k‖ ^ 2 * ‖P k‖ ^ 2 := by
  rw [userAchievableRate_def, interferenceNoiseCov_def]
  have hrate := achievableRateFromCov_le_frobenius (posSemidef_interferenceSum (H k) G W1 P k) hσ
    (effectiveUserChannel (H k) G (W1 k) (P k))
  have hF : ‖effectiveUserChannel (H k) G (W1 k) (P k)‖ ≤
      ‖H k‖ * ‖G‖ * ‖W1 k‖ * ‖P k‖ := by
    rw [effectiveUserChannel_def]
    calc ‖H k * G * W1 k * P k‖
        ≤ ‖H k * G * W1 k‖ * ‖P k‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖H k * G‖ * ‖W1 k‖) * ‖P k‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖H k‖ * ‖G‖) * ‖W1 k‖) * ‖P k‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
  have hF2 : ‖effectiveUserChannel (H k) G (W1 k) (P k)‖ ^ 2 ≤
      ‖H k‖ ^ 2 * ‖G‖ ^ 2 * ‖W1 k‖ ^ 2 * ‖P k‖ ^ 2 := by
    calc ‖effectiveUserChannel (H k) G (W1 k) (P k)‖ ^ 2
        ≤ (‖H k‖ * ‖G‖ * ‖W1 k‖ * ‖P k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF 2
      _ = ‖H k‖ ^ 2 * ‖G‖ ^ 2 * ‖W1 k‖ ^ 2 * ‖P k‖ ^ 2 := by ring
  calc achievableRateFromCov _ _
      ≤ (1 / σ ^ 2) * ‖effectiveUserChannel (H k) G (W1 k) (P k)‖ ^ 2 := hrate
    _ ≤ (1 / σ ^ 2) * (‖H k‖ ^ 2 * ‖G‖ ^ 2 * ‖W1 k‖ ^ 2 * ‖P k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hF2 (by positivity)
    _ = _ := by ring

/-- Unconditional closed-form capacity upper bound determined solely by the transmit power budget
$P_{\max}$, SIM dimensions and inter-layer matrices, user channels, weights, and noise level
$\sigma^2$. -/
noncomputable def simMimoRateUpperBound {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) : ℝ :=
  (P_max / σ ^ 2) * (N : ℝ) * (∏ j : Fin m, ‖W j‖ ^ 2) *
    ∑ k : Fin K, η k * ‖H k‖ ^ 2 * ‖W1 k‖ ^ 2

/-- Definitional expansion of `simMimoRateUpperBound`. -/
theorem simMimoRateUpperBound_def {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) :
    simMimoRateUpperBound η H W W1 σ P_max =
      (P_max / σ ^ 2) * (N : ℝ) * (∏ j : Fin m, ‖W j‖ ^ 2) *
        ∑ k : Fin K, η k * ‖H k‖ ^ 2 * ‖W1 k‖ ^ 2 := by rfl

/-- Unconditional upper bound on `weightedSumRate` for every feasible power allocation and
unit-modulus SIM phase vector tuple. -/
theorem weightedSumRate_le_simMimoRateUpperBound {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) {σ P_max : ℝ} (hσ : 0 < σ)
    (hη : ∀ k, 0 ≤ η k) (hΦ : ∀ l, IsUnitModulus (Φ l))
    (hP : SatisfiesPowerConstraint P P_max) :
    weightedSumRate η H (simChain m Φ W) W1 P σ ≤
      simMimoRateUpperBound η H W W1 σ P_max := by
  have hG_sq : ‖simChain m Φ W‖ ^ 2 ≤ (N : ℝ) * ∏ j : Fin m, ‖W j‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_simChain_le m Φ W hΦ) 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Finset.prod_pow] at h1
  have hPk_sq (k : Fin K) : ‖P k‖ ^ 2 ≤ P_max :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖P j‖) (Finset.mem_univ k)).trans
      ((satisfiesPowerConstraint_iff P P_max).mp hP)
  rw [weightedSumRate_def]
  calc ∑ k : Fin K, η k * userAchievableRate H (simChain m Φ W) W1 P σ k
      ≤ ∑ k : Fin K, η k * ((1 / σ ^ 2) * ‖H k‖ ^ 2 * ‖simChain m Φ W‖ ^ 2 *
          ‖W1 k‖ ^ 2 * ‖P k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (userAchievableRate_le_frobenius H (simChain m Φ W) W1 P hσ k) (hη k)
    _ ≤ ∑ k : Fin K, η k * ((1 / σ ^ 2) * ‖H k‖ ^ 2 * ((N : ℝ) * ∏ j : Fin m, ‖W j‖ ^ 2) *
          ‖W1 k‖ ^ 2 * P_max) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hη k)
        refine mul_le_mul ?_ (hPk_sq k) (sq_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hG_sq (by positivity)
    _ = simMimoRateUpperBound η H W W1 σ P_max := by
        simp only [simMimoRateUpperBound_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unconditional upper bound on `weightedWmmseObj` for every feasible $(\mathbf{Z} \succ
\mathbf{0}, \mathbf{U}, \mathbf{P}, \mathbf{\Phi})$. -/
theorem weightedWmmseObj_le_simMimoRateUpperBound {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) {σ P_max : ℝ} (hσ : 0 < σ)
    (hη : ∀ k, 0 ≤ η k) (hZ : ∀ k, (Z k).PosDef) (hΦ : ∀ l, IsUnitModulus (Φ l))
    (hP : SatisfiesPowerConstraint P P_max) :
    weightedWmmseObj η H (simChain m Φ W) W1 P σ Z U ≤
      simMimoRateUpperBound η H W W1 σ P_max :=
  ((weightedWmmseObj_max_eq_weightedSumRate η H (simChain m Φ W) W1 P hσ hη).1 Z U hZ).trans
    (weightedSumRate_le_simMimoRateUpperBound η H Φ W W1 P hσ hη hΦ hP)

end Papers.arxiv_2408_01684
