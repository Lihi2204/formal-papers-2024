module

public import PaperLib.Probability.SingularSPDE.TorusBesov
public import Papers.arxiv_2409_10817.SchwartzConvolution

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Littlewood–Paley Partition, Dyadic Blocks, and Reconstruction (`arXiv:2409.10817v1`, Def. 2.1)

This module formalizes the Littlewood–Paley partition of unity and dyadic frequency blocks from
Definition 2.1 (`dfn:paraproduct`) of Masato Hoshino's *"A note on the Taylor estimates of iterated
paraproducts"* (`arXiv:2409.10817v1`) on `TauCeti.CoordinateSpace d`, reusing
`ProbabilityTheory.IsDyadicLPPartition`, `ProbabilityTheory.canonicalLPChi`,
`ProbabilityTheory.canonicalLPRho`, and `ProbabilityTheory.lpSymbol`:

* `IsLPPartition`: smooth nonnegative radial partition of unity $(\chi, \varrho)$ with
  $\mathrm{supp}(\chi) \subset B(0, 4/3)$ and
  $\mathrm{supp}(\varrho) \subset \{3/4 < |\xi| < 8/3\}$.
* `isLPPartition_canonical`: `(canonicalLPChi d, canonicalLPRho d)` satisfies `IsLPPartition`.
* `lpBlock`: Littlewood–Paley block $\Delta_j u = \mathcal{F}^{-1}(\rho_j \mathcal{F} u)$ on
  $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$.
* `lpBlock_compL_lpBlock_eq_zero`: spectral disjointness $\Delta_i \circ \Delta_j = 0$ for
  $|i - j| \ge 2$.
* `exists_lpBlock_eq_and_norm_le`, `lpBlock_toLp_top_ae_eq_conv`: uniform $L^p$ boundedness and
  convolution kernel representation for $p = \infty$.
* `tendsto_sum_lpBlock`, `eq_of_forall_lpBlock_eq`: Littlewood–Paley reconstruction
  $u = \sum_{j = -1}^\infty \Delta_j u$ in $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$.
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section LPPartition

/-- Smooth, nonnegative, radial Littlewood–Paley partition of unity `(χ, ϱ)` on
`CoordinateSpace d` with `tsupport χ ⊆ B(0, 4/3)` and `tsupport ϱ ⊆ {3/4 < ‖ξ‖ < 8/3}`. -/
def IsLPPartition (d : ℕ) (χ ϱ : CoordinateSpace d → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϱ ∧
    (∀ ξ : CoordinateSpace d, 0 ≤ χ ξ) ∧
    (∀ ξ : CoordinateSpace d, 0 ≤ ϱ ξ) ∧
    (∀ x y : CoordinateSpace d, ‖x‖ = ‖y‖ → χ x = χ y) ∧
    (∀ x y : CoordinateSpace d, ‖x‖ = ‖y‖ → ϱ x = ϱ y) ∧
    tsupport χ ⊆ ball (0 : CoordinateSpace d) (4 / 3) ∧
    tsupport ϱ ⊆ {ξ : CoordinateSpace d | 3 / 4 < ‖ξ‖ ∧ ‖ξ‖ < 8 / 3} ∧
    ∀ ξ : CoordinateSpace d,
      HasSum (fun j : ℕ ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • ξ)) (1 - χ ξ)

/-- Characterization lemma for `IsLPPartition`. -/
@[simp, grind =]
theorem isLPPartition_iff (d : ℕ) (χ ϱ : CoordinateSpace d → ℝ) :
    IsLPPartition d χ ϱ ↔
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϱ ∧
        (∀ ξ : CoordinateSpace d, 0 ≤ χ ξ) ∧
        (∀ ξ : CoordinateSpace d, 0 ≤ ϱ ξ) ∧
        (∀ x y : CoordinateSpace d, ‖x‖ = ‖y‖ → χ x = χ y) ∧
        (∀ x y : CoordinateSpace d, ‖x‖ = ‖y‖ → ϱ x = ϱ y) ∧
        tsupport χ ⊆ ball (0 : CoordinateSpace d) (4 / 3) ∧
        tsupport ϱ ⊆ {ξ : CoordinateSpace d | 3 / 4 < ‖ξ‖ ∧ ‖ξ‖ < 8 / 3} ∧
        ∀ ξ : CoordinateSpace d,
          HasSum (fun j : ℕ ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • ξ)) (1 - χ ξ) :=
  Iff.rfl

/-- Forgetful conversion from `IsLPPartition` to `ProbabilityTheory.IsDyadicLPPartition`. -/
theorem IsLPPartition.toIsDyadicLPPartition {d : ℕ} {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) : IsDyadicLPPartition d χ ϱ :=
  ⟨hLP.1, hLP.2.1,
    hLP.2.2.2.2.2.2.1.trans fun _ hξ ↦ (mem_ball_zero_iff.1 hξ).le,
    hLP.2.2.2.2.2.2.2.1.trans fun _ hξ ↦ ⟨hξ.1.le, hξ.2.le⟩,
    hLP.2.2.2.2.2.2.2.2⟩

/-- The canonical pair `(canonicalLPChi d, canonicalLPRho d)` satisfies `IsLPPartition d`. -/
theorem isLPPartition_canonical (d : ℕ) :
    IsLPPartition d (canonicalLPChi d) (canonicalLPRho d) := by
  have hdy := isDyadicLPPartition_canonical d
  refine ⟨hdy.1, hdy.2.1, fun ξ ↦ Real.smoothTransition.nonneg _,
    fun ξ ↦ canonicalLPRho_nonneg d ξ, ?_, ?_, ?_, ?_, hdy.2.2.2.2⟩
  · intro x y hxy
    change Real.smoothTransition ((25 / 16 - ‖x‖ ^ 2) / (25 / 16 - 16 / 25)) =
      Real.smoothTransition ((25 / 16 - ‖y‖ ^ 2) / (25 / 16 - 16 / 25))
    rw [hxy]
  · intro x y hxy
    have hchi : ∀ a b : CoordinateSpace d, ‖a‖ = ‖b‖ →
        canonicalLPChi d a = canonicalLPChi d b := fun a b hab ↦ by
      change Real.smoothTransition ((25 / 16 - ‖a‖ ^ 2) / (25 / 16 - 16 / 25)) =
        Real.smoothTransition ((25 / 16 - ‖b‖ ^ 2) / (25 / 16 - 16 / 25))
      rw [hab]
    have hxy2 : ‖(1 / 2 : ℝ) • x‖ = ‖(1 / 2 : ℝ) • y‖ := by
      simp only [norm_smul, hxy]
    change canonicalLPChi d ((1 / 2 : ℝ) • x) - canonicalLPChi d x =
      canonicalLPChi d ((1 / 2 : ℝ) • y) - canonicalLPChi d y
    rw [hchi _ _ hxy2, hchi _ _ hxy]
  · refine (closure_minimal (fun ξ hξ ↦ ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num : (5 / 4 : ℝ) < 4 / 3))
    rw [mem_closedBall_zero_iff]
    by_contra! hlt
    exact hξ (canonicalLPChi_eq_zero_of_le_norm hlt.le)
  · have hsub : Function.support (canonicalLPRho d) ⊆
        {ξ : CoordinateSpace d | (4 / 5 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 2} := fun ξ hξ ↦
      ⟨by by_contra! hlt; exact hξ (canonicalLPRho_eq_zero_of_norm_le hlt.le),
        by by_contra! hlt; exact hξ (canonicalLPRho_eq_zero_of_le_norm hlt.le)⟩
    have hcl : IsClosed {ξ : CoordinateSpace d | (4 / 5 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 2} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    exact (closure_minimal hsub hcl).trans fun ξ hξ ↦ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

end LPPartition

section SymbolsAndBlocks

variable {d : ℕ} {χ ϱ : CoordinateSpace d → ℝ}

/-- Smoothness of `lpSymbol χ ϱ j` for every `j : ℤ`. -/
theorem contDiff_lpSymbol (hLP : IsLPPartition d χ ϱ) (j : ℤ) :
    ContDiff ℝ ∞ (fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ j ξ : ℂ)) := by
  suffices h : ContDiff ℝ ∞ (lpSymbol χ ϱ j) from Complex.ofRealCLM.contDiff.comp h
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · have hz : lpSymbol χ ϱ j = 0 := by
      ext ξ; exact lpSymbol_of_lt_neg_one χ ϱ hlt ξ
    rw [hz]
    exact contDiff_zero_fun
  · have hneg1 : lpSymbol χ ϱ (-1) = χ := by
      ext ξ; exact lpSymbol_neg_one χ ϱ ξ
    rw [hneg1]
    exact hLP.1
  · have hj0 : 0 ≤ j := by omega
    have hpos : lpSymbol χ ϱ j = fun ξ ↦ ϱ (((2 : ℝ) ^ (-j)) • ξ) := by
      ext ξ; exact lpSymbol_of_nonneg χ ϱ hj0 ξ
    rw [hpos]
    exact hLP.2.1.comp (contDiff_const_smul ((2 : ℝ) ^ (-j)))

/-- Compact support of `lpSymbol χ ϱ j` for every `j : ℤ`. -/
theorem hasCompactSupport_lpSymbol (hLP : IsLPPartition d χ ϱ) (j : ℤ) :
    HasCompactSupport (fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ j ξ : ℂ)) := by
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · have hzero : (fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ j ξ : ℂ)) = 0 := by
      ext ξ; simp [lpSymbol_of_lt_neg_one χ ϱ hlt]
    rw [hzero]
    exact HasCompactSupport.zero
  · have hts : tsupport (fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ (-1) ξ : ℂ)) ⊆
        closedBall (0 : CoordinateSpace d) (4 / 3) := by
      simp_rw [lpSymbol_neg_one]
      exact (tsupport_comp_subset Complex.ofReal_zero χ).trans
        (hLP.2.2.2.2.2.2.1.trans ball_subset_closedBall)
    exact (isCompact_closedBall (0 : CoordinateSpace d) (4 / 3)).of_isClosed_subset
      (isClosed_tsupport _) hts
  · have hj0 : 0 ≤ j := by omega
    have hts : tsupport (fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ j ξ : ℂ)) ⊆
        closedBall (0 : CoordinateSpace d) ((8 / 3 : ℝ) * 2 ^ j) := by
      refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      rw [Function.mem_support, ne_eq, Complex.ofReal_eq_zero,
        lpSymbol_of_nonneg χ ϱ hj0] at hξ
      have hmem := (hLP.2.2.2.2.2.2.2.1 (subset_tsupport ϱ hξ)).2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg,
        inv_mul_lt_iff₀ (zpow_pos (two_pos : (0 : ℝ) < 2) j)] at hmem
      exact hmem.le.trans_eq (mul_comm _ _)
    exact (isCompact_closedBall (0 : CoordinateSpace d) ((8 / 3 : ℝ) * 2 ^ j)).of_isClosed_subset
      (isClosed_tsupport _) hts

/-- Dyadic symbol `lpSymbol χ ϱ j` bundled as a Schwartz function `𝓢(CoordinateSpace d, ℂ)`. -/
def lpSymbolSchwartz (hLP : IsLPPartition d χ ϱ) (j : ℤ) : 𝓢(CoordinateSpace d, ℂ) :=
  (hasCompactSupport_lpSymbol hLP j).toSchwartzMap (contDiff_lpSymbol hLP j)

/-- Pointwise evaluation of `lpSymbolSchwartz`. -/
@[simp]
theorem coe_lpSymbolSchwartz (hLP : IsLPPartition d χ ϱ) (j : ℤ) (ξ : CoordinateSpace d) :
    (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) ξ = (lpSymbol χ ϱ j ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- Littlewood–Paley block `Δ_j u = 𝓕⁻¹ (ρ_j 𝓕 u)` as a continuous linear operator on
`𝓢'(CoordinateSpace d, ℂ)`. -/
def lpBlock (χ ϱ : CoordinateSpace d → ℝ) (j : ℤ) :
    𝓢'(CoordinateSpace d, ℂ) →L[ℂ] 𝓢'(CoordinateSpace d, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ ↦ (lpSymbol χ ϱ j ξ : ℂ))

/-- Definition unfolding of `lpBlock`. -/
theorem lpBlock_def (χ ϱ : CoordinateSpace d → ℝ) (j : ℤ) :
    lpBlock χ ϱ j =
      TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ ↦ (lpSymbol χ ϱ j ξ : ℂ)) :=
  rfl

/-- Applying `lpBlock` to a tempered distribution `u`. -/
theorem lpBlock_apply (χ ϱ : CoordinateSpace d → ℝ) (j : ℤ) (u : 𝓢'(CoordinateSpace d, ℂ)) :
    lpBlock χ ϱ j u =
      TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ ↦ (lpSymbol χ ϱ j ξ : ℂ)) u :=
  rfl

/-- For `j < -1`, `lpBlock χ ϱ j = 0`. -/
@[simp]
theorem lpBlock_of_lt_neg_one (χ ϱ : CoordinateSpace d → ℝ) {j : ℤ} (hj : j < -1) :
    lpBlock χ ϱ j = 0 := by
  ext u f
  simp [lpBlock_def, lpSymbol_of_lt_neg_one χ ϱ hj]

/-- Nonnegativity of `lpSymbol χ ϱ j ξ` under `IsLPPartition`. -/
theorem lpSymbol_nonneg (hLP : IsLPPartition d χ ϱ) (j : ℤ) (ξ : CoordinateSpace d) :
    0 ≤ lpSymbol χ ϱ j ξ := by
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · rw [lpSymbol_of_lt_neg_one χ ϱ hlt]
  · rw [lpSymbol_neg_one]; exact hLP.2.2.1 ξ
  · rw [lpSymbol_of_nonneg χ ϱ (by omega)]; exact hLP.2.2.2.1 _

/-- Support of `lpSymbol χ ϱ (-1)` lies in `ball 0 (4 / 3)`. -/
theorem lpSymbol_neg_one_eq_zero_of_le_norm (hLP : IsLPPartition d χ ϱ)
    {ξ : CoordinateSpace d} (hξ : 4 / 3 ≤ ‖ξ‖) :
    lpSymbol χ ϱ (-1) ξ = 0 := by
  rw [lpSymbol_neg_one]
  by_contra hne
  have hmem := hLP.2.2.2.2.2.2.1 (subset_tsupport χ hne)
  rw [mem_ball_zero_iff] at hmem
  linarith

/-- For `j ≥ 0`, `lpSymbol χ ϱ j ξ = 0` when `‖ξ‖ ≤ (3 / 4) * 2^j`. -/
theorem lpSymbol_nonneg_eq_zero_of_norm_le (hLP : IsLPPartition d χ ϱ) {j : ℤ} (hj : 0 ≤ j)
    {ξ : CoordinateSpace d} (hξ : ‖ξ‖ ≤ (3 / 4 : ℝ) * 2 ^ j) :
    lpSymbol χ ϱ j ξ = 0 := by
  rw [lpSymbol_of_nonneg χ ϱ hj]
  by_contra hne
  have hmem := (hLP.2.2.2.2.2.2.2.1 (subset_tsupport ϱ hne)).1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg,
    lt_inv_mul_iff₀ (zpow_pos two_pos j)] at hmem
  linarith

/-- For `j ≥ 0`, `lpSymbol χ ϱ j ξ = 0` when `(8 / 3) * 2^j ≤ ‖ξ‖`. -/
theorem lpSymbol_nonneg_eq_zero_of_le_norm (hLP : IsLPPartition d χ ϱ) {j : ℤ} (hj : 0 ≤ j)
    {ξ : CoordinateSpace d} (hξ : (8 / 3 : ℝ) * 2 ^ j ≤ ‖ξ‖) :
    lpSymbol χ ϱ j ξ = 0 := by
  rw [lpSymbol_of_nonneg χ ϱ hj]
  by_contra hne
  have hmem := (hLP.2.2.2.2.2.2.2.1 (subset_tsupport ϱ hne)).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg,
    inv_mul_lt_iff₀ (zpow_pos two_pos j)] at hmem
  linarith

/-- Spectral support of `Δ_{-1} u`: vanishes outside `closedBall 0 (4 / 3)`. -/
theorem isVanishingOn_fourier_lpBlock_neg_one (hLP : IsLPPartition d χ ϱ)
    (u : 𝓢'(CoordinateSpace d, ℂ)) :
    IsVanishingOn (𝓕 (lpBlock χ ϱ (-1) u) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall (0 : CoordinateSpace d) (4 / 3))ᶜ := by
  rw [lpBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rw [lpSymbol_neg_one_eq_zero_of_le_norm hLP (not_le.1 (mt mem_closedBall_zero_iff.2 hξ)).le,
    Complex.ofReal_zero]

/-- Spectral support of `Δ_j u` for `j ≥ 0`: vanishes on `ball 0 ((3/4) 2^j) ∪ (closedBall 0
((8/3) 2^j))ᶜ`. -/
theorem isVanishingOn_fourier_lpBlock_nonneg (hLP : IsLPPartition d χ ϱ) {j : ℤ} (hj : 0 ≤ j)
    (u : 𝓢'(CoordinateSpace d, ℂ)) :
    IsVanishingOn (𝓕 (lpBlock χ ϱ j u) : 𝓢'(CoordinateSpace d, ℂ))
      (ball (0 : CoordinateSpace d) ((3 / 4 : ℝ) * 2 ^ j) ∪
        (closedBall (0 : CoordinateSpace d) ((8 / 3 : ℝ) * 2 ^ j))ᶜ) := by
  rw [lpBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rcases hξ with hball | hcompl
  · rw [lpSymbol_nonneg_eq_zero_of_norm_le hLP hj (mem_ball_zero_iff.1 hball).le,
      Complex.ofReal_zero]
  · rw [lpSymbol_nonneg_eq_zero_of_le_norm hLP hj
      (not_le.1 (mt mem_closedBall_zero_iff.2 hcompl)).le, Complex.ofReal_zero]

/-- Uniform closed-ball Fourier localization of `lpBlock χ ϱ ((n : ℤ) - 1) u` inside
`closedBall 0 ((4 / 3) * 2 ^ n)` for all `n : ℕ`. -/
theorem isVanishingOn_fourier_lpBlock_shifted (hLP : IsLPPartition d χ ϱ) (n : ℕ)
    (u : 𝓢'(CoordinateSpace d, ℂ)) :
    IsVanishingOn (𝓕 (lpBlock χ ϱ ((n : ℤ) - 1) u) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ n))ᶜ := by
  cases n with
  | zero =>
    simpa using isVanishingOn_fourier_lpBlock_neg_one hLP u
  | succ m =>
    have hm : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 := by omega
    refine (isVanishingOn_fourier_lpBlock_nonneg hLP hm u).mono ?_
    refine Set.subset_union_of_subset_right (Set.compl_subset_compl.2 (closedBall_subset_closedBall
      ?_)) _
    have hpow : (2 : ℝ) ^ ((((m + 1 : ℕ) : ℤ) - 1 : ℤ)) = (2 : ℝ) ^ m := by
      rw [show ((((m + 1 : ℕ) : ℤ) - 1 : ℤ)) = (m : ℤ) by omega, zpow_natCast]
    rw [hpow, pow_succ]
    linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]

/-- Pointwise symbol disjointness `lpSymbol χ ϱ i ξ * lpSymbol χ ϱ j ξ = 0` when `|i - j| ≥ 2`.
-/
theorem lpSymbol_mul_lpSymbol_eq_zero (hLP : IsLPPartition d χ ϱ) {i j : ℤ} (hij : 2 ≤ |i - j|)
    (ξ : CoordinateSpace d) :
    lpSymbol χ ϱ i ξ * lpSymbol χ ϱ j ξ = 0 := by
  suffices h : ∀ {a b : ℤ}, a + 2 ≤ b → lpSymbol χ ϱ a ξ * lpSymbol χ ϱ b ξ = 0 by
    rcases le_total i j with hij_le | hji_le
    · exact h (by have := abs_of_nonpos (sub_nonpos.2 hij_le); omega)
    · rw [mul_comm]; exact h (by have := abs_of_nonneg (sub_nonneg.2 hji_le); omega)
  intro a b hab
  rcases lt_trichotomy a (-1) with ha | rfl | ha
  · simp [lpSymbol_of_lt_neg_one χ ϱ ha]
  · have hb : (0 : ℤ) ≤ b := by omega
    rcases le_or_gt (4 / 3 : ℝ) ‖ξ‖ with hξ | hξ
    · simp [lpSymbol_neg_one_eq_zero_of_le_norm hLP hξ]
    · have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ b := zpow_le_zpow_right₀ one_le_two (by omega)
      have hle : ‖ξ‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ b := by
        have h1 : (4 / 3 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 : ℤ) := by norm_num
        nlinarith
      simp [lpSymbol_nonneg_eq_zero_of_norm_le hLP hb hle]
  · have ha0 : 0 ≤ a := by omega
    have hb0 : 0 ≤ b := by omega
    rcases le_or_gt ((8 / 3 : ℝ) * 2 ^ a) ‖ξ‖ with hξ | hξ
    · simp [lpSymbol_nonneg_eq_zero_of_le_norm hLP ha0 hξ]
    · have hpow : (2 : ℝ) ^ (a + 2) ≤ (2 : ℝ) ^ b := zpow_le_zpow_right₀ one_le_two hab
      rw [zpow_add₀ two_ne_zero] at hpow
      have hle : ‖ξ‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ b := by
        have : (8 / 3 : ℝ) * (2 : ℝ) ^ a ≤ (3 / 4 : ℝ) * ((2 : ℝ) ^ a * (2 : ℝ) ^ (2 : ℤ)) := by
          have ha2 : (0 : ℝ) < (2 : ℝ) ^ a := zpow_pos two_pos a
          nlinarith
        linarith
      simp [lpSymbol_nonneg_eq_zero_of_norm_le hLP hb0 hle]

/-- Spectral disjointness of Littlewood–Paley blocks: $\Delta_i \circ \Delta_j = 0$ whenever
$|i - j| \ge 2$. -/
theorem lpBlock_compL_lpBlock_eq_zero (hLP : IsLPPartition d χ ϱ) {i j : ℤ} (hij : 2 ≤ |i - j|) :
    lpBlock χ ϱ i ∘L lpBlock χ ϱ j = 0 := by
  have hi_tg := (hasCompactSupport_lpSymbol hLP i).hasTemperateGrowth (contDiff_lpSymbol hLP i)
  have hj_tg := (hasCompactSupport_lpSymbol hLP j).hasTemperateGrowth (contDiff_lpSymbol hLP j)
  rw [lpBlock_def, lpBlock_def,
    TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM hj_tg hi_tg]
  have hz : ((fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ j ξ : ℂ)) *
      fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ i ξ : ℂ)) = 0 := by
    ext ξ
    rw [Pi.mul_apply, Pi.zero_apply, ← Complex.ofReal_mul, mul_comm,
      lpSymbol_mul_lpSymbol_eq_zero hLP hij ξ, Complex.ofReal_zero]
  rw [hz, show (0 : CoordinateSpace d → ℂ) = fun _ ↦ 0 from rfl,
    TemperedDistribution.fourierMultiplierCLM_const, zero_smul]

/-- Commutativity of Littlewood–Paley blocks with any Fourier multiplier of temperate growth. -/
theorem lpBlock_fourierMultiplierCLM_comm (hLP : IsLPPartition d χ ϱ)
    {g : CoordinateSpace d → ℂ} (hg : g.HasTemperateGrowth)
    (j : ℤ) (u : 𝓢'(CoordinateSpace d, ℂ)) :
    lpBlock χ ϱ j (TemperedDistribution.fourierMultiplierCLM ℂ g u) =
      TemperedDistribution.fourierMultiplierCLM ℂ g (lpBlock χ ϱ j u) := by
  have hj := (hasCompactSupport_lpSymbol hLP j).hasTemperateGrowth (contDiff_lpSymbol hLP j)
  rw [lpBlock_apply, lpBlock_apply,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg hj,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hj hg, mul_comm]

/-- Uniform $L^p$ boundedness of `lpBlock χ ϱ j` for all $j \ge -1$ and $1 \le p \le \infty$. -/
theorem exists_lpBlock_eq_and_norm_le (hLP : IsLPPartition d χ ϱ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ)
      (f : Lp ℂ p (volume : Measure (CoordinateSpace d))),
      ∃ g : Lp ℂ p (volume : Measure (CoordinateSpace d)),
        lpBlock χ ϱ j (f : 𝓢'(CoordinateSpace d, ℂ)) = g ∧ ‖g‖ ≤ K * ‖f‖ := by
  set Iχ : ℝ := ∫ x : CoordinateSpace d, ‖𝓕⁻ (fun ξ ↦ (χ ξ : ℂ)) x‖
  set Iϱ : ℝ := ∫ x : CoordinateSpace d, ‖𝓕⁻ (fun ξ ↦ (ϱ ξ : ℂ)) x‖
  have hK0 : 0 ≤ max Iχ Iϱ := le_max_of_le_left (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨max Iχ Iϱ, hK0, fun {p} _ j f ↦ ?_⟩
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    rw [lpBlock_of_lt_neg_one χ ϱ hlt, zero_apply, Lp.toTemperedDistribution_zero]
  · obtain ⟨g, hg, hgn⟩ :=
      exists_fourierMultiplierCLM_eq_and_norm_le (lpSymbolSchwartz hLP (-1)) f
    have hcoe : (lpSymbolSchwartz hLP (-1) : CoordinateSpace d → ℂ) = fun ξ ↦ (χ ξ : ℂ) := by
      ext ξ; simp [coe_lpSymbolSchwartz, lpSymbol_neg_one]
    rw [hcoe] at hg hgn
    refine ⟨g, ?_, hgn.trans (mul_le_mul_of_nonneg_right (le_max_left Iχ Iϱ) (norm_nonneg f))⟩
    rw [lpBlock_apply]
    simpa [lpSymbol_neg_one] using hg
  · have hj0 : 0 ≤ j := by omega
    obtain ⟨g, hg, hgn⟩ :=
      exists_fourierMultiplierCLM_eq_and_norm_le (lpSymbolSchwartz hLP j) f
    have hcoe : (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) =
        fun ξ ↦ (ϱ (((2 : ℝ) ^ (-j)) • ξ) : ℂ) := by
      ext ξ; simp [coe_lpSymbolSchwartz, lpSymbol_of_nonneg χ ϱ hj0]
    rw [hcoe] at hg hgn
    refine ⟨g, ?_, hgn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))⟩
    · rw [lpBlock_apply]
      simpa [lpSymbol_of_nonneg χ ϱ hj0] using hg
    · rw [TauCeti.integral_norm_fourierInv_comp_smul (fun ξ ↦ (ϱ ξ : ℂ))
        (zpow_ne_zero (-j) two_ne_zero)]
      exact le_max_right Iχ Iϱ

/-- Representation of `lpBlock χ ϱ j (f : 𝓢')` as Schwartz convolution `(𝓕⁻ ρ_j) ⋆ f` for
`f : Lp ℂ ∞ volume`. -/
theorem lpBlock_toLp_top_ae_eq_conv (hLP : IsLPPartition d χ ϱ) (j : ℤ)
    (f : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    ∃ g : Lp ℂ ∞ (volume : Measure (CoordinateSpace d)),
      lpBlock χ ϱ j (f : 𝓢'(CoordinateSpace d, ℂ)) = g ∧
        (g : CoordinateSpace d → ℂ) =ᵐ[volume]
          (𝓕⁻ (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ,
            volume] (f : CoordinateSpace d → ℂ)) := by
  obtain ⟨g, hg, hae, _⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq
    (lpSymbolSchwartz hLP j) f (q := ∞) (r := 1) le_rfl (by simp)
  have hcoe : (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) =
      fun ξ ↦ (lpSymbol χ ϱ j ξ : ℂ) :=
    funext (coe_lpSymbolSchwartz hLP j)
  refine ⟨g, ?_, hae⟩
  rw [lpBlock_apply, ← hcoe]
  exact hg

end SymbolsAndBlocks

section Reconstruction

variable {d : ℕ} {χ ϱ : CoordinateSpace d → ℝ}

private def lpPartialSymbol (χ ϱ : CoordinateSpace d → ℝ) (N : ℕ) (ξ : CoordinateSpace d) : ℝ :=
  ∑ n ∈ Finset.range N, lpSymbol χ ϱ ((n : ℤ) - 1) ξ

private theorem contDiff_lpPartialSymbol (hLP : IsLPPartition d χ ϱ) (N : ℕ) :
    ContDiff ℝ ∞ (lpPartialSymbol χ ϱ N) := by
  refine ContDiff.sum fun n _ ↦ ?_
  rcases lt_trichotomy ((n : ℤ) - 1) (-1) with hlt | heq | hgt
  · have hz : (fun ξ : CoordinateSpace d ↦ lpSymbol χ ϱ ((n : ℤ) - 1) ξ) = 0 := by
      ext ξ; exact lpSymbol_of_lt_neg_one χ ϱ hlt ξ
    rw [hz]
    exact contDiff_zero_fun
  · have hneg1 : (fun ξ : CoordinateSpace d ↦ lpSymbol χ ϱ ((n : ℤ) - 1) ξ) = χ := by
      ext ξ; rw [heq, lpSymbol_neg_one]
    rw [hneg1]
    exact hLP.1
  · have hnn : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
    have hpos : (fun ξ : CoordinateSpace d ↦ lpSymbol χ ϱ ((n : ℤ) - 1) ξ) =
        fun ξ ↦ ϱ (((2 : ℝ) ^ (-((n : ℤ) - 1))) • ξ) := by
      ext ξ; exact lpSymbol_of_nonneg χ ϱ hnn ξ
    rw [hpos]
    exact hLP.2.1.comp (contDiff_const_smul _)

private theorem lpPartialSymbol_eq_one_of_norm_le (hLP : IsLPPartition d χ ϱ) {N : ℕ}
    (hN : 1 ≤ N) {ξ : CoordinateSpace d} (hξ : ‖ξ‖ ≤ (3 / 4 : ℝ) * 2 ^ (N - 1)) :
    lpPartialSymbol χ ϱ N ξ = 1 := by
  have hs := (hasSum_lpSymbol_shifted hLP.toIsDyadicLPPartition ξ).tsum_eq
  have hzero : ∀ n ∉ Finset.range N, lpSymbol χ ϱ ((n : ℤ) - 1) ξ = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hnn : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
    have h2 : (2 : ℝ) ^ (N - 1 : ℕ) ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    exact lpSymbol_nonneg_eq_zero_of_norm_le hLP hnn (hξ.trans (by gcongr))
  rw [tsum_eq_sum hzero] at hs
  exact hs

private theorem card_le_two_of_mem_tsupport (hLP : IsLPPartition d χ ϱ)
    (ξ : CoordinateSpace d) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ξ ∈ tsupport (fun y ↦ ϱ (((2 : ℝ) ^ (-(n : ℤ))) • y))) :
    S.card ≤ 2 := by
  by_cases hne : S.Nonempty
  · let n₀ : ℕ := S.min' hne
    have hn₀ : n₀ ∈ S := S.min'_mem hne
    have hn₀_mem : ξ ∈ tsupport (fun y ↦ ϱ (((2 : ℝ) ^ (-(n₀ : ℤ))) • y)) := hS n₀ hn₀
    have hsub : S ⊆ Finset.Ico n₀ (n₀ + 2) := by
      intro n hn
      have hge : n₀ ≤ n := S.min'_le n hn
      have hmem := hS n hn
      have h_upper : ∀ k : ℕ, ξ ∈ tsupport (fun y ↦ ϱ (((2 : ℝ) ^ (-(k : ℤ))) • y)) →
          (3 / 4 : ℝ) * 2 ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (8 / 3 : ℝ) * 2 ^ k := by
        intro k hk
        let e : CoordinateSpace d → CoordinateSpace d := fun y ↦ ((2 : ℝ) ^ (-(k : ℤ))) • y
        have he_cont : Continuous e := continuous_const_smul _
        have hts : tsupport (ϱ ∘ e) ⊆ e ⁻¹' tsupport ϱ :=
          closure_minimal (fun y hy ↦ subset_tsupport ϱ hy)
            ((isClosed_tsupport ϱ).preimage he_cont)
        have hpair := hLP.2.2.2.2.2.2.2.1 (hts hk)
        change 3 / 4 < ‖((2 : ℝ) ^ (-(k : ℤ))) • ξ‖ ∧
          ‖((2 : ℝ) ^ (-(k : ℤ))) • ξ‖ < 8 / 3 at hpair
        rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast,
          lt_inv_mul_iff₀ (pow_pos two_pos k), inv_mul_lt_iff₀ (pow_pos two_pos k)] at hpair
        exact ⟨by linarith [hpair.1], by linarith [hpair.2]⟩
      have h0 := (h_upper n₀ hn₀_mem).2
      have h1 := (h_upper n hmem).1
      have hlt : n < n₀ + 2 := by
        by_contra! hge2
        have h2 : (2 : ℝ) ^ (n₀ + 2) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hge2
        rw [pow_add] at h2
        have hp : (0 : ℝ) < 2 ^ n₀ := pow_pos two_pos n₀
        nlinarith
      exact Finset.mem_Ico.2 ⟨hge, hlt⟩
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Ico])
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le 2

private theorem exists_norm_iteratedFDeriv_lpPartialSymbol_le (hLP : IsLPPartition d χ ϱ)
    (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (ξ : CoordinateSpace d),
      ‖iteratedFDeriv ℝ m (lpPartialSymbol χ ϱ N) ξ‖ ≤ B := by
  have hcpt_chi : IsCompact (tsupport χ) :=
    (isCompact_closedBall (0 : CoordinateSpace d) (4 / 3)).of_isClosed_subset
      (isClosed_tsupport χ) (hLP.2.2.2.2.2.2.1.trans ball_subset_closedBall)
  have hcpt_rho : IsCompact (tsupport ϱ) :=
    (isCompact_closedBall (0 : CoordinateSpace d) (8 / 3)).of_isClosed_subset
      (isClosed_tsupport ϱ) (hLP.2.2.2.2.2.2.2.1.trans fun _ h ↦ mem_closedBall_zero_iff.2 h.2.le)
  have hcont_chi : Continuous fun x ↦ ‖iteratedFDeriv ℝ m χ x‖ :=
    (hLP.1.continuous_iteratedFDeriv (mod_cast le_top)).norm
  have hcont_rho : Continuous fun x ↦ ‖iteratedFDeriv ℝ m ϱ x‖ :=
    (hLP.2.1.continuous_iteratedFDeriv (mod_cast le_top)).norm
  obtain ⟨Bχ, hBχ⟩ := hcpt_chi.exists_bound_of_continuousOn hcont_chi.continuousOn
  obtain ⟨Bϱ, hBϱ⟩ := hcpt_rho.exists_bound_of_continuousOn hcont_rho.continuousOn
  have hchi_le : ∀ x : CoordinateSpace d, ‖iteratedFDeriv ℝ m χ x‖ ≤ max Bχ 0 := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact (by simpa using hBχ x hx : ‖iteratedFDeriv ℝ m χ x‖ ≤ Bχ).trans (le_max_left Bχ 0)
    · have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      rw [(h0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right Bχ 0
  have hrho_le : ∀ x : CoordinateSpace d, ‖iteratedFDeriv ℝ m ϱ x‖ ≤ max Bϱ 0 := by
    intro x
    by_cases hx : x ∈ tsupport ϱ
    · exact (by simpa using hBϱ x hx : ‖iteratedFDeriv ℝ m ϱ x‖ ≤ Bϱ).trans (le_max_left Bϱ 0)
    · have h0 : ϱ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      rw [(h0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right Bϱ 0
  refine ⟨max Bχ 0 + 2 * max Bϱ 0, by positivity, fun N ξ ↦ ?_⟩
  cases N with
  | zero =>
    have hz : lpPartialSymbol χ ϱ 0 = 0 := funext fun _ ↦ by simp [lpPartialSymbol]
    rw [hz, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity
  | succ K =>
    have hsplit : lpPartialSymbol χ ϱ (K + 1) =
        χ + fun y ↦ ∑ j ∈ Finset.range K, ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y) := by
      ext y
      rw [lpPartialSymbol, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_sub, lpSymbol_neg_one, Pi.add_apply,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hterm : ∀ j : ℕ, lpSymbol χ ϱ (j : ℤ) y = ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y) :=
        fun j ↦ lpSymbol_of_nonneg χ ϱ (Nat.cast_nonneg j) y
      simp_rw [hterm]
      ring
    have hm_le : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hterm_cd : ∀ j ∈ Finset.range K,
        ContDiff ℝ m (fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y)) :=
      fun j _ ↦ (hLP.2.1.comp (contDiff_const_smul _)).of_le hm_le
    have hsum_cd : ContDiff ℝ m (fun y ↦ ∑ j ∈ Finset.range K, ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y)) :=
      ContDiff.sum hterm_cd
    rw [hsplit, iteratedFDeriv_add (hLP.1.of_le hm_le) hsum_cd, Pi.add_apply,
      iteratedFDeriv_sum hterm_cd]
    refine (norm_add_le _ _).trans (add_le_add (hchi_le ξ) ?_)
    classical
    let S : Finset ℕ := (Finset.range K).filter fun j : ℕ ↦
      ξ ∈ tsupport (fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y))
    have hsum_eq :
        (∑ j ∈ Finset.range K, iteratedFDeriv ℝ m (fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y)) ξ) =
          ∑ j ∈ S, iteratedFDeriv ℝ m (fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y)) ξ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjS ↦ ?_).symm
      have hj_not : ξ ∉ tsupport (fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y)) := by
        simpa [S, hj] using hjS
      have h0 := notMem_tsupport_iff_eventuallyEq.1 hj_not
      rw [(h0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
    rw [Finset.sum_apply, hsum_eq]
    have hterm_norm : ∀ j : ℕ,
        ‖iteratedFDeriv ℝ m (fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y)) ξ‖ ≤ max Bϱ 0 := by
      intro j
      let g : CoordinateSpace d ≃L[ℝ] CoordinateSpace d :=
        .smulLeft (Units.mk0 ((2 : ℝ) ^ (-(j : ℤ))) (zpow_ne_zero _ two_ne_zero))
      have hcomp : ϱ ∘ g = fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y) := by
        ext y; simp [g]
      have hg_norm : ‖(g : CoordinateSpace d →L[ℝ] CoordinateSpace d)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
          have hgy : (g : CoordinateSpace d →L[ℝ] CoordinateSpace d) y =
              ((2 : ℝ) ^ (-(j : ℤ))) • y := by
            simp [g]
          rw [hgy, norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), one_mul]
          have hle1 : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
            rw [zpow_neg, zpow_natCast]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
          exact mul_le_of_le_one_left (norm_nonneg y) hle1
      rw [← hcomp]
      refine (g.norm_iteratedFDeriv_comp_right_le ϱ ξ m).trans ?_
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hg_norm) (hrho_le _) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    calc ‖∑ j ∈ S, iteratedFDeriv ℝ m (fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y)) ξ‖
        ≤ ∑ j ∈ S, ‖iteratedFDeriv ℝ m (fun y ↦ ϱ (((2 : ℝ) ^ (-(j : ℤ))) • y)) ξ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ S, max Bϱ 0 := Finset.sum_le_sum fun j _ ↦ hterm_norm j
      _ = (S.card : ℝ) * max Bϱ 0 := by simp
      _ ≤ 2 * max Bϱ 0 := by
          gcongr
          exact_mod_cast card_le_two_of_mem_tsupport hLP ξ S fun n hn ↦ (Finset.mem_filter.1 hn).2

private theorem hasTemperateGrowth_lpPartialSymbol (hLP : IsLPPartition d χ ϱ) (N : ℕ) :
    (fun ξ ↦ (lpPartialSymbol χ ϱ N ξ : ℂ)).HasTemperateGrowth := by
  have hsub : (fun ξ : CoordinateSpace d ↦ (lpPartialSymbol χ ϱ N ξ : ℂ)) =
      fun ξ ↦ ∑ n ∈ Finset.range N, (lpSymbol χ ϱ ((n : ℤ) - 1) ξ : ℂ) := by
    ext ξ; simp [lpPartialSymbol]
  rw [hsub]
  exact Function.HasTemperateGrowth.sum fun n _ ↦
    (hasCompactSupport_lpSymbol hLP ((n : ℤ) - 1)).hasTemperateGrowth
      (contDiff_lpSymbol hLP ((n : ℤ) - 1))

private theorem tendsto_smulLeftCLM_lpPartialSymbol (hLP : IsLPPartition d χ ϱ)
    (q : 𝓢(CoordinateSpace d, ℂ)) :
    Tendsto
      (fun N : ℕ ↦ SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (lpPartialSymbol χ ϱ N ξ : ℂ)) q)
      atTop (𝓝 q) := by
  rw [(schwartz_withSeminorms ℝ (CoordinateSpace d) ℂ).tendsto_nhds]
  rintro ⟨k, m⟩ ε hε
  choose B hB0 hB using fun i : ℕ ↦ exists_norm_iteratedFDeriv_lpPartialSymbol_le hLP i
  let K : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (1 + B i) *
    SchwartzMap.seminorm ℝ (k + 1) (m - i) q
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (by linarith [hB0 i])) (apply_nonneg _ _)
  obtain ⟨N₀, hN₀⟩ :=
    pow_unbounded_of_one_lt ((4 / 3 : ℝ) * (K / (ε / 2)) + 1) (one_lt_two (α := ℝ))
  filter_upwards [eventually_ge_atTop (N₀ + 1)] with N hN
  have hN1 : 1 ≤ N := by omega
  have hr_pos : 0 < (3 / 4 : ℝ) * 2 ^ (N - 1) := by positivity
  rw [schwartzSeminormFamily_apply, ← map_neg_eq_map, neg_sub]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine SchwartzMap.seminorm_le_bound ℝ k m _ (half_pos hε).le fun ξ ↦ ?_
  have hcoe : (⇑(q - SchwartzMap.smulLeftCLM ℂ (fun y ↦ (lpPartialSymbol χ ϱ N y : ℂ)) q)) =
      fun y ↦ (1 - (lpPartialSymbol χ ϱ N y : ℂ)) * q y := by
    ext y
    rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lpPartialSymbol hLP N)]
    simp [sub_mul]
  rw [hcoe]
  rcases lt_or_ge ‖ξ‖ ((3 / 4 : ℝ) * 2 ^ (N - 1)) with hξ | hξ
  · have hzero : (fun y ↦ (1 - (lpPartialSymbol χ ϱ N y : ℂ)) * q y) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ)] with y hy
      rw [mem_ball_zero_iff] at hy
      simp [lpPartialSymbol_eq_one_of_norm_le hLP hN1 hy.le]
    rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
      mul_zero]
    exact (half_pos hε).le
  · have hdiff1 : ContDiff ℝ ∞ (fun y : CoordinateSpace d ↦ 1 - (lpPartialSymbol χ ϱ N y : ℂ)) :=
      contDiff_const.sub (Complex.ofRealCLM.contDiff.comp (contDiff_lpPartialSymbol hLP N))
    have hnorm_smul := norm_iteratedFDeriv_smul_le (𝕜' := ℂ) hdiff1 (q.smooth ⊤) ξ
      (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
    have hder_bd : ∀ i : ℕ, ‖iteratedFDeriv ℝ i
        (fun y : CoordinateSpace d ↦ 1 - (lpPartialSymbol χ ϱ N y : ℂ)) ξ‖ ≤ 1 + B i := by
      intro i
      have hre : (fun y : CoordinateSpace d ↦ 1 - (lpPartialSymbol χ ϱ N y : ℂ)) =
          Complex.ofRealCLM ∘ (1 - lpPartialSymbol χ ϱ N) := by
        ext y; simp [Function.comp_apply]
      rw [hre]
      have hcd : ContDiff ℝ (∞ : ℕ∞ω) (1 - lpPartialSymbol χ ϱ N) :=
        contDiff_const.sub (contDiff_lpPartialSymbol hLP N)
      have hcomp := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (n := i) (x := ξ)
        hcd.contDiffAt (mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
      have hclm : ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
      refine hcomp.trans ?_
      refine (mul_le_mul_of_nonneg_right hclm (norm_nonneg _)).trans ?_
      rw [one_mul]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [norm_iteratedFDeriv_zero]
        refine (norm_sub_le _ _).trans (add_le_add (by simp) ?_)
        simpa [norm_iteratedFDeriv_zero] using hB 0 N ξ
      · have hi_le : (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) := mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
        have hsub_eq : (1 - lpPartialSymbol χ ϱ N) =
            (fun _ ↦ (1 : ℝ)) + (-lpPartialSymbol χ ϱ N) := funext fun y ↦ sub_eq_add_neg _ _
        have hneg : ContDiff ℝ i (-lpPartialSymbol χ ϱ N) :=
          ((contDiff_lpPartialSymbol hLP N).of_le hi_le).neg
        rw [hsub_eq, iteratedFDeriv_add contDiff_const hneg, Pi.add_apply,
          iteratedFDeriv_const_of_ne hi, Pi.zero_apply, zero_add, iteratedFDeriv_neg_apply,
          norm_neg]
        exact (hB i N ξ).trans (le_add_of_nonneg_left zero_le_one)
    calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ m
          (fun y ↦ (1 - (lpPartialSymbol χ ϱ N y : ℂ)) * q y) ξ‖
        ≤ ‖ξ‖ ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i
              (fun y : CoordinateSpace d ↦ 1 - (lpPartialSymbol χ ϱ N y : ℂ)) ξ‖ *
            ‖iteratedFDeriv ℝ (m - i) q ξ‖ := by
          gcongr
          simpa [smul_eq_mul] using hnorm_smul
      _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i
              (fun y : CoordinateSpace d ↦ 1 - (lpPartialSymbol χ ϱ N y : ℂ)) ξ‖ *
            (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (m - i) q ξ‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (1 + B i) *
            (SchwartzMap.seminorm ℝ (k + 1) (m - i) q / ((3 / 4 : ℝ) * 2 ^ (N - 1))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hq_le : ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (m - i) q ξ‖ ≤
              SchwartzMap.seminorm ℝ (k + 1) (m - i) q / ((3 / 4 : ℝ) * 2 ^ (N - 1)) := by
            rw [le_div_iff₀ hr_pos]
            calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (m - i) q ξ‖ * ((3 / 4 : ℝ) * 2 ^ (N - 1))
                ≤ ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (m - i) q ξ‖ * ‖ξ‖ := by gcongr
              _ = ‖ξ‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (m - i) q ξ‖ := by ring
              _ ≤ SchwartzMap.seminorm ℝ (k + 1) (m - i) q :=
                  SchwartzMap.le_seminorm ℝ (k + 1) (m - i) q ξ
          have h1B : 0 ≤ 1 + B i := by linarith [hB0 i]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hder_bd i) (Nat.cast_nonneg _)) hq_le
            (by positivity) (by positivity)
      _ = K / ((3 / 4 : ℝ) * 2 ^ (N - 1)) := by
          simp_rw [K, Finset.sum_div, mul_div_assoc]
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hr_pos]
          have h2 : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ (N - 1) :=
            pow_le_pow_right₀ one_le_two (by omega)
          have hKε : (4 / 3 : ℝ) * (K / (ε / 2)) < (2 : ℝ) ^ (N - 1) := by linarith
          have hKε' : K < (ε / 2) * ((3 / 4 : ℝ) * (2 : ℝ) ^ (N - 1)) := by
            have hmul := mul_lt_mul_of_pos_left hKε
              (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (half_pos hε))
            have he2 : ε / 2 ≠ 0 := (half_pos hε).ne'
            have hsimp : (3 / 4 : ℝ) * (ε / 2) * ((4 / 3 : ℝ) * (K / (ε / 2))) = K := by
              field_simp
            linarith
          exact hKε'.le

/-- **Littlewood–Paley reconstruction**: for any `IsLPPartition d χ ϱ` and every tempered
distribution `u`, the partial sums `∑_{n < N} Δ_{n - 1} u` converge to `u` in
`𝓢'(CoordinateSpace d, ℂ)`. -/
theorem tendsto_sum_lpBlock (hLP : IsLPPartition d χ ϱ) (u : 𝓢'(CoordinateSpace d, ℂ)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, lpBlock χ ϱ ((n : ℤ) - 1) u) atTop (𝓝 u) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  have hlim : Tendsto
      (fun N : ℕ ↦ u (𝓕 (SchwartzMap.smulLeftCLM ℂ
        (fun ξ ↦ (lpPartialSymbol χ ϱ N ξ : ℂ)) (𝓕⁻ f))))
      atTop (𝓝 (u (𝓕 (𝓕⁻ f)))) :=
    ((map_continuous u).tendsto _).comp
      (((fourierCLM ℂ 𝓢(CoordinateSpace d, ℂ)).continuous.tendsto _).comp
        (tendsto_smulLeftCLM_lpPartialSymbol hLP (𝓕⁻ f)))
  rw [FourierTransform.fourier_fourierInv_eq] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [_root_.sum_apply]
  have hf_eq :
      u (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (lpPartialSymbol χ ϱ N ξ : ℂ)) (𝓕⁻ f))) =
        ∑ n ∈ Finset.range N, lpBlock χ ϱ ((n : ℤ) - 1) u f := by
    have hsmul_sum :
        SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (lpPartialSymbol χ ϱ N ξ : ℂ)) (𝓕⁻ f) =
          ∑ n ∈ Finset.range N, SchwartzMap.smulLeftCLM ℂ
            (fun ξ ↦ (lpSymbol χ ϱ ((n : ℤ) - 1) ξ : ℂ)) (𝓕⁻ f) := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lpPartialSymbol hLP N),
        _root_.sum_apply]
      simp only [lpPartialSymbol, Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [SchwartzMap.smulLeftCLM_apply_apply
        ((hasCompactSupport_lpSymbol hLP ((n : ℤ) - 1)).hasTemperateGrowth
          (contDiff_lpSymbol hLP ((n : ℤ) - 1)))]
    rw [hsmul_sum, FourierTransform.fourier_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [lpBlock_apply, TemperedDistribution.fourierMultiplierCLM_apply_apply]
  exact hf_eq

/-- A tempered distribution is uniquely determined by its Littlewood–Paley blocks. -/
theorem eq_of_forall_lpBlock_eq (hLP : IsLPPartition d χ ϱ)
    {u v : 𝓢'(CoordinateSpace d, ℂ)}
    (h : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = lpBlock χ ϱ ((n : ℤ) - 1) v) : u = v :=
  tendsto_nhds_unique (tendsto_sum_lpBlock hLP u) <| by
    simpa only [h] using tendsto_sum_lpBlock hLP v

end Reconstruction

end Papers.arxiv_2409_10817
