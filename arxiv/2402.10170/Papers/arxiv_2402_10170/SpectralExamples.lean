module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Aponte, Lourival Lima, José Sanabria,
   "The property $(E_A)$ and local spectral theory", arXiv:2402.10170 (v1),
   https://arxiv.org/abs/2402.10170v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10170.CesaroSpectrum
public import Papers.arxiv_2402_10170.PropertyEA
public import Papers.arxiv_2402_10170.ShiftExamples

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Concrete Operator Examples, Duality Asymmetry, and Errata Witnesses for Property $(E_A)$

This module connects the concrete operator models (`tailProj`, `0`, `1`, `cesaroOp`, `leftShift`,
`rightShift`, `dualOp leftShift`, `dualOp rightShift`, $I \oplus S$ with `weightedRightShift`,
`shiftDirectSum`, algebraic / finite-rank-power operators, and `harmonicLeftShift`) directly to the
predicates `HasPropertyEA`, `HasPropertyGEA`, `HasPropertyBZ`, and `HasSVEP` in Lean with standard
axioms for `arXiv:2402.10170v1`, and provides compiling counterexamples and joint non-vacuity
witnesses for Section 4.

## Main declarations

- `hasPropertyEA_tailProj`, `deltaUF_tailProj_eq_capDeltaUF_tailProj`,
  `deltaUBF_zero_eq_capDeltaUBF_zero`, `hasPropertyGEA_zero`, `hasPropertyEA_zero`,
  `hasPropertyBZ_one`, `hasPropertyEA_one`
- `hasSVEP_cesaroOp`, `hasPropertyBZ_cesaroOp`, `hasPropertyEA_cesaroOp`
- `not_hasPropertyEA_leftShift`, `not_hasPropertyBZ_leftShift`, `not_hasSVEPAt_leftShift_zero`,
  `hasSVEP_rightShift`, `hasPropertyBZ_rightShift`, `hasPropertyEA_rightShift`,
  `hasPropertyEA_dualOp_leftShift`, `not_hasPropertyEA_dualOp_rightShift`
- `hasPropertyEA_one_prodMap_of_injective_quasinilpotent`,
  `hasPropertyEA_one_prodMap_weightedRightShift`, `hasPropertyEA_shiftDirectSum`,
  `not_hasPropertyBZ_shiftDirectSum`, `not_hasSVEPAt_shiftDirectSum_zero`
- `hasPropertyEA_and_dualOp_of_isAlgebraic`, `hasPropertyEA_and_dualOp_of_hasFiniteRange_pow`,
  `hasPropertyBZ_harmonicLeftShift`, `hasPropertyEA_harmonicLeftShift`
- `counterexample_connected_sigmaDiffUF_leftShift`, `counterexample_bFredholm_union_zero_l2`,
  `counterexample_bFredholm_union_one_prodMap`,
  `isConnected_upperSemiFredholmResolvent_harmonicLeftShift`,
  `nonempty_isolatedPoints_and_finite_nullity_harmonicLeftShift`

## Source correspondence

- `main.tex`, Section 3: Example 3.1 (lines 324--331), Example 3.2
  (lines 333--336), Example 3.4 (`\label{ejem11}`, lines 349--370), Example 3.6 (`\label{e3.5}`,
  lines 384--388), Example 3.10 (`\label{exam2}`, lines 428--430), and Example 3.11 (lines
  432--434).
- `main.tex`, Section 4: Theorem 4.1 & Corollary 4.2 (lines
  444--455), Example 4.3 (lines 460--463), Example 4.6 (lines 494--496), Theorem 4.7 &
  Corollary 4.8 (lines 504--513), and Example 4.11 (line 530).

## Formalization Notes

1. `counterexample_connected_sigmaDiffUF_leftShift` witnesses on `leftShift` that the literal set
   $\mathfrak{S}(L) \setminus \mathfrak{S}_{uf}(L) = \mathbb{D}(0, 1)$ from line 316 is connected
   while $L$ fails both $(bz)$ and $(E_A)$, confirming Theorem 4.1 requires the upper semi-Fredholm
   resolvent $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ (witnessed on a non-scalar infinite-
   dimensional operator by `isConnected_upperSemiFredholmResolvent_harmonicLeftShift`).
2. `counterexample_bFredholm_union_zero_l2` and `counterexample_bFredholm_union_one_prodMap`
   witness on $T = 0$ and on the non-zero, non-nilpotent operator $T = I \oplus W$ on
   $\ell^2(\mathbb{N}) \oplus \ell^2(\mathbb{N})$ that property $(E_A)$ and
   $\mathrm{Acc}(\mathfrak{S}_a(T)) \subseteq \mathfrak{S}_{uf}(T)$ hold while
   $\mathfrak{S}_{uf}(T) \neq \mathfrak{S}_{ubf}(T) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(T))$ due to
   isolated infinite-nullity points; `nonempty_isolatedPoints_and_finite_nullity_harmonicLeftShift`
   witnesses joint satisfiability of the repaired Theorem 4.7 hypotheses with a nonempty isolated
   upper semi-Fredholm spectrum.
-/

public section
noncomputable section

open Filter Function Module Set Submodule Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_10170

private abbrev H2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma derivedSet_eq_empty_of_finite {S : Set ℂ} (hS : S.Finite) : derivedSet S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro μ₀ hacc
  have hcl : IsClosed (S \ {μ₀}) := hS.sdiff.isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl μ₀ (by simp)
  obtain ⟨μ, hμS, hpos, hlt⟩ := exists_mem_of_mem_derivedSet hacc hε
  exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    ⟨hμS, sub_ne_zero.mp (norm_pos_iff.mp hpos)⟩

/-! ### 1. Tail Projection, Zero, Identity, and Cesàro Operator -/

section BasicAndCesaroExamples

/-- The coordinate tail projection $T(x_0, x_1, x_2, \dots) = (0, x_1, x_2, \dots)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$ satisfies property $(E_A)$. -/
theorem hasPropertyEA_tailProj : HasPropertyEA tailProj :=
  (hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum tailProj).mpr
    (upperSemiFredholmSpectrum_tailProj.trans upperSemiWeylSpectrum_tailProj.symm)

/-- For `tailProj`, $\delta_{uf}(T) = \Delta_{uf}(T)$. -/
theorem deltaUF_tailProj_eq_capDeltaUF_tailProj :
    deltaUF tailProj = capDeltaUF tailProj :=
  (hasPropertyEA_iff tailProj).mp hasPropertyEA_tailProj

/-- For the zero operator on any complex normed space $X$,
$\delta_{ubf}(0) = \Delta_{ubf}(0)$. -/
theorem deltaUBF_zero_eq_capDeltaUBF_zero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    deltaUBF (0 : X →L[ℂ] X) = capDeltaUBF (0 : X →L[ℂ] X) := by
  rw [deltaUBF_def, capDeltaUBF_def, upperSemiBFredholmSpectrum_zero, upperSemiBWeylSpectrum_zero]

/-- The zero operator on any complex normed space $X$ satisfies property $(gE_A)$. -/
theorem hasPropertyGEA_zero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    HasPropertyGEA (0 : X →L[ℂ] X) :=
  (hasPropertyGEA_iff _).mpr (deltaUBF_zero_eq_capDeltaUBF_zero X)

/-- The zero operator on any complex Banach space $X$ satisfies property $(E_A)$. -/
theorem hasPropertyEA_zero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] : HasPropertyEA (0 : X →L[ℂ] X) :=
  (hasPropertyEA_iff_hasPropertyGEA _).mpr (hasPropertyGEA_zero X)

/-- The identity operator on any complex Banach space $X$ satisfies property $(bz)$. -/
theorem hasPropertyBZ_one (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] : HasPropertyBZ (1 : X →L[ℂ] X) := by
  refine (hasPropertyBZ_iff_interior_deltaUF_eq_empty (1 : X →L[ℂ] X)).mpr ?_
  have hsub_ap : (1 : X →L[ℂ] X).approximatePointSpectrum ⊆ ({1} : Set ℂ) := by
    intro μ hμ
    rw [Set.mem_singleton_iff]
    by_contra hne
    refine ((notMem_approximatePointSpectrum_iff_smul_one_sub (1 : X →L[ℂ] X) μ).mpr
      ⟨‖μ - 1‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne), fun x ↦ ?_⟩) hμ
    rw [sub_apply, smul_apply, one_apply_eq_self,
      show μ • x - x = (μ - 1) • x by rw [sub_smul, one_smul], norm_smul]
  have hsub_delta : deltaUF (1 : X →L[ℂ] X) ⊆ ({1} : Set ℂ) :=
    (deltaUF_def (1 : X →L[ℂ] X) ▸ sdiff_subset).trans hsub_ap
  exact Set.eq_empty_of_subset (interior_mono hsub_delta) (interior_singleton (1 : ℂ))

/-- The identity operator on any complex Banach space $X$ satisfies property $(E_A)$. -/
theorem hasPropertyEA_one (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] : HasPropertyEA (1 : X →L[ℂ] X) :=
  (hasPropertyBZ_one X).hasPropertyEA

/-- For $1 < p < \infty$, the discrete Cesàro operator $C_p$ on $\ell^p(\mathbb{N}, \mathbb{C})$
has the single-valued extension property everywhere. -/
theorem hasSVEP_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    HasSVEP (cesaroOp p hp hpt) :=
  hasSVEP_of_approximatePointSpectrum_eq_frontier_spectrum <|
    (approximatePointSpectrum_cesaroOp hp hpt).trans
      (congrArg frontier (spectrum_cesaroOp hp hpt).symm)

/-- For $1 < p < \infty$, the discrete Cesàro operator $C_p$ on $\ell^p(\mathbb{N}, \mathbb{C})$
satisfies property $(bz)$. -/
theorem hasPropertyBZ_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    HasPropertyBZ (cesaroOp p hp hpt) :=
  hasPropertyBZ_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum <|
    (approximatePointSpectrum_cesaroOp hp hpt).trans
      (upperSemiFredholmSpectrum_cesaroOp hp hpt).symm

/-- For $1 < p < \infty$, the discrete Cesàro operator $C_p$ on $\ell^p(\mathbb{N}, \mathbb{C})$
satisfies property $(E_A)$. -/
theorem hasPropertyEA_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    HasPropertyEA (cesaroOp p hp hpt) :=
  (hasPropertyBZ_cesaroOp hp hpt).hasPropertyEA

end BasicAndCesaroExamples

/-! ### 2. Unilateral Shifts, Banach Dual Asymmetry, Direct Sums, and Algebraic Operators -/

section ShiftAndAlgebraicExamples

private lemma hasPropertyEA_iff_of_intertwine {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : Y →L[ℂ] Y} {B : X →L[ℂ] X} (e : X ≃L[ℂ] Y)
    (hconj : A.comp (e : X →L[ℂ] Y) = (e : X →L[ℂ] Y).comp B) :
    HasPropertyEA A ↔ HasPropertyEA B := by
  have hA_shift (μ : ℂ) : A - μ • (1 : Y →L[ℂ] Y) =
      ((e : X →L[ℂ] Y).comp (B - μ • (1 : X →L[ℂ] X))).comp (e.symm : Y →L[ℂ] X) := by
    ext y
    have hy : A (e (e.symm y)) = e (B (e.symm y)) := DFunLike.congr_fun hconj (e.symm y)
    rw [e.apply_symm_apply] at hy
    change A y - μ • y = e (B (e.symm y) - μ • e.symm y)
    rw [map_sub, map_smul, ← hy, e.apply_symm_apply]
  have hB_shift (μ : ℂ) : B - μ • (1 : X →L[ℂ] X) =
      ((e.symm : Y →L[ℂ] X).comp (A - μ • (1 : Y →L[ℂ] Y))).comp (e : X →L[ℂ] Y) := by
    ext x
    have hx : A (e x) = e (B x) := DFunLike.congr_fun hconj x
    change B x - μ • x = e.symm (A (e x) - μ • e x)
    rw [map_sub, map_smul, hx, e.symm_apply_apply, e.symm_apply_apply]
  have huf : A.upperSemiFredholmSpectrum ℂ = B.upperSemiFredholmSpectrum ℂ := by
    ext μ
    simp only [ContinuousLinearMap.mem_upperSemiFredholmSpectrum_iff]
    refine not_congr ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
    · rw [hB_shift μ]; exact (hA.equiv_comp e.symm).comp_equiv e
    · rw [hA_shift μ]; exact (hB.equiv_comp e).comp_equiv e.symm
  have huw : A.upperSemiWeylSpectrum ℂ = B.upperSemiWeylSpectrum ℂ := by
    ext μ
    simp only [ContinuousLinearMap.mem_upperSemiWeylSpectrum_iff]
    refine not_congr ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
    · rw [hB_shift μ]; exact (hA.equiv_comp e.symm).comp_equiv e
    · rw [hA_shift μ]; exact (hB.equiv_comp e).comp_equiv e.symm
  rw [hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum,
    hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum, huf, huw]

/-- The unilateral left shift on $\ell^2(\mathbb{N}, \mathbb{C})$ does not satisfy property
$(E_A)$. -/
theorem not_hasPropertyEA_leftShift : ¬ HasPropertyEA leftShift := by
  rw [hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum,
    upperSemiFredholmSpectrum_leftShift, upperSemiWeylSpectrum_leftShift]
  intro heq
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  rw [← heq] at h0
  simp at h0

/-- The unilateral left shift on $\ell^2(\mathbb{N}, \mathbb{C})$ does not satisfy property
$(bz)$. -/
theorem not_hasPropertyBZ_leftShift : ¬ HasPropertyBZ leftShift :=
  not_hasPropertyBZ_of_not_hasPropertyEA not_hasPropertyEA_leftShift

/-- The unilateral left shift on $\ell^2(\mathbb{N}, \mathbb{C})$ fails SVEP at $0$. -/
theorem not_hasSVEPAt_leftShift_zero : ¬ HasSVEPAt leftShift 0 := by
  intro hsvep
  have hnotUF : (0 : ℂ) ∉ leftShift.upperSemiFredholmSpectrum ℂ := by
    rw [upperSemiFredholmSpectrum_leftShift]; simp
  have hUF : ((0 : ℂ) • (1 : H2 →L[ℂ] H2) - leftShift).IsUpperSemiFredholm := by
    rwa [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hnotUF
  have hasc := (hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm hUF).mp hsvep
  have hUB : (0 : ℂ) ∈ upperSemiBrowderSpectrum leftShift := by
    rw [upperSemiBrowderSpectrum_leftShift]; simp
  exact (mem_upperSemiBrowderSpectrum_iff.mp hUB) ⟨hUF, hasc⟩

/-- The unilateral right shift on $\ell^2(\mathbb{N}, \mathbb{C})$ has SVEP everywhere. -/
theorem hasSVEP_rightShift : HasSVEP rightShift := by
  refine hasSVEP_of_approximatePointSpectrum_eq_frontier_spectrum ?_
  rw [approximatePointSpectrum_rightShift, spectrum_rightShift,
    frontier_closedBall (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- The unilateral right shift on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies property $(bz)$. -/
theorem hasPropertyBZ_rightShift : HasPropertyBZ rightShift :=
  hasPropertyBZ_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum
    (approximatePointSpectrum_rightShift.trans upperSemiFredholmSpectrum_rightShift.symm)

/-- The unilateral right shift on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies property $(E_A)$. -/
theorem hasPropertyEA_rightShift : HasPropertyEA rightShift :=
  hasPropertyBZ_rightShift.hasPropertyEA

/-- Banach-dual asymmetry: although `leftShift` fails property $(E_A)$, its Banach transpose
`dualOp leftShift` on `StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` satisfies property $(E_A)$. -/
theorem hasPropertyEA_dualOp_leftShift : HasPropertyEA (dualOp leftShift) :=
  (hasPropertyEA_iff_of_intertwine l2StrongDualEquiv
    dualOp_leftShift_comp_l2StrongDualEquiv).mpr hasPropertyEA_rightShift

/-- Banach-dual asymmetry: although `rightShift` satisfies property $(E_A)$, its Banach transpose
`dualOp rightShift` on `StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` fails property $(E_A)$. -/
theorem not_hasPropertyEA_dualOp_rightShift : ¬ HasPropertyEA (dualOp rightShift) :=
  mt (hasPropertyEA_iff_of_intertwine l2StrongDualEquiv
    dualOp_rightShift_comp_l2StrongDualEquiv).mp not_hasPropertyEA_leftShift

/-- For any injective quasinilpotent operator $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$, the direct
sum $I \oplus S$ satisfies property $(E_A)$. -/
theorem hasPropertyEA_one_prodMap_of_injective_quasinilpotent
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hS_inj : Function.Injective S) (hS_spec : spectrum ℂ S = {0}) :
    HasPropertyEA ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).prodMap S) :=
  (hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum _).mpr <|
    (upperSemiFredholmSpectrum_one_prodMap_of_injective_quasinilpotent hS_inj hS_spec).trans
      (upperSemiWeylSpectrum_one_prodMap_of_injective_quasinilpotent hS_inj hS_spec).symm

/-- Concrete instantiation: $I \oplus W$ with the injective quasinilpotent weighted right shift
$W$ on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies property $(E_A)$. -/
theorem hasPropertyEA_one_prodMap_weightedRightShift :
    HasPropertyEA
      ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).prodMap weightedRightShift) :=
  hasPropertyEA_one_prodMap_of_injective_quasinilpotent
    injective_weightedRightShift spectrum_weightedRightShift

/-- The direct sum `shiftDirectSum` ($L \oplus R$) satisfies property $(E_A)$. -/
theorem hasPropertyEA_shiftDirectSum : HasPropertyEA shiftDirectSum :=
  (hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum _).mpr
    (upperSemiFredholmSpectrum_shiftDirectSum.trans upperSemiWeylSpectrum_shiftDirectSum.symm)

/-- The direct sum `shiftDirectSum` ($L \oplus R$) does not satisfy property $(bz)$ (showing
$(E_A)$ does not imply $(bz)$). -/
theorem not_hasPropertyBZ_shiftDirectSum : ¬ HasPropertyBZ shiftDirectSum := by
  rw [hasPropertyBZ_iff_upperSemiFredholmSpectrum_eq_upperSemiBrowderSpectrum]
  intro heq
  have h0 : (0 : ℂ) ∈ upperSemiBrowderSpectrum shiftDirectSum :=
    zero_mem_upperSemiBrowderSpectrum_shiftDirectSum
  rw [← heq, upperSemiFredholmSpectrum_shiftDirectSum] at h0
  simp at h0

/-- The direct sum `shiftDirectSum` ($L \oplus R$) fails SVEP at $0$. -/
theorem not_hasSVEPAt_shiftDirectSum_zero : ¬ HasSVEPAt shiftDirectSum 0 := by
  rw [shiftDirectSum_def, hasSVEPAt_prodMap_iff]
  exact fun h ↦ not_hasSVEPAt_leftShift_zero h.1

/-- Every algebraic bounded linear operator $T \in \mathcal{L}(X)$ on a complex Banach space
satisfies property $(E_A)$, as does its Banach dual $T^*$. -/
theorem hasPropertyEA_and_dualOp_of_isAlgebraic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X} (h : IsAlgebraic ℂ T) :
    HasPropertyEA T ∧ HasPropertyEA (dualOp T) :=
  hasPropertyEA_and_dualOp_of_derivedSet_spectrum_eq_empty
    (derivedSet_spectrum_eq_empty_of_isAlgebraic h)

/-- Every bounded linear operator $T \in \mathcal{L}(X)$ on a complex Banach space having a
finite-rank power $T^n$ satisfies property $(E_A)$, as does its Banach dual $T^*$. -/
theorem hasPropertyEA_and_dualOp_of_hasFiniteRange_pow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X} {n : ℕ}
    (h : ((T ^ n : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange) :
    HasPropertyEA T ∧ HasPropertyEA (dualOp T) :=
  hasPropertyEA_and_dualOp_of_isAlgebraic (isAlgebraic_of_hasFiniteRange_pow h)

/-- The weighted backward shift `harmonicLeftShift` on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies
property $(bz)$. -/
theorem hasPropertyBZ_harmonicLeftShift : HasPropertyBZ harmonicLeftShift :=
  hasPropertyBZ_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum
    (approximatePointSpectrum_harmonicLeftShift.trans
      upperSemiFredholmSpectrum_harmonicLeftShift.symm)

/-- The weighted backward shift `harmonicLeftShift` on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies
property $(E_A)$. -/
theorem hasPropertyEA_harmonicLeftShift : HasPropertyEA harmonicLeftShift :=
  hasPropertyBZ_harmonicLeftShift.hasPropertyEA

end ShiftAndAlgebraicExamples

/-! ### 3. Compiling Errata Counterexamples and Non-Vacuity Witnesses -/

section ErrataAndNonVacuity

/-- Counterexample on `leftShift`: the literal spectral difference
$\mathfrak{S}(L) \setminus \mathfrak{S}_{uf}(L) = \mathbb{D}(0, 1)$ is connected in $\mathbb{C}$,
yet `leftShift` satisfies neither property $(bz)$ nor property $(E_A)$. -/
theorem counterexample_connected_sigmaDiffUF_leftShift :
    IsConnected (sigmaDiffUpperSemiFredholm leftShift) ∧
      ¬ HasPropertyBZ leftShift ∧ ¬ HasPropertyEA leftShift :=
  ⟨sigmaDiffUpperSemiFredholm_def leftShift ▸
      isConnected_spectrum_diff_upperSemiFredholmSpectrum_leftShift,
    not_hasPropertyBZ_leftShift, not_hasPropertyEA_leftShift⟩

/-- Counterexample on $Z = 0 \in \mathcal{L}(\ell^2(\mathbb{N}, \mathbb{C}))$: $Z$ satisfies
property $(E_A)$ and $\mathrm{Acc}(\mathfrak{S}_a(Z)) \subseteq \mathfrak{S}_{uf}(Z)$, yet
$\mathfrak{S}_{uf}(Z) = \{0\} \neq \emptyset = \mathfrak{S}_{ubf}(Z) \cup
\mathrm{Acc}(\mathfrak{S}_{uf}(Z))$. -/
theorem counterexample_bFredholm_union_zero_l2 :
    let Z : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 0
    HasPropertyEA Z ∧
      derivedSet Z.approximatePointSpectrum ⊆ Z.upperSemiFredholmSpectrum ℂ ∧
      Z.upperSemiFredholmSpectrum ℂ ≠
        upperSemiBFredholmSpectrum Z ∪ derivedSet (Z.upperSemiFredholmSpectrum ℂ) := by
  intro Z
  have hap : Z.approximatePointSpectrum = {0} :=
    approximatePointSpectrum_zero_of_not_finiteDimensional not_finiteDimensional_l2_nat
  have huf : Z.upperSemiFredholmSpectrum ℂ = {0} :=
    upperSemiFredholmSpectrum_zero_of_not_finiteDimensional not_finiteDimensional_l2_nat
  have hder0 : derivedSet ({0} : Set ℂ) = ∅ :=
    derivedSet_eq_empty_of_finite (Set.finite_singleton 0)
  refine ⟨hasPropertyEA_zero _, ?_, ?_⟩
  · rw [hap, hder0]; exact Set.empty_subset _
  · rw [huf, upperSemiBFredholmSpectrum_zero, hder0, Set.empty_union]
    intro heq
    have h0 : (0 : ℂ) ∈ ({0} : Set ℂ) := Set.mem_singleton 0
    rw [heq] at h0
    exact h0

private lemma prodMap_pow_snd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (n : ℕ)
    (p : X × Y) : ((A.prodMap B ^ n) p).2 = (B ^ n) p.2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    change B ((A.prodMap B ^ k) p).2 = B ((B ^ k) p.2)
    rw [ih]

/-- Non-zero, non-nilpotent counterexample $W = I \oplus \mathrm{weightedRightShift}$ on
$\ell^2(\mathbb{N}, \mathbb{C}) \times \ell^2(\mathbb{N}, \mathbb{C})$: $W$ satisfies property
$(E_A)$, $\mathrm{Acc}(\mathfrak{S}_a(W)) \subseteq \mathfrak{S}_{uf}(W)$, and $W^n \neq 0$ for
all $n \in \mathbb{N}$, yet $\mathfrak{S}_{uf}(W) = \{0, 1\} \neq \{0\} =
\mathfrak{S}_{ubf}(W) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(W))$. -/
theorem counterexample_bFredholm_union_one_prodMap :
    let W :=
      (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).prodMap weightedRightShift
    HasPropertyEA W ∧
      derivedSet W.approximatePointSpectrum ⊆ W.upperSemiFredholmSpectrum ℂ ∧
      (∀ n : ℕ, W ^ n ≠ 0) ∧
      W.upperSemiFredholmSpectrum ℂ ≠
        upperSemiBFredholmSpectrum W ∪ derivedSet (W.upperSemiFredholmSpectrum ℂ) := by
  intro W
  have hap : W.approximatePointSpectrum = {0, 1} :=
    approximatePointSpectrum_one_prodMap_of_injective_quasinilpotent spectrum_weightedRightShift
  have huf : W.upperSemiFredholmSpectrum ℂ = {0, 1} :=
    upperSemiFredholmSpectrum_one_prodMap_of_injective_quasinilpotent
      injective_weightedRightShift spectrum_weightedRightShift
  have hubf : upperSemiBFredholmSpectrum W = {0} :=
    upperSemiBFredholmSpectrum_one_prodMap_of_injective_quasinilpotent
      injective_weightedRightShift spectrum_weightedRightShift
  have hder01 : derivedSet ({0, 1} : Set ℂ) = ∅ :=
    derivedSet_eq_empty_of_finite ((Set.finite_singleton (1 : ℂ)).insert (0 : ℂ))
  refine ⟨hasPropertyEA_one_prodMap_weightedRightShift, ?_, ?_, ?_⟩
  · rw [hap, hder01]; exact Set.empty_subset _
  · intro n hn
    apply weightedRightShift_pow_ne_zero n
    ext y k
    have hp := congrArg (fun T : (H2 × H2) →L[ℂ] (H2 × H2) ↦ (T (0, y)).2 k) hn
    simpa [W, prodMap_pow_snd] using hp
  · rw [huf, hubf, hder01, Set.union_empty]
    intro heq
    have h1 : (1 : ℂ) ∈ ({0, 1} : Set ℂ) := by simp
    rw [heq] at h1
    exact one_ne_zero h1

/-- Non-vacuity witness on `harmonicLeftShift`: the upper semi-Fredholm resolvent
$\mathbb{C} \setminus \mathfrak{S}_{uf}(P) = \mathbb{C} \setminus \{0\}$ is connected on a
non-scalar infinite-dimensional operator. -/
theorem isConnected_upperSemiFredholmResolvent_harmonicLeftShift :
    IsConnected (upperSemiFredholmResolvent harmonicLeftShift) := by
  rw [upperSemiFredholmResolvent_def, upperSemiFredholmSpectrum_harmonicLeftShift]
  exact isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)

/-- Joint non-vacuity witness on `harmonicLeftShift` for the repaired B-Fredholm spectral
decomposition: $\mathrm{iso}(\mathfrak{S}_{uf}(P)) = \{0\}$ is nonempty, $P$ satisfies property
$(E_A)$, and $\alpha(\mu I - P) < \infty$ for every $\mu \in \mathrm{iso}(\mathfrak{S}_{uf}(P))$. -/
theorem nonempty_isolatedPoints_and_finite_nullity_harmonicLeftShift :
    (isolatedPoints (harmonicLeftShift.upperSemiFredholmSpectrum ℂ)).Nonempty ∧
      HasPropertyEA harmonicLeftShift ∧
      ∀ μ ∈ isolatedPoints (harmonicLeftShift.upperSemiFredholmSpectrum ℂ),
        (μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) -
          harmonicLeftShift).nullity < ⊤ := by
  have hder0 : derivedSet ({0} : Set ℂ) = ∅ :=
    derivedSet_eq_empty_of_finite (Set.finite_singleton 0)
  have hiso : isolatedPoints (harmonicLeftShift.upperSemiFredholmSpectrum ℂ) = {0} := by
    rw [isolatedPoints_def, upperSemiFredholmSpectrum_harmonicLeftShift, hder0, sdiff_empty]
  refine ⟨hiso ▸ Set.singleton_nonempty 0, hasPropertyEA_harmonicLeftShift, fun μ hμ ↦ ?_⟩
  rw [hiso, Set.mem_singleton_iff] at hμ
  subst hμ
  rw [zero_smul, zero_sub, ContinuousLinearMap.nullity_lt_top_iff]
  let e0 : H2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have hker_le : (-harmonicLeftShift).ker ≤ Submodule.span ℂ ({e0} : Set H2) := by
    intro x hx
    rw [LinearMap.mem_ker, coe_coe, neg_apply, neg_eq_zero] at hx
    have hx_succ (n : ℕ) : x (n + 1) = 0 := by
      have hn := congrArg (fun z : H2 ↦ z n) hx
      rw [harmonicLeftShift_apply, lp.coeFn_zero, Pi.zero_apply] at hn
      have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (div_eq_zero_iff.mp hn).resolve_right hne
    have hx_eq : x = x 0 • e0 := by
      ext k
      cases k with
      | zero => simp [e0]
      | succ n => simp [e0, hx_succ n]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))
  have hfg : (Submodule.span ℂ ({e0} : Set H2)).FG := Submodule.fg_span (Set.finite_singleton e0)
  have : FiniteDimensional ℂ (Submodule.span ℂ ({e0} : Set H2)) := .of_fg hfg
  exact Submodule.finiteDimensional_of_le hker_le

end ErrataAndNonVacuity

end Papers.arxiv_2402_10170
