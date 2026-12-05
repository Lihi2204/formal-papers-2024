module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Stevenson, "Periodic Gravity-Capillary
   Roll Wave Solutions to the Inclined Viscous Shallow Water Equations in Two Dimensions",
   arXiv:2407.03478, https://arxiv.org/abs/2407.03478, DOI: https://doi.org/10.1137/24m1674406.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.SupIndep
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2407_03478.Parameters
public import Papers.arxiv_2407_03478.Spaces
public import Papers.arxiv_2407_03478.AuxiliaryOperators
public import Papers.arxiv_2407_03478.KernelBasis
public import Papers.arxiv_2407_03478.KernelAnalysis

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range Characterization, Transversality Complements, and Linear Synthesis

This module formalizes the Fourier-support characterization and closedness of the range of the
parity-restricted linearized shallow-water operator $P(\gamma, \kappa)$, the action of the
composed auxiliary range and parameter-derivative operators $S_\gamma P_{\mathrm{s}}$ and
$S_\gamma P_{\mathrm{t}}$ on $\ker P(\gamma, \kappa)$, the two-dimensional direct-sum
complementation of $\mathrm{ran}\, P(\gamma, \kappa)$ in $\mathbf{Y}_L$, the full Fredholm and
transversality synthesis on the adapted torus $L = \mathfrak{l}(\gamma, \kappa)$ for
$(\gamma, \kappa) \in \mathfrak{E}$, and the topological linear isomorphism property of
$P(\gamma, \kappa) : \bar{\mathbf{X}}_L \to \bar{\mathbf{Y}}_L$ outside
$\mathfrak{E} \cup (-\mathfrak{E})$ for `arXiv:2407.03478`, verified under standard Lean axioms.

## Main declarations

- **Range characterization and closedness**:
  `mem_range_linPParity_iff_kernelModes`, `mem_range_linPParity_iff_supp_opSParity`,
  `mem_range_linPParity_iff_projQ_opSParity`, `isClosed_range_linPParity`.
- **Parameter-derivative bases for the reduced kernel**:
  `opSParity_opPs_coeff_of_mem_ker`, `opSParity_opPt_coeff`,
  `opSParity_opPs_eq_of_mem_ker`, `opSParity_opPt_eq_of_mem_ker`,
  `opSParity_opPs_mem_ker_opQParity`, `opSParity_opPt_mem_ker_opQParity`,
  `opSParityKerBasisMap`, `bijective_opSParity_opPs_opPt`, `opSParityKerBasisEquiv`.
- **Direct-sum complements and codimension of the range**:
  `isCompl_range_linPParity_span_opPs_opPt`, `linearIndependent_opPs_opPt`,
  `iSupIndep_span_opPs_opPt`, `disjoint_span_opPs_span_opPt`,
  `finrank_quotient_range_linPParity`.
- **Synthesis of linear analysis**:
  `operator_P_I`, `opQEquivOfNotMem`, `isInvertible_opQ_of_not_mem_symmAdmissibleRegion`,
  `linPEquivOfNotMem`, `isInvertible_linP_of_not_mem_symmAdmissibleRegion`.

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- `\label{Prop on computation of the range}` and
  `\eqref{the construction of eta for the linearized problem}`:
  `mem_range_linPParity_iff_supp_opSParity`, `mem_range_linPParity_iff_kernelModes`,
  `mem_range_linPParity_iff_projQ_opSParity`, `isClosed_range_linPParity`.
- `\label{lemma on bases for the kernel of Q}` and
  `\eqref{the expressions for the partial operators on the kernel}`:
  `opSParity_opPs_coeff_of_mem_ker`, `opSParity_opPt_coeff`,
  `opSParity_opPs_eq_of_mem_ker`, `opSParity_opPt_eq_of_mem_ker`,
  `opSParity_opPs_mem_ker_opQParity`, `opSParity_opPt_mem_ker_opQParity`,
  `bijective_opSParity_opPs_opPt`.
- `\label{prop on complements of the range}` and
  `\eqref{the direct sum decomposition of the codomain}`:
  `isCompl_range_linPParity_span_opPs_opPt`, `disjoint_span_opPs_span_opPt`,
  `iSupIndep_span_opPs_opPt`, `linearIndependent_opPs_opPt`, `finrank_quotient_range_linPParity`.
- `\label{theorem on the operator P}`: `operator_P_I`.
- `\label{second thm on the operator P}`: `opQEquivOfNotMem`,
  `isInvertible_opQ_of_not_mem_symmAdmissibleRegion`, `linPEquivOfNotMem`,
  `isInvertible_linP_of_not_mem_symmAdmissibleRegion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03478

noncomputable section

open PeriodicBox

/-! ### 1. Pseudoinverse Fourier Multiplier and Computation of the Range -/

private lemma latticeFreq_ne_zero_of_mode_ne_zero {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    latticeFreq L k ≠ 0 := by
  intro h0
  apply hk
  ext j
  have h0' := Prod.mk.inj h0
  fin_cases j
  · exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp h0'.1).resolve_right (hL 0).ne')
  · exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp h0'.2).resolve_right (hL 1).ne')

private lemma biharmonic_latticeFreq_ne_zero {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (((4 * Real.pi ^ 2 * ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ 2 : ℝ) : ℂ) ≠
      0 := by
  have hξ : latticeFreq L k ≠ 0 := latticeFreq_ne_zero_of_mode_ne_zero hL hk
  have hpos : 0 < (latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2 := by
    rcases not_and_or.mp (mt (fun hp : _ ∧ _ ↦ Prod.ext hp.1 hp.2) hξ) with h1 | h2
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (latticeFreq L k).2]
    · nlinarith [sq_nonneg (latticeFreq L k).1, sq_pos_of_ne_zero h2]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private def invQSymbol (μ σ γ κ : ℝ) (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) : ℂ := by
  classical
  exact if k = 0 ∨ qSymbol μ σ γ κ (latticeFreq L k) = 0 then 0
    else
      (((4 * Real.pi ^ 2 * ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ 2 : ℝ) : ℂ) /
        qSymbol μ σ γ κ (latticeFreq L k)

private lemma invQSymbol_zero (μ σ γ κ : ℝ) (L : Fin 2 → ℝ) :
    invQSymbol μ σ γ κ L 0 = 0 := by
  classical
  simp [invQSymbol]

private lemma latticeFreq_neg (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    latticeFreq L (-k) = (-(latticeFreq L k).1, -(latticeFreq L k).2) := by
  ext <;> simp [latticeFreq_def, neg_div]

private lemma latticeFreq_update_one_neg (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    latticeFreq L (Function.update k 1 (-k 1)) =
      ((latticeFreq L k).1, -(latticeFreq L k).2) := by
  ext <;> simp [latticeFreq_def, neg_div]

private lemma update_one_neg_eq_zero_iff (k : Fin 2 → ℤ) :
    Function.update k 1 (-k 1) = 0 ↔ k = 0 := by
  constructor
  · intro h
    have h0 : k 0 = 0 := by simpa using congrFun h 0
    have h1 : -k 1 = 0 := by simpa using congrFun h 1
    ext j
    fin_cases j
    · exact h0
    · exact neg_eq_zero.mp h1
  · rintro rfl
    ext j
    fin_cases j <;> rfl

private lemma invQSymbol_conj (μ σ γ κ : ℝ) (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    invQSymbol μ σ γ κ L (-k) = starRingEnd ℂ (invQSymbol μ σ γ κ L k) := by
  classical
  have hcond :
      (-k = 0 ∨ qSymbol μ σ γ κ (latticeFreq L (-k)) = 0) ↔
        (k = 0 ∨ qSymbol μ σ γ κ (latticeFreq L k) = 0) := by
    rw [neg_eq_zero, latticeFreq_neg, qSymbol_neg_eq_conj, map_eq_zero]
  dsimp only [invQSymbol]
  by_cases hc : k = 0 ∨ qSymbol μ σ γ κ (latticeFreq L k) = 0
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, map_zero]
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, latticeFreq_neg, qSymbol_neg_eq_conj,
      map_div₀, Complex.conj_ofReal]
    congr 2
    ring

private lemma invQSymbol_reflect_snd (μ σ γ κ : ℝ) (L : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    invQSymbol μ σ γ κ L (Function.update k 1 (-k 1)) = invQSymbol μ σ γ κ L k := by
  classical
  have hcond :
      (Function.update k 1 (-k 1) = 0 ∨
          qSymbol μ σ γ κ (latticeFreq L (Function.update k 1 (-k 1))) = 0) ↔
        (k = 0 ∨ qSymbol μ σ γ κ (latticeFreq L k) = 0) := by
    rw [update_one_neg_eq_zero_iff, latticeFreq_update_one_neg, qSymbol_reflect_snd]
  dsimp only [invQSymbol]
  by_cases hc : k = 0 ∨ qSymbol μ σ γ κ (latticeFreq L k) = 0
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, latticeFreq_update_one_neg,
      qSymbol_reflect_snd]
    congr 2
    ring

private def invQBound {μ σ : ℝ} (hσ : 0 < σ) {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (γ κ : ℝ) : ℝ :=
  (exists_uniform_bound_biharmonic_div_qSymbol (μ := μ) hσ hL γ κ).choose

private lemma invQBound_nonneg {μ σ : ℝ} (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) :
    0 ≤ invQBound (μ := μ) hσ hL γ κ :=
  (exists_uniform_bound_biharmonic_div_qSymbol (μ := μ) hσ hL γ κ).choose_spec.1.le

private lemma invQSymbol_weight_bound {μ σ : ℝ} (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) (k : Fin 2 → ℤ) :
    sobolevWeight L 3 k * ‖invQSymbol μ σ γ κ L k‖ ≤
      invQBound (μ := μ) hσ hL γ κ * sobolevWeight L 3 k := by
  classical
  dsimp only [invQSymbol]
  split_ifs with hc
  · rw [norm_zero, MulZeroClass.mul_zero]
    exact mul_nonneg (invQBound_nonneg hσ hL γ κ) (sobolevWeight_nonneg L 3 k)
  · push Not at hc
    have hle :=
      (exists_uniform_bound_biharmonic_div_qSymbol (μ := μ) hσ hL γ κ).choose_spec.2 k hc.1 hc.2
    calc
      sobolevWeight L 3 k *
          ‖(((4 * Real.pi ^ 2 *
              ((latticeFreq L k).1 ^ 2 + (latticeFreq L k).2 ^ 2)) ^ 2 : ℝ) : ℂ) /
            qSymbol μ σ γ κ (latticeFreq L k)‖
        ≤ sobolevWeight L 3 k * invQBound (μ := μ) hσ hL γ κ :=
          mul_le_mul_of_nonneg_left hle (sobolevWeight_nonneg L 3 k)
      _ = invQBound (μ := μ) hσ hL γ κ * sobolevWeight L 3 k := mul_comm _ _

private def invQParity {μ σ : ℝ} (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) : XSurf L →L[ℝ] XSurf L :=
  let T := realMultiplier L 3 3 (invQSymbol μ σ γ κ L)
    (invQBound_nonneg (μ := μ) hσ hL γ κ) (invQSymbol_weight_bound (μ := μ) hσ hL γ κ)
    (invQSymbol_conj μ σ γ κ L)
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ⟨T w.1, mem_xSurfSubmodule_iff.2
          ⟨realMultiplier_mem_zeroMeanSubmodule_of_zero L 3 3 _ _ _ _
            (invQSymbol_zero μ σ γ κ L) w.1,
           realMultiplier_mem_evenInCoord_of_even L 3 3 _ _ _ _ 1
            (invQSymbol_reflect_snd μ σ γ κ L) (xSurf_mem_evenInCoord w)⟩⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (T.map_add w₁.1 w₂.1)
      map_smul' := fun r w ↦ Subtype.ext (T.map_smul r w.1) }
    (invQBound (μ := μ) hσ hL γ κ) fun w ↦
      norm_realMultiplier_le L 3 3 _ _ _ _ w.1

private lemma invQParity_coeff {μ σ : ℝ} (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) (w : XSurf L) (k : Fin 2 → ℤ) :
    (invQParity (μ := μ) hσ hL γ κ w : RealPeriodicBoxSobolev L 3).coeff k =
      invQSymbol μ σ γ κ L k * (w : RealPeriodicBoxSobolev L 3).coeff k :=
  realMultiplier_coeff L 3 3 _ _ _ _ w.1 k

private lemma opQParity_invQParity_eq_of_vanish {μ σ : ℝ} (hσ : 0 < σ)
    {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) {w : XSurf L}
    (hw : ∀ k : Fin 2 → ℤ, k ≠ 0 → qSymbol μ σ γ κ (latticeFreq L k) = 0 →
      (w : RealPeriodicBoxSobolev L 3).coeff k = 0) :
    opQParity μ σ L γ κ (invQParity (μ := μ) hσ hL γ κ w) = w := by
  classical
  apply Subtype.ext
  apply RealPeriodicBoxSobolev.coeff_injective
  ext k
  by_cases hk : k = 0
  · subst hk
    rw [opQParity_coeff_zero, mem_zeroMeanSubmodule_iff.1 (xSurf_mem_zeroMeanSubmodule w)]
  · rw [opQParity_coeff_of_ne μ σ hL γ κ _ hk, invQParity_coeff hσ hL γ κ w k]
    dsimp only [invQSymbol]
    by_cases hq : qSymbol μ σ γ κ (latticeFreq L k) = 0
    · rw [ite_eq_left (Or.inr hq), hw k hk hq, MulZeroClass.mul_zero, MulZeroClass.mul_zero]
    · rw [ite_eq_right (not_or.mpr ⟨hk, hq⟩), ← _root_.mul_assoc,
        div_mul_div_cancel₀ (biharmonic_latticeFreq_ne_zero hL hk), div_self hq, one_mul]

/-- Integer-mode characterization of the range of the parity-restricted linearized operator on the
adapted torus $L = \mathfrak{l}(\gamma, \kappa)$: a right-hand side $y \in \mathbf{Y}_L$ belongs
to $\mathrm{ran}\, P(\gamma, \kappa)$ if and only if $\mathscr{F}[S_\gamma y](k) = 0$ for every
integer kernel mode $k \in V_{\mathbb{Z}}(\gamma, \kappa)$. -/
theorem mem_range_linPParity_iff_kernelModes {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {y : YSpace (periodVec μ σ γ κ)} :
    y ∈ LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)) ↔
      ∀ k ∈ kernelModes μ σ γ κ,
        (opSParity μ (periodVec μ σ γ κ) γ y :
          RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0 := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨x, hx⟩ k hk
    have hQ : opQParity μ σ L γ κ x.2 = opSParity μ L γ y :=
      ((linPParity_eq_iff hμ hL).1 hx).1
    have hk_ne : k ≠ 0 := fun h0 ↦ zero_notMem_kernelModes μ σ γ κ (h0 ▸ hk)
    have hq0 : qSymbol μ σ γ κ (latticeFreq L k) = 0 :=
      (qSymbol_latticeFreq_eq_zero_iff hμ hσ h hk_ne).2 hk
    rw [← hQ, opQParity_coeff_of_ne μ σ hL γ κ x.2 hk_ne, hq0, zero_div, MulZeroClass.zero_mul]
  · intro hy
    let η : XSurf L := invQParity (μ := μ) hσ hL γ κ (opSParity μ L γ y)
    let u : XVelo L := velocityRecoveryParity μ hμ L γ κ (η, y)
    refine ⟨(u, η), (linPParity_eq_iff hμ hL).2 ⟨?_, rfl⟩⟩
    exact opQParity_invQParity_eq_of_vanish hσ hL γ κ fun k hk hq ↦
      hy k ((qSymbol_latticeFreq_eq_zero_iff hμ hσ h hk).1 hq)

/-- Frequency-support characterization of $\mathrm{ran}\, P(\gamma, \kappa)$ on the adapted torus
$L = \mathfrak{l}(\gamma, \kappa)$: $y \in \mathrm{ran}\, P(\gamma, \kappa)$ if and only if
$\mathrm{supp}\,\mathscr{F}[S_\gamma y] \subseteq (\mathbb{Z}/L_1 \times \mathbb{Z}/L_2)
\setminus V(\gamma, \kappa)$. -/
theorem mem_range_linPParity_iff_supp_opSParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {y : YSpace (periodVec μ σ γ κ)} :
    y ∈ LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)) ↔
      ∀ k : Fin 2 → ℤ,
        (opSParity μ (periodVec μ σ γ κ) γ y :
          RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k ≠ 0 →
          latticeFreq (periodVec μ σ γ κ) k ∉ kernelFreqSet μ σ γ κ := by
  rw [mem_range_linPParity_iff_kernelModes hμ hσ h]
  constructor
  · intro hy k hne hfreq
    exact hne (hy k ((latticeFreq_mem_kernelFreqSet_iff_mem_kernelModes hμ hσ h k).1 hfreq))
  · intro hsupp k hk
    by_contra hne
    exact hsupp k hne ((latticeFreq_mem_kernelFreqSet_iff_mem_kernelModes hμ hσ h k).2 hk)

/-- Orthogonal-projection characterization of $\mathrm{ran}\, P(\gamma, \kappa)$ on the adapted
torus $L = \mathfrak{l}(\gamma, \kappa)$: $y \in \mathrm{ran}\, P(\gamma, \kappa)$ if and only if
$\Pi_{\gamma, \kappa} S_\gamma y = 0$. -/
theorem mem_range_linPParity_iff_projQ_opSParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {y : YSpace (periodVec μ σ γ κ)} :
    y ∈ LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)) ↔
      projQ μ σ γ κ (opSParity μ (periodVec μ σ γ κ) γ y) = 0 := by
  rw [mem_range_linPParity_iff_kernelModes hμ hσ h,
    ← projQ_eq_zero_iff_coeff_eq_zero μ σ γ κ (opSParity μ (periodVec μ σ γ κ) γ y)]

/-- Closedness of $\mathrm{ran}\, P(\gamma, \kappa)$ in $\mathbf{Y}_L$ for
$(\gamma, \kappa) \in \mathfrak{E}$ and $L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem isClosed_range_linPParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    IsClosed
      (LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)) :
        Set (YSpace (periodVec μ σ γ κ))) := by
  let L := periodVec μ σ γ κ
  have heq :
      (LinearMap.range (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) : Set (YSpace L)) =
        {y : YSpace L | projQ μ σ γ κ (opSParity μ L γ y) = 0} := by
    ext y
    exact mem_range_linPParity_iff_projQ_opSParity hμ hσ h
  rw [heq]
  exact isClosed_eq (((projQ μ σ γ κ).comp (opSParity μ L γ)).continuous) continuous_const

/-! ### 2. Action of $S_\gamma P_{\mathrm{s}}$ and $S_\gamma P_{\mathrm{t}}$ on the Kernel -/

private lemma x_velo_coeff_eq_zero_of_mem_ker {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    {k : Fin 2 → ℤ} (hk : k ∉ kernelModes μ σ γ κ) :
    (x.1.1 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 2).coeff k = 0 ∧
      (x.1.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 2).coeff k = 0 ∧
      (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0 := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  obtain ⟨hxQ, hxR⟩ := (mem_ker_linPParity_iff hμ hL).1 hx
  have hη : (x.2 : RealPeriodicBoxSobolev L 3).coeff k = 0 :=
    (mem_ker_opQParity_iff_kernelModes hμ hσ h x.2).1 hxQ k hk
  have hu1 : (x.1.1 : RealPeriodicBoxSobolev L 2).coeff k = 0 := by
    have heq := congrArg (fun z : XSpace L ↦ (z.1.1 : RealPeriodicBoxSobolev L 2).coeff k) hxR
    rw [heq, opRParity_fst_fst_coeff, hη, MulZeroClass.mul_zero]
  have hu2 : (x.1.2 : RealPeriodicBoxSobolev L 2).coeff k = 0 := by
    have heq := congrArg (fun z : XSpace L ↦ (z.1.2 : RealPeriodicBoxSobolev L 2).coeff k) hxR
    rw [heq, opRParity_fst_snd_coeff, hη, MulZeroClass.mul_zero]
  exact ⟨hu1, hu2, hη⟩

private lemma opSParity_opPs_coeff_eq_zero_of_notMem_kernelModes {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    {k : Fin 2 → ℤ} (hk : k ∉ kernelModes μ σ γ κ) :
    (opSParity μ (periodVec μ σ γ κ) γ (opPs (periodVec μ σ γ κ) x) :
      RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0 := by
  let L := periodVec μ σ γ κ
  by_cases hk0 : k = 0
  · subst hk0
    exact opSParity_coeff_zero μ L γ (opPs L x)
  · obtain ⟨hu1, hu2, hη⟩ := x_velo_coeff_eq_zero_of_mem_ker hμ hσ h hx hk
    have hps := toYBar_opPs L x
    have hf0 : ((opPs L x).1.1 : RealPeriodicBoxSobolev L 0).coeff k = 0 := by
      have hc := congrArg (fun y : YBarSpace L ↦ y.1.1.coeff k) hps
      rw [toYBar_apply, toYBarMome_apply, opPsBar_apply, toXBar_apply, toXBarVelo_apply] at hc
      dsimp only at hc
      rw [hc, RealPeriodicBoxSobolev.neg_coeff, realPartialDeriv_coeff, hu1,
        MulZeroClass.mul_zero, neg_zero]
    have hf1 : ((opPs L x).1.2 : RealPeriodicBoxSobolev L 0).coeff k = 0 := by
      have hc := congrArg (fun y : YBarSpace L ↦ y.1.2.coeff k) hps
      rw [toYBar_apply, toYBarMome_apply, opPsBar_apply, toXBar_apply, toXBarVelo_apply] at hc
      dsimp only at hc
      rw [hc, RealPeriodicBoxSobolev.neg_coeff, realPartialDeriv_coeff, hu2,
        MulZeroClass.mul_zero, neg_zero]
    have hg : ((opPs L x).2 : RealPeriodicBoxSobolev L 1).coeff k = 0 := by
      have hc := congrArg (fun y : YBarSpace L ↦ (y.2 : RealPeriodicBoxSobolev L 1).coeff k) hps
      rw [toYBar_apply, toYBarCont_apply, opPsBar_apply, toXBar_apply, toXBarSurf_apply] at hc
      dsimp only at hc
      rw [hc, RealPeriodicBoxSobolev.neg_coeff, realPartialDeriv_coeff, hη,
        MulZeroClass.mul_zero, neg_zero]
    rw [opSParity_coeff_of_ne μ L γ (opPs L x) hk0, hf0, hf1, hg]
    simp

private lemma opSParity_opPt_coeff_eq_zero_of_notMem_kernelModes {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    {k : Fin 2 → ℤ} (hk : k ∉ kernelModes μ σ γ κ) :
    (opSParity μ (periodVec μ σ γ κ) γ (opPt (periodVec μ σ γ κ) x) :
      RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k = 0 := by
  let L := periodVec μ σ γ κ
  by_cases hk0 : k = 0
  · subst hk0
    exact opSParity_coeff_zero μ L γ (opPt L x)
  · obtain ⟨_, _, hη⟩ := x_velo_coeff_eq_zero_of_mem_ker hμ hσ h hx hk
    have hpt := toYBar_opPt L x
    have hf0 : ((opPt L x).1.1 : RealPeriodicBoxSobolev L 0).coeff k = 0 := by
      have hc := congrArg (fun y : YBarSpace L ↦ y.1.1.coeff k) hpt
      rw [toYBar_apply, toYBarMome_apply, opPtBar_apply, toXBar_apply, toXBarSurf_apply] at hc
      dsimp only at hc
      rw [hc, RealPeriodicBoxSobolev.neg_coeff, realInclusion_coeff, hη, neg_zero]
    have hf1 : ((opPt L x).1.2 : RealPeriodicBoxSobolev L 0).coeff k = 0 := by
      have hc := congrArg (fun y : YBarSpace L ↦ y.1.2.coeff k) hpt
      rw [toYBar_apply, toYBarMome_apply, opPtBar_apply] at hc
      dsimp only at hc
      rw [hc, RealPeriodicBoxSobolev.zero_coeff]
    have hg : ((opPt L x).2 : RealPeriodicBoxSobolev L 1).coeff k = 0 := by
      have hc := congrArg (fun y : YBarSpace L ↦ (y.2 : RealPeriodicBoxSobolev L 1).coeff k) hpt
      rw [toYBar_apply, toYBarCont_apply, opPtBar_apply] at hc
      dsimp only at hc
      rw [hc, ZeroMemClass.coe_zero, RealPeriodicBoxSobolev.zero_coeff]
    rw [opSParity_coeff_of_ne μ L γ (opPt L x) hk0, hf0, hf1, hg]
    simp

/-- Explicit Fourier-mode formula on $V_{\mathbb{Z}}(\gamma, \kappa)$ for $S_\gamma P_{\mathrm{s}}$
applied to $(u, \eta) \in \ker P(\gamma, \kappa)$ on the adapted torus
$L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem opSParity_opPs_coeff_of_mem_ker {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    {k : Fin 2 → ℤ} (hk : k ∈ kernelModes μ σ γ κ) :
    (opSParity μ (periodVec μ σ γ κ) γ (opPs (periodVec μ σ γ κ) x) :
        RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k =
      (((1 / ((4 * Real.pi ^ 2) ^ 2 * rho μ γ κ ^ 4)) *
            (8 * γ * Real.pi ^ 2 * rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2) : ℝ) : ℂ) *
          (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k +
        (((1 / ((4 * Real.pi ^ 2) ^ 2 * rho μ γ κ ^ 4)) *
            (1 + 16 * Real.pi ^ 2 * μ * rho μ γ κ ^ 2) : ℝ) : ℂ) *
          (Complex.I * (freq (periodVec μ σ γ κ) k 0 : ℂ) *
            (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k) := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  have hk0 : k ≠ 0 := fun h0 ↦ zero_notMem_kernelModes μ σ γ κ (h0 ▸ hk)
  have hlin0 : linPParity μ σ L γ κ x = 0 := LinearMap.mem_ker.1 hx
  have hP0 : linP μ σ L γ κ (toXBar L x) = 0 := by
    rw [← toYBar_linPParity, hlin0, map_zero]
  have hcont :
      Complex.I * (freq L k 0 : ℂ) * (x.1.1 : RealPeriodicBoxSobolev L 2).coeff k +
        Complex.I * (freq L k 1 : ℂ) * (x.1.2 : RealPeriodicBoxSobolev L 2).coeff k =
      (γ : ℂ) * Complex.I * (freq L k 0 : ℂ) * (x.2 : RealPeriodicBoxSobolev L 3).coeff k := by
    have hc := congrArg (fun y : YBarSpace L ↦ (y.2 : RealPeriodicBoxSobolev L 1).coeff k) hP0
    rw [linP_apply, toXBar_apply, toXBarVelo_apply, toXBarSurf_apply, Prod.snd_zero,
      ZeroMemClass.coe_zero, RealPeriodicBoxSobolev.zero_coeff] at hc
    simp only [Submodule.coe_add, SetLike.val_smul, RealPeriodicBoxSobolev.add_coeff,
      RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, divVec_coeff] at hc
    push_cast at hc
    linear_combination hc
  have hps := toYBar_opPs L x
  have hf0 : ((opPs L x).1.1 : RealPeriodicBoxSobolev L 0).coeff k =
      -(Complex.I * (freq L k 0 : ℂ) * (x.1.1 : RealPeriodicBoxSobolev L 2).coeff k) := by
    have hc := congrArg (fun y : YBarSpace L ↦ y.1.1.coeff k) hps
    rw [toYBar_apply, toYBarMome_apply, opPsBar_apply, toXBar_apply, toXBarVelo_apply] at hc
    dsimp only at hc
    rw [hc, RealPeriodicBoxSobolev.neg_coeff, realPartialDeriv_coeff]
  have hf1 : ((opPs L x).1.2 : RealPeriodicBoxSobolev L 0).coeff k =
      -(Complex.I * (freq L k 0 : ℂ) * (x.1.2 : RealPeriodicBoxSobolev L 2).coeff k) := by
    have hc := congrArg (fun y : YBarSpace L ↦ y.1.2.coeff k) hps
    rw [toYBar_apply, toYBarMome_apply, opPsBar_apply, toXBar_apply, toXBarVelo_apply] at hc
    dsimp only at hc
    rw [hc, RealPeriodicBoxSobolev.neg_coeff, realPartialDeriv_coeff]
  have hg : ((opPs L x).2 : RealPeriodicBoxSobolev L 1).coeff k =
      -(Complex.I * (freq L k 0 : ℂ) * (x.2 : RealPeriodicBoxSobolev L 3).coeff k) := by
    have hc := congrArg (fun y : YBarSpace L ↦ (y.2 : RealPeriodicBoxSobolev L 1).coeff k) hps
    rw [toYBar_apply, toYBarCont_apply, opPsBar_apply, toXBar_apply, toXBarSurf_apply] at hc
    dsimp only at hc
    rw [hc, RealPeriodicBoxSobolev.neg_coeff, realPartialDeriv_coeff]
  have hfsq : freqSq L k = 4 * Real.pi ^ 2 * rho μ γ κ ^ 2 := by
    rw [freqSq_eq_four_pi_sq_mul_latticeFreq hL,
      latticeFreq_norm_sq_of_mem_kernelModes hμ hσ h hk]
  have hf0_sq : freq L k 0 ^ 2 = 4 * Real.pi ^ 2 * rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2 := by
    have h1 := freq_zero_eq_two_pi_mul_latticeFreq hL k
    have h2 := latticeFreq_fst_sq_of_mem_kernelModes hμ hσ h hk
    calc
      freq L k 0 ^ 2 = 4 * Real.pi ^ 2 * (latticeFreq L k).1 ^ 2 := by rw [h1]; ring
      _ = 4 * Real.pi ^ 2 * rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2 := by rw [h2]; ring
  rw [opSParity_coeff_of_ne μ L γ (opPs L x) hk0, hf0, hf1, hg]
  have hdiv :
      Complex.I * (freq L k 0 : ℂ) *
          -(Complex.I * (freq L k 0 : ℂ) * (x.1.1 : RealPeriodicBoxSobolev L 2).coeff k) +
        Complex.I * (freq L k 1 : ℂ) *
          -(Complex.I * (freq L k 0 : ℂ) * (x.1.2 : RealPeriodicBoxSobolev L 2).coeff k) =
      -(Complex.I * (freq L k 0 : ℂ)) *
        (Complex.I * (freq L k 0 : ℂ) * (x.1.1 : RealPeriodicBoxSobolev L 2).coeff k +
          Complex.I * (freq L k 1 : ℂ) * (x.1.2 : RealPeriodicBoxSobolev L 2).coeff k) := by
    ring
  rw [hdiv, hcont, hfsq]
  have hf0_sqC :
      (freq L k 0 : ℂ) ^ 2 =
        ((4 * Real.pi ^ 2 * rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hf0_sq
  have hnum :
      -(Complex.I * (freq L k 0 : ℂ)) *
          ((γ : ℂ) * Complex.I * (freq L k 0 : ℂ) *
            (x.2 : RealPeriodicBoxSobolev L 3).coeff k) -
        (((1 + 4 * μ * (4 * Real.pi ^ 2 * rho μ γ κ ^ 2) : ℝ) : ℂ) -
            Complex.I * (γ * freq L k 0 : ℂ)) *
          -(Complex.I * (freq L k 0 : ℂ) * (x.2 : RealPeriodicBoxSobolev L 3).coeff k) =
      ((2 : ℂ) * (γ : ℂ) * (freq L k 0 : ℂ) ^ 2) *
          (x.2 : RealPeriodicBoxSobolev L 3).coeff k +
        ((1 + 16 * Real.pi ^ 2 * μ * rho μ γ κ ^ 2 : ℝ) : ℂ) *
          (Complex.I * (freq L k 0 : ℂ) * (x.2 : RealPeriodicBoxSobolev L 3).coeff k) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hnum, hf0_sqC]
  have hρ_ne : (rho μ γ κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos hμ h).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hρ_ne, hpi_ne]
  ring

/-- Explicit Fourier-mode formula on $V_{\mathbb{Z}}(\gamma, \kappa)$ for $S_\gamma P_{\mathrm{t}}$
on the adapted torus $L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem opSParity_opPt_coeff {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    (x : XSpace (periodVec μ σ γ κ))
    {k : Fin 2 → ℤ} (hk : k ∈ kernelModes μ σ γ κ) :
    (opSParity μ (periodVec μ σ γ κ) γ (opPt (periodVec μ σ γ κ) x) :
        RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k =
      (-((1 / ((4 * Real.pi ^ 2) ^ 2 * rho μ γ κ ^ 4) : ℝ) : ℂ)) *
        (Complex.I * (freq (periodVec μ σ γ κ) k 0 : ℂ) *
          (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k) := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  have hk0 : k ≠ 0 := fun h0 ↦ zero_notMem_kernelModes μ σ γ κ (h0 ▸ hk)
  have hpt := toYBar_opPt L x
  have hf0 : ((opPt L x).1.1 : RealPeriodicBoxSobolev L 0).coeff k =
      -(x.2 : RealPeriodicBoxSobolev L 3).coeff k := by
    have hc := congrArg (fun y : YBarSpace L ↦ y.1.1.coeff k) hpt
    rw [toYBar_apply, toYBarMome_apply, opPtBar_apply, toXBar_apply, toXBarSurf_apply] at hc
    dsimp only at hc
    rw [hc, RealPeriodicBoxSobolev.neg_coeff, realInclusion_coeff]
  have hf1 : ((opPt L x).1.2 : RealPeriodicBoxSobolev L 0).coeff k = 0 := by
    have hc := congrArg (fun y : YBarSpace L ↦ y.1.2.coeff k) hpt
    rw [toYBar_apply, toYBarMome_apply, opPtBar_apply] at hc
    dsimp only at hc
    rw [hc, RealPeriodicBoxSobolev.zero_coeff]
  have hg : ((opPt L x).2 : RealPeriodicBoxSobolev L 1).coeff k = 0 := by
    have hc := congrArg (fun y : YBarSpace L ↦ (y.2 : RealPeriodicBoxSobolev L 1).coeff k) hpt
    rw [toYBar_apply, toYBarCont_apply, opPtBar_apply] at hc
    dsimp only at hc
    rw [hc, ZeroMemClass.coe_zero, RealPeriodicBoxSobolev.zero_coeff]
  have hfsq : freqSq L k = 4 * Real.pi ^ 2 * rho μ γ κ ^ 2 := by
    rw [freqSq_eq_four_pi_sq_mul_latticeFreq hL,
      latticeFreq_norm_sq_of_mem_kernelModes hμ hσ h hk]
  have hρ_ne : (rho μ γ κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos hμ h).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [opSParity_coeff_of_ne μ L γ (opPt L x) hk0, hf0, hf1, hg, hfsq]
  push_cast
  field_simp [hρ_ne, hpi_ne]
  ring

/-- Spatial Sobolev identity for $S_\gamma P_{\mathrm{s}}(u, \eta)$ on $\ker P(\gamma, \kappa)$ in
$H^2(\mathbb{T}^2_L)$:
$$S_\gamma P_{\mathrm{s}}(u, \eta) = \frac{1}{(4\pi^2)^2 \rho^4}\bigl(8\gamma\pi^2\rho^2\chi^2 \eta
  + (1 + 16\pi^2\mu\rho^2)\partial_1 \eta\bigr).$$ -/
theorem opSParity_opPs_eq_of_mem_ker {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) :
    realInclusion (by norm_num : (2 : ℝ) ≤ 3)
        (opSParity μ (periodVec μ σ γ κ) γ (opPs (periodVec μ σ γ κ) x) :
          RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3) =
      ((1 / ((4 * Real.pi ^ 2) ^ 2 * rho μ γ κ ^ 4)) *
          (8 * γ * Real.pi ^ 2 * rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2)) •
        realInclusion (by norm_num : (2 : ℝ) ≤ 3)
          (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3) +
      ((1 / ((4 * Real.pi ^ 2) ^ 2 * rho μ γ κ ^ 4)) *
          (1 + 16 * Real.pi ^ 2 * μ * rho μ γ κ ^ 2)) •
        realPartialDeriv (periodVec μ σ γ κ) (by norm_num : (2 : ℝ) + 1 ≤ 3) 0
          (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3) := by
  apply RealPeriodicBoxSobolev.coeff_injective
  ext k
  simp only [RealPeriodicBoxSobolev.add_coeff, RealPeriodicBoxSobolev.smul_coeff,
    realInclusion_coeff, realPartialDeriv_coeff]
  by_cases hk : k ∈ kernelModes μ σ γ κ
  · exact opSParity_opPs_coeff_of_mem_ker hμ hσ h hx hk
  · have hη := (x_velo_coeff_eq_zero_of_mem_ker hμ hσ h hx hk).2.2
    rw [opSParity_opPs_coeff_eq_zero_of_notMem_kernelModes hμ hσ h hx hk, hη]
    simp

/-- Spatial Sobolev identity for $S_\gamma P_{\mathrm{t}}(u, \eta)$ on $\ker P(\gamma, \kappa)$ in
$H^2(\mathbb{T}^2_L)$:
$$S_\gamma P_{\mathrm{t}}(u, \eta) = -\frac{1}{(4\pi^2)^2 \rho^4}\,\partial_1 \eta.$$ -/
theorem opSParity_opPt_eq_of_mem_ker {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) :
    realInclusion (by norm_num : (2 : ℝ) ≤ 3)
        (opSParity μ (periodVec μ σ γ κ) γ (opPt (periodVec μ σ γ κ) x) :
          RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3) =
      (-(1 / ((4 * Real.pi ^ 2) ^ 2 * rho μ γ κ ^ 4))) •
        realPartialDeriv (periodVec μ σ γ κ) (by norm_num : (2 : ℝ) + 1 ≤ 3) 0
          (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3) := by
  apply RealPeriodicBoxSobolev.coeff_injective
  ext k
  simp only [RealPeriodicBoxSobolev.smul_coeff, realInclusion_coeff, realPartialDeriv_coeff]
  by_cases hk : k ∈ kernelModes μ σ γ κ
  · rw [opSParity_opPt_coeff hμ hσ h x hk, Complex.ofReal_neg]
  · have hη := (x_velo_coeff_eq_zero_of_mem_ker hμ hσ h hx hk).2.2
    rw [opSParity_opPt_coeff_eq_zero_of_notMem_kernelModes hμ hσ h hx hk, hη]
    simp

/-- The composed operator $S_\gamma P_{\mathrm{s}}$ maps $\ker P(\gamma, \kappa)$ into
$\ker Q(\gamma, \kappa)$ on the adapted torus $L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem opSParity_opPs_mem_ker_opQParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) :
    opSParity μ (periodVec μ σ γ κ) γ (opPs (periodVec μ σ γ κ) x) ∈
      LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) :=
  (mem_ker_opQParity_iff_kernelModes hμ hσ h _).2 fun _ hk ↦
    opSParity_opPs_coeff_eq_zero_of_notMem_kernelModes hμ hσ h hx hk

/-- The composed operator $S_\gamma P_{\mathrm{t}}$ maps $\ker P(\gamma, \kappa)$ into
$\ker Q(\gamma, \kappa)$ on the adapted torus $L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem opSParity_opPt_mem_ker_opQParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) :
    opSParity μ (periodVec μ σ γ κ) γ (opPt (periodVec μ σ γ κ) x) ∈
      LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) :=
  (mem_ker_opQParity_iff_kernelModes hμ hσ h _).2 fun _ hk ↦
    opSParity_opPt_coeff_eq_zero_of_notMem_kernelModes hμ hσ h hx hk

/-- The real-linear map $\mathbb{R}^2 \ni (\alpha, \beta) \mapsto \alpha S_\gamma P_{\mathrm{s}} x
+ \beta S_\gamma P_{\mathrm{t}} x \in \ker Q(\gamma, \kappa)$ associated to a kernel element
$x \in \ker P(\gamma, \kappa)$. -/
def opSParityKerBasisMap {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    (x : XSpace (periodVec μ σ γ κ))
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) :
    (ℝ × ℝ) →ₗ[ℝ]
      LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) where
  toFun p :=
    ⟨p.1 • opSParity μ (periodVec μ σ γ κ) γ (opPs (periodVec μ σ γ κ) x) +
        p.2 • opSParity μ (periodVec μ σ γ κ) γ (opPt (periodVec μ σ γ κ) x),
      Submodule.add_mem _
        (Submodule.smul_mem _ p.1 (opSParity_opPs_mem_ker_opQParity hμ hσ h hx))
        (Submodule.smul_mem _ p.2 (opSParity_opPt_mem_ker_opQParity hμ hσ h hx))⟩
  map_add' p q := Subtype.ext <| by
    dsimp only
    rw [Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_smul, add_smul, add_add_add_comm]
  map_smul' r p := Subtype.ext <| by
    dsimp only [RingHom.id_apply]
    rw [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, smul_add, smul_eq_mul, smul_eq_mul,
      SemigroupAction.mul_smul, SemigroupAction.mul_smul]

/-- Underlying $\mathbf{X}^{\mathrm{surf}}_L$ element of `opSParityKerBasisMap`. -/
@[simp, grind =]
theorem opSParityKerBasisMap_apply {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    (x : XSpace (periodVec μ σ γ κ))
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    (p : ℝ × ℝ) :
    (opSParityKerBasisMap hμ hσ h x hx p : XSurf (periodVec μ σ γ κ)) =
      p.1 • opSParity μ (periodVec μ σ γ κ) γ (opPs (periodVec μ σ γ κ) x) +
        p.2 • opSParity μ (periodVec μ σ γ κ) γ (opPt (periodVec μ σ γ κ) x) := by
  rfl

private lemma exists_kernelMode_coeff_ne_zero_of_mem_ker {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    (hx_ne : x ≠ 0) :
    ∃ k ∈ kernelModes μ σ γ κ,
      (x.2 : RealPeriodicBoxSobolev (periodVec μ σ γ κ) 3).coeff k ≠ 0 := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  obtain ⟨hxQ, hxR⟩ := (mem_ker_linPParity_iff hμ hL).1 hx
  have hx2_ne : x.2 ≠ 0 := by
    intro h0
    apply hx_ne
    rw [hxR, h0, map_zero]
  by_contra h_all
  push Not at h_all
  apply hx2_ne
  apply Subtype.ext
  apply RealPeriodicBoxSobolev.coeff_injective
  ext k
  rw [ZeroMemClass.coe_zero, RealPeriodicBoxSobolev.zero_coeff]
  by_cases hk : k ∈ kernelModes μ σ γ κ
  · exact h_all k hk
  · exact (mem_ker_opQParity_iff_kernelModes hμ hσ h x.2).1 hxQ k hk

/-- For every nonzero $x \in \ker P(\gamma, \kappa) \setminus \{0\}$ on the adapted torus
$L = \mathfrak{l}(\gamma, \kappa)$, the linear map
$(\alpha, \beta) \mapsto \alpha S_\gamma P_{\mathrm{s}} x + \beta S_\gamma P_{\mathrm{t}} x$
is a bijection from $\mathbb{R}^2$ onto $\ker Q(\gamma, \kappa)$. -/
theorem bijective_opSParity_opPs_opPt {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    (hx_ne : x ≠ 0) :
    Function.Bijective (opSParityKerBasisMap hμ hσ h x hx) := by
  let L := periodVec μ σ γ κ
  have hL : ∀ j : Fin 2, 0 < L j := periodVec_pos hμ hσ h
  have hinj : Function.Injective (opSParityKerBasisMap hμ hσ h x hx) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ⟨α, β⟩ hp
    rw [LinearMap.mem_ker, Subtype.ext_iff, opSParityKerBasisMap_apply, ZeroMemClass.coe_zero] at hp
    obtain ⟨k, hk, hηk⟩ := exists_kernelMode_coeff_ne_zero_of_mem_ker hμ hσ h hx hx_ne
    have hcoeff := congrArg (fun w : XSurf L ↦ (w : RealPeriodicBoxSobolev L 3).coeff k) hp
    simp only [Submodule.coe_add, SetLike.val_smul, RealPeriodicBoxSobolev.add_coeff,
      RealPeriodicBoxSobolev.smul_coeff, ZeroMemClass.coe_zero,
      RealPeriodicBoxSobolev.zero_coeff] at hcoeff
    rw [opSParity_opPs_coeff_of_mem_ker hμ hσ h hx hk,
      opSParity_opPt_coeff hμ hσ h x hk] at hcoeff
    set c : ℝ := 1 / ((4 * Real.pi ^ 2) ^ 2 * rho μ γ κ ^ 4)
    set a : ℝ := 8 * γ * Real.pi ^ 2 * rho μ γ κ ^ 2 * chi μ σ γ κ ^ 2
    set b : ℝ := 1 + 16 * Real.pi ^ 2 * μ * rho μ γ κ ^ 2
    set ω₀ : ℝ := freq L k 0
    have hc_pos : 0 < c := by
      have hρ := rho_pos hμ h
      dsimp only [c]
      positivity
    have ha_pos : 0 < a := by
      have hγ : 0 < γ := by linarith [h.1]
      have hρ := rho_pos hμ h
      have hχ := chi_pos hμ hσ h
      dsimp only [a]
      positivity
    have hω₀_ne : ω₀ ≠ 0 := by
      dsimp only [ω₀]
      rw [freq_of_pos (hL 0)]
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
          (Int.cast_ne_zero.mpr (kernelModes_fst_ne_zero hk)))
        (hL 0).ne'
    have hfac :
        ((((α * c * a : ℝ) : ℂ) + ((c * ω₀ * (α * b - β) : ℝ) : ℂ) * Complex.I) *
          (x.2 : RealPeriodicBoxSobolev L 3).coeff k) = 0 := by
      calc
        ((((α * c * a : ℝ) : ℂ) + ((c * ω₀ * (α * b - β) : ℝ) : ℂ) * Complex.I) *
            (x.2 : RealPeriodicBoxSobolev L 3).coeff k)
          = (α : ℂ) *
              (((c * a : ℝ) : ℂ) * (x.2 : RealPeriodicBoxSobolev L 3).coeff k +
                ((c * b : ℝ) : ℂ) *
                  (Complex.I * (ω₀ : ℂ) * (x.2 : RealPeriodicBoxSobolev L 3).coeff k)) +
            (β : ℂ) *
              ((-((c : ℝ) : ℂ)) *
                (Complex.I * (ω₀ : ℂ) * (x.2 : RealPeriodicBoxSobolev L 3).coeff k)) := by
              push_cast
              ring
        _ = 0 := hcoeff
    have hz : ((α * c * a : ℝ) : ℂ) + ((c * ω₀ * (α * b - β) : ℝ) : ℂ) * Complex.I = 0 :=
      (mul_eq_zero.mp hfac).resolve_right hηk
    have hre : α * c * a = 0 := by
      have h1 := congrArg Complex.re hz
      simpa using h1
    have him : c * ω₀ * (α * b - β) = 0 := by
      have h2 := congrArg Complex.im hz
      simpa using h2
    have hα : α = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right ha_pos.ne')).resolve_right hc_pos.ne'
    have hβ : β = 0 := by
      rw [hα, MulZeroClass.zero_mul, zero_sub, mul_neg, neg_eq_zero] at him
      exact (mul_eq_zero.mp him).resolve_left (mul_ne_zero hc_pos.ne' hω₀_ne)
    rw [Submodule.mem_bot, hα, hβ]
    rfl
  have hfinrank_ker :
      Module.finrank ℝ
        (LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L)) = 2 :=
    finrank_ker_opQParity hμ hσ h
  have : FiniteDimensional ℝ
      (LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L)) :=
    Module.finite_of_finrank_pos (by rw [hfinrank_ker]; omega)
  have hdim_eq :
      Module.finrank ℝ (ℝ × ℝ) =
        Module.finrank ℝ (LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L)) := by
    rw [Module.finrank_prod, Module.finrank_self, hfinrank_ker]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).1 hinj⟩

/-- Linear equivalence $\mathbb{R}^2 \simeq_{\mathbb{R}} \ker Q(\gamma, \kappa)$ induced by
$(\alpha, \beta) \mapsto \alpha S_\gamma P_{\mathrm{s}} x + \beta S_\gamma P_{\mathrm{t}} x$ for
any nonzero $x \in \ker P(\gamma, \kappa) \setminus \{0\}$. -/
def opSParityKerBasisEquiv {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    (hx_ne : x ≠ 0) :
    (ℝ × ℝ) ≃ₗ[ℝ]
      LinearMap.ker (opQParity μ σ (periodVec μ σ γ κ) γ κ :
        XSurf (periodVec μ σ γ κ) →ₗ[ℝ] XSurf (periodVec μ σ γ κ)) :=
  LinearEquiv.ofBijective (opSParityKerBasisMap hμ hσ h x hx)
    (bijective_opSParity_opPs_opPt hμ hσ h hx hx_ne)

/-! ### 3. Complements and Codimension of the Range -/

/-- Direct-sum complementation of $\mathrm{ran}\, P(\gamma, \kappa)$ in $\mathbf{Y}_L$ by
$\mathrm{span}\{P_{\mathrm{s}} x\} \oplus \mathrm{span}\{P_{\mathrm{t}} x\}$ for every nonzero
$x \in \ker P(\gamma, \kappa) \setminus \{0\}$ on the adapted torus
$L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem isCompl_range_linPParity_span_opPs_opPt {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    (hx_ne : x ≠ 0) :
    IsCompl
      (LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
        XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
      (Submodule.span ℝ {opPs (periodVec μ σ γ κ) x} ⊔
        Submodule.span ℝ {opPt (periodVec μ σ γ κ) x}) := by
  let L := periodVec μ σ γ κ
  have hbij := bijective_opSParity_opPs_opPt hμ hσ h hx hx_ne
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro y ⟨hy_ran, hy_sup⟩
    rw [Submodule.mem_bot]
    change y ∈ Submodule.span ℝ {opPs L x} ⊔ Submodule.span ℝ {opPt L x} at hy_sup
    rw [Submodule.mem_sup] at hy_sup
    rcases hy_sup with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hy₁ hy₂
    rcases hy₁ with ⟨α, rfl⟩
    rcases hy₂ with ⟨β, rfl⟩
    have hproj_zero :
        projQ μ σ γ κ (opSParity μ L γ (α • opPs L x + β • opPt L x)) = 0 :=
      (mem_range_linPParity_iff_projQ_opSParity hμ hσ h).1 hy_ran
    have hmem_ker :
        opSParity μ L γ (α • opPs L x + β • opPt L x) ∈
          LinearMap.ker (opQParity μ σ L γ κ : XSurf L →ₗ[ℝ] XSurf L) := by
      rw [map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ α (opSParity_opPs_mem_ker_opQParity hμ hσ h hx))
        (Submodule.smul_mem _ β (opSParity_opPt_mem_ker_opQParity hμ hσ h hx))
    have hself := projQ_eq_self_of_mem_ker_opQParity hμ hσ h hmem_ker
    have hzero : α • opSParity μ L γ (opPs L x) + β • opSParity μ L γ (opPt L x) = 0 := by
      rw [← (opSParity μ L γ).map_smul α (opPs L x), ← (opSParity μ L γ).map_smul β (opPt L x),
        ← (opSParity μ L γ).map_add, ← hself, hproj_zero]
    have hp : opSParityKerBasisMap hμ hσ h x hx (α, β) = 0 := Subtype.ext hzero
    have hab : (α, β) = (0, 0) :=
      hbij.1 (hp.trans (opSParityKerBasisMap hμ hσ h x hx).map_zero.symm)
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    simp
  · rw [eq_top_iff]
    intro y _
    obtain ⟨⟨α, β⟩, hab⟩ :=
      hbij.2 ⟨projQ μ σ γ κ (opSParity μ L γ y), projQ_mem_ker_opQParity hμ hσ h _⟩
    have hab' :
        α • opSParity μ L γ (opPs L x) + β • opSParity μ L γ (opPt L x) =
          projQ μ σ γ κ (opSParity μ L γ y) := by
      simpa only [opSParityKerBasisMap_apply] using congrArg Subtype.val hab
    let y₀ : YSpace L := y - (α • opPs L x + β • opPt L x)
    have hy₀ : y₀ ∈ LinearMap.range (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) := by
      rw [mem_range_linPParity_iff_projQ_opSParity hμ hσ h]
      have hS : opSParity μ L γ y₀ = opSParity μ L γ y - projQ μ σ γ κ (opSParity μ L γ y) := by
        dsimp only [y₀]
        rw [map_sub, map_add, map_smul, map_smul, hab']
      rw [hS, map_sub, projQ_idem, sub_self]
    have hy₁ : α • opPs L x + β • opPt L x ∈
        Submodule.span ℝ {opPs L x} ⊔ Submodule.span ℝ {opPt L x} :=
      Submodule.add_mem_sup
        (Submodule.smul_mem _ α (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ β (Submodule.mem_span_singleton_self _))
    have hsum : y₀ + (α • opPs L x + β • opPt L x) = y := sub_add_cancel _ _
    rw [← hsum]
    exact Submodule.add_mem_sup hy₀ hy₁

/-- Linear independence of $P_{\mathrm{s}} x$ and $P_{\mathrm{t}} x$ in $\mathbf{Y}_L$ for every
nonzero $x \in \ker P(\gamma, \kappa) \setminus \{0\}$ on the adapted torus
$L = \mathfrak{l}(\gamma, \kappa)$. -/
theorem linearIndependent_opPs_opPt {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    (hx_ne : x ≠ 0) :
    LinearIndependent ℝ ![opPs (periodVec μ σ γ κ) x, opPt (periodVec μ σ γ κ) x] := by
  let L := periodVec μ σ γ κ
  have hinj := (bijective_opSParity_opPs_opPt hμ hσ h hx hx_ne).1
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hS : c 0 • opSParity μ L γ (opPs L x) + c 1 • opSParity μ L γ (opPt L x) = 0 := by
    have hhc := congrArg (opSParity μ L γ) hc
    rwa [map_add, map_smul, map_smul, map_zero] at hhc
  have hp : opSParityKerBasisMap hμ hσ h x hx (c 0, c 1) = 0 := Subtype.ext hS
  have hc01 : (c 0, c 1) = (0, 0) :=
    hinj (hp.trans (opSParityKerBasisMap hμ hσ h x hx).map_zero.symm)
  fin_cases i
  · exact (Prod.mk.inj hc01).1
  · exact (Prod.mk.inj hc01).2

/-- Lattice independence (`iSupIndep`) of the one-dimensional spans
$\mathrm{span}\{P_{\mathrm{s}} x\}$ and $\mathrm{span}\{P_{\mathrm{t}} x\}$ for every nonzero
$x \in \ker P(\gamma, \kappa) \setminus \{0\}$. -/
theorem iSupIndep_span_opPs_opPt {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    (hx_ne : x ≠ 0) :
    iSupIndep
      ![Submodule.span ℝ {opPs (periodVec μ σ γ κ) x},
        Submodule.span ℝ {opPt (periodVec μ σ γ κ) x}] := by
  have hfun :
      ![Submodule.span ℝ {opPs (periodVec μ σ γ κ) x},
          Submodule.span ℝ {opPt (periodVec μ σ γ κ) x}] =
        fun i : Fin 2 ↦
          Submodule.span ℝ {![opPs (periodVec μ σ γ κ) x, opPt (periodVec μ σ γ κ) x] i} := by
    funext i
    fin_cases i <;> rfl
  rw [hfun]
  exact (linearIndependent_opPs_opPt hμ hσ h hx hx_ne).iSupIndep_span_singleton

/-- Disjointness of $\mathrm{span}\{P_{\mathrm{s}} x\}$ and $\mathrm{span}\{P_{\mathrm{t}} x\}$ for
every nonzero $x \in \ker P(\gamma, \kappa) \setminus \{0\}$. -/
theorem disjoint_span_opPs_span_opPt {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ)
    {x : XSpace (periodVec μ σ γ κ)}
    (hx : x ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
      XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
    (hx_ne : x ≠ 0) :
    Disjoint
      (Submodule.span ℝ {opPs (periodVec μ σ γ κ) x})
      (Submodule.span ℝ {opPt (periodVec μ σ γ κ) x}) := by
  have hind := iSupIndep_span_opPs_opPt hμ hσ h hx hx_ne
  exact (iSupIndep_pair (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    fun k ↦ by fin_cases k <;> simp).1 hind

/-- For $(\gamma, \kappa) \in \mathfrak{E}$ and $L = \mathfrak{l}(\gamma, \kappa)$, the range of
the parity-restricted linearized operator $P(\gamma, \kappa) : \mathbf{X}_L \to \mathbf{Y}_L$ has
codimension $2$. -/
theorem finrank_quotient_range_linPParity {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    Module.finrank ℝ
      (YSpace (periodVec μ σ γ κ) ⧸
        LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
          XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) = 2 := by
  let L := periodVec μ σ γ κ
  let x₀ : XSpace L := opRParity μ hμ L γ κ (phiPlus μ σ L γ κ)
  have hx₀ : x₀ ∈ LinearMap.ker (linPParity μ σ L γ κ : XSpace L →ₗ[ℝ] YSpace L) :=
    opRParity_phiPlus_mem_ker_linPParity hμ hσ h
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hsnd := congrArg Prod.snd h0
    dsimp only [x₀] at hsnd
    rw [opRParity_snd] at hsnd
    exact phiPlus_ne_zero μ σ L γ κ hsnd
  have hcompl := isCompl_range_linPParity_span_opPs_opPt hμ hσ h hx₀ hx₀_ne
  rw [(Submodule.quotientEquivOfIsCompl _ _ hcompl).finrank_eq]
  have hsup_eq :
      Submodule.span ℝ {opPs L x₀} ⊔ Submodule.span ℝ {opPt L x₀} =
        Submodule.span ℝ (Set.range ![opPs L x₀, opPt L x₀]) := by
    rw [← Submodule.span_union]
    congr 1
    ext y
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun hor ↦ hor.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm),
      fun hor ↦ hor.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
  rw [hsup_eq, finrank_span_eq_card (linearIndependent_opPs_opPt hμ hσ h hx₀ hx₀_ne),
    Fintype.card_fin]

/-! ### 4. Synthesis of Linear Analysis on the Adapted Torus -/

/-- Complete Fredholm and multiparameter transversality synthesis for the parity-restricted
linearized shallow-water operator $P(\gamma, \kappa) : \mathbf{X}_L \to \mathbf{Y}_L$ on the
adapted torus $L = \mathfrak{l}(\gamma, \kappa)$ for $(\gamma, \kappa) \in \mathfrak{E}$:
1. $\dim \ker P(\gamma, \kappa) = 2$;
2. $\mathrm{ran}\, P(\gamma, \kappa)$ is closed and $\mathrm{codim}\,\mathrm{ran}\, P(\gamma,
   \kappa) = 2$;
3. for every $X \in \ker P(\gamma, \kappa) \setminus \{0\}$, the parameter derivatives
   $D_{1,1} P(\gamma, \kappa) X$ and $D_{1,2} P(\gamma, \kappa) X$ span independent
   one-dimensional subspaces whose direct sum complements $\mathrm{ran}\, P(\gamma, \kappa)$ in
   $\mathbf{Y}_L$. -/
theorem operator_P_I {μ σ γ κ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : (γ, κ) ∈ admissibleRegion μ σ) :
    Module.finrank ℝ
        (LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
          XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) = 2 ∧
      (IsClosed
          (LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
            XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)) :
            Set (YSpace (periodVec μ σ γ κ))) ∧
        Module.finrank ℝ
          (YSpace (periodVec μ σ γ κ) ⧸
            LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
              XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ))) = 2) ∧
      ∀ X ∈ LinearMap.ker (linPParity μ σ (periodVec μ σ γ κ) γ κ :
          XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)),
        X ≠ 0 →
          IsCompl
              (LinearMap.range (linPParity μ σ (periodVec μ σ γ κ) γ κ :
                XSpace (periodVec μ σ γ κ) →ₗ[ℝ] YSpace (periodVec μ σ γ κ)))
              (Submodule.span ℝ
                  {fderiv ℝ (linPParityEucl μ σ (periodVec μ σ γ κ)) (paramToPair.symm (γ, κ))
                    (EuclideanSpace.single 0 1) X} ⊔
                Submodule.span ℝ
                  {fderiv ℝ (linPParityEucl μ σ (periodVec μ σ γ κ)) (paramToPair.symm (γ, κ))
                    (EuclideanSpace.single 1 1) X}) ∧
            Disjoint
              (Submodule.span ℝ
                {fderiv ℝ (linPParityEucl μ σ (periodVec μ σ γ κ)) (paramToPair.symm (γ, κ))
                  (EuclideanSpace.single 0 1) X})
              (Submodule.span ℝ
                {fderiv ℝ (linPParityEucl μ σ (periodVec μ σ γ κ)) (paramToPair.symm (γ, κ))
                  (EuclideanSpace.single 1 1) X}) ∧
            iSupIndep
              ![Submodule.span ℝ
                  {fderiv ℝ (linPParityEucl μ σ (periodVec μ σ γ κ)) (paramToPair.symm (γ, κ))
                    (EuclideanSpace.single 0 1) X},
                Submodule.span ℝ
                  {fderiv ℝ (linPParityEucl μ σ (periodVec μ σ γ κ)) (paramToPair.symm (γ, κ))
                    (EuclideanSpace.single 1 1) X}] := by
  refine ⟨finrank_ker_linPParity hμ hσ h,
    ⟨isClosed_range_linPParity hμ hσ h, finrank_quotient_range_linPParity hμ hσ h⟩, ?_⟩
  intro X hX hX_ne
  rw [fderiv_linPParityEucl_single_zero, fderiv_linPParityEucl_single_one]
  exact ⟨isCompl_range_linPParity_span_opPs_opPt hμ hσ h hX hX_ne,
    disjoint_span_opPs_span_opPt hμ hσ h hX hX_ne,
    iSupIndep_span_opPs_opPt hμ hσ h hX hX_ne⟩

/-! ### 5. Isomorphism Outside the Symmetric Admissible Region -/

private def invOpQBar {μ σ : ℝ} (hσ : 0 < σ) {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    (γ κ : ℝ) : XBarSurf L →L[ℝ] XBarSurf L :=
  zeroMeanRealMultiplier L 3 3 (invQSymbol μ σ γ κ L)
    (invQBound_nonneg (μ := μ) hσ hL γ κ)
    (fun k _ ↦ invQSymbol_weight_bound (μ := μ) hσ hL γ κ k)
    (fun k _ ↦ invQSymbol_conj μ σ γ κ L k)

private lemma opQ_invOpQBar_of_notMem {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ}
    (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ) (w : XBarSurf L) :
    opQ μ σ L γ κ (invOpQBar (μ := μ) hσ hL γ κ w) = w := by
  classical
  apply Subtype.ext
  apply RealPeriodicBoxSobolev.coeff_injective
  ext k
  by_cases hk : k = 0
  · subst hk
    rw [opQ_coeff_zero, mem_zeroMeanSubmodule_iff.1 w.2]
  · have hq : qSymbol μ σ γ κ (latticeFreq L k) ≠ 0 :=
      qSymbol_ne_zero_of_not_mem_symmAdmissibleRegion hμ hσ hnot
        (latticeFreq_ne_zero_of_mode_ne_zero hL hk)
    rw [opQ_coeff_of_ne μ σ hL γ κ _ hk]
    change _ * (zeroMeanRealMultiplier L 3 3 (invQSymbol μ σ γ κ L) _ _ _ w :
        RealPeriodicBoxSobolev L 3).coeff k = _
    rw [zeroMeanRealMultiplier_coeff_of_ne _ _ _ _ _ _ _ w hk]
    dsimp only [invQSymbol]
    rw [ite_eq_right (not_or.mpr ⟨hk, hq⟩), ← _root_.mul_assoc,
      div_mul_div_cancel₀ (biharmonic_latticeFreq_ne_zero hL hk), div_self hq, one_mul]

private lemma invOpQBar_opQ_of_notMem {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ}
    (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ) (η : XBarSurf L) :
    invOpQBar (μ := μ) hσ hL γ κ (opQ μ σ L γ κ η) = η := by
  classical
  apply Subtype.ext
  apply RealPeriodicBoxSobolev.coeff_injective
  ext k
  by_cases hk : k = 0
  · subst hk
    change (zeroMeanRealMultiplier L 3 3 (invQSymbol μ σ γ κ L) _ _ _ (opQ μ σ L γ κ η) :
        RealPeriodicBoxSobolev L 3).coeff 0 = _
    rw [zeroMeanRealMultiplier_coeff, ite_eq_left rfl, MulZeroClass.zero_mul,
      mem_zeroMeanSubmodule_iff.1 η.2]
  · have hq : qSymbol μ σ γ κ (latticeFreq L k) ≠ 0 :=
      qSymbol_ne_zero_of_not_mem_symmAdmissibleRegion hμ hσ hnot
        (latticeFreq_ne_zero_of_mode_ne_zero hL hk)
    change (zeroMeanRealMultiplier L 3 3 (invQSymbol μ σ γ κ L) _ _ _ (opQ μ σ L γ κ η) :
        RealPeriodicBoxSobolev L 3).coeff k = _
    rw [zeroMeanRealMultiplier_coeff_of_ne _ _ _ _ _ _ _ _ hk,
      opQ_coeff_of_ne μ σ hL γ κ η hk]
    dsimp only [invQSymbol]
    rw [ite_eq_right (not_or.mpr ⟨hk, hq⟩), ← _root_.mul_assoc,
      div_mul_div_cancel₀ hq, div_self (biharmonic_latticeFreq_ne_zero hL hk), one_mul]

/-- Continuous linear equivalence $Q(\gamma, \kappa) : H^3_\bullet(\mathbb{T}^2_L)
\xrightarrow{\sim} H^3_\bullet(\mathbb{T}^2_L)$ when
$(\gamma, \kappa) \notin \mathfrak{E} \cup (-\mathfrak{E})$. -/
def opQEquivOfNotMem (μ σ : ℝ) (hμ : 0 < μ) (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ) :
    XBarSurf L ≃L[ℝ] XBarSurf L :=
  ContinuousLinearEquiv.equivOfInverse
    (opQ μ σ L γ κ)
    (invOpQBar (μ := μ) hσ hL γ κ)
    (invOpQBar_opQ_of_notMem hμ hσ hL hnot)
    (opQ_invOpQBar_of_notMem hμ hσ hL hnot)

/-- Forward evaluation of `opQEquivOfNotMem` agrees with `opQ`. -/
@[simp, grind =]
theorem opQEquivOfNotMem_apply (μ σ : ℝ) (hμ : 0 < μ) (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ)
    (η : XBarSurf L) :
    opQEquivOfNotMem μ σ hμ hσ hL hnot η = opQ μ σ L γ κ η := by
  rfl

/-- For $(\gamma, \kappa) \notin \mathfrak{E} \cup (-\mathfrak{E})$ and positive box periods
$L \in (\mathbb{R}^+)^2$, the reduced scalar operator
$Q(\gamma, \kappa) : H^3_\bullet(\mathbb{T}^2_L) \to H^3_\bullet(\mathbb{T}^2_L)$ is invertible as
a continuous linear map. -/
theorem isInvertible_opQ_of_not_mem_symmAdmissibleRegion {μ σ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {γ κ : ℝ} (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ) :
    (opQ μ σ L γ κ).IsInvertible :=
  ⟨opQEquivOfNotMem μ σ hμ hσ hL hnot, rfl⟩

private def invLinPBar {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) (γ κ : ℝ) : YBarSpace L →L[ℝ] XBarSpace L :=
  let etaMap : YBarSpace L →L[ℝ] XBarSurf L :=
    (invOpQBar (μ := μ) hσ hL γ κ).comp (opSBar μ L γ)
  let veloMap : YBarSpace L →L[ℝ] XBarVelo L :=
    (velocityRecoveryBar μ hμ L γ κ).comp
      (etaMap.prod (ContinuousLinearMap.id ℝ (YBarSpace L)))
  veloMap.prod etaMap

private lemma linP_invLinPBar_of_notMem {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ}
    (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ) (y : YBarSpace L) :
    linP μ σ L γ κ (invLinPBar hμ hσ hL γ κ y) = y := by
  rw [linP_eq_iff hμ hL]
  exact ⟨opQ_invOpQBar_of_notMem hμ hσ hL hnot (opSBar μ L γ y), rfl⟩

private lemma invLinPBar_linP_of_notMem {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ}
    (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ) (x : XBarSpace L) :
    invLinPBar hμ hσ hL γ κ (linP μ σ L γ κ x) = x := by
  obtain ⟨hQ, hv⟩ := (linP_eq_iff hμ hL (x := x) (y := linP μ σ L γ κ x)).1 rfl
  have hη : invOpQBar (μ := μ) hσ hL γ κ (opSBar μ L γ (linP μ σ L γ κ x)) = x.2 := by
    rw [← hQ, invOpQBar_opQ_of_notMem hμ hσ hL hnot]
  apply Prod.ext
  · change velocityRecoveryBar μ hμ L γ κ
        (invOpQBar (μ := μ) hσ hL γ κ (opSBar μ L γ (linP μ σ L γ κ x)),
          linP μ σ L γ κ x) = x.1
    rw [hη, ← hv]
  · exact hη

/-- Topological linear isomorphism $P(\gamma, \kappa) : \bar{\mathbf{X}}_L \xrightarrow{\sim}
\bar{\mathbf{Y}}_L$ on the full container spaces (without parity restrictions) when
$(\gamma, \kappa) \notin \mathfrak{E} \cup (-\mathfrak{E})$. -/
def linPEquivOfNotMem (μ σ : ℝ) (hμ : 0 < μ) (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ) :
    XBarSpace L ≃L[ℝ] YBarSpace L :=
  ContinuousLinearEquiv.equivOfInverse
    (linP μ σ L γ κ)
    (invLinPBar hμ hσ hL γ κ)
    (invLinPBar_linP_of_notMem hμ hσ hL hnot)
    (linP_invLinPBar_of_notMem hμ hσ hL hnot)

/-- Forward evaluation of `linPEquivOfNotMem` agrees with `linP`. -/
@[simp, grind =]
theorem linPEquivOfNotMem_apply (μ σ : ℝ) (hμ : 0 < μ) (hσ : 0 < σ) {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j) {γ κ : ℝ} (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ)
    (x : XBarSpace L) :
    linPEquivOfNotMem μ σ hμ hσ hL hnot x = linP μ σ L γ κ x := by
  rfl

/-- For $(\gamma, \kappa) \notin \mathfrak{E} \cup (-\mathfrak{E})$ and positive box periods
$L \in (\mathbb{R}^+)^2$, the linearized shallow-water operator
$P(\gamma, \kappa) : \bar{\mathbf{X}}_L \to \bar{\mathbf{Y}}_L$ is invertible as a continuous
linear map. -/
theorem isInvertible_linP_of_not_mem_symmAdmissibleRegion {μ σ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) {L : Fin 2 → ℝ} (hL : ∀ j : Fin 2, 0 < L j)
    {γ κ : ℝ} (hnot : (γ, κ) ∉ symmAdmissibleRegion μ σ) :
    (linP μ σ L γ κ).IsInvertible :=
  ⟨linPEquivOfNotMem μ σ hμ hσ hL hnot, rfl⟩

end

end Papers.arxiv_2407_03478

end
