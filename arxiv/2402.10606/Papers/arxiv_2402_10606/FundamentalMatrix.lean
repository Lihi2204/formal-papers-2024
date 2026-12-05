module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On the spectrum of
   $2\times 2$ Dirac operator with degenerate boundary conditions", arXiv:2402.10606,
   https://arxiv.org/abs/2402.10606. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2402_10606.Operator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fundamental Solution Matrix for the $2 \times 2$ Dirac System

Constructs Carathéodory solutions on $[0, \pi]$ anchored at an arbitrary interior or boundary point
$t_0 \in [0, \pi]$ via forward and backward $L^1$-Carathéodory flows from
`PaperLib.Analysis.ODE.Caratheodory`, defines the fundamental solution matrices
$E(x, \lambda)$ (anchored at $\pi/2$) and $\tilde{E}(x, \lambda)$ (anchored at $0$) for the Dirac
system `(1)`/`(6)` with $p, q \in L^1(0, \pi)$, proves Liouville's determinant identity
$\det E(x, \lambda) = 1$ (equation `(8)`), establishes Cauchy uniqueness and basis expansion of
homogeneous solutions, and provides affine inhomogeneous solutions with quantitative $L^1$-Grönwall
bounds.

## Main declarations

* `Papers.arxiv_2402_10606.diracCoeffCLM`: the linear Carathéodory vector field of `(6)`.
* `Papers.arxiv_2402_10606.diracIVPSol`, `Papers.arxiv_2402_10606.diracFundMatAt`,
  `Papers.arxiv_2402_10606.diracFundMatrix`, `Papers.arxiv_2402_10606.diracFundMatrixZero`:
  anchored IVP solutions, $E(x, \lambda)$ at $\pi/2$, and $\tilde{E}(x, \lambda)$ at $0$.
* `Papers.arxiv_2402_10606.det_diracFundMatAt`: $\det E(x, \lambda; t_0) = 1$ on $[0, \pi]$.
* `Papers.arxiv_2402_10606.eqOn_diracFundMatAt_mulVec_of_sol`: unique expansion of homogeneous
  $W_1^1[0, \pi]$ solutions in terms of columns of the fundamental matrix.
* `Papers.arxiv_2402_10606.diracInhomSol`, `Papers.arxiv_2402_10606.norm_diracInhomSol_le`:
  inhomogeneous Carathéodory solutions and $L^1$-Grönwall a priori bounds.

## Source correspondence

* `main.tex` (`arXiv:2402.10606`), Section 2 & Remark 2:
  scalar system `(6)`, fundamental matrix `(7)` with $E(\pi/2, \lambda) = I$, determinant identity
  `(8)`, Cauchy uniqueness, and $\tilde{E}(x, \lambda)$ with $\tilde{E}(0, \lambda) = I$.

## Formalization Notes

None in the construction of $E(x, \lambda)$ and equation `(8)`.
-/

public section

namespace Papers.arxiv_2402_10606

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Subinterval Carathéodory restriction and anchored gluing -/

section AnchoredCaratheodory

variable {E : Type*} [NormedAddCommGroup E]

private lemma isCaratheodoryLipschitzOn_subset {f : ℝ → E → E} {a b c d : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f a b k) (hcd : c ≤ d)
    (hsub : Icc c d ⊆ Icc a b) :
    ODE.IsCaratheodoryLipschitzOn f c d k :=
  ⟨hcd, hf.integrableOn_bound.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_nonneg,
    fun x ↦ (hf.aestronglyMeasurable x).mono_set hsub,
    hf.integrableOn_zero.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_lipschitz⟩

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Global Carathéodory solution on `[0, \pi]` anchored at `t₀ ∈ [0, \pi]`, obtained by gluing
the backward Carathéodory solution on `[0, t₀]` and the forward solution on `[t₀, \pi]`. -/
noncomputable def anchorCaratheodorySol {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 Real.pi)
    (x₀ : E) (t : ℝ) : E :=
  if t ≤ t₀ then
    (isCaratheodoryLipschitzOn_subset hf ht₀.1 (Icc_subset_Icc_right ht₀.2)).backwardSol x₀ t
  else
    (isCaratheodoryLipschitzOn_subset hf ht₀.2 (Icc_subset_Icc_left ht₀.1)).forwardSol x₀ t

private lemma anchorCaratheodorySol_eq_backward {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi)
    (x₀ : E) {t : ℝ} (ht : t ≤ t₀) :
    anchorCaratheodorySol hf t₀ ht₀ x₀ t =
      (isCaratheodoryLipschitzOn_subset hf ht₀.1 (Icc_subset_Icc_right ht₀.2)).backwardSol
        x₀ t := by
  simp only [anchorCaratheodorySol, ht, ↓reduceIte]

private lemma anchorCaratheodorySol_eq_forward {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi)
    (x₀ : E) {t : ℝ} (ht : t₀ ≤ t) :
    anchorCaratheodorySol hf t₀ ht₀ x₀ t =
      (isCaratheodoryLipschitzOn_subset hf ht₀.2 (Icc_subset_Icc_left ht₀.1)).forwardSol
        x₀ t := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp only [anchorCaratheodorySol, le_refl, ↓reduceIte]
    rw [ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal,
      ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]
  · simp only [anchorCaratheodorySol, not_le.mpr hlt, ↓reduceIte]

@[simp]
theorem anchorCaratheodorySol_at {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi)
    (x₀ : E) :
    anchorCaratheodorySol hf t₀ ht₀ x₀ t₀ = x₀ := by
  rw [anchorCaratheodorySol_eq_backward hf ht₀ x₀ le_rfl,
    ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal]

theorem continuousOn_anchorCaratheodorySol {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi)
    (x₀ : E) :
    ContinuousOn (anchorCaratheodorySol hf t₀ ht₀ x₀) (Icc 0 Real.pi) := by
  have hleft : ContinuousOn (anchorCaratheodorySol hf t₀ ht₀ x₀) (Icc 0 t₀) := by
    refine ((isCaratheodoryLipschitzOn_subset hf ht₀.1
      (Icc_subset_Icc_right ht₀.2)).continuousOn_backwardSol x₀).congr fun t ht ↦ ?_
    exact anchorCaratheodorySol_eq_backward hf ht₀ x₀ ht.2
  have hright : ContinuousOn (anchorCaratheodorySol hf t₀ ht₀ x₀) (Icc t₀ Real.pi) := by
    refine ((isCaratheodoryLipschitzOn_subset hf ht₀.2
      (Icc_subset_Icc_left ht₀.1)).continuousOn_forwardSol x₀).congr fun t ht ↦ ?_
    exact anchorCaratheodorySol_eq_forward hf ht₀ x₀ ht.1
  have hunion : Icc 0 t₀ ∪ Icc t₀ Real.pi = Icc 0 Real.pi :=
    Icc_union_Icc_eq_Icc ht₀.1 ht₀.2
  rw [← hunion]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

theorem anchorCaratheodorySol_eq_add_intervalIntegral {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi)
    (x₀ : E) :
    ∀ t ∈ Icc 0 Real.pi,
      anchorCaratheodorySol hf t₀ ht₀ x₀ t =
        x₀ + ∫ s in t₀..t, f s (anchorCaratheodorySol hf t₀ ht₀ x₀ s) := by
  have _ := hf.integrableOn_comp (continuousOn_anchorCaratheodorySol hf ht₀ x₀)
  intro t ht
  rcases le_total t t₀ with htt₀ | ht₀t
  · have hb := (isCaratheodoryLipschitzOn_subset hf ht₀.1
      (Icc_subset_Icc_right ht₀.2)).backwardSol_eq_sub_intervalIntegral x₀ t ⟨ht.1, htt₀⟩
    rw [anchorCaratheodorySol_eq_backward hf ht₀ x₀ htt₀, hb, sub_eq_add_neg,
      ← intervalIntegral.integral_symm]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_le : s ≤ t₀ := by
      rw [uIcc_comm, uIcc_of_le htt₀] at hs
      exact hs.2
    rw [anchorCaratheodorySol_eq_backward hf ht₀ x₀ hs_le]
  · have hfwd := (isCaratheodoryLipschitzOn_subset hf ht₀.2
      (Icc_subset_Icc_left ht₀.1)).forwardSol_eq_add_intervalIntegral x₀ t ⟨ht₀t, ht.2⟩
    rw [anchorCaratheodorySol_eq_forward hf ht₀ x₀ ht₀t, hfwd]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_ge : t₀ ≤ s := by
      rw [uIcc_of_le ht₀t] at hs
      exact hs.1
    rw [anchorCaratheodorySol_eq_forward hf ht₀ x₀ hs_ge]

theorem absolutelyContinuousOnInterval_anchorCaratheodorySol {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi)
    (x₀ : E) :
    AbsolutelyContinuousOnInterval (anchorCaratheodorySol hf t₀ ht₀ x₀) 0 Real.pi := by
  have hcomp := hf.integrableOn_comp (continuousOn_anchorCaratheodorySol hf ht₀ x₀)
  have hi : IntervalIntegrable (fun s ↦ f s (anchorCaratheodorySol hf t₀ ht₀ x₀ s))
      volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr hcomp
  have hac : AbsolutelyContinuousOnInterval
      (fun t ↦ x₀ + ∫ s in t₀..t, f s (anchorCaratheodorySol hf t₀ ht₀ x₀ s)) 0 Real.pi :=
    ((LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hi.absolutelyContinuousOnInterval_intervalIntegral' (uIcc_of_le Real.pi_pos.le ▸ ht₀))
  refine hac.congr fun t ht ↦ ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  exact (anchorCaratheodorySol_eq_add_intervalIntegral hf ht₀ x₀ t ht).symm

theorem ae_hasDerivAt_anchorCaratheodorySol {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi)
    (x₀ : E) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt (anchorCaratheodorySol hf t₀ ht₀ x₀)
        (f t (anchorCaratheodorySol hf t₀ ht₀ x₀ t)) t := by
  have hcomp := hf.integrableOn_comp (continuousOn_anchorCaratheodorySol hf ht₀ x₀)
  have hi : IntervalIntegrable (fun s ↦ f s (anchorCaratheodorySol hf t₀ ht₀ x₀ s))
      volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr hcomp
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht htIoo
  have hsub := ht (uIcc_of_le Real.pi_pos.le ▸ Ioo_subset_Icc_self htIoo) t₀
    (uIcc_of_le Real.pi_pos.le ▸ ht₀)
  refine (hsub.const_add x₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with u hu
  exact anchorCaratheodorySol_eq_add_intervalIntegral hf ht₀ x₀ u (Ioo_subset_Icc_self hu)

theorem eqOn_anchorCaratheodorySol_of_eq_add_intervalIntegral {f : ℝ → E → E} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi)
    {x₀ : E} {y : ℝ → E} (hy : ContinuousOn y (Icc 0 Real.pi))
    (hsol : ∀ t ∈ Icc 0 Real.pi, y t = x₀ + ∫ s in t₀..t, f s (y s)) :
    EqOn y (anchorCaratheodorySol hf t₀ ht₀ x₀) (Icc 0 Real.pi) := by
  intro t ht
  rcases le_total t t₀ with htt₀ | ht₀t
  · have hb := (isCaratheodoryLipschitzOn_subset hf ht₀.1
      (Icc_subset_Icc_right ht₀.2)).eqOn_backwardSol_of_eq_sub_intervalIntegral
      (hy.mono (Icc_subset_Icc_right ht₀.2)) fun r hr ↦ by
        rw [hsol r ⟨hr.1, hr.2.trans ht₀.2⟩, intervalIntegral.integral_symm r t₀,
          ← sub_eq_add_neg]
    rw [anchorCaratheodorySol_eq_backward hf ht₀ x₀ htt₀]
    exact hb ⟨ht.1, htt₀⟩
  · have hfwd := (isCaratheodoryLipschitzOn_subset hf ht₀.2
      (Icc_subset_Icc_left ht₀.1)).eqOn_forwardSol_of_eq_add_intervalIntegral
      (hy.mono (Icc_subset_Icc_left ht₀.1)) fun r hr ↦
        hsol r ⟨ht₀.1.trans hr.1, hr.2⟩
    rw [anchorCaratheodorySol_eq_forward hf ht₀ x₀ ht₀t]
    exact hfwd ⟨ht₀t, ht.2⟩

theorem eqOn_anchorCaratheodorySol_of_ae_hasDerivAt [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {k : ℝ → ℝ} (hf : ODE.IsCaratheodoryLipschitzOn f 0 Real.pi k)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 Real.pi) {x₀ : E} {y : ℝ → E}
    (hy_ac : AbsolutelyContinuousOnInterval y 0 Real.pi) (hyt₀ : y t₀ = x₀)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), HasDerivAt y (f t (y t)) t) :
    EqOn y (anchorCaratheodorySol hf t₀ ht₀ x₀) (Icc 0 Real.pi) := by
  have hy_cont : ContinuousOn y (Icc 0 Real.pi) := uIcc_of_le Real.pi_pos.le ▸ hy_ac.continuousOn
  refine eqOn_anchorCaratheodorySol_of_eq_add_intervalIntegral hf ht₀ hy_cont fun t ht ↦ ?_
  have hsub : uIcc t₀ t ⊆ uIcc 0 Real.pi := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact uIcc_subset_Icc ht₀ ht
  have hV : ∀ᵐ r, r ∈ uIoc t₀ t → HasDerivAt y (f r (y r)) r := by
    have hIoc : uIoc t₀ t ⊆ Ioo 0 Real.pi ∪ ({0, Real.pi} : Set ℝ) := by
      intro r hr
      have hrIcc : r ∈ Icc 0 Real.pi := uIcc_subset_Icc ht₀ ht (Ioc_subset_Icc_self hr)
      rcases eq_or_ne r 0 with rfl | hr0
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_ne r Real.pi with rfl | hrpi
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨lt_of_le_of_ne hrIcc.1 hr0.symm, lt_of_le_of_ne hrIcc.2 hrpi⟩
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hderiv
    have h2 : ∀ᵐ r : ℝ, r ∉ ({0, Real.pi} : Set ℝ) := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact Set.Finite.measure_zero (by simp) volume
    filter_upwards [h1, h2] with r hr1 hr2 hrIoc
    rcases hIoc hrIoc with h | h
    · exact hr1 h
    · exact absurd h hr2
  have hint := (hy_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hV
  rw [hint, hyt₀]
  abel

end AnchoredCaratheodory

/-! ### 2. Linear Carathéodory field for the Dirac system -/

section DiracODE

private noncomputable def basisElemLM (i j : Fin 2) (c : ℂ) : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) where
  toFun v :=
    match i, j with
    | 0, 0 => (c * v.1, 0)
    | 0, 1 => (c * v.2, 0)
    | 1, 0 => (0, c * v.1)
    | 1, 1 => (0, c * v.2)
  map_add' u v := by fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' r v := by
    fin_cases i <;> fin_cases j <;> ext <;> simp [Complex.real_smul] <;> ring

private lemma basisElemLM_bound (i j : Fin 2) (c : ℂ) (v : ℂ × ℂ) :
    ‖basisElemLM i j c v‖ ≤ ‖c‖ * ‖v‖ := by
  fin_cases i <;> fin_cases j <;>
    simp only [basisElemLM, LinearMap.coe_mk, AddHom.coe_mk, Prod.norm_mk, norm_zero, norm_mul]
  · exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg c))
      (mul_nonneg (norm_nonneg c) (norm_nonneg _))
  · exact max_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg c))
      (mul_nonneg (norm_nonneg c) (norm_nonneg _))
  · exact max_le (mul_nonneg (norm_nonneg c) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg c))
  · exact max_le (mul_nonneg (norm_nonneg c) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg c))

private noncomputable def basisElemCLM (i j : Fin 2) :
    ℂ →L[ℝ] ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ (basisElemLM i j c).mkContinuous ‖c‖ (basisElemLM_bound i j c)
      map_add' := fun c₁ c₂ ↦ by
        ext v <;> fin_cases i <;> fin_cases j <;> simp [basisElemLM, add_mul]
      map_smul' := fun r c ↦ by
        ext v <;> fin_cases i <;> fin_cases j <;>
          simp [basisElemLM, Complex.real_smul, mul_assoc] }
    1 fun c ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg c) (basisElemLM_bound i j c)

/-- Coefficient operator `diracCoeffCLM p q lam x : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)` representing the
first-order Dirac system $\mathbf{y}' = M(x, \lambda) \mathbf{y}$, i.e.,
$(y_1', y_2') = (q y_1 - (\lambda + p) y_2,\; (\lambda - p) y_1 - q y_2)$. -/
noncomputable def diracCoeffCLM (p q : ℝ → ℂ) (lam : ℂ) (x : ℝ) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  basisElemCLM 0 0 (q x) - basisElemCLM 0 1 (lam + p x) +
    basisElemCLM 1 0 (lam - p x) - basisElemCLM 1 1 (q x)

@[simp]
theorem diracCoeffCLM_apply (p q : ℝ → ℂ) (lam : ℂ) (x : ℝ) (v : ℂ × ℂ) :
    diracCoeffCLM p q lam x v =
      (q x * v.1 - (lam + p x) * v.2, (lam - p x) * v.1 - q x * v.2) := by
  simp only [diracCoeffCLM, sub_apply, add_apply, basisElemCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, basisElemLM]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring

private lemma integrableOn_Ioo_iff_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    IntegrableOn f (Ioo 0 Real.pi) ↔ IntegrableOn f (Icc 0 Real.pi) := by
  simp only [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma aestronglyMeasurable_diracCoeffCLM {p q : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi)) :
    AEStronglyMeasurable (diracCoeffCLM p q lam) (volume.restrict (Icc 0 Real.pi)) := by
  have hp' := (integrableOn_Ioo_iff_Icc.mp hp).aestronglyMeasurable
  have hq' := (integrableOn_Ioo_iff_Icc.mp hq).aestronglyMeasurable
  have hc : AEStronglyMeasurable (fun _ : ℝ ↦ lam) (volume.restrict (Icc 0 Real.pi)) :=
    aestronglyMeasurable_const
  have h1 := (basisElemCLM 0 0).continuous.comp_aestronglyMeasurable hq'
  have h2 := (basisElemCLM 0 1).continuous.comp_aestronglyMeasurable (hc.add hp')
  have h3 := (basisElemCLM 1 0).continuous.comp_aestronglyMeasurable (hc.sub hp')
  have h4 := (basisElemCLM 1 1).continuous.comp_aestronglyMeasurable hq'
  exact ((h1.sub h2).add h3).sub h4

private lemma integrableOn_norm_diracCoeffCLM {p q : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi)) :
    IntegrableOn (fun t ↦ ‖diracCoeffCLM p q lam t‖) (Icc 0 Real.pi) := by
  have hp' := integrableOn_Ioo_iff_Icc.mp hp
  have hq' := integrableOn_Ioo_iff_Icc.mp hq
  have hconst : IntegrableOn (fun _ : ℝ ↦ ‖lam‖) (Icc 0 Real.pi) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hdom : IntegrableOn
      (fun t ↦ ‖q t‖ + (‖lam‖ + ‖p t‖) + (‖lam‖ + ‖p t‖) + ‖q t‖) (Icc 0 Real.pi) :=
    ((hq'.norm.add (hconst.add hp'.norm)).add (hconst.add hp'.norm)).add hq'.norm
  refine hdom.mono' (aestronglyMeasurable_diracCoeffCLM lam hp hq).norm ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hb (i j : Fin 2) (c : ℂ) : ‖basisElemCLM i j c‖ ≤ ‖c‖ := by
    simp only [basisElemCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg c) (basisElemLM_bound i j c)
  calc ‖diracCoeffCLM p q lam t‖
    _ ≤ ‖basisElemCLM 0 0 (q t) - basisElemCLM 0 1 (lam + p t) +
          basisElemCLM 1 0 (lam - p t)‖ + ‖basisElemCLM 1 1 (q t)‖ := norm_sub_le _ _
    _ ≤ ‖basisElemCLM 0 0 (q t) - basisElemCLM 0 1 (lam + p t)‖ +
          ‖basisElemCLM 1 0 (lam - p t)‖ + ‖basisElemCLM 1 1 (q t)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖basisElemCLM 0 0 (q t)‖ + ‖basisElemCLM 0 1 (lam + p t)‖ +
          ‖basisElemCLM 1 0 (lam - p t)‖ + ‖basisElemCLM 1 1 (q t)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖q t‖ + ‖lam + p t‖ + ‖lam - p t‖ + ‖q t‖ := by
        gcongr <;> exact hb _ _ _
    _ ≤ ‖q t‖ + (‖lam‖ + ‖p t‖) + (‖lam‖ + ‖p t‖) + ‖q t‖ := by
        gcongr
        · exact norm_add_le _ _
        · exact norm_sub_le _ _

theorem isCaratheodoryLipschitzOn_dirac {p q f₁ f₂ : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi)) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t v ↦ diracCoeffCLM p q lam t v + (f₂ t, -f₁ t)) 0 Real.pi
      (fun t ↦ ‖diracCoeffCLM p q lam t‖) := by
  have hg : IntegrableOn (fun t : ℝ ↦ (f₂ t, -f₁ t)) (Icc 0 Real.pi) :=
    (integrableOn_Ioo_iff_Icc.mp hf₂).prodMk (integrableOn_Ioo_iff_Icc.mp hf₁).neg
  exact ODE.isCaratheodoryLipschitzOn_linear Real.pi_pos.le
    (aestronglyMeasurable_diracCoeffCLM lam hp hq)
    (integrableOn_norm_diracCoeffCLM lam hp hq) hg

/-! ### 3. Fundamental solution matrices and Liouville determinant formula -/

/-- Solution of the homogeneous Dirac Cauchy problem
$B \mathbf{y}' + V \mathbf{y} = \lambda \mathbf{y}$ on `[0, \pi]` with initial data `v₀` at
`t₀ ∈ [0, \pi]`. Returns `0` outside hypotheses. -/
noncomputable def diracIVPSol (p q : ℝ → ℂ) (lam : ℂ) (t₀ : ℝ) (v₀ : ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  by classical exact
    if h : IntegrableOn p (Ioo 0 Real.pi) ∧ IntegrableOn q (Ioo 0 Real.pi) ∧ t₀ ∈ Icc 0 Real.pi
    then anchorCaratheodorySol (isCaratheodoryLipschitzOn_dirac lam h.1 h.2.1
      integrableOn_zero integrableOn_zero) t₀ h.2.2 v₀ x
    else 0

theorem diracIVPSol_eq {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) (v₀ : ℂ × ℂ) (x : ℝ) :
    diracIVPSol p q lam t₀ v₀ x =
      anchorCaratheodorySol (isCaratheodoryLipschitzOn_dirac lam hp hq
        integrableOn_zero integrableOn_zero) t₀ ht₀ v₀ x := by
  classical
  rw [diracIVPSol]
  split_ifs with h
  · rfl
  · exact absurd ⟨hp, hq, ht₀⟩ h

@[simp]
theorem diracIVPSol_at {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) (v₀ : ℂ × ℂ) :
    diracIVPSol p q lam t₀ v₀ t₀ = v₀ := by
  rw [diracIVPSol_eq lam hp hq ht₀, anchorCaratheodorySol_at]

theorem isW11OnIcc_diracIVPSol_fst {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) (v₀ : ℂ × ℂ) :
    IsW11OnIcc (fun x ↦ (diracIVPSol p q lam t₀ v₀ x).1) := by
  have hac := absolutelyContinuousOnInterval_anchorCaratheodorySol
    (isCaratheodoryLipschitzOn_dirac lam hp hq integrableOn_zero integrableOn_zero) ht₀ v₀
  have hL : LipschitzWith 1 (fun z : ℂ × ℂ ↦ z.1) := LipschitzWith.prod_fst
  refine (hL.comp_absolutelyContinuousOnInterval hac).congr fun x _ ↦ ?_
  simp only [Function.comp_apply, diracIVPSol_eq lam hp hq ht₀]

theorem isW11OnIcc_diracIVPSol_snd {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) (v₀ : ℂ × ℂ) :
    IsW11OnIcc (fun x ↦ (diracIVPSol p q lam t₀ v₀ x).2) := by
  have hac := absolutelyContinuousOnInterval_anchorCaratheodorySol
    (isCaratheodoryLipschitzOn_dirac lam hp hq integrableOn_zero integrableOn_zero) ht₀ v₀
  have hL : LipschitzWith 1 (fun z : ℂ × ℂ ↦ z.2) := LipschitzWith.prod_snd
  refine (hL.comp_absolutelyContinuousOnInterval hac).congr fun x _ ↦ ?_
  simp only [Function.comp_apply, diracIVPSol_eq lam hp hq ht₀]

theorem ae_hasDerivAt_diracIVPSol {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) (v₀ : ℂ × ℂ) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt (fun t ↦ (diracIVPSol p q lam t₀ v₀ t).1)
        (q x * (diracIVPSol p q lam t₀ v₀ x).1 -
          (lam + p x) * (diracIVPSol p q lam t₀ v₀ x).2) x ∧
      HasDerivAt (fun t ↦ (diracIVPSol p q lam t₀ v₀ t).2)
        ((lam - p x) * (diracIVPSol p q lam t₀ v₀ x).1 -
          q x * (diracIVPSol p q lam t₀ v₀ x).2) x := by
  have hd := ae_hasDerivAt_anchorCaratheodorySol
    (isCaratheodoryLipschitzOn_dirac lam hp hq integrableOn_zero integrableOn_zero) ht₀ v₀
  filter_upwards [hd] with x hx
  have hx1 : HasDerivAt (fun t ↦ (diracIVPSol p q lam t₀ v₀ t).1)
      ((diracCoeffCLM p q lam x (diracIVPSol p q lam t₀ v₀ x) + (0, -0)).1) x := by
    have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hx
    rw [← diracIVPSol_eq lam hp hq ht₀] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_def, ContinuousLinearMap.coe_fst', diracIVPSol_eq lam hp hq ht₀])
  have hx2 : HasDerivAt (fun t ↦ (diracIVPSol p q lam t₀ v₀ t).2)
      ((diracCoeffCLM p q lam x (diracIVPSol p q lam t₀ v₀ x) + (0, -0)).2) x := by
    have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hx
    rw [← diracIVPSol_eq lam hp hq ht₀] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_def, ContinuousLinearMap.coe_snd', diracIVPSol_eq lam hp hq ht₀])
  simp only [diracCoeffCLM_apply, Prod.mk_add_mk] at hx1 hx2
  refine ⟨?_, ?_⟩
  · refine hx1.congr_deriv ?_; ring
  · refine hx2.congr_deriv ?_; ring

/-- Uniqueness on `[0, \pi]` of $W_1^1[0, \pi]$ homogeneous solutions of `(6)` with specified
initial value at `t₀ ∈ [0, \pi]`. -/
theorem eqOn_diracIVPSol_of_sol {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) {y₁ y₂ : ℝ → ℂ} (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂)
    (hode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt y₁ (q x * y₁ x - (lam + p x) * y₂ x) x ∧
      HasDerivAt y₂ ((lam - p x) * y₁ x - q x * y₂ x) x) :
    EqOn (fun x ↦ (y₁ x, y₂ x))
      (diracIVPSol p q lam t₀ (y₁ t₀, y₂ t₀)) (Icc 0 Real.pi) := by
  have hy_ac : AbsolutelyContinuousOnInterval (fun x ↦ (y₁ x, y₂ x)) 0 Real.pi :=
    AbsolutelyContinuousOnInterval.prodMk ((isW11OnIcc_iff y₁).mp hy₁)
      ((isW11OnIcc_iff y₂).mp hy₂)
  have hd : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt (fun x ↦ (y₁ x, y₂ x))
        (diracCoeffCLM p q lam x (y₁ x, y₂ x) + (0, -0)) x := by
    filter_upwards [hode] with x ⟨h1, h2⟩
    simpa only [diracCoeffCLM_apply, neg_zero, Prod.mk_add_mk, add_zero] using h1.prodMk h2
  have heq := eqOn_anchorCaratheodorySol_of_ae_hasDerivAt
    (isCaratheodoryLipschitzOn_dirac lam hp hq integrableOn_zero integrableOn_zero)
    ht₀ hy_ac rfl hd
  intro x hx
  rw [diracIVPSol_eq lam hp hq ht₀]
  exact heq hx

/-- Fundamental solution matrix $E(x, \lambda; t_0)$ anchored at `t₀ ∈ [0, \pi]` with
$E(t_0, \lambda; t_0) = I$. -/
@[expose] noncomputable def diracFundMatAt (p q : ℝ → ℂ) (lam : ℂ) (t₀ x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (diracIVPSol p q lam t₀ (1, 0) x).1
    | 0, 1 => (diracIVPSol p q lam t₀ (0, 1) x).1
    | 1, 0 => (diracIVPSol p q lam t₀ (1, 0) x).2
    | 1, 1 => (diracIVPSol p q lam t₀ (0, 1) x).2

/-- Fundamental solution matrix $E(x, \lambda)$ anchored at $\pi/2$ with
$E(\pi/2, \lambda) = I$ (equation `(7)` of the source paper). -/
@[expose] noncomputable def diracFundMatrix (p q : ℝ → ℂ) (lam : ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  diracFundMatAt p q lam (Real.pi / 2) x

/-- Fundamental solution matrix $\tilde{E}(x, \lambda)$ anchored at $0$ with
$\tilde{E}(0, \lambda) = I$ (Remark 2 of the source paper). -/
@[expose] noncomputable def diracFundMatrixZero (p q : ℝ → ℂ) (lam : ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  diracFundMatAt p q lam 0 x

theorem diracFundMatAt_def (p q : ℝ → ℂ) (lam : ℂ) (t₀ x : ℝ) :
    diracFundMatAt p q lam t₀ x =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (diracIVPSol p q lam t₀ (1, 0) x).1
        | 0, 1 => (diracIVPSol p q lam t₀ (0, 1) x).1
        | 1, 0 => (diracIVPSol p q lam t₀ (1, 0) x).2
        | 1, 1 => (diracIVPSol p q lam t₀ (0, 1) x).2 := rfl

theorem diracFundMatrix_def (p q : ℝ → ℂ) (lam : ℂ) (x : ℝ) :
    diracFundMatrix p q lam x = diracFundMatAt p q lam (Real.pi / 2) x := rfl

theorem diracFundMatrixZero_def (p q : ℝ → ℂ) (lam : ℂ) (x : ℝ) :
    diracFundMatrixZero p q lam x = diracFundMatAt p q lam 0 x := rfl

theorem half_pi_mem_Icc : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

@[simp]
theorem diracFundMatAt_anchor {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) :
    diracFundMatAt p q lam t₀ t₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracFundMatAt, diracIVPSol_at lam hp hq ht₀]

@[simp]
theorem diracFundMatrix_half_pi {p q : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi)) :
    diracFundMatrix p q lam (Real.pi / 2) = 1 :=
  diracFundMatAt_anchor lam hp hq half_pi_mem_Icc

@[simp]
theorem diracFundMatrixZero_zero {p q : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi)) :
    diracFundMatrixZero p q lam 0 = 1 :=
  diracFundMatAt_anchor lam hp hq (left_mem_Icc.mpr Real.pi_pos.le)

theorem isW11OnIcc_diracFundMatAt {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) (i j : Fin 2) :
    IsW11OnIcc (fun x ↦ diracFundMatAt p q lam t₀ x i j) := by
  fin_cases i <;> fin_cases j <;> dsimp only [diracFundMatAt, Matrix.of_apply]
  · exact isW11OnIcc_diracIVPSol_fst lam hp hq ht₀ (1, 0)
  · exact isW11OnIcc_diracIVPSol_fst lam hp hq ht₀ (0, 1)
  · exact isW11OnIcc_diracIVPSol_snd lam hp hq ht₀ (1, 0)
  · exact isW11OnIcc_diracIVPSol_snd lam hp hq ht₀ (0, 1)

theorem ae_hasDerivAt_diracFundMatAt {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      (HasDerivAt (fun t ↦ diracFundMatAt p q lam t₀ t 0 0)
        (q x * diracFundMatAt p q lam t₀ x 0 0 -
          (lam + p x) * diracFundMatAt p q lam t₀ x 1 0) x) ∧
      (HasDerivAt (fun t ↦ diracFundMatAt p q lam t₀ t 1 0)
        ((lam - p x) * diracFundMatAt p q lam t₀ x 0 0 -
          q x * diracFundMatAt p q lam t₀ x 1 0) x) ∧
      (HasDerivAt (fun t ↦ diracFundMatAt p q lam t₀ t 0 1)
        (q x * diracFundMatAt p q lam t₀ x 0 1 -
          (lam + p x) * diracFundMatAt p q lam t₀ x 1 1) x) ∧
      (HasDerivAt (fun t ↦ diracFundMatAt p q lam t₀ t 1 1)
        ((lam - p x) * diracFundMatAt p q lam t₀ x 0 1 -
          q x * diracFundMatAt p q lam t₀ x 1 1) x) := by
  have hc0 := ae_hasDerivAt_diracIVPSol lam hp hq ht₀ (1, 0)
  have hc1 := ae_hasDerivAt_diracIVPSol lam hp hq ht₀ (0, 1)
  filter_upwards [hc0, hc1] with x ⟨h00, h10⟩ ⟨h01, h11⟩
  exact ⟨h00, h10, h01, h11⟩

private lemma isW11OnIcc_mul {y z : ℝ → ℂ}
    (hy : IsW11OnIcc y) (hz : IsW11OnIcc z) :
    IsW11OnIcc (fun x ↦ y x * z x) := by
  have hyre : AbsolutelyContinuousOnInterval (fun x ↦ (y x).re) 0 Real.pi :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hy
  have hyim : AbsolutelyContinuousOnInterval (fun x ↦ (y x).im) 0 Real.pi :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hy
  have hzre : AbsolutelyContinuousOnInterval (fun x ↦ (z x).re) 0 Real.pi :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hz
  have hzim : AbsolutelyContinuousOnInterval (fun x ↦ (z x).im) 0 Real.pi :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hz
  have hre : AbsolutelyContinuousOnInterval (fun x ↦ (y x * z x).re) 0 Real.pi :=
    ((hyre.mul hzre).sub (hyim.mul hzim)).congr fun x _ ↦ (Complex.mul_re (y x) (z x)).symm
  have him : AbsolutelyContinuousOnInterval (fun x ↦ (y x * z x).im) 0 Real.pi :=
    ((hyre.mul hzim).add (hyim.mul hzre)).congr fun x _ ↦ (Complex.mul_im (y x) (z x)).symm
  refine (Complex.equivRealProdCLM.symm.toContinuousLinearMap.lipschitzWith
    |>.comp_absolutelyContinuousOnInterval (hre.prodMk him)).congr fun x _ ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]

/-- Liouville determinant identity `(8)`: $\det E(x, \lambda; t_0) = 1$ for all $x \in [0, \pi]$. -/
theorem det_diracFundMatAt {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    (diracFundMatAt p q lam t₀ x).det = 1 := by
  let d : ℝ → ℂ := fun t ↦ (diracFundMatAt p q lam t₀ t).det
  have hd_eq : d = fun t ↦
      diracFundMatAt p q lam t₀ t 0 0 * diracFundMatAt p q lam t₀ t 1 1 -
      diracFundMatAt p q lam t₀ t 0 1 * diracFundMatAt p q lam t₀ t 1 0 := by
    ext t; exact Matrix.det_fin_two _
  have hd_ac : AbsolutelyContinuousOnInterval d 0 Real.pi := by
    rw [hd_eq]
    exact (isW11OnIcc_mul (isW11OnIcc_diracFundMatAt lam hp hq ht₀ 0 0)
      (isW11OnIcc_diracFundMatAt lam hp hq ht₀ 1 1)).sub
      (isW11OnIcc_mul (isW11OnIcc_diracFundMatAt lam hp hq ht₀ 0 1)
      (isW11OnIcc_diracFundMatAt lam hp hq ht₀ 1 0))
  have hd_deriv : ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), HasDerivAt d 0 t := by
    filter_upwards [ae_hasDerivAt_diracFundMatAt lam hp hq ht₀] with t ⟨h00, h10, h01, h11⟩
    rw [hd_eq]
    refine ((h00.mul h11).sub (h01.mul h10)).congr_deriv ?_
    ring
  have hsub : uIcc t₀ x ⊆ uIcc 0 Real.pi := by
    rw [uIcc_of_le Real.pi_pos.le]; exact uIcc_subset_Icc ht₀ hx
  have hint : ∫ r in t₀..x, (0 : ℂ) = d x - d t₀ := by
    refine (hd_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt ?_
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hd_deriv
    have h2 : ∀ᵐ r : ℝ, r ∉ ({0, Real.pi} : Set ℝ) := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact Set.Finite.measure_zero (by simp) volume
    filter_upwards [h1, h2] with r hr1 hr2 hrIoc
    have hrIcc := uIcc_subset_Icc ht₀ hx (Ioc_subset_Icc_self hrIoc)
    exact hr1 ⟨lt_of_le_of_ne hrIcc.1 (fun h ↦ hr2 (by simp [h])),
      lt_of_le_of_ne hrIcc.2 (fun h ↦ hr2 (by simp [h]))⟩
  rw [intervalIntegral.integral_zero] at hint
  have hdt₀ : d t₀ = 1 := by
    change (diracFundMatAt p q lam t₀ t₀).det = 1
    rw [diracFundMatAt_anchor lam hp hq ht₀, Matrix.det_one]
  exact (sub_eq_zero.mp hint.symm).trans hdt₀

/-- Scalar determinant identity `(8)` for `diracFundMatrix` at any `x ∈ [0, \pi]`. -/
theorem det_diracFundMatrix {p q : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    diracFundMatrix p q lam x 0 0 * diracFundMatrix p q lam x 1 1 -
      diracFundMatrix p q lam x 0 1 * diracFundMatrix p q lam x 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact det_diracFundMatAt lam hp hq half_pi_mem_Icc hx

/-- Any linear combination of the columns of `diracFundMatAt` solves the homogeneous Dirac
Cauchy problem with initial value `(c₁, c₂)` at `t₀`. -/
theorem eqOn_diracFundMatAt_mulVec_of_sol {p q : ℝ → ℂ} (lam : ℂ) {t₀ : ℝ}
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (ht₀ : t₀ ∈ Icc 0 Real.pi) {y₁ y₂ : ℝ → ℂ} (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂)
    (hode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt y₁ (q x * y₁ x - (lam + p x) * y₂ x) x ∧
      HasDerivAt y₂ ((lam - p x) * y₁ x - q x * y₂ x) x) :
    ∀ x ∈ Icc 0 Real.pi,
      y₁ x = y₁ t₀ * diracFundMatAt p q lam t₀ x 0 0 +
        y₂ t₀ * diracFundMatAt p q lam t₀ x 0 1 ∧
      y₂ x = y₁ t₀ * diracFundMatAt p q lam t₀ x 1 0 +
        y₂ t₀ * diracFundMatAt p q lam t₀ x 1 1 := by
  let z₁ : ℝ → ℂ := fun x ↦
    y₁ t₀ * diracFundMatAt p q lam t₀ x 0 0 + y₂ t₀ * diracFundMatAt p q lam t₀ x 0 1
  let z₂ : ℝ → ℂ := fun x ↦
    y₁ t₀ * diracFundMatAt p q lam t₀ x 1 0 + y₂ t₀ * diracFundMatAt p q lam t₀ x 1 1
  have hz₁_ac : IsW11OnIcc z₁ :=
    ((isW11OnIcc_diracFundMatAt lam hp hq ht₀ 0 0).smul (y₁ t₀)).add
      ((isW11OnIcc_diracFundMatAt lam hp hq ht₀ 0 1).smul (y₂ t₀))
  have hz₂_ac : IsW11OnIcc z₂ :=
    ((isW11OnIcc_diracFundMatAt lam hp hq ht₀ 1 0).smul (y₁ t₀)).add
      ((isW11OnIcc_diracFundMatAt lam hp hq ht₀ 1 1).smul (y₂ t₀))
  have hz_ode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt z₁ (q x * z₁ x - (lam + p x) * z₂ x) x ∧
      HasDerivAt z₂ ((lam - p x) * z₁ x - q x * z₂ x) x := by
    filter_upwards [ae_hasDerivAt_diracFundMatAt lam hp hq ht₀] with x ⟨h00, h10, h01, h11⟩
    constructor
    · refine ((h00.const_mul (y₁ t₀)).add (h01.const_mul (y₂ t₀))).congr_deriv ?_
      dsimp only [z₁, z₂]; ring
    · refine ((h10.const_mul (y₁ t₀)).add (h11.const_mul (y₂ t₀))).congr_deriv ?_
      dsimp only [z₁, z₂]; ring
  have hzt₀ : (z₁ t₀, z₂ t₀) = (y₁ t₀, y₂ t₀) := by
    simp only [z₁, z₂, diracFundMatAt_anchor lam hp hq ht₀, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, zero_add]
  have hy_eq := eqOn_diracIVPSol_of_sol lam hp hq ht₀ hy₁ hy₂ hode
  have hz_eq := eqOn_diracIVPSol_of_sol lam hp hq ht₀ hz₁_ac hz₂_ac hz_ode
  intro x hx
  have h1 := hy_eq hx
  have h2 := hz_eq hx
  rw [hzt₀] at h2
  have h12 := h1.trans h2.symm
  exact ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩

/-! ### 4. Inhomogeneous Dirac solutions and $L^1$-Grönwall a priori bounds -/

/-- Particular solution on `[0, \pi]` of $(\lambda I - \mathbb{L}) \mathbf{y} = (f_1, f_2)$ with
vanishing initial data at $\pi/2$. -/
noncomputable def diracInhomSol (p q : ℝ → ℂ) (lam : ℂ) (f₁ f₂ : ℝ → ℂ) (x : ℝ) : ℂ × ℂ :=
  by classical exact
    if h : IntegrableOn p (Ioo 0 Real.pi) ∧ IntegrableOn q (Ioo 0 Real.pi) ∧
        IntegrableOn f₁ (Ioo 0 Real.pi) ∧ IntegrableOn f₂ (Ioo 0 Real.pi) then
      let hcar := isCaratheodoryLipschitzOn_dirac lam h.1 h.2.1 h.2.2.1 h.2.2.2
      anchorCaratheodorySol hcar (Real.pi / 2) half_pi_mem_Icc (0, 0) x
    else 0

theorem diracInhomSol_eq {p q f₁ f₂ : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi))
    (x : ℝ) :
    diracInhomSol p q lam f₁ f₂ x =
      anchorCaratheodorySol (isCaratheodoryLipschitzOn_dirac lam hp hq hf₁ hf₂)
        (Real.pi / 2) half_pi_mem_Icc (0, 0) x := by
  classical
  rw [diracInhomSol]
  split_ifs with h
  · rfl
  · exact absurd ⟨hp, hq, hf₁, hf₂⟩ h

theorem isW11OnIcc_diracInhomSol_fst {p q f₁ f₂ : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi)) :
    IsW11OnIcc (fun x ↦ (diracInhomSol p q lam f₁ f₂ x).1) := by
  have hac := absolutelyContinuousOnInterval_anchorCaratheodorySol
    (isCaratheodoryLipschitzOn_dirac lam hp hq hf₁ hf₂) half_pi_mem_Icc (0, 0)
  refine (LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hac).congr fun x _ ↦ ?_
  simp only [Function.comp_apply, diracInhomSol_eq lam hp hq hf₁ hf₂]

theorem isW11OnIcc_diracInhomSol_snd {p q f₁ f₂ : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi)) :
    IsW11OnIcc (fun x ↦ (diracInhomSol p q lam f₁ f₂ x).2) := by
  have hac := absolutelyContinuousOnInterval_anchorCaratheodorySol
    (isCaratheodoryLipschitzOn_dirac lam hp hq hf₁ hf₂) half_pi_mem_Icc (0, 0)
  refine (LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval hac).congr fun x _ ↦ ?_
  simp only [Function.comp_apply, diracInhomSol_eq lam hp hq hf₁ hf₂]

theorem ae_hasDerivAt_diracInhomSol {p q f₁ f₂ : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi)) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt (fun t ↦ (diracInhomSol p q lam f₁ f₂ t).1)
        (q x * (diracInhomSol p q lam f₁ f₂ x).1 -
          (lam + p x) * (diracInhomSol p q lam f₁ f₂ x).2 + f₂ x) x ∧
      HasDerivAt (fun t ↦ (diracInhomSol p q lam f₁ f₂ t).2)
        ((lam - p x) * (diracInhomSol p q lam f₁ f₂ x).1 -
          q x * (diracInhomSol p q lam f₁ f₂ x).2 - f₁ x) x := by
  have hd := ae_hasDerivAt_anchorCaratheodorySol
    (isCaratheodoryLipschitzOn_dirac lam hp hq hf₁ hf₂) half_pi_mem_Icc (0, 0)
  filter_upwards [hd] with x hx
  have hx1 : HasDerivAt (fun t ↦ (diracInhomSol p q lam f₁ f₂ t).1)
      ((diracCoeffCLM p q lam x (diracInhomSol p q lam f₁ f₂ x) + (f₂ x, -f₁ x)).1) x := by
    have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hx
    rw [← diracInhomSol_eq lam hp hq hf₁ hf₂] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_def, ContinuousLinearMap.coe_fst',
        diracInhomSol_eq lam hp hq hf₁ hf₂])
  have hx2 : HasDerivAt (fun t ↦ (diracInhomSol p q lam f₁ f₂ t).2)
      ((diracCoeffCLM p q lam x (diracInhomSol p q lam f₁ f₂ x) + (f₂ x, -f₁ x)).2) x := by
    have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hx
    rw [← diracInhomSol_eq lam hp hq hf₁ hf₂] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_def, ContinuousLinearMap.coe_snd',
        diracInhomSol_eq lam hp hq hf₁ hf₂])
  simp only [diracCoeffCLM_apply, Prod.mk_add_mk] at hx1 hx2
  refine ⟨?_, ?_⟩
  · refine hx1.congr_deriv ?_; ring
  · refine hx2.congr_deriv ?_; ring

/-- Pointwise $L^1$-Grönwall bound for `diracInhomSol` on `[0, \pi]` in terms of the $L^1$ norm
of `(f₁, f₂)`. -/
theorem norm_diracInhomSol_le {p q f₁ f₂ : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi))
    {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    ‖diracInhomSol p q lam f₁ f₂ x‖ ≤
      (∫ s in (0 : ℝ)..Real.pi, ‖(f₂ s, -f₁ s)‖) *
        Real.exp (∫ s in (0 : ℝ)..Real.pi, ‖diracCoeffCLM p q lam s‖) := by
  have hcar := isCaratheodoryLipschitzOn_dirac lam hp hq hf₁ hf₂
  have hcont := continuousOn_anchorCaratheodorySol hcar half_pi_mem_Icc (0, 0)
  have hnorm_int : IntegrableOn (fun s ↦ ‖(f₂ s, -f₁ s)‖) (Icc 0 Real.pi) :=
    ((integrableOn_Ioo_iff_Icc.mp hf₂).prodMk (integrableOn_Ioo_iff_Icc.mp hf₁).neg).norm
  have hnorm_ii : IntervalIntegrable (fun s ↦ ‖(f₂ s, -f₁ s)‖) volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr hnorm_int
  have hk_int : IntegrableOn (fun s ↦ ‖diracCoeffCLM p q lam s‖) (Icc 0 Real.pi) :=
    integrableOn_norm_diracCoeffCLM lam hp hq
  have hk_ii : IntervalIntegrable (fun s ↦ ‖diracCoeffCLM p q lam s‖) volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr hk_int
  have hsol_eq := anchorCaratheodorySol_eq_add_intervalIntegral hcar half_pi_mem_Icc (0, 0)
  rw [diracInhomSol_eq lam hp hq hf₁ hf₂]
  rcases le_total x (Real.pi / 2) with hx_le | hx_ge
  · have hsub : Icc 0 (Real.pi / 2) ⊆ Icc 0 Real.pi :=
      Icc_subset_Icc_right half_pi_mem_Icc.2
    have hcar_L := isCaratheodoryLipschitzOn_subset hcar half_pi_mem_Icc.1 hsub
    have hbound := ODE.norm_sub_le_of_eq_sub_intervalIntegral
      (f₂ := fun _ _ ↦ (0 : ℂ × ℂ)) (p₂ := fun _ ↦ (0 : ℂ × ℂ)) hcar_L
      (hcont.mono hsub) continuousOn_const integrableOn_zero
      (fun r hr ↦ by
        rw [anchorCaratheodorySol_at, hsol_eq r (hsub hr), sub_eq_add_neg,
          ← intervalIntegral.integral_symm])
      (fun _ _ ↦ by simp only [intervalIntegral.integral_zero, sub_zero]) x ⟨hx.1, hx_le⟩
    simp only [anchorCaratheodorySol_at, sub_zero, Prod.mk_zero_zero, norm_zero, zero_add] at hbound
    have hi1 : (∫ s in x..(Real.pi / 2), ‖(f₂ s, -f₁ s)‖) ≤
        ∫ s in (0 : ℝ)..Real.pi, ‖(f₂ s, -f₁ s)‖ :=
      intervalIntegral.integral_mono_interval hx.1 hx_le half_pi_mem_Icc.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ii
    have hi2 : Real.exp (∫ s in x..(Real.pi / 2), ‖diracCoeffCLM p q lam s‖) ≤
        Real.exp (∫ s in (0 : ℝ)..Real.pi, ‖diracCoeffCLM p q lam s‖) :=
      Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval hx.1 hx_le
        half_pi_mem_Icc.2 (Eventually.of_forall fun _ ↦ norm_nonneg _) hk_ii)
    have heq_f : (∫ s in x..(Real.pi / 2),
        ‖diracCoeffCLM p q lam s 0 + (f₂ s, -f₁ s)‖) =
        ∫ s in x..(Real.pi / 2), ‖(f₂ s, -f₁ s)‖ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [ContinuousLinearMap.map_zero, zero_add]
    rw [heq_f] at hbound
    exact hbound.trans (mul_le_mul hi1 hi2 (Real.exp_nonneg _)
      (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ norm_nonneg _))
  · have hsub : Icc (Real.pi / 2) Real.pi ⊆ Icc 0 Real.pi :=
      Icc_subset_Icc_left half_pi_mem_Icc.1
    have hcar_R := isCaratheodoryLipschitzOn_subset hcar half_pi_mem_Icc.2 hsub
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun _ _ ↦ (0 : ℂ × ℂ)) (x₂ := fun _ ↦ (0 : ℂ × ℂ)) hcar_R
      (hcont.mono hsub) continuousOn_const integrableOn_zero
      (fun r hr ↦ by
        rw [anchorCaratheodorySol_at]
        exact hsol_eq r (hsub hr))
      (fun _ _ ↦ by simp only [intervalIntegral.integral_zero, add_zero]) x ⟨hx_ge, hx.2⟩
    simp only [anchorCaratheodorySol_at, sub_zero, Prod.mk_zero_zero, norm_zero, zero_add] at hbound
    have heq_f : (∫ s in (Real.pi / 2)..x,
        ‖diracCoeffCLM p q lam s 0 + (f₂ s, -f₁ s)‖) =
        ∫ s in (Real.pi / 2)..x, ‖(f₂ s, -f₁ s)‖ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [ContinuousLinearMap.map_zero, zero_add]
    rw [heq_f] at hbound
    have hi1 : (∫ s in (Real.pi / 2)..x, ‖(f₂ s, -f₁ s)‖) ≤
        ∫ s in (0 : ℝ)..Real.pi, ‖(f₂ s, -f₁ s)‖ :=
      intervalIntegral.integral_mono_interval half_pi_mem_Icc.1 hx_ge hx.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ii
    have hi2 : Real.exp (∫ s in (Real.pi / 2)..x, ‖diracCoeffCLM p q lam s‖) ≤
        Real.exp (∫ s in (0 : ℝ)..Real.pi, ‖diracCoeffCLM p q lam s‖) :=
      Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval half_pi_mem_Icc.1 hx_ge
        hx.2 (Eventually.of_forall fun _ ↦ norm_nonneg _) hk_ii)
    exact hbound.trans (mul_le_mul hi1 hi2 (Real.exp_nonneg _)
      (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ norm_nonneg _))

/-- Linearity of `diracInhomSol` in `(f₁, f₂)` (pointwise on `[0, \pi]`). -/
theorem diracInhomSol_add {p q f₁ f₂ g₁ g₂ : ℝ → ℂ} (lam : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi))
    (hg₁ : IntegrableOn g₁ (Ioo 0 Real.pi)) (hg₂ : IntegrableOn g₂ (Ioo 0 Real.pi)) :
    ∀ x ∈ Icc 0 Real.pi,
      diracInhomSol p q lam (f₁ + g₁) (f₂ + g₂) x =
        diracInhomSol p q lam f₁ f₂ x + diracInhomSol p q lam g₁ g₂ x := by
  let u₁ := fun x ↦ (diracInhomSol p q lam f₁ f₂ x).1 + (diracInhomSol p q lam g₁ g₂ x).1
  let u₂ := fun x ↦ (diracInhomSol p q lam f₁ f₂ x).2 + (diracInhomSol p q lam g₁ g₂ x).2
  have hu₁_ac : IsW11OnIcc u₁ :=
    (isW11OnIcc_diracInhomSol_fst lam hp hq hf₁ hf₂).add
      (isW11OnIcc_diracInhomSol_fst lam hp hq hg₁ hg₂)
  have hu₂_ac : IsW11OnIcc u₂ :=
    (isW11OnIcc_diracInhomSol_snd lam hp hq hf₁ hf₂).add
      (isW11OnIcc_diracInhomSol_snd lam hp hq hg₁ hg₂)
  have hu_ode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt (fun t ↦ (u₁ t, u₂ t))
        (diracCoeffCLM p q lam x (u₁ x, u₂ x) + ((f₂ + g₂) x, -(f₁ + g₁) x)) x := by
    filter_upwards [ae_hasDerivAt_diracInhomSol lam hp hq hf₁ hf₂,
      ae_hasDerivAt_diracInhomSol lam hp hq hg₁ hg₂] with x ⟨h1f, h2f⟩ ⟨h1g, h2g⟩
    refine (h1f.add h1g).prodMk (h2f.add h2g) |>.congr_deriv ?_
    ext <;> simp only [diracCoeffCLM_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, u₁, u₂] <;>
      ring
  have hut₀ : (u₁ (Real.pi / 2), u₂ (Real.pi / 2)) = (0, 0) := by
    have h1 := diracInhomSol_eq lam hp hq hf₁ hf₂ (Real.pi / 2)
    have h2 := diracInhomSol_eq lam hp hq hg₁ hg₂ (Real.pi / 2)
    rw [anchorCaratheodorySol_at] at h1 h2
    ext <;> simp [u₁, u₂, h1, h2]
  have heq := eqOn_anchorCaratheodorySol_of_ae_hasDerivAt
    (isCaratheodoryLipschitzOn_dirac lam hp hq (hf₁.add hg₁) (hf₂.add hg₂))
    half_pi_mem_Icc (hu₁_ac.prodMk hu₂_ac) hut₀ hu_ode
  intro x hx
  rw [diracInhomSol_eq lam hp hq (hf₁.add hg₁) (hf₂.add hg₂)]
  exact (heq hx).symm

/-- Scalar homogeneity of `diracInhomSol` in `(f₁, f₂)` (pointwise on `[0, \pi]`). -/
theorem diracInhomSol_smul {p q f₁ f₂ : ℝ → ℂ} (lam c : ℂ)
    (hp : IntegrableOn p (Ioo 0 Real.pi)) (hq : IntegrableOn q (Ioo 0 Real.pi))
    (hf₁ : IntegrableOn f₁ (Ioo 0 Real.pi)) (hf₂ : IntegrableOn f₂ (Ioo 0 Real.pi)) :
    ∀ x ∈ Icc 0 Real.pi,
      diracInhomSol p q lam (c • f₁) (c • f₂) x =
        c • diracInhomSol p q lam f₁ f₂ x := by
  let u₁ := fun x ↦ c * (diracInhomSol p q lam f₁ f₂ x).1
  let u₂ := fun x ↦ c * (diracInhomSol p q lam f₁ f₂ x).2
  have hu₁_ac : IsW11OnIcc u₁ := (isW11OnIcc_diracInhomSol_fst lam hp hq hf₁ hf₂).smul c
  have hu₂_ac : IsW11OnIcc u₂ := (isW11OnIcc_diracInhomSol_snd lam hp hq hf₁ hf₂).smul c
  have hu_ode : ∀ᵐ x ∂volume.restrict (Ioo 0 Real.pi),
      HasDerivAt (fun t ↦ (u₁ t, u₂ t))
        (diracCoeffCLM p q lam x (u₁ x, u₂ x) + ((c • f₂) x, -(c • f₁) x)) x := by
    filter_upwards [ae_hasDerivAt_diracInhomSol lam hp hq hf₁ hf₂] with x ⟨h1f, h2f⟩
    refine (h1f.const_mul c).prodMk (h2f.const_mul c) |>.congr_deriv ?_
    ext <;> simp only [diracCoeffCLM_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, u₁, u₂] <;> ring
  have hut₀ : (u₁ (Real.pi / 2), u₂ (Real.pi / 2)) = (0, 0) := by
    have h1 := diracInhomSol_eq lam hp hq hf₁ hf₂ (Real.pi / 2)
    rw [anchorCaratheodorySol_at] at h1
    ext <;> simp [u₁, u₂, h1]
  have heq := eqOn_anchorCaratheodorySol_of_ae_hasDerivAt
    (isCaratheodoryLipschitzOn_dirac lam hp hq (hf₁.smul c) (hf₂.smul c))
    half_pi_mem_Icc (hu₁_ac.prodMk hu₂_ac) hut₀ hu_ode
  intro x hx
  rw [diracInhomSol_eq lam hp hq (hf₁.smul c) (hf₂.smul c)]
  exact (heq hx).symm

end DiracODE

end Papers.arxiv_2402_10606
