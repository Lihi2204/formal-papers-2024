module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanMartingale
public import Papers.arxiv_2411_00979.StochasticSchedule

import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Gap Estimate Construction and Recursive Variance Bounds (`arXiv:2411.00979`)

Formalizes Lemma 1 (generic pathwise gap bound), Lemma 2 (recursive variance bound and `3 / q_j`
variant), stochastic error and martingale definitions (`remCenteredSample`, `remErr`,
`remMartingaleInc`), and conditional mean-zero and general-norm vs. Hilbert variance bounds.

## Main declarations

- `remErrDet`, `sum_mul_linearizedGap_le_err_sum`, `sum_mul_gmviGap_le_err_sum`,
  `gmviGap_remAvgXDet_le`: Lemma 1 (generic gap bound) and unrelaxed weighted-sum forms.
- `integral_qNorm_sub_remFtildeEntry_same_eq`, `integral_qNorm_sub_remFtildeEntry_sq_step`,
  `integral_qNorm_sub_remFtildeEntry_sq_le`, `integral_qNorm_sub_remFtildeEntry_sq_le_three`:
  Lemma 2 (recursive variance bound) and sharpened `3 / q_j` variant (`β = q_j / 2`).
- `remCenteredSample`, `remErr`, `remMartingaleInc`, `remMartingaleInc_eq_sub_remFtilde`:
  stochastic error and martingale increment definitions.
- `condExp_remCenteredSample_eq_zero`, `integral_qNorm_remCenteredSample_sq_le_four`,
  `integral_norm_remCenteredSample_sq_le`: conditional mean-zero and factor-`4` vs. Hilbert-`1`
  variance bounds.

## Source correspondence

Read against `main.tex` (`arXiv:2411.00979v1`):

- Lemma 1: `remErrDet`, `sum_mul_gmviGap_le_err_sum`,
  `gmviGap_remAvgXDet_le`.
- Lemma 2 (`\label{claim:rec-var}`, `\eqref{eq:variance-bound}`):
  `integral_qNorm_sub_remFtildeEntry_sq_step`, `integral_qNorm_sub_remFtildeEntry_sq_le`.
- General-norm factor-`4` vs. Hilbert factor-`1` variance bounds (`main.tex:472`):
  `integral_qNorm_remCenteredSample_sq_le_four`, `integral_norm_remCenteredSample_sq_le`.

## Formalization notes

- The intermediate step at `main.tex:472` (`E[‖Z - E[Z]‖_*²] ≤ E[‖Z‖_*²]`) holds for Hilbert
  norms (`integral_norm_remCenteredSample_sq_le`) and has factor `4` in general
  (`integral_qNorm_remCenteredSample_sq_le_four`), which still yields Theorem 1 Case 2 verbatim
  in `MainTheorem.lean`.
- The martingale increment display writes `\widetilde{F}_{i-1}` instead of `\widetilde{F}_{i-2}`
  from Lemma 3; `remMartingaleInc` uses `i - 2` consistently.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section Lemma1GapBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pathwise error term `E_i` from Lemma 1:
`a i * ⟪F (xSeq i) - fhatSeq i, xSeq i - x⟫_ℝ - ((A_{i-1} γ + 1)/2) * pNorm (x_i - x_{i-1})^2`. -/
@[expose] noncomputable def remErrDet (F : E → E) (pNorm : E → ℝ) (γ : ℝ) (a : ℕ → ℝ)
    (xSeq fhatSeq : ℕ → E) (x : E) (i : ℕ) : ℝ :=
  a i * ⟪F (xSeq i) - fhatSeq i, xSeq i - x⟫_ℝ -
    ((remA a (i - 1) * γ + 1) / 2) * pNorm (xSeq i - xSeq (i - 1)) ^ 2

@[grind =]
theorem remErrDet_apply (F : E → E) (pNorm : E → ℝ) (γ : ℝ) (a : ℕ → ℝ) (xSeq fhatSeq : ℕ → E)
    (x : E) (i : ℕ) :
    remErrDet F pNorm γ a xSeq fhatSeq x i =
      a i * ⟪F (xSeq i) - fhatSeq i, xSeq i - x⟫_ℝ -
        ((remA a (i - 1) * γ + 1) / 2) * pNorm (xSeq i - xSeq (i - 1)) ^ 2 := rfl

private lemma remA_eq_sum (a : ℕ → ℝ) (k : ℕ) : remA a k = ∑ i ∈ Finset.Icc 1 k, a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [remA_succ, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma isStronglyConvexWrt_remProxObj {domG : Set E} {pNorm g ψ : E → ℝ} {γ : ℝ}
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) (x₀ z : E) {A : ℝ} (hA : 0 ≤ A) :
    TauCeti.IsStronglyConvexWrt domG pNorm (A * γ + 1) (remProxObj g ψ x₀ z A) := by
  have hconv_lin : ConvexOn ℝ domG (fun u ↦ ⟪z, u⟫_ℝ - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) := by
    let L : E →ₗ[ℝ] ℝ := (innerSL ℝ z).toLinearMap - (fderiv ℝ ψ x₀).toLinearMap
    refine ((L.convexOn hψ_sc.1).add_const (fderiv ℝ ψ x₀ x₀ - ψ x₀)).congr fun u _ ↦ ?_
    simp only [L, Pi.add_apply, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, map_sub]
    ring
  have htot := ((TauCeti.isStronglyConvexWrt_zero_iff.mpr hconv_lin).add
    (hg_sc.const_mul hA)).add hψ_sc
  rw [zero_add] at htot
  refine ⟨htot.1, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  have hfeq : ∀ u, (⟪z, u⟫_ℝ - ψ x₀ - fderiv ℝ ψ x₀ (u - x₀)) + A * g u + ψ u =
      remProxObj g ψ x₀ z A u := fun u ↦ by rw [remProxObj_apply, bregmanDivergence_def]; ring
  simpa only [hfeq] using htot.2 hx hy hc hd hcd

/-- Unrelaxed weighted linearized-gap bound (core algebraic induction of Lemma 1). -/
theorem sum_mul_linearizedGap_le_err_sum {domG : Set E} {F : E → E} {pNorm g ψ : E → ℝ} {γ : ℝ}
    (hp_neg : ∀ v, pNorm (-v) = pNorm v)
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) {xSeq fhatSeq : ℕ → E} (hx0 : xSeq 0 = x₀)
    {k : ℕ} (hx_mem : ∀ i ≤ k, xSeq i ∈ domG)
    (hmin : ∀ i ∈ Finset.Icc 1 k,
      IsMinOn (remProxObj g ψ x₀ (∑ l ∈ Finset.Icc 1 i, a l • fhatSeq l) (remA a i))
        domG (xSeq i)) {x : E} (hx : x ∈ domG) :
    ∑ i ∈ Finset.Icc 1 k, a i * (⟪F (xSeq i), xSeq i - x⟫_ℝ + g (xSeq i) - g x) ≤
      (∑ i ∈ Finset.Icc 1 k, remErrDet F pNorm γ a xSeq fhatSeq x i) +
        bregmanDivergence ψ x x₀ - ((remA a k * γ + 1) / 2) * pNorm (x - xSeq k) ^ 2 := by
  let phi : ℕ → E → ℝ := fun j u ↦
    -(∑ l ∈ Finset.Icc 1 j, a l * (⟪fhatSeq l, xSeq l - u⟫_ℝ + g (xSeq l) - g u)) +
      bregmanDivergence ψ u x₀
  have hphi_eq : ∀ j u, phi j u =
      remProxObj g ψ x₀ (∑ l ∈ Finset.Icc 1 j, a l • fhatSeq l) (remA a j) u -
        ∑ l ∈ Finset.Icc 1 j, a l * (⟪fhatSeq l, xSeq l⟫_ℝ + g (xSeq l)) := fun j u ↦ by
    dsimp only [phi]; rw [remProxObj_apply, remA_eq_sum, sum_inner, Finset.sum_mul]
    have hsplit : ∑ l ∈ Finset.Icc 1 j, a l * (⟪fhatSeq l, xSeq l - u⟫_ℝ + g (xSeq l) - g u) =
        (∑ l ∈ Finset.Icc 1 j, a l * (⟪fhatSeq l, xSeq l⟫_ℝ + g (xSeq l))) -
          ((∑ l ∈ Finset.Icc 1 j, ⟪a l • fhatSeq l, u⟫_ℝ) +
            ∑ l ∈ Finset.Icc 1 j, a l * g u) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [inner_sub_right, real_inner_smul_left]; ring
    rw [hsplit]; ring
  have hphi_succ : ∀ j, phi (j + 1) (xSeq (j + 1)) = phi j (xSeq (j + 1)) := fun j ↦ by
    dsimp only [phi]
    rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [sub_self, inner_zero_right, zero_add, mul_zero]
  have hphi_sc : ∀ j,
      TauCeti.IsStronglyConvexWrt domG pNorm (remA a j * γ + 1) (phi j) := fun j ↦ by
    have hbase := isStronglyConvexWrt_remProxObj hg_sc hψ_sc x₀
      (∑ l ∈ Finset.Icc 1 j, a l • fhatSeq l) (remA_nonneg ha_nn j)
    refine ⟨hbase.1, fun u hu v hv c d hc hd hcd ↦ ?_⟩
    have h2 := hbase.2 hu hv hc hd hcd
    rw [hphi_eq, hphi_eq, hphi_eq]
    have hlin : c * (remProxObj g ψ x₀ (∑ l ∈ Finset.Icc 1 j, a l • fhatSeq l) (remA a j) u -
          ∑ l ∈ Finset.Icc 1 j, a l * (⟪fhatSeq l, xSeq l⟫_ℝ + g (xSeq l))) +
        d * (remProxObj g ψ x₀ (∑ l ∈ Finset.Icc 1 j, a l • fhatSeq l) (remA a j) v -
          ∑ l ∈ Finset.Icc 1 j, a l * (⟪fhatSeq l, xSeq l⟫_ℝ + g (xSeq l))) =
        c * remProxObj g ψ x₀ (∑ l ∈ Finset.Icc 1 j, a l • fhatSeq l) (remA a j) u +
        d * remProxObj g ψ x₀ (∑ l ∈ Finset.Icc 1 j, a l • fhatSeq l) (remA a j) v -
          (c + d) * ∑ l ∈ Finset.Icc 1 j, a l * (⟪fhatSeq l, xSeq l⟫_ℝ + g (xSeq l)) := by ring
    rw [hlin, hcd, one_mul]; linarith
  have hphi_ge : ∀ j ≤ k, ∀ u ∈ domG, ((remA a j * γ + 1) / 2) * pNorm (u - xSeq j) ^ 2 +
      ∑ i ∈ Finset.Icc 1 j, ((remA a (i - 1) * γ + 1) / 2) * pNorm (xSeq i - xSeq (i - 1)) ^ 2 ≤
      phi j u := by
    intro j
    induction j with
    | zero =>
      intro _ u hu
      have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have hphi0 : phi 0 u = bregmanDivergence ψ u x₀ := by simp [phi]
      rw [hphi0, h0, Finset.sum_empty, add_zero, remA_zero, zero_mul, zero_add, hx0]
      exact hψ_sc.bregmanDivergence_ge hp_neg hu hx₀ hdiff_x₀
    | succ j ih =>
      intro hjk u hu
      have hminj : IsMinOn (phi (j + 1)) domG (xSeq (j + 1)) := fun w hw ↦ by
        change phi (j + 1) (xSeq (j + 1)) ≤ phi (j + 1) w; rw [hphi_eq, hphi_eq]
        exact sub_le_sub_right (hmin (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hjk⟩) hw) _
      have hquad := GameTheory.mul_sq_le_sub_of_isStronglyConvexWrt_isMinOn
        (hphi_sc (j + 1)) hp_neg (hx_mem (j + 1) hjk) hminj hu
      have hih := ih (by omega) (xSeq (j + 1)) (hx_mem (j + 1) hjk)
      rw [← hphi_succ j] at hih
      rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.add_sub_cancel]
      linarith
  have hmain := hphi_ge k le_rfl x hx
  have hadd : ∑ i ∈ Finset.Icc 1 k, a i * (⟪F (xSeq i), xSeq i - x⟫_ℝ + g (xSeq i) - g x) =
      (∑ i ∈ Finset.Icc 1 k, a i * ⟪F (xSeq i) - fhatSeq i, xSeq i - x⟫_ℝ) +
        ∑ i ∈ Finset.Icc 1 k, a i * (⟪fhatSeq i, xSeq i - x⟫_ℝ + g (xSeq i) - g x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_left]; ring
  have herr_sum : ∑ i ∈ Finset.Icc 1 k, remErrDet F pNorm γ a xSeq fhatSeq x i =
      (∑ i ∈ Finset.Icc 1 k, a i * ⟪F (xSeq i) - fhatSeq i, xSeq i - x⟫_ℝ) -
        ∑ i ∈ Finset.Icc 1 k,
          ((remA a (i - 1) * γ + 1) / 2) * pNorm (xSeq i - xSeq (i - 1)) ^ 2 := by
    simp only [remErrDet_apply, Finset.sum_sub_distrib]
  dsimp only [phi] at hmain; linarith

/-- Unrelaxed weighted `gmviGap` sum bound (used for randomized-index guarantees). -/
theorem sum_mul_gmviGap_le_err_sum {domG : Set E} {F : E → E} {pNorm g ψ : E → ℝ} {γ : ℝ}
    (hp_neg : ∀ v, pNorm (-v) = pNorm v) (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) {xSeq fhatSeq : ℕ → E} (hx0 : xSeq 0 = x₀)
    {k : ℕ} (hx_mem : ∀ i ≤ k, xSeq i ∈ domG)
    (hmin : ∀ i ∈ Finset.Icc 1 k,
      IsMinOn (remProxObj g ψ x₀ (∑ l ∈ Finset.Icc 1 i, a l • fhatSeq l) (remA a i))
        domG (xSeq i)) {x : E} (hx : x ∈ domG) :
    ∑ i ∈ Finset.Icc 1 k, a i * gmviGap F g (xSeq i) x ≤
      (∑ i ∈ Finset.Icc 1 k, remErrDet F pNorm γ a xSeq fhatSeq x i) +
        bregmanDivergence ψ x x₀ - ((remA a k * γ + 1) / 2) * pNorm (x - xSeq k) ^ 2 := by
  have hle : ∑ i ∈ Finset.Icc 1 k, a i * gmviGap F g (xSeq i) x ≤
      ∑ i ∈ Finset.Icc 1 k, a i * (⟪F (xSeq i), xSeq i - x⟫_ℝ + g (xSeq i) - g x) :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (by
      have hm := hmono (xSeq i) (hx_mem i (Finset.mem_Icc.mp hi).2) x hx
      rw [inner_sub_left] at hm; rw [gmviGap_apply]; linarith) (ha_nn i)
  exact hle.trans (sum_mul_linearizedGap_le_err_sum hp_neg hg_sc hψ_sc hx₀ hdiff_x₀ ha_nn hx0
    hx_mem hmin hx)

/-- **Lemma 1 (Generic Gap Bound)** for pathwise iterates of Algorithm 1. -/
theorem gmviGap_remAvgXDet_le {domG : Set E} {F : E → E} {m : ℕ} {Fcomp : Fin m → E → E}
    {pNorm g ψ : E → ℝ} {γ : ℝ} (hp_neg : ∀ v, pNorm (-v) = pNorm v)
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) (hγ : 0 ≤ γ)
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (jSeq j'Seq : ℕ → Fin m)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {k : ℕ} (hAk : 0 < remA a k) {x : E} (hx : x ∈ domG) :
    gmviGap F g (remAvgXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) x ≤
      ((∑ i ∈ Finset.Icc 1 k,
          remErrDet F pNorm γ a (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq)
            (remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq) x i) +
        bregmanDivergence ψ x x₀ -
        ((remA a k * γ + 1) / 2) *
          pNorm (x - remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq k) ^ 2) / remA a k := by
  have hx_mem : ∀ i ≤ k, remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq i ∈ domG := fun i _ ↦
    (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀ jSeq j'Seq hex ha_nn i).1
  have hmin : ∀ i ∈ Finset.Icc 1 k,
      IsMinOn (remProxObj g ψ x₀
          (∑ l ∈ Finset.Icc 1 i, a l • remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq l) (remA a i))
        domG (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq i) := fun i hi ↦ by
    have h1 := (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀ jSeq j'Seq hex ha_nn i).2
      (Finset.mem_Icc.mp hi).1
    rwa [remZDet_eq_sum] at h1
  have havg := (gmviGap_weighted_avg_mem_and_le (Finset.Icc 1 k) hmono (hg_sc.convexOn hγ) hAk
    (fun i _ ↦ ha_nn i) (remA_eq_sum a k).symm
    (fun i hi ↦ hx_mem i (Finset.mem_Icc.mp hi).2)).2 x hx
  have hlin := sum_mul_linearizedGap_le_err_sum (F := F) hp_neg hg_sc hψ_sc hx₀ hdiff_x₀ ha_nn
    (remXDet_zero domG Fcomp g ψ x₀ p a jSeq j'Seq) hx_mem hmin hx
  rw [remAvgXDet_apply, div_eq_inv_mul]
  exact havg.trans (mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hAk.le))

end Lemma1GapBound

section FiniteHistoryHelpers

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev HistType (m k : ℕ) := (Fin (k + 1) → Fin m) × (Fin (k + 1) → Fin m)

private def histMid {m : ℕ} [NeZero m] (k : ℕ) (J J' : ℕ → Ω → Fin m) (ω : Ω) : HistType m k :=
  (fun i ↦ J i.1 ω, fun i ↦ if i.1 < k then J' i.1 ω else 0)

private def padFin {m : ℕ} [NeZero m] (k : ℕ) (v : Fin (k + 1) → Fin m) (i : ℕ) : Fin m :=
  if h : i < k + 1 then v ⟨i, h⟩ else 0

private noncomputable abbrev padX {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) (l : ℕ) : E :=
  remXDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2) l

private noncomputable abbrev padFhat {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) (l : ℕ) : E :=
  remFhatDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2) l

private noncomputable abbrev padFtEntry {m : ℕ} [NeZero m] (domG : Set E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) (l : ℕ) (j : Fin m) : E :=
  remFtildeEntryDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2) l j

private noncomputable abbrev padFt {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (u : HistType m k) (l : ℕ) : E :=
  remFtildeDet domG Fcomp g ψ x₀ p a (padFin k u.1) (padFin k u.2) l

private lemma remDet_prefix_agree_loc {m : ℕ} (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    {jSeq₁ j'Seq₁ jSeq₂ j'Seq₂ : ℕ → Fin m} (n : ℕ) :
    ((∀ i, 1 ≤ i → i ≤ n → jSeq₁ i = jSeq₂ i) →
      (∀ i, 1 ≤ i → i < n → j'Seq₁ i = j'Seq₂ i) →
      remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n ∧
        remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n ∧
        remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n) ∧
    ((∀ i, 1 ≤ i → i ≤ n → jSeq₁ i = jSeq₂ i) →
      (∀ i, 1 ≤ i → i ≤ n → j'Seq₁ i = j'Seq₂ i) →
      (∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n j =
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n j) ∧
        (∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n - 1) j =
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n - 1) j)) := by
  induction n with
  | zero => exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩⟩
  | succ n ih =>
    have hstep : (∀ i, 1 ≤ i → i ≤ n + 1 → jSeq₁ i = jSeq₂ i) →
        (∀ i, 1 ≤ i → i < n + 1 → j'Seq₁ i = j'Seq₂ i) →
        remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
            remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) ∧
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
            remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) ∧
          remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
            remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
      intro hj hj'
      have hx := ih.1 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
      have hft := ih.2 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
      have hft_s : remFtildeDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
          remFtildeDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n := by
        simp only [remFtildeDet_apply]; exact Finset.sum_congr rfl fun j _ ↦ hft.1 j
      have hfhat : remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
        simp only [remFhatDet_succ, hft_s, hj (n + 1) (by omega) le_rfl, hx.1, hft.2]
      have hz : remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
          remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
        simp only [remZDet_succ, hx.2.2, hfhat]
      exact ⟨by simp only [remXDet_succ, hz], hfhat, hz⟩
    refine ⟨hstep, fun hj hj' ↦ ?_⟩
    have hP := (hstep hj fun i h1 h2 ↦ hj' i h1 (by omega)).1
    have hft := ih.2 (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
    exact ⟨fun j ↦ by
        simp only [remFtildeEntryDet_succ, hj' (n + 1) (by omega) le_rfl, hP, hft.1 j],
      fun j ↦ by simpa only [Nat.add_sub_cancel] using hft.1 j⟩

private lemma remX_eq_padMid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {l : ℕ} (k : ℕ) (hlk : l ≤ k) (ω : Ω) :
    remX domG Fcomp g ψ x₀ p a J J' l ω = padX domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l := by
  rw [remX_apply]
  exact ((remDet_prefix_agree_loc domG Fcomp g ψ x₀ p a l).1
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega])
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega, show i < k by omega])).1

private lemma remFhat_eq_padMid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {l : ℕ} (k : ℕ) (hlk : l ≤ k) (ω : Ω) :
    remFhat domG Fcomp g ψ x₀ p a J J' l ω =
      padFhat domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l := by
  rw [remFhat_apply]
  exact ((remDet_prefix_agree_loc domG Fcomp g ψ x₀ p a l).1
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega])
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega, show i < k by omega])).2.1

private lemma remFtildeEntry_eq_padMid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {l : ℕ} (k : ℕ) (hlk : l < k) (j : Fin m) (ω : Ω) :
    remFtildeEntry domG Fcomp g ψ x₀ p a J J' l j ω =
      padFtEntry domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l j := by
  rw [remFtildeEntry_apply]
  exact ((remDet_prefix_agree_loc domG Fcomp g ψ x₀ p a l).2
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega])
    (fun i _ hil ↦ by simp [padFin, histMid, show i < k + 1 by omega, show i < k by omega])).1 j

private lemma remFtilde_eq_padMid {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {l : ℕ} (k : ℕ) (hlk : l < k) (ω : Ω) :
    remFtilde domG Fcomp g ψ x₀ p a J J' l ω =
      padFt domG Fcomp g ψ x₀ p a k (histMid k J J' ω) l := by
  dsimp only [padFt]
  rw [remFtilde_apply, remFtildeDet_apply, remFtildeDet_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [remFtildeEntry_apply] using
      remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' k hlk j ω

private lemma remX_mem_domG {domG : Set E} {m : ℕ} (Fcomp : Fin m → E → E) {g ψ : E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ domG) (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ l, 0 ≤ a l)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (J J' : ℕ → Ω → Fin m) (l : ℕ) (ω : Ω) :
    remX domG Fcomp g ψ x₀ p a J J' l ω ∈ domG := by
  rw [remX_apply]
  exact (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀ (fun r ↦ J r ω) (fun r ↦ J' r ω)
    hex ha_nn l).1

variable [mΩ : MeasurableSpace Ω]

private lemma sum_law_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {J : Ω → Fin m} (hJ_meas : Measurable J) {w : Fin m → ℝ}
    (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = w j) : ∑ j : Fin m, w j = 1 := by
  have hdisj : Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (J ⁻¹' {j₁}) (J ⁻¹' {j₂}) := fun j₁ j₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
  have hunion : (⋃ j : Fin m, J ⁻¹' {j}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    exact ⟨J ω, rfl⟩
  have hsum : ∑ j : Fin m, μ.real (J ⁻¹' {j}) = μ.real (⋃ j : Fin m, J ⁻¹' {j}) := by
    rw [Measure.real, measure_iUnion hdisj (fun j ↦ hJ_meas (measurableSet_singleton j)),
      tsum_fintype, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)]
    rfl
  calc
    ∑ j : Fin m, w j = ∑ j : Fin m, μ.real (J ⁻¹' {j}) :=
      Finset.sum_congr rfl fun j _ ↦ (hJ_law j).symm
    _ = μ.real Set.univ := by rw [hsum, hunion]
    _ = 1 := by simp [Measure.real]

private lemma law_le_one {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {J : Ω → Fin m} (hJ_meas : Measurable J) {w : Fin m → ℝ}
    (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = w j) (j : Fin m) : w j ≤ 1 := by
  have hsum := sum_law_eq_one hJ_meas hJ_law
  have hnn : ∀ j' : Fin m, 0 ≤ w j' := fun j' ↦ by rw [← hJ_law j']; exact ENNReal.toReal_nonneg
  linarith [Finset.single_le_sum (fun j' _ ↦ hnn j') (Finset.mem_univ j)]

private lemma measurable_histMid {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (k : ℕ) : Measurable[ℱp k] (histMid k J J') := by
  refine Measurable.prodMk
    ((@measurable_pi_iff _ _ _ (ℱp k) _ _).mpr fun i ↦
      (hs.measurable_J i.1).mono (ℱp.mono (Nat.le_of_lt_succ i.2)) le_rfl)
    ((@measurable_pi_iff _ _ _ (ℱp k) _ _).mpr fun i ↦ ?_)
  split_ifs with hik
  · exact ((hs.measurable_J' i.1).mono (ℱ.mono hik) le_rfl).mono (hs.le_plus k) le_rfl
  · exact measurable_const

private lemma sm_histMid {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} {g : Ω → G} (f : HistType m k → G) (h : ∀ ω, g ω = f (histMid k J J' ω)) :
    StronglyMeasurable[ℱp k] g := by
  rw [funext h]; exact stronglyMeasurable_of_comp_finite (ℱp k) (measurable_histMid hs k) f

private lemma int_of_histMid {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} (g : Ω → G) (f : HistType m k → G) (h : ∀ ω, g ω = f (histMid k J J' ω)) :
    Integrable g μ := by
  have := hs.isProbabilityMeasure
  rw [funext h]
  exact integrable_of_comp_finite ((measurable_histMid hs k).mono (ℱp.le k) le_rfl) f

private lemma memLp_histMid {G : Type*} [NormedAddCommGroup G]
    {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} {g : Ω → G} (f : HistType m k → G) (h : ∀ ω, g ω = f (histMid k J J' ω)) :
    MemLp g 2 μ := by
  have := hs.isProbabilityMeasure
  rw [funext h]
  exact memLp_of_comp_finite ((measurable_histMid hs k).mono (ℱp.le k) le_rfl) f 2

private lemma int_inner_histMid {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} (g x : Ω → E) (f : HistType m k → E) (h : ∀ ω, g ω = f (histMid k J J' ω))
    (hx : Integrable x μ) : Integrable (fun ω ↦ ⟪g ω, x ω⟫_ℝ) μ := by
  classical
  have := hs.isProbabilityMeasure
  have hsm : StronglyMeasurable g := (sm_histMid hs f h).mono (ℱp.le k)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : HistType m k ↦ ‖f u‖)
  refine (hx.norm.const_mul C).mono' (hsm.aestronglyMeasurable.inner hx.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, h ω]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun u : HistType m k ↦ ‖f u‖) (Finset.mem_univ _)) (norm_nonneg _))

private lemma int_inner_histMid_sub {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {k : ℕ} (g y x : Ω → E) (fg fy : HistType m k → E)
    (hg : ∀ ω, g ω = fg (histMid k J J' ω)) (hy : ∀ ω, y ω = fy (histMid k J J' ω))
    (hx : Integrable x μ) : Integrable (fun ω ↦ ⟪g ω, y ω - x ω⟫_ℝ) μ := by
  have h1 := int_of_histMid hs (fun ω ↦ ⟪g ω, y ω⟫_ℝ) (fun u ↦ ⟪fg u, fy u⟫_ℝ)
    fun ω ↦ by rw [hg ω, hy ω]
  have h2 := int_inner_histMid hs g x fg hg hx
  simpa only [Pi.sub_def, inner_sub_right] using h1.sub h2

end FiniteHistoryHelpers

section Lemma2RecursiveVariance

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step conditioning identity for `\widetilde{F}_{k, j}`:
`E[qNorm (F_j(x_k) - \widetilde{F}_{k,j})^2] =`
`(1 - q_j) * E[qNorm (F_j(x_k) - \widetilde{F}_{k-1,j})^2]`. -/
theorem integral_qNorm_sub_remFtildeEntry_same_eq {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ)
    (x₀ : E) (a : ℕ → ℝ) {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    {k : ℕ} (hk : 1 ≤ k) (j : Fin m) :
    ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' k j ω) ^ 2 ∂μ =
      (1 - q j) * ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' k ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k - 1) j ω) ^ 2 ∂μ := by
  have := hs.isProbabilityMeasure
  rcases k with _ | n
  · omega
  · let G : Fin m → Ω → ℝ := fun j' ω ↦ if j' = j then 0
      else qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' n j ω) ^ 2
    have hpt : ∀ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (n + 1) j ω) ^ 2 =
        G (J' (n + 1) ω) ω := fun ω ↦ by
      simp only [G, remFtildeEntry_apply, remFtildeEntryDet_succ]
      split_ifs
      · rw [remX_apply]
        simp [hd.map_zero_right]
      · rfl
    let fb : HistType m (n + 1) → ℝ := fun u ↦ qNorm (Fcomp j (padX domG Fcomp g ψ x₀ p a (n + 1)
      u (n + 1)) - padFtEntry domG Fcomp g ψ x₀ p a (n + 1) u n j) ^ 2
    have hfac : ∀ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' n j ω) ^ 2 = fb (histMid (n + 1) J J' ω) :=
      fun ω ↦ by dsimp only [fb]; rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) le_rfl ω,
        remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' (n + 1) (Nat.lt_succ_self n) j ω]
    have hJ'_meas : Measurable (J' (n + 1)) :=
      (hs.measurable_J' (n + 1)).mono (ℱ.le (n + 2)) le_rfl
    have hsum_q : ∑ j' : Fin m, q j' = 1 := sum_law_eq_one hJ'_meas (hs.law_J' (n + 1))
    rw [funext hpt, integral_real_comp_indep_fin (ℱp.le (n + 1)) hJ'_meas (hs.indep_J' (n + 1))
      (hs.law_J' (n + 1))
      (fun j' ↦ by dsimp only [G]; split_ifs <;>
        [exact stronglyMeasurable_const; exact sm_histMid hs fb hfac])
      (fun j' ↦ by dsimp only [G]; split_ifs <;>
        [exact integrable_const 0; exact int_of_histMid hs _ fb hfac])]
    have hsum_eq : ∑ j' : Fin m, q j' * ∫ ω, G j' ω ∂μ =
        (∑ j' : Fin m, if j' = j then 0 else q j') *
          ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' n j ω) ^ 2 ∂μ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      dsimp only [G]; split_ifs <;> simp
    have hq_rest : (∑ j' : Fin m, if j' = j then 0 else q j') = 1 - q j := by
      have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ j)
      have hfilt : (∑ j' : Fin m, if j' = j then 0 else q j') =
          ∑ j' ∈ Finset.univ.erase j, q j' := by
        rw [← Finset.add_sum_erase Finset.univ (fun j' ↦ if j' = j then 0 else q j')
          (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j' hj' ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj')
      linarith
    simpa only [Nat.add_sub_cancel, hq_rest] using hsum_eq

private lemma sq_add_le_young {β u v : ℝ} (hβ : 0 < β) :
    (u + v) ^ 2 ≤ (1 + 1 / β) * u ^ 2 + (1 + β) * v ^ 2 := by
  have hdiff : β * ((1 + 1 / β) * u ^ 2 + (1 + β) * v ^ 2 - (u + v) ^ 2) = (u - β * v) ^ 2 := by
    field_simp [hβ.ne']; ring
  nlinarith [sq_nonneg (u - β * v)]

/-- Parameterized one-step recursive variance inequality (`main.tex:329–331`). -/
theorem integral_qNorm_sub_remFtildeEntry_sq_step {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ)
    (x₀ : E) (a : ℕ → ℝ) {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    {β : ℝ} (hβ : 0 < β) {i : ℕ} (hi : 1 ≤ i) (j : Fin m) :
    ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω) ^ 2 ∂μ ≤
      (1 + 1 / β) * ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
          Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)) ^ 2 ∂μ +
        (1 + β) * (1 - q j) *
          ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) j ω) ^ 2 ∂μ := by
  have := hs.isProbabilityMeasure
  let A : Ω → ℝ := fun ω ↦ qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
    remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω) ^ 2
  let B : Ω → ℝ := fun ω ↦ qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
    Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)) ^ 2
  let C : Ω → ℝ := fun ω ↦ qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
    remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω) ^ 2
  have hpw : ∀ ω, A ω ≤ (1 + 1 / β) * B ω + (1 + β) * C ω := fun ω ↦ by
    have hadd : Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
          remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω =
        (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
            Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)) +
          (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω) := by abel
    have htri := Optimization.isDualNormPair_add_le_right hd
      (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
        Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω))
      (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω)
    rw [← hadd] at htri
    exact (pow_le_pow_left₀ (hd.nonneg_right _) htri 2).trans (sq_add_le_young hβ)
  have hA : Integrable A μ := int_of_histMid hs A (fun u : HistType m i ↦
    qNorm (Fcomp j (padX domG Fcomp g ψ x₀ p a i u i) -
      padFtEntry domG Fcomp g ψ x₀ p a i u (i - 1) j) ^ 2)
    fun ω ↦ by dsimp only [A]; rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' i le_rfl ω,
      remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' i (by omega) j ω]
  have hB : Integrable B μ := int_of_histMid hs B (fun u : HistType m i ↦
    qNorm (Fcomp j (padX domG Fcomp g ψ x₀ p a i u i) -
      Fcomp j (padX domG Fcomp g ψ x₀ p a i u (i - 1))) ^ 2)
    fun ω ↦ by dsimp only [B]; rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' i le_rfl ω,
      remX_eq_padMid domG Fcomp g ψ x₀ p a J J' i (by omega) ω]
  have hC : Integrable C μ := int_of_histMid hs C (fun u : HistType m i ↦
    qNorm (Fcomp j (padX domG Fcomp g ψ x₀ p a i u (i - 1)) -
      padFtEntry domG Fcomp g ψ x₀ p a i u (i - 1) j) ^ 2)
    fun ω ↦ by dsimp only [C]; rw [remX_eq_padMid domG Fcomp g ψ x₀ p a J J' i (by omega) ω,
      remFtildeEntry_eq_padMid domG Fcomp g ψ x₀ p a J J' i (by omega) j ω]
  have hmono : ∫ ω, A ω ∂μ ≤ (1 + 1 / β) * ∫ ω, B ω ∂μ + (1 + β) * ∫ ω, C ω ∂μ := by
    have h1 := integral_mono hA ((hB.const_mul (1 + 1 / β)).add (hC.const_mul (1 + β))) hpw
    have h2 := integral_add (hB.const_mul (1 + 1 / β)) (hC.const_mul (1 + β))
    rw [integral_const_mul, integral_const_mul] at h2
    exact h1.trans_eq h2
  have hcond : ∫ ω, C ω ∂μ = (1 - q j) *
      ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) j ω) ^ 2 ∂μ := by
    rcases i with _ | _ | r
    · omega
    · simp [C, remX_apply, remFtildeEntry_apply, sub_self, hd.map_zero_right]
    · exact integral_qNorm_sub_remFtildeEntry_same_eq hs domG Fcomp g ψ x₀ a hd (by omega) j
  rw [hcond, ← mul_assoc] at hmono
  exact hmono

private lemma unroll_variance_recursion {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ)
    (x₀ : E) (a : ℕ → ℝ) {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    {j : Fin m} {C ρ β : ℝ} (hβ : 0 < β) (hC : 1 + 1 / β ≤ C) (hρ_nn : 0 ≤ ρ)
    (hρ : (1 + β) * (1 - q j) ≤ ρ) (i : ℕ) (hi : 1 ≤ i) :
    ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω) ^ 2 ∂μ ≤
      C * ∑ i' ∈ Finset.Icc 1 i, ρ ^ (i - i') *
        ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
          Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ := by
  induction i with
  | zero => omega
  | succ n ih =>
    have hstep := integral_qNorm_sub_remFtildeEntry_sq_step hs domG Fcomp g ψ x₀ a hd hβ
      (by omega : 1 ≤ n + 1) j
    have h1_nn : 0 ≤ ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (n + 1) ω) -
        Fcomp j (remX domG Fcomp g ψ x₀ p a J J' n ω)) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2_nn : 0 ≤ ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' n ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (n - 1) j ω) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rcases n with _ | k
    · have hzero : ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' 0 ω) -
          remFtildeEntry domG Fcomp g ψ x₀ p a J J' 0 j ω) ^ 2 ∂μ = 0 := by
        simp [remX_apply, remFtildeEntry_apply, sub_self, hd.map_zero_right]
      have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      simp only [show (0 + 1 - 2 : ℕ) = 0 by omega, hzero, mul_zero, add_zero] at hstep
      rw [hsplit, Finset.sum_insert hnot, h0, Finset.sum_empty, add_zero, Nat.sub_self,
        pow_zero, one_mul]
      exact hstep.trans (mul_le_mul_of_nonneg_right hC h1_nn)
    · have hih := ih (by omega)
      have hstep' :
          ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (k + 2) ω) -
              remFtildeEntry domG Fcomp g ψ x₀ p a J J' (k + 1) j ω) ^ 2 ∂μ ≤
            C * ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (k + 2) ω) -
                Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (k + 1) ω)) ^ 2 ∂μ +
              ρ * ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (k + 1) ω) -
                remFtildeEntry domG Fcomp g ψ x₀ p a J J' k j ω) ^ 2 ∂μ := by
        simpa only [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega] using
          hstep.trans (add_le_add (mul_le_mul_of_nonneg_right hC h1_nn)
            (mul_le_mul_of_nonneg_right hρ h2_nn))
      have hcomb := hstep'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hih hρ_nn))
      rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, pow_zero, one_mul, mul_add]
      have htail :
          ρ * (C * ∑ i' ∈ Finset.Icc 1 (k + 1), ρ ^ (k + 1 - i') *
              ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
                Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ) =
            C * ∑ i' ∈ Finset.Icc 1 (k + 1), ρ ^ (k + 1 + 1 - i') *
              ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
                Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ := by
        rw [← mul_assoc, mul_comm ρ C, mul_assoc, Finset.mul_sum]
        refine congrArg (C * ·) (Finset.sum_congr rfl fun i' hi' ↦ ?_)
        have hi'_le : i' ≤ k + 1 := (Finset.mem_Icc.mp hi').2
        rw [show k + 1 + 1 - i' = (k + 1 - i') + 1 by omega, pow_succ', mul_assoc]
      simpa only [Nat.add_sub_cancel, htail] using hcomb

/-- **Lemma 2 (Recursive Variance Bound)**. -/
theorem integral_qNorm_sub_remFtildeEntry_sq_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ)
    (x₀ : E) (a : ℕ → ℝ) {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    {i : ℕ} (hi : 1 ≤ i) {j : Fin m} (hq_pos : 0 < q j) :
    ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω) ^ 2 ∂μ ≤
      (5 / q j) * ∑ i' ∈ Finset.Icc 1 i, (1 - q j / 2) ^ (i - i') *
        ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
          Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ := by
  have := hs.isProbabilityMeasure
  have hq_le := law_le_one ((hs.measurable_J' 0).mono (ℱ.le 1) le_rfl) (hs.law_J' 0) j
  refine unroll_variance_recursion hs domG Fcomp g ψ x₀ a hd (β := q j / 4)
    (by positivity) ?_ (by linarith) (by nlinarith [sq_nonneg (q j)]) i hi
  rw [show 1 + 1 / (q j / 4) = (q j + 4) / q j by field_simp [hq_pos.ne']]
  exact div_le_div_of_nonneg_right (by linarith) hq_pos.le

/-- Sharpened recursive variance bound (`β = q_j / 2`), improving `5 / q_j` to `3 / q_j`. -/
theorem integral_qNorm_sub_remFtildeEntry_sq_le_three {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ)
    (x₀ : E) (a : ℕ → ℝ) {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    {i : ℕ} (hi : 1 ≤ i) {j : Fin m} (hq_pos : 0 < q j) :
    ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i ω) -
        remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 1) j ω) ^ 2 ∂μ ≤
      (3 / q j) * ∑ i' ∈ Finset.Icc 1 i, (1 - q j / 2) ^ (i - i') *
        ∫ ω, qNorm (Fcomp j (remX domG Fcomp g ψ x₀ p a J J' i' ω) -
          Fcomp j (remX domG Fcomp g ψ x₀ p a J J' (i' - 1) ω)) ^ 2 ∂μ := by
  have := hs.isProbabilityMeasure
  have hq_le := law_le_one ((hs.measurable_J' 0).mono (ℱ.le 1) le_rfl) (hs.law_J' 0) j
  refine unroll_variance_recursion hs domG Fcomp g ψ x₀ a hd (β := q j / 2)
    (by positivity) ?_ (by linarith) (by nlinarith [sq_nonneg (q j)]) i hi
  rw [show 1 + 1 / (q j / 2) = (q j + 2) / q j by field_simp [hq_pos.ne']]
  exact div_le_div_of_nonneg_right (by linarith) hq_pos.le

end Lemma2RecursiveVariance

section StochasticDefs

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Centered importance-weighted stochastic increment
`p_j⁻¹ • (F_j(y) - \widetilde{F}_j) - (F(y) - ∑_r \widetilde{F}_r)`. -/
@[expose] noncomputable def remCenteredSample (F : E → E) {m : ℕ} (Fcomp : Fin m → E → E)
    (p : Fin m → ℝ) (y : E) (ft : Fin m → E) (j : Fin m) : E :=
  (p j)⁻¹ • (Fcomp j y - ft j) - (F y - ∑ r : Fin m, ft r)

@[grind =]
theorem remCenteredSample_apply (F : E → E) {m : ℕ} (Fcomp : Fin m → E → E)
    (p : Fin m → ℝ) (y : E) (ft : Fin m → E) (j : Fin m) :
    remCenteredSample F Fcomp p y ft j =
      (p j)⁻¹ • (Fcomp j y - ft j) - (F y - ∑ r : Fin m, ft r) := rfl

/-- Stochastic single-step error `E_i(ω)` from Lemma 1 / Lemma 3. -/
@[expose] noncomputable def remErr (domG : Set E) (F : E → E) {m : ℕ} (Fcomp : Fin m → E → E)
    (pNorm g ψ : E → ℝ) (γ : ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (x : Ω → E) (i : ℕ) (ω : Ω) : ℝ :=
  remErrDet F pNorm γ a
    (fun r ↦ remX domG Fcomp g ψ x₀ p a J J' r ω)
    (fun r ↦ remFhat domG Fcomp g ψ x₀ p a J J' r ω) (x ω) i

@[grind =]
theorem remErr_apply (domG : Set E) (F : E → E) {m : ℕ} (Fcomp : Fin m → E → E)
    (pNorm g ψ : E → ℝ) (γ : ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (x : Ω → E) (i : ℕ) (ω : Ω) :
    remErr domG F Fcomp pNorm g ψ γ x₀ p a J J' x i ω =
      remErrDet F pNorm γ a
        (fun r ↦ remX domG Fcomp g ψ x₀ p a J J' r ω)
        (fun r ↦ remFhat domG Fcomp g ψ x₀ p a J J' r ω) (x ω) i := rfl

/-- Martingale difference increment `u_i(ω)` from Lemma 3 / Theorem 1 / Appendix B
(using the consistent `\widetilde{F}_{i-2}` estimator index from Lemma 3; `0` at `i = 0`). -/
@[expose] noncomputable def remMartingaleInc (domG : Set E) (F : E → E) {m : ℕ}
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (i : ℕ) (ω : Ω) : E :=
  if i = 0 then 0
  else a (i - 1) • remCenteredSample F Fcomp p
    (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
    (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) j ω) (J i ω)

@[grind =]
theorem remMartingaleInc_apply (domG : Set E) (F : E → E) {m : ℕ} (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (i : ℕ) (ω : Ω) :
    remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω =
      if i = 0 then 0
      else a (i - 1) • remCenteredSample F Fcomp p
        (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω)
        (fun j ↦ remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) j ω) (J i ω) := rfl

/-- Explicit expansion of `remMartingaleInc` for `1 ≤ i` in terms of `remFtilde`. -/
theorem remMartingaleInc_eq_sub_remFtilde (domG : Set E) (F : E → E) {m : ℕ}
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) {i : ℕ} (hi : 1 ≤ i) (ω : Ω) :
    remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω =
      a (i - 1) • ((p (J i ω))⁻¹ •
          (Fcomp (J i ω) (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
            remFtildeEntry domG Fcomp g ψ x₀ p a J J' (i - 2) (J i ω) ω) -
        (F (remX domG Fcomp g ψ x₀ p a J J' (i - 1) ω) -
          remFtilde domG Fcomp g ψ x₀ p a J J' (i - 2) ω)) := by
  have hne : i ≠ 0 := by omega
  simp only [remMartingaleInc_apply, hne, ↓reduceIte, remCenteredSample_apply, remFtilde_apply,
    remFtildeDet_apply, remFtildeEntry_apply]

end StochasticDefs

section CenteredSampleBounds

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_p_smul_remCenteredSample {m : ℕ} {p : Fin m → ℝ} (hp_pos : ∀ j, 0 < p j)
    (hsum_p : ∑ j : Fin m, p j = 1) {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) {y : E} (hy : y ∈ domG) (ft : Fin m → E) :
    ∑ j : Fin m, p j • remCenteredSample F Fcomp p y ft j = 0 := by
  have hc : ∑ j : Fin m, p j • remCenteredSample F Fcomp p y ft j =
      (∑ j : Fin m, (Fcomp j y - ft j)) - ∑ j : Fin m, p j • (F y - ∑ r : Fin m, ft r) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [remCenteredSample_apply, smul_sub, smul_smul, mul_inv_cancel₀ (hp_pos j).ne', one_smul]
  rw [hc, ← Finset.sum_smul, hsum_p, one_smul, Finset.sum_sub_distrib,
    ← isFiniteSumDecomp_iff.mp hsum y hy, sub_self]

/-- Conditional expectation of `remCenteredSample` given an independent `Fin m`-valued choice `J`
is almost surely zero whenever `y ω ∈ domG` and `F = ∑ j, Fcomp j` on `domG`. -/
theorem condExp_remCenteredSample_eq_zero [CompleteSpace E]
    {m' m₀ : MeasurableSpace Ω} (hm' : m' ≤ m₀) {μ : Measure Ω} [@IsProbabilityMeasure Ω m₀ μ]
    {m : ℕ} {J : Ω → Fin m} (hJ_meas : Measurable[m₀] J)
    (hJ_indep : Indep (MeasurableSpace.comap J inferInstance) m' μ)
    {p : Fin m → ℝ} (hp_pos : ∀ j, 0 < p j) (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = p j)
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    {y : Ω → E} (hy_mem : ∀ ω, y ω ∈ domG) {ft : Fin m → Ω → E}
    (hcs_meas : ∀ j, StronglyMeasurable[m']
      (fun ω ↦ remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j))
    (hcs_int : ∀ j, Integrable
      (fun ω ↦ remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j) μ) :
    μ[fun ω ↦ remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) (J ω) | m'] =ᵐ[μ] 0 := by
  have hsum_p : ∑ j : Fin m, p j = 1 := @sum_law_eq_one Ω m₀ μ _ m J hJ_meas p hJ_law
  exact (condExp_comp_indep_fin hm' hJ_meas hJ_indep hJ_law hcs_meas hcs_int).trans
    (Eventually.of_forall fun ω ↦
      sum_p_smul_remCenteredSample hp_pos hsum_p hsum (hy_mem ω) (fun r ↦ ft r ω))

/-- General-norm variance bound for `remCenteredSample` (factor `4` via triangle inequality and
Cauchy–Schwarz, replacing the false factor-`1` assertion in `main.tex:472`). -/
theorem integral_qNorm_remCenteredSample_sq_le_four
    {m' m₀ : MeasurableSpace Ω} (hm' : m' ≤ m₀) {μ : Measure Ω} [@IsProbabilityMeasure Ω m₀ μ]
    {m : ℕ} {J : Ω → Fin m} (hJ_meas : Measurable[m₀] J)
    (hJ_indep : Indep (MeasurableSpace.comap J inferInstance) m' μ)
    {p : Fin m → ℝ} (hp_pos : ∀ j, 0 < p j) (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = p j)
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    {y : Ω → E} (hy_mem : ∀ ω, y ω ∈ domG) {ft : Fin m → Ω → E}
    (hq_meas : ∀ j, StronglyMeasurable[m']
      (fun ω ↦ qNorm (remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j) ^ 2))
    (hq_int : ∀ j, Integrable
      (fun ω ↦ qNorm (remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j) ^ 2) μ)
    (hu_int : ∀ j, Integrable (fun ω ↦ qNorm (Fcomp j (y ω) - ft j ω) ^ 2) μ) :
    ∫ ω, qNorm (remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) (J ω)) ^ 2 ∂μ ≤
      4 * ∑ j : Fin m, (p j)⁻¹ * ∫ ω, qNorm (Fcomp j (y ω) - ft j ω) ^ 2 ∂μ := by
  have hsum_p : ∑ j : Fin m, p j = 1 := @sum_law_eq_one Ω m₀ μ _ m J hJ_meas p hJ_law
  have htri_sum : ∀ (s : Finset (Fin m)) (u : Fin m → E),
      qNorm (∑ r ∈ s, u r) ≤ ∑ r ∈ s, qNorm (u r) := fun s u ↦ by
    induction s using Finset.induction_on with
    | empty => simp [hd.map_zero_right]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Optimization.isDualNormPair_add_le_right hd _ _).trans (add_le_add le_rfl ih)
  have hpw : ∀ j ω, qNorm (remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j) ^ 2 ≤
      2 * (p j)⁻¹ ^ 2 * qNorm (Fcomp j (y ω) - ft j ω) ^ 2 +
        2 * ∑ r : Fin m, (p r)⁻¹ * qNorm (Fcomp r (y ω) - ft r ω) ^ 2 := fun j ω ↦ by
    let u : Fin m → E := fun r ↦ Fcomp r (y ω) - ft r ω
    have hmean : F (y ω) - ∑ r : Fin m, ft r ω = ∑ r : Fin m, u r := by
      rw [isFiniteSumDecomp_iff.mp hsum (y ω) (hy_mem ω), ← Finset.sum_sub_distrib]
    have h1 : qNorm (remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j) ≤
        (p j)⁻¹ * qNorm (u j) + qNorm (∑ r : Fin m, u r) := by
      rw [remCenteredSample_apply, sub_eq_add_neg, hmean]
      have htr := Optimization.isDualNormPair_add_le_right hd ((p j)⁻¹ • u j) (-(∑ r, u r))
      rwa [hd.smul_right, abs_of_pos (inv_pos.mpr (hp_pos j)), hd.neg_right] at htr
    have hsq1 : qNorm (remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j) ^ 2 ≤
        2 * ((p j)⁻¹ * qNorm (u j)) ^ 2 + 2 * qNorm (∑ r : Fin m, u r) ^ 2 := by
      have hsq := pow_le_pow_left₀ (hd.nonneg_right _) h1 2
      nlinarith [sq_nonneg ((p j)⁻¹ * qNorm (u j) - qNorm (∑ r : Fin m, u r))]
    have hcs : qNorm (∑ r : Fin m, u r) ^ 2 ≤ ∑ r : Fin m, (p r)⁻¹ * qNorm (u r) ^ 2 := by
      have ht := pow_le_pow_left₀ (hd.nonneg_right _) (htri_sum Finset.univ u) 2
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun r ↦ Real.sqrt (p r)) (fun r ↦ (Real.sqrt (p r))⁻¹ * qNorm (u r))
      have hrew1 : ∑ r : Fin m, Real.sqrt (p r) * ((Real.sqrt (p r))⁻¹ * qNorm (u r)) =
          ∑ r : Fin m, qNorm (u r) := Finset.sum_congr rfl fun r _ ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp_pos r)).ne', one_mul]
      have hrew2 : ∑ r : Fin m, Real.sqrt (p r) ^ 2 = 1 := by
        rw [Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (hp_pos r).le, hsum_p]
      have hrew3 : ∑ r : Fin m, ((Real.sqrt (p r))⁻¹ * qNorm (u r)) ^ 2 =
          ∑ r : Fin m, (p r)⁻¹ * qNorm (u r) ^ 2 := Finset.sum_congr rfl fun r _ ↦ by
        rw [mul_pow, inv_pow, Real.sq_sqrt (hp_pos r).le]
      rw [hrew1, hrew2, one_mul, hrew3] at hcs'
      exact ht.trans hcs'
    have hmul_sq : 2 * ((p j)⁻¹ * qNorm (u j)) ^ 2 = 2 * (p j)⁻¹ ^ 2 * qNorm (u j) ^ 2 := by ring
    linarith
  rw [integral_real_comp_indep_fin hm' hJ_meas hJ_indep hJ_law hq_meas hq_int]
  have hterm : ∀ j : Fin m,
      ∫ ω, qNorm (remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j) ^ 2 ∂μ ≤
        2 * (p j)⁻¹ ^ 2 * ∫ ω, qNorm (Fcomp j (y ω) - ft j ω) ^ 2 ∂μ +
          2 * ∑ r : Fin m, (p r)⁻¹ * ∫ ω, qNorm (Fcomp r (y ω) - ft r ω) ^ 2 ∂μ := fun j ↦ by
    let sInt :=
      (integrable_finsetSum Finset.univ fun r _ ↦ (hu_int r).const_mul (p r)⁻¹).const_mul 2
    have hle := integral_mono (hq_int j)
      (((hu_int j).const_mul (2 * (p j)⁻¹ ^ 2)).add sInt) (hpw j)
    have hadd := integral_add ((hu_int j).const_mul (2 * (p j)⁻¹ ^ 2)) sInt
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun r _ ↦ (hu_int r).const_mul (p r)⁻¹] at hadd
    simp only [integral_const_mul] at hadd
    exact hle.trans_eq hadd
  calc
    ∑ j : Fin m, p j *
        ∫ ω, qNorm (remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j) ^ 2 ∂μ ≤
      ∑ j : Fin m, p j * (2 * (p j)⁻¹ ^ 2 * ∫ ω, qNorm (Fcomp j (y ω) - ft j ω) ^ 2 ∂μ +
        2 * ∑ r : Fin m, (p r)⁻¹ * ∫ ω, qNorm (Fcomp r (y ω) - ft r ω) ^ 2 ∂μ) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (hp_pos j).le
    _ = (∑ j : Fin m, 2 * ((p j)⁻¹ * ∫ ω, qNorm (Fcomp j (y ω) - ft j ω) ^ 2 ∂μ)) +
        (∑ j : Fin m, p j) *
          (2 * ∑ r : Fin m, (p r)⁻¹ * ∫ ω, qNorm (Fcomp r (y ω) - ft r ω) ^ 2 ∂μ) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        have hpj := (hp_pos j).ne'; field_simp [hpj]
    _ = 4 * ∑ j : Fin m, (p j)⁻¹ * ∫ ω, qNorm (Fcomp j (y ω) - ft j ω) ^ 2 ∂μ := by
      rw [hsum_p, one_mul, ← Finset.mul_sum]; ring

/-- Hilbert-norm variance-vs-second-moment bound for `remCenteredSample` (exact factor `1`, valid
for the ambient inner-product norm). -/
theorem integral_norm_remCenteredSample_sq_le
    {m' m₀ : MeasurableSpace Ω} (hm' : m' ≤ m₀) {μ : Measure Ω} [@IsProbabilityMeasure Ω m₀ μ]
    {m : ℕ} {J : Ω → Fin m} (hJ_meas : Measurable[m₀] J)
    (hJ_indep : Indep (MeasurableSpace.comap J inferInstance) m' μ)
    {p : Fin m → ℝ} (hp_pos : ∀ j, 0 < p j) (hJ_law : ∀ j, μ.real (J ⁻¹' {j}) = p j)
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    {y : Ω → E} (hy_mem : ∀ ω, y ω ∈ domG) {ft : Fin m → Ω → E}
    (hq_meas : ∀ j, StronglyMeasurable[m']
      (fun ω ↦ ‖remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j‖ ^ 2))
    (hq_int : ∀ j, Integrable
      (fun ω ↦ ‖remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j‖ ^ 2) μ)
    (hu_int : ∀ j, Integrable (fun ω ↦ ‖Fcomp j (y ω) - ft j ω‖ ^ 2) μ) :
    ∫ ω, ‖remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) (J ω)‖ ^ 2 ∂μ ≤
      ∑ j : Fin m, (p j)⁻¹ * ∫ ω, ‖Fcomp j (y ω) - ft j ω‖ ^ 2 ∂μ := by
  have hsum_p : ∑ j : Fin m, p j = 1 := @sum_law_eq_one Ω m₀ μ _ m J hJ_meas p hJ_law
  rw [integral_real_comp_indep_fin hm' hJ_meas hJ_indep hJ_law hq_meas hq_int]
  have hpw : ∀ ω, ∑ j : Fin m,
        p j * ‖remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j‖ ^ 2 ≤
      ∑ j : Fin m, (p j)⁻¹ * ‖Fcomp j (y ω) - ft j ω‖ ^ 2 := fun ω ↦ by
    let u : Fin m → E := fun j ↦ Fcomp j (y ω) - ft j ω
    let S : E := F (y ω) - ∑ r : Fin m, ft r ω
    have hS : ∑ j : Fin m, u j = S := by
      dsimp only [u, S]
      rw [Finset.sum_sub_distrib, ← isFiniteSumDecomp_iff.mp hsum (y ω) (hy_mem ω)]
    have hexp : ∑ j : Fin m, p j * ‖(p j)⁻¹ • u j - S‖ ^ 2 =
        (∑ j : Fin m, (p j)⁻¹ * ‖u j‖ ^ 2) - ‖S‖ ^ 2 := by
      have hterm : ∀ j : Fin m, p j * ‖(p j)⁻¹ • u j - S‖ ^ 2 =
          (p j)⁻¹ * ‖u j‖ ^ 2 - 2 * ⟪u j, S⟫_ℝ + p j * ‖S‖ ^ 2 := fun j ↦ by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp_pos j).le),
          real_inner_smul_left]
        have hpj := (hp_pos j).ne'; field_simp [hpj]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← sum_inner, hS, real_inner_self_eq_norm_sq, ← Finset.sum_mul,
        hsum_p, one_mul]
      ring
    simp only [remCenteredSample_apply]
    change ∑ j : Fin m, p j * ‖(p j)⁻¹ • u j - S‖ ^ 2 ≤ ∑ j : Fin m, (p j)⁻¹ * ‖u j‖ ^ 2
    rw [hexp]; linarith [sq_nonneg ‖S‖]
  have hl_eq : ∑ j : Fin m, p j *
        ∫ ω, ‖remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j‖ ^ 2 ∂μ =
      ∫ ω, ∑ j : Fin m, p j * ‖remCenteredSample F Fcomp p (y ω) (fun r ↦ ft r ω) j‖ ^ 2 ∂μ := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hq_int j).const_mul (p j)]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  have hr_eq : ∑ j : Fin m, (p j)⁻¹ * ∫ ω, ‖Fcomp j (y ω) - ft j ω‖ ^ 2 ∂μ =
      ∫ ω, ∑ j : Fin m, (p j)⁻¹ * ‖Fcomp j (y ω) - ft j ω‖ ^ 2 ∂μ := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hu_int j).const_mul (p j)⁻¹]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  rw [hl_eq, hr_eq]
  exact integral_mono
    (integrable_finsetSum Finset.univ fun j _ ↦ (hq_int j).const_mul (p j))
    (integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).const_mul (p j)⁻¹) hpw

end CenteredSampleBounds

end Papers.arxiv_2411_00979
