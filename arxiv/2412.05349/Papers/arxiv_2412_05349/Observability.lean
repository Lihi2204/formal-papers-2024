module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyasse Lamrani, Hanaa Zitane, Delfim F. M.
   Torres, "Controllability and observability of tempered fractional differential systems",
   arXiv:2412.05349, https://arxiv.org/abs/2412.05349, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2412_05349.SystemSolution

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Observability of Linear Tempered Fractional Differential Systems

Formalizes Section 3.2 ("Observability analysis", lines 716–907) of Ilyasse Lamrani, Hanaa Zitane,
and Delfim F. M. Torres, *Controllability and observability of tempered fractional differential
systems* (`arXiv:2412.05349`): the output map (`\eqref{system1}`–`\eqref{output}`), state
observability on $[0, t_f]$, the tempered observability Gramian $W_o[0, t_f]$ and initial-state
reconstruction (`\ref{Obs1}`, `\eqref{key1}`), the Kalman rank criterion (`\ref{theo4}`), and the
boundary characterization at $t_f = 0$.

## Main declarations

- `temperedOutput`, `IsObservableOn`, `isObservableOn_iff_zero_input`,
  `eqOn_of_isTemperedLinearSolution_of_isObservableOn`: output map, observability on $[0, t_f]$,
  input independence, and classical Caputo ODE uniqueness.
- `temperedObservabilityGramian`, `isSymm_temperedObservabilityGramian`,
  `dotProduct_temperedObservabilityGramian_mulVec`, `posSemidef_temperedObservabilityGramian`:
  tempered observability Gramian $W_o[0, t_f]$ for $\alpha > 0$, $t_f \ge 0$.
- `observabilityReconstruction`, `observabilityReconstruction_temperedOutput_zero`,
  `observabilityReconstruction_temperedOutput_sub`: initial-state reconstruction (`\eqref{key1}`).
- `isUnit_temperedObservabilityGramian_iff_posDef`,
  `isObservableOn_iff_posDef_temperedObservabilityGramian`,
  `isObservableOn_iff_isUnit_temperedObservabilityGramian`,
  `posDef_temperedObservabilityGramian_iff_isObservable`, `isObservableOn_iff_isObservable`,
  `isObservableOn_iff_observabilityRank_eq_card`, `isObservableOn_zero_iff`: Gramian and Kalman
  criteria (`\ref{Obs1}`, `\ref{theo4}`) for $t_f > 0$ and injectivity of $C$ at $t_f = 0$.

## Source correspondence (`Lamrani-Zitane-Torres-rv.tex`, `\label{sub:sec:Obs:Anal}`)

* `\eqref{system1}`–`\eqref{output}`, `\begin{dd}`: `temperedOutput`, `IsObservableOn`,
  `isObservableOn_iff_zero_input`, `eqOn_of_isTemperedLinearSolution_of_isObservableOn`.
* `\ref{Obs1}`, `\eqref{key1}`: `temperedObservabilityGramian`, `observabilityReconstruction`,
  `observabilityReconstruction_temperedOutput_zero`,
  `observabilityReconstruction_temperedOutput_sub`,
  `isObservableOn_iff_posDef_temperedObservabilityGramian`,
  `isObservableOn_iff_isUnit_temperedObservabilityGramian`.
* `\ref{theo4}`: `posDef_temperedObservabilityGramian_iff_isObservable`,
  `isObservableOn_iff_isObservable`, `isObservableOn_iff_observabilityRank_eq_card`,
  `isObservableOn_zero_iff`.
-/

public section

namespace Papers.arxiv_2412_05349

open Filter MeasureTheory Set
open scoped Matrix Topology

section Helpers

private lemma cont_exp (c : ℝ) : Continuous (fun t : ℝ ↦ Real.exp (c * t)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private noncomputable def mvL {n m : Type*} [Fintype m] (M : Matrix n m ℝ) :
    (m → ℝ) →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (M *ᵥ ·), map_add' := Matrix.mulVec_add M, map_smul' := Matrix.mulVec_smul M }

private lemma cont_mv {n m : Type*} [Fintype m] :
    Continuous (fun p : Matrix n m ℝ × (m → ℝ) ↦ p.1 *ᵥ p.2) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)

private lemma cont_exp_mlOne {n : Type*} [Fintype n] [DecidableEq n] {α ρ T : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) (w : n → ℝ) :
    ContinuousOn
      (fun t ↦ Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ w))
      (Icc 0 T) := by
  simp only [NormedAlgebra.mittagLefflerOne_def]
  exact (cont_exp (-ρ)).continuousOn.smul (cont_mv.comp_continuousOn
    (((Matrix.continuousOn_mittagLeffler_rpow_smul hα 1 A).mono
      fun _ (h : _ ∈ Icc 0 T) ↦ h.1).prodMk continuousOn_const))

section L2Helpers
open scoped Matrix.Norms.L2Operator

private noncomputable def mvR {n : Type*} [Fintype n] (v : n → ℝ) : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (· *ᵥ v), map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _,
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }

private noncomputable def transposeL {n : Type*} [Fintype n] : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := fun _ _ ↦ Matrix.transpose_add _ _,
      map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ }

private noncomputable def quadL {n : Type*} [Fintype n] (x : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x),
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add],
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private lemma cont_gramian_integrand {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {α ρ T : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (-2 * ρ * t) •
        ((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ * Cᵀ * C *
          NormedAlgebra.mittagLefflerOne α (t ^ α • A))) (Icc 0 T) := by
  have hml : ContinuousOn (fun t : ℝ ↦ NormedAlgebra.mittagLefflerOne α (t ^ α • A))
      (Icc 0 T) := by
    simp only [NormedAlgebra.mittagLefflerOne_def]
    exact (Matrix.continuousOn_mittagLeffler_rpow_smul hα 1 A).mono fun _ (h : _ ∈ Icc 0 T) ↦ h.1
  have hmlT := (transposeL (n := n)).continuous.comp_continuousOn hml
  refine ((cont_exp (-2 * ρ)).continuousOn.smul
    ((hmlT.mul (continuousOn_const (c := Cᵀ * C))).mul hml)).congr fun t _ ↦ ?_
  rw [Matrix.mul_assoc ((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ) Cᵀ C]; rfl

end L2Helpers

private lemma quad_integrand_eq {n p : Type*} [Fintype n] [Fintype p]
    (ρ t : ℝ) (M : Matrix n n ℝ) (C : Matrix p n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Real.exp (-2 * ρ * t) • (Mᵀ * Cᵀ * C * M)) *ᵥ x) =
      (C *ᵥ (Real.exp (-ρ * t) • (M *ᵥ x))) ⬝ᵥ (C *ᵥ (Real.exp (-ρ * t) • (M *ᵥ x))) := by
  have hexp : Real.exp (-2 * ρ * t) = Real.exp (-ρ * t) * Real.exp (-ρ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmat : x ⬝ᵥ ((Mᵀ * Cᵀ * C * M) *ᵥ x) = (C *ᵥ (M *ᵥ x)) ⬝ᵥ (C *ᵥ (M *ᵥ x)) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.smul_mulVec, dotProduct_smul, hmat, hexp, smul_eq_mul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma finsupp_quad_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) = (⇑x) ⬝ᵥ (M *ᵥ ⇑x) := by
  have hin : ∀ (i : n) (xi : ℝ),
      (x.sum fun j xj ↦ star xi * M i j * xj) = ∑ j : n, star xi * M i j * x j :=
    fun _ _ ↦ Finsupp.sum_fintype _ _ fun _ ↦ by simp
  simp_rw [hin]; rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private lemma posSemidef_of_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hsym : M.IsSymm) (hnn : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) : M.PosSemidef :=
  ⟨hsym, fun x ↦ by rw [finsupp_quad_eq]; exact hnn x⟩

private lemma posDef_of_pos {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hsym : M.IsSymm) (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) : M.PosDef :=
  ⟨hsym, fun x hx ↦ by
    rw [finsupp_quad_eq]
    exact hpos x (mt (fun h ↦ DFunLike.coe_injective (by simpa using h)) hx)⟩

private lemma ae_eq_zero_of_integral_Ioo_eq_zero {f : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hf_cont : ContinuousOn f (Icc 0 tf)) (hf_nn : ∀ t, 0 ≤ f t)
    (hint : (∫ t in Ioo (0 : ℝ) tf, f t) = 0) : ∀ t ∈ Icc (0 : ℝ) tf, f t = 0 := by
  have hae : f =ᵐ[volume.restrict (Ioo 0 tf)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nn)
      (hf_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hint
  have hoo : EqOn f 0 (Ioo 0 tf) := fun t ht ↦ by
    by_contra hne
    have hnhds : ∀ᶠ s in 𝓝 t, f s ≠ 0 :=
      ((hf_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually
        (isOpen_Ioi.mem_nhds (lt_of_le_of_ne (hf_nn t) (Ne.symm hne)))).mono
        fun _ hs ↦ ne_of_gt hs
    obtain ⟨U, hU_sub, hU_open, htU⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem hnhds (isOpen_Ioo.mem_nhds ht))
    have hU_pos : 0 < (volume.restrict (Ioo 0 tf)) U := by
      rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr fun _ hs ↦ (hU_sub hs).2]
      exact hU_open.measure_pos volume ⟨t, htU⟩
    exact hU_pos.ne' (le_bot_iff.mp ((measure_mono fun _ hs ↦ (hU_sub hs).1).trans_eq
      (ae_iff.mp hae)))
  intro t ht
  have : (𝓝[Ioo 0 tf] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo htf.ne]; exact ht)
  exact tendsto_nhds_unique ((hf_cont t ht).mono Ioo_subset_Icc_self)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hoo hs).symm))

end Helpers

section OutputAndObservability
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Output map $z(t) = C y(t) + D u(t)$ (`\eqref{output}`) for the linear tempered fractional
system (`\eqref{system1}`). -/
noncomputable def temperedOutput (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (y₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  C *ᵥ temperedVariationOfConstants α ρ A B y₀ u t + D *ᵥ u t

/-- Definitional unfolding of `temperedOutput`. -/
theorem temperedOutput_def (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (y₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    temperedOutput α ρ A B C D y₀ u t =
      C *ᵥ temperedVariationOfConstants α ρ A B y₀ u t + D *ᵥ u t := by rfl

/-- Zero-input specialization of `temperedOutput`. -/
@[simp, grind =] theorem temperedOutput_zero_input (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (y₀ : n → ℝ) (t : ℝ) :
    temperedOutput α ρ A B C D y₀ 0 t =
      C *ᵥ (Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀)) := by
  simp [temperedOutput_def]

/-- Difference of two output trajectories under the same input `u`. -/
theorem temperedOutput_sub (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (y₁ y₂ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    temperedOutput α ρ A B C D y₁ u t - temperedOutput α ρ A B C D y₂ u t =
      C *ᵥ (Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ (y₁ - y₂))) := by
  rw [temperedOutput_def, temperedOutput_def, temperedVariationOfConstants_def,
    temperedVariationOfConstants_def, Matrix.mulVec_add, Matrix.mulVec_add,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, ← smul_sub,
    ← Matrix.mulVec_sub]

/-- State observability on $[0, t_f]$ (`\begin{dd}`): distinct initial states produce distinct
outputs on $[0, t_f]$ under input $u$. -/
def IsObservableOn (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (tf : ℝ) (u : ℝ → m → ℝ) : Prop :=
  ∀ y₁ y₂ : n → ℝ,
    EqOn (temperedOutput α ρ A B C D y₁ u) (temperedOutput α ρ A B C D y₂ u) (Icc 0 tf) → y₁ = y₂

/-- Unfolding equivalence for `IsObservableOn`. -/
@[simp, grind =] theorem isObservableOn_iff (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (tf : ℝ) (u : ℝ → m → ℝ) :
    IsObservableOn α ρ A B C D tf u ↔ ∀ y₁ y₂ : n → ℝ,
      EqOn (temperedOutput α ρ A B C D y₁ u) (temperedOutput α ρ A B C D y₂ u) (Icc 0 tf) →
        y₁ = y₂ := by rfl

/-- Observability on $[0, t_f]$ is independent of $B$, $D$, and $u$, and reduces to the
zero-input unobservable subspace test. -/
theorem isObservableOn_iff_zero_input (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (tf : ℝ) (u : ℝ → m → ℝ) :
    IsObservableOn α ρ A B C D tf u ↔
      ∀ y₀ : n → ℝ, (∀ t ∈ Icc 0 tf,
        C *ᵥ (Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀)) = 0) →
          y₀ = 0 :=
  ⟨fun h y₀ hy₀ ↦ h y₀ 0 fun t ht ↦ sub_eq_zero.mp (by simpa [temperedOutput_sub] using hy₀ t ht),
   fun h y₁ y₂ heq ↦ sub_eq_zero.mp (h (y₁ - y₂) fun t ht ↦ by
     rw [← temperedOutput_sub α ρ A B C D y₁ y₂ u t, heq ht, sub_self])⟩

/-- Classical ODE corollary: under `IsObservableOn`, two classical Caputo tempered ODE solutions
with equal outputs on $[0, t_f]$ have equal initial states and agree on $[0, t_f]$. -/
theorem eqOn_of_isTemperedLinearSolution_of_isObservableOn {α ρ tf : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (htf : 0 ≤ tf) {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {D : Matrix p m ℝ} {y₁₀ y₂₀ : n → ℝ} {u : ℝ → m → ℝ} {y₁ y₂ : ℝ → n → ℝ}
    (hu : ContinuousOn u (Icc 0 tf)) (hobs : IsObservableOn α ρ A B C D tf u)
    (hy₁ : IsTemperedLinearSolution α ρ A B y₁₀ u tf y₁)
    (hy₂ : IsTemperedLinearSolution α ρ A B y₂₀ u tf y₂)
    (hz : ∀ t ∈ Icc 0 tf, C *ᵥ y₁ t + D *ᵥ u t = C *ᵥ y₂ t + D *ᵥ u t) :
    y₁₀ = y₂₀ ∧ EqOn y₁ y₂ (Icc 0 tf) := by
  have hy₁_eq := eqOn_temperedVariationOfConstants_of_isTemperedLinearSolution
    hα0 hα1 htf A B y₁₀ hu hy₁
  have hy₂_eq := eqOn_temperedVariationOfConstants_of_isTemperedLinearSolution
    hα0 hα1 htf A B y₂₀ hu hy₂
  have hinit : y₁₀ = y₂₀ := hobs y₁₀ y₂₀ fun t ht ↦ by
    simp only [temperedOutput_def, ← hy₁_eq ht, ← hy₂_eq ht]; exact hz t ht
  exact ⟨hinit, fun t ht ↦ by rw [hy₁_eq ht, hy₂_eq ht, hinit]⟩

end OutputAndObservability

section GramianAndReconstruction
open scoped Matrix.Norms.L2Operator
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Tempered observability Gramian $W_o[0, t_f]$ (`\ref{Obs1}`). -/
noncomputable def temperedObservabilityGramian (α ρ : ℝ) (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (tf : ℝ) : Matrix n n ℝ :=
  ∫ t in Ioo (0 : ℝ) tf, Real.exp (-2 * ρ * t) •
    ((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ * Cᵀ * C *
      NormedAlgebra.mittagLefflerOne α (t ^ α • A))

/-- Definitional unfolding of `temperedObservabilityGramian`. -/
theorem temperedObservabilityGramian_def (α ρ : ℝ) (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (tf : ℝ) :
    temperedObservabilityGramian α ρ A C tf =
      ∫ t in Ioo (0 : ℝ) tf, Real.exp (-2 * ρ * t) •
        ((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ * Cᵀ * C *
          NormedAlgebra.mittagLefflerOne α (t ^ α • A)) := by rfl

/-- For $t_f \le 0$, `temperedObservabilityGramian α ρ A C tf = 0`. -/
theorem temperedObservabilityGramian_of_le {α ρ : ℝ} (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {tf : ℝ} (htf : tf ≤ 0) : temperedObservabilityGramian α ρ A C tf = 0 := by
  rw [temperedObservabilityGramian_def, Ioo_eq_empty_of_le htf, setIntegral_empty]

/-- At $t_f = 0$, `temperedObservabilityGramian α ρ A C 0 = 0`. -/
@[simp, grind =] theorem temperedObservabilityGramian_same (α ρ : ℝ) (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) : temperedObservabilityGramian α ρ A C 0 = 0 :=
  temperedObservabilityGramian_of_le A C le_rfl

/-- Integrability of the Gramian integrand on $(0, t_f)$ for $\alpha > 0$, $t_f \ge 0$. -/
theorem integrableOn_temperedObservabilityGramian_integrand {α ρ tf : ℝ} (hα : 0 < α)
    (htf : 0 ≤ tf) (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * ρ * t) •
      ((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ * Cᵀ * C *
        NormedAlgebra.mittagLefflerOne α (t ^ α • A))) (Ioo 0 tf) :=
  htf.eq_or_lt.elim (fun h ↦ by simp [← h]) fun _ ↦
    (cont_gramian_integrand (ρ := ρ) (T := tf) hα A C).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self

/-- Symmetry of the tempered observability Gramian $W_o[0, t_f]$. -/
theorem isSymm_temperedObservabilityGramian {α ρ tf : ℝ} (hα : 0 < α) (htf : 0 ≤ tf)
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) : (temperedObservabilityGramian α ρ A C tf).IsSymm := by
  rw [Matrix.IsSymm, temperedObservabilityGramian_def]
  change transposeL (∫ t in Ioo (0 : ℝ) tf, _) = _
  rw [← transposeL.integral_comp_comm
    (integrableOn_temperedObservabilityGramian_integrand hα htf A C)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  change (Real.exp (-2 * ρ * t) • ((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ * Cᵀ * C *
    NormedAlgebra.mittagLefflerOne α (t ^ α • A)))ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc Cᵀ C]

/-- Quadratic form identity: $x \cdot (W_o[0, t_f] x) =
\int_0^{t_f} \|C e^{-\rho t} E_\alpha(t^\alpha A) x\|_2^2\,\mathrm{d}t$. -/
theorem dotProduct_temperedObservabilityGramian_mulVec {α ρ tf : ℝ} (hα : 0 < α)
    (htf : 0 ≤ tf) (A : Matrix n n ℝ) (C : Matrix p n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (temperedObservabilityGramian α ρ A C tf *ᵥ x) =
      ∫ t in Ioo (0 : ℝ) tf,
        (C *ᵥ (Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ x))) ⬝ᵥ
          (C *ᵥ (Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ x))) := by
  rw [temperedObservabilityGramian_def]; change quadL x (∫ t in Ioo (0 : ℝ) tf, _) = _
  rw [← (quadL x).integral_comp_comm
    (integrableOn_temperedObservabilityGramian_integrand hα htf A C)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
    quad_integrand_eq ρ t (NormedAlgebra.mittagLefflerOne α (t ^ α • A)) C x

/-- Positive semidefiniteness of $W_o[0, t_f]$ for $\alpha > 0$, $t_f \ge 0$. -/
theorem posSemidef_temperedObservabilityGramian {α ρ tf : ℝ} (hα : 0 < α) (htf : 0 ≤ tf)
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (temperedObservabilityGramian α ρ A C tf).PosSemidef :=
  posSemidef_of_nonneg (isSymm_temperedObservabilityGramian hα htf A C) fun x ↦ by
    rw [dotProduct_temperedObservabilityGramian_mulVec hα htf A C x]
    exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Initial-state reconstruction operator (`\eqref{key1}`) from output history `z` on $(0, t_f)$. -/
noncomputable def observabilityReconstruction (α ρ : ℝ) (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (tf : ℝ) (z : ℝ → p → ℝ) : n → ℝ :=
  (temperedObservabilityGramian α ρ A C tf)⁻¹ *ᵥ
    ∫ t in Ioo (0 : ℝ) tf,
      Real.exp (-ρ * t) • (((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ * Cᵀ) *ᵥ z t)

/-- Definitional unfolding of `observabilityReconstruction`. -/
theorem observabilityReconstruction_def (α ρ : ℝ) (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (tf : ℝ) (z : ℝ → p → ℝ) :
    observabilityReconstruction α ρ A C tf z =
      (temperedObservabilityGramian α ρ A C tf)⁻¹ *ᵥ
        ∫ t in Ioo (0 : ℝ) tf,
          Real.exp (-ρ * t) • (((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ * Cᵀ) *ᵥ z t) := by
  rfl

/-- Exact initial-state reconstruction from zero-input output (`\eqref{key1}`). -/
theorem observabilityReconstruction_temperedOutput_zero {m : Type*} [Fintype m]
    {α ρ tf : ℝ} (hα : 0 < α) (htf : 0 ≤ tf) {A : Matrix n n ℝ} (B : Matrix n m ℝ)
    {C : Matrix p n ℝ} (D : Matrix p m ℝ) (y₀ : n → ℝ)
    (hunit : IsUnit (temperedObservabilityGramian α ρ A C tf)) :
    observabilityReconstruction α ρ A C tf (temperedOutput α ρ A B C D y₀ 0) = y₀ := by
  rw [observabilityReconstruction_def]
  have hint := integrableOn_temperedObservabilityGramian_integrand (ρ := ρ) hα htf A C
  have heq : (∫ t in Ioo (0 : ℝ) tf, Real.exp (-ρ * t) •
      (((NormedAlgebra.mittagLefflerOne α (t ^ α • A))ᵀ * Cᵀ) *ᵥ
        temperedOutput α ρ A B C D y₀ 0 t)) =
      temperedObservabilityGramian α ρ A C tf *ᵥ y₀ := by
    change _ = mvR y₀ (temperedObservabilityGramian α ρ A C tf)
    rw [temperedObservabilityGramian_def, ← (mvR y₀).integral_comp_comm hint]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [temperedOutput_zero_input, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul,
      ← Real.exp_add, show -ρ * t + -ρ * t = -2 * ρ * t by ring, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact (Matrix.smul_mulVec _ _ _).symm
  rw [heq, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Exact initial-state reconstruction under arbitrary input `u` after subtracting forced response
and feedthrough (`\eqref{key1}`). -/
theorem observabilityReconstruction_temperedOutput_sub {m : Type*} [Fintype m]
    {α ρ tf : ℝ} (hα : 0 < α) (htf : 0 ≤ tf) {A : Matrix n n ℝ} (B : Matrix n m ℝ)
    {C : Matrix p n ℝ} (D : Matrix p m ℝ) (y₀ : n → ℝ) (u : ℝ → m → ℝ)
    (hunit : IsUnit (temperedObservabilityGramian α ρ A C tf)) :
    observabilityReconstruction α ρ A C tf
      (fun t ↦ temperedOutput α ρ A B C D y₀ u t -
        C *ᵥ temperedDuhamelConvolution α ρ A B u t - D *ᵥ u t) = y₀ := by
  have hsub : (fun t ↦ temperedOutput α ρ A B C D y₀ u t -
      C *ᵥ temperedDuhamelConvolution α ρ A B u t - D *ᵥ u t) =
      temperedOutput α ρ A B C D y₀ 0 := by
    funext t; rw [temperedOutput_def, temperedVariationOfConstants_def, Matrix.mulVec_add,
      temperedOutput_zero_input]; abel
  rw [hsub]; exact observabilityReconstruction_temperedOutput_zero hα htf B D y₀ hunit

end GramianAndReconstruction

section MainObservabilityTheorems
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Theorem `\ref{theo4}` (Kalman state observability)**: for $\alpha > 0$ and $t_f > 0$, the
system is observable on $[0, t_f]$ iff `Matrix.IsObservable A C`. -/
theorem isObservableOn_iff_isObservable {α ρ tf : ℝ} (hα : 0 < α) (htf : 0 < tf)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (u : ℝ → m → ℝ) :
    IsObservableOn α ρ A B C D tf u ↔ Matrix.IsObservable A C := by
  rw [isObservableOn_iff_zero_input, Matrix.isObservable_iff_forall_eq_zero]
  constructor
  · intro hobs y₀ hpow; refine hobs y₀ fun t _ ↦ ?_
    open scoped Matrix.Norms.L2Operator in
    have hhs := (Matrix.mittagLeffler_hasSum hα 1 (t ^ α • A)).mapL (mvR y₀)
    have hCml : C *ᵥ (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀) = 0 := by
      ext i
      have hcoord : ∀ j : n, HasSum
          (fun k : ℕ ↦ (((Real.Gamma (α * k + 1))⁻¹ • (t ^ α • A) ^ k) *ᵥ y₀) j)
          ((NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀) j) := fun j ↦ by
        rw [NormedAlgebra.mittagLefflerOne_def]
        exact hhs.mapL (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j)
      have hsum := hasSum_sum (s := (Finset.univ : Finset n)) fun j _ ↦ (hcoord j).mul_left (C i j)
      have hzero : (fun k : ℕ ↦ ∑ j : n, C i j *
          (((Real.Gamma (α * k + 1))⁻¹ • (t ^ α • A) ^ k) *ᵥ y₀) j) = fun _ ↦ 0 := by
        ext k; change (C *ᵥ (((Real.Gamma (α * k + 1))⁻¹ • (t ^ α • A) ^ k) *ᵥ y₀)) i = 0
        rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec, hpow k, smul_zero, smul_zero, Pi.zero_apply]
      rw [hzero] at hsum; exact (hasSum_zero.unique hsum).symm
    rw [Matrix.mulVec_smul, hCml, smul_zero]
  · intro hkal y₀ hy₀
    refine hkal y₀ (Matrix.forall_mulVec_pow_eq_zero_of_mittagLeffler hα zero_lt_one htf
      fun t ht ↦ ?_)
    have h0 := hy₀ t (Ioo_subset_Icc_self ht)
    rw [Matrix.mulVec_smul, smul_eq_zero, NormedAlgebra.mittagLefflerOne_def] at h0
    exact h0.resolve_left (Real.exp_pos _).ne'

/-- **Boundary case $t_f = 0$**: for $\alpha \neq 0$, the system is observable on $[0, 0]$ iff
$y_0 \mapsto C y_0$ is injective. -/
theorem isObservableOn_zero_iff {α : ℝ} (hα : α ≠ 0) (ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (u : ℝ → m → ℝ) :
    IsObservableOn α ρ A B C D 0 u ↔ Function.Injective C.mulVec := by
  rw [isObservableOn_iff_zero_input]
  simp only [Icc_self, mem_singleton_iff, forall_eq, mul_zero, Real.exp_zero, one_smul,
    Real.zero_rpow hα, zero_smul, NormedAlgebra.mittagLefflerOne_zero, Matrix.one_mulVec]
  exact ⟨fun h y₁ y₂ heq ↦ sub_eq_zero.mp (h (y₁ - y₂) (by rw [Matrix.mulVec_sub, heq, sub_self])),
    fun hinj y₀ hy₀ ↦ hinj (by simpa [Matrix.mulVec_zero] using hy₀)⟩

section GramianAndKalman
variable [Fintype p]

/-- A symmetric positive semidefinite tempered observability Gramian is a unit if and only if
it is positive definite. -/
theorem isUnit_temperedObservabilityGramian_iff_posDef {α ρ tf : ℝ} (hα : 0 < α)
    (htf : 0 ≤ tf) (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsUnit (temperedObservabilityGramian α ρ A C tf) ↔
      (temperedObservabilityGramian α ρ A C tf).PosDef := by
  let W := temperedObservabilityGramian α ρ A C tf
  have hpsd : W.PosSemidef := posSemidef_temperedObservabilityGramian hα htf A C
  constructor
  · intro hunit
    refine posDef_of_pos (isSymm_temperedObservabilityGramian hα htf A C) fun x hx ↦
      lt_of_le_of_ne (by simpa using hpsd.dotProduct_mulVec_nonneg x) (Ne.symm fun hzero ↦ hx ?_)
    have hzero' : x ⬝ᵥ (W *ᵥ x) = 0 := hzero
    have hmul : W *ᵥ x = 0 := by
      have horth : ∀ y : n → ℝ, y ⬝ᵥ (W *ᵥ x) = 0 := fun y ↦ by
        by_contra hy
        have hsym : x ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            (isSymm_temperedObservabilityGramian hα htf A C).eq, dotProduct_comm]
        let a := y ⬝ᵥ (W *ᵥ y); let b := y ⬝ᵥ (W *ᵥ x); let t := -b / (a + 1)
        have ha : 0 ≤ a := by simpa [a] using hpsd.dotProduct_mulVec_nonneg y
        have ha1 : 0 < a + 1 := by linarith
        have hcalc : (x + t • y) ⬝ᵥ (W *ᵥ (x + t • y)) = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
          calc (x + t • y) ⬝ᵥ (W *ᵥ (x + t • y)) = 2 * t * b + t ^ 2 * a := by
                simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
                  dotProduct_smul, smul_dotProduct, smul_eq_mul, hzero', hsym, a, b]; ring
            _ = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by dsimp [t]; field_simp [ha1.ne']; ring
        have hlt : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 := div_neg_of_neg_of_pos
          (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hy) (by linarith))) (sq_pos_of_pos ha1)
        have hnn' : 0 ≤ (x + t • y) ⬝ᵥ (W *ᵥ (x + t • y)) := by
          simpa using hpsd.dotProduct_mulVec_nonneg (x + t • y)
        linarith
      exact dotProduct_self_eq_zero.mp (horth (W *ᵥ x))
    rw [← Matrix.one_mulVec x, ← Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit), ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  · exact fun hpos ↦ (Matrix.isUnit_iff_isUnit_det _).mpr hpos.det_pos.ne'.isUnit

/-- **Theorem `\ref{Obs1}` (Gramian PD form)**: for $\alpha > 0$ and $t_f > 0$, the system is
observable on $[0, t_f]$ iff `temperedObservabilityGramian α ρ A C tf` is positive definite. -/
theorem isObservableOn_iff_posDef_temperedObservabilityGramian {α ρ tf : ℝ} (hα : 0 < α)
    (htf : 0 < tf) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (u : ℝ → m → ℝ) :
    IsObservableOn α ρ A B C D tf u ↔ (temperedObservabilityGramian α ρ A C tf).PosDef := by
  rw [isObservableOn_iff_zero_input]
  let W := temperedObservabilityGramian α ρ A C tf
  have hpsd : W.PosSemidef := posSemidef_temperedObservabilityGramian hα htf.le A C
  let w : (n → ℝ) → ℝ → (p → ℝ) := fun y₀ t ↦
    C *ᵥ (Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀))
  have hw_cont : ∀ y₀, ContinuousOn (fun t ↦ w y₀ t ⬝ᵥ w y₀ t) (Icc 0 tf) := fun y₀ ↦ by
    have hc : ContinuousOn (w y₀) (Icc 0 tf) :=
      (mvL C).continuous.comp_continuousOn (cont_exp_mlOne hα A y₀)
    exact (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd)).comp_continuousOn (hc.prodMk hc)
  constructor
  · intro hobs
    refine posDef_of_pos (isSymm_temperedObservabilityGramian hα htf.le A C) fun y₀ hy₀ ↦
      lt_of_le_of_ne (by simpa using hpsd.dotProduct_mulVec_nonneg y₀)
        (Ne.symm fun hzero ↦ hy₀ (hobs y₀ fun t ht ↦ ?_))
    rw [dotProduct_temperedObservabilityGramian_mulVec hα htf.le A C y₀] at hzero
    exact dotProduct_self_eq_zero.mp (ae_eq_zero_of_integral_Ioo_eq_zero htf (hw_cont y₀)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) hzero t ht)
  · intro hpos y₀ hy₀; by_contra hyne
    have hlt : 0 < y₀ ⬝ᵥ (W *ᵥ y₀) := by simpa using hpos.dotProduct_mulVec_pos hyne
    have hzero : y₀ ⬝ᵥ (W *ᵥ y₀) = 0 := by
      rw [dotProduct_temperedObservabilityGramian_mulVec hα htf.le A C y₀]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [hy₀ t (Ioo_subset_Icc_self ht), dotProduct_zero]
    linarith

/-- **Theorem `\ref{Obs1}` (Gramian invertibility form)**: for $\alpha > 0$ and $t_f > 0$, the
system is observable on $[0, t_f]$ iff `temperedObservabilityGramian α ρ A C tf` is a unit. -/
theorem isObservableOn_iff_isUnit_temperedObservabilityGramian {α ρ tf : ℝ} (hα : 0 < α)
    (htf : 0 < tf) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (u : ℝ → m → ℝ) :
    IsObservableOn α ρ A B C D tf u ↔ IsUnit (temperedObservabilityGramian α ρ A C tf) :=
  (isObservableOn_iff_posDef_temperedObservabilityGramian hα htf A B C D u).trans
    (isUnit_temperedObservabilityGramian_iff_posDef hα htf.le A C).symm

/-- **Theorem `\ref{theo4}` (Gramian vs. Kalman observability)**: for $\alpha > 0$ and $t_f > 0$,
`temperedObservabilityGramian α ρ A C tf` is positive definite iff `Matrix.IsObservable A C`. -/
theorem posDef_temperedObservabilityGramian_iff_isObservable {α ρ tf : ℝ} (hα : 0 < α)
    (htf : 0 < tf) (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (temperedObservabilityGramian α ρ A C tf).PosDef ↔ Matrix.IsObservable A C :=
  (isObservableOn_iff_posDef_temperedObservabilityGramian hα htf A (0 : Matrix n Empty ℝ) C
      (0 : Matrix p Empty ℝ) 0).symm.trans
    (isObservableOn_iff_isObservable hα htf A (0 : Matrix n Empty ℝ) C (0 : Matrix p Empty ℝ) 0)

/-- **Theorem `\ref{theo4}` (Kalman rank condition)**: for $\alpha > 0$ and $t_f > 0$, the system
is observable on $[0, t_f]$ iff $\mathrm{rank}\,Q_o = n$. -/
theorem isObservableOn_iff_observabilityRank_eq_card {α ρ tf : ℝ} (hα : 0 < α)
    (htf : 0 < tf) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (u : ℝ → m → ℝ) :
    IsObservableOn α ρ A B C D tf u ↔ Matrix.observabilityRank A C = Fintype.card n :=
  (isObservableOn_iff_isObservable hα htf A B C D u).trans
    (Matrix.observabilityRank_eq_card_iff_isObservable A C).symm

end GramianAndKalman
end MainObservabilityTheorems
end Papers.arxiv_2412_05349
