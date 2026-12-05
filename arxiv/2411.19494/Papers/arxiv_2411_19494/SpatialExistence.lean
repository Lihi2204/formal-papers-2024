module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19494.FrenetReductions

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and Real-Part Uniqueness of Spatial Dual Curves

Formalizes the spatial dual curve existence theorem in Section 4 of Rafael López, *Differential
geometry of curves in dual space* (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 476–520),
proved under standard Lean axioms:

1. **Global linear ODE existence on open intervals**: pulling back `ODE.nonautFlowGlobal` along an
   orientation-preserving smooth diffeomorphism `ℝ ≃ I` gives global $C^1$ solutions on any open
   interval $I \subseteq \mathbb{R}$ for nonautonomous linear systems $u'(s) = M(s) u(s) + c(s)$.
2. **Fundamental existence theorem for unit-speed space curves**: integrating the skew-symmetric
   Frenet–Serret frame system on $I$ produces a $C^3$ unit-speed curve $\alpha : \mathbb{R} \to
   \mathbb{R}^3$ with prescribed $C^1$ curvature $k_1 > 0$ and torsion $\tau_1$.
3. **Rigid-motion uniqueness on open intervals**: any two $C^3$ unit-speed space curves on an open
   interval $I$ sharing strictly positive curvature and torsion differ by a unique proper Euclidean
   rigid motion of $\mathbb{R}^3$.
4. **Spatial dual curve existence and real-part uniqueness**: solving the normal-plane linear ODE
   system for $x(s), y(s)$ and integrating $\beta'(s) = x(s) N_\alpha(s) + y(s) B_\alpha(s)$
   produces a $C^3$ arc-length dual curve $\gamma : \mathbb{R} \to \mathbb{D}^3$ on $I$ with
   prescribed dual curvature $k_0$ ($\mathrm{Re}(k_0) > 0$) and dual torsion $\tau_0$, whose real
   part is unique up to a proper rigid motion of $\mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2411_19494.exists_linear_ode_on_openInterval`: global $C^1$ existence for linear
  ODE systems on `Real.IsOpenInterval I`.
- `Papers.arxiv_2411_19494.exists_unitSpeed_spaceCurve_of_frenet`: existence of a $C^3$
  unit-speed space curve on `I` with prescribed positive curvature and torsion.
- `Papers.arxiv_2411_19494.existsUnique_rigidMotion_spaceCurve_of_frenet_eq`,
  `Papers.arxiv_2411_19494.exists_rigidMotion_spaceCurve_of_frenet_eq`: proper rigid-motion
  uniqueness of $C^3$ unit-speed space curves on `Real.IsOpenInterval I`.
- `Papers.arxiv_2411_19494.contDiffOn_dualNumber_iff`,
  `Papers.arxiv_2411_19494.exists_dualCurve_of_dualCurvature_dualTorsion_parts`,
  `Papers.arxiv_2411_19494.exists_dualCurve_of_dualCurvature_dualTorsion`: existence and
  real-part congruence uniqueness of spatial arc-length dual curves with prescribed dual curvature
  and dual torsion.

## Source correspondence

- Section 4 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 476–520):
  `exists_linear_ode_on_openInterval`, `exists_unitSpeed_spaceCurve_of_frenet`,
  `exists_rigidMotion_spaceCurve_of_frenet_eq`,
  `exists_dualCurve_of_dualCurvature_dualTorsion_parts`, and
  `exists_dualCurve_of_dualCurvature_dualTorsion` (Theorem 4.2, `\eqref{kt}`,
  `\eqref{k2}`, `\eqref{b3}`, `\eqref{k3}`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductGeometry Matrix MeasureTheory Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Interval Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19494

/-! ### 1. Global Linear ODE Existence on Open Intervals -/

private lemma contDiffOn_nat_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : IsOpen I) {m : ℕ} {F g : ℝ → E}
    (hderiv : ∀ t ∈ I, HasDerivAt F (g t) t) (hg : ContDiffOn ℝ m g I) :
    ContDiffOn ℝ (m + 1 : ℕ) F I := by
  rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt,
    fun htop ↦ by simp at htop, hg.congr fun t ht ↦ (hderiv t ht).deriv⟩

private lemma hasDerivAt_intervalIntegral_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {f : ℝ → E} (hf : ContinuousOn f I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ ∫ u in s₀..t, f u) (f s) s := by
  have hIopen : IsOpen I := hI.isOpen
  have hIord : I.OrdConnected := hI.ordConnected
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hIord.uIcc_subset hs₀ hs)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hIopen s hs)
    (hf.continuousAt (hIopen.mem_nhds hs))

private lemma hasDerivAt_vec3 {f₁ f₂ f₃ : ℝ → ℝ} {f₁' f₂' f₃' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) (h₃ : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![f₁', f₂', f₃']) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₁', f₂', f₃'] : EuclideanSpace ℝ (Fin 3)) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₁', f₂', f₃'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma contDiffOn_vec3 {k : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ} {I : Set ℝ}
    (h₁ : ContDiffOn ℝ k f₁ I) (h₂ : ContDiffOn ℝ k f₂ I) (h₃ : ContDiffOn ℝ k f₃ I) :
    ContDiffOn ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3))) I := by
  rw [contDiffOn_piLp]; intro i; fin_cases i <;> assumption

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {X : Type*} [TopologicalSpace X]
    {f : ι → X → ℝ} {A : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum {ι : Type*} (s : Finset ι) {X : Type*} [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  rw [← continuousOn_univ]
  exact continuousOn_sum s fun i hi ↦ (hf i hi).continuousOn

private lemma hasDerivAt_pi_apply {m : ℕ} {w : ℝ → Fin m → ℝ} {w' : Fin m → ℝ} {s : ℝ}
    (hw : HasDerivAt w w' s) (i : Fin m) :
    HasDerivAt (fun t ↦ w t i) (w' i) s := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
      hw

private lemma contDiffOn_pi_apply {m : ℕ} {k : WithTop ℕ∞} {w : ℝ → Fin m → ℝ} {I : Set ℝ}
    (hw : ContDiffOn ℝ k w I) (i : Fin m) :
    ContDiffOn ℝ k (fun t ↦ w t i) I :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).contDiff.comp_contDiffOn hw

private lemma continuousOn_mulVec {m : ℕ} {I : Set ℝ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {u : ℝ → Fin m → ℝ} (hM : ContinuousOn M I) (hu : ContinuousOn u I) :
    ContinuousOn (fun s ↦ M s *ᵥ u s) I := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  change ContinuousOn (fun s ↦ ∑ j : Fin m, M s i j * u s j) I
  refine continuousOn_sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ M s i j) I :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hM)
  have huj : ContinuousOn (fun s ↦ u s j) I := (continuous_apply j).comp_continuousOn hu
  exact hMij.mul huj

/-- Global existence, $C^1$ regularity, and uniqueness of solutions to nonautonomous linear
differential systems $u'(s) = M(s) u(s) + c(s)$ on an open interval $I \subseteq \mathbb{R}$. -/
theorem exists_linear_ode_on_openInterval {m : ℕ} {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {c : ℝ → Fin m → ℝ}
    (hM : ContinuousOn M I) (hc : ContinuousOn c I) (u₀ : Fin m → ℝ) :
    ∃ u : ℝ → Fin m → ℝ, ContDiffOn ℝ 1 u I ∧ u s₀ = u₀ ∧
      (∀ s ∈ I, HasDerivAt u (M s *ᵥ u s + c s) s) ∧
      (∀ u₂ : ℝ → Fin m → ℝ, u₂ s₀ = u₀ →
        (∀ s ∈ I, HasDerivAt u₂ (M s *ᵥ u₂ s + c s) s) → EqOn u₂ u I) := by
  have hIopen : IsOpen I := hI.isOpen
  obtain ⟨ψ, φ, hψ_cd, hφ_cd, hψ_mem, hψ_pos, _, hψφ⟩ :=
    openInterval_exists_contDiff_diffeo_univ hI
  have hψ'_cont : Continuous (deriv ψ) :=
    (hψ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
  have hMψ_cont : Continuous (fun τ ↦ M (ψ τ)) := hM.comp_continuous hψ_cd.continuous hψ_mem
  have hcψ_cont : Continuous (fun τ ↦ c (ψ τ)) := hc.comp_continuous hψ_cd.continuous hψ_mem
  let F : ℝ → (Fin m → ℝ) → (Fin m → ℝ) :=
    fun τ v ↦ deriv ψ τ • (M (ψ τ) *ᵥ v + c (ψ τ))
  have hF_cont : Continuous (Function.uncurry F) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun p : ℝ × (Fin m → ℝ) ↦
      deriv ψ p.1 * ((∑ j : Fin m, M (ψ p.1) i j * p.2 j) + c (ψ p.1) i))
    refine (hψ'_cont.comp continuous_fst).mul (Continuous.add ?_ ?_)
    · refine continuous_sum Finset.univ fun j _ ↦ ?_
      have h1 : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ M (ψ p.1) i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp (hMψ_cont.comp continuous_fst))
      exact h1.mul ((continuous_apply j).comp continuous_snd)
    · exact (continuous_apply i).comp (hcψ_cont.comp continuous_fst)
  let L : ℝ → ℝ := fun τ ↦ |deriv ψ τ| * ∑ i : Fin m, ∑ j : Fin m, |M (ψ τ) i j|
  have hL_cont : Continuous L := by
    refine hψ'_cont.abs.mul (continuous_sum Finset.univ fun i _ ↦ ?_)
    refine continuous_sum Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp hMψ_cont)).abs
  have hF_lip_pt : ∀ τ : ℝ, ∀ x y : Fin m → ℝ, ‖F τ x - F τ y‖ ≤ L τ * ‖x - y‖ := by
    intro τ x y
    have hL_nn : 0 ≤ L τ := by
      refine mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))).mpr fun i ↦ ?_
    have hdiff : (F τ x - F τ y) i = deriv ψ τ * ∑ j : Fin m, M (ψ τ) i j * (x j - y j) := by
      simp only [F, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec, dotProduct]
      rw [← mul_sub, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
    rw [Real.norm_eq_abs, hdiff, abs_mul]
    have hsum1 : |∑ j : Fin m, M (ψ τ) i j * (x j - y j)| ≤
        ∑ j : Fin m, |M (ψ τ) i j| * ‖x - y‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (abs_nonneg _)
    have hsum2 : (∑ j : Fin m, |M (ψ τ) i j|) ≤
        ∑ i' : Fin m, ∑ j : Fin m, |M (ψ τ) i' j| :=
      Finset.single_le_sum (f := fun i' : Fin m ↦ ∑ j : Fin m, |M (ψ τ) i' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc |deriv ψ τ| * |∑ j : Fin m, M (ψ τ) i j * (x j - y j)|
        ≤ |deriv ψ τ| * ∑ j : Fin m, |M (ψ τ) i j| * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left hsum1 (abs_nonneg _)
      _ = |deriv ψ τ| * ((∑ j : Fin m, |M (ψ τ) i j|) * ‖x - y‖) := by
          rw [Finset.sum_mul]
      _ ≤ |deriv ψ τ| * ((∑ i' : Fin m, ∑ j : Fin m, |M (ψ τ) i' j|) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsum2 (norm_nonneg _)) (abs_nonneg _)
      _ = L τ * ‖x - y‖ := by dsimp [L]; ring
  let v : ℝ → Fin m → ℝ := ODE.nonautFlowGlobal F (φ s₀) u₀
  have hv_deriv : ∀ τ : ℝ, HasDerivAt v (F τ (v τ)) τ := fun τ ↦ by
    let a : ℝ := min (φ s₀) τ - 1
    let b : ℝ := max (φ s₀) τ + 1
    have ht₀ : φ s₀ ∈ Icc a b :=
      ⟨by linarith [min_le_left (φ s₀) τ], by linarith [le_max_left (φ s₀) τ]⟩
    have hτ : τ ∈ Ioo a b :=
      ⟨by linarith [min_le_right (φ s₀) τ], by linarith [le_max_right (φ s₀) τ]⟩
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc a b) hL_cont.continuousOn
    let K' : ℝ := max K 0
    have hF_lip : ∀ r ∈ Icc a b, ∀ x y, ‖F r x - F r y‖ ≤ K' * ‖x - y‖ := fun r hr x y ↦ by
      have hLr0 : |L r| ≤ K := by simpa [Real.norm_eq_abs] using hK r hr
      have hLr : L r ≤ K' := (le_abs_self _).trans (hLr0.trans (le_max_left K 0))
      exact (hF_lip_pt r x y).trans (mul_le_mul_of_nonneg_right hLr (norm_nonneg _))
    have hv_eq : ∀ r ∈ Icc a b, v r = ODE.nonautFlow F a b (φ s₀) u₀ r := fun r hr ↦
      ODE.nonautFlowGlobal_eq_nonautFlow ht₀ hr hF_cont.continuousOn hF_lip u₀
    rw [hv_eq τ (Ioo_subset_Icc_self hτ)]
    exact (ODE.hasDerivAt_nonautFlow ht₀ hF_cont.continuousOn hF_lip u₀
      hτ).congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hτ.1 hτ.2) hv_eq)
  let u : ℝ → Fin m → ℝ := fun s ↦ v (φ s)
  have hu_init : u s₀ = u₀ := ODE.nonautFlowGlobal_init F (φ s₀) u₀
  have hφ_deriv : ∀ s ∈ I, HasDerivAt φ (deriv ψ (φ s))⁻¹ s := fun s hs ↦ by
    have hφ_at : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.differentiableOn (by simp)).differentiableAt (hIopen.mem_nhds hs)).hasDerivAt
    have hψ_at : HasDerivAt ψ (deriv ψ (φ s)) (φ s) :=
      ((hψ_cd.differentiable (by simp)).differentiableAt).hasDerivAt
    have hcomp : HasDerivAt (fun t ↦ ψ (φ t)) (deriv ψ (φ s) * deriv φ s) s :=
      hψ_at.comp s hφ_at
    have hid : HasDerivAt (fun t ↦ ψ (φ t)) 1 s :=
      (hasDerivAt_id s).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hIopen.mem_nhds hs) fun t ht ↦ hψφ t ht)
    have hmul : deriv ψ (φ s) * deriv φ s = 1 := hcomp.unique hid
    have hne : deriv ψ (φ s) ≠ 0 := (hψ_pos (φ s)).ne'
    have hval : deriv φ s = (deriv ψ (φ s))⁻¹ := by
      calc deriv φ s = (deriv ψ (φ s))⁻¹ * (deriv ψ (φ s) * deriv φ s) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = (deriv ψ (φ s))⁻¹ := by rw [hmul, mul_one]
    exact hval ▸ hφ_at
  have hu_deriv : ∀ s ∈ I, HasDerivAt u (M s *ᵥ u s + c s) s := fun s hs ↦ by
    have hsc := (hv_deriv (φ s)).scomp s (hφ_deriv s hs)
    refine hsc.congr_deriv ?_
    dsimp only [F, u]
    rw [smul_smul, inv_mul_cancel₀ (hψ_pos (φ s)).ne', one_smul, hψφ s hs]
  have hu_cont : ContinuousOn u I := fun s hs ↦
    (hu_deriv s hs).continuousAt.continuousWithinAt
  have hrhs_cd0 : ContDiffOn ℝ (0 : ℕ) (fun s ↦ M s *ᵥ u s + c s) I :=
    contDiffOn_zero.mpr ((continuousOn_mulVec hM hu_cont).add hc)
  have hu_uniq : ∀ u₂ : ℝ → Fin m → ℝ, u₂ s₀ = u₀ →
      (∀ s ∈ I, HasDerivAt u₂ (M s *ᵥ u₂ s + c s) s) → EqOn u₂ u I := by
    intro u₂ hu₂_0 hu₂_d s hs
    let w : ℝ → Fin m → ℝ := fun τ ↦ u₂ (ψ τ)
    have hw_init : w (φ s₀) = u₀ := by
      dsimp [w]; rw [hψφ s₀ hs₀, hu₂_0]
    have hw_deriv : ∀ τ : ℝ, HasDerivAt w (F τ (w τ)) τ := fun τ ↦
      (hu₂_d (ψ τ) (hψ_mem τ)).scomp τ
        (((hψ_cd.differentiable (by simp)).differentiableAt).hasDerivAt)
    let a : ℝ := min (φ s₀) (φ s) - 1
    let b : ℝ := max (φ s₀) (φ s) + 1
    have ht₀ : φ s₀ ∈ Icc a b :=
      ⟨by linarith [min_le_left (φ s₀) (φ s)], by linarith [le_max_left (φ s₀) (φ s)]⟩
    have hτs : φ s ∈ Icc a b :=
      ⟨by linarith [min_le_right (φ s₀) (φ s)], by linarith [le_max_right (φ s₀) (φ s)]⟩
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc a b) hL_cont.continuousOn
    let K' : ℝ := max K 0
    have hF_lip : ∀ r ∈ Icc a b, ∀ x y, ‖F r x - F r y‖ ≤ K' * ‖x - y‖ := fun r hr x y ↦ by
      have hLr0 : |L r| ≤ K := by simpa [Real.norm_eq_abs] using hK r hr
      have hLr : L r ≤ K' := (le_abs_self _).trans (hLr0.trans (le_max_left K 0))
      exact (hF_lip_pt r x y).trans (mul_le_mul_of_nonneg_right hLr (norm_nonneg _))
    have hw_eq := ODE.eq_nonautFlow_of_hasDerivAt ht₀ hF_cont.continuousOn hF_lip
      (fun r _ ↦ (hw_deriv r).continuousAt.continuousWithinAt) hw_init
      (fun r _ ↦ hw_deriv r) hτs
    have hv_eq := ODE.nonautFlowGlobal_eq_nonautFlow ht₀ hτs hF_cont.continuousOn hF_lip u₀
    calc u₂ s = w (φ s) := by dsimp [w]; rw [hψφ s hs]
      _ = ODE.nonautFlow F a b (φ s₀) u₀ (φ s) := hw_eq
      _ = u s := hv_eq.symm
  exact ⟨u, contDiffOn_nat_succ_of_hasDerivAt hIopen hu_deriv hrhs_cd0,
    hu_init, hu_deriv, hu_uniq⟩

/-! ### 2. Fundamental Existence Theorem for Unit-Speed Space Curves -/

private lemma continuousOn_frenetMatrix3 {I : Set ℝ} {k₁ τ₁ : ℝ → ℝ}
    (hk₁ : ContinuousOn k₁ I) (hτ₁ : ContinuousOn τ₁ I) :
    ContinuousOn (fun s ↦ frenetMatrix3 (k₁ s) (τ₁ s)) I := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [continuousOn_const, hk₁, hτ₁]

private lemma exists_unitSpeed_spaceCurve_with_frame {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {k₁ τ₁ : ℝ → ℝ}
    (hk₁ : ContDiffOn ℝ 1 k₁ I) (hk₁_pos : ∀ s ∈ I, 0 < k₁ s) (hτ₁ : ContDiffOn ℝ 1 τ₁ I) :
    ∃ α : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ 3 α I ∧
      α s₀ = 0 ∧
      (∀ s ∈ I, ‖deriv α s‖ = 1) ∧
      (∀ s ∈ I, frenetCurvature α s = k₁ s) ∧
      (∀ s ∈ I, frenetTorsion α s = τ₁ s) ∧
      ContDiffOn ℝ 2 (principalNormal α) I ∧
      ContDiffOn ℝ 2 (curveBinormal α) I := by
  have hIopen : IsOpen I := hI.isOpen
  have hM_cont : ContinuousOn (fun s ↦ frenetMatrix3 (k₁ s) (τ₁ s)) I :=
    continuousOn_frenetMatrix3 hk₁.continuousOn hτ₁.continuousOn
  obtain ⟨w₀, hw₀_cd, hw₀_0, hw₀_d, _⟩ := exists_linear_ode_on_openInterval hI hs₀
    hM_cont continuousOn_const (![1, 0, 0] : Fin 3 → ℝ)
  obtain ⟨w₁, hw₁_cd, hw₁_0, hw₁_d, _⟩ := exists_linear_ode_on_openInterval hI hs₀
    hM_cont continuousOn_const (![0, 1, 0] : Fin 3 → ℝ)
  obtain ⟨w₂, hw₂_cd, hw₂_0, hw₂_d, _⟩ := exists_linear_ode_on_openInterval hI hs₀
    hM_cont continuousOn_const (![0, 0, 1] : Fin 3 → ℝ)
  let T : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLp 2 ![w₀ s 0, w₁ s 0, w₂ s 0]
  let N : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLp 2 ![w₀ s 1, w₁ s 1, w₂ s 1]
  let B : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLp 2 ![w₀ s 2, w₁ s 2, w₂ s 2]
  have hw_coord : ∀ {w : ℝ → Fin 3 → ℝ} {s : ℝ},
      HasDerivAt w (frenetMatrix3 (k₁ s) (τ₁ s) *ᵥ w s + (0 : Fin 3 → ℝ)) s →
      HasDerivAt (fun t ↦ w t 0) (k₁ s * w s 1) s ∧
        HasDerivAt (fun t ↦ w t 1) (-k₁ s * w s 0 + τ₁ s * w s 2) s ∧
        HasDerivAt (fun t ↦ w t 2) (-τ₁ s * w s 1) s := by
    intro w s hw
    refine ⟨(hasDerivAt_pi_apply hw 0).congr_deriv ?_,
      (hasDerivAt_pi_apply hw 1).congr_deriv ?_,
      (hasDerivAt_pi_apply hw 2).congr_deriv ?_⟩
    · simp [mulVec, dotProduct, Fin.sum_univ_three]
    · simp [mulVec, dotProduct, Fin.sum_univ_three]
    · simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hT_has : ∀ s ∈ I, HasDerivAt T (k₁ s • N s) s := fun s hs ↦ by
    refine (hasDerivAt_vec3 (hw_coord (hw₀_d s hs)).1 (hw_coord (hw₁_d s hs)).1
      (hw_coord (hw₂_d s hs)).1).congr_deriv ?_
    ext i; fin_cases i <;> simp [N]
  have hN_has : ∀ s ∈ I, HasDerivAt N (-(k₁ s) • T s + τ₁ s • B s) s := fun s hs ↦ by
    refine (hasDerivAt_vec3 (hw_coord (hw₀_d s hs)).2.1 (hw_coord (hw₁_d s hs)).2.1
      (hw_coord (hw₂_d s hs)).2.1).congr_deriv ?_
    ext i; fin_cases i <;> simp [T, B]
  have hB_has : ∀ s ∈ I, HasDerivAt B (-(τ₁ s) • N s) s := fun s hs ↦ by
    refine (hasDerivAt_vec3 (hw_coord (hw₀_d s hs)).2.2 (hw_coord (hw₁_d s hs)).2.2
      (hw_coord (hw₂_d s hs)).2.2).congr_deriv ?_
    ext i; fin_cases i <;> simp [N]
  have hf₀ : IsRightHandedFrame3 (T s₀) (N s₀) (B s₀) := by
    have hT0 : T s₀ = EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
      ext i; fin_cases i <;> simp [T, hw₀_0, hw₁_0, hw₂_0, EuclideanSpace.basisFun_apply]
    have hN0 : N s₀ = EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
      ext i; fin_cases i <;> simp [N, hw₀_0, hw₁_0, hw₂_0, EuclideanSpace.basisFun_apply]
    have hB0 : B s₀ = EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
      ext i; fin_cases i <;> simp [B, hw₀_0, hw₁_0, hw₂_0, EuclideanSpace.basisFun_apply]
    rw [hT0, hN0, hB0]; exact isRightHandedFrame3_basisFun
  let g₁₁ : ℝ → ℝ := fun s ↦ ⟪T s, T s⟫ - 1
  let g₂₂ : ℝ → ℝ := fun s ↦ ⟪N s, N s⟫ - 1
  let g₃₃ : ℝ → ℝ := fun s ↦ ⟪B s, B s⟫ - 1
  let g₁₂ : ℝ → ℝ := fun s ↦ ⟪T s, N s⟫
  let g₁₃ : ℝ → ℝ := fun s ↦ ⟪T s, B s⟫
  let g₂₃ : ℝ → ℝ := fun s ↦ ⟪N s, B s⟫
  let E : ℝ → ℝ := fun s ↦
    g₁₁ s ^ 2 + g₂₂ s ^ 2 + g₃₃ s ^ 2 + 2 * (g₁₂ s ^ 2 + g₁₃ s ^ 2 + g₂₃ s ^ 2)
  have hE_deriv : ∀ s ∈ I, HasDerivAt E 0 s := fun s hs ↦ by
    have hg₁₁ : HasDerivAt g₁₁ (2 * k₁ s * g₁₂ s) s := by
      refine (((hT_has s hs).inner ℝ (hT_has s hs)).sub_const 1).congr_deriv ?_
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm (T s) (N s), g₁₂]
      ring
    have hg₂₂ : HasDerivAt g₂₂ (-2 * k₁ s * g₁₂ s + 2 * τ₁ s * g₂₃ s) s := by
      refine (((hN_has s hs).inner ℝ (hN_has s hs)).sub_const 1).congr_deriv ?_
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (T s) (N s), real_inner_comm (N s) (B s), g₁₂, g₂₃]
      ring
    have hg₃₃ : HasDerivAt g₃₃ (-2 * τ₁ s * g₂₃ s) s := by
      refine (((hB_has s hs).inner ℝ (hB_has s hs)).sub_const 1).congr_deriv ?_
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm (N s) (B s), g₂₃]
      ring
    have hg₁₂ : HasDerivAt g₁₂ (k₁ s * (g₂₂ s - g₁₁ s) + τ₁ s * g₁₃ s) s := by
      refine ((hT_has s hs).inner ℝ (hN_has s hs)).congr_deriv ?_
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, g₁₁, g₂₂, g₁₃]
      ring
    have hg₁₃ : HasDerivAt g₁₃ (k₁ s * g₂₃ s - τ₁ s * g₁₂ s) s := by
      refine ((hT_has s hs).inner ℝ (hB_has s hs)).congr_deriv ?_
      simp only [real_inner_smul_left, real_inner_smul_right, g₁₂, g₂₃]
      ring
    have hg₂₃ : HasDerivAt g₂₃ (-k₁ s * g₁₃ s + τ₁ s * (g₃₃ s - g₂₂ s)) s := by
      refine ((hN_has s hs).inner ℝ (hB_has s hs)).congr_deriv ?_
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, g₂₂, g₃₃, g₁₃]
      ring
    have hsq1 := ((hg₁₁.pow 2).add (hg₂₂.pow 2)).add (hg₃₃.pow 2)
    have hsq2 := (((hg₁₂.pow 2).add (hg₁₃.pow 2)).add (hg₂₃.pow 2)).const_mul 2
    refine (hsq1.add hsq2).congr_deriv ?_
    ring
  have hE_zero : ∀ s ∈ I, E s = 0 := fun s hs ↦ by
    rw [openInterval_eq_of_hasDerivAt_zero hI hE_deriv hs hs₀]
    dsimp [E, g₁₁, g₂₂, g₃₃, g₁₂, g₁₃, g₂₃]
    rw [hf₀.inner_t_t, hf₀.inner_n_n, hf₀.inner_b_b, hf₀.inner_t_n, hf₀.inner_t_b, hf₀.inner_n_b]
    ring
  have hdet_deriv : ∀ s ∈ I, HasDerivAt (fun u ↦ ⟪cross3 (T u) (N u), B u⟫) 0 s := fun s hs ↦ by
    have hcr := hasDerivAt_cross3 (hT_has s hs) (hN_has s hs)
    refine (hcr.inner ℝ (hB_has s hs)).congr_deriv ?_
    rw [cross3_smul_left, cross3_self, smul_zero, zero_add, cross3_add_right, cross3_smul_right,
      cross3_self, smul_zero, zero_add, cross3_smul_right]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_cross3_right_self]
    ring
  have hdet_one : ∀ s ∈ I, ⟪cross3 (T s) (N s), B s⟫ = 1 := fun s hs ↦ by
    rw [openInterval_eq_of_hasDerivAt_zero hI hdet_deriv hs hs₀, hf₀.cross3_t_n, hf₀.inner_b_b]
  have hf : ∀ s ∈ I, IsRightHandedFrame3 (T s) (N s) (B s) := fun s hs ↦ by
    have hEs := hE_zero s hs
    have h11 : g₁₁ s ^ 2 = 0 := by
      dsimp [E] at hEs
      nlinarith [sq_nonneg (g₁₁ s), sq_nonneg (g₂₂ s), sq_nonneg (g₃₃ s),
        sq_nonneg (g₁₂ s), sq_nonneg (g₁₃ s), sq_nonneg (g₂₃ s)]
    have h22 : g₂₂ s ^ 2 = 0 := by
      dsimp [E] at hEs
      nlinarith [sq_nonneg (g₁₁ s), sq_nonneg (g₂₂ s), sq_nonneg (g₃₃ s),
        sq_nonneg (g₁₂ s), sq_nonneg (g₁₃ s), sq_nonneg (g₂₃ s)]
    have h33 : g₃₃ s ^ 2 = 0 := by
      dsimp [E] at hEs
      nlinarith [sq_nonneg (g₁₁ s), sq_nonneg (g₂₂ s), sq_nonneg (g₃₃ s),
        sq_nonneg (g₁₂ s), sq_nonneg (g₁₃ s), sq_nonneg (g₂₃ s)]
    have h12 : g₁₂ s ^ 2 = 0 := by
      dsimp [E] at hEs
      nlinarith [sq_nonneg (g₁₁ s), sq_nonneg (g₂₂ s), sq_nonneg (g₃₃ s),
        sq_nonneg (g₁₂ s), sq_nonneg (g₁₃ s), sq_nonneg (g₂₃ s)]
    have hTT : ⟪T s, T s⟫ = 1 := by linarith [sq_eq_zero_iff.mp h11]
    have hNN : ⟪N s, N s⟫ = 1 := by linarith [sq_eq_zero_iff.mp h22]
    have hBB : ⟪B s, B s⟫ = 1 := by linarith [sq_eq_zero_iff.mp h33]
    have hTN : ⟪T s, N s⟫ = 0 := sq_eq_zero_iff.mp h12
    have hnormT : ‖T s‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at hTT; nlinarith [norm_nonneg (T s)]
    have hnormN : ‖N s‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at hNN; nlinarith [norm_nonneg (N s)]
    have hcr_norm : ‖cross3 (T s) (N s)‖ = 1 := by
      rw [norm_cross3_of_inner_eq_zero hTN, hnormT, hnormN, mul_one]
    have hcr_inner : ⟪cross3 (T s) (N s), cross3 (T s) (N s)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hcr_norm, one_pow]
    have hdiff_zero : ‖B s - cross3 (T s) (N s)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (cross3 (T s) (N s)) (B s), hBB, hcr_inner, hdet_one s hs]
      ring
    exact (isRightHandedFrame3_iff (T s) (N s) (B s)).mpr
      ⟨hnormT, hnormN, hTN, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))⟩
  have hT_cd1 : ContDiffOn ℝ 1 T I := contDiffOn_vec3
    (contDiffOn_pi_apply hw₀_cd 0)
    (contDiffOn_pi_apply hw₁_cd 0)
    (contDiffOn_pi_apply hw₂_cd 0)
  have hN_cd1 : ContDiffOn ℝ 1 N I := contDiffOn_vec3
    (contDiffOn_pi_apply hw₀_cd 1)
    (contDiffOn_pi_apply hw₁_cd 1)
    (contDiffOn_pi_apply hw₂_cd 1)
  have hB_cd1 : ContDiffOn ℝ 1 B I := contDiffOn_vec3
    (contDiffOn_pi_apply hw₀_cd 2)
    (contDiffOn_pi_apply hw₁_cd 2)
    (contDiffOn_pi_apply hw₂_cd 2)
  have hT_cd2 : ContDiffOn ℝ 2 T I :=
    contDiffOn_nat_succ_of_hasDerivAt hIopen (m := 1) hT_has (hk₁.smul hN_cd1)
  have hN_cd2 : ContDiffOn ℝ 2 N I :=
    contDiffOn_nat_succ_of_hasDerivAt hIopen (m := 1) hN_has
      ((hk₁.neg.smul hT_cd1).add (hτ₁.smul hB_cd1))
  have hB_cd2 : ContDiffOn ℝ 2 B I :=
    contDiffOn_nat_succ_of_hasDerivAt hIopen (m := 1) hB_has (hτ₁.neg.smul hN_cd1)
  let α : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLp 2
    ![∫ u in s₀..s, (T u).ofLp 0, ∫ u in s₀..s, (T u).ofLp 1, ∫ u in s₀..s, (T u).ofLp 2]
  have hTi_cont : ∀ i : Fin 3, ContinuousOn (fun u ↦ (T u).ofLp i) I := fun i ↦
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hT_cd1.continuousOn
  have hα_has : ∀ s ∈ I, HasDerivAt α (T s) s := fun s hs ↦ by
    refine (hasDerivAt_vec3
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ (hTi_cont 0) hs)
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ (hTi_cont 1) hs)
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ (hTi_cont 2) hs)).congr_deriv ?_
    ext i; fin_cases i <;> simp
  have hα_cd3 : ContDiffOn ℝ 3 α I :=
    contDiffOn_nat_succ_of_hasDerivAt hIopen (m := 2) hα_has hT_cd2
  have hα_0 : α s₀ = 0 := by ext i; fin_cases i <;> simp [α]
  have hα_deriv : ∀ s ∈ I, deriv α s = T s := fun s hs ↦ (hα_has s hs).deriv
  have hspd : ∀ s ∈ I, ‖deriv α s‖ = 1 := fun s hs ↦ by
    rw [hα_deriv s hs]; exact (hf s hs).norm_t
  have hα_d2 : ∀ s ∈ I, deriv (deriv α) s = k₁ s • N s := fun s hs ↦ by
    have hev : deriv α =ᶠ[𝓝 s] T := Filter.eventually_of_mem (hIopen.mem_nhds hs) hα_deriv
    exact ((hT_has s hs).congr_of_eventuallyEq hev).deriv
  have hα_cd2 : ContDiffOn ℝ 2 α I := hα_cd3.of_le (by norm_num)
  have hκ : ∀ s ∈ I, frenetCurvature α s = k₁ s := fun s hs ↦ by
    rw [frenetCurvature_of_unitSpeed (hα_cd2.contDiffAt (hIopen.mem_nhds hs))
      (Filter.eventually_of_mem (hIopen.mem_nhds hs) hspd), hα_d2 s hs, norm_smul,
      (hf s hs).norm_n, mul_one, Real.norm_of_nonneg (hk₁_pos s hs).le]
  have hN_eq : ∀ s ∈ I, principalNormal α s = N s := fun s hs ↦ by
    rw [principalNormal_def, curveNormalAccel_of_unitSpeed (hα_cd2.contDiffAt (hIopen.mem_nhds hs))
      (Filter.eventually_of_mem (hIopen.mem_nhds hs) hspd), hα_d2 s hs, norm_smul,
      (hf s hs).norm_n, mul_one, Real.norm_of_nonneg (hk₁_pos s hs).le, smul_smul,
      inv_mul_cancel₀ (hk₁_pos s hs).ne', one_smul]
  have hB_eq : ∀ s ∈ I, curveBinormal α s = B s := fun s hs ↦ by
    rw [curveBinormal_eq_cross3, curveTangent_def, hspd s hs, inv_one, one_smul,
      hα_deriv s hs, hN_eq s hs, (hf s hs).cross3_t_n]
  have hτ : ∀ s ∈ I, frenetTorsion α s = τ₁ s := fun s hs ↦ by
    have hBev : curveBinormal α =ᶠ[𝓝 s] B := Filter.eventually_of_mem (hIopen.mem_nhds hs) hB_eq
    rw [frenetTorsion_def, hspd s hs, ((hB_has s hs).congr_of_eventuallyEq hBev).deriv,
      hN_eq s hs, real_inner_smul_left, (hf s hs).inner_n_n]
    ring
  exact ⟨α, hα_cd3, hα_0, hspd, hκ, hτ,
    hN_cd2.congr hN_eq, hB_cd2.congr hB_eq⟩

/-- Existence of a $C^3$ unit-speed space curve $\alpha : \mathbb{R} \to \mathbb{R}^3$ on an open
interval $I$ anchored at $\alpha(s_0) = 0$ with prescribed $C^1$ positive curvature $k_1$ and $C^1$
torsion $\tau_1$. -/
theorem exists_unitSpeed_spaceCurve_of_frenet {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {k₁ τ₁ : ℝ → ℝ}
    (hk₁ : ContDiffOn ℝ 1 k₁ I) (hk₁_pos : ∀ s ∈ I, 0 < k₁ s) (hτ₁ : ContDiffOn ℝ 1 τ₁ I) :
    ∃ α : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ 3 α I ∧
      α s₀ = 0 ∧
      (∀ s ∈ I, ‖deriv α s‖ = 1) ∧
      (∀ s ∈ I, frenetCurvature α s = k₁ s) ∧
      (∀ s ∈ I, frenetTorsion α s = τ₁ s) := by
  obtain ⟨α, hα, h0, hspd, hκ, hτ, _, _⟩ :=
    exists_unitSpeed_spaceCurve_with_frame hI hs₀ hk₁ hk₁_pos hτ₁
  exact ⟨α, hα, h0, hspd, hκ, hτ⟩

/-! ### 3. Rigid-Motion Uniqueness of Space Curves on Open Intervals -/

/-- Existence and uniqueness of a proper Euclidean rigid motion of $\mathbb{R}^3$ aligning two
$C^3$ unit-speed space curves with identical positive curvature and torsion on an open interval
$I \subseteq \mathbb{R}$. -/
theorem existsUnique_rigidMotion_spaceCurve_of_frenet_eq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα₁ : ContDiffOn ℝ 3 α₁ I) (hα₂ : ContDiffOn ℝ 3 α₂ I)
    (hs₁ : ∀ s ∈ I, ‖deriv α₁ s‖ = 1) (hs₂ : ∀ s ∈ I, ‖deriv α₂ s‖ = 1)
    (hκpos : ∀ s ∈ I, 0 < frenetCurvature α₁ s)
    (hκeq : ∀ s ∈ I, frenetCurvature α₁ s = frenetCurvature α₂ s)
    (hτeq : ∀ s ∈ I, frenetTorsion α₁ s = frenetTorsion α₂ s) :
    ∃! p : (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3),
      p.1.toLinearMap.det = 1 ∧ ∀ s ∈ I, α₂ s = p.1 (α₁ s) + p.2 := by
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  obtain ⟨a₀, b₀, _, hs₀_0, _, hsub₀⟩ := openInterval_exists_Ioo_subset hI hs₀ hs₀
  obtain ⟨⟨Q, p₀⟩, ⟨hdet, heq₀⟩, huniq₀⟩ :=
    existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀_0
      (hα₁.mono hsub₀) (hα₂.mono hsub₀)
      (fun u hu ↦ hs₁ u (hsub₀ hu)) (fun u hu ↦ hs₂ u (hsub₀ hu))
      (fun u hu ↦ hκpos u (hsub₀ hu))
      (fun u hu ↦ hκeq u (hsub₀ hu))
      (fun u hu ↦ hτeq u (hsub₀ hu))
  refine ⟨(Q, p₀), ⟨hdet, fun s hs ↦ ?_⟩, fun p ⟨hp_det, hp_eq⟩ ↦
    huniq₀ p ⟨hp_det, fun u hu ↦ hp_eq u (hsub₀ hu)⟩⟩
  obtain ⟨a, b, _, hs₀_ab, hs_ab, hsub⟩ := openInterval_exists_Ioo_subset hI hs₀ hs
  obtain ⟨⟨Q', p₀'⟩, ⟨hdet', heq'⟩, _⟩ :=
    existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀_ab
      (hα₁.mono hsub) (hα₂.mono hsub)
      (fun u hu ↦ hs₁ u (hsub hu)) (fun u hu ↦ hs₂ u (hsub hu))
      (fun u hu ↦ hκpos u (hsub hu))
      (fun u hu ↦ hκeq u (hsub hu))
      (fun u hu ↦ hτeq u (hsub hu))
  let a₁ : ℝ := max a₀ a
  let b₁ : ℝ := min b₀ b
  have hs₀_1 : s₀ ∈ Ioo a₁ b₁ := ⟨max_lt hs₀_0.1 hs₀_ab.1, lt_min hs₀_0.2 hs₀_ab.2⟩
  have hsub₁₀ : Ioo a₁ b₁ ⊆ Ioo a₀ b₀ := fun u hu ↦
    ⟨(le_max_left a₀ a).trans_lt hu.1, hu.2.trans_le (min_le_left b₀ b)⟩
  have hsub₁ : Ioo a₁ b₁ ⊆ Ioo a b := fun u hu ↦
    ⟨(le_max_right a₀ a).trans_lt hu.1, hu.2.trans_le (min_le_right b₀ b)⟩
  have hsub₁I : Ioo a₁ b₁ ⊆ I := hsub₁.trans hsub
  obtain ⟨_, _, huniq₁⟩ :=
    existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀_1
      (hα₁.mono hsub₁I) (hα₂.mono hsub₁I)
      (fun u hu ↦ hs₁ u (hsub₁I hu)) (fun u hu ↦ hs₂ u (hsub₁I hu))
      (fun u hu ↦ hκpos u (hsub₁I hu))
      (fun u hu ↦ hκeq u (hsub₁I hu))
      (fun u hu ↦ hτeq u (hsub₁I hu))
  have hp_eq : (Q', p₀') = (Q, p₀) :=
    (huniq₁ (Q', p₀') ⟨hdet', fun u hu ↦ heq' u (hsub₁ hu)⟩).trans
      (huniq₁ (Q, p₀) ⟨hdet, fun u hu ↦ heq₀ u (hsub₁₀ hu)⟩).symm
  have hs_val := heq' s hs_ab
  rwa [Prod.ext_iff.mp hp_eq |>.1, Prod.ext_iff.mp hp_eq |>.2] at hs_val

/-- Existential proper Euclidean rigid-motion congruence of two $C^3$ unit-speed space curves with
identical positive curvature and torsion on an open interval $I \subseteq \mathbb{R}$. -/
theorem exists_rigidMotion_spaceCurve_of_frenet_eq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα₁ : ContDiffOn ℝ 3 α₁ I) (hα₂ : ContDiffOn ℝ 3 α₂ I)
    (hs₁ : ∀ s ∈ I, ‖deriv α₁ s‖ = 1) (hs₂ : ∀ s ∈ I, ‖deriv α₂ s‖ = 1)
    (hκpos : ∀ s ∈ I, 0 < frenetCurvature α₁ s)
    (hκeq : ∀ s ∈ I, frenetCurvature α₁ s = frenetCurvature α₂ s)
    (hτeq : ∀ s ∈ I, frenetTorsion α₁ s = frenetTorsion α₂ s) :
    ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p₀ : EuclideanSpace ℝ (Fin 3)),
      Q.toLinearMap.det = 1 ∧ ∀ s ∈ I, α₂ s = Q (α₁ s) + p₀ := by
  obtain ⟨⟨Q, p₀⟩, ⟨hdet, heq⟩, _⟩ :=
    existsUnique_rigidMotion_spaceCurve_of_frenet_eq hI hα₁ hα₂ hs₁ hs₂ hκpos hκeq hτeq
  exact ⟨Q, p₀, hdet, heq⟩

/-! ### 4. Existence and Real-Part Uniqueness of Spatial Dual Curves -/

/-- Componentwise characterization of $C^k$ regularity for `DualNumber ℝ`-valued functions on a
subset of $\mathbb{R}$. -/
theorem contDiffOn_dualNumber_iff {k : WithTop ℕ∞} {f : ℝ → DualNumber ℝ} {s : Set ℝ} :
    ContDiffOn ℝ k f s ↔
      ContDiffOn ℝ k (fun t ↦ (f t).fst) s ∧ ContDiffOn ℝ k (fun t ↦ (f t).snd) s := by
  refine ⟨fun hf ↦ ⟨(TrivSqZeroExt.fstCLM ℝ ℝ).contDiff.comp_contDiffOn hf,
    (TrivSqZeroExt.sndCLM ℝ ℝ).contDiff.comp_contDiffOn hf⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  refine (((TrivSqZeroExt.inlCLM ℝ ℝ).contDiff.comp_contDiffOn h1).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).contDiff.comp_contDiffOn h2)).congr fun t _ ↦ ?_
  ext <;> simp

/-- Existence of a $C^3$ arc-length spatial dual curve $\gamma : \mathbb{R} \to \mathbb{D}^3$ on an
open interval $I$ with prescribed $C^1$ curvature components $k_1 + \varepsilon k_2$ ($k_1 > 0$)
and torsion components $\tau_1 + \varepsilon \tau_2$, together with proper rigid-motion uniqueness
of its real part. -/
theorem exists_dualCurve_of_dualCurvature_dualTorsion_parts {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {k₁ k₂ τ₁ τ₂ : ℝ → ℝ}
    (hk₁ : ContDiffOn ℝ 1 k₁ I) (hk₁_pos : ∀ s ∈ I, 0 < k₁ s) (hk₂ : ContDiffOn ℝ 1 k₂ I)
    (hτ₁ : ContDiffOn ℝ 1 τ₁ I) (hτ₂ : ContDiffOn ℝ 1 τ₂ I) :
    ∃ γ : ℝ → DualSpace 3,
      ContDiffOn ℝ 3 γ I ∧
      IsArcLengthDualCurveOn γ I ∧
      (∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl (k₁ s) + TrivSqZeroExt.inr (k₂ s)) ∧
      (∀ s ∈ I, dualTorsion γ s = TrivSqZeroExt.inl (τ₁ s) + TrivSqZeroExt.inr (τ₂ s)) ∧
      (∀ γ₂ : ℝ → DualSpace 3, ContDiffOn ℝ 3 γ₂ I → IsArcLengthDualCurveOn γ₂ I →
        (∀ s ∈ I, dualCurvature γ₂ s = TrivSqZeroExt.inl (k₁ s) + TrivSqZeroExt.inr (k₂ s)) →
        (∀ s ∈ I, dualTorsion γ₂ s = TrivSqZeroExt.inl (τ₁ s) + TrivSqZeroExt.inr (τ₂ s)) →
        ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
          (p₀ : EuclideanSpace ℝ (Fin 3)),
          Q.toLinearMap.det = 1 ∧ ∀ s ∈ I, realPartCurve γ₂ s = Q (realPartCurve γ s) + p₀) := by
  have hIopen : IsOpen I := hI.isOpen
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  obtain ⟨α, hα_cd3, _, hspd, hκ_α, hτ_α, hN_cd2, hB_cd2⟩ :=
    exists_unitSpeed_spaceCurve_with_frame hI hs₀ hk₁ hk₁_pos hτ₁
  have hk₁'_cont : ContinuousOn (deriv k₁) I :=
    (hk₁.deriv_of_isOpen hIopen (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hτ₁'_cont : ContinuousOn (deriv τ₁) I :=
    (hτ₁.deriv_of_isOpen hIopen (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hratio_cont : ContinuousOn (fun s ↦ deriv k₁ s / k₁ s) I :=
    hk₁'_cont.div hk₁.continuousOn fun s hs ↦ (hk₁_pos s hs).ne'
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    !![0, τ₁ s, 0;
       0, 0, 1;
       (deriv k₁ s / k₁ s) * τ₁ s - deriv τ₁ s, -(k₁ s ^ 2 + τ₁ s ^ 2), deriv k₁ s / k₁ s]
  let c : ℝ → Fin 3 → ℝ := fun s ↦ ![k₂ s, 0, k₁ s * τ₂ s - τ₁ s * k₂ s]
  have hM_cont : ContinuousOn M I := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [M]
    · exact continuousOn_const
    · exact hτ₁.continuousOn
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact (hratio_cont.mul hτ₁.continuousOn).sub hτ₁'_cont
    · exact ((hk₁.continuousOn.pow 2).add (hτ₁.continuousOn.pow 2)).neg
    · exact hratio_cont
  have hc_cont : ContinuousOn c I := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i <;> dsimp [c]
    · exact hk₂.continuousOn
    · exact continuousOn_const
    · exact (hk₁.continuousOn.mul hτ₂.continuousOn).sub (hτ₁.continuousOn.mul hk₂.continuousOn)
  obtain ⟨u, hu_cd1, _, hu_d, _⟩ := exists_linear_ode_on_openInterval hI hs₀
    hM_cont hc_cont (0 : Fin 3 → ℝ)
  let x : ℝ → ℝ := fun s ↦ u s 0
  let y : ℝ → ℝ := fun s ↦ u s 1
  let z : ℝ → ℝ := fun s ↦ u s 2
  have hx_cd1 : ContDiffOn ℝ 1 x I := contDiffOn_pi_apply hu_cd1 0
  have hy_cd1 : ContDiffOn ℝ 1 y I := contDiffOn_pi_apply hu_cd1 1
  have hz_cd1 : ContDiffOn ℝ 1 z I := contDiffOn_pi_apply hu_cd1 2
  have hx_has : ∀ s ∈ I, HasDerivAt x (τ₁ s * y s + k₂ s) s := fun s hs ↦ by
    refine (hasDerivAt_pi_apply (hu_d s hs) 0).congr_deriv ?_
    simp [M, c, y, dotProduct, Fin.sum_univ_three]
  have hy_has : ∀ s ∈ I, HasDerivAt y (z s) s := fun s hs ↦ by
    refine (hasDerivAt_pi_apply (hu_d s hs) 1).congr_deriv ?_
    simp [M, c, z, dotProduct, Fin.sum_univ_three]
  have hz_has : ∀ s ∈ I, HasDerivAt z
      (((deriv k₁ s / k₁ s) * τ₁ s - deriv τ₁ s) * x s - (k₁ s ^ 2 + τ₁ s ^ 2) * y s +
        (deriv k₁ s / k₁ s) * z s + (k₁ s * τ₂ s - τ₁ s * k₂ s)) s := fun s hs ↦ by
    refine (hasDerivAt_pi_apply (hu_d s hs) 2).congr_deriv ?_
    change ∑ j : Fin 3, M s 2 j * u s j + c s 2 = _
    rw [Fin.sum_univ_three]
    simp [M, c, x, y, z]
    ring
  have hy_cd2 : ContDiffOn ℝ 2 y I :=
    contDiffOn_nat_succ_of_hasDerivAt hIopen (m := 1) hy_has hz_cd1
  have hx_cd2 : ContDiffOn ℝ 2 x I :=
    contDiffOn_nat_succ_of_hasDerivAt hIopen (m := 1) hx_has ((hτ₁.mul hy_cd1).add hk₂)
  let V : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ x s • principalNormal α s + y s • curveBinormal α s
  have hV_cd2 : ContDiffOn ℝ 2 V I := (hx_cd2.smul hN_cd2).add (hy_cd2.smul hB_cd2)
  have hVi_cont : ∀ i : Fin 3, ContinuousOn (fun s ↦ (V s).ofLp i) I := fun i ↦
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hV_cd2.continuousOn
  let β : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLp 2
    ![∫ r in s₀..s, (V r).ofLp 0, ∫ r in s₀..s, (V r).ofLp 1, ∫ r in s₀..s, (V r).ofLp 2]
  have hβ_has : ∀ s ∈ I, HasDerivAt β (V s) s := fun s hs ↦ by
    refine (hasDerivAt_vec3
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ (hVi_cont 0) hs)
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ (hVi_cont 1) hs)
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ (hVi_cont 2) hs)).congr_deriv ?_
    ext i; fin_cases i <;> simp
  have hβ_cd3 : ContDiffOn ℝ 3 β I :=
    contDiffOn_nat_succ_of_hasDerivAt hIopen (m := 2) hβ_has hV_cd2
  have hode : ∀ s ∈ I, deriv β s = x s • principalNormal α s + y s • curveBinormal α s :=
    fun s hs ↦ (hβ_has s hs).deriv
  let γ : ℝ → DualSpace 3 := fun s ↦ dualVec (α s) (β s)
  have hγ_cd3 : ContDiffOn ℝ 3 γ I := contDiffOn_dualVec_iff.mpr ⟨hα_cd3, hβ_cd3⟩
  have hreal : realPartCurve γ = α := realPartCurve_dualVec α β
  have hdual : dualPartCurve γ = β := dualPartCurve_dualVec α β
  have harc : IsArcLengthDualCurveOn γ I := by
    rw [isArcLengthDualCurveOn_iff hIopen, hreal, hdual]
    refine ⟨hγ_cd3.of_le (by norm_num), fun s hs ↦ ⟨hspd s hs, ?_⟩⟩
    have hT_eq : curveTangent α s = deriv α s := by
      rw [curveTangent_def, hspd s hs, inv_one, one_smul]
    rw [hode s hs, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hT_eq,
      inner_curveTangent_principalNormal, inner_curveTangent_curveBinormal, mul_zero, mul_zero,
      add_zero]
  have hκ_pos_α : ∀ s ∈ I, 0 < frenetCurvature α s := fun s hs ↦ hκ_α s hs ▸ hk₁_pos s hs
  have hτ_cd1_α : ContDiffOn ℝ 1 (frenetTorsion α) I :=
    hτ₁.congr fun s hs ↦ hτ_α s hs
  have hinv_all : ∀ s ∈ I,
      dualCurvature γ s = TrivSqZeroExt.inl (k₁ s) + TrivSqZeroExt.inr (k₂ s) ∧
        dualTorsion γ s = TrivSqZeroExt.inl (τ₁ s) + TrivSqZeroExt.inr (τ₂ s) := fun s hs ↦ by
    obtain ⟨hcurv, hτ_fst, hτ_snd⟩ := dualInvariants_of_normal_binormal_ode hIopen hα_cd3 hspd
      hκ_pos_α hτ_cd1_α (hβ_cd3.of_le (by norm_num)) hx_cd1 hy_cd2 hode hs
    have hκ_ev : frenetCurvature α =ᶠ[𝓝 s] k₁ := Filter.eventually_of_mem (hIopen.mem_nhds hs) hκ_α
    have hτ_ev : frenetTorsion α =ᶠ[𝓝 s] τ₁ := Filter.eventually_of_mem (hIopen.mem_nhds hs) hτ_α
    have hy'_ev : deriv y =ᶠ[𝓝 s] z :=
      Filter.eventually_of_mem (hIopen.mem_nhds hs) fun r hr ↦ (hy_has r hr).deriv
    have hy''_eq : deriv (deriv y) s = deriv z s := hy'_ev.deriv_eq
    refine ⟨?_, ?_⟩
    · rw [hcurv, hκ_α s hs, hτ_α s hs, (hx_has s hs).deriv]
      congr 2; ring
    · have hk_ne : k₁ s ≠ 0 := (hk₁_pos s hs).ne'
      have hsq_eq : k₁ s ^ 2 * (dualTorsion γ s).snd = k₁ s ^ 2 * τ₂ s := by
        calc k₁ s ^ 2 * (dualTorsion γ s).snd
            = (frenetCurvature α s) ^ 2 * (dualTorsion γ s).snd := by rw [hκ_α s hs]
          _ = frenetCurvature α s * deriv (deriv y) s +
                frenetCurvature α s *
                  (frenetTorsion α s * deriv x s + x s * deriv (frenetTorsion α) s) -
                deriv (frenetCurvature α) s * (frenetTorsion α s * x s + deriv y s) +
                (frenetCurvature α s) ^ 3 * y s := hτ_snd
          _ = k₁ s ^ 2 * τ₂ s := by
              rw [hκ_α s hs, hτ_α s hs, hκ_ev.deriv_eq, hτ_ev.deriv_eq, hy''_eq,
                (hy_has s hs).deriv, (hx_has s hs).deriv, (hz_has s hs).deriv]
              linear_combination (τ₁ s * x s + z s) * mul_div_cancel₀ (deriv k₁ s) hk_ne
      have hsnd_eq : (dualTorsion γ s).snd = τ₂ s :=
        mul_left_cancel₀ (pow_ne_zero 2 hk_ne) hsq_eq
      ext
      · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
        exact hτ_fst.trans (hτ_α s hs)
      · simp [hsnd_eq]
  refine ⟨γ, hγ_cd3, harc, (fun s hs ↦ (hinv_all s hs).1), (fun s hs ↦ (hinv_all s hs).2), ?_⟩
  intro γ₂ hγ₂ harc₂ hcurv₂ htors₂
  rw [hreal]
  have hα₂_cd3 : ContDiffOn ℝ 3 (realPartCurve γ₂) I := contDiffOn_realPartCurve hγ₂
  have hspd₂ : ∀ s ∈ I, ‖deriv (realPartCurve γ₂) s‖ = 1 := fun s hs ↦
    (((isArcLengthDualCurveOn_iff hIopen).mp harc₂).2 s hs).1
  have hκ₂_eq : ∀ s ∈ I, frenetCurvature α s = frenetCurvature (realPartCurve γ₂) s := fun s hs ↦ by
    rw [hκ_α s hs, ← fst_dualCurvature hIopen (hγ₂.of_le (by norm_num)) harc₂ hs, hcurv₂ s hs]
    simp
  have hτ₂_eq : ∀ s ∈ I, frenetTorsion α s = frenetTorsion (realPartCurve γ₂) s := fun s hs ↦ by
    have hκ₂_pos : 0 < frenetCurvature (realPartCurve γ₂) s := hκ₂_eq s hs ▸ hκ_pos_α s hs
    have htf := congrArg TrivSqZeroExt.fst (dualTorsion_eq_frenet hIopen hγ₂ harc₂ hs hκ₂_pos)
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at htf
    rw [hτ_α s hs, ← htf, htors₂ s hs]; simp
  exact exists_rigidMotion_spaceCurve_of_frenet_eq hI hα_cd3 hα₂_cd3 hspd hspd₂
    hκ_pos_α hκ₂_eq hτ₂_eq

/-- Existence of a $C^3$ arc-length spatial dual curve $\gamma : \mathbb{R} \to \mathbb{D}^3$ on an
open interval $I$ with prescribed $C^1$ dual curvature $k_0$ ($\mathrm{Re}(k_0) > 0$) and $C^1$
dual torsion $\tau_0$, whose real part is unique up to a proper rigid motion of $\mathbb{R}^3$. -/
theorem exists_dualCurve_of_dualCurvature_dualTorsion {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {k₀ τ₀ : ℝ → DualNumber ℝ} (hk₀ : ContDiffOn ℝ 1 k₀ I)
    (hk₀_pos : ∀ s ∈ I, 0 < (k₀ s).fst) (hτ₀ : ContDiffOn ℝ 1 τ₀ I) :
    ∃ γ : ℝ → DualSpace 3,
      ContDiffOn ℝ 3 γ I ∧
      IsArcLengthDualCurveOn γ I ∧
      (∀ s ∈ I, dualCurvature γ s = k₀ s) ∧
      (∀ s ∈ I, dualTorsion γ s = τ₀ s) ∧
      (∀ γ₂ : ℝ → DualSpace 3, ContDiffOn ℝ 3 γ₂ I → IsArcLengthDualCurveOn γ₂ I →
        (∀ s ∈ I, dualCurvature γ₂ s = k₀ s) →
        (∀ s ∈ I, dualTorsion γ₂ s = τ₀ s) →
        ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
          (p₀ : EuclideanSpace ℝ (Fin 3)),
          Q.toLinearMap.det = 1 ∧ ∀ s ∈ I, realPartCurve γ₂ s = Q (realPartCurve γ s) + p₀) := by
  obtain ⟨hk₁, hk₂⟩ := contDiffOn_dualNumber_iff.mp hk₀
  obtain ⟨hτ₁, hτ₂⟩ := contDiffOn_dualNumber_iff.mp hτ₀
  have hk_decomp : ∀ s, TrivSqZeroExt.inl (k₀ s).fst + TrivSqZeroExt.inr (k₀ s).snd = k₀ s :=
    fun s ↦ by ext <;> simp
  have hτ_decomp : ∀ s, TrivSqZeroExt.inl (τ₀ s).fst + TrivSqZeroExt.inr (τ₀ s).snd = τ₀ s :=
    fun s ↦ by ext <;> simp
  obtain ⟨γ, hγ, harc, hcurv, htors, huniq⟩ :=
    exists_dualCurve_of_dualCurvature_dualTorsion_parts hI hk₁ hk₀_pos hk₂ hτ₁ hτ₂
  refine ⟨γ, hγ, harc,
    (fun s hs ↦ (hcurv s hs).trans (hk_decomp s)),
    (fun s hs ↦ (htors s hs).trans (hτ_decomp s)),
    fun γ₂ hγ₂ harc₂ hcurv₂ htors₂ ↦ huniq γ₂ hγ₂ harc₂
      (fun s hs ↦ (hcurv₂ s hs).trans (hk_decomp s).symm)
      (fun s hs ↦ (htors₂ s hs).trans (hτ_decomp s).symm)⟩

end Papers.arxiv_2411_19494
