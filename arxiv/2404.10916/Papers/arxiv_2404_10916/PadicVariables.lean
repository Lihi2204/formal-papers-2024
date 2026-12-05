module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On the Li--Zheng
   theorem", arXiv:2404.10916, https://arxiv.org/abs/2404.10916v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_10916/README.md.
-/

public import Papers.arxiv_2404_10916.LCAFunctionalEquation
public import Mathlib.NumberTheory.Padics.PadicNumbers

import PaperLib.Topology.Algebra.Group.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# p-adic Li--Zheng Theorems

This module formalizes the $p$-adic random-variable results of Section 3 of Gennadiy Feldman's
*"On the Li--Zheng theorem"* (`arXiv:2404.10916v1`), proved under standard Lean axioms:

1. **The $p$-adic Li--Zheng theorem (`theorem_3_2`)**:
   For four independent $\mathbb{Q}_p$-valued random variables $\xi_0, \xi_1, \xi_2, \xi_3$ with
   nowhere-vanishing characteristic functions and nonzero coefficients
   $a_2, a_3, b_2, b_3 \in \mathbb{Q}_p$, the joint distribution of
   `(linearForm₁ a₂ a₃ ξ, linearForm₂ b₂ b₃ ξ)` determines the distribution of each $\xi_j$ up to
   shift whenever either $a_2 b_3 \ne a_3 b_2$, or $a_2 b_3 = a_3 b_2$, $|a_2|_p \ne |a_3|_p$,
   and both middle pairs $(\xi_1, \xi_2)$ and $(\eta_1, \eta_2)$ are identically distributed.
2. **Outer-marginal uniqueness (`corollary_3_3`)**:
   For arbitrary nonzero coefficients $a_2, a_3, b_2, b_3 \in \mathbb{Q}_p$ (without assuming
   $a_2 b_3 \ne a_3 b_2$, $|a_2|_p \ne |a_3|_p$, or identical middle distributions), the joint
   distribution of `(linearForm₁ a₂ a₃ ξ, linearForm₂ b₂ b₃ ξ)` still determines the outer
   distributions $\xi_0$ and $\xi_3$ up to shift.
3. **Sharpness counterexample (`proposition_3_4`)**:
   Whenever nonzero $a_2, a_3, b_2, b_3 \in \mathbb{Q}_p$ satisfy $a_2 b_3 = a_3 b_2$ and
   $|a_2|_p = |a_3|_p$, there exist independent $\mathbb{Q}_p$-valued random variables $\xi$ and
   $\eta$ with nowhere-vanishing characteristic functions, identically distributed middle pairs,
   and identically distributed linear-form pairs, such that neither $\eta_1$ nor $\eta_2$ is a
   shift of $\xi_1$ or $\xi_2$.

## Main declarations

* `Papers.arxiv_2404_10916.theorem_3_2`
* `Papers.arxiv_2404_10916.corollary_3_3`
* `Papers.arxiv_2404_10916.proposition_3_4`

## Source correspondence

* `main.tex` (`arXiv:2404.10916v1`):
  - Section 3, `\label{th2}`: `theorem_3_2`
  - Section 3, `\label{co1}`: `corollary_3_3`
  - Section 3, `\label{pr1}`: `proposition_3_4`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology Uniformity

namespace Papers.arxiv_2404_10916

section PadicDualHelpers

private lemma padic_dual_isCompactElement {p : ℕ} [Fact p.Prime]
    (χ : Additive (PontryaginDual (Multiplicative ℚ_[p]))) :
    TopologicalAddGroup.IsCompactElement χ := by
  let ψ : PontryaginDual (Multiplicative ℚ_[p]) := χ.toMul
  have h1_mem : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  have hnhds :
      (fun x : ℚ_[p] ↦ ψ (Multiplicative.ofAdd x)) ⁻¹' Circle.centeredArc (Real.pi / 2) ∈
        𝓝 (0 : ℚ_[p]) :=
    (ψ.continuous.comp continuous_ofAdd).continuousAt.preimage_mem_nhds
      ((Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds (by simpa using h1_mem))
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let K : OpenSubgroup (Multiplicative ℚ_[p]) :=
    { carrier := Multiplicative.toAdd ⁻¹' Metric.ball (0 : ℚ_[p]) r
      one_mem' := Metric.mem_ball_self hr
      mul_mem' := fun {x y} hx hy ↦ by
        simp only [mem_preimage, Metric.mem_ball, dist_zero_right, toAdd_mul] at hx hy ⊢
        exact (Padic.nonarchimedean x.toAdd y.toAdd).trans_lt (max_lt hx hy)
      inv_mem' := fun {x} hx ↦ by
        simp only [mem_preimage, Metric.mem_ball, dist_zero_right, toAdd_inv, norm_neg] at hx ⊢
        exact hx
      isOpen' := Metric.isOpen_ball.preimage continuous_toAdd }
  have hψ_mem : ψ ∈ K.toSubgroup.pontryaginAnnihilator := by
    intro x hx
    refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
    rw [← map_pow]
    have hxn : (x ^ n).toAdd ∈ Metric.ball (0 : ℚ_[p]) r := K.pow_mem hx n
    rw [← ofAdd_toAdd (x ^ n)]
    exact hr_sub hxn
  have _ : CompactSpace K.toSubgroup.pontryaginAnnihilator :=
    Subgroup.compactSpace_pontryaginAnnihilator_of_openSubgroup K
  have hK_comp : IsCompact (K.toSubgroup.pontryaginAnnihilator :
      Set (PontryaginDual (Multiplicative ℚ_[p]))) :=
    (Subtype.range_coe (s := (K.toSubgroup.pontryaginAnnihilator :
      Set (PontryaginDual (Multiplicative ℚ_[p]))))) ▸ isCompact_range continuous_subtype_val
  let S : Set (Additive (PontryaginDual (Multiplicative ℚ_[p]))) :=
    Additive.toMul ⁻¹' (K.toSubgroup.pontryaginAnnihilator :
      Set (PontryaginDual (Multiplicative ℚ_[p])))
  have hS_eq : S = Additive.ofMul '' (K.toSubgroup.pontryaginAnnihilator :
      Set (PontryaginDual (Multiplicative ℚ_[p]))) := by
    ext y
    simp [S]
  have hS_comp : IsCompact S := hS_eq ▸ hK_comp.image continuous_ofMul
  have hS_closed : IsClosed S :=
    (Subgroup.isClosed_pontryaginAnnihilator K.toSubgroup).preimage continuous_toMul
  have hsub : range (fun m : ℤ ↦ m • χ) ⊆ S := by
    rintro _ ⟨m, rfl⟩
    change ψ ^ m ∈ K.toSubgroup.pontryaginAnnihilator
    exact Subgroup.zpow_mem _ hψ_mem m
  rw [TopologicalAddGroup.isCompactElement_iff]
  exact hS_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub hS_closed)

private lemma continuous_lcaCharFun_padic {p : ℕ} [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (μ : Measure ℚ_[p]) [IsProbabilityMeasure μ] :
    Continuous (lcaCharFun μ) := by
  rw [continuous_iff_continuousAt]
  intro χ₀
  dsimp only [ContinuousAt]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htight : IsTightMeasureSet {μ} := isTightMeasureSet_singleton
  obtain ⟨C, hC_comp, hC_meas⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal (ε / 5)) (ENNReal.ofReal_pos.mpr (by positivity))
  have hC_compl_real : μ.real Cᶜ ≤ ε / 5 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hC_meas μ (mem_singleton μ))
  let C' : Set (Multiplicative ℚ_[p]) := Multiplicative.ofAdd '' C
  have hC'_comp : IsCompact C' := hC_comp.image continuous_ofAdd
  let V : Set (Circle × Circle) := {q : Circle × Circle | dist q.1 q.2 < ε / 5}
  have hV_unif : V ∈ 𝓤 Circle := Metric.dist_mem_uniformity (by positivity)
  let W : Set (C(Multiplicative ℚ_[p], Circle) × C(Multiplicative ℚ_[p], Circle)) :=
    {fg | ∀ y ∈ C', (fg.1 y, fg.2 y) ∈ V}
  have hW_unif : W ∈ 𝓤 C(Multiplicative ℚ_[p], Circle) :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_iff.mpr
      ⟨⟨C', V⟩, ⟨hC'_comp, hV_unif⟩, Subset.rfl⟩
  have hW_nhd : {f : C(Multiplicative ℚ_[p], Circle) |
      (ContinuousMonoidHom.toContinuousMap χ₀, f) ∈ W} ∈
      𝓝 (ContinuousMonoidHom.toContinuousMap χ₀) := by
    rw [nhds_eq_comap_uniformity]
    exact Filter.preimage_mem_comap hW_unif
  have hU_nhd : {χ : PontryaginDual (Multiplicative ℚ_[p]) |
      ∀ y ∈ C', dist (χ₀ y) (χ y) < ε / 5} ∈ 𝓝 χ₀ := by
    have heq : 𝓝 χ₀ = comap ContinuousMonoidHom.toContinuousMap
        (𝓝 (ContinuousMonoidHom.toContinuousMap χ₀)) :=
      (ContinuousMonoidHom.isInducing_toContinuousMap
        (Multiplicative ℚ_[p]) Circle).nhds_eq_comap χ₀
    rw [heq]
    exact Filter.preimage_mem_comap hW_nhd
  refine Filter.eventually_of_mem hU_nhd fun χ hχ ↦ ?_
  have hclose : ∀ x ∈ C, ‖(χ (Multiplicative.ofAdd x) : ℂ) -
      (χ₀ (Multiplicative.ofAdd x) : ℂ)‖ < ε / 5 := fun x hx ↦ by
    have hdist : dist (χ₀ (Multiplicative.ofAdd x)) (χ (Multiplicative.ofAdd x)) < ε / 5 :=
      hχ (Multiplicative.ofAdd x) ⟨x, hx, rfl⟩
    rw [dist_comm] at hdist
    have hdist' : dist (χ (Multiplicative.ofAdd x) : ℂ)
        (χ₀ (Multiplicative.ofAdd x) : ℂ) < ε / 5 := hdist
    rwa [Complex.dist_eq] at hdist'
  let g : ℚ_[p] → ℂ := fun x ↦ (χ (Multiplicative.ofAdd x) : ℂ)
  let g₀ : ℚ_[p] → ℂ := fun x ↦ (χ₀ (Multiplicative.ofAdd x) : ℂ)
  have hg_int : Integrable g μ :=
    Integrable.of_bound
      (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ by simp [g])
  have hg₀_int : Integrable g₀ μ :=
    Integrable.of_bound
      (continuous_subtype_val.comp (χ₀.continuous.comp continuous_ofAdd)).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ by simp [g₀])
  have hC_mset : MeasurableSet C := hC_comp.isClosed.measurableSet
  have hbound : ∀ x : ℚ_[p], ‖g x - g₀ x‖ ≤
      C.indicator (fun _ ↦ ε / 5) x + Cᶜ.indicator (fun _ ↦ 2) x := fun x ↦ by
    by_cases hx : x ∈ C
    · have hxc : x ∉ Cᶜ := fun h ↦ h hx
      rw [indicator_of_mem hx, indicator_of_notMem hxc, add_zero]
      exact (hclose x hx).le
    · have hxc : x ∈ Cᶜ := hx
      rw [indicator_of_notMem hx, indicator_of_mem hxc, zero_add]
      calc ‖g x - g₀ x‖ ≤ ‖g x‖ + ‖g₀ x‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp [g, g₀]
        _ = 2 := by norm_num
  have hint_diff : ‖lcaCharFun μ χ - lcaCharFun μ χ₀‖ ≤
      ∫ x : ℚ_[p], (C.indicator (fun _ ↦ ε / 5) x + Cᶜ.indicator (fun _ ↦ 2) x) ∂μ := by
    rw [lcaCharFun_def, lcaCharFun_def, ← integral_sub hg_int hg₀_int]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hg_int.sub hg₀_int).norm ?_ hbound)
    exact ((integrable_const (ε / 5)).indicator hC_mset).add
      ((integrable_const 2).indicator hC_mset.compl)
  have hint_rhs :
      (∫ x : ℚ_[p], (C.indicator (fun _ ↦ ε / 5) x + Cᶜ.indicator (fun _ ↦ 2) x) ∂μ) =
        μ.real C * (ε / 5) + μ.real Cᶜ * 2 := by
    rw [integral_add ((integrable_const (ε / 5)).indicator hC_mset)
        ((integrable_const 2).indicator hC_mset.compl),
      integral_indicator hC_mset, integral_indicator hC_mset.compl,
      integral_const, integral_const, smul_eq_mul, smul_eq_mul]
    simp [Measure.real]
  have hμC_le : μ.real C ≤ 1 := by
    refine (measureReal_mono (subset_univ C)).trans_eq ?_
    simp [Measure.real]
  rw [Complex.dist_eq]
  calc ‖lcaCharFun μ χ - lcaCharFun μ χ₀‖
      ≤ μ.real C * (ε / 5) + μ.real Cᶜ * 2 := hint_diff.trans hint_rhs.le
    _ ≤ 1 * (ε / 5) + (ε / 5) * 2 := by gcongr
    _ < ε := by linarith

private lemma continuous_dualMul_left {p : ℕ} [Fact p.Prime]
    (ψ : PontryaginDual (Multiplicative ℚ_[p])) :
    Continuous (fun c : ℚ_[p] ↦ dualMul c ψ) :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry _
    (ψ.continuous.comp (continuous_ofAdd.comp
      (continuous_fst.mul (continuous_toAdd.comp continuous_snd))))

private lemma tendsto_dualMul_pow_sq_zero {p : ℕ} [Fact p.Prime]
    {k : ℚ_[p]} (hk : ‖k‖ < 1) (ψ : PontryaginDual (Multiplicative ℚ_[p])) :
    Tendsto (fun n : ℕ ↦ dualMul ((k ^ 2) ^ n) ψ) atTop (𝓝 1) := by
  have hk2 : ‖k ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg k) hk (by norm_num)
  have hpow : Tendsto (fun n : ℕ ↦ (k ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hk2
  have hlim : Tendsto (fun n : ℕ ↦ dualMul ((k ^ 2) ^ n) ψ) atTop (𝓝 (dualMul 0 ψ)) :=
    (continuous_dualMul_left ψ).continuousAt.tendsto.comp hpow
  simpa [dualMul_zero] using hlim

private lemma exists_char_val_of_norm_lt {p : ℕ} [Fact p.Prime]
    {c₁ c₂ : ℚ_[p]} (hc₂ : c₂ ≠ 0) (hlt : ‖c₁‖ < ‖c₂‖)
    (f : PontryaginDual (Multiplicative ℚ_[p]) → ℂ)
    (hf_cont : Continuous f) (hf_one : f 1 = 1) (hf_ne : ∀ ψ, f ψ ≠ 0)
    {a : ℚ_[p]} (hfeq : ∀ χ, f (dualMul c₁ χ) * f (dualMul c₂ χ) =
      (χ (Multiplicative.ofAdd a) : ℂ)) :
    ∃ b : ℚ_[p], ∀ ψ, f ψ = (ψ (Multiplicative.ofAdd b) : ℂ) := by
  let k : ℚ_[p] := c₁ / c₂
  have hk_norm : ‖k‖ < 1 := by
    dsimp [k]
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hc₂)).mpr hlt
  have hmul_c₁ : ∀ ψ, dualMul c₁ (dualMul c₂⁻¹ ψ) = dualMul k ψ := fun ψ ↦ by
    rw [← dualMul_mul, inv_mul_eq_div]
  have hstep_f : ∀ ψ, f (dualMul k ψ) * f ψ =
      ((dualMul c₂⁻¹ ψ) (Multiplicative.ofAdd a) : ℂ) := fun ψ ↦ by
    have h := hfeq (dualMul c₂⁻¹ ψ)
    rwa [hmul_c₁, dualMul_inv_cancel hc₂] at h
  let θ : PontryaginDual (Multiplicative ℚ_[p]) → ℝ := fun ψ ↦ Real.log ‖f ψ‖
  have hθ_cont : Continuous θ :=
    hf_cont.norm.log fun ψ ↦ norm_ne_zero_iff.mpr (hf_ne ψ)
  have hθ_one : θ 1 = 0 := by simp [θ, hf_one]
  have hθ_flip : ∀ ψ, θ (dualMul k ψ) = -θ ψ := fun ψ ↦ by
    have hnorm := congrArg norm (hstep_f ψ)
    simp only [norm_mul, Circle.norm_coe] at hnorm
    have hlog := congrArg Real.log hnorm
    rw [Real.log_mul (norm_ne_zero_iff.mpr (hf_ne _)) (norm_ne_zero_iff.mpr (hf_ne _)),
      Real.log_one] at hlog
    dsimp [θ]
    linarith
  have hθ_sq : ∀ ψ, θ (dualMul (k ^ 2) ψ) = θ ψ := fun ψ ↦ by
    rw [sq, dualMul_mul, hθ_flip, hθ_flip]
    ring
  have hθ_iter : ∀ (n : ℕ) (ψ : PontryaginDual (Multiplicative ℚ_[p])),
      θ (dualMul ((k ^ 2) ^ n) ψ) = θ ψ := fun n ψ ↦ by
    induction n generalizing ψ with
    | zero => simp [dualMul_one]
    | succ n ih =>
      rw [pow_succ, dualMul_mul, hθ_sq, ih]
  have hf_norm : ∀ ψ, ‖f ψ‖ = 1 := fun ψ ↦ by
    have htend : Tendsto (fun n : ℕ ↦ θ (dualMul ((k ^ 2) ^ n) ψ)) atTop (𝓝 (θ 1)) :=
      hθ_cont.continuousAt.tendsto.comp (tendsto_dualMul_pow_sq_zero hk_norm ψ)
    have htend' : Tendsto (fun _ : ℕ ↦ θ ψ) atTop (𝓝 0) := by
      simpa [hθ_iter, hθ_one] using htend
    have hlog0 : θ ψ = 0 := tendsto_nhds_unique tendsto_const_nhds htend'
    have hpos : 0 < ‖f ψ‖ := norm_pos_iff.mpr (hf_ne ψ)
    rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
    · exact absurd h0 hpos.ne'
    · exact h1
    · linarith
  have hsum_ne : c₁ + c₂ ≠ 0 := by
    intro h0
    have heq : c₁ = -c₂ := eq_neg_of_add_eq_zero_left h0
    have hnorm : ‖c₁‖ = ‖c₂‖ := by rw [heq, norm_neg]
    exact hlt.ne hnorm
  let b : ℚ_[p] := a / (c₁ + c₂)
  let h : PontryaginDual (Multiplicative ℚ_[p]) → ℂ := fun ψ ↦
    f ψ * (ψ (Multiplicative.ofAdd (-b)) : ℂ)
  have hh_cont : Continuous h :=
    hf_cont.mul (continuous_subtype_val.comp
      (continuous_eval_const (F := Multiplicative ℚ_[p] →ₜ* Circle) (Multiplicative.ofAdd (-b))))
  have hh_one : h 1 = 1 := by simp [h, hf_one]
  have hh_prod : ∀ χ, h (dualMul c₁ χ) * h (dualMul c₂ χ) = 1 := fun χ ↦ by
    have h1 : (dualMul c₁ χ) (Multiplicative.ofAdd (-b)) *
        (dualMul c₂ χ) (Multiplicative.ofAdd (-b)) =
        χ (Multiplicative.ofAdd (-a)) := by
      simp only [dualMul_apply, toAdd_ofAdd, ← map_mul, ← ofAdd_add]
      congr 1
      have hba : c₁ * (-b) + c₂ * (-b) = -a := by
        dsimp [b]
        calc c₁ * -(a / (c₁ + c₂)) + c₂ * -(a / (c₁ + c₂))
            = -((c₁ + c₂) * (a / (c₁ + c₂))) := by ring
          _ = -a := by rw [mul_div_cancel₀ _ hsum_ne]
      rw [hba]
    have hcoe_mul :
        (((dualMul c₁ χ) (Multiplicative.ofAdd (-b)) *
            (dualMul c₂ χ) (Multiplicative.ofAdd (-b)) : Circle) : ℂ) =
          (((dualMul c₁ χ) (Multiplicative.ofAdd (-b)) : Circle) : ℂ) *
            (((dualMul c₂ χ) (Multiplicative.ofAdd (-b)) : Circle) : ℂ) :=
      Circle.coe_mul _ _
    calc h (dualMul c₁ χ) * h (dualMul c₂ χ)
        = (f (dualMul c₁ χ) * f (dualMul c₂ χ)) *
            (((dualMul c₁ χ) (Multiplicative.ofAdd (-b)) : Circle) : ℂ) *
              (((dualMul c₂ χ) (Multiplicative.ofAdd (-b)) : Circle) : ℂ) := by
          change (f (dualMul c₁ χ) *
              (((dualMul c₁ χ) (Multiplicative.ofAdd (-b)) : Circle) : ℂ)) *
            (f (dualMul c₂ χ) *
              (((dualMul c₂ χ) (Multiplicative.ofAdd (-b)) : Circle) : ℂ)) = _
          ring
      _ = (f (dualMul c₁ χ) * f (dualMul c₂ χ)) *
            (((dualMul c₁ χ) (Multiplicative.ofAdd (-b)) *
              (dualMul c₂ χ) (Multiplicative.ofAdd (-b)) : Circle) : ℂ) := by
          rw [hcoe_mul, mul_assoc]
      _ = (χ (Multiplicative.ofAdd a) : ℂ) * (χ (Multiplicative.ofAdd (-a)) : ℂ) := by
          rw [hfeq χ, h1]
      _ = ((χ (Multiplicative.ofAdd a) * χ (Multiplicative.ofAdd (-a)) : Circle) : ℂ) :=
          (Circle.coe_mul _ _).symm
      _ = 1 := by
          rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, Circle.coe_one]
  have hh_flip : ∀ ψ, h (dualMul k ψ) = (h ψ)⁻¹ := fun ψ ↦ by
    have h1 := hh_prod (dualMul c₂⁻¹ ψ)
    rw [hmul_c₁, dualMul_inv_cancel hc₂] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hh_sq : ∀ ψ, h (dualMul (k ^ 2) ψ) = h ψ := fun ψ ↦ by
    rw [sq, dualMul_mul, hh_flip, hh_flip, inv_inv]
  have hh_iter : ∀ (n : ℕ) (ψ : PontryaginDual (Multiplicative ℚ_[p])),
      h (dualMul ((k ^ 2) ^ n) ψ) = h ψ := fun n ψ ↦ by
    induction n generalizing ψ with
    | zero => simp [dualMul_one]
    | succ n ih =>
      rw [pow_succ, dualMul_mul, hh_sq, ih]
  refine ⟨b, fun ψ ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ h (dualMul ((k ^ 2) ^ n) ψ)) atTop (𝓝 (h 1)) :=
    hh_cont.continuousAt.tendsto.comp (tendsto_dualMul_pow_sq_zero hk_norm ψ)
  have htend' : Tendsto (fun _ : ℕ ↦ h ψ) atTop (𝓝 1) := by
    simpa [hh_iter, hh_one] using htend
  have hhψ : h ψ = 1 := tendsto_nhds_unique tendsto_const_nhds htend'
  have hmul_b : (ψ (Multiplicative.ofAdd (-b)) : ℂ) * (ψ (Multiplicative.ofAdd b) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one,
      Circle.coe_one]
  calc f ψ
      = f ψ * ((ψ (Multiplicative.ofAdd (-b)) : ℂ) * (ψ (Multiplicative.ofAdd b) : ℂ)) := by
        rw [hmul_b, mul_one]
    _ = h ψ * (ψ (Multiplicative.ofAdd b) : ℂ) := by
        change f ψ * ((ψ (Multiplicative.ofAdd (-b)) : ℂ) * (ψ (Multiplicative.ofAdd b) : ℂ)) =
          (f ψ * (ψ (Multiplicative.ofAdd (-b)) : ℂ)) * (ψ (Multiplicative.ofAdd b) : ℂ)
        rw [mul_assoc]
    _ = (ψ (Multiplicative.ofAdd b) : ℂ) := by rw [hhψ, one_mul]

end PadicDualHelpers

section MainTheorems

/-- **p-adic Li--Zheng theorem**: for four independent `ℚ_[p]`-valued random variables `ξ` with
nowhere-vanishing characteristic functions and nonzero coefficients `a₂, a₃, b₂, b₃ : ℚ_[p]`,
the joint distribution of `(linearForm₁ a₂ a₃ ξ, linearForm₂ b₂ b₃ ξ)` determines the
distribution of each `ξ j` up to shift whenever either `a₂ * b₃ ≠ a₃ * b₂`, or
`a₂ * b₃ = a₃ * b₂`, `‖a₂‖ ≠ ‖a₃‖`, and the middle pairs `(ξ 1, ξ 2)` and `(η 1, η 2)` are
identically distributed. -/
theorem theorem_3_2 (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ℚ_[p])
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (ξ : Fin 4 → Ω → ℚ_[p]) (η : Fin 4 → Ω' → ℚ_[p])
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j χ, lcaCharFun (P.map (ξ j)) χ ≠ 0)
    (hη_nz : ∀ j χ, lcaCharFun (P'.map (η j)) χ ≠ 0)
    (hcond : a₂ * b₃ ≠ a₃ * b₂ ∨
      (a₂ * b₃ = a₃ * b₂ ∧ ‖a₂‖ ≠ ‖a₃‖ ∧
        IdentDistrib (ξ 1) (ξ 2) P P ∧ IdentDistrib (η 1) (η 2) P' P'))
    (heq : IdentDistrib
      (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P') :
    ∀ j : Fin 4, ∃ α : ℚ_[p], P'.map (η j) = (P.map (ξ j)).map (· + α) := by
  rcases hcond with hdet | ⟨hdet, hnorm, hξ_id, hη_id⟩
  · exact lca_linearForms_of_det_ne padic_dual_isCompactElement
      (two_ne_zero : (2 : ℚ_[p]) ≠ 0) ha₂ ha₃ hb₂ hb₃ hdet
      hξ_indep hξ_meas hξ_nz hη_indep hη_meas hη_nz heq
  · obtain ⟨h0, h3, ⟨a, ha⟩⟩ := lca_linearForms_of_det_eq padic_dual_isCompactElement
      ha₂ ha₃ hb₂ hb₃ hdet hξ_indep hξ_meas hξ_nz hη_indep hη_meas hη_nz heq
    let f : PontryaginDual (Multiplicative ℚ_[p]) → ℂ := fun ψ ↦
      lcaCharFun (P'.map (η 1)) ψ / lcaCharFun (P.map (ξ 1)) ψ
    have hf_cont : Continuous f :=
      (continuous_lcaCharFun_padic (P'.map (η 1))).div
        (continuous_lcaCharFun_padic (P.map (ξ 1))) (hξ_nz 1)
    have hf_one : f 1 = 1 := by simp [f]
    have hf_ne : ∀ ψ, f ψ ≠ 0 := fun ψ ↦ div_ne_zero (hη_nz 1 ψ) (hξ_nz 1 ψ)
    have hfeq : ∀ χ, f (dualMul a₂ χ) * f (dualMul a₃ χ) = (χ (Multiplicative.ofAdd a) : ℂ) :=
      fun χ ↦ by
        have h := ha χ
        simpa only [f, hξ_id.map_eq, hη_id.map_eq] using h
    have hb : ∃ b : ℚ_[p], ∀ ψ, f ψ = (ψ (Multiplicative.ofAdd b) : ℂ) := by
      rcases lt_or_gt_of_ne hnorm with hlt | hgt
      · exact exists_char_val_of_norm_lt ha₃ hlt f hf_cont hf_one hf_ne hfeq
      · exact exists_char_val_of_norm_lt ha₂ hgt f hf_cont hf_one hf_ne
          fun χ ↦ by rw [mul_comm]; exact hfeq χ
    obtain ⟨b, hb⟩ := hb
    have hshift : ∀ {j : Fin 4}, (∀ ψ, lcaCharFun (P'.map (η j)) ψ =
        (ψ (Multiplicative.ofAdd b) : ℂ) * lcaCharFun (P.map (ξ j)) ψ) →
        P'.map (η j) = (P.map (ξ j)).map (· + b) := fun {j} hj ↦ by
      refine ext_of_forall_lcaCharFun_eq fun ψ ↦ ?_
      rw [lcaCharFun_map_add_const, hj ψ]
    have hratio₁ : ∀ ψ, lcaCharFun (P'.map (η 1)) ψ =
        (ψ (Multiplicative.ofAdd b) : ℂ) * lcaCharFun (P.map (ξ 1)) ψ := fun ψ ↦ by
      rw [← hb ψ]
      exact (div_mul_cancel₀ _ (hξ_nz 1 ψ)).symm
    have hratio₂ : ∀ ψ, lcaCharFun (P'.map (η 2)) ψ =
        (ψ (Multiplicative.ofAdd b) : ℂ) * lcaCharFun (P.map (ξ 2)) ψ := fun ψ ↦ by
      simpa only [hξ_id.map_eq, hη_id.map_eq] using hratio₁ ψ
    intro j
    fin_cases j
    · exact h0
    · exact ⟨b, hshift hratio₁⟩
    · exact ⟨b, hshift hratio₂⟩
    · exact h3

/-- For arbitrary nonzero coefficients `a₂, a₃, b₂, b₃ : ℚ_[p]`, the joint distribution of
`(linearForm₁ a₂ a₃ ξ, linearForm₂ b₂ b₃ ξ)` determines the outer marginal distributions `ξ 0`
and `ξ 3` up to shift. -/
theorem corollary_3_3 (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ℚ_[p])
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (ξ : Fin 4 → Ω → ℚ_[p]) (η : Fin 4 → Ω' → ℚ_[p])
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j χ, lcaCharFun (P.map (ξ j)) χ ≠ 0)
    (hη_nz : ∀ j χ, lcaCharFun (P'.map (η j)) χ ≠ 0)
    (heq : IdentDistrib
      (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P') :
    (∃ α₁ : ℚ_[p], P'.map (η 0) = (P.map (ξ 0)).map (· + α₁)) ∧
      (∃ α₄ : ℚ_[p], P'.map (η 3) = (P.map (ξ 3)).map (· + α₄)) := by
  by_cases hdet : a₂ * b₃ = a₃ * b₂
  · obtain ⟨h0, h3, _⟩ := lca_linearForms_of_det_eq padic_dual_isCompactElement
      ha₂ ha₃ hb₂ hb₃ hdet hξ_indep hξ_meas hξ_nz hη_indep hη_meas hη_nz heq
    exact ⟨h0, h3⟩
  · have hres := theorem_3_2 p P P' a₂ a₃ b₂ b₃ ha₂ ha₃ hb₂ hb₃ ξ η
      hξ_indep hη_indep hξ_meas hη_meas hξ_nz hη_nz (Or.inl hdet) heq
    exact ⟨hres 0, hres 3⟩

end MainTheorems

section Counterexample

private lemma countable_pontryaginDual_padicInt (p : ℕ) [Fact p.Prime] :
    Countable (PontryaginDual (Multiplicative ℤ_[p])) := by
  let Φ : ℕ × ℤ → Circle := fun mk ↦
    Circle.exp ((mk.2 : ℝ) * (2 * Real.pi) / (p : ℝ) ^ mk.1)
  have hmem : ∀ χ : PontryaginDual (Multiplicative ℤ_[p]),
      χ (Multiplicative.ofAdd 1) ∈ range Φ := by
    intro χ
    have h1_mem : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
      rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
    have hnhds : (fun x : ℤ_[p] ↦ χ (Multiplicative.ofAdd x)) ⁻¹'
        Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (0 : ℤ_[p]) :=
      (χ.continuous.comp continuous_ofAdd).continuousAt.preimage_mem_nhds
        ((Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds (by simpa using h1_mem))
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    have hlevel_mem : ∀ x ∈ TauCeti.padicIntLevel p m, χ x = 1 := fun x hx ↦ by
      refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
      rw [← map_pow]
      have hxn_mem : x ^ n ∈ TauCeti.padicIntLevel p m := (TauCeti.padicIntLevel p m).pow_mem hx n
      have hxn_norm : ‖(x ^ n).toAdd‖ ≤ (p : ℝ) ^ (-m : ℤ) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr
          (Ideal.mem_span_singleton.mpr ((TauCeti.mem_padicIntLevel_iff p m).mp hxn_mem))
      have hball : (x ^ n).toAdd ∈ Metric.ball (0 : ℤ_[p]) ε := by
        simpa [Metric.mem_ball, dist_zero_right] using hxn_norm.trans_lt hm
      rw [← ofAdd_toAdd (x ^ n)]
      exact hε_sub hball
    have hpow_mem : (Multiplicative.ofAdd (1 : ℤ_[p])) ^ (p ^ m) ∈
        TauCeti.padicIntLevel p m := by
      rw [TauCeti.mem_padicIntLevel_iff, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_one, Nat.cast_pow]
    have hpow_one : (χ (Multiplicative.ofAdd (1 : ℤ_[p]))) ^ (p ^ m) = 1 := by
      rw [← map_pow]
      exact hlevel_mem _ hpow_mem
    let z : Circle := χ (Multiplicative.ofAdd (1 : ℤ_[p]))
    have hexp_one : Circle.exp ((p ^ m : ℕ) * Complex.arg (z : ℂ)) = 1 := by
      have hcexp : Circle.exp ((p ^ m : ℕ) * Complex.arg (z : ℂ)) =
          (Circle.exp (Complex.arg (z : ℂ))) ^ (p ^ m) := by
        ext1
        rw [Circle.coe_exp, Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hcexp, Circle.exp_arg z]
      exact hpow_one
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hexp_one
    have hpm_ne : ((p : ℝ) ^ m) ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have harg : Complex.arg (z : ℂ) = (k : ℝ) * (2 * Real.pi) / (p : ℝ) ^ m := by
      have hk' : ((p : ℝ) ^ m) * Complex.arg (z : ℂ) = (k : ℝ) * (2 * Real.pi) := by
        simpa using hk
      exact eq_div_of_mul_eq hpm_ne (by rw [mul_comm]; exact hk')
    refine ⟨(m, k), ?_⟩
    change Circle.exp ((k : ℝ) * (2 * Real.pi) / (p : ℝ) ^ m) = z
    rw [← harg, Circle.exp_arg z]
  let f : PontryaginDual (Multiplicative ℤ_[p]) → range Φ := fun χ ↦
    ⟨χ (Multiplicative.ofAdd 1), hmem χ⟩
  have hf_inj : Function.Injective f := fun χ₁ χ₂ h ↦
    ContinuousMonoidHom.toMonoidHom_injective
      (MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top
        (TauCeti.topologicallyGenerates_ofAdd_one_padicInt p) χ₁.continuous χ₂.continuous
        (Set.eqOn_singleton.mpr (congrArg Subtype.val h)))
  have _ : Countable (range Φ) := (Set.countable_range Φ).to_subtype
  exact hf_inj.countable

private lemma exists_order_gt_two_pontryaginDual_padicInt (p : ℕ) [Fact p.Prime] :
    ∃ h₀ : PontryaginDual (Multiplicative ℤ_[p]), h₀ ≠ 1 ∧ h₀ ^ 2 ≠ 1 := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let h₀ : PontryaginDual (Multiplicative ℤ_[p]) :=
    { toFun := fun x ↦ ZMod.toCircle (PadicInt.toZModPow 2 x.toAdd)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, map_add, AddChar.map_add_eq_mul]
      continuous_toFun :=
        continuous_of_discreteTopology.comp
          ((PadicInt.continuous_toZModPow 2).comp continuous_toAdd) }
  have hp_ge : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hp2_ge : 4 ≤ p ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
  have h1_val : h₀ (Multiplicative.ofAdd 1) = ZMod.toCircle (1 : ZMod (p ^ 2)) := by
    change ZMod.toCircle (PadicInt.toZModPow 2 1) = ZMod.toCircle (1 : ZMod (p ^ 2))
    rw [map_one]
  have h2_val : (h₀ ^ 2) (Multiplicative.ofAdd 1) = ZMod.toCircle (2 : ZMod (p ^ 2)) := by
    change (h₀ (Multiplicative.ofAdd 1)) ^ 2 = ZMod.toCircle (2 : ZMod (p ^ 2))
    rw [h1_val, ← AddChar.map_nsmul_eq_pow, nsmul_one, Nat.cast_two]
  refine ⟨h₀, ?_, ?_⟩
  · intro heq
    have hval : ZMod.toCircle (1 : ZMod (p ^ 2)) = ZMod.toCircle (0 : ZMod (p ^ 2)) := by
      calc ZMod.toCircle (1 : ZMod (p ^ 2))
          = h₀ (Multiplicative.ofAdd 1) := h1_val.symm
        _ = (1 : PontryaginDual (Multiplicative ℤ_[p])) (Multiplicative.ofAdd 1) := by rw [heq]
        _ = ZMod.toCircle (0 : ZMod (p ^ 2)) := by simp
    have h10 : (1 : ZMod (p ^ 2)) = 0 := ZMod.injective_toCircle hval
    have hdvd : p ^ 2 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p ^ 2)).mp (by simpa using h10)
    have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  · intro heq
    have hval : ZMod.toCircle (2 : ZMod (p ^ 2)) = ZMod.toCircle (0 : ZMod (p ^ 2)) := by
      calc ZMod.toCircle (2 : ZMod (p ^ 2))
          = (h₀ ^ 2) (Multiplicative.ofAdd 1) := h2_val.symm
        _ = (1 : PontryaginDual (Multiplicative ℤ_[p])) (Multiplicative.ofAdd 1) := by rw [heq]
        _ = ZMod.toCircle (0 : ZMod (p ^ 2)) := by simp
    have h20 : (2 : ZMod (p ^ 2)) = 0 := ZMod.injective_toCircle hval
    have hdvd : p ^ 2 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ 2)).mp (by simpa using h20)
    have hle : p ^ 2 ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega

private lemma dualMul_comp_padicInt_eq_one_iff {p : ℕ} [Fact p.Prime]
    {a₂ a₃ : ℚ_[p]} (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hnorm : ‖a₂‖ = ‖a₃‖)
    (χ : PontryaginDual (Multiplicative ℚ_[p])) :
    let ιMul : Multiplicative ℤ_[p] →* Multiplicative ℚ_[p] :=
      PadicInt.Coe.ringHom.toAddMonoidHom.toMultiplicative
    (dualMul a₂ χ).toMonoidHom.comp ιMul = 1 ↔
      (dualMul a₃ χ).toMonoidHom.comp ιMul = 1 := by
  intro ιMul
  have hle_of_eq : ∀ {c₁ c₂ : ℚ_[p]}, c₁ ≠ 0 → ‖c₁‖ = ‖c₂‖ →
      (dualMul c₁ χ).toMonoidHom.comp ιMul = 1 →
      (dualMul c₂ χ).toMonoidHom.comp ιMul = 1 := by
    intro c₁ c₂ hc₁ hnc h1
    have hu_norm : ‖c₂ / c₁‖ ≤ 1 := by
      rw [norm_div, hnc, div_self (norm_pos_iff.mpr (by
        intro hc₂
        have : ‖c₁‖ = 0 := by rw [hnc, hc₂, norm_zero]
        exact hc₁ (norm_eq_zero.mp this))).ne']
    let u : ℤ_[p] := Padic.lift (c₂ / c₁) hu_norm
    refine MonoidHom.ext fun z ↦ ?_
    change (dualMul c₂ χ) (Multiplicative.ofAdd ((z.toAdd : ℤ_[p]) : ℚ_[p])) = 1
    rw [dualMul_apply, toAdd_ofAdd]
    have hmul : c₂ * (z.toAdd : ℚ_[p]) = c₁ * ((u * z.toAdd : ℤ_[p]) : ℚ_[p]) := by
      rw [PadicInt.coe_mul, PadicInt.coe_lift, ← mul_assoc, mul_div_cancel₀ _ hc₁]
    rw [hmul]
    have h1z := DFunLike.congr_fun h1 (Multiplicative.ofAdd (u * z.toAdd))
    change (dualMul c₁ χ) (Multiplicative.ofAdd ((u * z.toAdd : ℤ_[p]) : ℚ_[p])) = 1 at h1z
    rwa [dualMul_apply, toAdd_ofAdd] at h1z
  exact ⟨hle_of_eq ha₂ hnorm, hle_of_eq ha₃ hnorm.symm⟩

/-- Sharpness of the norm inequality in the $p$-adic Li--Zheng theorem: whenever nonzero
`a₂, a₃, b₂, b₃ : ℚ_[p]` satisfy `a₂ * b₃ = a₃ * b₂` and `‖a₂‖ = ‖a₃‖`, there exist independent
`ℚ_[p]`-valued random variables `ξ` and `η` with nowhere-vanishing characteristic functions,
identically distributed middle pairs, and identically distributed `(L₁, L₂)` pairs such that
neither `η 1` nor `η 2` is a shift of `ξ 1` or `ξ 2`. -/
theorem proposition_3_4 (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {a₂ a₃ b₂ b₃ : ℚ_[p]}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ = a₃ * b₂) (hnorm : ‖a₂‖ = ‖a₃‖) :
    ∃ (P P' : Measure (Fin 4 → ℚ_[p])) (ξ η : Fin 4 → (Fin 4 → ℚ_[p]) → ℚ_[p]),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧
      iIndepFun ξ P ∧ iIndepFun η P' ∧
      (∀ j, AEMeasurable (ξ j) P) ∧ (∀ j, AEMeasurable (η j) P') ∧
      (∀ j χ, lcaCharFun (P.map (ξ j)) χ ≠ 0) ∧
      (∀ j χ, lcaCharFun (P'.map (η j)) χ ≠ 0) ∧
      IdentDistrib (ξ 1) (ξ 2) P P ∧ IdentDistrib (η 1) (η 2) P' P' ∧
      IdentDistrib
        (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
        (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P' ∧
      (¬ ∃ α : ℚ_[p], P'.map (η 1) = (P.map (ξ 1)).map (· + α)) ∧
      (¬ ∃ α : ℚ_[p], P'.map (η 2) = (P.map (ξ 2)).map (· + α)) := by
  classical
  let mZ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let bZ : BorelSpace ℤ_[p] := ⟨rfl⟩
  let ι : ℤ_[p] →+ ℚ_[p] := PadicInt.Coe.ringHom.toAddMonoidHom
  have hι_cont : Continuous ι := continuous_subtype_val
  have hι_inj : Function.Injective ι := Subtype.coe_injective
  obtain ⟨μ, ν, hμ_prob, hν_prob, hμ_nz, hν_nz, hnot_shift, hratio⟩ :=
    exists_compactSubgroup_signFlip_counterexample ι hι_cont hι_inj
      (countable_pontryaginDual_padicInt p) (exists_order_gt_two_pontryaginDual_padicInt p)
  let m : Fin 4 → Measure ℚ_[p] := fun _ ↦ μ
  let m' : Fin 4 → Measure ℚ_[p] := ![μ, ν, ν, μ]
  have hm_prob : ∀ i : Fin 4, IsProbabilityMeasure (m i) := fun _ ↦ hμ_prob
  have hm'_prob : ∀ i : Fin 4, IsProbabilityMeasure (m' i) := fun i ↦ by
    fin_cases i
    · exact hμ_prob
    · exact hν_prob
    · exact hν_prob
    · exact hμ_prob
  let P : Measure (Fin 4 → ℚ_[p]) := Measure.pi m
  let P' : Measure (Fin 4 → ℚ_[p]) := Measure.pi m'
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP'_prob : IsProbabilityMeasure P' := inferInstance
  let ξ : Fin 4 → (Fin 4 → ℚ_[p]) → ℚ_[p] := fun j ω ↦ ω j
  let η : Fin 4 → (Fin 4 → ℚ_[p]) → ℚ_[p] := fun j ω' ↦ ω' j
  have hξ_indep : iIndepFun ξ P :=
    iIndepFun_pi (X := fun (_ : Fin 4) (x : ℚ_[p]) ↦ x) (fun _ ↦ aemeasurable_id)
  have hη_indep : iIndepFun η P' :=
    iIndepFun_pi (X := fun (_ : Fin 4) (x : ℚ_[p]) ↦ x) (fun _ ↦ aemeasurable_id)
  have hξ_meas : ∀ j, AEMeasurable (ξ j) P := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hη_meas : ∀ j, AEMeasurable (η j) P' := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hP_map : ∀ j : Fin 4, P.map (ξ j) = m j := fun j ↦ (measurePreserving_eval m j).map_eq
  have hP'_map : ∀ j : Fin 4, P'.map (η j) = m' j := fun j ↦ (measurePreserving_eval m' j).map_eq
  have hξ_nz : ∀ j χ, lcaCharFun (P.map (ξ j)) χ ≠ 0 := fun j χ ↦ by
    rw [hP_map j]
    exact hμ_nz χ
  have hη_nz : ∀ j χ, lcaCharFun (P'.map (η j)) χ ≠ 0 := fun j χ ↦ by
    rw [hP'_map j]
    fin_cases j
    · exact hμ_nz χ
    · exact hν_nz χ
    · exact hν_nz χ
    · exact hμ_nz χ
  have hξ_id : IdentDistrib (ξ 1) (ξ 2) P P :=
    ⟨hξ_meas 1, hξ_meas 2, by rw [hP_map 1, hP_map 2]⟩
  have hη_id : IdentDistrib (η 1) (η 2) P' P' :=
    ⟨hη_meas 1, hη_meas 2, by rw [hP'_map 1, hP'_map 2]; rfl⟩
  let c : ℚ_[p] := b₂ / a₂
  have hb₂_eq : b₂ = c * a₂ := (div_mul_cancel₀ b₂ ha₂).symm
  have hratio_coeff : a₂ / b₂ = a₃ / b₃ := (div_eq_div_iff hb₂ hb₃).mpr hdet
  have hb₃_eq : b₃ = c * a₃ := by
    calc b₃ = (b₃ / a₃) * a₃ := (div_mul_cancel₀ b₃ ha₃).symm
      _ = (a₃ / b₃)⁻¹ * a₃ := by rw [inv_div]
      _ = (a₂ / b₂)⁻¹ * a₃ := by rw [hratio_coeff]
      _ = c * a₃ := by rw [inv_div]
  have heq : IdentDistrib
      (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P' := by
    refine (identDistrib_linearForms_iff hξ_indep hξ_meas hη_indep hη_meas).mpr fun χ₁ χ₂ ↦ ?_
    rw [hP_map 0, hP_map 1, hP_map 2, hP_map 3, hP'_map 0, hP'_map 1, hP'_map 2, hP'_map 3]
    let ψ : PontryaginDual (Multiplicative ℚ_[p]) := χ₁ * dualMul c χ₂
    have hψ₂ : dualMul a₂ χ₁ * dualMul b₂ χ₂ = dualMul a₂ ψ := by
      rw [hb₂_eq, dualMul_mul, map_mul]
    have hψ₃ : dualMul a₃ χ₁ * dualMul b₃ χ₂ = dualMul a₃ ψ := by
      rw [hb₃_eq, dualMul_mul, map_mul]
    change lcaCharFun μ χ₁ * lcaCharFun μ (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
        lcaCharFun μ (dualMul a₃ χ₁ * dualMul b₃ χ₂) * lcaCharFun μ χ₂ =
      lcaCharFun μ χ₁ * lcaCharFun ν (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
        lcaCharFun ν (dualMul a₃ χ₁ * dualMul b₃ χ₂) * lcaCharFun μ χ₂
    rw [hψ₂, hψ₃]
    let r : PontryaginDual (Multiplicative ℚ_[p]) → ℂ := fun χ ↦
      @ite ℂ (χ.toMonoidHom.comp ι.toMultiplicative = 1) (Classical.propDecidable _) 1 (-1)
    have hν_eq : ∀ χ, lcaCharFun ν χ = r χ * lcaCharFun μ χ := fun χ ↦ by
      dsimp only [r]
      rw [← hratio χ, div_mul_cancel₀ _ (hμ_nz χ)]
    have hr_eq : r (dualMul a₂ ψ) = r (dualMul a₃ ψ) := by
      have hiff := dualMul_comp_padicInt_eq_one_iff ha₂ ha₃ hnorm ψ
      dsimp only [r]
      by_cases h1 : (dualMul a₂ ψ).toMonoidHom.comp ι.toMultiplicative = 1
      · have h2 : (dualMul a₃ ψ).toMonoidHom.comp ι.toMultiplicative = 1 := hiff.mp h1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      · have h2 : (dualMul a₃ ψ).toMonoidHom.comp ι.toMultiplicative ≠ 1 :=
          fun h ↦ h1 (hiff.mpr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    have hr_sq : r (dualMul a₂ ψ) * r (dualMul a₃ ψ) = 1 := by
      rw [← hr_eq]
      dsimp only [r]
      split_ifs <;> norm_num
    rw [hν_eq (dualMul a₂ ψ), hν_eq (dualMul a₃ ψ)]
    calc lcaCharFun μ χ₁ * lcaCharFun μ (dualMul a₂ ψ) *
          lcaCharFun μ (dualMul a₃ ψ) * lcaCharFun μ χ₂
        = lcaCharFun μ χ₁ * ((r (dualMul a₂ ψ) * r (dualMul a₃ ψ)) *
            lcaCharFun μ (dualMul a₂ ψ) * lcaCharFun μ (dualMul a₃ ψ)) *
            lcaCharFun μ χ₂ := by rw [hr_sq, one_mul]; ring
      _ = lcaCharFun μ χ₁ * (r (dualMul a₂ ψ) * lcaCharFun μ (dualMul a₂ ψ)) *
          (r (dualMul a₃ ψ) * lcaCharFun μ (dualMul a₃ ψ)) * lcaCharFun μ χ₂ := by ring
  have hnot₁ : ¬ ∃ α : ℚ_[p], P'.map (η 1) = (P.map (ξ 1)).map (· + α) := by
    rw [hP'_map 1, hP_map 1]
    exact hnot_shift
  have hnot₂ : ¬ ∃ α : ℚ_[p], P'.map (η 2) = (P.map (ξ 2)).map (· + α) := by
    rw [hP'_map 2, hP_map 2]
    exact hnot_shift
  exact ⟨P, P', ξ, η, hP_prob, hP'_prob, hξ_indep, hη_indep, hξ_meas, hη_meas,
    hξ_nz, hη_nz, hξ_id, hη_id, heq, hnot₁, hnot₂⟩

end Counterexample

end Papers.arxiv_2404_10916

end
