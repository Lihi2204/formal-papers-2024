module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2407_11228.WeakSolution

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2407_11228.LinearizedStep
import Papers.arxiv_2407_11228.NonlinearStep
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Implicit Euler Scheme and Rellich--Kondrachov Compactness on Subsingleton Domains

Handles the degenerate case `[Subsingleton E]` (covering zero-dimensional spatial types where
`IsLipschitzDomainWith` collapses) so that the main existence theorem `exists_weakSolution` holds
without any hidden `[Nontrivial E]` assumption.

## Main declarations

* `Papers.«arxiv-2407.11228».subsingleton_isCompactOperator_w1p_valueL`: compactness of
  `W1p.valueL` on a bounded open subset of a subsingleton Euclidean space.
* `Papers.«arxiv-2407.11228».subsingleton_exists_implicitEulerSeq`: existence of an implicit
  Euler sequence (`IsImplicitEulerSeq`) on a bounded open subset of a subsingleton space.

## Source correspondence

* Supports `Theorem 1.2` (`\label{thm:main}`) of `arxiv-update.tex`
  (`arXiv:2407.11228`) in the degenerate `d = 0` (`Subsingleton E`) case.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

section SubsingletonCase

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Subsingleton E]

omit [Subsingleton E] in
private lemma w1p_value_const_ae (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    (c : ℝ) : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value (W1p.const c : W1p volume Ω 2) x = c := by
  rw [W1p.value_const]
  exact (Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c).mono fun _ hx ↦ hx

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma lp_eq_const_of_subsingleton {μ : Measure E} [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    f = Lp.const 2 μ (f 0) :=
  Lp.ext ((Lp.coeFn_const 2 μ (f 0)).mono fun x hx ↦
    (congrArg f (Subsingleton.elim x 0)).trans hx.symm)

private lemma w1p_eq_const_of_subsingleton (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] (u : W1p volume Ω 2) :
    u = W1p.const (W1p.value u 0) :=
  W1p.ext_value ((lp_eq_const_of_subsingleton (W1p.value u)).trans (W1p.value_const _).symm)

/-- Compactness of `W1p.valueL` on any bounded open set in a `[Subsingleton E]` space. -/
theorem subsingleton_isCompactOperator_w1p_valueL (Ω : Opens E)
    (hBounded : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded hBounded
  let constW1p : ℝ →ₗ[ℝ] W1p volume Ω 2 :=
    { toFun := fun c ↦ W1p.const c
      map_add' := fun a b ↦ W1p.ext_value (Lp.ext (by
        filter_upwards [W1p.value_add_ae (W1p.const a : W1p volume Ω 2) (W1p.const b),
          w1p_value_const_ae Ω (a + b), w1p_value_const_ae Ω a, w1p_value_const_ae Ω b]
          with x hadd hab ha hb
        rw [hab, hadd, Pi.add_apply, ha, hb]))
      map_smul' := fun c a ↦ W1p.ext_value (Lp.ext (by
        filter_upwards [W1p.value_smul_ae c (W1p.const a : W1p volume Ω 2),
          w1p_value_const_ae Ω (c * a), w1p_value_const_ae Ω a] with x hsmul hca ha
        change W1p.value (W1p.const (c * a)) x = W1p.value (c • W1p.const a) x
        rw [hca, hsmul, Pi.smul_apply, smul_eq_mul, ha])) }
  have hsurjW : Function.Surjective constW1p :=
    fun u ↦ ⟨W1p.value u 0, (w1p_eq_const_of_subsingleton Ω u).symm⟩
  have hsurjL : Function.Surjective
      (Lp.constL 2 (volume.restrict (Ω : Set E)) ℝ).toLinearMap :=
    fun f ↦ ⟨f 0, (lp_eq_const_of_subsingleton f).symm⟩
  have : FiniteDimensional ℝ (W1p volume Ω 2) := Module.Finite.of_surjective constW1p hsurjW
  have : FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))) :=
    Module.Finite.of_surjective _ hsurjL
  have : ProperSpace (W1p volume Ω 2) := FiniteDimensional.proper ℝ (W1p volume Ω 2)
  have : ProperSpace (Lp ℝ 2 (volume.restrict (Ω : Set E))) := FiniteDimensional.proper ℝ _
  exact isCompactOperator_of_locallyCompactSpace_dom _

private lemma subsingleton_step (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ lam : ℝ} (hτ : 0 < τ) (hτ_half : τ < 1 / 2) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    {m_lo : ℝ} (hm_lo : 0 < m_lo) (u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hadm : InAdmissibleBox Ω u_prev m_prev)
    (hm_bnds : ∀ᵐ x ∂volume.restrict (Ω : Set E), m_lo ≤ m_prev x ∧ m_prev x ≤ 1 - τ) :
    ∃ u_next m_next w_next : W1p volume Ω 2,
      IsDiscreteEulerStep Ω τ lam u_prev m_prev u_next m_next w_next ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E),
        m_lo / (1 + τ * lam) ≤ W1p.value m_next x ∧ W1p.value m_next x ≤ 1 - τ := by
  rcases (Ω : Set E).eq_empty_or_nonempty with h_empty | h_nonempty
  · have hμ0 : volume.restrict (Ω : Set E) = 0 := by rw [h_empty, Measure.restrict_empty]
    have hae : ∀ {P : E → Prop}, ∀ᵐ x ∂volume.restrict (Ω : Set E), P x := fun {P} ↦ by
      simp [hμ0]
    refine ⟨0, 0, 0, (isDiscreteEulerStep_iff _ _ _ _ _ _ _ _).mpr
      ⟨⟨1 / 4, by norm_num, hae⟩, hae, fun φ ↦ ?_, hae⟩, hae⟩
    have h0 : ∀ f : E → ℝ, ∫ x in (Ω : Set E), f x = 0 := fun f ↦ by
      rw [hμ0, integral_zero_measure]
    exact (h0 _).trans (h0 _).symm
  · have hΩ_univ : (Ω : Set E) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ by
        rcases h_nonempty with ⟨y, hy⟩; rwa [Subsingleton.elim x y]
    have : NeBot (ae (volume.restrict (Ω : Set E))) := by
      rw [ae_neBot]; intro hzero
      have hpos : 0 < (volume.restrict (Ω : Set E)) Set.univ := by
        rw [Measure.restrict_apply_univ, hΩ_univ]
        exact isOpen_univ.measure_pos volume ⟨0, Set.mem_univ 0⟩
      rw [hzero] at hpos; simp at hpos
    obtain ⟨x₀, hbox0, hm0_bnd⟩ := (((inAdmissibleBox_def _ _ _).mp hadm).and hm_bnds).exists
    have hx₀ : x₀ = 0 := Subsingleton.elim x₀ 0
    subst hx₀
    have hbox0' : 0 ≤ u_prev 0 ∧ 0 ≤ m_prev 0 ∧ u_prev 0 + m_prev 0 ≤ 1 := hbox0
    have hm0_bnd' : m_lo ≤ m_prev 0 ∧ m_prev 0 ≤ 1 - τ := hm0_bnd
    have hu0_bnd : 0 ≤ u_prev 0 ∧ u_prev 0 ≤ 1 := ⟨hbox0'.1, by linarith [hbox0'.2.1, hbox0'.2.2]⟩
    have hm_prev_Icc : m_prev 0 ∈ Set.Icc 0 1 := ⟨hm_lo.le.trans hm0_bnd'.1, by linarith⟩
    let uFn : ℝ → ℝ := cellFromEntropy τ lam (m_prev 0)
    let mFn : ℝ → ℝ := ecmFromEntropy τ lam (m_prev 0)
    let g : ℝ → ℝ := fun w ↦ τ * w - (uFn w * (1 - (uFn w + mFn w)) - (uFn w - u_prev 0) / τ)
    let K₁ : ℝ≥0 := ⟨1 / (1 - τ * lam), by have := sub_pos.mpr hτlam; positivity⟩
    let K₂ : ℝ≥0 := ⟨τ * lam / (1 - τ * lam), by have := sub_pos.mpr hτlam; positivity⟩
    have hu_cont : Continuous uFn :=
      (LipschitzWith.of_dist_le_mul (K := K₁) fun w₁ w₂ ↦ by
        rw [Real.dist_eq]
        exact abs_cellFromEntropy_sub_le hτ hlam hτlam hm_prev_Icc w₁ w₂).continuous
    have hm_cont : Continuous mFn :=
      (LipschitzWith.of_dist_le_mul (K := K₂) fun w₁ w₂ ↦ by
        rw [Real.dist_eq]
        exact abs_ecmFromEntropy_sub_le hτ hlam hτlam hm_prev_Icc w₁ w₂).continuous
    have hg_cont : Continuous g :=
      (continuous_const.mul continuous_id).sub
        ((hu_cont.mul (continuous_const.sub (hu_cont.add hm_cont))).sub
          ((hu_cont.sub continuous_const).div_const τ))
    let C : ℝ := (1 + 1 / τ) / τ
    have hC_nn : 0 ≤ C := by positivity
    have hbox_w : ∀ w, 0 ≤ uFn w ∧ 0 ≤ mFn w ∧ uFn w + mFn w ≤ 1 := fun w ↦
      ⟨cellFromEntropy_nonneg hτ.le hlam.le hm_prev_Icc w,
        (ecmFromEntropy_mem_Icc hτ.le hlam.le hm_prev_Icc w).1,
        cellFromEntropy_add_ecmFromEntropy_le_one hτ.le hlam.le hm_prev_Icc w⟩
    have hrhs_bdd : ∀ w, -(1 / τ) ≤ uFn w * (1 - (uFn w + mFn w)) - (uFn w - u_prev 0) / τ ∧
        uFn w * (1 - (uFn w + mFn w)) - (uFn w - u_prev 0) / τ ≤ 1 + 1 / τ := fun w ↦ by
      have hw := hbox_w w
      have hreac_nn : 0 ≤ uFn w * (1 - (uFn w + mFn w)) := mul_nonneg hw.1 (sub_nonneg.mpr hw.2.2)
      have hreac_le : uFn w * (1 - (uFn w + mFn w)) ≤ 1 := by nlinarith [hw.1, hw.2.1, hw.2.2]
      have hdiff_lo : -(1 / τ) ≤ -(uFn w - u_prev 0) / τ := by
        rw [show -(1 / τ) = (-1) / τ by ring, div_le_div_iff_of_pos_right hτ]
        linarith [hw.1, hw.2.1, hw.2.2, hu0_bnd.2]
      have hdiff_hi : -(uFn w - u_prev 0) / τ ≤ 1 / τ := by
        rw [div_le_div_iff_of_pos_right hτ]; linarith [hw.1, hu0_bnd.1, hu0_bnd.2]
      constructor <;> linarith [show -(uFn w - u_prev 0) / τ = -((uFn w - u_prev 0) / τ) by ring]
    have hg_neg : g (-C) ≤ 0 := by
      dsimp only [g, C]
      have hmul : τ * -((1 + 1 / τ) / τ) = -(1 + 1 / τ) := by field_simp [hτ.ne']
      linarith [(hrhs_bdd (-C)).1]
    have hg_pos : 0 ≤ g C := by
      dsimp only [g, C]
      have hmul : τ * ((1 + 1 / τ) / τ) = 1 + 1 / τ := by field_simp [hτ.ne']
      linarith [(hrhs_bdd C).2]
    obtain ⟨w0, hw0_mem, hw0_eq⟩ :=
      intermediate_value_Icc (by linarith : -C ≤ C) hg_cont.continuousOn ⟨hg_neg, hg_pos⟩
    have hw0_abs : |w0| ≤ C := abs_le.mpr hw0_mem
    have hτ1 : τ < 1 := by linarith
    have hsb := strict_bounds_fromEntropy hτ hτ1 hlam hw0_abs hm_lo hm0_bnd'.1 hm0_bnd'.2
    let u0 := uFn w0; let m0 := mFn w0
    let ε₁ := (1 / (1 + Real.exp C)) * τ; let ε₂ := m_lo / (1 + τ * lam)
    let ε₃ := τ * (1 - 1 / (1 + Real.exp (-C))); let ε := min ε₁ (min ε₂ ε₃)
    have hε₃ : 0 < ε₃ :=
      mul_pos hτ (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (-C)])))
    have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) hε₃)
    have hε_le₃ : ε ≤ ε₃ := (min_le_right ε₁ (min ε₂ ε₃)).trans (min_le_right ε₂ ε₃)
    refine ⟨W1p.const u0, W1p.const m0, W1p.const w0,
      (isDiscreteEulerStep_iff _ _ _ _ _ _ _ _).mpr ⟨⟨ε, hε, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · filter_upwards [w1p_value_const_ae Ω u0, w1p_value_const_ae Ω m0] with x hu hm
      rw [hu, hm]
      exact ⟨(min_le_left _ _).trans hsb.2.2.1,
        ((min_le_right _ _).trans (min_le_left _ _)).trans hsb.1,
        hsb.2.2.2.2.2.trans (by linarith [hε_le₃])⟩
    · filter_upwards [w1p_value_const_ae Ω w0, w1p_value_const_ae Ω u0,
        w1p_value_const_ae Ω m0] with x hw hu hm
      rw [hw, hu, hm]
      dsimp only [u0, m0, uFn, mFn]
      rw [cellFromEntropy_def]
      exact (entropyVar_sigmoid_mul (by linarith [hsb.2.1]) w0).symm
    · intro φ
      have hg0 : τ * w0 = u0 * (1 - (u0 + m0)) - (u0 - u_prev 0) / τ := sub_eq_zero.mp hw0_eq
      have hu_ae := w1p_value_const_ae Ω u0
      have hm_ae := w1p_value_const_ae Ω m0
      have hw_ae := w1p_value_const_ae Ω w0
      have hgw_ae : ∀ᵐ x ∂volume.restrict (Ω : Set E),
          W1p.gradient (W1p.const w0 : W1p volume Ω 2) x = 0 :=
        Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
      have hup_ae : ∀ᵐ x ∂volume.restrict (Ω : Set E), u_prev x = u_prev 0 :=
        Eventually.of_forall fun x ↦ congrArg u_prev (Subsingleton.elim x 0)
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, hm_ae, hw_ae, hgw_ae, hup_ae] with x hux hmx hwx hgwx hupx
      rw [hgwx, inner_zero_left, mul_zero, zero_add, hwx, hux, hmx, hupx, hg0]
    · have ha0 : 0 ≤ sigmoid w0 := (sigmoid_pos w0).le
      have hm_eq := solveECMPointwise_eq (c := τ * lam * sigmoid w0) (m_prev := m_prev 0)
        (by positivity) hm_prev_Icc.2
      rw [← ecmFromEntropy_def] at hm_eq
      have hm_ode0 : (m0 - m_prev 0) / τ = -lam * m0 * u0 := by
        rw [div_eq_iff hτ.ne']
        change ecmFromEntropy τ lam (m_prev 0) w0 - m_prev 0 = _ at hm_eq
        dsimp only [m0, u0, mFn, uFn]
        rw [cellFromEntropy_def]
        linarith
      filter_upwards [w1p_value_const_ae Ω m0, w1p_value_const_ae Ω u0,
        Eventually.of_forall fun x ↦ congrArg m_prev (Subsingleton.elim x 0)] with x hmx hux hmpx
      rw [hmx, hux, hmpx]; exact hm_ode0
    · filter_upwards [w1p_value_const_ae Ω m0] with x hmx
      rw [hmx]; exact ⟨hsb.1, hsb.2.1⟩

private structure SubEulerState (Ω : Opens E) (τ lam : ℝ) (k : ℕ) where
  u : W1p volume Ω 2
  m : W1p volume Ω 2
  w : W1p volume Ω 2
  uVal : Lp ℝ 2 (volume.restrict (Ω : Set E))
  hadm : InAdmissibleBox Ω uVal (W1p.value m)
  hm_bnds : ∀ᵐ x ∂volume.restrict (Ω : Set E),
    (τ / (1 + τ * lam)) ^ k * τ ≤ W1p.value m x ∧ W1p.value m x ≤ 1 - τ

private def subEulerNext (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ lam : ℝ} (hτ : 0 < τ) (hτ_half : τ < 1 / 2) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    {k : ℕ} (st : SubEulerState Ω τ lam k) : SubEulerState Ω τ lam (k + 1) :=
  let h := subsingleton_step Ω hτ hτ_half hlam hτlam (by positivity) st.uVal (W1p.value st.m)
    st.hadm st.hm_bnds
  let u1 := h.choose
  let m1 := h.choose_spec.choose
  let w1 := h.choose_spec.choose_spec.choose
  let hs := h.choose_spec.choose_spec.choose_spec
  { u := u1
    m := m1
    w := w1
    uVal := W1p.value u1
    hadm := (hs.1.inStrictAdmissibleBox).inAdmissibleBox
    hm_bnds := hs.2.mono fun _ hx ↦ by
      have hτ1 : τ ≤ 1 := by linarith
      have hpow : (τ / (1 + τ * lam)) ^ (k + 1) * τ ≤
          ((τ / (1 + τ * lam)) ^ k * τ) / (1 + τ * lam) := by
        rw [show (τ / (1 + τ * lam)) ^ (k + 1) * τ =
          ((τ / (1 + τ * lam)) ^ k * τ) / (1 + τ * lam) * τ by rw [pow_succ]; ring]
        exact mul_le_of_le_one_right (by positivity) hτ1
      exact ⟨hpow.trans hx.1, hx.2⟩ }

private lemma subEulerNext_isDiscreteEulerStep (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {τ lam : ℝ} (hτ : 0 < τ) (hτ_half : τ < 1 / 2)
    (hlam : 0 < lam) (hτlam : τ * lam < 1) {k : ℕ} (st : SubEulerState Ω τ lam k) :
    let next := subEulerNext Ω hτ hτ_half hlam hτlam st
    IsDiscreteEulerStep Ω τ lam st.uVal (W1p.value st.m) next.u next.m next.w :=
  (subsingleton_step Ω hτ hτ_half hlam hτlam (by positivity) st.uVal (W1p.value st.m)
    st.hadm st.hm_bnds).choose_spec.choose_spec.choose_spec.1

private def subEulerSeq (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))]
    {τ lam : ℝ} (hτ : 0 < τ) (hτ_half : τ < 1 / 2) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀))
    (hm0_bnds : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      τ ≤ W1p.value m₀ x ∧ W1p.value m₀ x ≤ 1 - τ) :
    ∀ k : ℕ, SubEulerState Ω τ lam k
  | 0 => ⟨0, m₀, 0, u₀, h0_box, by simpa only [pow_zero, one_mul] using hm0_bnds⟩
  | k + 1 => subEulerNext Ω hτ hτ_half hlam hτlam
      (subEulerSeq Ω hτ hτ_half hlam hτlam u₀ m₀ h0_box hm0_bnds k)

/-- Existence of an implicit Euler sequence on any bounded open set in a `[Subsingleton E]`
space. -/
theorem subsingleton_exists_implicitEulerSeq (Ω : Opens E)
    (hBounded : Bornology.IsBounded (Ω : Set E)) {τ lam : ℝ} (hτ : 0 < τ) (hτ_half : τ < 1 / 2)
    (hlam : 0 < lam) (hτlam : τ * lam < 1) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (m₀ : W1p volume Ω 2) (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀))
    (hm0_bnds : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      τ ≤ W1p.value m₀ x ∧ W1p.value m₀ x ≤ 1 - τ) :
    ∃ uSeq mSeq wSeq : ℕ → W1p volume Ω 2,
      IsImplicitEulerSeq Ω τ lam u₀ m₀ uSeq mSeq wSeq := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded hBounded
  let st := subEulerSeq Ω hτ hτ_half hlam hτlam u₀ m₀ h0_box hm0_bnds
  refine ⟨fun k ↦ (st k).u, fun k ↦ (st k).m, fun k ↦ (st k).w,
    (isImplicitEulerSeq_iff _ _ _ _ _ _ _ _).mpr ⟨h0_box, rfl, fun k ↦ ?_⟩⟩
  have hu_eq : uValSeq Ω u₀ (fun j ↦ (st j).u) k = (st k).uVal := by
    cases k <;> [rw [uValSeq_zero]; rw [uValSeq_succ]] <;> rfl
  rw [hu_eq]
  exact subEulerNext_isDiscreteEulerStep Ω hτ hτ_half hlam hτlam (st k)

end SubsingletonCase

end Papers.arxiv_2407_11228
end
