module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineLocal
public import Papers.arxiv_2405_00730.Coercivity

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Connected.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Positivity and Second-Order Regularity of First-Step Minimizers

This module formalizes Theorem `\ref{fms2}` from Section 5 (`\label{sec:pm}`) of *Two-step
minimization approach to an $L^\infty$-constrained variational problem with a generalized potential*
(`arXiv:2405.00730`), proving under standard Lean axioms that when $V = V_0 + V_1$ with bounded
positive $V_0 \in L^\infty(\mathbb{R})$ and $V_1 \in L^1(\mathbb{R})$, any first-step minimizer
$u_a \in K_a$ satisfies $u_a(x) > 0$ for all $x \in \mathbb{R}$, $u_a \in W^{2,1}(J)$ on
$J = \{x \in \mathbb{R} \mid u_a(x) < 1\}$, and $u_a''(x) = (V_0(x) + V_1(x)) u_a(x)$ for a.e.
$x \in J$.

## Main declarations

* `Papers.«arxiv-2405.00730».pos_and_memW21_of_isFirstStepMin`: Theorem `\ref{fms2}`.

## Source correspondence

* Section 5 (`\label{fms2}`, `\eqref{baru}`, `\eqref{JJ}`, `\eqref{vineq}`) of
  `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

private lemma ae_essInf_le_ofLp_top (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) ≤ (V₀ : ℝ → ℝ) x := by
  have hae_bd : ∀ᵐ x ∂(volume : Measure ℝ), |(V₀ : ℝ → ℝ) x| ≤ ‖V₀‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top V₀] with x hx
    rwa [← Real.norm_eq_abs]
  have hbd_lo : IsBoundedUnder (· ≥ ·) (ae (volume : Measure ℝ)) (V₀ : ℝ → ℝ) :=
    ⟨-‖V₀‖, eventually_map.mpr (hae_bd.mono fun x hx ↦ (abs_le.mp hx).1)⟩
  exact ae_essInf_le hbd_lo

private lemma locallyIntegrable_mul_realLineEval {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (u : H1R) : LocallyIntegrable (fun x ↦ f x * realLineEval u x) volume := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  refine ((hf K hK).norm.const_mul (realLineSupNorm u)).mono'
    ((hf K hK).aestronglyMeasurable.mul (continuous_realLineEval u).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm (realLineSupNorm u)]
  exact mul_le_mul_of_nonneg_left (abs_realLineEval_le_realLineSupNorm u x) (abs_nonneg _)

private lemma locallyIntegrable_mul_continuous {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : Continuous g) : LocallyIntegrable (fun x ↦ f x * g x) volume := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn (s := K))
  refine ((hf K hK).norm.const_mul M).mono'
    ((hf K hK).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)

private lemma locallyIntegrable_comp_neg {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun r ↦ f (-r)) volume := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  have hpre : Neg.neg ⁻¹' (Neg.neg ⁻¹' K) = K := by ext x; simp
  have hKneg : IsCompact (Neg.neg ⁻¹' K) := (Homeomorph.neg ℝ).isCompact_preimage.mpr hK
  have h1 : IntegrableOn (fun r ↦ f (-r)) (Neg.neg ⁻¹' (Neg.neg ⁻¹' K)) volume :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Neg.neg ⁻¹' K)).mpr
      (hf (Neg.neg ⁻¹' K) hKneg)
  rwa [hpre] at h1

private lemma locallyIntegrable_norm {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x ↦ ‖f x‖) volume := by
  rw [locallyIntegrable_iff] at hf ⊢
  exact fun K hK ↦ (hf K hK).norm

private lemma intervalIntegrable_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [locallyIntegrable_iff] at hf
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((hf (Icc a b) isCompact_Icc).mono_set Ioc_subset_Icc_self)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      ((hf (Icc b a) isCompact_Icc).mono_set Ioc_subset_Icc_self)).symm

private lemma abs_mem_constraintSet_and_energy_eq (V₀ : Lp ℝ ⊤ (volume : Measure ℝ))
    (V₁ : Lp ℝ 1 (volume : Measure ℝ)) {a : ℝ} {u : H1R} (hu_mem : u ∈ constraintSet a) :
    TauCeti.W1p.abs ENNReal.ofNat_ne_top u ∈ constraintSet a ∧
      energy (TauCeti.W1p.abs ENNReal.ofNat_ne_top u) (ofLp ⊤ V₀ + ofLp 1 V₁) =
        energy u (ofLp ⊤ V₀ + ofLp 1 V₁) := by
  let ubar : H1R := TauCeti.W1p.abs ENNReal.ofNat_ne_top u
  have hsup_eq : realLineSupNorm ubar = realLineSupNorm u := by
    refine le_antisymm ?_ ?_
    · rw [realLineSupNorm_le_iff]
      intro x
      rw [realLineEval_abs, abs_abs]
      exact abs_realLineEval_le_realLineSupNorm u x
    · rw [realLineSupNorm_le_iff]
      intro x
      calc |realLineEval u x| = |realLineEval ubar x| := by rw [realLineEval_abs, abs_abs]
        _ ≤ realLineSupNorm ubar := abs_realLineEval_le_realLineSupNorm ubar x
  have hmem : ubar ∈ constraintSet a := by
    rw [mem_constraintSet_iff] at hu_mem ⊢
    refine ⟨?_, ?_⟩
    · rw [realLineEval_abs, hu_mem.1, abs_one]
    · rw [hsup_eq, hu_mem.2]
  have hderiv_norm : ‖h1DerivL ubar‖ = ‖h1DerivL u‖ := by
    have hae := (W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top u).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    have hae' : ∀ᵐ x ∂(volume : Measure ℝ),
        ‖(h1DerivL ubar : ℝ → ℝ) x‖ = ‖(h1DerivL u : ℝ → ℝ) x‖ := by
      filter_upwards [hae] with x hx
      rwa [coeFn_h1DerivL, coeFn_h1DerivL]
    exact le_antisymm
      (Lp.norm_le_norm_of_ae_le (hae'.mono fun _ hx ↦ hx.le))
      (Lp.norm_le_norm_of_ae_le (hae'.mono fun _ hx ↦ hx.ge))
  have hpot0 : (ofLp ⊤ V₀).val ubar ubar = (ofLp ⊤ V₀).val u u := by
    refine (ofLp_apply ⊤ V₀ ubar ubar).trans ((integral_congr_ae ?_).trans
      (ofLp_apply ⊤ V₀ u u).symm)
    exact Eventually.of_forall fun x ↦ by
      dsimp only [ubar]
      simp only [realLineEval_abs, mul_assoc, abs_mul_abs_self]
  have hpot1 : (ofLp 1 V₁).val ubar ubar = (ofLp 1 V₁).val u u := by
    refine (ofLp_apply 1 V₁ ubar ubar).trans ((integral_congr_ae ?_).trans
      (ofLp_apply 1 V₁ u u).symm)
    exact Eventually.of_forall fun x ↦ by
      dsimp only [ubar]
      simp only [realLineEval_abs, mul_assoc, abs_mul_abs_self]
  refine ⟨hmem, ?_⟩
  have h1 := energy_add_potential ubar (ofLp ⊤ V₀) (ofLp 1 V₁)
  have h2 := energy_def ubar (ofLp ⊤ V₀)
  have h3 := energy_add_potential u (ofLp ⊤ V₀) (ofLp 1 V₁)
  have h4 := energy_def u (ofLp ⊤ V₀)
  linarith [h1, h2, h3, h4, congrArg (· ^ 2) hderiv_norm, hpot0, hpot1]

private lemma hasWeakLineDerivOn_h1DerivL_of_isMin (V₀ : Lp ℝ ⊤ (volume : Measure ℝ))
    (V₁ : Lp ℝ 1 (volume : Measure ℝ)) {a : ℝ} {u : H1R}
    (hu_mem : u ∈ constraintSet a)
    (hu_min : ∀ v ∈ constraintSet a,
      energy u (ofLp ⊤ V₀ + ofLp 1 V₁) ≤ energy v (ofLp ⊤ V₀ + ofLp 1 V₁)) :
    HasWeakLineDerivOn volume
      ⟨{x : ℝ | |realLineEval u x| < 1},
        isOpen_lt (continuous_realLineEval u).abs continuous_const⟩
      (h1DerivL u : ℝ → ℝ)
      (fun x ↦ ((V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) * realLineEval u x) 1 := by
  let J : Opens ℝ :=
    ⟨{x : ℝ | |realLineEval u x| < 1}, isOpen_lt (continuous_realLineEval u).abs continuous_const⟩
  let V : PotentialSpace := ofLp ⊤ V₀ + ofLp 1 V₁
  let W : ℝ → ℝ := fun x ↦ ((V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) * realLineEval u x
  have hu'_loc : LocallyIntegrableOn (h1DerivL u : ℝ → ℝ) J volume :=
    ((Lp.memLp (h1DerivL u)).locallyIntegrable (by norm_num)).locallyIntegrableOn (s := J)
  have hV_loc : LocallyIntegrable (fun x ↦ (V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) volume :=
    ((Lp.memLp V₀).locallyIntegrable le_top).add
      ((memLp_one_iff_integrable.mp (Lp.memLp V₁)).locallyIntegrable)
  have hW_loc : LocallyIntegrableOn W J volume :=
    (locallyIntegrable_mul_realLineEval hV_loc u).locallyIntegrableOn (s := J)
  rw [TauCeti.hasWeakLineDerivOn_iff hu'_loc hW_loc]
  intro φ hφ hsupp htsupp
  obtain ⟨ψ, hψ⟩ := exists_h1R_of_contDiff_hasCompactSupport hφ hsupp
  have hψ_deriv : (h1DerivL ψ : ℝ → ℝ) =ᵐ[volume] deriv φ := by
    have h1 : HasWeakLineDerivOn volume ⊤ φ (h1DerivL ψ : ℝ → ℝ) 1 :=
      (hasWeakLineDerivOn_h1ValueL ψ).congr_ae
        (((h1ValueL_ae_eq_realLineEval ψ).trans (Eventually.of_forall hψ)).filter_mono
          (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ])))
    have h2 : HasWeakLineDerivOn volume ⊤ φ (deriv φ) 1 :=
      hasWeakLineDerivOn_of_hasLineDerivAt
        (hφ.continuous.locallyIntegrable.locallyIntegrableOn (s := (⊤ : Opens ℝ)))
        ((hφ.continuous_deriv (by simp)).locallyIntegrable.locallyIntegrableOn (s := (⊤ : Opens ℝ)))
        fun x _ ↦ by simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (hφ.differentiable (by simp) x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    exact (h1.ae_eq h2).filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have ha_not_J : a ∉ (J : Set ℝ) := by
    change ¬ |realLineEval u a| < 1
    rw [(mem_constraintSet_iff.mp hu_mem).1, abs_one]; exact lt_irrefl 1
  have hφ_a : φ a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ ha_not_J (htsupp ha)
  have hex_tau : ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Ioo (-τ) τ, u + t • ψ ∈ constraintSet a := by
    rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
      have hψ0 : ψ = 0 := realLineEval_injective <| funext fun x ↦ by
        rw [hψ x, realLineEval_zero]; exact image_eq_zero_of_notMem_tsupport (by simp [hemp])
      simpa [hψ0] using hu_mem
    · obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
        hsupp.exists_isMaxOn hne (continuous_realLineEval u).abs.continuousOn
      have hx₀_lt : |realLineEval u x₀| < 1 := htsupp hx₀K
      let M : ℝ := |realLineEval u x₀|
      let Cφ : ℝ := max (realLineSupNorm ψ) 1
      have hCφ_pos : 0 < Cφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let τ : ℝ := (1 - M) / Cφ
      refine ⟨τ, div_pos (sub_pos.mpr hx₀_lt) hCφ_pos, fun t ht ↦ ?_⟩
      rw [mem_constraintSet_iff]
      have hat_eq : realLineEval (u + t • ψ) a = 1 := by
        rw [realLineEval_add, realLineEval_smul, (mem_constraintSet_iff.mp hu_mem).1, hψ a,
          hφ_a, mul_zero, add_zero]
      refine ⟨hat_eq, le_antisymm ?_ ?_⟩
      · rw [realLineSupNorm_le_iff]; intro x
        rw [realLineEval_add, realLineEval_smul, hψ x]
        by_cases hxK : x ∈ tsupport φ
        · have ht_abs : |t| ≤ τ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          have hφ_le : |φ x| ≤ Cφ := by
            rw [← hψ x]; exact (abs_realLineEval_le_realLineSupNorm ψ x).trans (le_max_left _ _)
          calc |realLineEval u x + t * φ x| ≤ |realLineEval u x| + |t| * |φ x| := by
                simpa only [abs_mul] using abs_add_le (realLineEval u x) (t * φ x)
            _ ≤ M + τ * Cφ := add_le_add (hx₀_max hxK)
                (mul_le_mul ht_abs hφ_le (abs_nonneg _) (div_pos (sub_pos.mpr hx₀_lt) hCφ_pos).le)
            _ = 1 := by dsimp only [τ]; field_simp [hCφ_pos.ne']; ring
        · rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero, add_zero]
          exact (abs_realLineEval_le_realLineSupNorm u x).trans_eq
            (mem_constraintSet_iff.mp hu_mem).2
      · calc (1 : ℝ) = |realLineEval (u + t • ψ) a| := by rw [hat_eq, abs_one]
          _ ≤ realLineSupNorm (u + t • ψ) := abs_realLineEval_le_realLineSupNorm (u + t • ψ) a
  obtain ⟨τ, hτ_pos, hτ⟩ := hex_tau
  let g : ℝ → ℝ := fun t ↦ energy (u + t • ψ) V
  let c₁ : ℝ := 2 * (inner ℝ (h1DerivL u) (h1DerivL ψ) + V.val u ψ)
  let c₂ : ℝ := ‖h1DerivL ψ‖ ^ 2 + V.val ψ ψ
  have hg_quad : ∀ t : ℝ, g t = g 0 + c₁ * t + c₂ * t ^ 2 := fun t ↦ by
    have hd_norm : ‖h1DerivL (u + t • ψ)‖ ^ 2 =
        ‖h1DerivL u‖ ^ 2 + 2 * t * inner ℝ (h1DerivL u) (h1DerivL ψ) +
          t ^ 2 * ‖h1DerivL ψ‖ ^ 2 := by
      rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hv_bilin : V.val (u + t • ψ) (u + t • ψ) =
        V.val u u + 2 * t * V.val u ψ + t ^ 2 * V.val ψ ψ := by
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul, PotentialSpace.symm V ψ u]; ring
    dsimp only [g, c₁, c₂]; simp only [energy_def, zero_smul, add_zero, hd_norm, hv_bilin]; ring
  have hg_deriv : HasDerivAt g c₁ 0 := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ g 0 + c₁ * t + c₂ * t ^ 2)
        (0 + c₁ * 1 + c₂ * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      ((hasDerivAt_const (0 : ℝ) (g 0)).add ((hasDerivAt_id (0 : ℝ)).const_mul c₁)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂)
    have hval : (0 : ℝ) + c₁ * 1 + c₂ * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) = c₁ := by simp
    rw [hval] at hpoly
    rwa [show g = fun t : ℝ ↦ g 0 + c₁ * t + c₂ * t ^ 2 from funext hg_quad]
  have hg_min : IsLocalMin g 0 := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    exact ⟨Ioo (-τ) τ, Ioo_mem_nhds (neg_lt_zero.mpr hτ_pos) hτ_pos,
      fun t ht ↦ by simpa [g] using hu_min (u + t • ψ) (hτ t ht)⟩
  have hc₁_zero : c₁ = 0 := hg_min.hasDerivAt_eq_zero hg_deriv
  have hinner_eq : inner ℝ (h1DerivL u) (h1DerivL ψ) =
      ∫ x, lineDeriv ℝ φ x 1 • (h1DerivL u : ℝ → ℝ) x := by
    rw [L2.inner_def]
    refine integral_congr_ae (hψ_deriv.mono fun x hx ↦ ?_)
    have hld : lineDeriv ℝ φ x 1 = deriv φ x := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((hφ.differentiable (by simp) x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv
    simp only [hx, hld, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hV_eq : V.val u ψ = ∫ x, φ x • W x := by
    dsimp only [V, W]
    rw [PotentialSpace.add_apply, ofLp_apply, ofLp_apply,
      ← integral_add (integrable_lp_mul_realLineEval V₀ u ψ)
        (integrable_lp_mul_realLineEval V₁ u ψ)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [hψ x, smul_eq_mul]; ring)
  have hsum0 : inner ℝ (h1DerivL u) (h1DerivL ψ) + V.val u ψ = 0 := by
    dsimp only [c₁] at hc₁_zero; linarith
  rw [hinner_eq, hV_eq] at hsum0
  linarith

private lemma eq_zero_on_Icc_of_hasWeakLineDerivOn_nonneg {u : H1R} {Vfun : ℝ → ℝ} {c d x₀ : ℝ}
    (hnonneg : ∀ x : ℝ, 0 ≤ realLineEval u x)
    (hVloc : LocallyIntegrable Vfun volume)
    (hd2 : HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩ (h1DerivL u : ℝ → ℝ)
      (fun x ↦ Vfun x * realLineEval u x) 1)
    (hx₀ : x₀ ∈ Ioo c d) (hx₀_zero : realLineEval u x₀ = 0) :
    ∀ x ∈ Icc c d, realLineEval u x = 0 := by
  let W : ℝ → ℝ := fun x ↦ Vfun x * realLineEval u x
  have hW_loc : LocallyIntegrable W volume := locallyIntegrable_mul_realLineEval hVloc u
  obtain ⟨k, hk⟩ := (TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
    (hW_loc.locallyIntegrableOn (s := Ioo c d)) hx₀).mp hd2
  let g : ℝ → ℝ := fun t ↦ k + ∫ s in x₀..t, W s
  have hg_cont : Continuous g :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (intervalIntegrable_of_locallyIntegrable hW_loc) x₀)
  have hu_int : ∀ t ∈ Icc c d, realLineEval u t = ∫ s in x₀..t, g s := fun t ht ↦ by
    have hftc := realLineEval_sub_eq_integral_h1DerivL u x₀ t
    rw [hx₀_zero, sub_zero] at hftc
    rw [hftc]
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo_ae : (h1DerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Icc c d)] g := by
      rwa [← restrict_Ioo_eq_restrict_Icc]
    have hsub : Ι x₀ t ⊆ Icc c d :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨hx₀.1.le, hx₀.2.le⟩ ht)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hIoo_ae] with s hs hmem
    exact hs (hsub hmem)
  have hg_x₀ : g x₀ = 0 := by
    have hderiv_int : HasDerivAt (fun t ↦ ∫ s in x₀..t, g s) (g x₀) x₀ :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable x₀ x₀)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hderiv_u : HasDerivAt (realLineEval u) (g x₀) x₀ :=
      hderiv_int.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Icc_mem_nhds hx₀.1 hx₀.2)
        fun t ht ↦ hu_int t ht)
    have hmin_u : IsLocalMin (realLineEval u) x₀ :=
      Filter.Eventually.of_forall fun t ↦ by rw [hx₀_zero]; exact hnonneg t
    exact hmin_u.hasDerivAt_eq_zero hderiv_u
  have hk0 : k = 0 := by simpa [g] using hg_x₀
  have hg_eq : ∀ t : ℝ, g t = ∫ s in x₀..t, W s := fun t ↦ by simp [g, hk0]
  let y : ℝ → ℝ := fun t ↦ realLineEval u t + |g t|
  let w : ℝ → ℝ := fun t ↦ 1 + |Vfun t|
  have hy_cont : Continuous y := (continuous_realLineEval u).add hg_cont.abs
  have hy_nn : ∀ t : ℝ, 0 ≤ y t := fun t ↦ add_nonneg (hnonneg t) (abs_nonneg _)
  have hw_loc : LocallyIntegrable w volume :=
    (locallyIntegrable_const (1 : ℝ)).add (locallyIntegrable_norm hVloc)
  have hW_norm_loc : LocallyIntegrable (fun s ↦ ‖W s‖) volume := locallyIntegrable_norm hW_loc
  have hright : ∀ t ∈ Icc x₀ d, y t = 0 := by
    have hgron : y =ᵐ[volume.restrict (Ioo x₀ d)] 0 := by
      refine MeasureTheory.ae_eq_zero_of_ae_le_setIntegral
        (Eventually.of_forall fun t ↦ hy_nn t) ?_
        (hw_loc.integrableOn_isCompact isCompact_Icc |>.mono_set Ioo_subset_Icc_self) ?_
      · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hy_cont.continuousOn (s := Icc x₀ d))
        refine ⟨M, (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)⟩
        have hle := hM t (Ioo_subset_Icc_self ht)
        rwa [Real.norm_of_nonneg (hy_nn t)] at hle
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
        have ht_Icc : t ∈ Icc c d := ⟨hx₀.1.le.trans ht.1.le, ht.2.le⟩
        have hu_le : realLineEval u t ≤ ∫ s in Ioo x₀ t, |g s| := by
          rw [hu_int t ht_Icc, intervalIntegral.integral_of_le ht.1.le,
            ← integral_Ioc_eq_integral_Ioo]
          refine (le_abs_self _).trans ?_
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm g
        have hg_le : |g t| ≤ ∫ s in Ioo x₀ t, |Vfun s| * realLineEval u s := by
          rw [hg_eq t, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
          have hnorm : |∫ s in Ioo x₀ t, W s| ≤ ∫ s in Ioo x₀ t, |W s| := by
            simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm W
          refine hnorm.trans_eq ?_
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only [W]
          rw [abs_mul, abs_of_nonneg (hnonneg s)]
        have hint_sum : (∫ s in Ioo x₀ t, |g s|) +
            ∫ s in Ioo x₀ t, |Vfun s| * realLineEval u s ≤ ∫ s in Ioo x₀ t, w s * y s := by
          have hi1 : IntegrableOn (fun s ↦ |g s|) (Ioo x₀ t) volume :=
            hg_cont.abs.locallyIntegrable.integrableOn_isCompact isCompact_Icc |>.mono_set
              Ioo_subset_Icc_self
          have hi2 : IntegrableOn (fun s ↦ |Vfun s| * realLineEval u s) (Ioo x₀ t) volume :=
            (hW_norm_loc.integrableOn_isCompact isCompact_Icc |>.mono_set
              Ioo_subset_Icc_self).congr (Eventually.of_forall fun s ↦ by
                dsimp only [W, Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg (hnonneg s)])
          have hi3 : IntegrableOn (fun s ↦ w s * y s) (Ioo x₀ t) volume :=
            (locallyIntegrable_mul_continuous hw_loc hy_cont).integrableOn_isCompact
              isCompact_Icc |>.mono_set Ioo_subset_Icc_self
          rw [← integral_add hi1 hi2]
          refine integral_mono (hi1.add hi2) hi3 fun s ↦ ?_
          dsimp only [w, y]
          have h1 : |g s| ≤ realLineEval u s + |g s| := le_add_of_nonneg_left (hnonneg s)
          have h2 : |Vfun s| * realLineEval u s ≤ |Vfun s| * (realLineEval u s + |g s|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
          linarith
        dsimp only [y]
        linarith
    rw [restrict_Ioo_eq_restrict_Icc] at hgron
    intro t ht
    exact Measure.eqOn_Icc_of_ae_eq volume hx₀.2.ne hgron hy_cont.continuousOn
      continuousOn_const ht
  have hleft : ∀ t ∈ Icc c x₀, y t = 0 := by
    let yr : ℝ → ℝ := fun r ↦ y (-r)
    let wr : ℝ → ℝ := fun r ↦ w (-r)
    have hyr_cont : Continuous yr := hy_cont.comp continuous_neg
    have hwr_loc : LocallyIntegrable wr volume := locallyIntegrable_comp_neg hw_loc
    have hgron : yr =ᵐ[volume.restrict (Ioo (-x₀) (-c))] 0 := by
      refine MeasureTheory.ae_eq_zero_of_ae_le_setIntegral
        (Eventually.of_forall fun r ↦ hy_nn (-r)) ?_
        (hwr_loc.integrableOn_isCompact isCompact_Icc |>.mono_set Ioo_subset_Icc_self) ?_
      · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hyr_cont.continuousOn (s := Icc (-x₀) (-c)))
        refine ⟨M, (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr ↦ ?_)⟩
        have hle := hM r (Ioo_subset_Icc_self hr)
        rwa [Real.norm_of_nonneg (hy_nn (-r))] at hle
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr ↦ ?_)
        have ht_mem : -r ∈ Ioo c x₀ := ⟨lt_neg.mp hr.2, neg_lt.mp hr.1⟩
        have ht_Icc : -r ∈ Icc c d := ⟨ht_mem.1.le, ht_mem.2.le.trans hx₀.2.le⟩
        have hu_le : realLineEval u (-r) ≤ ∫ z in Ioo (-x₀) r, |g (-z)| := by
          rw [hu_int (-r) ht_Icc, intervalIntegral.integral_symm,
            intervalIntegral.integral_of_le ht_mem.2.le, integral_Ioc_eq_integral_Ioo,
            ← integral_Ioc_eq_integral_Ioo (x := -x₀) (y := r),
            ← intervalIntegral.integral_of_le hr.1.le]
          have hcomp : ∫ z in (-x₀)..r, |g (-z)| = ∫ s in Ioo (-r) x₀, |g s| := by
            rw [intervalIntegral.integral_comp_neg (fun s ↦ |g s|), neg_neg,
              intervalIntegral.integral_of_le ht_mem.2.le, integral_Ioc_eq_integral_Ioo]
          rw [hcomp]
          refine (neg_le_abs _).trans ?_
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm g
        have hg_le : |g (-r)| ≤ ∫ z in Ioo (-x₀) r, |Vfun (-z)| * realLineEval u (-z) := by
          rw [hg_eq (-r), intervalIntegral.integral_symm, _root_.abs_neg,
            intervalIntegral.integral_of_le ht_mem.2.le, integral_Ioc_eq_integral_Ioo,
            ← integral_Ioc_eq_integral_Ioo (x := -x₀) (y := r),
            ← intervalIntegral.integral_of_le hr.1.le]
          have hcomp : ∫ z in (-x₀)..r, |Vfun (-z)| * realLineEval u (-z) =
              ∫ s in Ioo (-r) x₀, |Vfun s| * realLineEval u s := by
            rw [intervalIntegral.integral_comp_neg (fun s ↦ |Vfun s| * realLineEval u s), neg_neg,
              intervalIntegral.integral_of_le ht_mem.2.le, integral_Ioc_eq_integral_Ioo]
          rw [hcomp]
          have hnorm : |∫ s in Ioo (-r) x₀, W s| ≤ ∫ s in Ioo (-r) x₀, |W s| := by
            simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm W
          refine hnorm.trans_eq ?_
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only [W]
          rw [abs_mul, abs_of_nonneg (hnonneg s)]
        have hint_sum : (∫ z in Ioo (-x₀) r, |g (-z)|) +
            ∫ z in Ioo (-x₀) r, |Vfun (-z)| * realLineEval u (-z) ≤
              ∫ z in Ioo (-x₀) r, wr z * yr z := by
          have hi1 : IntegrableOn (fun z ↦ |g (-z)|) (Ioo (-x₀) r) volume :=
            ((hg_cont.abs.comp continuous_neg).locallyIntegrable.integrableOn_isCompact
              isCompact_Icc).mono_set Ioo_subset_Icc_self
          have hi2 : IntegrableOn (fun z ↦ |Vfun (-z)| * realLineEval u (-z))
              (Ioo (-x₀) r) volume :=
            (((locallyIntegrable_comp_neg hW_norm_loc).integrableOn_isCompact
              isCompact_Icc).mono_set Ioo_subset_Icc_self).congr (Eventually.of_forall fun z ↦ by
                dsimp only [W, Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg (hnonneg (-z))])
          have hi3 : IntegrableOn (fun z ↦ wr z * yr z) (Ioo (-x₀) r) volume :=
            ((locallyIntegrable_mul_continuous hwr_loc hyr_cont).integrableOn_isCompact
              isCompact_Icc).mono_set Ioo_subset_Icc_self
          rw [← integral_add hi1 hi2]
          refine integral_mono (hi1.add hi2) hi3 fun z ↦ ?_
          dsimp only [wr, yr, w, y]
          have h1 : |g (-z)| ≤ realLineEval u (-z) + |g (-z)| :=
            le_add_of_nonneg_left (hnonneg (-z))
          have h2 : |Vfun (-z)| * realLineEval u (-z) ≤
              |Vfun (-z)| * (realLineEval u (-z) + |g (-z)|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
          linarith
        dsimp only [yr, y]; linarith
    rw [restrict_Ioo_eq_restrict_Icc] at hgron
    intro t ht
    simpa [yr] using Measure.eqOn_Icc_of_ae_eq volume (neg_lt_neg hx₀.1).ne hgron
      hyr_cont.continuousOn continuousOn_const ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  intro x hx
  rcases le_total x x₀ with hle | hge
  · have hy0 := hleft x ⟨hx.1, hle⟩; dsimp only [y] at hy0; linarith [hnonneg x, abs_nonneg (g x)]
  · have hy0 := hright x ⟨hge, hx.2⟩; dsimp only [y] at hy0; linarith [hnonneg x, abs_nonneg (g x)]

private lemma pos_of_isFirstStepMin (V₀ : Lp ℝ ⊤ (volume : Measure ℝ))
    (V₁ : Lp ℝ 1 (volume : Measure ℝ)) {a : ℝ} {u_a : H1R}
    (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a,
      energy u_a (ofLp ⊤ V₀ + ofLp 1 V₁) ≤ energy u (ofLp ⊤ V₀ + ofLp 1 V₁)) :
    ∀ x : ℝ, 0 < realLineEval u_a x := by
  let ubar : H1R := TauCeti.W1p.abs ENNReal.ofNat_ne_top u_a
  obtain ⟨hubar_mem, hubar_en⟩ := abs_mem_constraintSet_and_energy_eq V₀ V₁ hu_mem
  have hubar_min : ∀ u ∈ constraintSet a,
      energy ubar (ofLp ⊤ V₀ + ofLp 1 V₁) ≤ energy u (ofLp ⊤ V₀ + ofLp 1 V₁) := fun u hu ↦ by
    rw [hubar_en]; exact hu_min u hu
  have hd2_bar := hasWeakLineDerivOn_h1DerivL_of_isMin V₀ V₁ hubar_mem hubar_min
  let J : Opens ℝ :=
    ⟨{x : ℝ | |realLineEval ubar x| < 1},
      isOpen_lt (continuous_realLineEval ubar).abs continuous_const⟩
  have hubar_le_one : ∀ x : ℝ, realLineEval ubar x ≤ 1 := fun x ↦ by
    rw [realLineEval_abs]
    exact (abs_realLineEval_le_realLineSupNorm u_a x).trans_eq (mem_constraintSet_iff.mp hu_mem).2
  have hV_loc : LocallyIntegrable (fun x ↦ (V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) volume :=
    ((Lp.memLp V₀).locallyIntegrable le_top).add
      ((memLp_one_iff_integrable.mp (Lp.memLp V₁)).locallyIntegrable)
  have hubar_nn : ∀ x : ℝ, 0 ≤ realLineEval ubar x := fun x ↦ by
    rw [realLineEval_abs]; exact abs_nonneg _
  have hne_zero : ∀ x : ℝ, realLineEval u_a x ≠ 0 := by
    intro x₀ hx₀
    have hx₀_bar : realLineEval ubar x₀ = 0 := by rw [realLineEval_abs, hx₀, _root_.abs_zero]
    have hx₀_J : x₀ ∈ (J : Set ℝ) := by
      change |realLineEval ubar x₀| < 1; rw [hx₀_bar, _root_.abs_zero]; exact zero_lt_one
    let J₀ : Set ℝ := connectedComponentIn (J : Set ℝ) x₀
    have hJ₀_open : IsOpen J₀ := J.isOpen.connectedComponentIn
    have hJ₀_conn : IsConnected J₀ :=
      ⟨⟨x₀, mem_connectedComponentIn hx₀_J⟩, isPreconnected_connectedComponentIn⟩
    have hJ₀_sub : J₀ ⊆ (J : Set ℝ) := connectedComponentIn_subset (J : Set ℝ) x₀
    have hx₀_J₀ : x₀ ∈ J₀ := mem_connectedComponentIn hx₀_J
    have ha_not_J : a ∉ (J : Set ℝ) := by
      change ¬ |realLineEval ubar a| < 1
      rw [(mem_constraintSet_iff.mp hubar_mem).1, abs_one]; exact lt_irrefl 1
    have ha_not_J₀ : a ∉ J₀ := fun ha ↦ ha_not_J (hJ₀_sub ha)
    have hx₀_ne_a : x₀ ≠ a := fun h ↦ ha_not_J₀ (h ▸ hx₀_J₀)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp J.isOpen x₀ hx₀_J
    have hubar_eq_one : ∀ b : ℝ, b ∉ (J : Set ℝ) → realLineEval ubar b = 1 := fun b hbJ ↦ by
      have hnot : ¬ |realLineEval ubar b| < 1 := hbJ
      rw [abs_of_nonneg (hubar_nn b), not_lt] at hnot; exact le_antisymm (hubar_le_one b) hnot
    rcases lt_or_gt_of_ne hx₀_ne_a with hlt | hgt
    · let S : Set ℝ := J₀ ∩ Icc x₀ a
      have hS_ne : S.Nonempty := ⟨x₀, hx₀_J₀, left_mem_Icc.mpr hlt.le⟩
      have hS_bdd : BddAbove S := ⟨a, fun _ hx ↦ hx.2.2⟩
      let b : ℝ := sSup S
      have hx₀_lt_b : x₀ < b := by
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hJ₀_open x₀ hx₀_J₀
        let d := min (ε / 2) ((a - x₀) / 2)
        have hd : 0 < d := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hlt))
        have hz_J₀ : x₀ + d ∈ J₀ := hε_sub <| by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
          linarith [min_le_left (ε / 2) ((a - x₀) / 2)]
        exact (lt_add_of_pos_right x₀ hd).trans_le (le_csSup hS_bdd
          ⟨hz_J₀, by linarith, by linarith [min_le_right (ε / 2) ((a - x₀) / 2)]⟩)
      have hb_le_a : b ≤ a := csSup_le hS_ne fun _ hx ↦ hx.2.2
      have hIco_sub : Ico x₀ b ⊆ J₀ := fun y hy ↦ by
        obtain ⟨z, hzS, hyz⟩ := exists_lt_of_lt_csSup hS_ne hy.2
        exact hJ₀_conn.isPreconnected.ordConnected.out hx₀_J₀ hzS.1 ⟨hy.1, hyz.le⟩
      have hb_not_J₀ : b ∉ J₀ := fun hbJ₀ ↦ by
        have hb_lt_a : b < a := lt_of_le_of_ne hb_le_a fun h ↦ ha_not_J₀ (h ▸ hbJ₀)
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hJ₀_open b hbJ₀
        let d := min (ε / 2) ((a - b) / 2)
        have hd : 0 < d := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hb_lt_a))
        have hz_J₀ : b + d ∈ J₀ := hε_sub <| by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
          linarith [min_le_left (ε / 2) ((a - b) / 2)]
        exact not_lt_of_ge (le_csSup hS_bdd
          ⟨hz_J₀, by linarith, by linarith [min_le_right (ε / 2) ((a - b) / 2)]⟩)
          (lt_add_of_pos_right b hd)
      have hb_not_J : b ∉ (J : Set ℝ) := fun hbJ ↦ by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp J.isOpen b hbJ
        let d := min (r / 2) ((b - x₀) / 2)
        have hd : 0 < d := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hx₀_lt_b))
        have hw_ball : b - d ∈ Metric.ball b r := by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, _root_.abs_neg, abs_of_pos hd]
          linarith [min_le_left (r / 2) ((b - x₀) / 2)]
        have hw_J₀ : b - d ∈ J₀ :=
          hIco_sub ⟨by linarith [min_le_right (r / 2) ((b - x₀) / 2)], sub_lt_self b hd⟩
        exact hb_not_J₀ (((convex_ball b r).isPreconnected.subset_connectedComponentIn hw_ball
          hr_sub).trans (connectedComponentIn_eq hw_J₀).symm.subset (Metric.mem_ball_self hr_pos))
      have hubar_b : realLineEval ubar b = 1 := hubar_eq_one b hb_not_J
      have hIoo_J : Ioo (x₀ - δ / 2) b ⊆ (J : Set ℝ) := fun y hy ↦ by
        rcases lt_or_ge y x₀ with hyx | hyx
        · refine hδ_sub ?_; rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)]
          linarith [hy.1]
        · exact hJ₀_sub (hIco_sub ⟨hyx, hy.2⟩)
      have hb0 := eq_zero_on_Icc_of_hasWeakLineDerivOn_nonneg hubar_nn hV_loc
        (hd2_bar.mono (Ω' := ⟨Ioo (x₀ - δ / 2) b, isOpen_Ioo⟩) hIoo_J)
        ⟨by linarith, hx₀_lt_b⟩ hx₀_bar b ⟨by linarith, le_rfl⟩
      linarith
    · let S : Set ℝ := J₀ ∩ Icc a x₀
      have hS_ne : S.Nonempty := ⟨x₀, hx₀_J₀, right_mem_Icc.mpr hgt.le⟩
      have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.2.1⟩
      let b : ℝ := sInf S
      have hb_lt_x₀ : b < x₀ := by
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hJ₀_open x₀ hx₀_J₀
        let d := min (ε / 2) ((x₀ - a) / 2)
        have hd : 0 < d := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr hgt))
        have hz_J₀ : x₀ - d ∈ J₀ := hε_sub <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, _root_.abs_neg, abs_of_pos hd]
          linarith [min_le_left (ε / 2) ((x₀ - a) / 2)]
        exact (csInf_le hS_bdd
          ⟨hz_J₀, by linarith [min_le_right (ε / 2) ((x₀ - a) / 2)], by linarith⟩).trans_lt
          (sub_lt_self x₀ hd)
      have ha_le_b : a ≤ b := le_csInf hS_ne fun _ hx ↦ hx.2.1
      have hIoc_sub : Ioc b x₀ ⊆ J₀ := fun y hy ↦ by
        obtain ⟨z, hzS, hzy⟩ := exists_lt_of_csInf_lt hS_ne hy.1
        exact hJ₀_conn.isPreconnected.ordConnected.out hzS.1 hx₀_J₀ ⟨hzy.le, hy.2⟩
      have hb_not_J₀ : b ∉ J₀ := fun hbJ₀ ↦ by
        have ha_lt_b : a < b := lt_of_le_of_ne ha_le_b fun h ↦ ha_not_J₀ (h ▸ hbJ₀)
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hJ₀_open b hbJ₀
        let d := min (ε / 2) ((b - a) / 2)
        have hd : 0 < d := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr ha_lt_b))
        have hz_J₀ : b - d ∈ J₀ := hε_sub <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, _root_.abs_neg, abs_of_pos hd]
          linarith [min_le_left (ε / 2) ((b - a) / 2)]
        exact not_lt_of_ge (csInf_le hS_bdd
          ⟨hz_J₀, by linarith [min_le_right (ε / 2) ((b - a) / 2)], by linarith⟩)
          (sub_lt_self b hd)
      have hb_not_J : b ∉ (J : Set ℝ) := fun hbJ ↦ by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp J.isOpen b hbJ
        let d := min (r / 2) ((x₀ - b) / 2)
        have hd : 0 < d := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hb_lt_x₀))
        have hw_ball : b + d ∈ Metric.ball b r := by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
          linarith [min_le_left (r / 2) ((x₀ - b) / 2)]
        have hw_J₀ : b + d ∈ J₀ :=
          hIoc_sub ⟨lt_add_of_pos_right b hd, by linarith [min_le_right (r / 2) ((x₀ - b) / 2)]⟩
        exact hb_not_J₀ (((convex_ball b r).isPreconnected.subset_connectedComponentIn hw_ball
          hr_sub).trans (connectedComponentIn_eq hw_J₀).symm.subset (Metric.mem_ball_self hr_pos))
      have hubar_b : realLineEval ubar b = 1 := hubar_eq_one b hb_not_J
      have hIoo_J : Ioo b (x₀ + δ / 2) ⊆ (J : Set ℝ) := fun y hy ↦ by
        rcases le_or_gt y x₀ with hyx | hyx
        · exact hJ₀_sub (hIoc_sub ⟨hy.1, hyx⟩)
        · refine hδ_sub ?_; rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hyx)]
          linarith [hy.2]
      have hb0 := eq_zero_on_Icc_of_hasWeakLineDerivOn_nonneg hubar_nn hV_loc
        (hd2_bar.mono (Ω' := ⟨Ioo b (x₀ + δ / 2), isOpen_Ioo⟩) hIoo_J)
        ⟨hb_lt_x₀, by linarith⟩ hx₀_bar b ⟨le_rfl, by linarith⟩
      linarith
  intro x
  by_contra hle
  have hlt : realLineEval u_a x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne_zero x)
  have hua : realLineEval u_a a = 1 := (mem_constraintSet_iff.mp hu_mem).1
  rcases lt_trichotomy x a with hxa | rfl | hax
  · obtain ⟨c, _, hc⟩ := (intermediate_value_Icc hxa.le (continuous_realLineEval u_a).continuousOn)
      ⟨hlt.le, hua ▸ zero_le_one⟩
    exact hne_zero c hc
  · linarith
  · obtain ⟨c, _, hc⟩ := (intermediate_value_Icc' hax.le (continuous_realLineEval u_a).continuousOn)
      ⟨hlt.le, hua ▸ zero_le_one⟩
    exact hne_zero c hc

private lemma hasWeakLineDerivOn_Ioi_comp_neg {R₁ : ℝ} {u u' : ℝ → ℝ}
    (hu_loc : LocallyIntegrable u volume) (hu'_loc : LocallyIntegrable u' volume)
    (h : HasWeakLineDerivOn volume ⟨Iio (-R₁), isOpen_Iio⟩ u u' 1) :
    HasWeakLineDerivOn volume ⟨Ioi R₁, isOpen_Ioi⟩ (fun x ↦ u (-x)) (fun x ↦ -u' (-x)) 1 := by
  refine (hasWeakLineDerivOn_iff ((locallyIntegrable_comp_neg hu_loc).locallyIntegrableOn _)
    ((locallyIntegrable_comp_neg hu'_loc).neg.locallyIntegrableOn _)).mpr
      fun φ hφ hsupp htsupp ↦ ?_
  let ψ : ℝ → ℝ := fun x ↦ φ (-x)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp contDiff_neg
  have hψ_supp : HasCompactSupport ψ := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
  have hψ_tsupp : tsupport ψ ⊆ Iio (-R₁) := by
    intro x hx
    have hpre : tsupport ψ = (Homeomorph.neg ℝ) ⁻¹' tsupport φ :=
      ((Homeomorph.neg ℝ).preimage_closure (Function.support φ)).symm
    rw [hpre, mem_preimage] at hx
    exact lt_neg.mp (htsupp hx)
  have hweak :=
    (hasWeakLineDerivOn_iff (hu_loc.locallyIntegrableOn _) (hu'_loc.locallyIntegrableOn _)).mp h
      ψ hψ_cd hψ_supp hψ_tsupp
  have hderiv : ∀ x : ℝ, lineDeriv ℝ ψ x 1 = -lineDeriv ℝ φ (-x) 1 := by
    intro x
    have hdφ : DifferentiableAt ℝ φ (-x) := (hφ.differentiable (by decide)).differentiableAt
    have hdψ : DifferentiableAt ℝ ψ x := (hψ_cd.differentiable (by decide)).differentiableAt
    rw [hdψ.lineDeriv_eq_fderiv, hdφ.lineDeriv_eq_fderiv]
    change (fderiv ℝ (φ ∘ Neg.neg) x) 1 = -(fderiv ℝ φ (-x)) 1
    have hneg : fderiv ℝ Neg.neg x = -ContinuousLinearMap.id ℝ ℝ := by
      change fderiv ℝ (-id) x = _; simpa using (hasFDerivAt_id x).neg.fderiv
    rw [fderiv_comp x hdφ differentiableAt_id.neg, hneg,
      ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  have mp_neg : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have emb_neg : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have h1 : ∫ x, lineDeriv ℝ φ x 1 • u (-x) = ∫ x, lineDeriv ℝ φ (-x) 1 • u x := by
    simpa only [neg_neg] using mp_neg.integral_comp emb_neg (fun x ↦ lineDeriv ℝ φ (-x) 1 • u x)
  have h2 : ∫ x, φ x • (-u' (-x)) = -(∫ x, ψ x • u' x) := by
    have hneg : ∫ x, φ x • (-u' (-x)) = -(∫ x, φ x • u' (-x)) := by simp [integral_neg]
    have hcomp : ∫ x, φ x • u' (-x) = ∫ x, ψ x • u' x := by
      simpa only [ψ, neg_neg] using mp_neg.integral_comp emb_neg (fun x ↦ φ (-x) • u' x)
    rw [hneg, hcomp]
  have h3 : ∫ x, lineDeriv ℝ ψ x 1 • u x = -(∫ x, lineDeriv ℝ φ (-x) 1 • u x) := by
    have hfun : (fun x ↦ lineDeriv ℝ ψ x 1 • u x) = fun x ↦ -(lineDeriv ℝ φ (-x) 1 • u x) := by
      ext x; rw [hderiv x, neg_smul]
    rw [hfun, integral_neg]
  calc ∫ x, lineDeriv ℝ φ x 1 • u (-x)
      = ∫ x, lineDeriv ℝ φ (-x) 1 • u x := h1
    _ = -(∫ x, lineDeriv ℝ ψ x 1 • u x) := by rw [h3, neg_neg]
    _ = -(-∫ x, ψ x • u' x) := by rw [hweak]
    _ = -∫ x, φ x • (-u' (-x)) := by rw [h2]

private lemma right_tail_exp_decay {R₁ α M₀ : ℝ} (hα : 0 < α)
    {f g V₀f V₁f : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hf_le1 : ∀ x : ℝ, f x ≤ 1)
    (hf_tendsto : Tendsto f atTop (𝓝 0))
    (hf_sq : IntegrableOn (fun x ↦ f x ^ 2) (Ioi R₁) volume)
    (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) (Ioi R₁) volume)
    (hV₀_meas : AEStronglyMeasurable V₀f volume)
    (hV₀_ae : ∀ᵐ x ∂volume, α ≤ V₀f x ∧ V₀f x ≤ M₀)
    (hV₁_int : Integrable V₁f volume)
    (hf_weak : HasWeakLineDerivOn volume ⟨Ioi R₁, isOpen_Ioi⟩ f g 1)
    (hg_weak : HasWeakLineDerivOn volume ⟨Ioi R₁, isOpen_Ioi⟩ g
      (fun x ↦ (V₀f x + V₁f x) * f x) 1) :
    IntegrableOn f (Ioi R₁) volume ∧ IntegrableOn g (Ioi R₁) volume := by
  set sα : ℝ := Real.sqrt α
  have hsα_pos : 0 < sα := Real.sqrt_pos.mpr hα
  have hsα_sq : sα ^ 2 = α := Real.sq_sqrt hα.le
  set W : ℝ → ℝ := fun x ↦ (V₀f x + V₁f x) * f x
  have hV₀_bd : ∀ᵐ x ∂volume, ‖V₀f x‖ ≤ max |α| |M₀| := by
    filter_upwards [hV₀_ae] with x hx
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hx.2.trans ((le_abs_self M₀).trans (le_max_right _ _))⟩
    linarith [neg_le_neg (le_max_left |α| |M₀|), neg_abs_le α, hx.1]
  have hf_bd : ∀ x : ℝ, ‖f x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hf_pos x)]; exact hf_le1 x
  have hW_Icc : ∀ a b : ℝ, IntegrableOn W (Icc a b) volume := fun a b ↦
    (((Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hV₀_meas
      (ae_restrict_of_ae hV₀_bd)).add hV₁_int.integrableOn).bdd_mul
      hf_cont.aestronglyMeasurable.restrict (Eventually.of_forall hf_bd)).congr
      (Eventually.of_forall fun t ↦ mul_comm (f t) _)
  have hab_ids : ∀ {a b : ℝ}, R₁ < a → a ≤ b →
      (f b ^ 2 - f a ^ 2 = 2 * ∫ t in a..b, f t * g t) ∧
      (f b * g b - f a * g a = ∫ t in a..b, (g t ^ 2 + W t * f t)) := by
    intro a b ha hab
    have hsub : Ioo a b ⊆ Ioi R₁ := fun x hx ↦ ha.trans hx.1
    have hfw := hf_weak.mono (Ω' := ⟨Ioo a b, isOpen_Ioo⟩) hsub
    have hgw := hg_weak.mono (Ω' := ⟨Ioo a b, isOpen_Ioo⟩) hsub
    have hfac := hfw.absolutelyContinuousOnInterval
      (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hf_cont.continuousOn EventuallyEq.rfl hab
    have hgac := hgw.absolutelyContinuousOnInterval
      ((hW_Icc a b).mono_set Ioo_subset_Icc_self) hg_cont.continuousOn EventuallyEq.rfl hab
    have hfder := hfw.ae_hasDerivAt hf_cont.continuousOn EventuallyEq.rfl hab
    have hgder := hgw.ae_hasDerivAt hg_cont.continuousOn EventuallyEq.rfl hab
    refine ⟨?_, ?_⟩
    · have hibp := hfac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hfac hfder hfder
      have hcomm : ∫ t in a..b, g t * f t = ∫ t in a..b, f t * g t :=
        intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      linarith [sq (f b), sq (f a)]
    · have hibp := hfac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hgac hfder hgder
      have hi1 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
        (hg_cont.pow 2).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun t ↦ W t * f t) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (((hW_Icc a b).mono_set Ioc_subset_Icc_self).bdd_mul
            hf_cont.aestronglyMeasurable.restrict (Eventually.of_forall hf_bd) |>.congr
            (Eventually.of_forall fun t ↦ mul_comm (f t) (W t)))
      have hsum : ∫ t in a..b, (g t ^ 2 + W t * f t) =
          (∫ t in a..b, g t * g t) + ∫ t in a..b, f t * W t := by
        rw [intervalIntegral.integral_add hi1 hi2]
        congr 1
        · exact intervalIntegral.integral_congr fun t _ ↦ sq (g t)
        · exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      linarith
  have hfg_int : IntegrableOn (fun t ↦ f t * g t) (Ioi R₁) volume := by
    refine ((hf_sq.add hg_sq).div_const 2).mono' (hf_cont.mul hg_cont).aestronglyMeasurable.restrict
      (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f t| - |g t|), sq_abs (f t), sq_abs (g t)]
  have hWf_int : IntegrableOn (fun t ↦ W t * f t) (Ioi R₁) volume := by
    have h1 : IntegrableOn (fun t ↦ V₀f t * f t ^ 2) (Ioi R₁) volume :=
      hf_sq.bdd_mul hV₀_meas.restrict (ae_restrict_of_ae hV₀_bd)
    have h2 : IntegrableOn (fun t ↦ V₁f t * f t ^ 2) (Ioi R₁) volume :=
      ((hV₁_int.integrableOn.bdd_mul hf_cont.aestronglyMeasurable.restrict
        (Eventually.of_forall hf_bd)).bdd_mul hf_cont.aestronglyMeasurable.restrict
        (Eventually.of_forall hf_bd)).congr
        (Eventually.of_forall fun t ↦ by dsimp only; ring)
    exact (h1.add h2).congr (Eventually.of_forall fun t ↦ by
      simp only [Pi.add_apply, W]; ring)
  have hquad_int : IntegrableOn (fun t ↦ g t ^ 2 + W t * f t) (Ioi R₁) volume :=
    hg_sq.add hWf_int
  have hen_int : IntegrableOn (fun t ↦ g t ^ 2 + α * f t ^ 2) (Ioi R₁) volume :=
    hg_sq.add (hf_sq.const_mul α)
  set B : ℝ := (∫ x in Ioi R₁, g x ^ 2) + 2
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∫ x in Ioi R₁, g x ^ 2 :=
      setIntegral_nonneg (s := Ioi R₁) (μ := volume) measurableSet_Ioi fun _ _ ↦ sq_nonneg _
    linarith
  have hR_ex : ∀ k : ℕ, ∃ r : ℝ, max (R₁ + 1) (k : ℝ) < r ∧ g r ^ 2 < 1 := by
    intro k
    set M : ℝ := max (R₁ + 1) (k : ℝ)
    by_contra hno
    push Not at hno
    have hsub : Ioc M (M + B) ⊆ Ioi R₁ := fun x hx ↦
      (lt_of_lt_of_le (by linarith) (le_max_left (R₁ + 1) (k : ℝ))).trans hx.1
    have h1 : B = ∫ _ in Ioc M (M + B), (1 : ℝ) := by simp [max_eq_left hB_pos.le]
    have h2 : ∫ _ in Ioc M (M + B), (1 : ℝ) ≤ ∫ x in Ioc M (M + B), g x ^ 2 :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hg_sq.mono_set hsub)
        measurableSet_Ioc fun x hx ↦ hno x hx.1
    have h3 : ∫ x in Ioc M (M + B), g x ^ 2 ≤ ∫ x in Ioi R₁, g x ^ 2 :=
      setIntegral_mono_set hg_sq (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    linarith
  choose R hR_gt hR_g using hR_ex
  have hR_tendsto : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_max_right _ _).trans (hR_gt k).le) tendsto_natCast_atTop_atTop
  have hfR_lim : Tendsto (fun k ↦ f (R k)) atTop (𝓝 0) := hf_tendsto.comp hR_tendsto
  have hfR2_lim : Tendsto (fun k ↦ f (R k) ^ 2) atTop (𝓝 0) := by simpa using hfR_lim.pow 2
  have hfgR_lim : Tendsto (fun k ↦ f (R k) * g (R k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa [Real.norm_eq_abs] using hfR_lim.abs)
    rw [Real.norm_eq_abs, abs_mul]
    have hg1 : |g (R k)| ≤ 1 := by
      have hsq : |g (R k)| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith [hR_g k]
      nlinarith [abs_nonneg (g (R k))]
    exact mul_le_of_le_one_right (abs_nonneg _) hg1
  have hagmon_x : ∀ {x : ℝ}, R₁ < x → f x ^ 2 = -2 * ∫ t in Ioi x, f t * g t := fun {x} hx ↦ by
    have hlim1 : Tendsto (fun k ↦ f (R k) ^ 2 - f x ^ 2) atTop (𝓝 (0 - f x ^ 2)) :=
      hfR2_lim.sub tendsto_const_nhds
    have hlim2 : Tendsto (fun k ↦ 2 * ∫ t in x..(R k), f t * g t) atTop
        (𝓝 (2 * ∫ t in Ioi x, f t * g t)) :=
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi x
        (hfg_int.mono_set (Ioi_subset_Ioi hx.le)) hR_tendsto).const_mul 2
    have hev : ∀ᶠ k in atTop, f (R k) ^ 2 - f x ^ 2 = 2 * ∫ t in x..(R k), f t * g t := by
      filter_upwards [hR_tendsto.eventually_ge_atTop x] with k hk; exact (hab_ids hx hk).1
    linarith [tendsto_nhds_unique (hlim1.congr' hev) hlim2]
  have hvirial_x : ∀ {x : ℝ}, R₁ < x → -f x * g x = ∫ t in Ioi x, (g t ^ 2 + W t * f t) :=
    fun {x} hx ↦ by
      have hlim1 : Tendsto (fun k ↦ f (R k) * g (R k) - f x * g x) atTop (𝓝 (0 - f x * g x)) :=
        hfgR_lim.sub tendsto_const_nhds
      have hlim2 : Tendsto (fun k ↦ ∫ t in x..(R k), (g t ^ 2 + W t * f t)) atTop
          (𝓝 (∫ t in Ioi x, (g t ^ 2 + W t * f t))) :=
        MeasureTheory.intervalIntegral_tendsto_integral_Ioi x
          (hquad_int.mono_set (Ioi_subset_Ioi hx.le)) hR_tendsto
      have hev : ∀ᶠ k in atTop,
          f (R k) * g (R k) - f x * g x = ∫ t in x..(R k), (g t ^ 2 + W t * f t) := by
        filter_upwards [hR_tendsto.eventually_ge_atTop x] with k hk; exact (hab_ids hx hk).2
      linarith [tendsto_nhds_unique (hlim1.congr' hev) hlim2]
  set R₀ : ℝ := max (R₁ + 1) 1
  have hR₁_lt_R₀ : R₁ < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi R₀ hV₁_int.norm.integrableOn tendsto_id)
    (sα / 2) (half_pos hsα_pos)
  set R₂ : ℝ := max R₀ N
  have hR₀_le_R₂ : R₀ ≤ R₂ := le_max_left _ _
  have hR₁_lt_R₂ : R₁ < R₂ := hR₁_lt_R₀.trans_le hR₀_le_R₂
  have hV₁_R₂ : ∫ s in Ioi R₂, ‖V₁f s‖ ≤ sα / 2 := by
    have hdist := hN R₂ (le_max_right _ _)
    simp only [id, Real.dist_eq, abs_lt] at hdist
    have hsplit : ∫ s in Ioi R₀, ‖V₁f s‖ =
        (∫ s in R₀..R₂, ‖V₁f s‖) + ∫ s in Ioi R₂, ‖V₁f s‖ := by
      rw [← Ioc_union_Ioi_eq_Ioi hR₀_le_R₂,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          hV₁_int.norm.integrableOn hV₁_int.norm.integrableOn,
        intervalIntegral.integral_of_le hR₀_le_R₂]
    linarith
  let E : ℝ → ℝ := fun x ↦ ∫ t in Ioi x, (g t ^ 2 + α * f t ^ 2)
  have hE_nonneg : ∀ {x : ℝ}, R₁ ≤ x → 0 ≤ E x := fun _ ↦
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  have hE_sub : ∀ {x : ℝ}, R₁ ≤ x → E x = E R₁ - ∫ t in R₁..x, (g t ^ 2 + α * f t ^ 2) := by
    intro x hx
    have hsplit : E R₁ = (∫ t in R₁..x, (g t ^ 2 + α * f t ^ 2)) + E x := by
      dsimp only [E]
      rw [← Ioc_union_Ioi_eq_Ioi hx,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hen_int.mono_set Ioc_subset_Ioi_self) (hen_int.mono_set (Ioi_subset_Ioi hx)),
        intervalIntegral.integral_of_le hx]
    linarith
  have hE_anti : ∀ {x y : ℝ}, R₁ ≤ x → x ≤ y → E y ≤ E x := fun hx hxy ↦
    setIntegral_mono_set (hen_int.mono_set (Ioi_subset_Ioi hx))
      (Eventually.of_forall fun _ ↦ by positivity) (Ioi_subset_Ioi hxy).eventuallySubset
  have hE_cont : ContinuousOn E (Ici R₂) :=
    (continuous_const.sub (intervalIntegral.continuous_primitive
      (fun a b ↦ ((hg_cont.pow 2).add (continuous_const.mul (hf_cont.pow 2))).intervalIntegrable
        a b) R₁)).continuousOn.congr fun x hx ↦ hE_sub (hR₁_lt_R₂.le.trans hx)
  have hE_deriv : ∀ {x : ℝ}, R₂ < x → HasDerivAt E (-(g x ^ 2 + α * f x ^ 2)) x := by
    intro x hx
    have hcont_en : Continuous (fun t ↦ g t ^ 2 + α * f t ^ 2) :=
      (hg_cont.pow 2).add (continuous_const.mul (hf_cont.pow 2))
    refine ((intervalIntegral.integral_hasDerivAt_right (hcont_en.intervalIntegrable R₁ x)
      (hcont_en.stronglyMeasurableAtFilter _ _) hcont_en.continuousAt).const_sub (E R₁)
      ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds (hR₁_lt_R₂.trans hx))
        fun y hy ↦ hE_sub (le_of_lt hy))
  have hf_sq_le_E : ∀ {x t : ℝ}, R₂ ≤ x → x ≤ t → f t ^ 2 ≤ sα⁻¹ * E x := by
    intro x t hx hxt
    have ht_gt : R₁ < t := hR₁_lt_R₂.trans_le (hx.trans hxt)
    have hint_le : 2 * sα * ∫ s in Ioi t, |f s * g s| ≤ E t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae ((hfg_int.mono_set (Ioi_subset_Ioi ht_gt.le)).norm.const_mul
        (2 * sα)) (hen_int.mono_set (Ioi_subset_Ioi ht_gt.le)) (Eventually.of_forall fun s ↦ ?_)
      simp only [abs_mul, abs_of_pos (hf_pos s)]
      nlinarith [sq_nonneg (sα * f s - |g s|), sq_abs (g s)]
    have habs_int : -∫ s in Ioi t, f s * g s ≤ ∫ s in Ioi t, |f s * g s| := by
      have h1 : -∫ s in Ioi t, f s * g s ≤ ‖∫ s in Ioi t, f s * g s‖ := by
        rw [Real.norm_eq_abs]; exact neg_le_abs _
      refine h1.trans ((MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_)
      simp only [Real.norm_eq_abs]
    have hmul : sα * f t ^ 2 ≤ E t := by rw [hagmon_x ht_gt]; nlinarith [hsα_pos]
    calc f t ^ 2 = sα⁻¹ * (sα * f t ^ 2) := (inv_mul_cancel_left₀ hsα_pos.ne' _).symm
      _ ≤ sα⁻¹ * E x := mul_le_mul_of_nonneg_left
          (hmul.trans (hE_anti (hR₁_lt_R₂.le.trans hx) hxt)) (inv_nonneg.mpr hsα_pos.le)
  have hE_ode : ∀ {x : ℝ}, R₂ < x → sα * E x ≤ g x ^ 2 + α * f x ^ 2 := by
    intro x hx
    have hx_gt : R₁ < x := hR₁_lt_R₂.trans hx
    have hlo : E x - (sα⁻¹ * E x) * ∫ s in Ioi x, ‖V₁f s‖ ≤
        ∫ s in Ioi x, (g s ^ 2 + W s * f s) := by
      have hsub_int : E x - (sα⁻¹ * E x) * ∫ s in Ioi x, ‖V₁f s‖ =
          ∫ s in Ioi x, ((g s ^ 2 + α * f s ^ 2) - (sα⁻¹ * E x) * ‖V₁f s‖) := by
        dsimp only [E]
        rw [integral_sub (hen_int.mono_set (Ioi_subset_Ioi hx_gt.le))
          (hV₁_int.norm.integrableOn.const_mul (sα⁻¹ * E x)), integral_const_mul]
      rw [hsub_int]
      refine integral_mono_ae
        ((hen_int.mono_set (Ioi_subset_Ioi hx_gt.le)).sub
          (hV₁_int.norm.integrableOn.const_mul (sα⁻¹ * E x)))
        (hquad_int.mono_set (Ioi_subset_Ioi hx_gt.le))
        ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
      filter_upwards [hV₀_ae] with s hs hs_mem
      have hV₀_le : α * f s ^ 2 ≤ V₀f s * f s ^ 2 := mul_le_mul_of_nonneg_right hs.1 (sq_nonneg _)
      have hV₁_le : -((sα⁻¹ * E x) * ‖V₁f s‖) ≤ V₁f s * f s ^ 2 := by
        rw [Real.norm_eq_abs]
        have h1 : f s ^ 2 ≤ sα⁻¹ * E x := hf_sq_le_E hx.le hs_mem.le
        have h2 : -|V₁f s| ≤ V₁f s := neg_abs_le _
        nlinarith [abs_nonneg (V₁f s)]
      have hW_eq : g s ^ 2 + W s * f s = g s ^ 2 + V₀f s * f s ^ 2 + V₁f s * f s ^ 2 := by
        dsimp only [W]; ring
      linarith
    have hprod : (sα⁻¹ * E x) * ∫ s in Ioi x, ‖V₁f s‖ ≤ (1 / 2) * E x := by
      have h1 : (sα⁻¹ * E x) * ∫ s in Ioi x, ‖V₁f s‖ ≤ (sα⁻¹ * E x) * (sα / 2) :=
        mul_le_mul_of_nonneg_left
          ((setIntegral_mono_set hV₁_int.norm.integrableOn
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Ioi_subset_Ioi hx.le).eventuallySubset).trans hV₁_R₂)
          (mul_nonneg (inv_nonneg.mpr hsα_pos.le) (hE_nonneg (hR₁_lt_R₂.le.trans hx.le)))
      have hcancel : (sα⁻¹ * E x) * (sα / 2) = (1 / 2) * E x := by field_simp [hsα_pos.ne']
      linarith
    have hhalf : (1 / 2) * E x ≤ -f x * g x := by rw [hvirial_x hx_gt]; linarith
    have hamgm : 2 * sα * (-f x * g x) ≤ g x ^ 2 + α * f x ^ 2 := by
      nlinarith [sq_nonneg (sα * f x + g x)]
    nlinarith
  let F : ℝ → ℝ := fun x ↦ Real.exp (sα * x) * E x
  have hF_deriv : ∀ x ∈ Ioi R₂,
      HasDerivAt F (Real.exp (sα * x) * (sα * E x - (g x ^ 2 + α * f x ^ 2))) x := fun x hx ↦ by
    have hexp : HasDerivAt (fun t ↦ Real.exp (sα * t)) (Real.exp (sα * x) * sα) x := by
      simpa using ((hasDerivAt_id x).const_mul sα).exp
    convert hexp.mul (hE_deriv hx) using 1; ring
  have hF_anti : AntitoneOn F (Ici R₂) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R₂)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact (hF_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hF_deriv x hx).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hE_ode hx)))
  set CE : ℝ := Real.exp (sα * R₂) * E R₂
  have hCE_nn : 0 ≤ CE := mul_nonneg (Real.exp_nonneg _) (hE_nonneg hR₁_lt_R₂.le)
  have hE_decay : ∀ x : ℝ, R₂ ≤ x → E x ≤ CE * Real.exp (-sα * x) := fun x hx ↦ by
    have hle : Real.exp (sα * x) * E x ≤ CE := hF_anti self_mem_Ici hx hx
    calc E x = Real.exp (-sα * x) * (Real.exp (sα * x) * E x) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-sα * x) * CE := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ = CE * Real.exp (-sα * x) := mul_comm _ _
  have hf_Ioi : IntegrableOn f (Ioi R₁) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hR₁_lt_R₂.le]
    refine (hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ?_
    set Cf : ℝ := Real.sqrt (sα⁻¹ * CE)
    refine ((integrableOn_exp_mul_Ioi (a := -(sα / 2)) (by linarith) R₂).const_mul Cf).mono'
      hf_cont.aestronglyMeasurable.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x hx ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_pos (hf_pos x)]
    have hsq1 : f x ^ 2 ≤ sα⁻¹ * CE * Real.exp (-sα * x) := by
      have hmul := mul_le_mul_of_nonneg_left (hE_decay x hx.le) (inv_nonneg.mpr hsα_pos.le)
      linarith [hf_sq_le_E hx.le le_rfl, show sα⁻¹ * (CE * Real.exp (-sα * x)) =
        sα⁻¹ * CE * Real.exp (-sα * x) by ring]
    have hsq2 : f x ≤ Real.sqrt (sα⁻¹ * CE * Real.exp (-sα * x)) := by
      rw [← Real.sqrt_sq (hf_pos x).le]; exact Real.sqrt_le_sqrt hsq1
    have hsqrt_mul : Real.sqrt (sα⁻¹ * CE * Real.exp (-sα * x)) =
        Cf * Real.exp (-(sα / 2) * x) := by
      rw [Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hsα_pos.le) hCE_nn), ← Real.exp_half]
      congr 2; ring
    linarith
  have hg_Ioi : IntegrableOn g (Ioi R₁) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hR₁_lt_R₂.le]
    refine (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ?_
    have hunion : Ioi R₂ = ⋃ n : ℕ, Ioc (R₂ + (n : ℝ)) (R₂ + ((n + 1 : ℕ) : ℝ)) := by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc, Nat.cast_add, Nat.cast_one]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn1, _⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
      classical
      have hex : ∃ n : ℕ, x - R₂ ≤ (n : ℝ) := exists_nat_ge (x - R₂)
      set n := Nat.find hex
      have hn_le : x - R₂ ≤ (n : ℝ) := Nat.find_spec hex
      have hn_pos : 0 < n := by
        by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
        have : x - R₂ ≤ (0 : ℝ) := by simpa [h0] using hn_le
        linarith
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hk_lt : (k : ℝ) < x - R₂ := not_le.mp (Nat.find_min hex (by omega))
      rw [hk_eq, Nat.cast_succ] at hn_le
      exact ⟨k, by linarith, by linarith⟩
    rw [hunion]
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun _ ↦ hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    set Cg : ℝ := Real.sqrt (CE * Real.exp (-sα * R₂))
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_nonneg (-(sα / 2)))
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left Cg)
    set aₙ : ℝ := R₂ + (n : ℝ)
    set bₙ : ℝ := R₂ + ((n + 1 : ℕ) : ℝ)
    have hlen : bₙ - aₙ = 1 := by dsimp only [aₙ, bₙ]; push_cast; ring
    set cₙ : ℝ := ∫ x in Ioc aₙ bₙ, |g x|
    have hcs : cₙ ^ 2 ≤ ∫ x in Ioc aₙ bₙ, g x ^ 2 := by
      have hi_abs : IntegrableOn (fun x ↦ |g x|) (Ioc aₙ bₙ) volume :=
        hg_cont.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hi_sq : IntegrableOn (fun x ↦ g x ^ 2) (Ioc aₙ bₙ) volume :=
        (hg_cont.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hquad_nn : 0 ≤ ∫ x in Ioc aₙ bₙ, (|g x| - cₙ) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      have h1 : ∀ x, (|g x| - cₙ) ^ 2 = (g x ^ 2 - 2 * cₙ * |g x|) + cₙ ^ 2 := fun x ↦ by
        rw [sub_sq, sq_abs]; ring
      simp_rw [h1] at hquad_nn
      have hadd : (∫ x in Ioc aₙ bₙ, g x ^ 2 - 2 * cₙ * |g x| + cₙ ^ 2) =
          (∫ x in Ioc aₙ bₙ, g x ^ 2 - 2 * cₙ * |g x|) + ∫ _ in Ioc aₙ bₙ, cₙ ^ 2 :=
        integral_add (hi_sq.sub (hi_abs.const_mul (2 * cₙ))) (integrableOn_const (by simp))
      have hsub : (∫ x in Ioc aₙ bₙ, g x ^ 2 - 2 * cₙ * |g x|) =
          (∫ x in Ioc aₙ bₙ, g x ^ 2) - 2 * cₙ * ∫ x in Ioc aₙ bₙ, |g x| := by
        rw [integral_sub hi_sq (hi_abs.const_mul (2 * cₙ)), integral_const_mul]
      rw [hadd, hsub, integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_real_Ioc_of_le (by linarith : aₙ ≤ bₙ), hlen, smul_eq_mul, one_mul] at hquad_nn
      dsimp only [cₙ] at hquad_nn ⊢; linarith
    have haₙ_ge : R₁ ≤ aₙ := by dsimp only [aₙ]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq_le_E : ∫ x in Ioc aₙ bₙ, g x ^ 2 ≤ E aₙ :=
      (setIntegral_mono_on ((hg_cont.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hen_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi haₙ_ge))) measurableSet_Ioc
        fun x _ ↦ by
          change g x ^ 2 ≤ g x ^ 2 + α * f x ^ 2
          linarith [mul_nonneg hα.le (sq_nonneg (f x))]).trans
        (setIntegral_mono_set (hen_int.mono_set (Ioi_subset_Ioi haₙ_ge))
          (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun x (hx : x ∈ Ioc aₙ bₙ) ↦ hx.1))
    have hE_aₙ : E aₙ ≤ (CE * Real.exp (-sα * R₂)) * Real.exp (-sα * n) := by
      refine (hE_decay aₙ (by dsimp only [aₙ]; linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
      have hexp : Real.exp (-sα * (R₂ + (n : ℝ))) =
          Real.exp (-sα * R₂) * Real.exp (-sα * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      dsimp only [aₙ, CE]; rw [hexp]; ring
    have hcₙ_nn : 0 ≤ cₙ := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
    have hsqrt_le : cₙ ≤ Cg * (Real.exp (-(sα / 2))) ^ n := by
      rw [← Real.sqrt_sq hcₙ_nn]
      refine (Real.sqrt_le_sqrt (hcs.trans (hsq_le_E.trans hE_aₙ))).trans_eq ?_
      rw [Real.sqrt_mul (mul_nonneg hCE_nn (Real.exp_nonneg _)),
        ← Real.exp_half, ← Real.exp_nat_mul]
      congr 2; ring
    simpa only [cₙ, Real.norm_eq_abs] using hsqrt_le
  exact ⟨hf_Ioi, hg_Ioi⟩

/-- Theorem `\ref{fms2}`: for $V = V_0 + V_1$ with bounded positive $V_0 \in L^\infty(\mathbb{R})$
and $V_1 \in L^1(\mathbb{R})$, any first-step minimizer $u_a \in K_a$ satisfies $u_a(x) > 0$
for all $x \in \mathbb{R}$, $u_a \in W^{2,1}(J)$ on $J = \{x \in \mathbb{R} \mid u_a(x) < 1\}$,
and $u_a''(x) = (V_0(x) + V_1(x)) u_a(x)$ for a.e. $x \in J$. -/
theorem pos_and_memW21_of_isFirstStepMin {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) (V₁ : Lp ℝ 1 (volume : Measure ℝ)) {a : ℝ} {u_a : H1R}
    (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a,
      energy u_a (ofLp ⊤ V₀ + ofLp 1 V₁) ≤ energy u (ofLp ⊤ V₀ + ofLp 1 V₁)) :
    (∀ x : ℝ, 0 < TauCeti.W1p.realLineEval u_a x) ∧
      let ΩJ : TopologicalSpace.Opens ℝ :=
        ⟨{x : ℝ | TauCeti.W1p.realLineEval u_a x < 1},
          isOpen_lt (TauCeti.W1p.continuous_realLineEval u_a) continuous_const⟩
      ∃ w : TauCeti.Wkp (volume : Measure ℝ) ΩJ 1 2,
        TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (ΩJ : Set ℝ)] TauCeti.W1p.realLineEval u_a ∧
        (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (ΩJ : Set ℝ)]
          fun x ↦ ((V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) * TauCeti.W1p.realLineEval u_a x := by
  have hpos : ∀ x : ℝ, 0 < realLineEval u_a x := pos_of_isFirstStepMin V₀ V₁ hu_mem hu_min
  refine ⟨hpos, ?_⟩
  dsimp only
  let ΩJ : TopologicalSpace.Opens ℝ :=
    ⟨{x : ℝ | realLineEval u_a x < 1}, isOpen_lt (continuous_realLineEval u_a) continuous_const⟩
  have hΩJ_eq : (ΩJ : Set ℝ) = {x : ℝ | |realLineEval u_a x| < 1} := by
    ext x; simp only [ΩJ, Opens.coe_mk, mem_ofPred_eq, abs_of_pos (hpos x)]
  let W : ℝ → ℝ := fun x ↦ ((V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) * realLineEval u_a x
  have hd₁ : HasWeakLineDerivOn volume ΩJ (realLineEval u_a) (h1DerivL u_a : ℝ → ℝ) 1 :=
    ((hasWeakLineDerivOn_h1ValueL u_a).mono (le_top : ΩJ ≤ ⊤)).congr_ae
      ((h1ValueL_ae_eq_realLineEval u_a).filter_mono (ae_mono Measure.restrict_le_self))
  have hd₂ : HasWeakLineDerivOn volume ΩJ (h1DerivL u_a : ℝ → ℝ) W 1 := by
    have hraw := hasWeakLineDerivOn_h1DerivL_of_isMin V₀ V₁ hu_mem hu_min
    have hΩeq :
        (⟨{x : ℝ | |realLineEval u_a x| < 1},
          isOpen_lt (continuous_realLineEval u_a).abs continuous_const⟩ : Opens ℝ) = ΩJ :=
      Opens.ext hΩJ_eq.symm
    rwa [hΩeq] at hraw
  have hu_le1 : ∀ x : ℝ, realLineEval u_a x ≤ 1 := fun x ↦ by
    have h := (abs_realLineEval_le_realLineSupNorm u_a x).trans_eq
      (mem_constraintSet_iff.mp hu_mem).2
    rwa [abs_of_pos (hpos x)] at h
  have hV₁_int : Integrable (V₁ : ℝ → ℝ) volume := memLp_one_iff_integrable.mp (Lp.memLp V₁)
  have hV_loc : LocallyIntegrable (fun x ↦ (V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) volume :=
    ((Lp.memLp V₀).locallyIntegrable le_top).add hV₁_int.locallyIntegrable
  have hW_loc : LocallyIntegrable W volume :=
    locallyIntegrable_mul_continuous hV_loc (continuous_realLineEval u_a)
  have hg_loc : LocallyIntegrable (h1DerivL u_a : ℝ → ℝ) volume :=
    (Lp.memLp (h1DerivL u_a)).locallyIntegrable (by norm_num)
  have hcocomp := tendsto_realLineEval_cocompact u_a
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    (hasBasis_cocompact.tendsto_iff (nhds_basis_Ioo_pos (0 : ℝ))).mp hcocomp (1 / 2) (by norm_num)
  obtain ⟨aK, haK⟩ := hK_comp.bddBelow
  obtain ⟨bK, hbK⟩ := hK_comp.bddAbove
  let R₁ : ℝ := max (max |aK| |bK|) 1 + 1
  have hR₁_gt1 : 1 < R₁ := by
    have : 1 ≤ max (max |aK| |bK|) 1 := le_max_right _ _; dsimp only [R₁]; linarith
  have hIoi_sub : Ioi R₁ ⊆ (ΩJ : Set ℝ) := fun x hx ↦ by
    have hnotK : x ∉ K := fun hxK ↦ by
      have hb1 : bK ≤ max |aK| |bK| := (le_abs_self bK).trans (le_max_right _ _)
      have hb2 : max |aK| |bK| ≤ R₁ - 1 := by
        dsimp only [R₁]; linarith [le_max_left (max |aK| |bK|) 1]
      linarith [hbK hxK, hx.out]
    have hmem := hK_sub x hnotK; change realLineEval u_a x < 1; linarith [hmem.2]
  have hIio_sub : Iio (-R₁) ⊆ (ΩJ : Set ℝ) := fun x hx ↦ by
    have hnotK : x ∉ K := fun hxK ↦ by
      have ha1 : -(max |aK| |bK|) ≤ aK := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le aK)
      have ha2 : -(R₁ - 1) ≤ -(max |aK| |bK|) := by
        dsimp only [R₁]; linarith [le_max_left (max |aK| |bK|) 1]
      linarith [haK hxK, hx.out]
    have hmem := hK_sub x hnotK; change realLineEval u_a x < 1; linarith [hmem.2]
  have htend_right : Tendsto (realLineEval u_a) atTop (𝓝 0) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨Kε, hKε_c, hKε_s⟩ :=
        (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).mp hcocomp ε hε
      obtain ⟨bε, hbε⟩ := hKε_c.bddAbove
      exact ⟨bε + 1, fun x hx ↦ hKε_s x fun hxK ↦ by linarith [hbε hxK]⟩
  have htend_left : Tendsto (fun x ↦ realLineEval u_a (-x)) atTop (𝓝 0) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨Kε, hKε_c, hKε_s⟩ :=
        (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).mp hcocomp ε hε
      obtain ⟨aε, haε⟩ := hKε_c.bddBelow
      exact ⟨-aε + 1, fun x hx ↦ hKε_s (-x) fun hxK ↦ by linarith [haε hxK]⟩
  have hex_cont_Ioi : ∀ {f g : ℝ → ℝ}, LocallyIntegrable g volume →
      HasWeakLineDerivOn volume ⟨Ioi R₁, isOpen_Ioi⟩ f g 1 →
      ∃ fc : ℝ → ℝ, Continuous fc ∧ f =ᵐ[volume.restrict (Ioi R₁)] fc := by
    intro f g hg hfg
    let prim : ℝ → ℝ := fun t ↦ ∫ s in (R₁ + 1 / 2)..t, g s
    have hprim_cont : Continuous prim := intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_of_locallyIntegrable hg a b) (R₁ + 1 / 2)
    obtain ⟨k₀, hk₀⟩ := (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
      (hg.locallyIntegrableOn _) (t₀ := R₁ + 1 / 2) ⟨by linarith, by linarith⟩).mp
      (hfg.mono (Ω' := ⟨Ioo R₁ (R₁ + 1), isOpen_Ioo⟩) Ioo_subset_Ioi_self)
    refine ⟨fun t ↦ k₀ + prim t, continuous_const.add hprim_cont, ?_⟩
    have hunion : Ioi R₁ = ⋃ n : ℕ, Ioo R₁ (R₁ + ((n + 1 : ℕ) : ℝ)) := by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioo, Nat.cast_add, Nat.cast_one]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx1, _⟩ ↦ hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (x - R₁); exact ⟨n, hx, by linarith⟩
    rw [hunion]; simp only [Filter.EventuallyEq, ae_restrict_iUnion_iff]; intro n
    let bₙ : ℝ := R₁ + ((n + 1 : ℕ) : ℝ)
    have hbₙ_gt : R₁ + 1 ≤ bₙ := by
      dsimp only [bₙ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨kₙ, hkₙ⟩ := (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
      (hg.locallyIntegrableOn _) (t₀ := R₁ + 1 / 2) ⟨by linarith, by linarith⟩).mp
      (hfg.mono (Ω' := ⟨Ioo R₁ bₙ, isOpen_Ioo⟩) Ioo_subset_Ioi_self)
    have hk_eq : kₙ = k₀ := by
      have hae_sub := (hkₙ.filter_mono
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hbₙ_gt) le_rfl))).symm.trans hk₀
      have hne : (ae (volume.restrict (Ioo R₁ (R₁ + 1)))).NeBot := by
        rw [neBot_iff, Ne, ae_eq_bot]
        intro h0
        have hvol := congr_arg (fun μ : Measure ℝ ↦ μ (Ioo R₁ (R₁ + 1))) h0
        rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo] at hvol
        simp at hvol
      obtain ⟨t, ht⟩ := @Filter.Eventually.exists _ _ _ hne hae_sub
      exact add_right_cancel ht
    simpa only [Filter.EventuallyEq, prim, hk_eq] using hkₙ
  obtain ⟨gr, hgr_cont, hgr_ae⟩ :=
    hex_cont_Ioi hW_loc (hd₂.mono (Ω' := ⟨Ioi R₁, isOpen_Ioi⟩) hIoi_sub)
  obtain ⟨gl_neg, hgl_neg_cont, hgl_neg_ae⟩ := hex_cont_Ioi (locallyIntegrable_comp_neg hW_loc).neg
    (hasWeakLineDerivOn_Ioi_comp_neg hg_loc hW_loc
      (hd₂.mono (Ω' := ⟨Iio (-R₁), isOpen_Iio⟩) hIio_sub))
  let gl : ℝ → ℝ := fun x ↦ gl_neg (-x)
  have hgl_cont : Continuous gl := hgl_neg_cont.comp continuous_neg
  have mp_neg : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have emb_neg : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have h_pre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi R₁ = Iio (-R₁) := by ext x; simp [lt_neg]
  have hgl_ae : (h1DerivL u_a : ℝ → ℝ) =ᵐ[volume.restrict (Iio (-R₁))] gl := by
    refine (ae_restrict_iff' measurableSet_Iio).mpr ?_
    filter_upwards [mp_neg.quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioi).mp hgl_neg_ae)] with x hx hxIio
    have h1 := hx (lt_neg.mp hxIio); dsimp only [gl] at h1 ⊢; simpa only [neg_neg] using h1
  have hu_sq_int : Integrable (fun x ↦ realLineEval u_a x ^ 2) volume := by
    simpa only [sq] using integrable_realLineEval_mul u_a u_a
  have hg_sq_int : Integrable (fun x ↦ (h1DerivL u_a : ℝ → ℝ) x ^ 2) volume :=
    ((Lp.memLp (h1DerivL u_a)).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hα : 0 < essInf (V₀ : ℝ → ℝ) volume := isBoundedPositive_iff.mp hV₀
  have hV₀_ae :
      ∀ᵐ x ∂volume, essInf (V₀ : ℝ → ℝ) volume ≤ (V₀ : ℝ → ℝ) x ∧ (V₀ : ℝ → ℝ) x ≤ ‖V₀‖ := by
    filter_upwards [ae_essInf_le_ofLp_top V₀, Lp.ae_norm_le_norm_top V₀] with x hx1 hx2
    rw [Real.norm_eq_abs] at hx2; exact ⟨hx1, (abs_le.mp hx2).2⟩
  have hright_dec := right_tail_exp_decay (R₁ := R₁) (M₀ := ‖V₀‖) hα
    (continuous_realLineEval u_a) hgr_cont hpos hu_le1 htend_right hu_sq_int.integrableOn
    (hg_sq_int.integrableOn.congr (hgr_ae.mono fun _ hx ↦ by dsimp only; rw [hx]))
    (Lp.aestronglyMeasurable V₀) hV₀_ae hV₁_int
    ((hd₁.mono (Ω' := ⟨Ioi R₁, isOpen_Ioi⟩) hIoi_sub).congr_ae_deriv hgr_ae)
    ((hd₂.mono (Ω' := ⟨Ioi R₁, isOpen_Ioi⟩) hIoi_sub).congr_ae hgr_ae)
  have hgl_sq_Ioi : IntegrableOn (fun x ↦ (-gl (-x)) ^ 2) (Ioi R₁) volume := by
    have hcomp : IntegrableOn (fun x ↦ (h1DerivL u_a : ℝ → ℝ) (-x) ^ 2) (Ioi R₁) volume :=
      ((mp_neg.integrable_comp_emb emb_neg).mpr hg_sq_int).integrableOn
    refine hcomp.congr (hgl_neg_ae.mono fun x hx ↦ ?_)
    dsimp only [gl] at hx ⊢
    rw [hx, neg_neg, neg_sq]
  have hleft_dec := right_tail_exp_decay (R₁ := R₁) (M₀ := ‖V₀‖) hα
    ((continuous_realLineEval u_a).comp continuous_neg) (hgl_cont.comp continuous_neg).neg
    (fun x ↦ hpos (-x)) (fun x ↦ hu_le1 (-x)) htend_left
    ((mp_neg.integrable_comp_emb emb_neg).mpr hu_sq_int).integrableOn hgl_sq_Ioi
    ((Lp.aestronglyMeasurable V₀).comp_measurePreserving mp_neg)
    (mp_neg.quasiMeasurePreserving.ae hV₀_ae)
    ((mp_neg.integrable_comp_emb emb_neg).mpr hV₁_int)
    (hasWeakLineDerivOn_Ioi_comp_neg (continuous_realLineEval u_a).locallyIntegrable
      hgl_cont.locallyIntegrable
      ((hd₁.mono (Ω' := ⟨Iio (-R₁), isOpen_Iio⟩) hIio_sub).congr_ae_deriv hgl_ae))
    ((hasWeakLineDerivOn_Ioi_comp_neg hgl_cont.locallyIntegrable hW_loc
      ((hd₂.mono (Ω' := ⟨Iio (-R₁), isOpen_Iio⟩) hIio_sub).congr_ae hgl_ae)).neg.congr_ae_deriv
        (Eventually.of_forall fun x ↦ by
          change -(-(W (-x))) = ((V₀ : ℝ → ℝ) (-x) + (V₁ : ℝ → ℝ) (-x)) * realLineEval u_a (-x)
          rw [neg_neg]))
  have hu_Iio : IntegrableOn (realLineEval u_a) (Iio (-R₁)) volume := by
    have h1 := (mp_neg.integrableOn_comp_preimage emb_neg (s := Ioi R₁)).mpr hleft_dec.1
    rw [h_pre] at h1
    exact h1.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
  have hg_Iio : IntegrableOn (h1DerivL u_a : ℝ → ℝ) (Iio (-R₁)) volume := by
    have h1 : IntegrableOn (fun x ↦ gl (-(-x))) (Iio (-R₁)) volume := by
      have h2 := (mp_neg.integrableOn_comp_preimage emb_neg (s := Ioi R₁)).mpr
        (hleft_dec.2.neg.congr (Eventually.of_forall fun x ↦ neg_neg _))
      rwa [h_pre] at h2
    exact (h1.congr_fun (fun x _ ↦ by simp) measurableSet_Iio).congr hgl_ae.symm
  have huniv_split : (univ : Set ℝ) = Iio (-R₁) ∪ Icc (-R₁) R₁ ∪ Ioi R₁ := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge x (-R₁) with hlt | hge
    · exact Or.inl (Or.inl hlt)
    · rcases le_or_gt x R₁ with hle | hgt
      · exact Or.inl (Or.inr ⟨hge, hle⟩)
      · exact Or.inr hgt
  have hu_int_univ : Integrable (realLineEval u_a) volume := by
    rw [← integrableOn_univ, huniv_split]
    exact (hu_Iio.union (continuous_realLineEval u_a).integrableOn_Icc).union hright_dec.1
  have hg_int_univ : Integrable (h1DerivL u_a : ℝ → ℝ) volume := by
    rw [← integrableOn_univ, huniv_split]
    exact (hg_Iio.union (hg_loc.integrableOn_isCompact isCompact_Icc)).union
      (hright_dec.2.congr hgr_ae.symm)
  have hW_int_univ : Integrable W volume := by
    have h1 : Integrable (fun x ↦ (V₀ : ℝ → ℝ) x * realLineEval u_a x) volume :=
      hu_int_univ.bdd_mul (Lp.aestronglyMeasurable V₀) (Lp.ae_norm_le_norm_top V₀)
    have h2 : Integrable (fun x ↦ realLineEval u_a x * (V₁ : ℝ → ℝ) x) volume :=
      hV₁_int.bdd_mul (continuous_realLineEval u_a).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (hpos x)]; exact hu_le1 x)
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply, W]; ring)
  obtain ⟨w, hw_val, _, hw_grad2⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn_opens ΩJ
      (memLp_one_iff_integrable.mpr hu_int_univ.integrableOn)
      (memLp_one_iff_integrable.mpr hg_int_univ.integrableOn)
      (memLp_one_iff_integrable.mpr hW_int_univ.integrableOn)
      hd₁ hd₂
  exact ⟨w, hw_val, hw_grad2⟩

end Papers.arxiv_2405_00730
