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

public import Papers.arxiv_2405_00730.ContinuityPotentialWell
public import Papers.arxiv_2405_00730.Decomposition
public import Papers.arxiv_2405_00730.Minimizers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Potential-Well Trapped Modes

This module formalizes Theorem `\ref{pw}` and its subsequent Remark from Section 5
(`\label{sec:pm}`) of *Two-step minimization approach to an $L^\infty$-constrained variational
problem with a generalized potential* (`arXiv:2405.00730`), proved under standard Lean axioms:

When $V \in L^\infty(\mathbb{R})$ satisfies $V(x) \ge \alpha > 0$ for a.e.
$x \in (-\infty, b) \cup (c, \infty)$ and $V(x) = -\beta < 0$ for a.e. $x \in (b, c)$ (where
$c - b$ represents the width and $\beta$ the depth of the potential well), the sufficient
condition $\sqrt{\beta}(c - b) \ge \pi$ implies that every first-step minimizer satisfies
`\eqref{claim1}` and there exists $a \in [b, c]$ such that $F(a; V) = m(V)$.

## Main declarations

* `Papers.«arxiv-2405.00730».firstStepMin_Icc_le`:
  inequality `\eqref{claim1}` in Theorem `\ref{pw}`.
* `Papers.«arxiv-2405.00730».exists_potentialWell_trappedMode`: Theorem `\ref{pw}` and its
  subsequent Remark.

## Source correspondence

* Section 5 (`\label{pw}`, `\eqref{sin}`, `\eqref{claim1}`, and the Remark after Theorem
  `\ref{pw}`) of `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

private lemma ae_ne_point (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]
  have heq : {x : ℝ | ¬ x ≠ c} = {c} := by ext x; simp
  rw [heq, measure_singleton]

private lemma potentialWell_split {α β b c : ℝ} (hα : 0 < α)
    {V : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV_out : ∀ᵐ x ∂volume, x ∈ Iio b ∪ Ioi c → α ≤ (V : ℝ → ℝ) x)
    (hV_in : ∀ᵐ x ∂volume, x ∈ Ioo b c → (V : ℝ → ℝ) x = -β) :
    ∃ (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (V₁ : Lp ℝ 1 (volume : Measure ℝ)),
      IsBoundedPositive V₀ ∧
      ofLp ⊤ V = ofLp ⊤ V₀ + ofLp 1 V₁ ∧
      (fun x ↦ (V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) =ᵐ[volume] (V : ℝ → ℝ) ∧
      IsSplitPotential (ofLp ⊤ V) := by
  let v₀ : ℝ → ℝ := fun x ↦ if x ∈ Ioo b c then α else (V : ℝ → ℝ) x
  let v₁ : ℝ → ℝ := (Ioo b c).indicator (fun _ ↦ -(β + α))
  have hv₀_meas : AEStronglyMeasurable v₀ volume :=
    aestronglyMeasurable_const.piecewise measurableSet_Ioo.nullMeasurableSet
      (Lp.aestronglyMeasurable V).restrict
  have hv₀_mem : MemLp v₀ ⊤ volume := by
    refine memLp_top_of_bound hv₀_meas (max α ‖V‖) ?_
    filter_upwards [Lp.ae_norm_le_norm_top V] with x hx
    rw [Real.norm_eq_abs] at hx ⊢
    dsimp only [v₀]
    split_ifs
    · rw [abs_of_pos hα]; exact le_max_left _ _
    · exact hx.trans (le_max_right _ _)
  have hv₁_int : Integrable v₁ volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hv₁_mem : MemLp v₁ 1 volume := memLp_one_iff_integrable.mpr hv₁_int
  let V₀ : Lp ℝ ⊤ (volume : Measure ℝ) := hv₀_mem.toLp v₀
  let V₁ : Lp ℝ 1 (volume : Measure ℝ) := hv₁_mem.toLp v₁
  have hV₀_ae : (V₀ : ℝ → ℝ) =ᵐ[volume] v₀ := hv₀_mem.coeFn_toLp
  have hV₁_ae : (V₁ : ℝ → ℝ) =ᵐ[volume] v₁ := hv₁_mem.coeFn_toLp
  have hV₀_ge : ∀ᵐ x ∂volume, α ≤ (V₀ : ℝ → ℝ) x := by
    filter_upwards [hV₀_ae, hV_out, ae_ne_point b, ae_ne_point c] with x hx hv hxb hxc
    rw [hx]
    dsimp only [v₀]
    by_cases hIoo : x ∈ Ioo b c
    · simp [hIoo]
    · simp only [hIoo, ↓reduceIte]
      refine hv ?_
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hIoo
      rcases hIoo with hle | hge
      · exact Or.inl (lt_of_le_of_ne hle hxb)
      · exact Or.inr (lt_of_le_of_ne hge hxc.symm)
  have hV₀_bdd : IsBoundedUnder (· ≤ ·) (ae (volume : Measure ℝ)) (V₀ : ℝ → ℝ) := by
    refine ⟨‖V₀‖, eventually_map.mpr ?_⟩
    filter_upwards [Lp.ae_norm_le_norm_top V₀] with x hx
    rw [Real.norm_eq_abs] at hx
    exact (abs_le.mp hx).2
  have hV₀_bp : IsBoundedPositive V₀ := by
    rw [isBoundedPositive_iff]
    exact lt_of_lt_of_le hα (le_essInf_of_ae_le α hV₀_ge hV₀_bdd.isCoboundedUnder_ge)
  have hsum_ae : (fun x ↦ (V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) =ᵐ[volume] (V : ℝ → ℝ) := by
    filter_upwards [hV₀_ae, hV₁_ae, hV_in] with x hx0 hx1 hxV
    rw [hx0, hx1]
    dsimp only [v₀, v₁]
    by_cases hIoo : x ∈ Ioo b c
    · simp only [hIoo, ↓reduceIte, indicator_of_mem]
      rw [hxV hIoo]; ring
    · simp [hIoo]
  have hpot_eq : ofLp ⊤ V = ofLp ⊤ V₀ + ofLp 1 V₁ := by
    apply PotentialSpace.ext
    intro u v
    calc (ofLp ⊤ V).val u v
        = ∫ x, (V : ℝ → ℝ) x * realLineEval u x * realLineEval v x := ofLp_apply ⊤ V u v
      _ = ∫ x, ((V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) * realLineEval u x * realLineEval v x := by
          refine integral_congr_ae ?_
          filter_upwards [hsum_ae] with x hx
          rw [← hx]
      _ = (∫ x, (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval v x) +
            ∫ x, (V₁ : ℝ → ℝ) x * realLineEval u x * realLineEval v x := by
          have h1 : (fun x ↦ ((V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) *
              realLineEval u x * realLineEval v x) =
              fun x ↦ (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval v x +
                (V₁ : ℝ → ℝ) x * realLineEval u x * realLineEval v x := by ext x; ring
          rw [h1]
          exact integral_add (integrable_lp_mul_realLineEval V₀ u v)
            (integrable_lp_mul_realLineEval V₁ u v)
      _ = (ofLp ⊤ V₀).val u v + (ofLp 1 V₁).val u v :=
          congrArg₂ (· + ·) (ofLp_apply ⊤ V₀ u v).symm (ofLp_apply 1 V₁ u v).symm
      _ = (ofLp ⊤ V₀ + ofLp 1 V₁).val u v :=
          (PotentialSpace.add_apply (ofLp ⊤ V₀) (ofLp 1 V₁) u v).symm
  have hsplit : IsSplitPotential (ofLp ⊤ V) := by
    rw [isSplitPotential_iff]
    refine ⟨V₀, lpOneToSignedMeasure V₁, hV₀_bp, ?_⟩
    exact hpot_eq.trans (congrArg (ofLp ⊤ V₀ + ·) (ofLp_one_eq_ofSignedMeasure V₁))
  exact ⟨V₀, V₁, hV₀_bp, hpot_eq, hsum_ae, hsplit⟩

private lemma exists_mem_Icc_firstStepMin_le_aux {β b c : ℝ} (hβ : 0 < β) (hbc : b < c)
    {V : Lp ℝ ⊤ (volume : Measure ℝ)}
    {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)} (hV₀ : IsBoundedPositive V₀)
    (V₁ : Lp ℝ 1 (volume : Measure ℝ))
    (hV_in : ∀ᵐ x ∂volume, x ∈ Ioo b c → (V : ℝ → ℝ) x = -β)
    (hpot_eq : ofLp ⊤ V = ofLp ⊤ V₀ + ofLp 1 V₁)
    (hsum_ae : (fun x ↦ (V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) =ᵐ[volume] (V : ℝ → ℝ))
    (hsplit : IsSplitPotential (ofLp ⊤ V))
    (hwidth : Real.pi ≤ Real.sqrt β * (c - b)) (a : ℝ) :
    ∃ a' ∈ Icc b c, firstStepMin a' (ofLp ⊤ V) ≤ firstStepMin a (ofLp ⊤ V) := by
  obtain ⟨u_a, hu_mem, hu_eq, hu_min⟩ := exists_firstStepMin_attained hsplit a
  have hu_min' : ∀ u ∈ constraintSet a,
      energy u_a (ofLp ⊤ V₀ + ofLp 1 V₁) ≤ energy u (ofLp ⊤ V₀ + ofLp 1 V₁) := fun u hu ↦ by
    have h := hu_min u hu
    rwa [hpot_eq] at h
  obtain ⟨hpos, w, hw_val, hw_grad⟩ := pos_and_memW21_of_isFirstStepMin hV₀ V₁ hu_mem hu_min'
  by_cases hex : ∃ a' ∈ Icc b c, realLineEval u_a a' = 1
  · obtain ⟨a', ha', ha'_eq⟩ := hex
    have hu_mem' : u_a ∈ constraintSet a' :=
      mem_constraintSet_iff.mpr ⟨ha'_eq, (mem_constraintSet_iff.mp hu_mem).2⟩
    exact ⟨a', ha', (firstStepMin_le_energy hu_mem' (ofLp ⊤ V)).trans_eq hu_eq.symm⟩
  · exfalso
    push Not at hex
    let ΩJ : TopologicalSpace.Opens ℝ :=
      ⟨{x : ℝ | realLineEval u_a x < 1}, isOpen_lt (continuous_realLineEval u_a) continuous_const⟩
    have hIcc_sub : Icc b c ⊆ (ΩJ : Set ℝ) := fun x hx ↦ by
      have hle1 : realLineEval u_a x ≤ 1 := by
        have h := (abs_realLineEval_le_realLineSupNorm u_a x).trans_eq
          (mem_constraintSet_iff.mp hu_mem).2
        rwa [abs_of_pos (hpos x)] at h
      exact lt_of_le_of_ne hle1 (hex x hx)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
      Metric.isOpen_iff.mp ΩJ.isOpen b (hIcc_sub (left_mem_Icc.mpr hbc.le))
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
      Metric.isOpen_iff.mp ΩJ.isOpen c (hIcc_sub (right_mem_Icc.mpr hbc.le))
    let δ : ℝ := min r₁ r₂
    have hδ_pos : 0 < δ := lt_min hr₁_pos hr₂_pos
    let U : TopologicalSpace.Opens ℝ := ⟨Ioo (b - δ) (c + δ), isOpen_Ioo⟩
    have hU_sub : U ≤ ΩJ := fun x hx ↦ by
      rcases lt_or_ge x b with hxb | hbx
      · refine hr₁_sub ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxb)]
        linarith [hx.1, min_le_left r₁ r₂]
      · rcases le_or_gt x c with hxc | hcx
        · exact hIcc_sub ⟨hbx, hxc⟩
        · refine hr₂_sub ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hcx)]
          linarith [hx.2, min_le_right r₁ r₂]
    let w₁ : TauCeti.W1p volume ΩJ 1 := TauCeti.Wkp.lowerOrder 1 w
    have hw₁_weak : HasWeakLineDerivOn volume ΩJ (realLineEval u_a)
        (fun x ↦ (W1p.gradient w₁ : ℝ → ℝ) x) 1 := by
      have h1 := ((W1p.hasWeakFDerivOn w₁).hasWeakLineDerivOn 1).congr_ae
        ((congrArg (fun q : Lp ℝ 1 (volume.restrict (ΩJ : Set ℝ)) ↦ (q : ℝ → ℝ))
          (Wkp.value_lowerOrder_one w)).symm ▸ hw_val)
      refine h1.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul]
    have hua_weak : HasWeakLineDerivOn volume ΩJ (realLineEval u_a)
        (h1DerivL u_a : ℝ → ℝ) 1 :=
      ((hasWeakLineDerivOn_h1ValueL u_a).mono (le_top : ΩJ ≤ ⊤)).congr_ae
        ((h1ValueL_ae_eq_realLineEval u_a).filter_mono (ae_mono Measure.restrict_le_self))
    have hgrad_ae : (W1p.gradient w₁ : ℝ → ℝ) =ᵐ[volume.restrict (ΩJ : Set ℝ)]
        (h1DerivL u_a : ℝ → ℝ) :=
      hw₁_weak.ae_eq hua_weak
    let W₀ : ℝ → ℝ := fun x ↦ ((V₀ : ℝ → ℝ) x + (V₁ : ℝ → ℝ) x) * realLineEval u_a x
    have hd₂_U : HasWeakLineDerivOn volume U (h1DerivL u_a : ℝ → ℝ) W₀ 1 := by
      have h1 := ((Wkp.hasWeakLineDerivOn_gradient_lowerOrder w).congr_ae hgrad_ae).congr_ae_deriv
        hw_grad
      exact h1.mono hU_sub
    have hb_mem_U : b ∈ (U : Set ℝ) := ⟨by linarith, by linarith⟩
    obtain ⟨k, hk_ae⟩ := hd₂_U.exists_ae_eq_add_intervalIntegral hb_mem_U
    let g : ℝ → ℝ := fun t ↦ k + ∫ s in b..t, W₀ s
    let G : ℝ → ℝ := fun t ↦ k + ∫ s in b..t, (-β * realLineEval u_a s)
    let Uf : ℝ → ℝ := fun t ↦ realLineEval u_a b + ∫ s in b..t, G s
    have hG_cont : Continuous G :=
      continuous_const.add
        (intervalIntegral.continuous_primitive
          (fun x y ↦ (continuous_const.mul (continuous_realLineEval u_a)).intervalIntegrable x y)
          b)
    have hG_eq : ∀ x ∈ Icc b c, g x = G x := fun x hx ↦ by
      dsimp only [g, G]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hV_Ioo : W₀ =ᵐ[volume.restrict (Ioo b c)] fun s ↦ -β * realLineEval u_a s := by
        filter_upwards [ae_restrict_of_ae hsum_ae, ae_restrict_of_ae hV_in,
          ae_restrict_mem measurableSet_Ioo] with s hs_sum hs_in hs_mem
        dsimp only [W₀]
        rw [hs_sum, hs_in hs_mem]
      have hV_Icc : W₀ =ᵐ[volume.restrict (Icc b c)] fun s ↦ -β * realLineEval u_a s := by
        rwa [← restrict_Ioo_eq_restrict_Icc]
      have hsub : Ι b x ⊆ Icc b c :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc (left_mem_Icc.mpr hbc.le) hx)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hV_Icc] with s hs hmem
      exact hs (hsub hmem)
    have hU_eq : ∀ x ∈ Icc b c, Uf x = realLineEval u_a x := fun x hx ↦ by
      have hftc := realLineEval_sub_eq_integral_h1DerivL u_a b x
      have hint_g : ∫ s in b..x, (h1DerivL u_a : ℝ → ℝ) s = ∫ s in b..x, g s := by
        refine intervalIntegral.integral_congr_ae ?_
        have hsub : Ι b x ⊆ Ioo (b - δ) (c + δ) := fun s hs ↦ by
          have hIoc_sub : Ι b x ⊆ Icc b c :=
            Set.Subset.trans uIoc_subset_uIcc (uIcc_subset_Icc (left_mem_Icc.mpr hbc.le) hx)
          have hs' := hIoc_sub hs
          exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hk_ae] with s hs hmem
        exact hs (hsub hmem)
      have hint_G : ∫ s in b..x, g s = ∫ s in b..x, G s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' := uIcc_subset_Icc (left_mem_Icc.mpr hbc.le) hx hs
        exact hG_eq s hs'
      dsimp only [Uf]
      linarith
    let sβ : ℝ := Real.sqrt β
    have hsβ_pos : 0 < sβ := Real.sqrt_pos.mpr hβ
    have hsβ_sq : sβ ^ 2 = β := Real.sq_sqrt hβ.le
    let d : ℝ := b + Real.pi / sβ
    have hb_lt_d : b < d := by
      have hpos : 0 < Real.pi / sβ := div_pos Real.pi_pos hsβ_pos
      dsimp only [d]; linarith
    have hd_le_c : d ≤ c := by
      have hdiv : Real.pi / sβ ≤ c - b := (div_le_iff₀' hsβ_pos).mpr hwidth
      dsimp only [d]; linarith
    let φ : ℝ → ℝ := fun x ↦ Real.sin (sβ * (x - b))
    let φ' : ℝ → ℝ := fun x ↦ sβ * Real.cos (sβ * (x - b))
    let W : ℝ → ℝ := fun x ↦ G x * φ x - Uf x * φ' x
    have hW_cont : Continuous W := by
      have hUf_cont : Continuous Uf :=
        continuous_const.add
          (intervalIntegral.continuous_primitive (fun x y ↦ hG_cont.intervalIntegrable x y) b)
      have hφ_cont : Continuous φ :=
        Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))
      have hφ'_cont : Continuous φ' :=
        continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      exact (hG_cont.mul hφ_cont).sub (hUf_cont.mul hφ'_cont)
    have hW_deriv : ∀ x ∈ Icc b d, HasDerivAt W 0 x := fun x hx ↦ by
      have hx_Icc : x ∈ Icc b c := ⟨hx.1, hx.2.trans hd_le_c⟩
      have hG_der : HasDerivAt G (-β * realLineEval u_a x) x := by
        have hc : Continuous (fun s ↦ -β * realLineEval u_a s) :=
          continuous_const.mul (continuous_realLineEval u_a)
        simpa only [G] using
          (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable b x)
            (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add k
      have hUf_der : HasDerivAt Uf (G x) x := by
        simpa only [Uf] using
          (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable b x)
            (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt).const_add
              (realLineEval u_a b)
      have hlin : HasDerivAt (fun t ↦ sβ * (t - b)) sβ x := by
        simpa using ((hasDerivAt_id x).sub_const b).const_mul sβ
      have hφ_der : HasDerivAt φ (φ' x) x := by
        convert hlin.sin using 1
        dsimp only [φ']; ring
      have hφ'_der : HasDerivAt φ' (-β * φ x) x := by
        have h1 : HasDerivAt φ' (sβ * (-Real.sin (sβ * (x - b)) * sβ)) x :=
          hlin.cos.const_mul sβ
        have hval : sβ * (-Real.sin (sβ * (x - b)) * sβ) = -β * φ x := by
          dsimp only [φ]
          calc sβ * (-Real.sin (sβ * (x - b)) * sβ)
              = -(sβ ^ 2) * Real.sin (sβ * (x - b)) := by ring
            _ = -β * Real.sin (sβ * (x - b)) := by rw [hsβ_sq]
        rwa [hval] at h1
      convert (hG_der.mul hφ_der).sub (hUf_der.mul hφ'_der) using 1
      rw [hU_eq x hx_Icc]
      ring
    have hW_eq : W d = W b :=
      constant_of_has_deriv_right_zero hW_cont.continuousOn
        (fun x hx ↦ (hW_deriv x (Ico_subset_Icc_self hx)).hasDerivWithinAt) d
        (right_mem_Icc.mpr hb_lt_d.le)
    have hWb : W b = -(sβ * realLineEval u_a b) := by
      dsimp only [W, φ, φ']
      rw [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, mul_zero, zero_sub, mul_one,
        hU_eq b (left_mem_Icc.mpr hbc.le)]
      ring
    have hWd : W d = sβ * realLineEval u_a d := by
      dsimp only [W, φ, φ', d]
      have harg : sβ * (b + Real.pi / sβ - b) = Real.pi := by
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hsβ_pos.ne']
      rw [harg, Real.sin_pi, Real.cos_pi, mul_zero, zero_sub,
        hU_eq d ⟨hb_lt_d.le, hd_le_c⟩]
      ring
    rw [hWd, hWb] at hW_eq
    have hpos_lhs : 0 < sβ * realLineEval u_a d := mul_pos hsβ_pos (hpos d)
    have hneg_rhs : -(sβ * realLineEval u_a b) < 0 :=
      neg_lt_zero.mpr (mul_pos hsβ_pos (hpos b))
    linarith

/-- Inequality `\eqref{claim1}` in Theorem `\ref{pw}`: for a potential well
$V \in L^\infty(\mathbb{R})$ with $V \ge \alpha > 0$ a.e. outside $(b, c)$ and $V = -\beta < 0$
a.e. on $(b, c)$ satisfying $\sqrt{\beta}(c - b) \ge \pi$, every $a \in \mathbb{R}$ (in particular
$a \in \mathbb{R} \setminus [b, c]$) admits $\tilde{a} \in [b, c]$ such that
$F(\tilde{a}; V) \le F(a; V)$. -/
theorem firstStepMin_Icc_le {α β b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hbc : b < c)
    {V : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV_out : ∀ᵐ x ∂volume, x ∈ Iio b ∪ Ioi c → α ≤ (V : ℝ → ℝ) x)
    (hV_in : ∀ᵐ x ∂volume, x ∈ Ioo b c → (V : ℝ → ℝ) x = -β)
    (hwidth : Real.pi ≤ Real.sqrt β * (c - b)) (a : ℝ) :
    ∃ a' ∈ Icc b c, firstStepMin a' (ofLp ⊤ V) ≤ firstStepMin a (ofLp ⊤ V) := by
  obtain ⟨V₀, V₁, hV₀, hpot_eq, hsum_ae, hsplit⟩ := potentialWell_split hα hV_out hV_in
  exact exists_mem_Icc_firstStepMin_le_aux hβ hbc hV₀ V₁ hV_in hpot_eq hsum_ae hsplit hwidth a

private lemma potentialWell_isSplit {α β b c : ℝ} (hα : 0 < α)
    {V : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV_out : ∀ᵐ x ∂volume, x ∈ Iio b ∪ Ioi c → α ≤ (V : ℝ → ℝ) x)
    (hV_in : ∀ᵐ x ∂volume, x ∈ Ioo b c → (V : ℝ → ℝ) x = -β) :
    IsSplitPotential (ofLp ⊤ V) := by
  rcases potentialWell_split hα hV_out hV_in with ⟨_, _, _, _, _, hsplit⟩
  exact hsplit

private lemma exists_potentialWell_trappedMode_of_Icc {Vpot : PotentialSpace}
    (hsplit : IsSplitPotential Vpot) {b c : ℝ} (hbc : b < c)
    (hIcc_le : ∀ a : ℝ, ∃ a' ∈ Icc b c, firstStepMin a' Vpot ≤ firstStepMin a Vpot) :
    ∃ a ∈ Icc b c, firstStepMin a Vpot = mVal Vpot := by
  let F : ℝ → ℝ := fun a ↦ (firstStepMin a Vpot).toReal
  have hF_cont : Continuous F := continuous_firstStepMin_toReal hsplit
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hbc.le) hF_cont.continuousOn
  have ha₀_le : ∀ a : ℝ, firstStepMin a₀ Vpot ≤ firstStepMin a Vpot := fun a ↦ by
    rcases hIcc_le a with ⟨a', ha'_mem, ha'_le⟩
    have h1 : firstStepMin a₀ Vpot ≤ firstStepMin a' Vpot := by
      rcases exists_firstStepMin_attained hsplit a₀ with ⟨u₀, _, hu₀_eq, _⟩
      rcases exists_firstStepMin_attained hsplit a' with ⟨u', _, hu'_eq, _⟩
      have hmin : F a₀ ≤ F a' := ha₀_min ha'_mem
      have h0 : F a₀ = energy u₀ Vpot :=
        (congrArg EReal.toReal hu₀_eq).trans (EReal.toReal_coe _)
      have h' : F a' = energy u' Vpot :=
        (congrArg EReal.toReal hu'_eq).trans (EReal.toReal_coe _)
      have hle_real : energy u₀ Vpot ≤ energy u' Vpot := by linarith
      exact hu₀_eq.trans_le ((EReal.coe_le_coe_iff.mpr hle_real).trans_eq hu'_eq.symm)
    exact h1.trans ha'_le
  refine ⟨a₀, ha₀_mem, le_antisymm ?_ (mVal_le_firstStepMin a₀ Vpot)⟩
  exact (le_iInf ha₀_le).trans_eq (decomposition_principle Vpot).symm

/-- **Theorem `\ref{pw}` and Remark** (Potential-well trapped mode): let $\alpha, \beta > 0$
and $b < c$, and suppose $V \in L^\infty(\mathbb{R})$ satisfies $V \ge \alpha$ a.e. on
$(-\infty, b) \cup (c, \infty)$ and $V = -\beta$ a.e. on $(b, c)$. Here $c - b$ represents the
width of the potential well and $\beta$ its depth; when $\sqrt{\beta}(c - b) \ge \pi$, there
exists $a \in [b, c]$ such that $F(a; V) = m(V)$. -/
theorem exists_potentialWell_trappedMode {α β b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hbc : b < c)
    {V : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV_out : ∀ᵐ x ∂volume, x ∈ Iio b ∪ Ioi c → α ≤ (V : ℝ → ℝ) x)
    (hV_in : ∀ᵐ x ∂volume, x ∈ Ioo b c → (V : ℝ → ℝ) x = -β)
    (hwidth : Real.pi ≤ Real.sqrt β * (c - b)) :
    ∃ a ∈ Icc b c, firstStepMin a (ofLp ⊤ V) = mVal (ofLp ⊤ V) :=
  exists_potentialWell_trappedMode_of_Icc (potentialWell_isSplit hα hV_out hV_in) hbc
    (firstStepMin_Icc_le hα hβ hbc hV_out hV_in hwidth)

end Papers.arxiv_2405_00730
