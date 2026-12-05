/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, Julien M.
   Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions",
   arXiv:2403.05467, https://arxiv.org/abs/2403.05467. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05467.Prelim

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Section 4: Sums Mixing Known Differentiable Functions and Unknown Functions

Formalization under standard Lean axioms of Proposition 4.3 (`Proposition \ref{Por.P1}`) and
the unlabelled Corollary (lines 674–683) of Zamani, Glineur, and Hendrickx, "On the Set of
Possible Minimizers of a Sum of Convex Functions" (`arXiv:2403.05467`).

## Main declarations

- `Papers.arxiv_2403_05467.isMinOn_known_diff_add_iff`: Moreau–Rockafellar global minimizer
  equivalence for a finite sum of known differentiable convex functionals plus a general proper
  lower semicontinuous convex functional.
- `Papers.arxiv_2403_05467.prop_4_3_known_and_smooth`: characterization for known differentiable
  convex summands plus unknown smooth strongly convex summands (`Proposition \ref{Por.P1}`).
- `Papers.arxiv_2403_05467.cor_4_4_known_smooth_and_one_nonsmooth`: characterization when one
  additional unknown summand is nonsmooth (`L_last = ⊤`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.05467`), Section 4
(`Proposition \ref{Por.P1}` and unlabelled Corollary, lines 650–683).

## Formalization Notes

None in this module (minor subscript slips `[\ell, m]` for `[\ell+1, m]` on line 654 and
`\nabla f(x^\star)` for `\nabla f_i(x^\star)` on line 679 are fixed directly in the statements).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization

namespace Papers.arxiv_2403_05467

section Helpers

private lemma known_sum_real_props
    {H ιKnown : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (sKnown : Finset ιKnown) {fKnown : ιKnown → H → EReal}
    (hfKnown : ∀ i ∈ sKnown, IsSmoothStronglyConvex 0 ⊤ (fKnown i))
    (hfKnown_fin : ∀ i ∈ sKnown, ∀ x : H, fKnown i x ≠ ⊤)
    (hfKnown_diff : ∀ i ∈ sKnown, Differentiable ℝ (fun x ↦ (fKnown i x).toReal)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ sKnown, (fKnown i x).toReal) ∧
      Continuous (fun x ↦ ∑ i ∈ sKnown, (fKnown i x).toReal) ∧
      (∀ x : H,
        (∑ i ∈ sKnown, fKnown i x) = ((∑ i ∈ sKnown, (fKnown i x).toReal : ℝ) : EReal)) := by
  classical
  induction sKnown using Finset.induction with
  | empty =>
    refine ⟨by simpa using convexOn_const (0 : ℝ) convex_univ, by simpa using continuous_const,
      fun x ↦ by simp⟩
  | insert a t ha ih =>
    have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
    obtain ⟨ht_conv, ht_cont, ht_eq⟩ := ih
      (fun i hi ↦ hfKnown i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfKnown_fin i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfKnown_diff i (Finset.mem_insert_of_mem hi))
    have ha_dom : {x : H | fKnown a x ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall (hfKnown_fin a ha_mem)
    have ha_conv : ConvexOn ℝ Set.univ (fun x ↦ (fKnown a x).toReal) :=
      ha_dom ▸ TauCeti.convexOn_toReal (hfKnown a ha_mem).convex_epigraph
        (hfKnown a ha_mem).ne_bot
    have ha_cont : Continuous (fun x ↦ (fKnown a x).toReal) := (hfKnown_diff a ha_mem).continuous
    have hfun : (fun x ↦ ∑ i ∈ insert a t, (fKnown i x).toReal) =
        (fun x ↦ (fKnown a x).toReal) + (fun x ↦ ∑ i ∈ t, (fKnown i x).toReal) := by
      ext x; exact Finset.sum_insert ha
    refine ⟨hfun ▸ ha_conv.add ht_conv, hfun ▸ ha_cont.add ht_cont, fun x ↦ ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ht_eq x]
    conv_lhs =>
      rw [← EReal.coe_toReal (hfKnown_fin a ha_mem x) ((hfKnown a ha_mem).ne_bot x)]
    rw [← EReal.coe_add]

private lemma smooth_sum_real_and_subdifferential
    {H ιUnknown : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (sUnknown : Finset ιUnknown) {μ L : ιUnknown → ℝ} {fUnknown : ιUnknown → H → EReal}
    (hf : ∀ j ∈ sUnknown, IsSmoothStronglyConvex (μ j) (L j : WithTop ℝ) (fUnknown j))
    (hL : ∀ j ∈ sUnknown, 0 ≤ L j) (xStar : H) :
    (∃ u : H → ℝ, ConvexOn ℝ Set.univ u ∧ Continuous u ∧
        (∀ x : H, (∑ j ∈ sUnknown, fUnknown j x) = (u x : EReal))) ∧
      (∀ y : H, y ∈ TauCeti.subdifferential (innerₗ H)
          (fun x ↦ ∑ j ∈ sUnknown, fUnknown j x) xStar ↔
        ∃ g : ιUnknown → H,
          (∀ j ∈ sUnknown, g j ∈ TauCeti.subdifferential (innerₗ H) (fUnknown j) xStar) ∧
          ∑ j ∈ sUnknown, g j = y) := by
  classical
  induction sUnknown using Finset.induction with
  | empty =>
    refine ⟨⟨fun _ ↦ 0, by simpa using convexOn_const (0 : ℝ) convex_univ,
      continuous_const, fun x ↦ by simp⟩, fun y ↦ ?_⟩
    simp only [Finset.sum_empty]
    have h0 : (fun _ : H ↦ (0 : EReal)) = fun _ : H ↦ ((0 : ℝ) : EReal) := rfl
    rw [h0]
    have hd : HasFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ (0 : H)) xStar := by
      simpa using hasFDerivAt_const (0 : ℝ) xStar
    rw [TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      (g := fun _ : H ↦ (0 : H)) (convexOn_const 0 convex_univ) hd]
    exact ⟨fun hy ↦ ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Finset.notMem_empty _), hy.symm⟩,
      fun ⟨_, _, hy⟩ ↦ hy.symm⟩
  | insert a t ha ih =>
    have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
    have hfa : IsSmoothStronglyConvex (μ a) (L a : WithTop ℝ) (fUnknown a) := hf a ha_mem
    have hLa : 0 ≤ L a := hL a ha_mem
    have hsm_a : VariationalAnalysis.IsStronglySmoothWith (L a) (fUnknown a) :=
      ((isSmoothStronglyConvex_coe_iff_isStronglySmoothWith (H := H) hLa).1 hfa).2.2
    have hfin_a : ∀ x : H, fUnknown a x ≠ ⊥ ∧ fUnknown a x ≠ ⊤ :=
      (VariationalAnalysis.isStronglySmoothWith_iff.1 hsm_a).1
    have hprop_a : VariationalAnalysis.IsProperPotential (fUnknown a) :=
      ⟨hfa.ne_bot, hfa.exists_ne_top⟩
    obtain ⟨_, ga, hLip_a⟩ := ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg
      hprop_a hfa.convex_epigraph hfa.lowerSemicontinuous hLa).out 1 2).mp hsm_a
    have hua_dom : {x : H | fUnknown a x ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (hfin_a x).2
    have hua_conv : ConvexOn ℝ Set.univ (fun x ↦ (fUnknown a x).toReal) :=
      hua_dom ▸ TauCeti.convexOn_toReal hfa.convex_epigraph hfa.ne_bot
    have hua_cont : Continuous (fun x ↦ (fUnknown a x).toReal) := hLip_a.continuous
    obtain ⟨⟨ut, hut_conv, hut_cont, hut_eq⟩, iht⟩ := ih
      (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hL j (Finset.mem_insert_of_mem hj))
    refine ⟨⟨fun x ↦ (fUnknown a x).toReal + ut x, hua_conv.add hut_conv,
      hua_cont.add hut_cont, fun x ↦ ?_⟩, fun y ↦ ?_⟩
    · rw [Finset.sum_insert ha, hut_eq x,
        ← EReal.coe_toReal (hfin_a x).2 (hfin_a x).1, ← EReal.coe_add]
    · have hsum_fun : (fun x ↦ ∑ j ∈ insert a t, fUnknown j x) =
          fUnknown a + fun x ↦ (ut x : EReal) := by
        ext x
        rw [Finset.sum_insert ha, Pi.add_apply, hut_eq x]
      have hut_g0 := TauCeti.inGamma0_coe_of_convexOn hut_conv hut_cont
      obtain ⟨x₀, hx₀⟩ := hfa.exists_ne_top
      have hqual : ∃ z₀ : H, fUnknown a z₀ ≠ ⊤ ∧ (ut z₀ : EReal) ≠ ⊤ ∧
          ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (ut w : EReal) ≤ M :=
        ⟨x₀, hx₀, EReal.coe_ne_top (ut x₀), ut x₀ + 1,
          (hut_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (ut x₀)))).mono
            fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
      have hadd_sub := TauCeti.subdifferential_innerₗ_add_eq
        hfa.convex_epigraph hut_g0.convex_epigraph hfa.ne_bot
        (fun w ↦ EReal.coe_ne_bot (ut w)) hqual xStar
      have hut_fun : (fun x ↦ (ut x : EReal)) = fun x ↦ ∑ j ∈ t, fUnknown j x :=
        funext fun x ↦ (hut_eq x).symm
      rw [hsum_fun, hadd_sub, hut_fun, Set.mem_add]
      constructor
      · rintro ⟨ya, hya, yt, hyt, rfl⟩
        obtain ⟨gt, hgt, rfl⟩ := (iht yt).1 hyt
        refine ⟨fun j ↦ if j = a then ya else gt j, fun j hj ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.1 hj with rfl | hjt
          · simp [hya]
          · have hne : j ≠ a := fun h ↦ ha (h ▸ hjt)
            simp [hne, hgt j hjt]
        · rw [Finset.sum_insert ha]
          simp only [↓reduceIte]
          congr 1
          exact Finset.sum_congr rfl fun j hjt ↦ ite_eq_right fun h ↦ absurd (h ▸ hjt) ha
      · rintro ⟨g, hg, rfl⟩
        rw [Finset.sum_insert ha]
        exact Set.add_mem_add (hg a ha_mem)
          ((iht (∑ j ∈ t, g j)).2 ⟨g, fun j hjt ↦ hg j (Finset.mem_insert_of_mem hjt), rfl⟩)

private lemma isSmoothStronglyConvex_coe_add_top
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H → ℝ} (hu_conv : ConvexOn ℝ Set.univ u) (hu_cont : Continuous u)
    {μLast : ℝ} {fLast : H → EReal} (hfLast : IsSmoothStronglyConvex μLast ⊤ fLast) :
    IsSmoothStronglyConvex 0 ⊤ (fun x ↦ (u x : EReal) + fLast x) := by
  have hbot : ∀ x : H, (u x : EReal) + fLast x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hfLast.ne_bot x⟩
  have hex_nt : ∃ x₀ : H, (u x₀ : EReal) + fLast x₀ ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hfLast.exists_ne_top
    exact ⟨x₀, EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩
  have hepi : Convex ℝ {p : H × ℝ | (u p.1 : EReal) + fLast p.1 ≤ p.2} := by
    rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have hx_nt : fLast x ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hx
      exact EReal.coe_ne_top r (top_le_iff.1 hx)
    have hy_nt : fLast y ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hy
      exact EReal.coe_ne_top s (top_le_iff.1 hy)
    have hx_real : u x + (fLast x).toReal ≤ r := by
      rw [← EReal.coe_toReal hx_nt (hfLast.ne_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      exact hx
    have hy_real : u y + (fLast y).toReal ≤ s := by
      rw [← EReal.coe_toReal hy_nt (hfLast.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
      exact hy
    have hu_comb := hu_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hu_comb
    have hf_comb := TauCeti.le_coe_of_convex_epigraph hfLast.convex_epigraph hx_nt hy_nt ha hb hab
    calc (u (a • x + b • y) : EReal) + fLast (a • x + b • y)
        ≤ ((a * u x + b * u y : ℝ) : EReal) +
            ((a * (fLast x).toReal + b * (fLast y).toReal : ℝ) : EReal) :=
          add_le_add (EReal.coe_le_coe_iff.2 hu_comb) hf_comb
      _ = ((a * (u x + (fLast x).toReal) + b * (u y + (fLast y).toReal) : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
      _ ≤ ((a * r + b * s : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]
          nlinarith
  have hlsc : LowerSemicontinuous (fun x ↦ (u x : EReal) + fLast x) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · simp [isClosed_univ]
    rcases eq_or_ne r ⊥ with rfl | hr_bot
    · have hemp : (fun x : H ↦ (u x : EReal) + fLast x) ⁻¹' Set.Iic ⊥ = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
        exact hbot x
      rw [hemp]
      exact isClosed_empty
    lift r to ℝ using ⟨hr_top, hr_bot⟩
    have hpre : (fun x : H ↦ (u x : EReal) + fLast x) ⁻¹' Set.Iic (r : EReal) =
        (fun x : H ↦ (x, r - u x)) ⁻¹' {p : H × ℝ | fLast p.1 ≤ p.2} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      induction hx : fLast x with
      | bot => simp
      | top =>
        rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        simp only [top_le_iff, EReal.coe_ne_top]
      | coe v =>
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        constructor <;> intro h <;> linarith
    rw [hpre]
    exact hfLast.isClosed_epigraph.preimage (continuous_id.prodMk (continuous_const.sub hu_cont))
  exact ⟨TauCeti.inGamma0_iff.2 ⟨TauCeti.isProper_iff.2 ⟨hbot, hex_nt⟩, hepi, hlsc⟩,
    VariationalAnalysis.isStronglyConvexWith_zero_iff.2 hepi, isSubgradLipschitz_top_iff.2 trivial⟩

end Helpers

/-! ### Section 4: Known Differentiable Convex Functions Plus Unknown Functions -/

section KnownFunctions

/-- **Moreau–Rockafellar minimizer optimality for known differentiable convex functions**:
if `fKnown i ∈ IsSmoothStronglyConvex 0 ⊤` (`i ∈ sKnown`) are everywhere finite and Fréchet
differentiable on `H` with gradient `gradKnown i` at `xStar`, and `fRest` lies in
`IsSmoothStronglyConvex μRest LRest`, then `xStar` globally minimizes
`x ↦ (∑ i ∈ sKnown, fKnown i x) + fRest x` if and only if
`-(∑ i ∈ sKnown, gradKnown i) ∈ ∂fRest(xStar)`. -/
theorem isMinOn_known_diff_add_iff
    {H ιKnown : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {sKnown : Finset ιKnown} {fKnown : ιKnown → H → EReal} {gradKnown : ιKnown → H}
    (hfKnown : ∀ i ∈ sKnown, IsSmoothStronglyConvex 0 ⊤ (fKnown i))
    (hfKnown_fin : ∀ i ∈ sKnown, ∀ x : H, fKnown i x ≠ ⊤)
    (hfKnown_diff : ∀ i ∈ sKnown, Differentiable ℝ (fun x ↦ (fKnown i x).toReal))
    {μRest : ℝ} {LRest : WithTop ℝ} {fRest : H → EReal}
    (hfRest : IsSmoothStronglyConvex μRest LRest fRest) {xStar : H}
    (hfKnown_grad : ∀ i ∈ sKnown,
      HasFDerivAt (fun x ↦ (fKnown i x).toReal) (innerSL ℝ (gradKnown i)) xStar) :
    IsMinOn (fun x ↦ (∑ i ∈ sKnown, fKnown i x) + fRest x) Set.univ xStar ↔
      -(∑ i ∈ sKnown, gradKnown i) ∈ TauCeti.subdifferential (innerₗ H) fRest xStar := by
  obtain ⟨hu_conv, hu_cont, hu_eq⟩ :=
    known_sum_real_props sKnown hfKnown hfKnown_fin hfKnown_diff
  let u : H → ℝ := fun x ↦ ∑ i ∈ sKnown, (fKnown i x).toReal
  have hprop : VariationalAnalysis.IsProperPotential
      (fun x ↦ (∑ i ∈ sKnown, fKnown i x) + fRest x) := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp only
      rw [hu_eq x, EReal.add_ne_bot_iff]
      exact ⟨EReal.coe_ne_bot _, hfRest.ne_bot x⟩
    · obtain ⟨x₀, hx₀⟩ := hfRest.exists_ne_top
      exact ⟨x₀, by dsimp only; rw [hu_eq x₀]; exact EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩
  rw [← VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H) hprop]
  have hfun_eq : (fun x ↦ (∑ i ∈ sKnown, fKnown i x) + fRest x) =
      fRest + fun x ↦ (u x : EReal) := by
    ext x
    rw [Pi.add_apply, hu_eq x, add_comm]
  have hu_g0 := TauCeti.inGamma0_coe_of_convexOn hu_conv hu_cont
  obtain ⟨x₀, hx₀⟩ := hfRest.exists_ne_top
  have hqual : ∃ z₀ : H, fRest z₀ ≠ ⊤ ∧ (u z₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (u w : EReal) ≤ M :=
    ⟨x₀, hx₀, EReal.coe_ne_top (u x₀), u x₀ + 1,
      (hu_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (u x₀)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
  have hadd_sub := TauCeti.subdifferential_innerₗ_add_eq
    hfRest.convex_epigraph hu_g0.convex_epigraph hfRest.ne_bot
    (fun w ↦ EReal.coe_ne_bot (u w)) hqual xStar
  have hu_fderiv : HasFDerivAt u (innerSL ℝ (∑ i ∈ sKnown, gradKnown i)) xStar := by
    have hsum_fd := HasFDerivAt.fun_sum fun i hi ↦ hfKnown_grad i hi
    have hclm : (∑ i ∈ sKnown, innerSL ℝ (gradKnown i)) =
        innerSL ℝ (∑ i ∈ sKnown, gradKnown i) := by
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply]
      rw [← sum_inner]
    simpa only [u, hclm] using hsum_fd
  rw [hfun_eq, hadd_sub, Set.mem_add]
  constructor
  · rintro ⟨z, hz, y, hy, hzy⟩
    have hy_eq : y = ∑ i ∈ sKnown, gradKnown i :=
      (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        (g := fun _ ↦ ∑ i ∈ sKnown, gradKnown i) hu_conv hu_fderiv).1 hy
    have hz_eq : z = -(∑ i ∈ sKnown, gradKnown i) := by
      rw [hy_eq] at hzy
      exact eq_neg_of_add_eq_zero_left hzy
    exact hz_eq ▸ hz
  · intro hz
    refine ⟨-(∑ i ∈ sKnown, gradKnown i), hz, ∑ i ∈ sKnown, gradKnown i,
      (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        (g := fun _ ↦ ∑ i ∈ sKnown, gradKnown i) hu_conv hu_fderiv).2 rfl,
      neg_add_cancel _⟩

/-- **Proposition 4.3 (`Proposition \ref{Por.P1}`)**: characterization of global minimizers of
`(∑ i ∈ sKnown, fKnown i) + ∑ j ∈ sUnknown, fUnknown j` for known everywhere-finite
Fréchet-differentiable convex functions `fKnown i ∈ IsSmoothStronglyConvex 0 ⊤` with gradients
`gradKnown i` at `xStar` and unknown `fUnknown j ∈ IsSmoothStronglyConvexMin (μ j) ↑(L j)
(xStar_j j)`. -/
theorem prop_4_3_known_and_smooth
    {H ιKnown ιUnknown : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {sKnown : Finset ιKnown} {fKnown : ιKnown → H → EReal} {gradKnown : ιKnown → H}
    (hfKnown : ∀ i ∈ sKnown, IsSmoothStronglyConvex 0 ⊤ (fKnown i))
    (hfKnown_fin : ∀ i ∈ sKnown, ∀ x : H, fKnown i x ≠ ⊤)
    (hfKnown_diff : ∀ i ∈ sKnown, Differentiable ℝ (fun x ↦ (fKnown i x).toReal))
    {sUnknown : Finset ιUnknown} {μ L : ιUnknown → ℝ}
    (hμ : ∀ j ∈ sUnknown, 0 ≤ μ j) (hμL : ∀ j ∈ sUnknown, μ j < L j)
    (xStar_j : ιUnknown → H) (xStar : H)
    (hfKnown_grad : ∀ i ∈ sKnown,
      HasFDerivAt (fun x ↦ (fKnown i x).toReal) (innerSL ℝ (gradKnown i)) xStar) :
    (∃ fUnknown : ιUnknown → H → EReal,
      (∀ j ∈ sUnknown,
        IsSmoothStronglyConvexMin (μ j) (L j : WithTop ℝ) (xStar_j j) (fUnknown j)) ∧
      IsMinOn (fun x ↦ (∑ i ∈ sKnown, fKnown i x) + ∑ j ∈ sUnknown, fUnknown j x)
        Set.univ xStar) ↔
    ‖(2 : ℝ) • (∑ i ∈ sKnown, gradKnown i) +
        ∑ j ∈ sUnknown, (L j + μ j) • (xStar - xStar_j j)‖ ≤
      ∑ j ∈ sUnknown, (L j - μ j) * ‖xStar - xStar_j j‖ := by
  classical
  have hL_nn : ∀ j ∈ sUnknown, 0 ≤ L j := fun j hj ↦ (hμ j hj).trans (hμL j hj).le
  set G : H := ∑ i ∈ sKnown, gradKnown i
  let s' : Finset (Option ιUnknown) := insert none (sUnknown.image some)
  let c' : Option ιUnknown → H :=
    Option.elim' G (fun j ↦ ((L j + μ j) / 2) • (xStar - xStar_j j))
  let r' : Option ιUnknown → ℝ :=
    Option.elim' 0 (fun j ↦ ((L j - μ j) / 2) * ‖xStar - xStar_j j‖)
  have hr' : ∀ k ∈ s', 0 ≤ r' k := by
    rintro (_ | j) hk
    · exact le_rfl
    · simp only [s', Finset.mem_insert, Option.some.injEq, Finset.mem_image, exists_eq_right,
        reduceCtorEq, false_or] at hk
      exact mul_nonneg (div_nonneg (sub_nonneg.2 (hμL j hk).le) (by norm_num)) (norm_nonneg _)
  have hball := exists_sum_eq_zero_ball_iff (c := c') hr'
  have hnone_not_mem : (none : Option ιUnknown) ∉ sUnknown.image some := by
    simp
  have hsum_c' : ∑ k ∈ s', c' k =
      G + ∑ j ∈ sUnknown, ((L j + μ j) / 2) • (xStar - xStar_j j) := by
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
    rfl
  have hsum_r' : ∑ k ∈ s', r' k =
      ∑ j ∈ sUnknown, ((L j - μ j) / 2) * ‖xStar - xStar_j j‖ := by
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
    simp [r']
  have hineq_iff : ‖∑ k ∈ s', c' k‖ ≤ ∑ k ∈ s', r' k ↔
      ‖(2 : ℝ) • G + ∑ j ∈ sUnknown, (L j + μ j) • (xStar - xStar_j j)‖ ≤
        ∑ j ∈ sUnknown, (L j - μ j) * ‖xStar - xStar_j j‖ := by
    rw [hsum_c', hsum_r']
    have hc : (2 : ℝ) • G + ∑ j ∈ sUnknown, (L j + μ j) • (xStar - xStar_j j) =
        (2 : ℝ) • (G + ∑ j ∈ sUnknown, ((L j + μ j) / 2) • (xStar - xStar_j j)) := by
      have hsum : ∑ j ∈ sUnknown, (L j + μ j) • (xStar - xStar_j j) =
          ∑ j ∈ sUnknown, (2 : ℝ) • (((L j + μ j) / 2) • (xStar - xStar_j j)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ two_ne_zero]
      rw [smul_add, hsum, ← Finset.smul_sum]
    have hr : ∑ j ∈ sUnknown, (L j - μ j) * ‖xStar - xStar_j j‖ =
        (2 : ℝ) * ∑ j ∈ sUnknown, ((L j - μ j) / 2) * ‖xStar - xStar_j j‖ := by
      rw [Finset.mul_sum (a := (2 : ℝ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hc, hr, norm_smul, Real.norm_ofNat]
    constructor <;> intro h <;> linarith
  rw [← hineq_iff, ← hball]
  constructor
  · rintro ⟨fUnknown, hfU, hmin⟩
    obtain ⟨⟨uU, huU_conv, huU_cont, huU_eq⟩, hsub_sum⟩ :=
      smooth_sum_real_and_subdifferential sUnknown
        (fun j hj ↦ (hfU j hj).toIsSmoothStronglyConvex) hL_nn xStar
    have hfRest : IsSmoothStronglyConvex 0 ⊤ (fun x ↦ ∑ j ∈ sUnknown, fUnknown j x) := by
      have hfun : (fun x ↦ ∑ j ∈ sUnknown, fUnknown j x) = fun x ↦ (uU x : EReal) :=
        funext huU_eq
      exact hfun ▸ isSmoothStronglyConvex_top_of_convexOn_continuous huU_conv huU_cont
    have hmem_neg := (isMinOn_known_diff_add_iff hfKnown hfKnown_fin hfKnown_diff
      hfRest hfKnown_grad).1 hmin
    obtain ⟨g, hg, hsum_g⟩ := (hsub_sum (-G)).1 hmem_neg
    refine ⟨Option.elim' G g, ?_, ?_⟩
    · rintro (_ | j) hk
      · simp [c', r']
      · simp only [s', Finset.mem_insert, Option.some.injEq, Finset.mem_image, exists_eq_right,
          reduceCtorEq, false_or] at hk
        exact (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
          (hμ j hk) (hμL j hk) xStar (xStar_j j) (g j)).1 ⟨fUnknown j, hfU j hk, hg j hk⟩
    · rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
      change G + ∑ j ∈ sUnknown, g j = 0
      rw [hsum_g, add_neg_cancel]
  · rintro ⟨g', hg', hsum_g'⟩
    have hg'_none : g' none = G := by
      have h0 := hg' none (Finset.mem_insert_self none _)
      simp only [c', r', Option.elim'_none, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0
    have hsum_g : ∑ j ∈ sUnknown, g' (some j) = -G := by
      rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h),
        hg'_none] at hsum_g'
      exact eq_neg_of_add_eq_zero_right hsum_g'
    have hex : ∀ j ∈ sUnknown, ∃ φ : H → EReal,
        IsSmoothStronglyConvexMin (μ j) (L j : WithTop ℝ) (xStar_j j) φ ∧
          g' (some j) ∈ TauCeti.subdifferential (innerₗ H) φ xStar := by
      intro j hj
      have hj_mem : some j ∈ s' :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hj)
      exact (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
        (hμ j hj) (hμL j hj) xStar (xStar_j j) (g' (some j))).2 (hg' (some j) hj_mem)
    let fUnknown : ιUnknown → H → EReal := fun j ↦
      if hj : j ∈ sUnknown then (hex j hj).choose else fun _ ↦ 0
    have hfU : ∀ j ∈ sUnknown,
        IsSmoothStronglyConvexMin (μ j) (L j : WithTop ℝ) (xStar_j j) (fUnknown j) :=
      fun j hj ↦ by dsimp only [fUnknown]; split_ifs; exact (hex j hj).choose_spec.1
    have hg_sub : ∀ j ∈ sUnknown,
        g' (some j) ∈ TauCeti.subdifferential (innerₗ H) (fUnknown j) xStar :=
      fun j hj ↦ by dsimp only [fUnknown]; split_ifs; exact (hex j hj).choose_spec.2
    obtain ⟨⟨uU, huU_conv, huU_cont, huU_eq⟩, hsub_sum⟩ :=
      smooth_sum_real_and_subdifferential sUnknown
        (fun j hj ↦ (hfU j hj).toIsSmoothStronglyConvex) hL_nn xStar
    have hfRest : IsSmoothStronglyConvex 0 ⊤ (fun x ↦ ∑ j ∈ sUnknown, fUnknown j x) := by
      have hfun : (fun x ↦ ∑ j ∈ sUnknown, fUnknown j x) = fun x ↦ (uU x : EReal) :=
        funext huU_eq
      exact hfun ▸ isSmoothStronglyConvex_top_of_convexOn_continuous huU_conv huU_cont
    refine ⟨fUnknown, hfU, (isMinOn_known_diff_add_iff hfKnown hfKnown_fin hfKnown_diff
      hfRest hfKnown_grad).2 ?_⟩
    exact (hsub_sum (-G)).2 ⟨fun j ↦ g' (some j), hg_sub, hsum_g⟩

/-- **Corollary 4.4 (unlabelled Corollary, lines 674–683)**: characterization of global minimizers
of `(∑ i ∈ sKnown, fKnown i) + (∑ j ∈ sUnknown, fUnknown j) + fLast` with known differentiable
convex `fKnown i`, unknown smooth strongly convex `fUnknown j`, and one unknown nonsmooth
`fLast ∈ IsSmoothStronglyConvexMin μLast ⊤ xStarLast`. -/
theorem cor_4_4_known_smooth_and_one_nonsmooth
    {H ιKnown ιUnknown : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {sKnown : Finset ιKnown} {fKnown : ιKnown → H → EReal} {gradKnown : ιKnown → H}
    (hfKnown : ∀ i ∈ sKnown, IsSmoothStronglyConvex 0 ⊤ (fKnown i))
    (hfKnown_fin : ∀ i ∈ sKnown, ∀ x : H, fKnown i x ≠ ⊤)
    (hfKnown_diff : ∀ i ∈ sKnown, Differentiable ℝ (fun x ↦ (fKnown i x).toReal))
    {sUnknown : Finset ιUnknown} {μ L : ιUnknown → ℝ}
    (hμ : ∀ j ∈ sUnknown, 0 ≤ μ j) (hμL : ∀ j ∈ sUnknown, μ j < L j)
    {μLast : ℝ} (hμLast : 0 ≤ μLast) (xStar_j : ιUnknown → H) (xStarLast xStar : H)
    (hfKnown_grad : ∀ i ∈ sKnown,
      HasFDerivAt (fun x ↦ (fKnown i x).toReal) (innerSL ℝ (gradKnown i)) xStar) :
    (∃ (fUnknown : ιUnknown → H → EReal) (fLast : H → EReal),
      (∀ j ∈ sUnknown,
        IsSmoothStronglyConvexMin (μ j) (L j : WithTop ℝ) (xStar_j j) (fUnknown j)) ∧
      IsSmoothStronglyConvexMin μLast ⊤ xStarLast fLast ∧
      IsMinOn (fun x ↦ (∑ i ∈ sKnown, fKnown i x) +
        (∑ j ∈ sUnknown, fUnknown j x) + fLast x) Set.univ xStar) ↔
    μLast * ‖xStar - xStarLast‖ ^ 2 +
        (∑ i ∈ sKnown, ⟪gradKnown i, xStar - xStarLast⟫_ℝ) +
        (∑ j ∈ sUnknown, ((L j + μ j) / 2) * ⟪xStar - xStar_j j, xStar - xStarLast⟫_ℝ) ≤
      ∑ j ∈ sUnknown, ((L j - μ j) / 2) * ‖xStar - xStar_j j‖ * ‖xStar - xStarLast‖ := by
  classical
  have hL_nn : ∀ j ∈ sUnknown, 0 ≤ L j := fun j hj ↦ (hμ j hj).trans (hμL j hj).le
  set G : H := ∑ i ∈ sKnown, gradKnown i
  let s' : Finset (Option ιUnknown) := insert none (sUnknown.image some)
  let c' : Option ιUnknown → H :=
    Option.elim' G (fun j ↦ ((L j + μ j) / 2) • (xStar - xStar_j j))
  let r' : Option ιUnknown → ℝ :=
    Option.elim' 0 (fun j ↦ ((L j - μ j) / 2) * ‖xStar - xStar_j j‖)
  have hr' : ∀ k ∈ s', 0 ≤ r' k := by
    rintro (_ | j) hk
    · exact le_rfl
    · simp only [s', Finset.mem_insert, Option.some.injEq, Finset.mem_image, exists_eq_right,
        reduceCtorEq, false_or] at hk
      exact mul_nonneg (div_nonneg (sub_nonneg.2 (hμL j hk).le) (by norm_num)) (norm_nonneg _)
  have hhs := exists_ball_sum_halfspace_iff (c := c') hr'
    (xStar - xStarLast) (μLast * ‖xStar - xStarLast‖ ^ 2)
  have hnone_not_mem : (none : Option ιUnknown) ∉ sUnknown.image some := by
    simp
  have halg : μLast * ‖xStar - xStarLast‖ ^ 2 + ⟪∑ k ∈ s', c' k, xStar - xStarLast⟫_ℝ =
      μLast * ‖xStar - xStarLast‖ ^ 2 +
        (∑ i ∈ sKnown, ⟪gradKnown i, xStar - xStarLast⟫_ℝ) +
        (∑ j ∈ sUnknown, ((L j + μ j) / 2) * ⟪xStar - xStar_j j, xStar - xStarLast⟫_ℝ) := by
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
    change μLast * ‖xStar - xStarLast‖ ^ 2 +
        ⟪G + ∑ j ∈ sUnknown, ((L j + μ j) / 2) • (xStar - xStar_j j), xStar - xStarLast⟫_ℝ = _
    rw [inner_add_left, sum_inner, sum_inner]
    simp_rw [real_inner_smul_left]
    ring
  have hrhs_alg : (∑ k ∈ s', r' k) * ‖xStar - xStarLast‖ =
      ∑ j ∈ sUnknown, ((L j - μ j) / 2) * ‖xStar - xStar_j j‖ * ‖xStar - xStarLast‖ := by
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
    change (0 + ∑ j ∈ sUnknown, ((L j - μ j) / 2) * ‖xStar - xStar_j j‖) *
        ‖xStar - xStarLast‖ = _
    rw [zero_add]
    exact Finset.sum_mul _ _ _
  rw [halg, hrhs_alg] at hhs
  rw [← hhs]
  obtain ⟨_, _, huK_eq⟩ := known_sum_real_props sKnown hfKnown hfKnown_fin hfKnown_diff
  have hassoc : ∀ (fUnknown : ιUnknown → H → EReal) (fLast : H → EReal),
      (∀ j ∈ sUnknown, IsSmoothStronglyConvex (μ j) (L j : WithTop ℝ) (fUnknown j)) →
      IsSmoothStronglyConvex μLast ⊤ fLast →
      (fun x ↦ (∑ i ∈ sKnown, fKnown i x) + (∑ j ∈ sUnknown, fUnknown j x) + fLast x) =
        fun x ↦ (∑ i ∈ sKnown, fKnown i x) + ((∑ j ∈ sUnknown, fUnknown j x) + fLast x) := by
    intro fUnknown fLast hfU hfLast
    obtain ⟨⟨uU, _, _, huU_eq⟩, _⟩ :=
      smooth_sum_real_and_subdifferential sUnknown hfU hL_nn xStar
    ext x
    rw [huK_eq x, huU_eq x]
    induction hx : fLast x with
    | bot => exact absurd hx (hfLast.ne_bot x)
    | top =>
      rw [← EReal.coe_add, EReal.coe_add_top, EReal.coe_add_top, EReal.coe_add_top]
    | coe v =>
      simp only [← EReal.coe_add, add_assoc]
  constructor
  · rintro ⟨fUnknown, fLast, hfU, hfLast, hmin⟩
    rw [hassoc fUnknown fLast (fun j hj ↦ (hfU j hj).toIsSmoothStronglyConvex)
      hfLast.toIsSmoothStronglyConvex] at hmin
    obtain ⟨⟨uU, huU_conv, huU_cont, huU_eq⟩, hsub_sum⟩ :=
      smooth_sum_real_and_subdifferential sUnknown
        (fun j hj ↦ (hfU j hj).toIsSmoothStronglyConvex) hL_nn xStar
    have hrest_fun : (fun x ↦ (∑ j ∈ sUnknown, fUnknown j x) + fLast x) =
        fun x ↦ (uU x : EReal) + fLast x :=
      funext fun x ↦ by rw [huU_eq x]
    have hfRest : IsSmoothStronglyConvex 0 ⊤
        (fun x ↦ (∑ j ∈ sUnknown, fUnknown j x) + fLast x) :=
      hrest_fun ▸ isSmoothStronglyConvex_coe_add_top huU_conv huU_cont
        hfLast.toIsSmoothStronglyConvex
    have hmem_neg := (isMinOn_known_diff_add_iff hfKnown hfKnown_fin hfKnown_diff
      hfRest hfKnown_grad).1 hmin
    have huU_g0 := TauCeti.inGamma0_coe_of_convexOn huU_conv huU_cont
    obtain ⟨x₀, hx₀⟩ := hfLast.exists_ne_top
    have hqual : ∃ z₀ : H, fLast z₀ ≠ ⊤ ∧ (uU z₀ : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (uU w : EReal) ≤ M :=
      ⟨x₀, hx₀, EReal.coe_ne_top (uU x₀), uU x₀ + 1,
        (huU_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (uU x₀)))).mono
          fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
    have hadd_sub := TauCeti.subdifferential_innerₗ_add_eq
      hfLast.convex_epigraph huU_g0.convex_epigraph hfLast.ne_bot
      (fun w ↦ EReal.coe_ne_bot (uU w)) hqual xStar
    have hcomm : (fun x ↦ (∑ j ∈ sUnknown, fUnknown j x) + fLast x) =
        fLast + fun x ↦ (uU x : EReal) := by
      ext x
      rw [Pi.add_apply, huU_eq x, add_comm]
    rw [hcomm, hadd_sub, Set.mem_add] at hmem_neg
    rcases hmem_neg with ⟨zLast, hzLast, yU, hyU, hsum_zy⟩
    have hyU' : yU ∈ TauCeti.subdifferential (innerₗ H)
        (fun x ↦ ∑ j ∈ sUnknown, fUnknown j x) xStar := by
      simpa only [huU_eq] using hyU
    obtain ⟨g, hg, rfl⟩ := (hsub_sum yU).1 hyU'
    have hzLast_eq : zLast = -(G + ∑ j ∈ sUnknown, g j) := by
      have h1 : zLast = -G - ∑ j ∈ sUnknown, g j := eq_sub_of_add_eq hsum_zy
      rw [h1]
      abel
    refine ⟨Option.elim' G g, ?_, ?_⟩
    · rintro (_ | j) hk
      · simp [c', r']
      · simp only [s', Finset.mem_insert, Option.some.injEq, Finset.mem_image, exists_eq_right,
          reduceCtorEq, false_or] at hk
        exact (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
          (hμ j hk) (hμL j hk) xStar (xStar_j j) (g j)).1 ⟨fUnknown j, hfU j hk, hg j hk⟩
    · rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
      change μLast * ‖xStar - xStarLast‖ ^ 2 ≤ ⟪-(G + ∑ j ∈ sUnknown, g j), xStar - xStarLast⟫_ℝ
      rw [← hzLast_eq]
      have hcond := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
        hμLast (WithTop.coe_lt_top μLast) xStar xStarLast zLast).1 ⟨fLast, hfLast, hzLast⟩
      simpa only [interpolableMinCond_top_iff] using hcond
  · rintro ⟨g', hg', hgLast⟩
    have hg'_none : g' none = G := by
      have h0 := hg' none (Finset.mem_insert_self none _)
      simp only [c', r', Option.elim'_none, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h),
      hg'_none] at hgLast
    change μLast * ‖xStar - xStarLast‖ ^ 2 ≤
      ⟪-(G + ∑ j ∈ sUnknown, g' (some j)), xStar - xStarLast⟫_ℝ at hgLast
    have hex : ∀ j ∈ sUnknown, ∃ φ : H → EReal,
        IsSmoothStronglyConvexMin (μ j) (L j : WithTop ℝ) (xStar_j j) φ ∧
          g' (some j) ∈ TauCeti.subdifferential (innerₗ H) φ xStar := by
      intro j hj
      have hj_mem : some j ∈ s' :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hj)
      exact (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
        (hμ j hj) (hμL j hj) xStar (xStar_j j) (g' (some j))).2 (hg' (some j) hj_mem)
    have hexLast : ∃ φLast : H → EReal,
        IsSmoothStronglyConvexMin μLast ⊤ xStarLast φLast ∧
          -(G + ∑ j ∈ sUnknown, g' (some j)) ∈ TauCeti.subdifferential (innerₗ H) φLast xStar :=
      (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
        hμLast (WithTop.coe_lt_top μLast) xStar xStarLast
        (-(G + ∑ j ∈ sUnknown, g' (some j)))).2 (interpolableMinCond_top_iff.2 hgLast)
    let fUnknown : ιUnknown → H → EReal := fun j ↦
      if hj : j ∈ sUnknown then (hex j hj).choose else fun _ ↦ 0
    have hfU : ∀ j ∈ sUnknown,
        IsSmoothStronglyConvexMin (μ j) (L j : WithTop ℝ) (xStar_j j) (fUnknown j) :=
      fun j hj ↦ by dsimp only [fUnknown]; split_ifs; exact (hex j hj).choose_spec.1
    have hg_sub : ∀ j ∈ sUnknown,
        g' (some j) ∈ TauCeti.subdifferential (innerₗ H) (fUnknown j) xStar :=
      fun j hj ↦ by dsimp only [fUnknown]; split_ifs; exact (hex j hj).choose_spec.2
    obtain ⟨fLast, hfLast, hgLast_sub⟩ := hexLast
    refine ⟨fUnknown, fLast, hfU, hfLast, ?_⟩
    rw [hassoc fUnknown fLast (fun j hj ↦ (hfU j hj).toIsSmoothStronglyConvex)
      hfLast.toIsSmoothStronglyConvex]
    obtain ⟨⟨uU, huU_conv, huU_cont, huU_eq⟩, hsub_sum⟩ :=
      smooth_sum_real_and_subdifferential sUnknown
        (fun j hj ↦ (hfU j hj).toIsSmoothStronglyConvex) hL_nn xStar
    have hrest_fun : (fun x ↦ (∑ j ∈ sUnknown, fUnknown j x) + fLast x) =
        fun x ↦ (uU x : EReal) + fLast x :=
      funext fun x ↦ by rw [huU_eq x]
    have hfRest : IsSmoothStronglyConvex 0 ⊤
        (fun x ↦ (∑ j ∈ sUnknown, fUnknown j x) + fLast x) :=
      hrest_fun ▸ isSmoothStronglyConvex_coe_add_top huU_conv huU_cont
        hfLast.toIsSmoothStronglyConvex
    refine (isMinOn_known_diff_add_iff hfKnown hfKnown_fin hfKnown_diff
      hfRest hfKnown_grad).2 ?_
    have huU_g0 := TauCeti.inGamma0_coe_of_convexOn huU_conv huU_cont
    obtain ⟨x₀, hx₀⟩ := hfLast.exists_ne_top
    have hqual : ∃ z₀ : H, fLast z₀ ≠ ⊤ ∧ (uU z₀ : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (uU w : EReal) ≤ M :=
      ⟨x₀, hx₀, EReal.coe_ne_top (uU x₀), uU x₀ + 1,
        (huU_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (uU x₀)))).mono
          fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
    have hadd_sub := TauCeti.subdifferential_innerₗ_add_eq
      hfLast.convex_epigraph huU_g0.convex_epigraph hfLast.ne_bot
      (fun w ↦ EReal.coe_ne_bot (uU w)) hqual xStar
    have hcomm : (fun x ↦ (∑ j ∈ sUnknown, fUnknown j x) + fLast x) =
        fLast + fun x ↦ (uU x : EReal) := by
      ext x
      rw [Pi.add_apply, huU_eq x, add_comm]
    rw [hcomm, hadd_sub, Set.mem_add]
    have hyU : (∑ j ∈ sUnknown, g' (some j)) ∈ TauCeti.subdifferential (innerₗ H)
        (fun x ↦ (uU x : EReal)) xStar := by
      have h1 := (hsub_sum (∑ j ∈ sUnknown, g' (some j))).2 ⟨fun j ↦ g' (some j), hg_sub, rfl⟩
      simpa only [huU_eq] using h1
    refine ⟨-(G + ∑ j ∈ sUnknown, g' (some j)), hgLast_sub,
      ∑ j ∈ sUnknown, g' (some j), hyU, ?_⟩
    abel

end KnownFunctions

end Papers.arxiv_2403_05467

end
