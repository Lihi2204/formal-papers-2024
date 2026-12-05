module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01101.RadialIdentities

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Affine Hardy-Poincaré Inequalities (`arXiv:2402.01101v1`, Section 5)

Formalizes the affine Hardy-Poincaré inequalities from Section 5 of Wang and Chang, *Some Hardy
and Rellich type inequalities for affine connections* (`arXiv:2402.01101v1`):
* `thm9_le` and `thm9_ge`: single-weight $L^p$ affine Hardy-Poincaré inequalities, with the
  corrected exponential weight
  $V^{\tau+\lambda-\mu}$ on both sides.
* `thm5` and `thm5_drop_remainder`: two-weight $L^p$ affine Hardy-Poincaré inequality with
  remainder term, plus the remainder-dropped form under
  $\langle\nabla^D\rho, \nabla^D a\rangle \geq 0$.

## Formalization Notes

- `thm9` (`\label{01Sec2thm9-1}` and `\label{01Sec2thm9-2}` in `main.tex:1092,1099`) prints
  $V^{\tau+(1-2p)(\mu-\lambda)}$ on the left-hand side and $V^{\tau+\mu-\lambda}$ on the
  right-hand side; both sides carry the weight $V^{\tau+\lambda-\mu}$.
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

section ContinuityAndPointwiseHelpers

private lemma continuous_hasCompactSupport_mul_of_tsupport_subset
    {M : Type*} [TopologicalSpace M] {Ω : Set M} (hΩ : IsOpen Ω)
    {f g : M → ℝ} (hf : ContinuousOn f Ω) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgsupp : tsupport g ⊆ Ω) :
    Continuous (fun x ↦ f x * g x) ∧ HasCompactSupport (fun x ↦ f x * g x) := by
  have hcont := continuous_mul_of_tsupport_subset hΩ hf hg hgsupp
  have hsub : tsupport (fun x ↦ f x * g x) ⊆ tsupport g :=
    closure_minimal (fun x hx ↦ subset_tsupport g fun h0 ↦ hx (by simp [h0]))
      (isClosed_tsupport g)
  exact ⟨hcont, hgc.of_isClosed_subset (isClosed_tsupport _) hsub⟩

private lemma continuous_hasCompactSupport_abs_rpow_of_phi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {φ : M → ℝ} (p : ℝ) (hp : 0 < p) (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφc : HasCompactSupport φ) {Ω : Set M} (hφsupp : tsupport φ ⊆ Ω) :
    Continuous (fun x ↦ |φ x| ^ p) ∧ HasCompactSupport (fun x ↦ |φ x| ^ p) ∧
      tsupport (fun x ↦ |φ x| ^ p) ⊆ Ω := by
  have hcont : Continuous (fun x ↦ |φ x| ^ p) :=
    hφ.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le
  have hsupp : tsupport (fun x ↦ |φ x| ^ p) ⊆ tsupport φ :=
    closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ by
      simp [h0, Real.zero_rpow hp.ne'] at hx) (isClosed_tsupport φ)
  exact ⟨hcont, hasCompactSupport_abs_rpow hp.ne' hφc, hsupp.trans hφsupp⟩

private lemma continuous_hasCompactSupport_inner_affineGrad
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ω) :
    Continuous (fun x ↦ inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)) ∧
      HasCompactSupport
        (fun x ↦ inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)) ∧
      tsupport (fun x ↦ inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)) ⊆ Ω := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hgρ := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hρ
  have hgφ := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hφ.contMDiffOn
  have hon := hgρ.inner_bundle hgφ
  have hcont : Continuous
      (fun x ↦ inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hon.continuousAt (hΩ.mem_nhds (hφsupp hx))
    · have hev : (fun y ↦ inner ℝ (affineGrad I lam mu u ρ y) (affineGrad I lam mu u φ y)) =ᶠ[𝓝 x]
          0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        simp [affineGrad_eq_zero_of_notMem_tsupport lam mu u hy]
      exact continuousAt_const.congr hev.symm
  have hsupp : tsupport
      (fun x ↦ inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)) ⊆
      tsupport φ := by
    refine closure_minimal (fun x hx ↦ by_contra fun hn ↦ ?_) (isClosed_tsupport φ)
    exact hx (by simp [affineGrad_eq_zero_of_notMem_tsupport lam mu u hn])
  exact ⟨hcont, hφc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hφsupp⟩

private lemma a_rpow_abs_phi_rpow_nonneg
    {M : Type*} [TopologicalSpace M] {Ω : Set M} {a ρ φ w : M → ℝ}
    (s p : ℝ) (hp : 0 < p) (ha0 : ∀ x ∈ Ω, 0 ≤ a x) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hw : ∀ x, 0 < w x) (hφsupp : tsupport φ ⊆ Ω) (x : M) :
    0 ≤ a x * ρ x ^ s * |φ x| ^ p * w x := by
  by_cases hx : x ∈ Ω
  · exact mul_nonneg (mul_nonneg (mul_nonneg (ha0 x hx)
      (Real.rpow_pos_of_pos (hρpos x hx) _).le) (Real.rpow_nonneg (abs_nonneg _) _)) (hw x).le
  · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
    simp [h0, Real.zero_rpow hp.ne']

private lemma a_rpow_abs_inner_rpow_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (lam mu s p : ℝ) {Ω : Set M} {u a ρ φ w : M → ℝ} (hp : 0 < p)
    (ha0 : ∀ x ∈ Ω, 0 ≤ a x) (hρpos : ∀ x ∈ Ω, 0 < ρ x) (hw : ∀ x, 0 < w x)
    (hφsupp : tsupport φ ⊆ Ω) (x : M) :
    0 ≤ a x * ρ x ^ s * |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
      w x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  by_cases hx : x ∈ Ω
  · exact mul_nonneg (mul_nonneg (mul_nonneg (ha0 x hx)
      (Real.rpow_pos_of_pos (hρpos x hx) _).le) (Real.rpow_nonneg (abs_nonneg _) _)) (hw x).le
  · have h0 : affineGrad I lam mu u φ x = 0 :=
      affineGrad_eq_zero_of_notMem_tsupport lam mu u fun h ↦ hx (hφsupp h)
    simp [h0, Real.zero_rpow hp.ne']

end ContinuityAndPointwiseHelpers

section HolderAndYoungHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma weighted_hp_holder_le (lam mu α p : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u a ρ φ : M → ℝ} (hp : 1 < p) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (ha : ContinuousOn a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω)
    (hρpos : ∀ x ∈ Ω, 0 < ρ x) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, a x * ρ x ^ (α + 1) * |φ x| ^ (p - 1) *
        |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      (∫ x, a x * ρ x ^ α * |φ x| ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) ^ ((p - 1) / p) *
        (∫ x, a x * ρ x ^ (α + p) *
            |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
            Real.exp ((affineTau E lam mu + lam - mu) * u x)
            ∂TauCeti.riemannianVolume I M) ^ (1 / p) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  let w : M → ℝ := fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)
  let p' : ℝ := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpconj : p'.HolderConjugate p :=
    { inv_add_inv_eq_inv := by dsimp [p']; field_simp [hp0.ne', hp1.ne']; ring
      left_pos := div_pos hp0 hp1
      right_pos := hp0 }
  let fBase : M → ℝ := fun x ↦ a x * ρ x ^ α * |φ x| ^ p * w x
  let gBase : M → ℝ := fun x ↦ a x * ρ x ^ (α + p) *
    |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p * w x
  let f : M → ℝ := fun x ↦ fBase x ^ ((p - 1) / p)
  let g : M → ℝ := fun x ↦ gBase x ^ (1 / p)
  have hw_pos : ∀ x, 0 < w x := fun x ↦ Real.exp_pos _
  have hw_cont : ContinuousOn w Ω :=
    (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
  have hfBase_nn : ∀ x, 0 ≤ fBase x :=
    a_rpow_abs_phi_rpow_nonneg α p hp0 ha0 hρpos hw_pos hφsupp
  have hgBase_nn : ∀ x, 0 ≤ gBase x :=
    a_rpow_abs_inner_rpow_nonneg I lam mu (α + p) p hp0 ha0 hρpos hw_pos hφsupp
  have hfBase_cs : Continuous fBase ∧ HasCompactSupport fBase := by
    obtain ⟨habs_c, habs_cs, habs_supp⟩ :=
      continuous_hasCompactSupport_abs_rpow_of_phi p hp0 hφ hφc hφsupp
    have hρa : ContinuousOn (fun x ↦ a x * ρ x ^ α * w x) Ω :=
      (ha.mul (contMDiffOn_rpow_of_ne α hρ fun x hx ↦ (hρpos x hx).ne').continuousOn).mul hw_cont
    have heq : fBase = fun x ↦ (a x * ρ x ^ α * w x) * |φ x| ^ p := by
      funext x; dsimp [fBase]; ring
    rw [heq]
    exact continuous_hasCompactSupport_mul_of_tsupport_subset hΩ hρa habs_c habs_cs habs_supp
  have hgBase_cs : Continuous gBase ∧ HasCompactSupport gBase := by
    obtain ⟨hinn_c, hinn_cs, hinn_supp⟩ :=
      continuous_hasCompactSupport_inner_affineGrad lam mu hΩ hu hρ hφ hφc hφsupp
    have hp_c : Continuous (fun x ↦
        |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p) :=
      hinn_c.abs.rpow_const fun _ ↦ Or.inr hp0.le
    have hp_supp : tsupport (fun x ↦
        |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p) ⊆
        tsupport (fun x ↦ inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)) :=
      closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ by
        simp [h0, Real.zero_rpow hp0.ne'] at hx) (isClosed_tsupport _)
    have hp_cs : HasCompactSupport (fun x ↦
        |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p) :=
      hinn_cs.of_isClosed_subset (isClosed_tsupport _) hp_supp
    have hρa : ContinuousOn (fun x ↦ a x * ρ x ^ (α + p) * w x) Ω :=
      (ha.mul (contMDiffOn_rpow_of_ne (α + p) hρ fun x hx ↦
        (hρpos x hx).ne').continuousOn).mul hw_cont
    have heq : gBase = fun x ↦ (a x * ρ x ^ (α + p) * w x) *
        |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p := by
      funext x; dsimp [gBase]; ring
    rw [heq]
    exact continuous_hasCompactSupport_mul_of_tsupport_subset hΩ hρa hp_c hp_cs
      (hp_supp.trans hinn_supp)
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ ((p - 1) / p)) hfBase_cs.2
      (Real.zero_rpow (div_pos hp1 hp0).ne')
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ (1 / p)) hgBase_cs.2
      (Real.zero_rpow (one_div_pos.mpr hp0).ne')
  have hf_mem : MemLp f (ENNReal.ofReal p') μ :=
    (hfBase_cs.1.rpow_const fun _ ↦ Or.inr (div_pos hp1 hp0).le).memLp_of_hasCompactSupport hf_cs
  have hg_mem : MemLp g (ENNReal.ofReal p) μ :=
    (hgBase_cs.1.rpow_const fun _ ↦
      Or.inr (one_div_pos.mpr hp0).le).memLp_of_hasCompactSupport hg_cs
  have hf0 : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hfBase_nn x) _
  have hg0 : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hgBase_nn x) _
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpconj hf0 hg0 hf_mem hg_mem
  have hfg_eq : (fun x ↦ f x * g x) = fun x ↦ a x * ρ x ^ (α + 1) * |φ x| ^ (p - 1) *
      |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| * w x := by
    funext x
    by_cases hx : x ∈ Ω
    · have hax := ha0 x hx
      have hρx := hρpos x hx
      have hp1p : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
      have hpow_phi : (|φ x| ^ p) ^ ((p - 1) / p) = |φ x| ^ (p - 1) := by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp [hp0.ne']
      have hpow_inn : (|inner ℝ (affineGrad I lam mu u ρ x)
          (affineGrad I lam mu u φ x)| ^ p) ^ (1 / p) =
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hpow_a : a x ^ ((p - 1) / p) * a x ^ (1 / p) = a x := by
        rw [← Real.rpow_add' hax (by rw [hp1p]; exact one_ne_zero), hp1p, Real.rpow_one]
      have hpow_ρ : (ρ x ^ α) ^ ((p - 1) / p) * (ρ x ^ (α + p)) ^ (1 / p) = ρ x ^ (α + 1) := by
        rw [← Real.rpow_mul hρx.le, ← Real.rpow_mul hρx.le, ← Real.rpow_add hρx]
        congr 1; field_simp [hp0.ne']; ring
      have hpow_w : w x ^ ((p - 1) / p) * w x ^ (1 / p) = w x := by
        rw [← Real.rpow_add (hw_pos x), hp1p, Real.rpow_one]
      dsimp [f, g, fBase, gBase]
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hax (Real.rpow_pos_of_pos hρx _).le)
          (Real.rpow_nonneg (abs_nonneg _) _)) (hw_pos x).le,
        Real.mul_rpow (mul_nonneg hax (Real.rpow_pos_of_pos hρx _).le)
          (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow hax (Real.rpow_pos_of_pos hρx _).le,
        Real.mul_rpow (mul_nonneg (mul_nonneg hax (Real.rpow_pos_of_pos hρx _).le)
          (Real.rpow_nonneg (abs_nonneg _) _)) (hw_pos x).le,
        Real.mul_rpow (mul_nonneg hax (Real.rpow_pos_of_pos hρx _).le)
          (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow hax (Real.rpow_pos_of_pos hρx _).le, hpow_phi, hpow_inn]
      calc (a x ^ ((p - 1) / p) * (ρ x ^ α) ^ ((p - 1) / p) * |φ x| ^ (p - 1) *
              w x ^ ((p - 1) / p)) *
            (a x ^ (1 / p) * (ρ x ^ (α + p)) ^ (1 / p) *
              |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| * w x ^ (1 / p))
          = (a x ^ ((p - 1) / p) * a x ^ (1 / p)) *
              ((ρ x ^ α) ^ ((p - 1) / p) * (ρ x ^ (α + p)) ^ (1 / p)) * |φ x| ^ (p - 1) *
              |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| *
              (w x ^ ((p - 1) / p) * w x ^ (1 / p)) := by ring
        _ = _ := by rw [hpow_a, hpow_ρ, hpow_w]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      have hg0x : affineGrad I lam mu u φ x = 0 :=
        affineGrad_eq_zero_of_notMem_tsupport lam mu u fun h ↦ hx (hφsupp h)
      simp [f, g, fBase, gBase, h0, hg0x, Real.zero_rpow hp0.ne', Real.zero_rpow hp1.ne',
        Real.zero_rpow (div_pos hp1 hp0).ne']
  have hf_pow : (fun x ↦ f x ^ p') = fBase := by
    funext x; dsimp [f]
    rw [← Real.rpow_mul (hfBase_nn x)]
    have hexp : (p - 1) / p * p' = 1 := by dsimp [p']; field_simp [hp0.ne', hp1.ne']
    rw [hexp, Real.rpow_one]
  have hg_pow : (fun x ↦ g x ^ p) = gBase := by
    funext x; dsimp [g]
    rw [← Real.rpow_mul (hgBase_nn x), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h1p' : 1 / p' = (p - 1) / p := by dsimp [p']; field_simp [hp0.ne', hp1.ne']
  rw [hfg_eq, hf_pow, hg_pow, h1p'] at hhold
  exact hhold

private lemma young_scale_step {p K I R J : ℝ} (hp : 1 < p) (hK : 0 < K)
    (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hineq : K * I + R ≤ p * I ^ ((p - 1) / p) * J ^ (1 / p)) :
    (K / p) ^ p * I + (K / p) ^ (p - 1) * R ≤ J := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hKp : 0 < K / p := div_pos hK hp0
  have hpK : 0 < p / K := div_pos hp0 hK
  have hKp_prod : K / p * (p / K) = 1 := by field_simp [hK.ne', hp0.ne']
  have hy := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (p - 1) / p) (w₂ := 1 / p) (p₁ := (K / p) * I) (p₂ := (p / K) ^ (p - 1) * J)
    (div_pos hp1 hp0).le (one_div_pos.mpr hp0).le
    (mul_nonneg hKp.le hI) (mul_nonneg (Real.rpow_pos_of_pos hpK _).le hJ)
    (by field_simp [hp0.ne']; ring)
  have hprod : ((K / p) * I) ^ ((p - 1) / p) * ((p / K) ^ (p - 1) * J) ^ (1 / p) =
      I ^ ((p - 1) / p) * J ^ (1 / p) := by
    rw [Real.mul_rpow hKp.le hI, Real.mul_rpow (Real.rpow_pos_of_pos hpK _).le hJ,
      ← Real.rpow_mul hpK.le]
    have hmul1 : (p - 1) * (1 / p) = (p - 1) / p := by ring
    have hcanc : (K / p) ^ ((p - 1) / p) * (p / K) ^ ((p - 1) / p) = 1 := by
      rw [← Real.mul_rpow hKp.le hpK.le, hKp_prod, Real.one_rpow]
    rw [hmul1]
    calc (K / p) ^ ((p - 1) / p) * I ^ ((p - 1) / p) *
          ((p / K) ^ ((p - 1) / p) * J ^ (1 / p))
        = ((K / p) ^ ((p - 1) / p) * (p / K) ^ ((p - 1) / p)) *
            (I ^ ((p - 1) / p) * J ^ (1 / p)) := by ring
      _ = I ^ ((p - 1) / p) * J ^ (1 / p) := by rw [hcanc, one_mul]
  rw [hprod] at hy
  have hmul_p := mul_le_mul_of_nonneg_left hy hp0.le
  have hrhs_p : p * ((p - 1) / p * (K / p * I) + 1 / p * ((p / K) ^ (p - 1) * J)) =
      (p - 1) * (K / p) * I + (p / K) ^ (p - 1) * J := by
    field_simp [hp0.ne']
  rw [hrhs_p] at hmul_p
  have hcomb : K * I + R ≤ (p - 1) * (K / p) * I + (p / K) ^ (p - 1) * J :=
    hineq.trans (by simpa [mul_assoc] using hmul_p)
  have hsub : (K / p) * I + R ≤ (p / K) ^ (p - 1) * J := by
    have hdiff : K * I - (p - 1) * (K / p) * I = (K / p) * I := by
      field_simp [hp0.ne']; ring
    linarith
  have hscale := mul_le_mul_of_nonneg_left hsub (Real.rpow_pos_of_pos hKp (p - 1)).le
  have hlhs_sc : (K / p) ^ (p - 1) * ((K / p) * I + R) =
      (K / p) ^ p * I + (K / p) ^ (p - 1) * R := by
    have hpow : (K / p) ^ (p - 1) * (K / p) = (K / p) ^ p := by
      nth_rw 2 [← Real.rpow_one (K / p)]
      rw [← Real.rpow_add hKp]
      congr 1; ring
    calc (K / p) ^ (p - 1) * ((K / p) * I + R)
        = ((K / p) ^ (p - 1) * (K / p)) * I + (K / p) ^ (p - 1) * R := by ring
      _ = (K / p) ^ p * I + (K / p) ^ (p - 1) * R := by rw [hpow]
  have hrhs_sc : (K / p) ^ (p - 1) * ((p / K) ^ (p - 1) * J) = J := by
    rw [← mul_assoc, ← Real.mul_rpow hKp.le hpK.le, hKp_prod, Real.one_rpow, one_mul]
  rwa [hlhs_sc, hrhs_sc] at hscale

end HolderAndYoungHelpers

section WeakToHardyPoincareHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma abs_integral_a_rpow_mgradient_abs_rpow_le (lam mu α p : ℝ) {Ω : Set M}
    (hΩ : IsOpen Ω) {u a ρ φ : M → ℝ} (hp : 1 < p) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    |∫ x, a x * ρ x ^ (α + 1) *
        inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x)
          (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M| ≤
      p * ∫ x, a x * ρ x ^ (α + 1) * |φ x| ^ (p - 1) *
        |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨_, hcs_abs, hsupp_abs⟩ :=
    continuous_hasCompactSupport_abs_rpow_of_phi p hp0 hφ hφc hφsupp
  have hpt (x : M) :
      ‖a x * ρ x ^ (α + 1) *
          inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x)
            (affineGrad I lam mu u ρ x) *
          Real.exp (affineTau E lam mu * u x)‖ ≤
        p * (a x * ρ x ^ (α + 1) * |φ x| ^ (p - 1) *
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| *
          Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
    by_cases hx : x ∈ Ω
    · have hmg : TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x =
          (p * |φ x| ^ (p - 2) * φ x) • TauCeti.Manifold.mgradient I φ x :=
        mgradient_abs_rpow hp ((hφ x).mdifferentiableAt one_ne_zero)
      have hgrad_rel : TauCeti.Manifold.mgradient I φ x =
          Real.exp ((lam - mu) * u x) • affineGrad I lam mu u φ x := by
        rw [affineGrad_def, smul_smul, ← Real.exp_add]
        have hexp0 : (lam - mu) * u x + (mu - lam) * u x = 0 := by ring
        rw [hexp0, Real.exp_zero, one_smul]
      have hexp : Real.exp ((lam - mu) * u x) * Real.exp (affineTau E lam mu * u x) =
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow_phi : |φ x| ^ (p - 2) * |φ x| = |φ x| ^ (p - 1) := by
        by_cases hφx : φ x = 0
        · simp [hφx, Real.zero_rpow hp1.ne']
        · nth_rw 2 [← Real.rpow_one |φ x|]
          rw [← Real.rpow_add (abs_pos.mpr hφx)]
          congr 1; ring
      rw [Real.norm_eq_abs, hmg, hgrad_rel, real_inner_smul_left, real_inner_smul_left]
      nth_rw 1 [real_inner_comm]
      have hrewrite :
          a x * ρ x ^ (α + 1) * ((p * |φ x| ^ (p - 2) * φ x) * (Real.exp ((lam - mu) * u x) *
            inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x))) *
            Real.exp (affineTau E lam mu * u x) =
          p * a x * ρ x ^ (α + 1) * (|φ x| ^ (p - 2) * φ x) *
            inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x) *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
        rw [← hexp]; ring
      rw [hrewrite]
      simp only [abs_mul, abs_of_pos hp0, abs_of_nonneg (ha0 x hx),
        abs_of_pos (Real.rpow_pos_of_pos (hρpos x hx) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos (Real.exp_pos _)]
      have hre : p * a x * ρ x ^ (α + 1) * (|φ x| ^ (p - 2) * |φ x|) *
            |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) =
          p * (a x * ρ x ^ (α + 1) * |φ x| ^ (p - 1) *
            |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| *
            Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
        rw [hpow_phi]; ring
      exact hre.le
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      have hmg : TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x = 0 :=
        mgradient_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp_abs h)
      simp [h0, hmg, Real.zero_rpow hp1.ne']
  have hint_lhs : Integrable (fun x ↦ a x * ρ x ^ (α + 1) *
      inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x)
        (affineGrad I lam mu u ρ x) *
      Real.exp (affineTau E lam mu * u x)) μ := by
    refine integrable_of_continuousOn_of_eq_zero_outside hcs_abs hΩ hsupp_abs ?_ fun x hx ↦ ?_
    · have hρb : ContinuousOn (fun x ↦ ρ x ^ (α + 1)) Ω :=
        (contMDiffOn_rpow_of_ne (α + 1) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have h1 := continuousOn_mgradient hΩ (contMDiff_abs_rpow hp hφ).contMDiffOn
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hρ
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact ((ha.continuousOn.mul hρb).mul (h1.inner_bundle h2)).mul hexp
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, mul_zero, zero_mul]
  have hint_rhs : Integrable (fun x ↦ p * (a x * ρ x ^ (α + 1) * |φ x| ^ (p - 1) *
      |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| *
      Real.exp ((affineTau E lam mu + lam - mu) * u x))) μ := by
    obtain ⟨hinn_cont, _, _⟩ :=
      continuous_hasCompactSupport_inner_affineGrad lam mu hΩ hu hρ hφ hφc hφsupp
    refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
    · have hρb : ContinuousOn (fun x ↦ ρ x ^ (α + 1)) Ω :=
        (contMDiffOn_rpow_of_ne (α + 1) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have hφb : ContinuousOn (fun x ↦ |φ x| ^ (p - 1)) Ω :=
        (hφ.continuous.abs.rpow_const fun _ ↦ Or.inr hp1.le).continuousOn
      have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul
        ((((ha.continuousOn.mul hρb).mul hφb).mul hinn_cont.abs.continuousOn).mul hexp)
    · simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp1.ne']
  have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.integral_mono hint_lhs.norm hint_rhs hpt)
  rwa [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at h1

private lemma weighted_hp_from_weak_bound (lam mu α p K : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u a ρ φ : M → ℝ} (hp : 1 < p) (hK : 0 < K) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    (hbound : K * ∫ x, a x * ρ x ^ α * |φ x| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        ∫ x, ρ x ^ (α + 1) * |φ x| ^ p *
          inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u a x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      |∫ x, a x * ρ x ^ (α + 1) *
          inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x)
            (affineGrad I lam mu u ρ x) *
          Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M|) :
    (K / p) ^ p * ∫ x, a x * ρ x ^ α * |φ x| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        (K / p) ^ (p - 1) * ∫ x, ρ x ^ (α + 1) * |φ x| ^ p *
          inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u a x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ρ x ^ (α + p) *
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let μ := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs := abs_integral_a_rpow_mgradient_abs_rpow_le lam mu α p hΩ hp hu ha ha0 hρ hρpos
    hφ hφc hφsupp
  have hhold := weighted_hp_holder_le lam mu α p hΩ hp hu ha.continuousOn ha0 hρ hρpos
    hφ hφc hφsupp
  have hineq : K * ∫ x, a x * ρ x ^ α * |φ x| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂μ +
        ∫ x, ρ x ^ (α + 1) * |φ x| ^ p *
          inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u a x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂μ ≤
      p * (∫ x, a x * ρ x ^ α * |φ x| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂μ) ^ ((p - 1) / p) *
        (∫ x, a x * ρ x ^ (α + p) *
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂μ) ^ (1 / p) := by
    have hmul := mul_le_mul_of_nonneg_left hhold hp0.le
    linarith [hbound, habs, hmul]
  have hI_nn : 0 ≤ ∫ x, a x * ρ x ^ α * |φ x| ^ p *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂μ :=
    MeasureTheory.integral_nonneg (a_rpow_abs_phi_rpow_nonneg α p hp0 ha0 hρpos
      (fun _ ↦ Real.exp_pos _) hφsupp)
  have hJ_nn : 0 ≤ ∫ x, a x * ρ x ^ (α + p) *
      |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂μ :=
    MeasureTheory.integral_nonneg (a_rpow_abs_inner_rpow_nonneg I lam mu (α + p) p hp0 ha0 hρpos
      (fun _ ↦ Real.exp_pos _) hφsupp)
  exact young_scale_step hp hK hI_nn hJ_nn hineq

private lemma weighted_hp_const_one (lam mu α p K : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ φ : M → ℝ} (hp : 1 < p) (hK : 0 < K) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    (hbound : K * ∫ x, ρ x ^ α * |φ x| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      |∫ x, ρ x ^ (α + 1) *
          inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x)
            (affineGrad I lam mu u ρ x) *
          Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M|) :
    (K / p) ^ p *
        ∫ x, ρ x ^ α * |φ x| ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ (α + p) *
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hga : ∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  have hres := weighted_hp_from_weak_bound lam mu α p K hΩ hp hK hu
    (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hφ hφc hφsupp
    (by simpa only [one_mul, hga, inner_zero_right, mul_zero, zero_mul,
      MeasureTheory.integral_zero, add_zero] using hbound)
  simpa only [one_mul, hga, inner_zero_right, mul_zero, zero_mul, MeasureTheory.integral_zero,
    add_zero] using hres

end WeakToHardyPoincareHelpers

/-! ### 1. Single-Weight $L^p$ Affine Hardy-Poincaré Inequalities (`thm9`) -/

section Thm9

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Affine $L^p$ Hardy-Poincaré inequality**, subharmonic weight case (`thm9(i)`): when
$\Delta^D \rho \leq \frac{C}{\rho} V^{\lambda-\mu}$, $1 < p$, and
$C + \alpha + 1 < 0$,
$$\left(\frac{|C+\alpha+1|}{p}\right)^p \int_M \rho^\alpha |\phi|^p V^{\tau+\lambda-\mu}\,dv_g
\leq \int_M \rho^{\alpha+p} |\langle\nabla^D\rho, \nabla^D\phi\rangle|^p
V^{\tau+\lambda-\mu}\,dv_g.$$
(Note: the source paper prints $V^{\tau+(1-2p)(\mu-\lambda)}$ on the left-hand side and
$V^{\tau+\mu-\lambda}$ on the right-hand side; both weights are $V^{\tau+\lambda-\mu}$; see
`README.md#formalization-notes`.) -/
theorem thm9_le (lam mu α p C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hp : 1 < p) (hCα : C + α + 1 < 0) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianLe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    (|C + α + 1| / p) ^ p *
        ∫ x, ρ x ^ α * |φ x| ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ (α + p) *
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨_, hηc, hηsupp⟩ :=
    continuous_hasCompactSupport_abs_rpow_of_phi p (zero_lt_one.trans hp) hφ hφc hφsupp
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_le lam mu C (α + 1) hΩ hu
    (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ
    (contMDiff_abs_rpow hp hφ) hηc hηsupp (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hga : ∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  simp only [one_mul, add_sub_cancel_right, hga, inner_zero_left, mul_zero, zero_mul,
    MeasureTheory.integral_zero, add_zero] at hweak
  refine weighted_hp_const_one lam mu α p |C + α + 1| hΩ hp (abs_pos.mpr hCα.ne) hu hρ hρpos
    hφ hφc hφsupp ?_
  have hle := le_abs_self (∫ x, ρ x ^ (α + 1) *
    inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x) (affineGrad I lam mu u ρ x) *
    Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M)
  rw [abs_of_neg hCα]
  linarith [show C + (α + 1) = C + α + 1 by ring]

/-- **Affine $L^p$ Hardy-Poincaré inequality**, superharmonic weight case (`thm9(ii)`): when
$\Delta^D \rho \geq \frac{C}{\rho} V^{\lambda-\mu}$, $1 < p$, and
$C + \alpha + 1 > 0$,
$$\left(\frac{C+\alpha+1}{p}\right)^p \int_M \rho^\alpha |\phi|^p V^{\tau+\lambda-\mu}\,dv_g
\leq \int_M \rho^{\alpha+p} |\langle\nabla^D\rho, \nabla^D\phi\rangle|^p
V^{\tau+\lambda-\mu}\,dv_g.$$
(Note: the source paper prints $V^{\tau+(1-2p)(\mu-\lambda)}$ on the left-hand side and
$V^{\tau+\mu-\lambda}$ on the right-hand side; both weights are $V^{\tau+\lambda-\mu}$; see
`README.md#formalization-notes`.) -/
theorem thm9_ge (lam mu α p C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hp : 1 < p) (hCα : 0 < C + α + 1) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + α + 1) / p) ^ p *
        ∫ x, ρ x ^ α * |φ x| ^ p * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ (α + p) *
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨_, hηc, hηsupp⟩ :=
    continuous_hasCompactSupport_abs_rpow_of_phi p (zero_lt_one.trans hp) hφ hφc hφsupp
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C (α + 1) hΩ hu
    (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ
    (contMDiff_abs_rpow hp hφ) hηc hηsupp (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hga : ∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  simp only [one_mul, add_sub_cancel_right, hga, inner_zero_left, mul_zero, zero_mul,
    MeasureTheory.integral_zero, add_zero] at hweak
  refine weighted_hp_const_one lam mu α p (C + α + 1) hΩ hp hCα hu hρ hρpos hφ hφc hφsupp ?_
  have hle := neg_le_abs (∫ x, ρ x ^ (α + 1) *
    inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x) (affineGrad I lam mu u ρ x) *
    Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M)
  linarith [show C + (α + 1) = C + α + 1 by ring]

end Thm9

/-! ### 2. Two-Weight $L^p$ Affine Hardy-Poincaré Inequality (`thm5`) -/

section Thm5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Two-weight $L^p$ affine Hardy-Poincaré inequality with remainder** (`thm5`): when $1 < p$,
$C + \alpha + 1 > 0$, $a \geq 0$ on $\Omega$, and
$\Delta^D \rho \geq \frac{C}{\rho} V^{\lambda-\mu}$,
$$\left(\frac{C+\alpha+1}{p}\right)^p \int_M a\rho^\alpha |\phi|^p V^{\tau+\lambda-\mu}\,dv_g
+ \left(\frac{C+\alpha+1}{p}\right)^{p-1} \int_M \rho^{\alpha+1}|\phi|^p
\langle\nabla^D\rho, \nabla^D a\rangle V^{\tau+\lambda-\mu}\,dv_g
\leq \int_M a\rho^{\alpha+p}|\langle\nabla^D\rho, \nabla^D\phi\rangle|^p
V^{\tau+\lambda-\mu}\,dv_g.$$
(The hypothesis $\langle\nabla^D\rho, \nabla^D a\rangle \geq 0$ is only needed to drop the
remainder term; see `thm5_drop_remainder`.) -/
theorem thm5 (lam mu α p C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u a ρ φ : M → ℝ}
    (hp : 1 < p) (hCα : 0 < C + α + 1) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + α + 1) / p) ^ p *
        ∫ x, a x * ρ x ^ α * |φ x| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
      ((C + α + 1) / p) ^ (p - 1) *
        ∫ x, ρ x ^ (α + 1) * |φ x| ^ p *
          inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u a x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ρ x ^ (α + p) *
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  obtain ⟨_, hηc, hηsupp⟩ :=
    continuous_hasCompactSupport_abs_rpow_of_phi p (zero_lt_one.trans hp) hφ hφc hφsupp
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C (α + 1) hΩ hu
    ha ha0 hρ hρpos hgrad1 hΔ (contMDiff_abs_rpow hp hφ) hηc hηsupp
    (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
  simp only [add_sub_cancel_right] at hweak
  have hcomm : (fun x ↦ ρ x ^ (α + 1) * |φ x| ^ p *
        inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
        Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
      fun x ↦ ρ x ^ (α + 1) * |φ x| ^ p *
        inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u a x) *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
    funext x; rw [real_inner_comm]
  rw [hcomm] at hweak
  refine weighted_hp_from_weak_bound lam mu α p (C + α + 1) hΩ hp hCα hu ha ha0 hρ hρpos
    hφ hφc hφsupp ?_
  have hle := neg_le_abs (∫ x, a x * ρ x ^ (α + 1) *
    inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x) (affineGrad I lam mu u ρ x) *
    Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M)
  linarith [show C + (α + 1) = C + α + 1 by ring]

/-- **Two-weight $L^p$ affine Hardy-Poincaré inequality without remainder**: under the hypotheses
of `thm5` together with $\langle\nabla^D\rho, \nabla^D a\rangle \geq 0$ on $\Omega$, dropping the
nonnegative remainder term yields
$$\left(\frac{C+\alpha+1}{p}\right)^p \int_M a\rho^\alpha |\phi|^p V^{\tau+\lambda-\mu}\,dv_g
\leq \int_M a\rho^{\alpha+p}|\langle\nabla^D\rho, \nabla^D\phi\rangle|^p
V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem thm5_drop_remainder (lam mu α p C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u a ρ φ : M → ℝ}
    (hp : 1 < p) (hCα : 0 < C + α + 1) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hgrad_a : ∀ x ∈ Ω, 0 ≤ inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u a x))
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + α + 1) / p) ^ p *
        ∫ x, a x * ρ x ^ α * |φ x| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ρ x ^ (α + p) *
          |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h5 := thm5 lam mu α p C hΩ hp hCα hu ha ha0 hρ hρpos hgrad1 hΔ hφ hφc hφsupp
  have hrem_int : 0 ≤ ∫ x, ρ x ^ (α + 1) * |φ x| ^ p *
      inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u a x) *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
    refine MeasureTheory.integral_nonneg fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hρpos x hx) _).le
        (Real.rpow_nonneg (abs_nonneg _) _)) (hgrad_a x hx)) (Real.exp_pos _).le
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [h0, Real.zero_rpow hp0.ne']
  have hrem : 0 ≤ ((C + α + 1) / p) ^ (p - 1) * ∫ x, ρ x ^ (α + 1) * |φ x| ^ p *
      inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u a x) *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M :=
    mul_nonneg (Real.rpow_nonneg (div_pos hCα hp0).le _) hrem_int
  linarith

end Thm5

end Papers.arxiv_2402_01101

end
