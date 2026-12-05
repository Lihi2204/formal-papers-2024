module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.SpecialFns

import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Parametric Smoothness, Triangular Derivatives, and Characteristic Wave Operators

Helper calculus infrastructure shared by the closed-form feedback and observer kernels:

* `contDiff_partialFst`, `contDiff_partialSnd`, `contDiff_intervalIntegral_zero_one`: global `C^n`
  and `C^∞` preservation for `partialFst`, `partialSnd`, and parametric `[0, 1]` integrals.
* `triPartialFst_eq_of_contDiff`, `triPartialSnd_eq_of_contDiff`,
  `triPartialFst_triPartialFst_eq_of_contDiff`, `triPartialSnd_triPartialSnd_eq_of_contDiff`:
  identification of within-triangle derivatives with global planar partial derivatives for `C²(ℝ²)`
  kernels.
* `wave_of_char_fwd`, `wave_of_char_bwd`, `linWave`, `partialFst_partialSnd_linWave`:
  d'Alembert characteristic identities transforming `(ξ, η) ↦ F(ξ, η)` with
  `F_{ξη} = (ν / 4) F` into solutions of `H_{xx} - H_{zz} = ±ν H`.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §3
  `(5)-(6)`, `(10)`, §4 `(22)`, Lemma `kernel proposition`, `(31)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Global Partial Derivatives and Parametric `[0, 1]` Integrals -/

/-- If `F : ℝ × ℝ → ℝ` is `C^(n+1)` on `ℝ²`, then `partialFst F` is `C^n` on `ℝ²`. -/
theorem contDiff_partialFst {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (partialFst F) :=
  contDiffOn_univ.1 (hF.contDiffOn.partialFst isOpen_univ)

/-- If `F : ℝ × ℝ → ℝ` is `C^(n+1)` on `ℝ²`, then `partialSnd F` is `C^n` on `ℝ²`. -/
theorem contDiff_partialSnd {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (partialSnd F) :=
  contDiffOn_univ.1 (hF.contDiffOn.partialSnd isOpen_univ)

/-- Parametric integral `p ↦ ∫ s in 0..1, H (p, s)` of a `C^∞` integrand is `C^∞` on `ℝ²`. -/
theorem contDiff_intervalIntegral_zero_one {H : (ℝ × ℝ) × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, H (p, s)) := by
  have aux : ∀ k : ℕ, ∀ G : (ℝ × ℝ) × ℝ → ℝ, ContDiff ℝ ∞ G →
      ContDiff ℝ k (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, G (p, s)) := by
    intro k
    induction k with
    | zero =>
      intro G hG
      simp only [Nat.cast_zero]
      rw [contDiff_zero]
      have hGc : Continuous (fun (p : ℝ × ℝ) (s : ℝ) ↦ G (p, s)).uncurry := hG.continuous
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc 0 1
    | succ k ih =>
      intro G hG
      let D₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ fderiv ℝ G q ((1, 0), 0)
      let D₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ fderiv ℝ G q ((0, 1), 0)
      have hDf : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
      have hD₁ : ContDiff ℝ ∞ D₁ := hDf.clm_apply contDiff_const
      have hD₂ : ContDiff ℝ ∞ D₂ := hDf.clm_apply contDiff_const
      have hP : ContDiffOn ℝ k (fun p ↦ ∫ s in (0 : ℝ)..1, D₁ (p, s)) univ := (ih D₁ hD₁).contDiffOn
      have hQ : ContDiffOn ℝ k (fun p ↦ ∫ s in (0 : ℝ)..1, D₂ (p, s)) univ := (ih D₂ hD₂).contDiffOn
      have hF_fst : ∀ p : ℝ × ℝ,
          HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..1, G ((x, p.2), s))
            (∫ s in (0 : ℝ)..1, D₁ (p, s)) p.1 := by
        intro p
        let G₁ : ℝ × ℝ → ℝ := fun q ↦ G ((q.1, p.2), q.2)
        have hG₁ : ContDiffOn ℝ 1 G₁ univ :=
          ((hG.comp (by fun_prop)).of_le (by simp)).contDiffOn
        have hres := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG₁
          (x₀ := p.1) (a := (0 : ℝ)) (b := 1) (subset_univ _)).2
        refine hres.congr_deriv ?_
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hdiff : HasFDerivAt G (fderiv ℝ G (p, s)) (p, s) :=
          (hG.differentiable (by simp) (p, s)).hasFDerivAt
        have hd1 : HasDerivAt (fun x ↦ G₁ (x, s)) (fderiv ℝ G₁ (p.1, s) (1, 0)) p.1 :=
          ((hG₁.contDiffAt (isOpen_univ.mem_nhds (mem_univ (p.1, s)))).differentiableAt
            one_ne_zero).hasFDerivAt.hasDerivAt_fst
        have hd2 : HasDerivAt (fun x ↦ G₁ (x, s)) (fderiv ℝ G (p, s) ((1, 0), 0)) p.1 :=
          hdiff.comp_hasDerivAt p.1
            (((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).prodMk
              (hasDerivAt_const p.1 s))
        exact hd1.unique hd2
      have hF_snd : ∀ p : ℝ × ℝ,
          HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..1, G ((p.1, y), s))
            (∫ s in (0 : ℝ)..1, D₂ (p, s)) p.2 := by
        intro p
        let G₂ : ℝ × ℝ → ℝ := fun q ↦ G ((p.1, q.1), q.2)
        have hG₂ : ContDiffOn ℝ 1 G₂ univ :=
          ((hG.comp (by fun_prop)).of_le (by simp)).contDiffOn
        have hres := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG₂
          (x₀ := p.2) (a := (0 : ℝ)) (b := 1) (subset_univ _)).2
        refine hres.congr_deriv ?_
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hdiff : HasFDerivAt G (fderiv ℝ G (p, s)) (p, s) :=
          (hG.differentiable (by simp) (p, s)).hasFDerivAt
        have hd1 : HasDerivAt (fun y ↦ G₂ (y, s)) (fderiv ℝ G₂ (p.2, s) (1, 0)) p.2 :=
          ((hG₂.contDiffAt (isOpen_univ.mem_nhds (mem_univ (p.2, s)))).differentiableAt
            one_ne_zero).hasFDerivAt.hasDerivAt_fst
        have hd2 : HasDerivAt (fun y ↦ G₂ (y, s)) (fderiv ℝ G (p, s) ((0, 1), 0)) p.2 :=
          hdiff.comp_hasDerivAt p.2
            (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).prodMk
              (hasDerivAt_const p.2 s))
        exact hd1.unique hd2
      have hCD : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1)
          (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, G (p, s)) univ :=
        TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach isOpen_univ hP hQ
          (fun p _ ↦ hF_fst p) (fun p _ ↦ hF_snd p)
      rw [← contDiffOn_univ]
      exact_mod_cast hCD
  rw [contDiff_infty]
  intro k
  exact aux k H hH

/-! ### 2. Identification of Triangular Derivatives for Global `C²` Functions -/

/-- For a global `C²(ℝ²)` function, `triPartialFst` agrees with `partialFst` on `D`. -/
theorem triPartialFst_eq_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    triPartialFst F p = partialFst F p := by
  rw [triPartialFst_def]
  have hd : DifferentiableAt ℝ F p := hF.differentiable (by simp) p
  rw [hd.fderivWithin (uniqueDiffOn_kernelTriangle p hp)]
  exact hd.hasFDerivAt.partialFst_eq.symm

/-- For a global `C²(ℝ²)` function, `triPartialSnd` agrees with `partialSnd` on `D`. -/
theorem triPartialSnd_eq_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    triPartialSnd F p = partialSnd F p := by
  rw [triPartialSnd_def]
  have hd : DifferentiableAt ℝ F p := hF.differentiable (by simp) p
  rw [hd.fderivWithin (uniqueDiffOn_kernelTriangle p hp)]
  exact hd.hasFDerivAt.partialSnd_eq.symm

/-- Second-order `triPartialFst` equals `partialFst (partialFst F)` on `D` for global `C²(ℝ²)`
maps. -/
theorem triPartialFst_triPartialFst_eq_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    triPartialFst (triPartialFst F) p = partialFst (partialFst F) p := by
  have hPF : ContDiff ℝ 1 (partialFst F) := contDiff_partialFst (n := 1) (hF.of_le (by norm_num))
  have hd : DifferentiableAt ℝ (partialFst F) p := hPF.differentiable one_ne_zero p
  have hcongr : EqOn (triPartialFst F) (partialFst F) kernelTriangle :=
    fun q hq ↦ triPartialFst_eq_of_contDiff hF hq
  rw [triPartialFst_def, fderivWithin_congr hcongr (hcongr hp),
    hd.fderivWithin (uniqueDiffOn_kernelTriangle p hp)]
  exact hd.hasFDerivAt.partialFst_eq.symm

/-- Second-order `triPartialSnd` equals `partialSnd (partialSnd F)` on `D` for global `C²(ℝ²)`
maps. -/
theorem triPartialSnd_triPartialSnd_eq_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    triPartialSnd (triPartialSnd F) p = partialSnd (partialSnd F) p := by
  have hPS : ContDiff ℝ 1 (partialSnd F) := contDiff_partialSnd (n := 1) (hF.of_le (by norm_num))
  have hd : DifferentiableAt ℝ (partialSnd F) p := hPS.differentiable one_ne_zero p
  have hcongr : EqOn (triPartialSnd F) (partialSnd F) kernelTriangle :=
    fun q hq ↦ triPartialSnd_eq_of_contDiff hF hq
  rw [triPartialSnd_def, fderivWithin_congr hcongr (hcongr hp),
    hd.fderivWithin (uniqueDiffOn_kernelTriangle p hp)]
  exact hd.hasFDerivAt.partialSnd_eq.symm

/-! ### 3. Characteristic Wave Transformations and `linWave` -/

/-- Forward d'Alembert transformation: if `F ∈ C²(ℝ²)` solves `F_{ξη} = (ν / 4) F`, then
`H(x, z) := F(x + z, x - z)` solves `H_{xx} - H_{zz} = ν H`. -/
theorem wave_of_char_fwd {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (ν : ℝ)
    (hchar : ∀ ξ η : ℝ, partialFst (partialSnd F) (ξ, η) = (ν / 4) * F (ξ, η)) (x z : ℝ) :
    let H : ℝ × ℝ → ℝ := fun p ↦ F (p.1 + p.2, p.1 - p.2)
    partialFst (partialFst H) (x, z) - partialSnd (partialSnd H) (x, z) = ν * H (x, z) := by
  dsimp only
  have hF1 : ContDiffOn ℝ 1 F univ := (hF.of_le (by norm_num)).contDiffOn
  have hF_pF : ContDiff ℝ 1 (partialFst F) := contDiff_partialFst (n := 1) (hF.of_le (by norm_num))
  have hF_pS : ContDiff ℝ 1 (partialSnd F) := contDiff_partialSnd (n := 1) (hF.of_le (by norm_num))
  let H : ℝ × ℝ → ℝ := fun p ↦ F (p.1 + p.2, p.1 - p.2)
  have hHx : ∀ p : ℝ × ℝ, partialFst H p =
      partialFst F (p.1 + p.2, p.1 - p.2) + partialSnd F (p.1 + p.2, p.1 - p.2) := by
    intro p
    have hd := hasDerivAt_comp_curve isOpen_univ hF1 (x := fun u ↦ u + p.2)
      (y := fun u ↦ u - p.2) (x' := 1) (y' := 1) (t := p.1) (mem_univ _)
      ((hasDerivAt_id p.1).add_const p.2) ((hasDerivAt_id p.1).sub_const p.2)
    simpa [H, partialFst_def] using hd.deriv
  have hHz : ∀ p : ℝ × ℝ, partialSnd H p =
      partialFst F (p.1 + p.2, p.1 - p.2) - partialSnd F (p.1 + p.2, p.1 - p.2) := by
    intro p
    have hd := hasDerivAt_comp_curve isOpen_univ hF1 (x := fun v ↦ p.1 + v)
      (y := fun v ↦ p.1 - v) (x' := 1) (y' := -1) (t := p.2) (mem_univ _)
      ((hasDerivAt_id p.2).const_add p.1) ((hasDerivAt_id p.2).const_sub p.1)
    simpa [H, partialSnd_def, sub_eq_add_neg] using hd.deriv
  have hHxx : partialFst (partialFst (fun p ↦ F (p.1 + p.2, p.1 - p.2))) (x, z) =
      partialFst (partialFst F) (x + z, x - z) + partialSnd (partialFst F) (x + z, x - z) +
      (partialFst (partialSnd F) (x + z, x - z) + partialSnd (partialSnd F) (x + z, x - z)) := by
    have heq : partialFst H = fun p ↦
        partialFst F (p.1 + p.2, p.1 - p.2) + partialSnd F (p.1 + p.2, p.1 - p.2) :=
      funext hHx
    change partialFst (partialFst H) (x, z) = _
    rw [partialFst_def, heq]
    have d1 := hasDerivAt_comp_curve isOpen_univ hF_pF.contDiffOn (x := fun u ↦ u + z)
      (y := fun u ↦ u - z) (x' := 1) (y' := 1) (t := x) (mem_univ _)
      ((hasDerivAt_id x).add_const z) ((hasDerivAt_id x).sub_const z)
    have d2 := hasDerivAt_comp_curve isOpen_univ hF_pS.contDiffOn (x := fun u ↦ u + z)
      (y := fun u ↦ u - z) (x' := 1) (y' := 1) (t := x) (mem_univ _)
      ((hasDerivAt_id x).add_const z) ((hasDerivAt_id x).sub_const z)
    simpa using (d1.fun_add d2).deriv
  have hHzz : partialSnd (partialSnd (fun p ↦ F (p.1 + p.2, p.1 - p.2))) (x, z) =
      (partialFst (partialFst F) (x + z, x - z) - partialSnd (partialFst F) (x + z, x - z)) -
      (partialFst (partialSnd F) (x + z, x - z) - partialSnd (partialSnd F) (x + z, x - z)) := by
    have heq : partialSnd H = fun p ↦
        partialFst F (p.1 + p.2, p.1 - p.2) - partialSnd F (p.1 + p.2, p.1 - p.2) :=
      funext hHz
    change partialSnd (partialSnd H) (x, z) = _
    rw [partialSnd_def, heq]
    have d1 := hasDerivAt_comp_curve isOpen_univ hF_pF.contDiffOn (x := fun v ↦ x + v)
      (y := fun v ↦ x - v) (x' := 1) (y' := -1) (t := z) (mem_univ _)
      ((hasDerivAt_id z).const_add x) ((hasDerivAt_id z).const_sub x)
    have d2 := hasDerivAt_comp_curve isOpen_univ hF_pS.contDiffOn (x := fun v ↦ x + v)
      (y := fun v ↦ x - v) (x' := 1) (y' := -1) (t := z) (mem_univ _)
      ((hasDerivAt_id z).const_add x) ((hasDerivAt_id z).const_sub x)
    simpa [sub_eq_add_neg] using (d1.fun_sub d2).deriv
  have hsym := partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ hF.contDiffOn
    (mem_univ (x + z, x - z))
  rw [hHxx, hHzz, hsym, ← hsym, hchar (x + z) (x - z)]
  ring

/-- Backward d'Alembert transformation: if `F ∈ C²(ℝ²)` solves `F_{ξη} = (ν / 4) F`, then
`H(x, z) := F(2 - x - z, x - z)` solves `H_{xx} - H_{zz} = -ν H`. -/
theorem wave_of_char_bwd {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (ν : ℝ)
    (hchar : ∀ ξ η : ℝ, partialFst (partialSnd F) (ξ, η) = (ν / 4) * F (ξ, η)) (x z : ℝ) :
    let H : ℝ × ℝ → ℝ := fun p ↦ F (2 - p.1 - p.2, p.1 - p.2)
    partialFst (partialFst H) (x, z) - partialSnd (partialSnd H) (x, z) = -ν * H (x, z) := by
  dsimp only
  have hF1 : ContDiffOn ℝ 1 F univ := (hF.of_le (by norm_num)).contDiffOn
  have hF_pF : ContDiff ℝ 1 (partialFst F) := contDiff_partialFst (n := 1) (hF.of_le (by norm_num))
  have hF_pS : ContDiff ℝ 1 (partialSnd F) := contDiff_partialSnd (n := 1) (hF.of_le (by norm_num))
  let H : ℝ × ℝ → ℝ := fun p ↦ F (2 - p.1 - p.2, p.1 - p.2)
  have hx1 : ∀ a b : ℝ, HasDerivAt (fun u : ℝ ↦ 2 - u - b) (-1) a := fun a b ↦ by
    simpa using ((hasDerivAt_id a).const_sub (2 : ℝ)).sub_const b
  have hx2 : ∀ a b : ℝ, HasDerivAt (fun v : ℝ ↦ 2 - a - v) (-1) b := fun a b ↦
    (hasDerivAt_id b).const_sub (2 - a)
  have hHx : ∀ p : ℝ × ℝ, partialFst H p =
      -partialFst F (2 - p.1 - p.2, p.1 - p.2) + partialSnd F (2 - p.1 - p.2, p.1 - p.2) := by
    intro p
    have hd := hasDerivAt_comp_curve isOpen_univ hF1 (x := fun u ↦ 2 - u - p.2)
      (y := fun u ↦ u - p.2) (x' := -1) (y' := 1) (t := p.1) (mem_univ _)
      (hx1 p.1 p.2) ((hasDerivAt_id p.1).sub_const p.2)
    simpa [H, partialFst_def] using hd.deriv
  have hHz : ∀ p : ℝ × ℝ, partialSnd H p =
      -partialFst F (2 - p.1 - p.2, p.1 - p.2) - partialSnd F (2 - p.1 - p.2, p.1 - p.2) := by
    intro p
    have hd := hasDerivAt_comp_curve isOpen_univ hF1 (x := fun v ↦ 2 - p.1 - v)
      (y := fun v ↦ p.1 - v) (x' := -1) (y' := -1) (t := p.2) (mem_univ _)
      (hx2 p.1 p.2) ((hasDerivAt_id p.2).const_sub p.1)
    simpa [H, partialSnd_def, sub_eq_add_neg] using hd.deriv
  have hHxx : partialFst (partialFst (fun p ↦ F (2 - p.1 - p.2, p.1 - p.2))) (x, z) =
      (partialFst (partialFst F) (2 - x - z, x - z) -
        partialSnd (partialFst F) (2 - x - z, x - z)) +
      (-partialFst (partialSnd F) (2 - x - z, x - z) +
        partialSnd (partialSnd F) (2 - x - z, x - z)) := by
    have heq : partialFst H = fun p ↦
        -partialFst F (2 - p.1 - p.2, p.1 - p.2) + partialSnd F (2 - p.1 - p.2, p.1 - p.2) :=
      funext hHx
    change partialFst (partialFst H) (x, z) = _
    rw [partialFst_def, heq]
    have d1 := (hasDerivAt_comp_curve isOpen_univ hF_pF.contDiffOn (x := fun u ↦ 2 - u - z)
      (y := fun u ↦ u - z) (x' := -1) (y' := 1) (t := x) (mem_univ _)
      (hx1 x z) ((hasDerivAt_id x).sub_const z)).fun_neg
    have d2 := hasDerivAt_comp_curve isOpen_univ hF_pS.contDiffOn (x := fun u ↦ 2 - u - z)
      (y := fun u ↦ u - z) (x' := -1) (y' := 1) (t := x) (mem_univ _)
      (hx1 x z) ((hasDerivAt_id x).sub_const z)
    rw [(d1.fun_add d2).deriv]
    simp only [smul_eq_mul]
    ring
  have hHzz : partialSnd (partialSnd (fun p ↦ F (2 - p.1 - p.2, p.1 - p.2))) (x, z) =
      (partialFst (partialFst F) (2 - x - z, x - z) +
        partialSnd (partialFst F) (2 - x - z, x - z)) -
      (-partialFst (partialSnd F) (2 - x - z, x - z) -
        partialSnd (partialSnd F) (2 - x - z, x - z)) := by
    have heq : partialSnd H = fun p ↦
        -partialFst F (2 - p.1 - p.2, p.1 - p.2) - partialSnd F (2 - p.1 - p.2, p.1 - p.2) :=
      funext hHz
    change partialSnd (partialSnd H) (x, z) = _
    rw [partialSnd_def, heq]
    have d1 := (hasDerivAt_comp_curve isOpen_univ hF_pF.contDiffOn (x := fun v ↦ 2 - x - v)
      (y := fun v ↦ x - v) (x' := -1) (y' := -1) (t := z) (mem_univ _)
      (hx2 x z) ((hasDerivAt_id z).const_sub x)).fun_neg
    have d2 := hasDerivAt_comp_curve isOpen_univ hF_pS.contDiffOn (x := fun v ↦ 2 - x - v)
      (y := fun v ↦ x - v) (x' := -1) (y' := -1) (t := z) (mem_univ _)
      (hx2 x z) ((hasDerivAt_id z).const_sub x)
    rw [(d1.fun_sub d2).deriv]
    simp only [smul_eq_mul]
    ring
  have hsym := partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ hF.contDiffOn
    (mem_univ (2 - x - z, x - z))
  rw [hHxx, hHzz, hsym, ← hsym, hchar (2 - x - z) (x - z)]
  ring

/-- Linear-factor characteristic wave `(ξ, η) ↦ (ξ + c η) E₁(ν ξ η / 4)`. -/
def linWave (c ν : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + c * p.2) * regHypE 1 (ν * p.1 * p.2 / 4)

theorem linWave_def (c ν : ℝ) (p : ℝ × ℝ) :
    linWave c ν p = (p.1 + c * p.2) * regHypE 1 (ν * p.1 * p.2 / 4) := by rfl

/-- `linWave c ν` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_linWave (c ν : ℝ) : ContDiff ℝ ∞ (linWave c ν) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 + c * p.2) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ν * p.1 * p.2 / 4) := by fun_prop
  exact h1.mul ((contDiff_regHypE 1).comp h2)

/-- `linWave c ν` solves `∂_ξ ∂_η F = (ν / 4) F` everywhere on `ℝ²`. -/
theorem partialFst_partialSnd_linWave (c ν ξ η : ℝ) :
    partialFst (partialSnd (linWave c ν)) (ξ, η) = (ν / 4) * linWave c ν (ξ, η) := by
  have hS : ∀ u v : ℝ, partialSnd (linWave c ν) (u, v) =
      c * regHypE 1 (ν * u * v / 4) +
        (u + c * v) * (ν * u / 4) * regHypE 2 (ν * u * v / 4) := by
    intro u v
    have h1 : HasDerivAt (fun y : ℝ ↦ u + c * y) c v := by
      simpa using ((hasDerivAt_id v).const_mul c).const_add u
    have harg : HasDerivAt (fun y : ℝ ↦ ν * u * y / 4) (ν * u / 4) v := by
      simpa using ((hasDerivAt_id v).const_mul (ν * u)).div_const 4
    have h2 : HasDerivAt (fun y : ℝ ↦ regHypE 1 (ν * u * y / 4))
        (regHypE 2 (ν * u * v / 4) * (ν * u / 4)) v :=
      (hasDerivAt_regHypE 1 _).comp v harg
    have hmul : HasDerivAt (fun y : ℝ ↦ linWave c ν (u, y))
        (c * regHypE 1 (ν * u * v / 4) +
          (u + c * v) * (regHypE 2 (ν * u * v / 4) * (ν * u / 4))) v :=
      h1.fun_mul h2
    rw [partialSnd_def, hmul.deriv]
    ring
  have heq : (fun u : ℝ ↦ partialSnd (linWave c ν) (u, η)) = fun u : ℝ ↦
      c * regHypE 1 (ν * u * η / 4) +
        (u + c * η) * (ν * u / 4) * regHypE 2 (ν * u * η / 4) := by
    ext u; exact hS u η
  rw [partialFst_def, heq]
  have harg : HasDerivAt (fun u : ℝ ↦ ν * u * η / 4) (ν * η / 4) ξ := by
    have hmul : HasDerivAt (fun u : ℝ ↦ ν * u * η) (ν * η) ξ := by
      simpa using (((hasDerivAt_id ξ).const_mul ν).mul_const η)
    exact hmul.div_const 4
  have hE1 : HasDerivAt (fun u : ℝ ↦ c * regHypE 1 (ν * u * η / 4))
      (c * (regHypE 2 (ν * ξ * η / 4) * (ν * η / 4))) ξ :=
    ((hasDerivAt_regHypE 1 _).comp ξ harg).const_mul c
  have hE2 : HasDerivAt (fun u : ℝ ↦ regHypE 2 (ν * u * η / 4))
      (regHypE 3 (ν * ξ * η / 4) * (ν * η / 4)) ξ :=
    (hasDerivAt_regHypE 2 _).comp ξ harg
  have hP : HasDerivAt (fun u : ℝ ↦ (u + c * η) * (ν * u / 4))
      (1 * (ν * ξ / 4) + (ξ + c * η) * (ν / 4)) ξ := by
    have hp1 : HasDerivAt (fun u : ℝ ↦ u + c * η) 1 ξ := (hasDerivAt_id ξ).add_const (c * η)
    have hp2 : HasDerivAt (fun u : ℝ ↦ ν * u / 4) (ν / 4) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul ν).div_const 4
    exact hp1.fun_mul hp2
  rw [(hE1.fun_add (hP.fun_mul hE2)).deriv, linWave_def]
  have hrec := regHypE_recurrence 1 (ν * ξ * η / 4)
  simp only [Nat.cast_add, Nat.cast_one] at hrec
  calc c * (regHypE 2 (ν * ξ * η / 4) * (ν * η / 4)) +
        ((1 * (ν * ξ / 4) + (ξ + c * η) * (ν / 4)) * regHypE 2 (ν * ξ * η / 4) +
          (ξ + c * η) * (ν * ξ / 4) * (regHypE 3 (ν * ξ * η / 4) * (ν * η / 4)))
      = (ν / 4) * ((ξ + c * η) *
          (((1 : ℝ) + 1) * regHypE 2 (ν * ξ * η / 4) +
            (ν * ξ * η / 4) * regHypE 3 (ν * ξ * η / 4))) := by ring
    _ = (ν / 4) * ((ξ + c * η) * regHypE 1 (ν * ξ * η / 4)) := by rw [← hrec]

end Papers.arxiv_2406_11264
