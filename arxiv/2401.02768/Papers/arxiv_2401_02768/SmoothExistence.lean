module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.AsymptoticDecay
public import Papers.arxiv_2401_02768.GeometryDerivation
public import Papers.arxiv_2401_02768.MaximumPrinciples
public import Papers.arxiv_2401_02768.SecondOrderBounds

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuation
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Smooth Finite-Interval IBVP Existence (`[-R, R] × [0, ∞)`)

Provides global smooth `C^∞` existence on `[-R, R] × [0, ∞)` for the Gauss curvature flow IBVP
used in Sections 3–6 of Jeffres & Solanilla (`arXiv:2401.02768`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `exists_smooth_finiteInterval_gcf_solution`: combines
  `TauCeti.PDE.exists_global_smooth_parabolic_ibvp` with the chained `C^0`, Bernstein gradient,
  `C^1` boundary, and `C^{2;1}` a priori bounds from `MaximumPrinciples`, `AsymptoticDecay`,
  `BernsteinEstimate`, and `SecondOrderBounds`.

## Source correspondence

* Sections 3–6 (`main.tex` L190, L338–366): global smooth finite-interval IBVP continuation on
  `[-R, R] × [0, ∞)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Matrix.Norms.Elementwise NNReal

private lemma modifiedDiffusivity_contDiff {m : ℝ} (hm : 0 < m) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ modifiedDiffusivity m q.1 q.2) := by
  simp only [modifiedDiffusivity_def]
  have hnum : ContDiff ℝ ∞ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := contDiff_const
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ smoothTruncG m q.1) :=
    (contDiff_smoothTruncG hm).comp contDiff_fst
  have hp_base : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ 1 + q.2 ^ 2) :=
    contDiff_const.add (contDiff_snd.pow 2)
  have hp_rpow : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (1 + q.2 ^ 2) ^ (3 / 2 : ℝ)) :=
    hp_base.rpow contDiff_const fun q ↦ by positivity
  exact hnum.div (hg.mul hp_rpow) fun q ↦
    (mul_pos (lt_of_lt_of_le (by positivity) (smoothTruncG_ge_quarter hm))
      (Real.rpow_pos_of_pos (by positivity) _)).ne'

private lemma realToEuclFin1_one :
    realToEuclFin1 (1 : ℝ) = EuclideanSpace.single (0 : Fin 1) 1 := by
  ext i; fin_cases i; simp [realToEuclFin1_apply]

private lemma realToEuclFin1_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    realToEuclFin1 (x 0) = x := by
  ext i; fin_cases i; simp [realToEuclFin1_apply]

private lemma euclFin1_norm_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg v, abs_nonneg (v 0)]

private lemma hasDerivAt_realToEuclFin1 (y : ℝ) :
    HasDerivAt realToEuclFin1 (EuclideanSpace.single (0 : Fin 1) 1) y := by
  rw [← realToEuclFin1_one]
  exact realToEuclFin1.toContinuousLinearMap.hasFDerivAt.hasDerivAt

private lemma gradient_fin1_eq_deriv {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hf : DifferentiableAt ℝ f x) :
    _root_.gradient f x 0 = deriv (fun y ↦ f (realToEuclFin1 y)) (x 0) := by
  rw [PaperLib.Analysis.PDE.gradient_apply_eq_fderiv]
  have hf' : DifferentiableAt ℝ f (realToEuclFin1 (x 0)) := by
    rwa [realToEuclFin1_apply_zero]
  have hc := hf'.hasFDerivAt.comp_hasDerivAt (x 0) (hasDerivAt_realToEuclFin1 (x 0))
  rw [realToEuclFin1_apply_zero] at hc
  exact hc.deriv.symm

private lemma hessianMatrix_fin1_eq_deriv_deriv {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hf : ContDiffAt ℝ 2 f x) :
    TauCeti.PDE.hessianMatrix f x 0 0 =
      deriv (deriv (fun y ↦ f (realToEuclFin1 y))) (x 0) := by
  have hfd_eq : deriv (fun y ↦ f (realToEuclFin1 y)) =ᶠ[𝓝 (x 0)]
      fun y ↦ fderiv ℝ f (realToEuclFin1 y) (EuclideanSpace.single 0 1) := by
    have hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
      (hf.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
    have hcont : ContinuousAt realToEuclFin1 (x 0) := realToEuclFin1.continuous.continuousAt
    rw [← realToEuclFin1_apply_zero x] at hev
    filter_upwards [hcont.eventually hev] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_realToEuclFin1 y)).deriv
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ f) (realToEuclFin1 (x 0)) := by
    rw [realToEuclFin1_apply_zero]
    exact (hf.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by norm_num)
  have hc2 : HasDerivAt (fun y ↦ fderiv ℝ f (realToEuclFin1 y) (EuclideanSpace.single 0 1))
      ((fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1))
      (x 0) := by
    have hc := hd_fd.hasFDerivAt.comp_hasDerivAt (x 0) (hasDerivAt_realToEuclFin1 (x 0))
    rw [realToEuclFin1_apply_zero] at hc
    exact (hc.clm_apply (hasDerivAt_const (x 0) (EuclideanSpace.single (0 : Fin 1) 1))).congr_deriv
      (by simp)
  rw [TauCeti.PDE.hessianMatrix_apply, hfd_eq.deriv_eq, hc2.deriv]

private lemma mem_closure_Ioo_fin1 {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ closure {y : EuclideanSpace ℝ (Fin 1) | -R < y 0 ∧ y 0 < R} ↔
      x 0 ∈ Set.Icc (-R) R := by
  let h : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ := realToEuclFin1.symm.toHomeomorph
  have hQ_eq : {y : EuclideanSpace ℝ (Fin 1) | -R < y 0 ∧ y 0 < R} = h ⁻¹' Set.Ioo (-R) R := by
    ext y; simp [h, realToEuclFin1_symm_apply]
  rw [hQ_eq, ← h.preimage_closure, closure_Ioo (neg_lt_self hR).ne]
  simp [h, realToEuclFin1_symm_apply]

private lemma mem_frontier_Ioo_fin1 {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ frontier {y : EuclideanSpace ℝ (Fin 1) | -R < y 0 ∧ y 0 < R} ↔
      x 0 = -R ∨ x 0 = R := by
  let h : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ := realToEuclFin1.symm.toHomeomorph
  have hQ_eq : {y : EuclideanSpace ℝ (Fin 1) | -R < y 0 ∧ y 0 < R} = h ⁻¹' Set.Ioo (-R) R := by
    ext y; simp [h, realToEuclFin1_symm_apply]
  rw [hQ_eq, ← h.preimage_frontier, frontier_Ioo (neg_lt_self hR)]
  simp [h, realToEuclFin1_symm_apply]

private lemma pde_at_zero_of_Ioo {R T : ℝ} (hR : 0 < R) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (uncurry u) z)
    (hu_pos : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, 0 < u x t)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    ∀ x ∈ Set.Icc (-R) R,
      -deriv (u x) 0 + deriv (deriv (fun y ↦ u y 0)) x /
        (u x 0 * (1 + deriv (fun y ↦ u y 0) x ^ 2) ^ (3 / 2 : ℝ)) = 0 := by
  intro x hx
  let G : ℝ × ℝ → ℝ := fun p ↦
    -deriv (u p.1) p.2 + deriv (deriv (fun y ↦ u y p.2)) p.1 /
      (u p.1 p.2 * (1 + deriv (fun y ↦ u y p.2) p.1 ^ 2) ^ (3 / 2 : ℝ))
  have hcd := hu_cd (x, 0) ⟨hx, left_mem_Icc.mpr hT.le⟩
  have hG_cont : ContinuousAt G (x, 0) := by
    have hfd_t : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p (0, 1)) (x, 0) :=
      (hcd.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const
    have ht_ev : (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) =ᶠ[𝓝 (x, 0)]
        fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p (0, 1) := by
      filter_upwards [hcd.eventually (by norm_num)] with p hp
      have hd : DifferentiableAt ℝ (uncurry u) p := hp.differentiableAt (by norm_num)
      exact (TauCeti.hasDerivAt_slice_right (u := uncurry u) hd).deriv
    have ht_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (x, 0) :=
      hfd_t.continuousAt.congr ht_ev.symm
    have hfd_x : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p (1, 0)) (x, 0) :=
      (hcd.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const
    have hx_ev : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) =ᶠ[𝓝 (x, 0)]
        fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p (1, 0) := by
      filter_upwards [hcd.eventually (by norm_num)] with p hp
      have hd : DifferentiableAt ℝ (uncurry u) p := hp.differentiableAt (by norm_num)
      exact (TauCeti.hasDerivAt_slice_left (u := uncurry u) hd).deriv
    have hx_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (x, 0) :=
      hfd_x.continuousAt.congr hx_ev.symm
    have hfd2 : ContDiffAt ℝ 1
        (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry u)) p (1, 0) (1, 0)) (x, 0) :=
      (((hcd.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).fderiv_right (m := (1 : ℕ∞))
        (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
    have hxx_ev : (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) =ᶠ[𝓝 (x, 0)]
        fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry u)) p (1, 0) (1, 0) := by
      filter_upwards [hcd.eventually (by norm_num)] with p hp
      have hev_x : (fun y : ℝ ↦ deriv (fun z ↦ u z p.2) y) =ᶠ[𝓝 p.1]
          fun y : ℝ ↦ fderiv ℝ (uncurry u) (y, p.2) (1, 0) := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const :
            ContinuousAt (fun z : ℝ ↦ (z, p.2)) p.1).eventually
          (hp.eventually (by norm_num))] with y hy
        exact (TauCeti.hasDerivAt_slice_left (u := uncurry u)
          (hy.differentiableAt (by norm_num))).deriv
      have hd_fd : DifferentiableAt ℝ (fderiv ℝ (uncurry u)) p :=
        (hp.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).differentiableAt (by norm_num)
      rw [hev_x.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fd (1, 0)).deriv]
    have hxx_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) (x, 0) :=
      hfd2.continuousAt.congr hxx_ev.symm
    have hden_pos : 0 < u x 0 * (1 + deriv (fun y ↦ u y 0) x ^ 2) ^ (3 / 2 : ℝ) :=
      mul_pos (hu_pos x hx 0 (left_mem_Icc.mpr hT.le)) (Real.rpow_pos_of_pos (by positivity) _)
    have hden_c : ContinuousAt
        (fun p : ℝ × ℝ ↦ u p.1 p.2 * (1 + deriv (fun y ↦ u y p.2) p.1 ^ 2) ^ (3 / 2 : ℝ))
        (x, 0) :=
      hcd.continuousAt.mul
        ((continuousAt_const.add (hx_c.pow 2)).rpow continuousAt_const (Or.inr (by norm_num)))
    exact ht_c.neg.add (hxx_c.div hden_c hden_pos.ne')
  have hcl : (x, (0 : ℝ)) ∈ closure (Set.Ioo (-R) R ×ˢ Set.Ioo 0 T) := by
    rw [closure_prod_eq, closure_Ioo (neg_lt_self hR).ne, closure_Ioo hT.ne]
    exact ⟨hx, left_mem_Icc.mpr hT.le⟩
  have hne : (𝓝[Set.Ioo (-R) R ×ˢ Set.Ioo 0 T] (x, (0 : ℝ))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique
    (hG_cont.continuousWithinAt (s := Set.Ioo (-R) R ×ˢ Set.Ioo 0 T))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun p (hp : p ∈ Set.Ioo (-R) R ×ˢ Set.Ioo 0 T) ↦ (hpde p.1 hp.1 p.2 hp.2).symm))

private lemma deriv_u_zero_eq_of_eqOn {R : ℝ} (hR : 0 < R) {u₀ : ℝ → ℝ}
    (hu₀_cd : ContDiff ℝ ∞ u₀) {v : ℝ → ℝ} (hv_cd : ∀ x ∈ Set.Icc (-R) R, ContDiffAt ℝ 3 v x)
    (heq : ∀ x ∈ Set.Icc (-R) R, v x = u₀ x) :
    ∀ x ∈ Set.Icc (-R) R,
      deriv v x = deriv u₀ x ∧ deriv (deriv v) x = deriv (deriv u₀) x := by
  have heq_on : Set.EqOn (deriv v) (deriv u₀) (Set.Ioo (-R) R) := by
    intro x hx
    have hev : v =ᶠ[𝓝 x] u₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact heq y (Set.Ioo_subset_Icc_self hy)
    exact hev.deriv_eq
  have heq2_on : Set.EqOn (deriv (deriv v)) (deriv (deriv u₀)) (Set.Ioo (-R) R) := by
    intro x hx
    have hev : deriv v =ᶠ[𝓝 x] deriv u₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact heq_on hy
    exact hev.deriv_eq
  have hv1_cont : ContinuousOn (deriv v) (Set.Icc (-R) R) := fun x hx ↦
    (((hv_cd x hx).fderiv_right (m := (2 : ℕ∞)) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x)).congr (by
        filter_upwards [(hv_cd x hx).eventually (by norm_num)] with y hy
        have hd : DifferentiableAt ℝ v y := hy.differentiableAt (by norm_num)
        simp [fderiv_eq_smul_deriv]) |>.continuousWithinAt
  have hv2_cont : ContinuousOn (deriv (deriv v)) (Set.Icc (-R) R) := fun x hx ↦ by
    have hv1 : ContDiffAt ℝ 2 (deriv v) x := by
      have hfd := ((hv_cd x hx).fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [(hv_cd x hx).eventually (by norm_num)] with y hy
      simp [fderiv_eq_smul_deriv]
    exact ((hv1.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x)).congr (by
        filter_upwards [hv1.eventually (by norm_num)] with y hy
        simp [fderiv_eq_smul_deriv]) |>.continuousWithinAt
  have hu1_cont : Continuous (deriv u₀) :=
    (contDiff_infty_iff_deriv.mp hu₀_cd).2.continuous
  have hu2_cont : Continuous (deriv (deriv u₀)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu₀_cd).2).2.continuous
  have hcl : ∀ x ∈ Set.Icc (-R) R, x ∈ closure (Set.Ioo (-R) R) := by
    rw [closure_Ioo (neg_lt_self hR).ne]; exact fun x hx ↦ hx
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.mp (hcl x hx)
  exact ⟨tendsto_nhds_unique ((hv1_cont x hx).mono Set.Ioo_subset_Icc_self)
      (hu1_cont.continuousAt.continuousWithinAt.congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (heq_on hy).symm)),
    tendsto_nhds_unique ((hv2_cont x hx).mono Set.Ioo_subset_Icc_self)
      (hu2_cont.continuousAt.continuousWithinAt.congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (heq2_on hy).symm))⟩

private lemma finiteInterval_gcf_apriori
    {m M c_bdry R B₁ B₂ : ℝ} (hm : 0 < m) (hcm : m ≤ c_bdry) (hcM : c_bdry ≤ M) (hR : 2 ≤ R)
    {u₀ : ℝ → ℝ} (hu₀_cd : ContDiff ℝ ∞ u₀)
    (hu₀_bd : ∀ x ∈ Set.Icc (-R) R, m ≤ u₀ x ∧ u₀ x ≤ M)
    (hu₀_grad : ∀ x ∈ Set.Icc (-R) R, |deriv u₀ x| ≤ B₁)
    (hu₀_hess : ∀ x ∈ Set.Icc (-R) R, |deriv (deriv u₀) x| ≤ B₂) :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | -R < x 0 ∧ x 0 < R}
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) →
        Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun _ z p Rmat ↦ modifiedDiffusivity m z (p 0) * Rmat 0 0
    let a : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ z p ↦ (modifiedDiffusivity m z (p 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ c_bdry
    let u₀_eucl : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ u₀ (x 0)
    ∀ T_star : ℝ, 0 < T_star → ∃ K_jet lam₀ Lam₀ M₂,
      IsCompact K_jet ∧ K_jet ⊆ Set.univ ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ M₂ ∧
      ∀ T ∈ Set.Ioc 0 T_star, ∀ u,
        (∀ z ∈ closure Q ×ˢ Set.Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ closure Q, ∀ t ∈ Set.Icc 0 T,
          (x, u x t, _root_.gradient (fun y ↦ u y t) x,
            TauCeti.PDE.hessianMatrix (fun y ↦ u y t) x) ∈ (Set.univ : Set _)) →
        (∀ x ∈ Q, ∀ t ∈ Set.Ioc 0 T, deriv (u x) t =
          F x (u x t) (_root_.gradient (fun y ↦ u y t) x)
            (TauCeti.PDE.hessianMatrix (fun y ↦ u y t) x)) →
        (∀ x ∈ closure Q, u x 0 = u₀_eucl x) →
        (∀ x ∈ frontier Q, ∀ t ∈ Set.Icc 0 T, u x t = g x) →
        (∀ x ∈ closure Q, ∀ t ∈ Set.Icc 0 T,
          (x, u x t, _root_.gradient (fun y ↦ u y t) x,
            TauCeti.PDE.hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) ∧
        (∀ x ∈ Set.univ ∩ closure Q, ∀ t ∈ Set.Icc 0 T,
          TauCeti.PDE.IsUniformlyParabolicMatrix lam₀ Lam₀
            (a x (u x t) (_root_.gradient (fun y ↦ u y t) x))) ∧
        (∀ x ∈ closure Q, ∀ t ∈ Set.Icc 0 T,
          TauCeti.PDE.IsUniformlyParabolicMatrix lam₀ Lam₀
            (TauCeti.PDE.matrixPartialDeriv
              (F x (u x t) (_root_.gradient (fun y ↦ u y t) x))
              (TauCeti.PDE.hessianMatrix (fun y ↦ u y t) x))) ∧
        ∀ x ∈ closure Q, ∀ t ∈ Set.Icc 0 T,
          |u x t| + ‖_root_.gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| +
            (∑ i, ∑ j, |TauCeti.PDE.hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂ := by
  intro Q F a g u₀_eucl T_star hTs
  have hR_pos : 0 < R := by linarith
  have hQ_dom : TauCeti.PDE.IsSmoothBoundedDomain Q :=
    (TauCeti.PDE.isSmoothConnectedDomain_Ioo_oneDim (neg_lt_self hR_pos)).isSmoothBoundedDomain
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hu₀_grad 0 h0_mem)
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hu₀_hess 0 h0_mem)
  have hM_pos : 0 < M := lt_of_lt_of_le hm (hcm.trans hcM)
  let M₁ : ℝ := Real.sqrt (Real.exp (T_star / (2 * m ^ 3)) * (1 + B₁ ^ 2))
  let M_t0 : ℝ := B₂ / m
  let B_t : ℝ := M_t0 + (1 / m ^ 2) * M₁ ^ 2 + ((1 / m ^ 2) * M₁ ^ 4 / m ^ 3 + 1) * T_star
  let B_xx : ℝ := M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ) * B_t
  let matOfReal : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun r ↦ Matrix.of (fun _ _ ↦ r)
  have hmat_cont : Continuous matOfReal := continuous_matrix fun _ _ ↦ continuous_id
  let K_mat : Set (Matrix (Fin 1) (Fin 1) ℝ) := matOfReal '' Set.Icc (-B_xx) B_xx
  have hK_mat_comp : IsCompact K_mat := isCompact_Icc.image hmat_cont
  let K_jet : Set (EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ×
      Matrix (Fin 1) (Fin 1) ℝ) :=
    closure Q ×ˢ Set.Icc m M ×ˢ Metric.closedBall 0 M₁ ×ˢ K_mat
  have hK_comp : IsCompact K_jet :=
    hQ_dom.isCompact_closure.prod (isCompact_Icc.prod
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) M₁).prod hK_mat_comp))
  let lam₀ : ℝ := 1 / (max (m / 2) M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ))
  let Lam₀ : ℝ := 4 / m
  have hmax_pos : 0 < max (m / 2) M :=
    lt_of_lt_of_le hm (hcm.trans (hcM.trans (le_max_right _ _)))
  have hlam₀_pos : 0 < lam₀ :=
    div_pos zero_lt_one (mul_pos hmax_pos (Real.rpow_pos_of_pos (by positivity) _))
  have hlam₀_le : lam₀ ≤ Lam₀ := by
    rw [show Lam₀ = 1 / (m / 4) by dsimp only [Lam₀]; ring]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hge1 : 1 ≤ (1 + M₁ ^ 2) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [sq_nonneg M₁]) (by norm_num)
    have hge_m : m / 4 ≤ max (m / 2) M := by
      linarith [le_max_right (m / 2) M, hcm.trans hcM]
    nlinarith
  let M₂ : ℝ := M + M₁ + B_t + B_xx
  have hM₂_nn : 0 ≤ M₂ := by positivity
  refine ⟨K_jet, lam₀, Lam₀, M₂, hK_comp, Set.subset_univ _, hlam₀_pos, hlam₀_le, hM₂_nn, ?_⟩
  intro T hT u hu_cd _ hu_pde hu_init hu_bdry
  have hT_pos : 0 < T := hT.1
  have hT_le : T ≤ T_star := hT.2
  let u₁ : ℝ → ℝ → ℝ := fun y t ↦ u (realToEuclFin1 y) t
  have hu₁_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (uncurry u₁) z := by
    intro ⟨y, t⟩ ⟨hy, ht⟩
    have hz_cl : (realToEuclFin1 y, t) ∈ closure Q ×ˢ Set.Icc 0 T := by
      refine ⟨(mem_closure_Ioo_fin1 hR_pos _).mpr ?_, ht⟩
      rwa [realToEuclFin1_apply]
    have hcomp_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (realToEuclFin1 p.1, p.2)) :=
      (realToEuclFin1.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hcd_inf : ContDiffAt ℝ ∞ (uncurry u₁) (y, t) := by
      change ContDiffAt ℝ ∞ (uncurry u ∘ fun p : ℝ × ℝ ↦ (realToEuclFin1 p.1, p.2)) (y, t)
      exact (hu_cd (realToEuclFin1 y, t) hz_cl).comp (y, t) hcomp_cd.contDiffAt
    exact hcd_inf.of_le (by simp)
  have hu₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u₁ p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc 0 T) :=
    fun p hp ↦ (hu₁_cd p hp).continuousAt.continuousWithinAt
  have hu₁_x1 : ∀ y ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (fun z ↦ u₁ z t) y := fun y hy t ht ↦
    ((hu₁_cd (y, t) ⟨Set.Ioo_subset_Icc_self hy, Set.Ioo_subset_Icc_self ht⟩).comp y
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hu₁_x2 : ∀ y ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun z ↦ u₁ z t)) y := fun y hy t ht ↦ by
    have hslice : ContDiffAt ℝ 3 (fun z ↦ u₁ z t) y :=
      (hu₁_cd (y, t) ⟨Set.Ioo_subset_Icc_self hy, Set.Ioo_subset_Icc_self ht⟩).comp y
        (contDiffAt_id.prodMk contDiffAt_const)
    have hd1 : ContDiffAt ℝ 2 (deriv (fun z ↦ u₁ z t)) y := by
      have hfd := (hslice.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [hslice.eventually (by norm_num)] with z hz
      simp [fderiv_eq_smul_deriv]
    exact hd1.differentiableAt (by norm_num)
  have hu₁_t : ∀ y ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u₁ y) t :=
    fun y hy t ht ↦
      ((hu₁_cd (y, t) ⟨Set.Ioo_subset_Icc_self hy, Set.Ioo_subset_Icc_self ht⟩).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hu_slice_cd : ∀ x ∈ closure Q, ∀ t ∈ Set.Icc 0 T,
      ContDiffAt ℝ 2 (fun y ↦ u y t) x := fun x hx t ht ↦
    ((hu_cd (x, t) ⟨hx, ht⟩).comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  have hu₁_pde_mod : ∀ y ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      modifiedParabolicOp m u₁ y t = 0 := by
    intro y hy t ht
    have hyQ : realToEuclFin1 y ∈ Q := by
      change -R < realToEuclFin1 y 0 ∧ realToEuclFin1 y 0 < R
      rwa [realToEuclFin1_apply]
    have hp := hu_pde (realToEuclFin1 y) hyQ t ⟨ht.1, ht.2.le⟩
    have hcd2 := hu_slice_cd (realToEuclFin1 y) (subset_closure hyQ) t (Set.Ioo_subset_Icc_self ht)
    have hgr := gradient_fin1_eq_deriv (hcd2.differentiableAt (by norm_num))
    have hhs := hessianMatrix_fin1_eq_deriv_deriv hcd2
    simp only [realToEuclFin1_apply, F] at hgr hhs hp
    rw [modifiedParabolicOp_def, ← hgr, ← hhs]
    change -deriv (u (realToEuclFin1 y)) t +
      modifiedDiffusivity m (u (realToEuclFin1 y) t)
        (_root_.gradient (fun z ↦ u z t) (realToEuclFin1 y) 0) *
        TauCeti.PDE.hessianMatrix (fun z ↦ u z t) (realToEuclFin1 y) 0 0 = 0
    linarith
  have hu₁_init : ∀ y ∈ Set.Icc (-R) R, u₁ y 0 = u₀ y := fun y hy ↦ by
    have hycl : realToEuclFin1 y ∈ closure Q := by
      refine (mem_closure_Ioo_fin1 hR_pos _).mpr ?_
      rwa [realToEuclFin1_apply]
    have h := hu_init (realToEuclFin1 y) hycl
    simp only [u₀_eucl, realToEuclFin1_apply] at h
    exact h
  have hu₁_bdry : ∀ t ∈ Set.Icc 0 T, u₁ (-R) t = c_bdry ∧ u₁ R t = c_bdry := fun t ht ↦ by
    have hL : realToEuclFin1 (-R) ∈ frontier Q := by
      refine (mem_frontier_Ioo_fin1 hR_pos _).mpr (Or.inl ?_); rw [realToEuclFin1_apply]
    have hR' : realToEuclFin1 R ∈ frontier Q := by
      refine (mem_frontier_Ioo_fin1 hR_pos _).mpr (Or.inr ?_); rw [realToEuclFin1_apply]
    exact ⟨by simpa [u₁, g] using hu_bdry _ hL t ht,
      by simpa [u₁, g] using hu_bdry _ hR' t ht⟩
  have hc0_step1 := finiteInterval_modifiedOp_le_and_ge hm hR_pos hT_pos hu₁_cont hu₁_x1
    hu₁_x2 hu₁_t hu₁_pde_mod
    (fun y hy ↦ by rw [hu₁_init y hy]; exact hu₀_bd y hy)
    (fun t ht ↦ by rw [(hu₁_bdry t ht).1]; exact ⟨hcm, hcM⟩)
    (fun t ht ↦ by rw [(hu₁_bdry t ht).2]; exact ⟨hcm, hcM⟩)
  have hu₁_low : ∀ y ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u₁ y t :=
    fun y hy t ht ↦ (hc0_step1 y hy t ht).1.1
  have hu₁_up : ∀ y ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, u₁ y t ≤ M :=
    fun y hy t ht ↦ (hc0_step1 y hy t ht).1.2
  have hu₁_pde : ∀ y ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u₁ y) t + deriv (deriv (fun z ↦ u₁ z t)) y /
        (u₁ y t * (1 + deriv (fun z ↦ u₁ z t) y ^ 2) ^ (3 / 2 : ℝ)) = 0 := by
    intro y hy t ht
    have hmod := hu₁_pde_mod y hy t ht
    have hg := (hc0_step1 y (Set.Ioo_subset_Icc_self hy) t (Set.Ioo_subset_Icc_self ht)).2
    rw [modifiedParabolicOp_def, modifiedDiffusivity_def, hg, one_div_mul_eq_div] at hmod
    exact hmod
  have hu₁_init_derivs : ∀ y ∈ Set.Icc (-R) R,
      deriv (fun z ↦ u₁ z 0) y = deriv u₀ y ∧
      deriv (deriv (fun z ↦ u₁ z 0)) y = deriv (deriv u₀) y :=
    deriv_u_zero_eq_of_eqOn hR_pos hu₀_cd
      (fun y hy ↦ (hu₁_cd (y, 0) ⟨hy, left_mem_Icc.mpr hT_pos.le⟩).comp y
        (contDiffAt_id.prodMk contDiffAt_const))
      hu₁_init
  have hbdry_diff : ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun y ↦ u₁ y t) R ∧ DifferentiableAt ℝ (fun y ↦ u₁ y t) (-R) :=
    fun t ht ↦
      ⟨((hu₁_cd (R, t) ⟨⟨by linarith, le_rfl⟩, ht⟩).comp R
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num),
        ((hu₁_cd (-R, t) ⟨⟨le_rfl, by linarith⟩, ht⟩).comp (-R)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)⟩
  have hbdry_grad := finiteInterval_bdry_grad_le_of_compactData hR_pos hT_pos hm hu₁_cont
    (fun y hy ↦ ((hu₁_cd (y, 0) ⟨Set.Ioo_subset_Icc_self hy, left_mem_Icc.mpr hT_pos.le⟩).comp
      y (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
    (fun y hy ↦ by
      rw [(hu₁_init_derivs y (Set.Ioo_subset_Icc_self hy)).1]
      exact hu₀_grad y (Set.Ioo_subset_Icc_self hy))
    hu₁_bdry hu₁_x1 hu₁_x2 hu₁_t hu₁_pde_mod hbdry_diff
  have hbern := finiteInterval_bernstein_grad_bound
    (B₀ := 1 + B₁ ^ 2) (B_bdry := 1 + B₁ ^ 2) hR_pos hT_pos hm hu₁_cd hu₁_low hu₁_pde
    (fun y hy ↦ by
      rw [(hu₁_init_derivs y hy).1]
      have h1 := hu₀_grad y hy
      have hsq : deriv u₀ y ^ 2 ≤ B₁ ^ 2 := by
        rw [← sq_abs (deriv u₀ y)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith)
    (fun t ht ↦ by
      have h1 := (hbdry_grad t ht).2
      have hsq : deriv (fun y ↦ u₁ y t) (-R) ^ 2 ≤ B₁ ^ 2 := by
        rw [← sq_abs (deriv (fun y ↦ u₁ y t) (-R))]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith)
    (fun t ht ↦ by
      have h1 := (hbdry_grad t ht).1
      have hsq : deriv (fun y ↦ u₁ y t) R ^ 2 ≤ B₁ ^ 2 := by
        rw [← sq_abs (deriv (fun y ↦ u₁ y t) R)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith)
  have hu₁_grad : ∀ y ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      |deriv (fun z ↦ u₁ z t) y| ≤ M₁ := by
    intro y hy t ht
    have hb := hbern y hy t ht
    rw [max_self] at hb
    have hexp : Real.exp (T / (2 * m ^ 3)) ≤ Real.exp (T_star / (2 * m ^ 3)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hT_le (by positivity))
    have hsq_le : deriv (fun z ↦ u₁ z t) y ^ 2 ≤
        Real.exp (T_star / (2 * m ^ 3)) * (1 + B₁ ^ 2) := by
      have hmul : Real.exp (T / (2 * m ^ 3)) * (1 + B₁ ^ 2) ≤
          Real.exp (T_star / (2 * m ^ 3)) * (1 + B₁ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hpde_t0 := pde_at_zero_of_Ioo hR_pos hT_pos hu₁_cd
    (fun y hy t ht ↦ lt_of_lt_of_le hm (hu₁_low y hy t ht)) hu₁_pde
  have hut_init : ∀ y ∈ Set.Icc (-R) R, |deriv (u₁ y) 0| ≤ M_t0 := by
    intro y hy
    have heq0 := hpde_t0 y hy
    have hut0 : deriv (u₁ y) 0 = deriv (deriv (fun z ↦ u₁ z 0)) y /
        (u₁ y 0 * (1 + deriv (fun z ↦ u₁ z 0) y ^ 2) ^ (3 / 2 : ℝ)) := by linarith
    have hden_ge : m ≤ u₁ y 0 * (1 + deriv (fun z ↦ u₁ z 0) y ^ 2) ^ (3 / 2 : ℝ) := by
      have hu0 := hu₁_low y hy 0 (left_mem_Icc.mpr hT_pos.le)
      have h1 : 1 ≤ (1 + deriv (fun z ↦ u₁ z 0) y ^ 2) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [sq_nonneg (deriv (fun z ↦ u₁ z 0) y)]) (by norm_num)
      nlinarith
    have hden_pos : 0 < u₁ y 0 * (1 + deriv (fun z ↦ u₁ z 0) y ^ 2) ^ (3 / 2 : ℝ) := by linarith
    rw [hut0, abs_div, abs_of_pos hden_pos, (hu₁_init_derivs y hy).2]
    exact div_le_div₀ hB₂_nn (hu₀_hess y hy) hm hden_ge
  have hut_bd := finiteInterval_timeDeriv_abs_le hR_pos hT_pos hm hu₁_cd hu₁_low hu₁_grad
    hu₁_pde (fun t ht ↦ (hu₁_bdry t ht).1) (fun t ht ↦ (hu₁_bdry t ht).2) hut_init
  have huxx_bd := finiteInterval_secondSpatialDeriv_abs_le hR_pos hT_pos hm hu₁_cd hu₁_low
    hu₁_up hu₁_grad hu₁_pde (fun t ht ↦ (hu₁_bdry t ht).1) (fun t ht ↦ (hu₁_bdry t ht).2)
    hut_init
  have h_bt_mono : M_t0 + (1 / m ^ 2) * M₁ ^ 2 + ((1 / m ^ 2) * M₁ ^ 4 / m ^ 3 + 1) * T ≤
      B_t := by
    dsimp only [B_t]
    gcongr
  have hu₁_t_bd : ∀ y ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (u₁ y) t| ≤ B_t :=
    fun y hy t ht ↦ (hut_bd y hy t ht).trans h_bt_mono
  have hu₁_xx_bd : ∀ y ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      |deriv (deriv (fun z ↦ u₁ z t)) y| ≤ B_xx := fun y hy t ht ↦
    (huxx_bd y hy t ht).trans (mul_le_mul_of_nonneg_left h_bt_mono (by positivity))
  have h_all : ∀ x ∈ closure Q, ∀ t ∈ Set.Icc 0 T,
      (m ≤ u x t ∧ u x t ≤ M) ∧
      |u x t| ≤ M ∧
      ‖_root_.gradient (fun y ↦ u y t) x‖ ≤ M₁ ∧
      |deriv (u x) t| ≤ B_t ∧
      |TauCeti.PDE.hessianMatrix (fun y ↦ u y t) x 0 0| ≤ B_xx := by
    intro x hx t ht
    have hx0 : x 0 ∈ Set.Icc (-R) R := (mem_closure_Ioo_fin1 hR_pos _).mp hx
    have hcd2 := hu_slice_cd x hx t ht
    have hgr := gradient_fin1_eq_deriv (hcd2.differentiableAt (by norm_num))
    have hhs := hessianMatrix_fin1_eq_deriv_deriv hcd2
    have hu_eq : u x t = u₁ (x 0) t := by dsimp only [u₁]; rw [realToEuclFin1_apply_zero]
    have hux_norm : ‖_root_.gradient (fun y ↦ u y t) x‖ =
        |deriv (fun z ↦ u₁ z t) (x 0)| := by
      rw [euclFin1_norm_eq_abs, hgr]
    have hut_eq : deriv (u x) t = deriv (u₁ (x 0)) t := by
      have : u x = u₁ (x 0) := by funext s; dsimp only [u₁]; rw [realToEuclFin1_apply_zero]
      rw [this]
    have hlo' : m ≤ u x t := by rw [hu_eq]; exact hu₁_low (x 0) hx0 t ht
    have hhi' : u x t ≤ M := by rw [hu_eq]; exact hu₁_up (x 0) hx0 t ht
    refine ⟨⟨hlo', hhi'⟩, abs_le.mpr ⟨by linarith, hhi'⟩, ?_, ?_, ?_⟩
    · rw [hux_norm]; exact hu₁_grad (x 0) hx0 t ht
    · rw [hut_eq]; exact hu₁_t_bd (x 0) hx0 t ht
    · rw [hhs]; exact hu₁_xx_bd (x 0) hx0 t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    obtain ⟨h1, _, h3, _, h5⟩ := h_all x hx t ht
    refine ⟨hx, h1, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using h3
    · refine ⟨TauCeti.PDE.hessianMatrix (fun y ↦ u y t) x 0 0, abs_le.mp h5, ?_⟩
      ext i j; fin_cases i; fin_cases j; rfl
  · intro x hx t ht
    obtain ⟨_, h2, h3, _, _⟩ := h_all x hx.2 t ht
    have hp_abs : |_root_.gradient (fun y ↦ u y t) x 0| ≤ M₁ := by
      simpa [euclFin1_norm_eq_abs] using h3
    exact TauCeti.PDE.isUniformlyParabolicMatrix_smul_one hlam₀_pos
      (modifiedDiffusivity_ge_of_bounds hm h2 hp_abs)
      ((modifiedDiffusivity_le_four_div hm _ _).trans_eq rfl)
  · intro x hx t ht
    obtain ⟨_, h2, h3, _, _⟩ := h_all x hx t ht
    have hp_abs : |_root_.gradient (fun y ↦ u y t) x 0| ≤ M₁ := by
      simpa [euclFin1_norm_eq_abs] using h3
    have hmpd : TauCeti.PDE.matrixPartialDeriv
        (F x (u x t) (_root_.gradient (fun y ↦ u y t) x))
        (TauCeti.PDE.hessianMatrix (fun y ↦ u y t) x) =
        a x (u x t) (_root_.gradient (fun y ↦ u y t) x) :=
      TauCeti.PDE.matrixPartialDeriv_trace_mul (fun Rmat ↦ by simp [F, a]) _
    rw [hmpd]
    exact TauCeti.PDE.isUniformlyParabolicMatrix_smul_one hlam₀_pos
      (modifiedDiffusivity_ge_of_bounds hm h2 hp_abs)
      ((modifiedDiffusivity_le_four_div hm _ _).trans_eq rfl)
  · intro x hx t ht
    obtain ⟨_, h2, h3, h4, h5⟩ := h_all x hx t ht
    simp only [Fin.sum_univ_one, Fin.isValue, M₂]
    linarith

/-- **Global Smooth Finite-Interval Existence (`[-R, R] × [0, ∞)`)**:
Given smooth bounded initial data `u₀` (`m ≤ u₀ ≤ M`, `|u₀'| ≤ B₁`, `|u₀''| ≤ B₂`) that equals
the constant `c_bdry ∈ [m, M]` on the boundary collar `R - 1/4 ≤ |x|`, there exists a global
`C^∞` solution `u : ℝ → ℝ → ℝ` on `[-R, R] × [0, ∞)` satisfying `m ≤ u ≤ M`, `u(·, 0) = u₀`,
`u(±R, t) = c_bdry`, and both `IsGaussCurvatureFlowPDE u x t` and `modifiedParabolicOp m u x t = 0`
on `(-R, R) × (0, ∞)`. -/
theorem exists_smooth_finiteInterval_gcf_solution
    {m M c_bdry R B₁ B₂ : ℝ} (hm : 0 < m) (hcm : m ≤ c_bdry) (hcM : c_bdry ≤ M) (hR : 2 ≤ R)
    {u₀ : ℝ → ℝ} (hu₀_cd : ContDiff ℝ ∞ u₀)
    (hu₀_bd : ∀ x ∈ Set.Icc (-R) R, m ≤ u₀ x ∧ u₀ x ≤ M)
    (hu₀_grad : ∀ x ∈ Set.Icc (-R) R, |deriv u₀ x| ≤ B₁)
    (hu₀_hess : ∀ x ∈ Set.Icc (-R) R, |deriv (deriv u₀) x| ≤ B₂)
    (hu₀_collar : ∀ x, R - 1 / 4 ≤ |x| → u₀ x = c_bdry) :
    ∃ u : ℝ → ℝ → ℝ,
      (∀ x ∈ Set.Icc (-R) R, ∀ t ≥ 0, ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ Set.Icc (-R) R, ∀ t ≥ 0, m ≤ u x t ∧ u x t ≤ M) ∧
      (∀ x ∈ Set.Icc (-R) R, u x 0 = u₀ x) ∧
      (∀ t ≥ 0, u (-R) t = c_bdry ∧ u R t = c_bdry) ∧
      (∀ x ∈ Set.Ioo (-R) R, ∀ t > 0,
        IsGaussCurvatureFlowPDE u x t ∧ modifiedParabolicOp m u x t = 0) := by
  have hR_pos : 0 < R := by linarith
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | -R < x 0 ∧ x 0 < R}
  have hQ : TauCeti.PDE.IsSmoothBoundedDomain Q :=
    (TauCeti.PDE.isSmoothConnectedDomain_Ioo_oneDim (neg_lt_self hR_pos)).isSmoothBoundedDomain
  let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) →
      Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
    fun _ z p Rmat ↦ modifiedDiffusivity m z (p 0) * Rmat 0 0
  let a : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ z p ↦ (modifiedDiffusivity m z (p 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let b_ql : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ c_bdry
  let u₀_eucl : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ u₀ (x 0)
  have hF_eq : ∀ x z p Rmat,
      F x z p Rmat = (∑ i, ∑ j, a x z p i j * Rmat i j) + b_ql x z p := fun x z p Rmat ↦ by
    simp [F, a, b_ql]
  have hF_sm : ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ×
        Matrix (Fin 1) (Fin 1) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Set.univ := by
    have hp0 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ×
          Matrix (Fin 1) (Fin 1) ℝ ↦ q.2.2.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
        contDiff_snd.snd.fst
    have hR00 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ×
          Matrix (Fin 1) (Fin 1) ℝ ↦ q.2.2.2 0 0) :=
      ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj (0 : Fin 1) :
          Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] (Fin 1 → ℝ))).contDiff.comp
        contDiff_snd.snd.snd
    have hmd := (modifiedDiffusivity_contDiff hm).comp (contDiff_snd.fst.prodMk hp0)
    exact (hmd.mul hR00).contDiffOn
  have hF_conc : PaperLib.Analysis.PDE.IsHessianConcaveOn
      {q : EuclideanSpace ℝ (Fin 1) × ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ×
        Matrix (Fin 1) (Fin 1) ℝ | (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈
          (Set.univ : Set _)}
      (fun x _t z p r ↦ F x z p r) := by
    intro x _ z p R₁ R₂ _ _ _ θ _
    simp only [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    exact le_rfl
  have hu₀_eucl_cd : ContDiff ℝ ∞ u₀_eucl :=
    hu₀_cd.comp (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hcompat : TauCeti.PDE.SatisfiesNonlinearParabolicCompatibility Q Set.univ F g u₀_eucl := by
    refine TauCeti.PDE.satisfiesNonlinearParabolicCompatibility_stationary
      (fun x _ ↦ hu₀_eucl_cd.contDiffAt)
      (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · have hfr : x 0 = -R ∨ x 0 = R := (mem_frontier_Ioo_fin1 hR_pos x).mp hx.2
      have hge : R - 1 / 4 ≤ |x 0| := by
        rcases hfr with hL | hR'
        · rw [hL, abs_neg, abs_of_pos hR_pos]; linarith
        · rw [hR', abs_of_pos hR_pos]; linarith
      exact hu₀_collar (x 0) hge
    · have hfr : x 0 = -R ∨ x 0 = R := (mem_frontier_Ioo_fin1 hR_pos x).mp hx.2
      have hlt : R - 1 / 4 < |x 0| := by
        rcases hfr with hL | hR'
        · rw [hL, abs_neg, abs_of_pos hR_pos]; linarith
        · rw [hR', abs_of_pos hR_pos]; linarith
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | R - 1 / 4 < |y 0|} :=
        isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).continuous)
      have hev_const : u₀_eucl =ᶠ[𝓝 x] fun _ ↦ c_bdry := by
        filter_upwards [hopen.mem_nhds hlt] with y hy
        exact hu₀_collar (y 0) (le_of_lt hy)
      filter_upwards [hev_const.eventually_nhds] with y hy
      have hhess : TauCeti.PDE.hessianMatrix u₀_eucl y = 0 := by
        have hfd : fderiv ℝ u₀_eucl =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [hy.eventually_nhds] with z hz
          rw [Filter.EventuallyEq.fderiv_eq hz]; simp
        ext i j
        rw [TauCeti.PDE.hessianMatrix_apply, hfd.fderiv_eq]
        simp
      simp [F, hhess]
  have hcompat_collar : TauCeti.PDE.SatisfiesNonlinearParabolicCompatibility Q Set.univ
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀_eucl := by
    have heq : (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) = F :=
      funext fun x ↦ funext fun z ↦ funext fun p ↦ funext fun r ↦ (hF_eq x z p r).symm
    rw [heq]
    exact hcompat
  have ha_sm : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦ a q.1 q.2.1 q.2.2) := by
    have hp0 : ContDiff ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
        contDiff_snd.snd
    have hmd := (modifiedDiffusivity_contDiff hm).comp (contDiff_snd.fst.prodMk hp0)
    exact hmd.smul contDiff_const
  let lam_init : ℝ := 1 / (max (m / 2) M * (1 + B₁ ^ 2) ^ (3 / 2 : ℝ))
  let Lam_init : ℝ := 4 / m
  have hmax_pos : 0 < max (m / 2) M :=
    lt_of_lt_of_le hm (hcm.trans (hcM.trans (le_max_right _ _)))
  have hlam_init : 0 < lam_init :=
    div_pos zero_lt_one (mul_pos hmax_pos (Real.rpow_pos_of_pos (by positivity) _))
  have hLam_init : lam_init ≤ Lam_init := by
    rw [show Lam_init = 1 / (m / 4) by dsimp only [Lam_init]; ring]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hge1 : 1 ≤ (1 + B₁ ^ 2) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [sq_nonneg B₁]) (by norm_num)
    have hge_m : m / 4 ≤ max (m / 2) M := by
      linarith [le_max_right (m / 2) M, hcm.trans hcM]
    nlinarith
  have hpar_init : ∀ x ∈ closure Q,
      TauCeti.PDE.IsUniformlyParabolicMatrix lam_init Lam_init
        (TauCeti.PDE.matrixPartialDeriv
          (F x (u₀_eucl x) (_root_.gradient u₀_eucl x))
          (TauCeti.PDE.hessianMatrix u₀_eucl x)) := by
    intro x hx
    have hx0 : x 0 ∈ Set.Icc (-R) R := (mem_closure_Ioo_fin1 hR_pos x).mp hx
    have hmpd : TauCeti.PDE.matrixPartialDeriv
        (F x (u₀_eucl x) (_root_.gradient u₀_eucl x))
        (TauCeti.PDE.hessianMatrix u₀_eucl x) =
        a x (u₀_eucl x) (_root_.gradient u₀_eucl x) :=
      TauCeti.PDE.matrixPartialDeriv_trace_mul (fun Rmat ↦ by simp [F, a]) _
    rw [hmpd]
    have hz : |u₀_eucl x| ≤ M := by
      have hb := hu₀_bd (x 0) hx0
      exact abs_le.mpr ⟨by linarith, hb.2⟩
    have hp : |_root_.gradient u₀_eucl x 0| ≤ B₁ := by
      rw [gradient_fin1_eq_deriv (hu₀_eucl_cd.differentiable (by simp) x)]
      have heq : (fun y ↦ u₀_eucl (realToEuclFin1 y)) = u₀ := by
        ext y; dsimp only [u₀_eucl]; rw [realToEuclFin1_apply]
      rw [heq]
      exact hu₀_grad (x 0) hx0
    exact TauCeti.PDE.isUniformlyParabolicMatrix_smul_one hlam_init
      (modifiedDiffusivity_ge_of_bounds hm hz hp) (modifiedDiffusivity_le_four_div hm _ _)
  obtain ⟨u_eucl, hu_sm, _, hu_pde, hu_init, hu_bdry⟩ :=
    TauCeti.PDE.exists_global_smooth_parabolic_ibvp (n := 1) (Q := Q)
      (Ω_jet := Set.univ) (U_init := Set.univ) (U_collar := Set.univ) (U'_collar := Set.univ)
      (F := F) (a := a) (b_ql := b_ql) (g := g) (u₀ := u₀_eucl)
      Nat.one_pos hQ isOpen_univ (fun _ _ _ _ _ _ _ _ _ _ _ ↦ trivial)
      hF_sm hF_conc isOpen_univ (Set.subset_univ _) (fun _ _ ↦ contDiffAt_const)
      (fun x _ ↦ hu₀_eucl_cd.contDiffAt) hcompat (fun _ _ ↦ trivial)
      hlam_init hLam_init hpar_init isOpen_univ isOpen_univ Subset.rfl
      (Set.subset_univ _) (Set.subset_univ _) ha_sm
      (fun _ _ _ ↦ Matrix.isSymm_one.smul _) contDiff_const hcompat_collar
      (fun x _ z p Rmat ↦ hF_eq x z p Rmat)
      (finiteInterval_gcf_apriori hm hcm hcM hR hu₀_cd hu₀_bd hu₀_grad hu₀_hess)
  let u : ℝ → ℝ → ℝ := fun x t ↦ u_eucl (realToEuclFin1 x) t
  have hu_cd_res : ∀ x ∈ Set.Icc (-R) R, ∀ t ≥ 0,
      ContDiffAt ℝ ∞ (uncurry u) (x, t) := fun x hx t ht ↦ by
    have hxcl : realToEuclFin1 x ∈ closure Q := by
      refine (mem_closure_Ioo_fin1 hR_pos _).mpr ?_; rwa [realToEuclFin1_apply]
    have hcomp_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (realToEuclFin1 p.1, p.2)) :=
      (realToEuclFin1.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hu_sm (realToEuclFin1 x) hxcl t ht).comp (x, t) hcomp_cd.contDiffAt
  have hu_init_res : ∀ x ∈ Set.Icc (-R) R, u x 0 = u₀ x := fun x hx ↦ by
    have hxcl : realToEuclFin1 x ∈ closure Q := by
      refine (mem_closure_Ioo_fin1 hR_pos _).mpr ?_; rwa [realToEuclFin1_apply]
    have h := hu_init (realToEuclFin1 x) hxcl
    simp only [u₀_eucl, realToEuclFin1_apply] at h
    exact h
  have hu_bdry_res : ∀ t ≥ 0, u (-R) t = c_bdry ∧ u R t = c_bdry := fun t ht ↦ by
    have hL : realToEuclFin1 (-R) ∈ frontier Q := by
      refine (mem_frontier_Ioo_fin1 hR_pos _).mpr (Or.inl ?_); rw [realToEuclFin1_apply]
    have hR' : realToEuclFin1 R ∈ frontier Q := by
      refine (mem_frontier_Ioo_fin1 hR_pos _).mpr (Or.inr ?_); rw [realToEuclFin1_apply]
    exact ⟨by simpa [u, g] using hu_bdry _ hL t ht,
      by simpa [u, g] using hu_bdry _ hR' t ht⟩
  have hu_mod_res : ∀ x ∈ Set.Ioo (-R) R, ∀ t > 0, modifiedParabolicOp m u x t = 0 := by
    intro x hx t ht
    have hxQ : realToEuclFin1 x ∈ Q := by
      change -R < realToEuclFin1 x 0 ∧ realToEuclFin1 x 0 < R
      rwa [realToEuclFin1_apply]
    have hp := hu_pde (realToEuclFin1 x) hxQ t ht
    have hcd2 : ContDiffAt ℝ 2 (fun y ↦ u_eucl y t) (realToEuclFin1 x) :=
      ((hu_sm (realToEuclFin1 x) (subset_closure hxQ) t ht.le).comp (realToEuclFin1 x)
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
    have hgr := gradient_fin1_eq_deriv (hcd2.differentiableAt (by norm_num))
    have hhs := hessianMatrix_fin1_eq_deriv_deriv hcd2
    simp only [realToEuclFin1_apply, F] at hgr hhs hp
    rw [modifiedParabolicOp_def, ← hgr, ← hhs]
    change -deriv (u_eucl (realToEuclFin1 x)) t +
      modifiedDiffusivity m (u_eucl (realToEuclFin1 x) t)
        (_root_.gradient (fun z ↦ u_eucl z t) (realToEuclFin1 x) 0) *
        TauCeti.PDE.hessianMatrix (fun z ↦ u_eucl z t) (realToEuclFin1 x) 0 0 = 0
    linarith
  have hu_bd_res : ∀ x ∈ Set.Icc (-R) R, ∀ t ≥ 0, m ≤ u x t ∧ u x t ≤ M := by
    intro x hx t ht
    let T : ℝ := max t 1
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    have ht_mem : t ∈ Set.Icc 0 T := ⟨ht, le_max_left t 1⟩
    have hcd_Icc : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (uncurry u) z :=
      fun z hz ↦ (hu_cd_res z.1 hz.1 z.2 hz.2.1).of_le (by norm_num)
    have hbd := finiteInterval_modifiedOp_le_and_ge hm hR_pos hT
      (fun p hp ↦ (hcd_Icc p hp).continuousAt.continuousWithinAt)
      (fun y hy s hs ↦
        ((hcd_Icc (y, s) ⟨Set.Ioo_subset_Icc_self hy, Set.Ioo_subset_Icc_self hs⟩).comp y
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
      (fun y hy s hs ↦ by
        have hslice : ContDiffAt ℝ 3 (fun z ↦ u z s) y :=
          (hcd_Icc (y, s) ⟨Set.Ioo_subset_Icc_self hy, Set.Ioo_subset_Icc_self hs⟩).comp y
            (contDiffAt_id.prodMk contDiffAt_const)
        have hd1 : ContDiffAt ℝ 2 (deriv (fun z ↦ u z s)) y := by
          have hfd := (hslice.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply
            (contDiffAt_const (c := (1 : ℝ)))
          refine hfd.congr_of_eventuallyEq ?_
          filter_upwards [hslice.eventually (by norm_num)] with z hz
          simp [fderiv_eq_smul_deriv]
        exact hd1.differentiableAt (by norm_num))
      (fun y hy s hs ↦
        ((hcd_Icc (y, s) ⟨Set.Ioo_subset_Icc_self hy, Set.Ioo_subset_Icc_self hs⟩).comp s
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num))
      (fun y hy s hs ↦ hu_mod_res y hy s hs.1)
      (fun y hy ↦ by rw [hu_init_res y hy]; exact hu₀_bd y hy)
      (fun s hs ↦ by rw [(hu_bdry_res s hs.1).1]; exact ⟨hcm, hcM⟩)
      (fun s hs ↦ by rw [(hu_bdry_res s hs.1).2]; exact ⟨hcm, hcM⟩)
    exact (hbd x hx t ht_mem).1
  refine ⟨u, hu_cd_res, hu_bd_res, hu_init_res, hu_bdry_res, fun x hx t ht ↦ ?_⟩
  have hmod := hu_mod_res x hx t ht
  refine ⟨?_, hmod⟩
  have hlo : m ≤ u x t := (hu_bd_res x (Set.Ioo_subset_Icc_self hx) t ht.le).1
  have hg_eq : smoothTruncG m (u x t) = u x t := smoothTruncG_eq_id hm (by linarith)
  rw [modifiedParabolicOp_def, modifiedDiffusivity_def, hg_eq, one_div_mul_eq_div] at hmod
  rw [isGaussCurvatureFlowPDE_iff]
  linarith

end

end Papers.arxiv_2401_02768
