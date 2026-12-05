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

public import Papers.arxiv_2401_02768.BernsteinEstimate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# 1D `C^{2;1}` A Priori Estimates for `|u_t|` and `|u_xx|`

Derives the 1D `C^{2;1}` a priori bounds on `|u_t|` and `|u_xx|` needed to apply
`exists_global_smooth_parabolic_ibvp` on `[-R, R] × [0, T]`:
1. `deriv_t_pde` and `deriv_gradSq_pde`: exact linearized parabolic PDEs satisfied by `u_t` and
   `u_x ^ 2` for a `C³` positive solution of Gauss curvature flow.
2. `finiteInterval_timeDeriv_upper_le`: upper bound `u_t ≤ M_t0` from `L(u_t) = u_t^2 / u ≥ 0`.
3. `finiteInterval_neg_timeDeriv_add_gradSq_le`, `finiteInterval_timeDeriv_abs_le`, and
   `finiteInterval_secondSpatialDeriv_abs_le`: lower-time / gradient-squared comparison bound on
   `-u_t + (1 / m^2) u_x^2` yielding uniform bounds on `|u_t|` and `|u_xx|`.

## Source correspondence

* Supports Section 3–5 smooth approximation and Schauder continuation on `[-R, R] × [0, T]` for
  `arXiv:2401.02768`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff

/-! ### 1. Slice Calculus, Schwarz Symmetry, and PDE Extension Helpers -/

private lemma rpow_three_halves {d : ℝ} (hd : 0 ≤ d) :
    d ^ (3 / 2 : ℝ) = (d ^ (1 / 2 : ℝ)) ^ 3 := by
  rw [← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hd]
  congr 1; norm_num

private lemma rpow_five_halves {d : ℝ} (hd : 0 ≤ d) :
    d ^ (5 / 2 : ℝ) = (d ^ (1 / 2 : ℝ)) ^ 5 := by
  rw [← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) 5, ← Real.rpow_mul hd]
  congr 1; norm_num

private lemma rpow_half_sq {d : ℝ} (hd : 0 ≤ d) :
    (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
  rw [← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hd]
  norm_num

private lemma slice_deriv_x_contDiff {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (x, t) := by
  have hfd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) (x, t) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  have hd : DifferentiableAt ℝ (Function.uncurry u) p := hp.differentiableAt (by norm_num)
  exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u) (s := p.1) (b := p.2) hd).deriv

private lemma slice_deriv_t_contDiff {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (x, t) := by
  have hfd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) (x, t) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  have hd : DifferentiableAt ℝ (Function.uncurry u) p := hp.differentiableAt (by norm_num)
  exact (TauCeti.hasDerivAt_slice_right (u := Function.uncurry u) (a := p.1) (t := p.2) hd).deriv

private lemma slice_deriv_xx_contDiff {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) (x, t) := by
  have hfd2 : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (1, 0) (1, 0)) (x, t) :=
    (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine hfd2.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  have hev_x : (fun y : ℝ ↦ deriv (fun z ↦ u z p.2) y) =ᶠ[𝓝 p.1]
      (fun y : ℝ ↦ fderiv ℝ (Function.uncurry u) (y, p.2) (1, 0)) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hp.eventually (by simp))] with y hy
    exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u)
      (hy.differentiableAt (by norm_num))).deriv
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) p :=
    (hp.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [hev_x.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fderiv (1, 0)).deriv]

private lemma hd_u_x_x {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) (deriv (deriv (fun z ↦ u z t)) x) x :=
  have hd : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x :=
    ((slice_deriv_x_contDiff hu).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by norm_num)
  hd.hasDerivAt

private lemma hd_u_x_t {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ u z s) x)
      (deriv (fun s ↦ deriv (fun z ↦ u z s) x) t) t :=
  have hd : DifferentiableAt ℝ (fun s ↦ deriv (fun z ↦ u z s) x) t :=
    ((slice_deriv_x_contDiff hu).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)
  hd.hasDerivAt

private lemma hd_u_xx_x {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun y ↦ deriv (deriv (fun z ↦ u z t)) y)
      (deriv (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) x) x :=
  have hd : DifferentiableAt ℝ (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) x :=
    ((slice_deriv_xx_contDiff hu).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by norm_num)
  hd.hasDerivAt

private lemma hd_u_xx_t {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ deriv (deriv (fun z ↦ u z s)) x)
      (deriv (fun s ↦ deriv (deriv (fun z ↦ u z s)) x) t) t :=
  have hd : DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun z ↦ u z s)) x) t :=
    ((slice_deriv_xx_contDiff hu).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)
  hd.hasDerivAt

private lemma hd_u_t_x {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun y ↦ deriv (u y) t) (deriv (fun y ↦ deriv (u y) t) x) x :=
  have hd : DifferentiableAt ℝ (fun y ↦ deriv (u y) t) x :=
    ((slice_deriv_t_contDiff hu).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by norm_num)
  hd.hasDerivAt

private lemma hd_u_t_t {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (deriv (u x)) (deriv (deriv (u x)) t) t :=
  have hd : DifferentiableAt ℝ (deriv (u x)) t :=
    ((slice_deriv_t_contDiff hu).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)
  hd.hasDerivAt

private lemma hd_u_t_xx {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ deriv (u z) t) y)
      (deriv (deriv (fun y ↦ deriv (u y) t)) x) x := by
  have hc : ContDiffAt ℝ 2 (fun y ↦ deriv (u y) t) x :=
    (slice_deriv_t_contDiff hu).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hfd := (hc.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hc' : ContDiffAt ℝ 1 (fun y ↦ deriv (fun z ↦ deriv (u z) t) y) x := by
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (by simp)] with y hy
    have hd : DifferentiableAt ℝ (fun z ↦ deriv (u z) t) y := hy.differentiableAt (by norm_num)
    simp [fderiv_eq_smul_deriv]
  exact (hc'.differentiableAt (by norm_num)).hasDerivAt

private lemma schwarz_xt_tx {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ deriv (fun z ↦ u z s) x) t = deriv (fun y ↦ deriv (u y) t) x := by
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x, t) :=
    (hu.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hev_s : (fun s ↦ deriv (fun z ↦ u z s) x) =ᶠ[𝓝 t]
      (fun s ↦ fderiv ℝ (Function.uncurry u) (x, s) (1, 0)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hu.eventually (by simp))] with s hs
    exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u)
      (hs.differentiableAt (by norm_num))).deriv
  have hev_y : (fun y ↦ deriv (u y) t) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (Function.uncurry u) (y, t) (0, 1)) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hu.eventually (by simp))] with y hy
    exact (TauCeti.hasDerivAt_slice_right (u := Function.uncurry u)
      (hy.differentiableAt (by norm_num))).deriv
  rw [hev_s.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_snd hd_fd (1, 0)).deriv,
    hev_y.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fd (0, 1)).deriv]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)

private lemma schwarz_xxt_txx {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ deriv (deriv (fun z ↦ u z s)) x) t =
      deriv (deriv (fun y ↦ deriv (u y) t)) x := by
  have hfd2 : ContDiffAt ℝ 2 (fderiv ℝ (Function.uncurry u)) (x, t) :=
    hu.fderiv_right (m := 2) (by norm_num)
  have hd_fd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (Function.uncurry u))) (x, t) :=
    (hfd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev_s : (fun s ↦ deriv (deriv (fun z ↦ u z s)) x) =ᶠ[𝓝 t]
      (fun s ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, s) (1, 0) (1, 0)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hu.eventually (by simp))] with s hs
    have hd_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x, s) :=
      (hs.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    have hev_x : (fun y ↦ deriv (fun z ↦ u z s) y) =ᶠ[𝓝 x]
        (fun y ↦ fderiv ℝ (Function.uncurry u) (y, s) (1, 0)) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hs.eventually (by simp))] with y hy
      exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u)
        (hy.differentiableAt (by norm_num))).deriv
    rw [hev_x.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fd (1, 0)).deriv]
  have hs1 : deriv (fun s ↦ deriv (deriv (fun z ↦ u z s)) x) t =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (Function.uncurry u))) (x, t) (0, 1) (1, 0) (1, 0) := by
    rw [hev_s.deriv_eq]
    simpa only [map_zero, add_zero] using
      ((TauCeti.hasDerivAt_fderiv_apply_snd hd_fd2 (1, 0)).clm_apply
        (hasDerivAt_const t (1, 0))).deriv
  have hev_y : (fun y ↦ deriv (fun z ↦ deriv (u z) t) y) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, t) (0, 1) (1, 0)) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hu.eventually (by simp))] with y hy
    dsimp only [id_eq] at hy
    have hev_y' : (fun z ↦ deriv (u z) t) =ᶠ[𝓝 y]
        (fun z ↦ fderiv ℝ (Function.uncurry u) (z, t) (0, 1)) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hy.eventually (by simp))] with z hz
      dsimp only [id_eq] at hz
      exact (TauCeti.hasDerivAt_slice_right (u := Function.uncurry u)
        (hz.differentiableAt (by norm_num))).deriv
    have hd_fd_y : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (y, t) :=
      (hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    rw [hev_y'.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fd_y (0, 1)).deriv,
      (hy.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)]
  have ht2 : deriv (deriv (fun y ↦ deriv (u y) t)) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (Function.uncurry u))) (x, t) (1, 0) (0, 1) (1, 0) := by
    rw [hev_y.deriv_eq]
    simpa only [map_zero, add_zero] using
      ((TauCeti.hasDerivAt_fderiv_apply_fst hd_fd2 (0, 1)).clm_apply
        (hasDerivAt_const x (1, 0))).deriv
  rw [hs1, ht2, (hfd2.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)]

private lemma deriv_eq_zero_of_eqOn_Icc {f : ℝ → ℝ} {T c t : ℝ} (hT : 0 < T)
    (ht : t ∈ Set.Icc 0 T) (heq : ∀ s ∈ Set.Icc 0 T, f s = c) :
    deriv f t = 0 :=
  ((hasDerivWithinAt_const t (Set.Icc 0 T) c).congr (fun s hs ↦ heq s hs)
    (heq t ht)).deriv_eq_zero (uniqueDiffOn_Icc hT t ht)

private lemma pde_extend_Icc {R T : ℝ} (hR : 0 < R) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_pos : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, 0 < u x t)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0 := by
  intro x hx t ht
  let F : ℝ × ℝ → ℝ := fun p ↦
    -deriv (u p.1) p.2 + deriv (deriv (fun y ↦ u y p.2)) p.1 /
      (u p.1 p.2 * (1 + deriv (fun y ↦ u y p.2) p.1 ^ 2) ^ (3 / 2 : ℝ))
  have hF_cont : ContinuousAt F (x, t) := by
    have hcd := hu_cd (x, t) ⟨hx, ht⟩
    have hu_c : ContinuousAt (Function.uncurry u) (x, t) := hcd.continuousAt
    have hux_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (x, t) :=
      (slice_deriv_x_contDiff hcd).continuousAt
    have hut_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (x, t) :=
      (slice_deriv_t_contDiff hcd).continuousAt
    have huxx_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) (x, t) :=
      (slice_deriv_xx_contDiff hcd).continuousAt
    have hden_pos : 0 < u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ) :=
      mul_pos (hu_pos x hx t ht) (Real.rpow_pos_of_pos (by positivity) _)
    have hden_c : ContinuousAt
        (fun p : ℝ × ℝ ↦ u p.1 p.2 * (1 + deriv (fun y ↦ u y p.2) p.1 ^ 2) ^ (3 / 2 : ℝ))
        (x, t) :=
      hu_c.mul (ContinuousAt.rpow (continuousAt_const.add (hux_c.pow 2))
        continuousAt_const (Or.inl (by positivity)))
    exact hut_c.neg.add (huxx_c.div hden_c hden_pos.ne')
  have hcl : (x, t) ∈ closure (Set.Ioo (-R) R ×ˢ Set.Ioo 0 T) := by
    rw [closure_prod_eq, closure_Ioo (by linarith : (-R : ℝ) ≠ R), closure_Ioo hT.ne]
    exact ⟨hx, ht⟩
  have hne : (𝓝[Set.Ioo (-R) R ×ˢ Set.Ioo 0 T] (x, t)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique
    (hF_cont.continuousWithinAt (s := Set.Ioo (-R) R ×ˢ Set.Ioo 0 T))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun p (hp : p ∈ Set.Ioo (-R) R ×ˢ Set.Ioo 0 T) ↦ (hpde p.1 hp.1 p.2 hp.2).symm))

private lemma gcf_pde_nhds_Ioo {R T : ℝ} {u : ℝ → ℝ → ℝ} {y s : ℝ}
    (hy : y ∈ Set.Ioo (-R) R) (hs : s ∈ Set.Ioo 0 T)
    (hpde : ∀ a ∈ Set.Ioo (-R) R, ∀ b ∈ Set.Ioo 0 T,
      -deriv (u a) b + deriv (deriv (fun z ↦ u z b)) a /
        (u a b * (1 + deriv (fun z ↦ u z b) a ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (y, s),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0 := by
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hy, hs⟩] with p hp
  exact hpde p.1 hp.1 p.2 hp.2

/-! ### 2. Linearized PDEs for `u_t` and `u_x ^ 2` -/

/-- Exact linearized parabolic PDE satisfied by `u_t`:
`-(u_t)_t + a (u_t)_{xx} + b (u_t)_x = u_t ^ 2 / u`. -/
theorem deriv_t_pde {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) (hu_pos : 0 < u x t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    -deriv (deriv (u x)) t +
      (1 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ))) *
        deriv (deriv (fun y ↦ deriv (u y) t)) x +
      (-3 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (5 / 2 : ℝ))) *
        deriv (fun y ↦ deriv (u y) t) x =
      deriv (u x) t ^ 2 / u x t := by
  have hpde_pt := hpde.self_of_nhds
  have hev_s : deriv (u x) =ᶠ[𝓝 t] fun s ↦
      deriv (deriv (fun z ↦ u z s)) x /
        (u x s * (1 + deriv (fun z ↦ u z s) x ^ 2) ^ (3 / 2 : ℝ)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hpde] with s hs
    dsimp only [id_eq] at hs
    linarith
  have hd_u : HasDerivAt (u x) (deriv (u x) t) t :=
    (TauCeti.hasDerivAt_slice_right (hu.differentiableAt (by norm_num))).deriv ▸
      TauCeti.hasDerivAt_slice_right (hu.differentiableAt (by norm_num))
  have hd_ux := hd_u_x_t hu
  have hd_uxx := hd_u_xx_t hu
  set ux := deriv (fun y ↦ u y t) x
  set uxx := deriv (deriv (fun y ↦ u y t)) x
  set uxt := deriv (fun s ↦ deriv (fun z ↦ u z s) x) t
  set uxxt := deriv (fun s ↦ deriv (deriv (fun z ↦ u z s)) x) t
  set ut := deriv (u x) t
  set d := 1 + ux ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_d : HasDerivAt (fun s ↦ 1 + deriv (fun z ↦ u z s) x ^ 2) (2 * ux * uxt) t := by
    convert (hd_ux.fun_pow 2).const_add (1 : ℝ) using 1
    ring
  have hd_pow : HasDerivAt (fun s ↦ (1 + deriv (fun z ↦ u z s) x ^ 2) ^ (3 / 2 : ℝ))
      (2 * ux * uxt * (3 / 2 : ℝ) * d ^ ((3 / 2 : ℝ) - 1)) t :=
    hd_d.rpow_const (Or.inl hd_pos.ne')
  have hd_den : HasDerivAt
      (fun s ↦ u x s * (1 + deriv (fun z ↦ u z s) x ^ 2) ^ (3 / 2 : ℝ))
      (ut * d ^ (3 / 2 : ℝ) +
        u x t * (2 * ux * uxt * (3 / 2 : ℝ) * d ^ ((3 / 2 : ℝ) - 1))) t :=
    hd_u.mul hd_pow
  have hden_ne : u x t * d ^ (3 / 2 : ℝ) ≠ 0 :=
    (mul_pos hu_pos (Real.rpow_pos_of_pos hd_pos _)).ne'
  have hutt : deriv (deriv (u x)) t =
      (uxxt * (u x t * d ^ (3 / 2 : ℝ)) -
        uxx * (ut * d ^ (3 / 2 : ℝ) +
          u x t * (2 * ux * uxt * (3 / 2 : ℝ) * d ^ ((3 / 2 : ℝ) - 1)))) /
        (u x t * d ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hev_s.deriv_eq, (hd_uxx.fun_div hd_den hden_ne).deriv]
  have hut_eq : ut = uxx / (u x t * d ^ (3 / 2 : ℝ)) := by linarith
  have huxx_eq : uxx = ut * (u x t * d ^ (3 / 2 : ℝ)) := by
    rw [hut_eq]; field_simp [hden_ne]
  have hsch1 : uxt = deriv (fun y ↦ deriv (u y) t) x := schwarz_xt_tx hu
  have hsch2 : uxxt = deriv (deriv (fun y ↦ deriv (u y) t)) x := schwarz_xxt_txx hu
  have hexp1 : (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) := by norm_num
  rw [hutt, hexp1, huxx_eq, rpow_three_halves hd_pos.le, rpow_five_halves hd_pos.le]
  rw [← hsch1, ← hsch2]
  generalize hs_def : d ^ (1 / 2 : ℝ) = s
  have hs_ne : s ≠ 0 := by rw [← hs_def]; exact (Real.rpow_pos_of_pos hd_pos _).ne'
  field_simp [hu_pos.ne', hs_ne]
  ring

/-- Exact parabolic PDE identity for `u_x ^ 2` with the same drift `b` as `deriv_t_pde`. -/
theorem deriv_gradSq_pde {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) (hu_pos : 0 < u x t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    -deriv (fun s ↦ deriv (fun z ↦ u z s) x ^ 2) t +
      (1 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ))) *
        deriv (deriv (fun y ↦ deriv (fun z ↦ u z t) y ^ 2)) x +
      (-3 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (5 / 2 : ℝ))) *
        deriv (fun y ↦ deriv (fun z ↦ u z t) y ^ 2) x =
      (2 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ))) *
        (deriv (deriv (fun y ↦ u y t)) x ^ 2 +
          (deriv (fun y ↦ u y t) x ^ 2 / u x t) * deriv (deriv (fun y ↦ u y t)) x) := by
  have hgt : deriv (fun s ↦ deriv (fun z ↦ u z s) x ^ 2) t =
      2 * deriv (fun y ↦ u y t) x * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t := by
    convert ((hd_u_x_t hu).fun_pow 2).deriv using 1
    ring
  have hgx_ev : deriv (fun y ↦ deriv (fun z ↦ u z t) y ^ 2) =ᶠ[𝓝 x]
      (fun y ↦ 2 * deriv (fun z ↦ u z t) y * deriv (deriv (fun z ↦ u z t)) y) := by
    have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 (Function.uncurry u) (y, t) :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hu.eventually (by simp))
    filter_upwards [hev_cd] with y hy
    convert ((hd_u_x_x hy).fun_pow 2).deriv using 1
    ring
  have hgx : deriv (fun y ↦ deriv (fun z ↦ u z t) y ^ 2) x =
      2 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x :=
    hgx_ev.self_of_nhds
  have hgxx : deriv (deriv (fun y ↦ deriv (fun z ↦ u z t) y ^ 2)) x =
      2 * deriv (deriv (fun y ↦ u y t)) x ^ 2 +
        2 * deriv (fun y ↦ u y t) x *
          deriv (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) x := by
    rw [hgx_ev.deriv_eq]
    have hd := ((hd_u_x_x hu).const_mul (2 : ℝ)).mul (hd_u_xx_x hu)
    convert hd.deriv using 1
    ring
  rw [hgt, hgx, hgxx, deriv_xt_eq_of_gcf_pde hu hu_pos hpde]
  set ux := deriv (fun y ↦ u y t) x
  set uxx := deriv (deriv (fun y ↦ u y t)) x
  set d := 1 + ux ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  rw [rpow_three_halves hd_pos.le, rpow_five_halves hd_pos.le]
  generalize hs_def : d ^ (1 / 2 : ℝ) = s at *
  have hs_ne : s ≠ 0 := by rw [← hs_def]; exact (Real.rpow_pos_of_pos hd_pos _).ne'
  have hs_sq : d = s ^ 2 := by rw [← hs_def]; exact (rpow_half_sq hd_pos.le).symm
  rw [hs_sq]
  field_simp [hu_pos.ne', hs_ne]
  ring

/-! ### 3. Uniform `|u_t|` and `|u_xx|` Bounds on `[-R, R] × [0, T]` -/

/-- Upper bound `u_t ≤ M_t0` on `[-R, R] × [0, T]` when `u(±R, t) = c_bdry`. -/
theorem finiteInterval_timeDeriv_upper_le {R T m c_bdry M_t0 : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_low : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, u (-R) t = c_bdry)
    (hright : ∀ t ∈ Set.Icc 0 T, u R t = c_bdry)
    (hinit : ∀ x ∈ Set.Icc (-R) R, deriv (u x) 0 ≤ M_t0) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, deriv (u x) t ≤ M_t0 := by
  have hw_le_Ioo : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Ioo 0 T, deriv (u x) t ≤ M_t0 := by
    intro x hx t₀ ht₀
    let w : ℝ → ℝ → ℝ := fun y s ↦ deriv (u y) s
    let A : ℝ → ℝ → ℝ := fun y s ↦
      1 / (u y s * (1 + deriv (fun z ↦ u z s) y ^ 2) ^ (3 / 2 : ℝ))
    let B : ℝ → ℝ → ℝ := fun y s ↦
      -3 * deriv (fun z ↦ u z s) y * deriv (deriv (fun z ↦ u z s)) y /
        (u y s * (1 + deriv (fun z ↦ u z s) y ^ 2) ^ (5 / 2 : ℝ))
    have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
        (Set.Icc (-R) R ×ˢ Set.Icc 0 t₀) := fun p hp ↦
      (slice_deriv_t_contDiff (hu_cd p
        ⟨hp.1, hp.2.1, hp.2.2.trans ht₀.2.le⟩)).continuousAt.continuousWithinAt
    refine finiteInterval_parabolic_le_of_subsolution (a := -R) (b := R) (T := t₀) (C₀ := M_t0)
      (by linarith) ht₀.1 (w := w) (A := A) (B := B) (wt := fun y s ↦ deriv (w y) s) hw_cont
      (fun y hy s hs ↦ by
        have hu_pos : 0 < u y s :=
          lt_of_lt_of_le hm (hu_low y (Set.Ioo_subset_Icc_self hy) s ⟨hs.1.le, hs.2.trans ht₀.2.le⟩)
        exact (div_pos one_pos (mul_pos hu_pos (Real.rpow_pos_of_pos (by positivity) _))).le)
      (fun y hy s hs ↦ (hd_u_t_x
        (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩)).differentiableAt)
      (fun y hy s hs ↦ (hd_u_t_xx
        (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩)).differentiableAt)
      (fun y hy s hs ↦ (hd_u_t_t
        (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩)).hasDerivWithinAt)
      (fun y hy s hs ↦ by
        have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht₀.2⟩
        have hcd := hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hsT.1.le, hsT.2.le⟩
        have hu_pos : 0 < u y s :=
          lt_of_lt_of_le hm (hu_low y (Set.Ioo_subset_Icc_self hy) s ⟨hsT.1.le, hsT.2.le⟩)
        have heq := deriv_t_pde hcd hu_pos (gcf_pde_nhds_Ioo hy hsT hpde)
        change 0 ≤ -deriv (deriv (u y)) s +
          A y s * deriv (deriv (fun z ↦ deriv (u z) s)) y +
          B y s * deriv (fun z ↦ deriv (u z) s) y
        rw [show -deriv (deriv (u y)) s +
            A y s * deriv (deriv (fun z ↦ deriv (u z) s)) y +
            B y s * deriv (fun z ↦ deriv (u z) s) y = deriv (u y) s ^ 2 / u y s from heq]
        exact div_nonneg (sq_nonneg _) hu_pos.le)
      (fun y hy ↦ hinit y hy)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2.le⟩
        have hz : deriv (u (-R)) s = 0 := deriv_eq_zero_of_eqOn_Icc hT hs' hleft
        have h0_mem : (-R) ∈ Set.Icc (-R) R := ⟨le_rfl, by linarith⟩
        have h_init0 : deriv (u (-R)) 0 = 0 :=
          deriv_eq_zero_of_eqOn_Icc hT ⟨le_rfl, hT.le⟩ hleft
        have hM_nn : 0 ≤ M_t0 := by linarith [hinit (-R) h0_mem, h_init0]
        simpa [w, hz] using hM_nn)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2.le⟩
        have hz : deriv (u R) s = 0 := deriv_eq_zero_of_eqOn_Icc hT hs' hright
        have hR_mem : R ∈ Set.Icc (-R) R := ⟨by linarith, le_rfl⟩
        have h_initR : deriv (u R) 0 = 0 :=
          deriv_eq_zero_of_eqOn_Icc hT ⟨le_rfl, hT.le⟩ hright
        have hM_nn : 0 ≤ M_t0 := by linarith [hinit R hR_mem, h_initR]
        simpa [w, hz] using hM_nn) x hx t₀ ⟨ht₀.1.le, le_rfl⟩
  intro x hx t ht
  rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
  · rw [← ht0]; exact hinit x hx
  · rcases eq_or_lt_of_le ht.2 with htT | ht_lt
    · rw [htT]
      have hcont : ContinuousWithinAt (fun s ↦ deriv (u x) s) (Set.Ioo 0 T) T :=
        (((slice_deriv_t_contDiff (hu_cd (x, T) ⟨hx, hT.le, le_rfl⟩)).continuousAt).comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      have hne : (𝓝[Set.Ioo 0 T] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
        exact ⟨hT.le, le_rfl⟩
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hw_le_Ioo x hx s hs)
    · exact hw_le_Ioo x hx t ⟨ht_pos, ht_lt⟩

private lemma neg_timeDeriv_add_gradSq_derivs {u : ℝ → ℝ → ℝ} {y s K C₁ : ℝ}
    (hcd : ContDiffAt ℝ 3 (Function.uncurry u) (y, s)) :
    let w : ℝ → ℝ → ℝ := fun z r ↦ -deriv (u z) r + K * deriv (fun q ↦ u q r) z ^ 2 - C₁ * r
    DifferentiableAt ℝ (fun z ↦ w z s) y ∧
    DifferentiableAt ℝ (deriv (fun z ↦ w z s)) y ∧
    HasDerivAt (w y)
      (-deriv (deriv (u y)) s + K * deriv (fun r ↦ deriv (fun z ↦ u z r) y ^ 2) s - C₁) s ∧
    deriv (w y) s =
      -deriv (deriv (u y)) s + K * deriv (fun r ↦ deriv (fun z ↦ u z r) y ^ 2) s - C₁ ∧
    deriv (fun z ↦ w z s) y =
      -deriv (fun z ↦ deriv (u z) s) y + K * deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2) y ∧
    deriv (deriv (fun z ↦ w z s)) y =
      -deriv (deriv (fun z ↦ deriv (u z) s)) y +
        K * deriv (deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2)) y := by
  intro w
  have hd_utx : HasDerivAt (fun z ↦ deriv (u z) s) (deriv (fun z ↦ deriv (u z) s) y) y :=
    hd_u_t_x hcd
  have hd_gx : HasDerivAt (fun z ↦ deriv (fun q ↦ u q s) z ^ 2)
      (deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2) y) y :=
    ((hd_u_x_x hcd).fun_pow 2).differentiableAt.hasDerivAt
  have hwx_eq : deriv (fun z ↦ w z s) y =
      -deriv (fun z ↦ deriv (u z) s) y + K * deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2) y := by
    simpa [w] using ((hd_utx.neg.add (hd_gx.const_mul K)).sub_const (C₁ * s)).deriv
  have hd_wx : DifferentiableAt ℝ (fun z ↦ w z s) y :=
    ((hd_utx.differentiableAt.neg.add (hd_gx.differentiableAt.const_mul K)).sub_const (C₁ * s))
  have hev_wx : deriv (fun z ↦ w z s) =ᶠ[𝓝 y] fun z ↦
      -deriv (fun r ↦ deriv (u r) s) z +
        K * (2 * deriv (fun r ↦ u r s) z * deriv (deriv (fun r ↦ u r s)) z) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hcd.eventually (by simp))] with z hz
    dsimp only [id_eq] at hz
    have hd_ux2 : HasDerivAt (fun r ↦ deriv (fun q ↦ u q s) r ^ 2)
        (2 * deriv (fun q ↦ u q s) z * deriv (deriv (fun q ↦ u q s)) z) z := by
      have hp := (hd_u_x_x hz).fun_pow 2
      simpa [Nat.cast_ofNat, mul_comm, mul_assoc] using hp
    have hd_wz : HasDerivAt (fun r ↦ w r s)
        (-deriv (fun r ↦ deriv (u r) s) z +
          K * (2 * deriv (fun r ↦ u r s) z * deriv (deriv (fun r ↦ u r s)) z)) z := by
      simpa [w] using ((hd_u_t_x hz).neg.add (hd_ux2.const_mul K)).sub_const (C₁ * s)
    exact hd_wz.deriv
  have hd_gxx_aux : DifferentiableAt ℝ
      (fun z ↦ 2 * deriv (fun r ↦ u r s) z * deriv (deriv (fun r ↦ u r s)) z) y :=
    (((hd_u_x_x hcd).const_mul (2 : ℝ)).mul (hd_u_xx_x hcd)).differentiableAt
  have hd_wxx : DifferentiableAt ℝ (deriv (fun z ↦ w z s)) y :=
    hev_wx.differentiableAt_iff.mpr
      ((hd_u_t_xx hcd).differentiableAt.neg.add (hd_gxx_aux.const_mul K))
  have hgx_eq : deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2) =ᶠ[𝓝 y]
      fun z ↦ 2 * deriv (fun q ↦ u q s) z * deriv (deriv (fun q ↦ u q s)) z := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hcd.eventually (by simp))] with z hz
    dsimp only [id_eq] at hz
    have hp := ((hd_u_x_x hz).fun_pow 2).deriv
    simpa [Nat.cast_ofNat, mul_comm, mul_assoc] using hp
  have hd_gxx : DifferentiableAt ℝ (deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2)) y :=
    hgx_eq.differentiableAt_iff.mpr hd_gxx_aux
  have hev_wx2 : deriv (fun z ↦ w z s) =ᶠ[𝓝 y] fun z ↦
      -deriv (fun r ↦ deriv (u r) s) z + K * deriv (fun r ↦ deriv (fun q ↦ u q s) r ^ 2) z := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hcd.eventually (by simp))] with z hz
    dsimp only [id_eq] at hz
    have hdg_z : HasDerivAt (fun r ↦ deriv (fun q ↦ u q s) r ^ 2)
        (deriv (fun r ↦ deriv (fun q ↦ u q s) r ^ 2) z) z :=
      ((hd_u_x_x hz).fun_pow 2).differentiableAt.hasDerivAt
    simpa [w] using (((hd_u_t_x hz).neg.add (hdg_z.const_mul K)).sub_const (C₁ * s)).deriv
  have hwxx_eq : deriv (deriv (fun z ↦ w z s)) y =
      -deriv (deriv (fun z ↦ deriv (u z) s)) y +
        K * deriv (deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2)) y := by
    rw [hev_wx2.deriv_eq]
    exact ((hd_u_t_xx hcd).neg.add (hd_gxx.hasDerivAt.const_mul K)).deriv
  have hd_c : HasDerivAt (fun r : ℝ ↦ C₁ * r) C₁ s := by
    simpa using (hasDerivAt_id s).const_mul C₁
  have hd_gt : HasDerivAt (fun r ↦ deriv (fun z ↦ u z r) y ^ 2)
      (deriv (fun r ↦ deriv (fun z ↦ u z r) y ^ 2) s) s :=
    ((hd_u_x_t hcd).fun_pow 2).differentiableAt.hasDerivAt
  have hd_wt : HasDerivAt (w y)
      (-deriv (deriv (u y)) s + K * deriv (fun r ↦ deriv (fun z ↦ u z r) y ^ 2) s - C₁) s :=
    ((hd_u_t_t hcd).neg.add (hd_gt.const_mul K)).sub hd_c
  exact ⟨hd_wx, hd_wxx, hd_wt, hd_wt.deriv, hwx_eq, hwxx_eq⟩

private lemma neg_timeDeriv_add_gradSq_pde_gt {R T m M₁ : ℝ} (hm : 0 < m)
    {u : ℝ → ℝ → ℝ} {y s : ℝ} (hy : y ∈ Set.Ioo (-R) R) (hs : s ∈ Set.Ioo 0 T)
    (hcd : ContDiffAt ℝ 3 (Function.uncurry u) (y, s))
    (hu_ge : m ≤ u y s) (hux_le : |deriv (fun z ↦ u z s) y| ≤ M₁)
    (hpde : ∀ a ∈ Set.Ioo (-R) R, ∀ b ∈ Set.Ioo 0 T,
      -deriv (u a) b + deriv (deriv (fun z ↦ u z b)) a /
        (u a b * (1 + deriv (fun z ↦ u z b) a ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    let K : ℝ := 1 / m ^ 2
    let C₁ : ℝ := K * M₁ ^ 4 / m ^ 3 + 1
    let w : ℝ → ℝ → ℝ := fun z r ↦ -deriv (u z) r + K * deriv (fun q ↦ u q r) z ^ 2 - C₁ * r
    let A : ℝ → ℝ → ℝ := fun z r ↦
      1 / (u z r * (1 + deriv (fun q ↦ u q r) z ^ 2) ^ (3 / 2 : ℝ))
    let B : ℝ → ℝ → ℝ := fun z r ↦
      -3 * deriv (fun q ↦ u q r) z * deriv (deriv (fun q ↦ u q r)) z /
        (u z r * (1 + deriv (fun q ↦ u q r) z ^ 2) ^ (5 / 2 : ℝ))
    0 < -deriv (w y) s + A y s * deriv (deriv (fun z ↦ w z s)) y +
      B y s * deriv (fun z ↦ w z s) y := by
  intro K C₁ w A B
  have hu_pos : 0 < u y s := lt_of_lt_of_le hm hu_ge
  have hpde_nhds := gcf_pde_nhds_Ioo hy hs hpde
  have hpde_pt := hpde y hy s hs
  have hdt := deriv_t_pde hcd hu_pos hpde_nhds
  have hdg := deriv_gradSq_pde hcd hu_pos hpde_nhds
  obtain ⟨_, _, _, hwt, hwx, hwxx⟩ := neg_timeDeriv_add_gradSq_derivs (K := K) (C₁ := C₁) hcd
  have hcomb : -deriv (w y) s + A y s * deriv (deriv (fun z ↦ w z s)) y +
      B y s * deriv (fun z ↦ w z s) y =
      -(deriv (u y) s ^ 2 / u y s) +
        2 * K * A y s * (deriv (deriv (fun z ↦ u z s)) y ^ 2 +
          (deriv (fun z ↦ u z s) y ^ 2 / u y s) * deriv (deriv (fun z ↦ u z s)) y) + C₁ := by
    rw [hwt, hwx, hwxx]
    have hlin :
        -(-deriv (deriv (u y)) s + K * deriv (fun r ↦ deriv (fun z ↦ u z r) y ^ 2) s - C₁) +
          A y s * (-deriv (deriv (fun z ↦ deriv (u z) s)) y +
            K * deriv (deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2)) y) +
          B y s * (-deriv (fun z ↦ deriv (u z) s) y +
            K * deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2) y) =
          -(-deriv (deriv (u y)) s + A y s * deriv (deriv (fun z ↦ deriv (u z) s)) y +
              B y s * deriv (fun z ↦ deriv (u z) s) y) +
            K * (-deriv (fun r ↦ deriv (fun z ↦ u z r) y ^ 2) s +
              A y s * deriv (deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2)) y +
              B y s * deriv (fun z ↦ deriv (fun q ↦ u q s) z ^ 2) y) + C₁ := by
      ring
    rw [hlin]
    dsimp only [A, B]
    rw [hdt, hdg]
    ring
  have hut_eq : deriv (u y) s = deriv (deriv (fun z ↦ u z s)) y * A y s := by
    dsimp only [A]
    rw [mul_one_div]
    linarith
  have hA_pos : 0 < A y s := by
    dsimp only [A]
    exact div_pos one_pos (mul_pos hu_pos (Real.rpow_pos_of_pos (by positivity) _))
  have hA_le : A y s ≤ 1 / m := by
    dsimp only [A]
    have hd_ge : 1 ≤ (1 + deriv (fun z ↦ u z s) y ^ 2) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [sq_nonneg (deriv (fun z ↦ u z s) y)]) (by norm_num)
    exact one_div_le_one_div_of_le hm (by nlinarith)
  have hKA : 0 ≤ (K - A y s / u y s) * A y s * deriv (deriv (fun z ↦ u z s)) y ^ 2 := by
    have h1 : A y s / u y s ≤ (1 / m) / m :=
      div_le_div₀ (by positivity) hA_le hm hu_ge
    have h2 : A y s / u y s ≤ K := h1.trans_eq (by dsimp only [K]; ring)
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h2) hA_pos.le) (sq_nonneg _)
  have hux4_bd : deriv (fun z ↦ u z s) y ^ 4 ≤ M₁ ^ 4 := by
    have hux_bd : deriv (fun z ↦ u z s) y ^ 2 ≤ M₁ ^ 2 := by
      rw [← sq_abs (deriv (fun z ↦ u z s) y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hux_le 2
    simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hux_bd 2
  have hterm_bd : K * A y s * (deriv (fun z ↦ u z s) y ^ 4 / u y s ^ 2) ≤
      K * M₁ ^ 4 / m ^ 3 := by
    have h_div : deriv (fun z ↦ u z s) y ^ 4 / u y s ^ 2 ≤ M₁ ^ 4 / m ^ 2 :=
      div_le_div₀ (by positivity) hux4_bd (sq_pos_of_pos hm) (by nlinarith)
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    calc K * A y s * (deriv (fun z ↦ u z s) y ^ 4 / u y s ^ 2)
        ≤ K * (1 / m) * (M₁ ^ 4 / m ^ 2) := by gcongr
      _ = K * M₁ ^ 4 / m ^ 3 := by ring
  have hident : -(deriv (u y) s ^ 2 / u y s) +
      2 * K * A y s * (deriv (deriv (fun z ↦ u z s)) y ^ 2 +
        (deriv (fun z ↦ u z s) y ^ 2 / u y s) * deriv (deriv (fun z ↦ u z s)) y) + C₁ =
      (K - A y s / u y s) * A y s * deriv (deriv (fun z ↦ u z s)) y ^ 2 +
        K * A y s * (deriv (deriv (fun z ↦ u z s)) y +
          deriv (fun z ↦ u z s) y ^ 2 / u y s) ^ 2 +
        (C₁ - K * A y s * (deriv (fun z ↦ u z s) y ^ 4 / u y s ^ 2)) := by
    rw [hut_eq]
    field_simp [hu_pos.ne']
    ring
  rw [hcomb, hident]
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hsq_nn : 0 ≤ K * A y s * (deriv (deriv (fun z ↦ u z s)) y +
      deriv (fun z ↦ u z s) y ^ 2 / u y s) ^ 2 :=
    mul_nonneg (mul_nonneg hK_nn hA_pos.le) (sq_nonneg _)
  have hC_gt : 0 < C₁ - K * A y s * (deriv (fun z ↦ u z s) y ^ 4 / u y s ^ 2) := by
    dsimp only [C₁] at *
    linarith
  linarith

/-- Lower-time-derivative / gradient-squared comparison bound on `[-R, R] × [0, T]`:
`-u_t + (1 / m^2) * u_x^2 ≤ M_t0 + (1 / m^2) * M₁^2 + ((1 / m^2) * M₁^4 / m^3 + 1) * T`. -/
theorem finiteInterval_neg_timeDeriv_add_gradSq_le {R T m c_bdry M₁ M_t0 : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_low : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hu_grad : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ M₁)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, u (-R) t = c_bdry)
    (hright : ∀ t ∈ Set.Icc 0 T, u R t = c_bdry)
    (hinit : ∀ x ∈ Set.Icc (-R) R, |deriv (u x) 0| ≤ M_t0) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      -deriv (u x) t + (1 / m ^ 2) * deriv (fun y ↦ u y t) x ^ 2 ≤
        M_t0 + (1 / m ^ 2) * M₁ ^ 2 + ((1 / m ^ 2) * M₁ ^ 4 / m ^ 3 + 1) * T := by
  let K : ℝ := 1 / m ^ 2
  let C₁ : ℝ := K * M₁ ^ 4 / m ^ 3 + 1
  have hK_nn : 0 ≤ K := by positivity
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hux_sq_bd : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      deriv (fun y ↦ u y t) x ^ 2 ≤ M₁ ^ 2 := fun x hx t ht ↦ by
    rw [← sq_abs (deriv (fun y ↦ u y t) x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu_grad x hx t ht) 2
  have hw_le_Ioo : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + K * deriv (fun y ↦ u y t) x ^ 2 ≤ M_t0 + K * M₁ ^ 2 + C₁ * T := by
    intro x hx t₀ ht₀
    let w : ℝ → ℝ → ℝ := fun y s ↦
      -deriv (u y) s + K * deriv (fun z ↦ u z s) y ^ 2 - C₁ * s
    let A : ℝ → ℝ → ℝ := fun y s ↦
      1 / (u y s * (1 + deriv (fun z ↦ u z s) y ^ 2) ^ (3 / 2 : ℝ))
    let B : ℝ → ℝ → ℝ := fun y s ↦
      -3 * deriv (fun z ↦ u z s) y * deriv (deriv (fun z ↦ u z s)) y /
        (u y s * (1 + deriv (fun z ↦ u z s) y ^ 2) ^ (5 / 2 : ℝ))
    have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
        (Set.Icc (-R) R ×ˢ Set.Icc 0 t₀) := fun p hp ↦ by
      have hcd := hu_cd p ⟨hp.1, hp.2.1, hp.2.2.trans ht₀.2.le⟩
      exact (((slice_deriv_t_contDiff hcd).continuousAt.neg.add
        (continuousAt_const.mul ((slice_deriv_x_contDiff hcd).continuousAt.pow 2))).sub
          (continuousAt_const.mul continuousAt_snd)).continuousWithinAt
    have hmp := finiteInterval_parabolic_le_of_strict_subsolution (a := -R) (b := R) (T := t₀)
      (C₀ := M_t0 + K * M₁ ^ 2) (by linarith) ht₀.1 (w := w) (A := A) (B := B)
      (wt := fun y s ↦ deriv (w y) s) hw_cont
      (fun y hy s hs ↦ by
        have hu_pos : 0 < u y s :=
          lt_of_lt_of_le hm (hu_low y (Set.Ioo_subset_Icc_self hy) s ⟨hs.1.le, hs.2.trans ht₀.2.le⟩)
        exact (div_pos one_pos (mul_pos hu_pos (Real.rpow_pos_of_pos (by positivity) _))).le)
      (fun y hy s hs ↦ (neg_timeDeriv_add_gradSq_derivs (K := K) (C₁ := C₁)
        (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩)).1)
      (fun y hy s hs ↦ (neg_timeDeriv_add_gradSq_derivs (K := K) (C₁ := C₁)
        (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩)).2.1)
      (fun y hy s hs ↦ by
        have ht_sub := neg_timeDeriv_add_gradSq_derivs (K := K) (C₁ := C₁)
          (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩)
        rw [ht_sub.2.2.2.1]
        exact ht_sub.2.2.1.hasDerivWithinAt)
      (fun y hy s hs ↦ by
        have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht₀.2⟩
        have hy' : y ∈ Set.Icc (-R) R := Set.Ioo_subset_Icc_self hy
        exact neg_timeDeriv_add_gradSq_pde_gt hm hy hsT (hu_cd (y, s) ⟨hy', hsT.1.le, hsT.2.le⟩)
          (hu_low y hy' s ⟨hsT.1.le, hsT.2.le⟩) (hu_grad y hy' s ⟨hsT.1.le, hsT.2.le⟩) hpde)
      (fun y hy ↦ by
        dsimp only [w]
        have h1 : -deriv (u y) 0 ≤ M_t0 := by linarith [(abs_le.mp (hinit y hy)).1]
        have h3 : K * deriv (fun z ↦ u z 0) y ^ 2 ≤ K * M₁ ^ 2 :=
          mul_le_mul_of_nonneg_left (hux_sq_bd y hy 0 ⟨le_rfl, hT.le⟩) hK_nn
        linarith)
      (fun s hs ↦ by
        dsimp only [w]
        have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2.le⟩
        have hz : deriv (u (-R)) s = 0 := deriv_eq_zero_of_eqOn_Icc hT hs' hleft
        have hM_t0_nn : 0 ≤ M_t0 := (abs_nonneg _).trans (hinit 0 ⟨by linarith, by linarith⟩)
        have h2 : K * deriv (fun z ↦ u z s) (-R) ^ 2 ≤ K * M₁ ^ 2 :=
          mul_le_mul_of_nonneg_left (hux_sq_bd (-R) ⟨le_rfl, by linarith⟩ s hs') hK_nn
        have hCs : 0 ≤ C₁ * s := mul_nonneg hC₁_pos.le hs.1
        linarith)
      (fun s hs ↦ by
        dsimp only [w]
        have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2.le⟩
        have hz : deriv (u R) s = 0 := deriv_eq_zero_of_eqOn_Icc hT hs' hright
        have hM_t0_nn : 0 ≤ M_t0 := (abs_nonneg _).trans (hinit 0 ⟨by linarith, by linarith⟩)
        have h2 : K * deriv (fun z ↦ u z s) R ^ 2 ≤ K * M₁ ^ 2 :=
          mul_le_mul_of_nonneg_left (hux_sq_bd R ⟨by linarith, le_rfl⟩ s hs') hK_nn
        have hCs : 0 ≤ C₁ * s := mul_nonneg hC₁_pos.le hs.1
        linarith)
    have hres := hmp x hx t₀ ⟨ht₀.1.le, le_rfl⟩
    dsimp only [w] at hres
    have hCt : C₁ * t₀ ≤ C₁ * T := mul_le_mul_of_nonneg_left ht₀.2.le hC₁_pos.le
    linarith
  intro x hx t ht
  rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
  · rw [← ht0]
    have h1 : -deriv (u x) 0 ≤ M_t0 := by linarith [(abs_le.mp (hinit x hx)).1]
    have h3 : K * deriv (fun y ↦ u y 0) x ^ 2 ≤ K * M₁ ^ 2 :=
      mul_le_mul_of_nonneg_left (hux_sq_bd x hx 0 ⟨le_rfl, hT.le⟩) hK_nn
    have hCT : 0 ≤ C₁ * T := mul_nonneg hC₁_pos.le hT.le
    dsimp only [K, C₁] at *
    linarith
  · rcases eq_or_lt_of_le ht.2 with htT | ht_lt
    · rw [htT]
      have hcont : ContinuousWithinAt
          (fun s ↦ -deriv (u x) s + (1 / m ^ 2) * deriv (fun y ↦ u y s) x ^ 2)
          (Set.Ioo 0 T) T := by
        have hcd := hu_cd (x, T) ⟨hx, hT.le, le_rfl⟩
        have hut_c : ContinuousAt (fun s ↦ deriv (u x) s) T :=
          (slice_deriv_t_contDiff hcd).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
        have hux_c : ContinuousAt (fun s ↦ deriv (fun y ↦ u y s) x) T :=
          (slice_deriv_x_contDiff hcd).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
        exact (hut_c.neg.add (continuousAt_const.mul (hux_c.pow 2))).continuousWithinAt
      have hne : (𝓝[Set.Ioo 0 T] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
        exact ⟨hT.le, le_rfl⟩
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hw_le_Ioo x hx s hs)
    · exact hw_le_Ioo x hx t ⟨ht_pos, ht_lt⟩

/-- Uniform `|u_t|` bound on `[-R, R] × [0, T]`. -/
theorem finiteInterval_timeDeriv_abs_le {R T m c_bdry M₁ M_t0 : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_low : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hu_grad : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ M₁)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, u (-R) t = c_bdry)
    (hright : ∀ t ∈ Set.Icc 0 T, u R t = c_bdry)
    (hinit : ∀ x ∈ Set.Icc (-R) R, |deriv (u x) 0| ≤ M_t0) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      |deriv (u x) t| ≤
        M_t0 + (1 / m ^ 2) * M₁ ^ 2 + ((1 / m ^ 2) * M₁ ^ 4 / m ^ 3 + 1) * T := by
  have hup := finiteInterval_timeDeriv_upper_le hR hT hm hu_cd hu_low hpde hleft hright
    (fun x hx ↦ le_of_abs_le (hinit x hx))
  have hlo := finiteInterval_neg_timeDeriv_add_gradSq_le hR hT hm hu_cd hu_low hu_grad hpde
    hleft hright hinit
  intro x hx t ht
  have h1 := hup x hx t ht
  have h2 := hlo x hx t ht
  have hsq : 0 ≤ (1 / m ^ 2) * deriv (fun y ↦ u y t) x ^ 2 := by positivity
  have hadd : 0 ≤ (1 / m ^ 2) * M₁ ^ 2 + ((1 / m ^ 2) * M₁ ^ 4 / m ^ 3 + 1) * T := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform `|u_xx|` bound on `[-R, R] × [0, T]`. -/
theorem finiteInterval_secondSpatialDeriv_abs_le {R T m M c_bdry M₁ M_t0 : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_low : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hu_up : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, u x t ≤ M)
    (hu_grad : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ M₁)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, u (-R) t = c_bdry)
    (hright : ∀ t ∈ Set.Icc 0 T, u R t = c_bdry)
    (hinit : ∀ x ∈ Set.Icc (-R) R, |deriv (u x) 0| ≤ M_t0) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      |deriv (deriv (fun y ↦ u y t)) x| ≤
        M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ) *
          (M_t0 + (1 / m ^ 2) * M₁ ^ 2 + ((1 / m ^ 2) * M₁ ^ 4 / m ^ 3 + 1) * T) := by
  have hpde_closed := pde_extend_Icc hR hT hu_cd
    (fun x hx t ht ↦ lt_of_lt_of_le hm (hu_low x hx t ht)) hpde
  have hut_bd := finiteInterval_timeDeriv_abs_le hR hT hm hu_cd hu_low hu_grad hpde
    hleft hright hinit
  intro x hx t ht
  have hu_pos : 0 < u x t := lt_of_lt_of_le hm (hu_low x hx t ht)
  have hden_pos : 0 < u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ) :=
    mul_pos hu_pos (Real.rpow_pos_of_pos (by positivity) _)
  have heq_pde := hpde_closed x hx t ht
  have huxx_eq : deriv (deriv (fun y ↦ u y t)) x =
      deriv (u x) t * (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) := by
    have h1 : deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) := by linarith
    rw [h1]
    field_simp [hden_pos.ne']
  have hux_sq : deriv (fun y ↦ u y t) x ^ 2 ≤ M₁ ^ 2 := by
    rw [← sq_abs (deriv (fun y ↦ u y t) x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu_grad x hx t ht) 2
  have hpow_le : (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ) ≤ (1 + M₁ ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hden_le : |u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)| ≤
      M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ) := by
    rw [abs_of_pos hden_pos]
    exact mul_le_mul (hu_up x hx t ht) hpow_le (Real.rpow_nonneg (by positivity) _)
      (hu_pos.le.trans (hu_up x hx t ht))
  rw [huxx_eq, abs_mul, mul_comm |deriv (u x) t| _]
  exact mul_le_mul hden_le (hut_bd x hx t ht) (abs_nonneg _)
    (mul_nonneg (hu_pos.le.trans (hu_up x hx t ht)) (Real.rpow_nonneg (by positivity) _))

end

end Papers.arxiv_2401_02768
