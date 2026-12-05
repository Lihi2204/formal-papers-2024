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

public import Papers.arxiv_2401_02768.GeometryDerivation
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2401_02768.ArzelaAscoliExhaustion
import Papers.arxiv_2401_02768.BernsteinEstimate
import Papers.arxiv_2401_02768.HolderFramework
import Papers.arxiv_2401_02768.InitialRegularization
import Papers.arxiv_2401_02768.LocalizedSchauder
import Papers.arxiv_2401_02768.MaximumPrinciples
import Papers.arxiv_2401_02768.ParabolicHolderAssembly
import Papers.arxiv_2401_02768.SecondOrderBounds
import Papers.arxiv_2401_02768.SmoothExistence
import Papers.arxiv_2401_02768.UniformSchauder

/-!
# Global Existence for Problem One (Repaired Theorem One)

Formalizes the repaired global existence theorem for Problem One in Jeffres & Solanilla
(`arXiv:2401.02768`, `main.tex` L60–65) on `ℝ × [0, T]`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `theoremOne_globalExistence`: for `f : TauCeti.CkHolderSpace 2 α ℝ ℝ` (`0 < α < 1`) with
  `f ≥ m > 0` and any `T > 0`, there exists `u : TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT`
  with `u(x, 0) = f(x)`, `m ≤ u ≤ ‖f‖`, and solving the Gauss curvature flow PDE everywhere on
  `ℝ × [0, T]`.

## Source correspondence

* Section 2, Theorem One (`main.tex` L60–65) and Sections 3–5 (`main.tex` L155–336):
  mollification + boundary-constant cutoff regularization (`InitialRegularization`), finite-interval
  smooth IBVP (`SmoothExistence`), repaired Bernstein gradient estimate (`BernsteinEstimate`),
  `C^{2;1}` bounds (`SecondOrderBounds`), localized `GlobalSchauder` estimates
  (`LocalizedSchauder`), and Arzelà–Ascoli exhaustion (`ArzelaAscoliExhaustion`).
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (CkHolderSpace ParabolicC2HolderSpace ParabolicSpaceTime)
open scoped ContDiff NNReal BoundedContinuousFunction

/-! ### 1. Shared `CkHolderSpace` and `C^{2;1}` Regularization Helpers -/

/-- Package a `C^2` real function with bounded `g, g', g''` and `α`-Hölder `g''` into
`TauCeti.CkHolderSpace 2 α ℝ ℝ` with explicit norm bound `M₀ + M₁ + M₂ + H₂`. -/
theorem ckHolderSpace_of_c2_holder {α : ℝ≥0} {g : ℝ → ℝ} {M₀ M₁ M₂ : ℝ} {H₂ : ℝ≥0}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hg_cd : ContDiff ℝ 2 g)
    (hg0 : ∀ x, |g x| ≤ M₀) (hg1 : ∀ x, |deriv g x| ≤ M₁)
    (hg2 : ∀ x, |deriv (deriv g) x| ≤ M₂) (hhold : HolderWith H₂ α (deriv (deriv g))) :
    ∃ G : CkHolderSpace 2 α ℝ ℝ, (∀ x, G x = g x) ∧ ‖G‖ ≤ M₀ + M₁ + M₂ + (H₂ : ℝ) := by
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C := by
    intro i hi
    have hnorm : ∀ x, ‖_root_.iteratedFDeriv ℝ i g x‖ = |iteratedDeriv i g x| := fun x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    interval_cases i
    · exact ⟨M₀, fun x ↦ by rw [hnorm, iteratedDeriv_zero]; exact hg0 x⟩
    · exact ⟨M₁, fun x ↦ by rw [hnorm, iteratedDeriv_one]; exact hg1 x⟩
    · exact ⟨M₂, fun x ↦ by rw [hnorm, iteratedDeriv_succ, iteratedDeriv_one]; exact hg2 x⟩
  have hholder_hw : HolderWith H₂ α (_root_.iteratedFDeriv ℝ 2 g) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    rw [dist_eq_norm]
    have hdiff := hhold.dist_le x y
    rw [Real.dist_eq] at hdiff
    refine (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_).trans hdiff
    rw [sub_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [smul_eq_mul, ← mul_sub, norm_mul, norm_prod, Real.norm_eq_abs]
    rw [mul_comm]
  let G := CkHolderSpace.ofContDiff g hg_cd hbdd hholder_hw.memHolder
  have hG_coe : ⇑G = g := CkHolderSpace.coe_ofContDiff g hg_cd hbdd hholder_hw.memHolder
  have h0 : ‖G.iteratedFDeriv 0‖ ≤ M₀ := by
    refine (BoundedContinuousFunction.norm_le hM₀).mpr fun x ↦ ?_
    rw [← G.iteratedFDeriv_eq 0 x, hG_coe, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
    change |iteratedDeriv 0 g x| ≤ M₀
    rw [iteratedDeriv_zero]
    exact hg0 x
  have h1 : ‖G.iteratedFDeriv 1‖ ≤ M₁ := by
    refine (BoundedContinuousFunction.norm_le hM₁).mpr fun x ↦ ?_
    rw [← G.iteratedFDeriv_eq 1 x, hG_coe, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
    change |iteratedDeriv 1 g x| ≤ M₁
    rw [iteratedDeriv_one]
    exact hg1 x
  have h2 : ‖G.iteratedFDeriv 2‖ ≤ M₂ := by
    refine (BoundedContinuousFunction.norm_le hM₂).mpr fun x ↦ ?_
    rw [← G.iteratedFDeriv_eq 2 x, hG_coe, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
    change |iteratedDeriv 2 g x| ≤ M₂
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hg2 x
  have hh : (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 (G : ℝ → ℝ)) : ℝ) ≤ (H₂ : ℝ) := by
    rw [hG_coe]
    exact_mod_cast hholder_hw.nnholderNorm_le
  refine ⟨G, congrFun hG_coe, ?_⟩
  rw [G.norm_eq, Fin.sum_univ_three]
  linarith

/-- Extract uniform `C^0`, `C^1`, and `C^2` bounds `‖f‖` from
`f : TauCeti.CkHolderSpace 2 α ℝ ℝ`. -/
theorem ckHolder_c2_bounds {α : ℝ≥0} (f : CkHolderSpace 2 α ℝ ℝ) (x : ℝ) :
    |f x| ≤ ‖f‖ ∧ |deriv (f : ℝ → ℝ) x| ≤ ‖f‖ ∧ |deriv (deriv (f : ℝ → ℝ)) x| ≤ ‖f‖ := by
  have h0 : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_apply_le x
  have h1 : |deriv (f : ℝ → ℝ) x| ≤ ‖f‖ := by
    have hnorm : |deriv (f : ℝ → ℝ) x| = ‖_root_.iteratedFDeriv ℝ 1 (f : ℝ → ℝ) x‖ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_one]
    rw [hnorm]
    exact f.norm_iteratedFDeriv_apply_le (by norm_num) x
  have h2 : |deriv (deriv (f : ℝ → ℝ)) x| ≤ ‖f‖ := by
    have hnorm : |deriv (deriv (f : ℝ → ℝ)) x| = ‖_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ) x‖ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_succ,
        iteratedDeriv_one]
    rw [hnorm]
    exact f.norm_iteratedFDeriv_apply_le le_rfl x
  exact ⟨h0, h1, h2⟩

/-- Compute `u_t(x, 0)` on `[-R, R]` from the interior PDE and initial spatial derivatives. -/
theorem smooth_timeDeriv_at_zero_bound {R T m : ℝ} (hR : 0 < R) (hT : 0 < T) (hm : 0 < m)
    {u₀ : ℝ → ℝ} (hu₀_cd : ContDiff ℝ ∞ u₀) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (uncurry u) z)
    (hu_low : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hu_init : ∀ x ∈ Set.Icc (-R) R, u x 0 = u₀ x)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    {B₂ : ℝ} (hB₂ : ∀ x ∈ Set.Icc (-R) R, |deriv (deriv u₀) x| ≤ B₂) :
    ∀ x ∈ Set.Icc (-R) R, |deriv (u x) 0| ≤ B₂ / m := by
  have hpde0 : ∀ x ∈ Set.Icc (-R) R,
      -deriv (u x) 0 + deriv (deriv (fun y ↦ u y 0)) x /
        (u x 0 * (1 + deriv (fun y ↦ u y 0) x ^ 2) ^ (3 / 2 : ℝ)) = 0 := by
    intro x hx
    let G : ℝ × ℝ → ℝ := fun p ↦
      -deriv (u p.1) p.2 + deriv (deriv (fun y ↦ u y p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun y ↦ u y p.2) p.1 ^ 2) ^ (3 / 2 : ℝ))
    have hcd := hu_cd (x, 0) ⟨hx, left_mem_Icc.mpr hT.le⟩
    have hfd_t : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p (0, 1)) (x, 0) :=
      (hcd.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const
    have ht_ev : (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) =ᶠ[𝓝 (x, 0)]
        fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p (0, 1) := by
      filter_upwards [hcd.eventually (by norm_num)] with p hp
      exact (TauCeti.hasDerivAt_slice_right (u := uncurry u)
        (hp.differentiableAt (by norm_num))).deriv
    have ht_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (x, 0) :=
      hfd_t.continuousAt.congr ht_ev.symm
    have hfd_x : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p (1, 0)) (x, 0) :=
      (hcd.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const
    have hx_ev : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) =ᶠ[𝓝 (x, 0)]
        fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p (1, 0) := by
      filter_upwards [hcd.eventually (by norm_num)] with p hp
      exact (TauCeti.hasDerivAt_slice_left (u := uncurry u)
        (hp.differentiableAt (by norm_num))).deriv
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
      mul_pos (hm.trans_le (hu_low x hx 0 (left_mem_Icc.mpr hT.le)))
        (Real.rpow_pos_of_pos (by positivity) _)
    have hden_c : ContinuousAt
        (fun p : ℝ × ℝ ↦ u p.1 p.2 * (1 + deriv (fun y ↦ u y p.2) p.1 ^ 2) ^ (3 / 2 : ℝ))
        (x, 0) :=
      hcd.continuousAt.mul
        ((continuousAt_const.add (hx_c.pow 2)).rpow continuousAt_const (Or.inr (by norm_num)))
    have hG_cont : ContinuousAt G (x, 0) := ht_c.neg.add (hxx_c.div hden_c hden_pos.ne')
    have hcl : (x, (0 : ℝ)) ∈ closure (Set.Ioo (-R) R ×ˢ Set.Ioo 0 T) := by
      rw [closure_prod_eq, closure_Ioo (neg_lt_self hR).ne, closure_Ioo hT.ne]
      exact ⟨hx, left_mem_Icc.mpr hT.le⟩
    have _ : (𝓝[Set.Ioo (-R) R ×ˢ Set.Ioo 0 T] (x, (0 : ℝ))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique
      (hG_cont.continuousWithinAt (s := Set.Ioo (-R) R ×ˢ Set.Ioo 0 T))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
        fun p (hp : p ∈ Set.Ioo (-R) R ×ˢ Set.Ioo 0 T) ↦ (hpde p.1 hp.1 p.2 hp.2).symm))
  have hv_cd : ∀ x ∈ Set.Icc (-R) R, ContDiffAt ℝ 3 (fun y ↦ u y 0) x := fun x hx ↦
    (hu_cd (x, 0) ⟨hx, left_mem_Icc.mpr hT.le⟩).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have heq_on : Set.EqOn (deriv (fun y ↦ u y 0)) (deriv u₀) (Set.Ioo (-R) R) := fun x hx ↦ by
    have hev : (fun y ↦ u y 0) =ᶠ[𝓝 x] u₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hu_init y (Set.Ioo_subset_Icc_self hy)
    exact hev.deriv_eq
  have heq2_on : Set.EqOn (deriv (deriv (fun y ↦ u y 0))) (deriv (deriv u₀)) (Set.Ioo (-R) R) :=
    fun x hx ↦ by
      have hev : deriv (fun y ↦ u y 0) =ᶠ[𝓝 x] deriv u₀ := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact heq_on hy
      exact hev.deriv_eq
  have hv2_cont : ContinuousOn (deriv (deriv (fun y ↦ u y 0))) (Set.Icc (-R) R) := fun x hx ↦ by
    have hv1 : ContDiffAt ℝ 2 (deriv (fun y ↦ u y 0)) x := by
      have hfd := ((hv_cd x hx).fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [(hv_cd x hx).eventually (by norm_num)] with y hy
      simp [fderiv_eq_smul_deriv]
    exact ((hv1.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x)).congr (by
        filter_upwards [hv1.eventually (by norm_num)] with y hy
        simp [fderiv_eq_smul_deriv]) |>.continuousWithinAt
  have hu2_cont : Continuous (deriv (deriv u₀)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu₀_cd).2).2.continuous
  have hcl : ∀ x ∈ Set.Icc (-R) R, x ∈ closure (Set.Ioo (-R) R) := by
    rw [closure_Ioo (neg_lt_self hR).ne]; exact fun x hx ↦ hx
  have hd2_Icc : ∀ x ∈ Set.Icc (-R) R,
      deriv (deriv (fun y ↦ u y 0)) x = deriv (deriv u₀) x := fun x hx ↦ by
    have _ : (𝓝[Set.Ioo (-R) R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl x hx)
    exact tendsto_nhds_unique ((hv2_cont x hx).mono Set.Ioo_subset_Icc_self)
      ((hu2_cont.continuousWithinAt (s := Set.Ioo (-R) R)).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (heq2_on hy).symm))
  intro x hx
  have heq : deriv (u x) 0 = deriv (deriv (fun y ↦ u y 0)) x /
      (u x 0 * (1 + deriv (fun y ↦ u y 0) x ^ 2) ^ (3 / 2 : ℝ)) := by
    linarith [hpde0 x hx]
  have hden_ge : m ≤ u x 0 * (1 + deriv (fun y ↦ u y 0) x ^ 2) ^ (3 / 2 : ℝ) := by
    have hpow : (1 : ℝ) ≤ (1 + deriv (fun y ↦ u y 0) x ^ 2) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [sq_nonneg (deriv (fun y ↦ u y 0) x)]) (by norm_num)
    nlinarith [hu_low x hx 0 (left_mem_Icc.mpr hT.le)]
  rw [heq, abs_div, hd2_Icc x hx, abs_of_pos (lt_of_lt_of_le hm hden_ge)]
  exact div_le_div₀ ((abs_nonneg _).trans (hB₂ x hx)) (hB₂ x hx) hm hden_ge

/-- Equivalence of spatial derivatives `u_x(x, 0) = u₀'(x)` on `[-R, R]`. -/
theorem smooth_spatialDeriv_at_zero_eq {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {u₀ : ℝ → ℝ} (hu₀_cd : ContDiff ℝ ∞ u₀) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (uncurry u) z)
    (hu_init : ∀ x ∈ Set.Icc (-R) R, u x 0 = u₀ x) :
    ∀ x ∈ Set.Icc (-R) R, deriv (fun y ↦ u y 0) x = deriv u₀ x := by
  have hv_cd : ∀ x ∈ Set.Icc (-R) R, ContDiffAt ℝ 3 (fun y ↦ u y 0) x := fun x hx ↦
    (hu_cd (x, 0) ⟨hx, left_mem_Icc.mpr hT.le⟩).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have heq_on : Set.EqOn (deriv (fun y ↦ u y 0)) (deriv u₀) (Set.Ioo (-R) R) := fun x hx ↦ by
    have hev : (fun y ↦ u y 0) =ᶠ[𝓝 x] u₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hu_init y (Set.Ioo_subset_Icc_self hy)
    exact hev.deriv_eq
  have hv1_cont : ContinuousOn (deriv (fun y ↦ u y 0)) (Set.Icc (-R) R) := fun x hx ↦
    (((hv_cd x hx).fderiv_right (m := (2 : ℕ∞)) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x)).congr (by
        filter_upwards [(hv_cd x hx).eventually (by norm_num)] with y hy
        simp [fderiv_eq_smul_deriv]) |>.continuousWithinAt
  have hu1_cont : Continuous (deriv u₀) := (contDiff_infty_iff_deriv.mp hu₀_cd).2.continuous
  have hcl : ∀ x ∈ Set.Icc (-R) R, x ∈ closure (Set.Ioo (-R) R) := by
    rw [closure_Ioo (neg_lt_self hR).ne]; exact fun x hx ↦ hx
  intro x hx
  have _ : (𝓝[Set.Ioo (-R) R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl x hx)
  exact tendsto_nhds_unique ((hv1_cont x hx).mono Set.Ioo_subset_Icc_self)
    ((hu1_cont.continuousWithinAt (s := Set.Ioo (-R) R)).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (heq_on hy).symm))

/-! ### 2. Approximation Sequence and Repaired Theorem One -/

private lemma theoremOne_approx_sequence {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    (f : CkHolderSpace 2 α ℝ ℝ) (hf_lo : ∀ x : ℝ, m ≤ f x) :
    ∃ (u : ℕ → ℝ → ℝ → ℝ) (M₁ M₂ M_t C_glob C_hol : ℝ),
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M_t ∧ 0 < C_glob ∧ C_glob ≤ C_hol ∧
      (∀ (k : ℕ) (x : ℝ), x ∈ Set.Icc (-((k : ℝ) + 4)) ((k : ℝ) + 4) → ∀ t ≥ 0,
        m ≤ u k x t ∧ u k x t ≤ ‖f‖) ∧
      (∀ (k : ℕ) (x : ℝ), |x| ≤ (k : ℝ) + 7 / 2 →
        |u k x 0 - f x| ≤ ‖f‖ * (1 / ((k : ℝ) + 1))) ∧
      (∀ (k : ℕ) (x : ℝ), x ∈ Set.Ioo (-((k : ℝ) + 4)) ((k : ℝ) + 4) → ∀ t > 0,
        IsGaussCurvatureFlowPDE (u k) x t) ∧
      (∀ N k : ℕ, N ≤ k →
        (∀ z ∈ exhaustionBox (fun _ ↦ T) N, ContDiffAt ℝ 3 (uncurry (u k)) z) ∧
        (∀ p ∈ exhaustionBox (fun _ ↦ T) N,
          |u k p.1 p.2| ≤ ‖f‖ ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M₁ ∧
          |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂ ∧ |deriv (u k p.1) p.2| ≤ M_t) ∧
        (∀ p₁ ∈ exhaustionBox (fun _ ↦ T) N, ∀ p₂ ∈ exhaustionBox (fun _ ↦ T) N,
          let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
            (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
          |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_hol * d ^ (α : ℝ) ∧
          |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
            C_hol * d ^ (α : ℝ) ∧
          |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 -
            deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤ C_glob * d ^ (α : ℝ) ∧
          |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_glob * d ^ (α : ℝ))) := by
  let M : ℝ := ‖f‖
  let c_bdry : ℝ := f 0
  have hf_abs : ∀ x : ℝ, |f x| ≤ M := fun x ↦ (ckHolder_c2_bounds f x).1
  have hf_hi : ∀ x : ℝ, f x ≤ M := fun x ↦ (abs_le.mp (hf_abs x)).2
  have hf_grad : ∀ x : ℝ, |deriv (f : ℝ → ℝ) x| ≤ M := fun x ↦ (ckHolder_c2_bounds f x).2.1
  have hf_grad_Icc : ∀ x : ℝ, -M ≤ deriv (f : ℝ → ℝ) x ∧ deriv (f : ℝ → ℝ) x ≤ M :=
    fun x ↦ abs_le.mp (hf_grad x)
  have hcm : m ≤ c_bdry := hf_lo 0
  have hcM : c_bdry ≤ M := hf_hi 0
  have hM_nn : 0 ≤ M := norm_nonneg f
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  let f_k : ℕ → ℝ → ℝ := fun k ↦ mollifiedInit (f : ℝ → ℝ) (δ k)
  let R_k : ℕ → ℝ := fun k ↦ (k : ℝ) + 4
  have hRk_ge2 : ∀ k, 2 ≤ R_k k := fun k ↦ by
    dsimp only [R_k]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hRk_pos : ∀ k, 0 < R_k k := fun k ↦ by linarith [hRk_ge2 k]
  let u₀_k : ℕ → ℝ → ℝ := fun k ↦ compactCompatInit (f_k k) c_bdry (R_k k)
  have hf_cd2 : ContDiff ℝ 2 (f : ℝ → ℝ) := f.contDiff
  have hf_cont : Continuous (f : ℝ → ℝ) := hf_cd2.continuous
  have hfk_cd_inf : ∀ k, ContDiff ℝ ∞ (f_k k) := fun k ↦ contDiff_mollifiedInit (hδ_pos k) hf_cont
  have hfk_bd : ∀ k x, m ≤ f_k k x ∧ f_k k x ≤ M := fun k x ↦
    mollifiedInit_mem_Icc (hδ_pos k) hf_cont (fun y ↦ ⟨hf_lo y, hf_hi y⟩) x
  have hfk_sub_bd : ∀ k x, |f_k k x - c_bdry| ≤ 2 * M := fun k x ↦ by
    have h1 := hfk_bd k x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hfk_grad : ∀ k x, |deriv (f_k k) x| ≤ M := fun k x ↦
    abs_le.mpr (deriv_mollifiedInit_mem_Icc (hδ_pos k) (hf_cd2.of_le one_le_two) hf_grad_Icc x)
  have hfk_hess : ∀ k x, |deriv (deriv (f_k k)) x| ≤ M := fun k x ↦
    (abs_deriv_deriv_mollifiedInit_le f (hδ_pos k) x).trans (f.norm_iteratedFDeriv_le 2)
  have hfk_hold : ∀ k, HolderWith (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ))) α
      (deriv (deriv (f_k k))) := fun k ↦ holderWith_deriv_deriv_mollifiedInit f (hδ_pos k)
  obtain ⟨C₁, C₂, hC₁_nn, hC₂_nn, hc2_bd⟩ :=
    compactCompatInit_c2_bounds (by positivity : 0 ≤ 2 * M) hM_nn hM_nn
  obtain ⟨H_u0, hu0_hold⟩ :=
    compactCompatInit_secondDeriv_holderWith (α := α)
      (H₂ := nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ))) hα₁.le
      (by positivity : 0 ≤ 2 * M) hM_nn hM_nn
  have hu0_cd_inf : ∀ k, ContDiff ℝ ∞ (u₀_k k) := fun k ↦
    contDiff_compactCompatInit le_rfl c_bdry (R_k k) (hfk_cd_inf k)
  have hu0_bd : ∀ k x, m ≤ u₀_k k x ∧ u₀_k k x ≤ M := fun k x ↦
    compactCompatInit_mem_Icc (hfk_bd k x) hcm hcM
  have hu0_c2 : ∀ k x, |deriv (u₀_k k) x| ≤ C₁ ∧ |deriv (deriv (u₀_k k)) x| ≤ C₂ := fun k x ↦
    hc2_bd c_bdry (R_k k) ((hfk_cd_inf k).of_le (by simp)) (hfk_sub_bd k) (hfk_grad k)
      (hfk_hess k) x
  have hu0_h : ∀ k, HolderWith H_u0 α (deriv (deriv (u₀_k k))) := fun k ↦
    hu0_hold c_bdry (R_k k) ((hfk_cd_inf k).of_le (by simp)) (hfk_sub_bd k) (hfk_grad k)
      (hfk_hess k) (hfk_hold k)
  let B₀_unif : ℝ := M + C₁ + C₂ + (H_u0 : ℝ)
  have hB₀_nn : 0 ≤ B₀_unif := by dsimp only [B₀_unif]; positivity
  have hu0_ck : ∀ k, ∃ G : CkHolderSpace 2 α ℝ ℝ,
      (∀ x, G x = u₀_k k x) ∧ ‖G‖ ≤ B₀_unif := fun k ↦
    ckHolderSpace_of_c2_holder hM_nn hC₁_nn hC₂_nn ((hu0_cd_inf k).of_le (by simp))
      (fun x ↦ abs_le.mpr ⟨by linarith [(hu0_bd k x).1], (hu0_bd k x).2⟩)
      (fun x ↦ (hu0_c2 k x).1) (fun x ↦ (hu0_c2 k x).2) (hu0_h k)
  let u₀_hol : ℕ → CkHolderSpace 2 α ℝ ℝ := fun k ↦ (hu0_ck k).choose
  have hu0_hol_eq : ∀ k x, u₀_hol k x = u₀_k k x := fun k ↦ (hu0_ck k).choose_spec.1
  have hu0_hol_bd : ∀ k, ‖u₀_hol k‖ ≤ B₀_unif := fun k ↦ (hu0_ck k).choose_spec.2
  have hsol_ex : ∀ k : ℕ, ∃ u : ℝ → ℝ → ℝ,
      (∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ≥ 0, ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ≥ 0, m ≤ u x t ∧ u x t ≤ M) ∧
      (∀ x ∈ Set.Icc (-R_k k) (R_k k), u x 0 = u₀_k k x) ∧
      (∀ t ≥ 0, u (-R_k k) t = c_bdry ∧ u (R_k k) t = c_bdry) ∧
      (∀ x ∈ Set.Ioo (-R_k k) (R_k k), ∀ t > 0,
        IsGaussCurvatureFlowPDE u x t ∧ modifiedParabolicOp m u x t = 0) := fun k ↦
    exists_smooth_finiteInterval_gcf_solution hm hcm hcM (hRk_ge2 k) (hu0_cd_inf k)
      (fun x _ ↦ hu0_bd k x) (fun x _ ↦ (hu0_c2 k x).1) (fun x _ ↦ (hu0_c2 k x).2)
      (fun _ hx ↦ compactCompatInit_eq_bdry hx)
  let u : ℕ → ℝ → ℝ → ℝ := fun k ↦ (hsol_ex k).choose
  have hu_cd : ∀ k x, x ∈ Set.Icc (-R_k k) (R_k k) → ∀ t ≥ 0,
      ContDiffAt ℝ ∞ (uncurry (u k)) (x, t) := fun k ↦ (hsol_ex k).choose_spec.1
  have hu_bd : ∀ k x, x ∈ Set.Icc (-R_k k) (R_k k) → ∀ t ≥ 0,
      m ≤ u k x t ∧ u k x t ≤ M := fun k ↦ (hsol_ex k).choose_spec.2.1
  have hu_init : ∀ k x, x ∈ Set.Icc (-R_k k) (R_k k) → u k x 0 = u₀_k k x :=
    fun k ↦ (hsol_ex k).choose_spec.2.2.1
  have hu_bdry : ∀ k t, t ≥ 0 → u k (-R_k k) t = c_bdry ∧ u k (R_k k) t = c_bdry :=
    fun k ↦ (hsol_ex k).choose_spec.2.2.2.1
  have hu_pde : ∀ k x, x ∈ Set.Ioo (-R_k k) (R_k k) → ∀ t > 0,
      IsGaussCurvatureFlowPDE (u k) x t ∧ modifiedParabolicOp m (u k) x t = 0 :=
    fun k ↦ (hsol_ex k).choose_spec.2.2.2.2
  have hu_cd3 : ∀ k, ∀ z ∈ Set.Icc (-R_k k) (R_k k) ×ˢ Set.Icc 0 T,
      ContDiffAt ℝ 3 (uncurry (u k)) z := fun k z hz ↦
    (hu_cd k z.1 hz.1 z.2 hz.2.1).of_le (by norm_num)
  let M₁ : ℝ := Real.sqrt (Real.exp (T / (2 * m ^ 3)) * (1 + C₁ ^ 2))
  have hM₁_nn : 0 ≤ M₁ := Real.sqrt_nonneg _
  have hu_grad_bd : ∀ k, ∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ∈ Set.Icc 0 T,
      |deriv (fun y ↦ u k y t) x| ≤ M₁ := by
    intro k
    have hc21 := c21_hyps_of_contDiff3 (hu_cd3 k)
    have hinit_grad : ∀ x ∈ Set.Icc (-R_k k) (R_k k),
        deriv (fun y ↦ u k y 0) x = deriv (u₀_k k) x :=
      smooth_spatialDeriv_at_zero_eq (hRk_pos k) hT (hu0_cd_inf k) (hu_cd3 k) (hu_init k)
    have hbdry_grad := finiteInterval_bdry_grad_le_of_compactData (hRk_pos k) hT hm
      (fun p hp ↦ (hu_cd3 k p hp).continuousAt.continuousWithinAt)
      (fun x hx ↦ hc21.2.1 x hx 0 (left_mem_Icc.mpr hT.le))
      (fun x hx ↦ by
        rw [hinit_grad x (Set.Ioo_subset_Icc_self hx)]
        exact (hu0_c2 k x).1)
      (fun t ht ↦ hu_bdry k t ht.1)
      (fun x hx t ht ↦ hc21.2.1 x hx t (Set.Ioo_subset_Icc_self ht))
      (fun x hx t ht ↦ hc21.2.2.2.1 x hx t (Set.Ioo_subset_Icc_self ht))
      (fun x hx t ht ↦ hc21.2.2.2.2.2 x (Set.Ioo_subset_Icc_self hx) t ht)
      (fun x hx t ht ↦ (hu_pde k x hx t ht.1).2)
      (fun t ht ↦ by
        have hR' : ContDiffAt ℝ 3 (fun y ↦ u k y t) (R_k k) :=
          (hu_cd3 k (R_k k, t) ⟨⟨by linarith [hRk_pos k], le_rfl⟩, ht⟩).comp (R_k k)
            (contDiffAt_id.prodMk contDiffAt_const)
        have hL' : ContDiffAt ℝ 3 (fun y ↦ u k y t) (-R_k k) :=
          (hu_cd3 k (-R_k k, t) ⟨⟨le_rfl, by linarith [hRk_pos k]⟩, ht⟩).comp (-R_k k)
            (contDiffAt_id.prodMk contDiffAt_const)
        exact ⟨hR'.differentiableAt (by norm_num), hL'.differentiableAt (by norm_num)⟩)
    have hbern := finiteInterval_bernstein_grad_bound
      (B₀ := 1 + C₁ ^ 2) (B_bdry := 1 + C₁ ^ 2) (hRk_pos k) hT hm (hu_cd3 k)
      (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1)
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun x hx ↦ by
        rw [hinit_grad x hx]
        have h1 := (hu0_c2 k x).1
        have hsq : deriv (u₀_k k) x ^ 2 ≤ C₁ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith)
      (fun t ht ↦ by
        have hsq : deriv (fun y ↦ u k y t) (-R_k k) ^ 2 ≤ C₁ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdry_grad t ht).2 2
        linarith)
      (fun t ht ↦ by
        have hsq : deriv (fun y ↦ u k y t) (R_k k) ^ 2 ≤ C₁ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdry_grad t ht).1 2
        linarith)
    intro x hx t ht
    have h1 := hbern x hx t ht
    rw [max_self] at h1
    have hsq : deriv (fun y ↦ u k y t) x ^ 2 ≤ Real.exp (T / (2 * m ^ 3)) * (1 + C₁ ^ 2) := by
      linarith [sq_nonneg (deriv (fun y ↦ u k y t) x)]
    exact Real.abs_le_sqrt hsq
  let M_t0 : ℝ := C₂ / m
  let M_t : ℝ := M_t0 + (1 / m ^ 2) * M₁ ^ 2 + ((1 / m ^ 2) * M₁ ^ 4 / m ^ 3 + 1) * T
  let M₂ : ℝ := M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ) * M_t
  have hMt0_nn : 0 ≤ M_t0 := by dsimp only [M_t0]; positivity
  have hMt_nn : 0 ≤ M_t := by dsimp only [M_t]; positivity
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hut0_bd : ∀ k, ∀ x ∈ Set.Icc (-R_k k) (R_k k), |deriv (u k x) 0| ≤ M_t0 := fun k ↦
    smooth_timeDeriv_at_zero_bound (hRk_pos k) hT hm (hu0_cd_inf k) (hu_cd3 k)
      (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1) (hu_init k)
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun x _ ↦ (hu0_c2 k x).2)
  have hu_t_bd : ∀ k, ∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ∈ Set.Icc 0 T,
      |deriv (u k x) t| ≤ M_t := fun k ↦
    finiteInterval_timeDeriv_abs_le (hRk_pos k) hT hm (hu_cd3 k)
      (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1) (hu_grad_bd k)
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun t ht ↦ (hu_bdry k t ht.1).1) (fun t ht ↦ (hu_bdry k t ht.1).2) (hut0_bd k)
  have hu_xx_bd : ∀ k, ∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ∈ Set.Icc 0 T,
      |deriv (deriv (fun y ↦ u k y t)) x| ≤ M₂ := fun k ↦
    finiteInterval_secondSpatialDeriv_abs_le (hRk_pos k) hT hm (hu_cd3 k)
      (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1) (fun x hx t ht ↦ (hu_bd k x hx t ht.1).2)
      (hu_grad_bd k)
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun t ht ↦ (hu_bdry k t ht.1).1) (fun t ht ↦ (hu_bdry k t ht.1).2) (hut0_bd k)
  obtain ⟨C_glob, hC_glob_pos, hglob_sch⟩ :=
    finiteInterval_uniform_c2alpha_on_interval hα₀ hα₁ hm (hcm.trans hcM)
      hM₁_nn hMt_nn hM₂_nn hB₀_nn
  let C_hol : ℝ := max C_glob (max (2 * M + M₁ + M_t) (2 * M₁ + 2 * M_t + 3 * M₂))
  let T_box : ℕ → ℝ := fun _ ↦ T
  have hu_box_bound : ∀ N k : ℕ, N ≤ k →
      (∀ z ∈ exhaustionBox T_box N, ContDiffAt ℝ 3 (uncurry (u k)) z) ∧
      (∀ p ∈ exhaustionBox T_box N,
        |u k p.1 p.2| ≤ M ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M₁ ∧
        |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂ ∧ |deriv (u k p.1) p.2| ≤ M_t) ∧
      (∀ p₁ ∈ exhaustionBox T_box N, ∀ p₂ ∈ exhaustionBox T_box N,
        let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
          (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
        |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_hol * d ^ (α : ℝ) ∧
        |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
          C_hol * d ^ (α : ℝ) ∧
        |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 -
          deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤ C_glob * d ^ (α : ℝ) ∧
        |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_glob * d ^ (α : ℝ)) := by
    intro N k hk
    let R₀' : ℝ := (N : ℝ) + 1
    have hR₀'_ge1 : 1 ≤ R₀' := by dsimp only [R₀']; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hR₀'_le : R₀' + 1 ≤ R_k k := by
      have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
      dsimp only [R₀', R_k]; linarith
    have hsub_Icc : Set.Icc (-R₀') R₀' ⊆ Set.Icc (-R_k k) (R_k k) := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hc21 := c21_hyps_of_contDiff3 (hu_cd3 k)
    have hval_grad := holderBound_val_grad_of_c21 hR₀'_ge1 hT (by exact_mod_cast hα₀.le)
      (by exact_mod_cast hα₁.le)
      (fun t ht ↦ (hc21.1 t ht).mono hsub_Icc)
      (fun y hy t ht ↦ hc21.2.1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩ t ht)
      (fun t ht ↦ (hc21.2.2.1 t ht).mono hsub_Icc)
      (fun y hy t ht ↦ hc21.2.2.2.1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩ t ht)
      (fun y hy ↦ hc21.2.2.2.2.1 y (hsub_Icc hy))
      (fun y hy s hs ↦ hc21.2.2.2.2.2 y (hsub_Icc hy) s hs)
      (fun y hy t ht ↦ abs_le.mpr
        ⟨by linarith [(hu_bd k y (hsub_Icc hy) t ht.1).1], (hu_bd k y (hsub_Icc hy) t ht.1).2⟩)
      (fun y hy t ht ↦ hu_grad_bd k y (hsub_Icc hy) t ht)
      (fun y hy t ht ↦ hu_t_bd k y (hsub_Icc hy) t ht)
      (fun y hy t ht ↦ hu_xx_bd k y (hsub_Icc hy) t ht)
    have hsch := hglob_sch (by linarith) hR₀'_le hT (u₀_hol k) (hu0_hol_bd k) (hu_cd3 k)
      (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1) (fun x hx t ht ↦ (hu_bd k x hx t ht.1).2)
      (hu_grad_bd k) (hu_t_bd k) (hu_xx_bd k) (fun x hx ↦ by rw [hu0_hol_eq, hu_init k x hx])
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        rw [gcfDiffusivity_apply, one_div_mul_eq_div]; linarith)
    refine ⟨fun z hz ↦ hu_cd3 k z ⟨hsub_Icc (mem_exhaustionBox.mp hz).1,
        (mem_exhaustionBox.mp hz).2⟩, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    · have hp' := mem_exhaustionBox.mp hp
      have hb := hu_bd k p.1 (hsub_Icc hp'.1) p.2 hp'.2.1
      exact ⟨abs_le.mpr ⟨by linarith, hb.2⟩, hu_grad_bd k p.1 (hsub_Icc hp'.1) p.2 hp'.2,
        hu_xx_bd k p.1 (hsub_Icc hp'.1) p.2 hp'.2, hu_t_bd k p.1 (hsub_Icc hp'.1) p.2 hp'.2⟩
    · have hp₁' := mem_exhaustionBox.mp hp₁
      have hp₂' := mem_exhaustionBox.mp hp₂
      obtain ⟨h0, h1⟩ := hval_grad p₁.1 hp₁'.1 p₁.2 hp₁'.2 p₂.1 hp₂'.1 p₂.2 hp₂'.2
      obtain ⟨ht, hxx⟩ := hsch p₁.1 hp₁'.1 p₁.2 hp₁'.2 p₂.1 hp₂'.1 p₂.2 hp₂'.2
      have hpow_nn : 0 ≤ dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
          (ParabolicSpaceTime.ofCoords p₂.1 p₂.2) ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
      have hc0 : 2 * M + M₁ + M_t ≤ C_hol :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hc1 : 2 * M₁ + 2 * M_t + 3 * M₂ ≤ C_hol :=
        (le_max_right _ _).trans (le_max_right _ _)
      exact ⟨h0.trans (mul_le_mul_of_nonneg_right hc0 hpow_nn),
        h1.trans (mul_le_mul_of_nonneg_right hc1 hpow_nn), hxx, ht⟩
  refine ⟨u, M₁, M₂, M_t, C_glob, C_hol, hM₁_nn, hM₂_nn, hMt_nn, hC_glob_pos, le_max_left _ _,
    hu_bd, fun k x hx ↦ ?_, fun k x hx t ht ↦ (hu_pde k x hx t ht).1, hu_box_bound⟩
  have hxR : x ∈ Set.Icc (-R_k k) (R_k k) := abs_le.mp (by dsimp only [R_k]; linarith)
  rw [hu_init k x hxR]
  dsimp only [u₀_k]
  rw [compactCompatInit_eq_left (by dsimp only [R_k]; linarith : |x| ≤ R_k k - 1 / 2)]
  exact abs_mollifiedInit_sub_le f (hδ_pos k) x

private lemma theoremOne_exhaustion_limit {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    (f : CkHolderSpace 2 α ℝ ℝ) (hf_lo : ∀ x : ℝ, m ≤ f x) :
    ∃ (U Ut : ℝ → ℝ → ℝ) (M₁ M₂ M_t C_glob : ℝ),
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M_t ∧ 0 < C_glob ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ U y p.2) p.1)
        (Set.univ ×ˢ Set.Icc 0 T) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun y ↦ U y t) (deriv (fun y ↦ U y t) x) x ∧
        HasDerivAt (fun y ↦ deriv (fun z ↦ U z t) y) (deriv (deriv (fun z ↦ U z t)) x) x) ∧
      (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s ↦ U x (Set.projIcc 0 T hT.le s)) (Ut x t) (Set.Icc 0 T) t) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T, deriv (U x) t = Ut x t) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, m ≤ U x t ∧ U x t ≤ ‖f‖) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        |U x t| ≤ ‖f‖ ∧ |deriv (fun y ↦ U y t) x| ≤ M₁ ∧
        |deriv (deriv (fun y ↦ U y t)) x| ≤ M₂ ∧ |Ut x t| ≤ M_t) ∧
      (∀ x₁, ∀ t₁ ∈ Set.Icc 0 T, ∀ x₂, ∀ t₂ ∈ Set.Icc 0 T,
        let d := dist (ParabolicSpaceTime.ofCoords x₁ t₁)
          (ParabolicSpaceTime.ofCoords x₂ t₂)
        |deriv (deriv (fun y ↦ U y t₁)) x₁ - deriv (deriv (fun y ↦ U y t₂)) x₂| ≤
          C_glob * d ^ (α : ℝ) ∧
        |Ut x₁ t₁ - Ut x₂ t₂| ≤ C_glob * d ^ (α : ℝ)) ∧
      (∀ x : ℝ, U x 0 = f x) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
        Ut x t = deriv (deriv (fun y ↦ U y t)) x /
          (U x t * (1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ))) := by
  let M : ℝ := ‖f‖
  obtain ⟨u, M₁, M₂, M_t, C_glob, C_hol, hM₁_nn, hM₂_nn, hMt_nn, hC_glob_pos, hcg, hu_bd,
      hu_init_err, hu_pde, hu_box_bound⟩ :=
    theoremOne_approx_sequence hα₀ hα₁ hT hm f hf_lo
  let T_box : ℕ → ℝ := fun _ ↦ T
  have hboxes : ∀ N : ℕ, ∃ M₀ M₁' M₂' M_t' C_h : ℝ, ∀ k ≥ N,
      (∀ z ∈ exhaustionBox T_box N, ContDiffAt ℝ 3 (uncurry (u k)) z) ∧
      (∀ p ∈ exhaustionBox T_box N,
        |u k p.1 p.2| ≤ M₀ ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M₁' ∧
        |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂' ∧ |deriv (u k p.1) p.2| ≤ M_t') ∧
      (∀ p₁ ∈ exhaustionBox T_box N, ∀ p₂ ∈ exhaustionBox T_box N,
        let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
          (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
        |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_h * d ^ (α : ℝ) ∧
        |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
          C_h * d ^ (α : ℝ) ∧
        |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 -
          deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤ C_h * d ^ (α : ℝ) ∧
        |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_h * d ^ (α : ℝ)) := by
    intro N
    refine ⟨M, M₁, M₂, M_t, C_hol, fun k hk ↦ ?_⟩
    obtain ⟨hcd, hbd, hhol⟩ := hu_box_bound N k hk
    refine ⟨hcd, hbd, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    obtain ⟨h0, h1, hxx, ht⟩ := hhol p₁ hp₁ p₂ hp₂
    have hpow_nn : 0 ≤ dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
        (ParabolicSpaceTime.ofCoords p₂.1 p₂.2) ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    exact ⟨h0, h1, hxx.trans (mul_le_mul_of_nonneg_right hcg hpow_nn),
      ht.trans (mul_le_mul_of_nonneg_right hcg hpow_nn)⟩
  obtain ⟨φ, U, Ut, hφ_mono, hpt_tend, hbox_cont, hx_deriv, ht_deriv, htime_open⟩ :=
    parabolic_diagonal_exhaustion (fun _ ↦ hT) monotone_const hα₀ hboxes
  have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T) :=
    continuousOn_univ_Icc_of_exhaustionBox monotone_const ⟨0, le_rfl⟩ fun N ↦ (hbox_cont N).1
  have hUx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ U y p.2) p.1)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    continuousOn_univ_Icc_of_exhaustionBox monotone_const ⟨0, le_rfl⟩ fun N ↦ (hbox_cont N).2.1
  have hx_mem_box : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, (x, t) ∈ exhaustionBox T_box (Nat.ceil |x|) :=
    fun x t ht ↦
      mem_exhaustionBox.mpr ⟨abs_le.mp (le_trans (Nat.le_ceil |x|) (by linarith)), ht⟩
  have hU_range : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, m ≤ U x t ∧ U x t ≤ M := by
    intro x t ht
    let N := Nat.ceil |x|
    have hmem := hx_mem_box x t ht
    have htend := (hpt_tend N x t hmem).1
    have hev : ∀ᶠ k in atTop, m ≤ u (φ k) x t ∧ u (φ k) x t ≤ M := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hx_le : |x| ≤ (φ k : ℝ) + 4 := by
        have hkn : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ_mono.id_le k)
        linarith [Nat.le_ceil |x|]
      exact hu_bd (φ k) x (abs_le.mp hx_le) t ht.1
    exact ⟨ge_of_tendsto htend (hev.mono fun _ h ↦ h.1),
      le_of_tendsto htend (hev.mono fun _ h ↦ h.2)⟩
  have hU_bd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |U x t| ≤ M ∧ |deriv (fun y ↦ U y t) x| ≤ M₁ ∧
      |deriv (deriv (fun y ↦ U y t)) x| ≤ M₂ ∧ |Ut x t| ≤ M_t := by
    intro x t ht
    let N := Nat.ceil |x|
    have hmem := hx_mem_box x t ht
    have hlim := hpt_tend N x t hmem
    have hev : ∀ᶠ k in atTop, |u (φ k) x t| ≤ M ∧
        |deriv (fun y ↦ u (φ k) y t) x| ≤ M₁ ∧
        |deriv (deriv (fun y ↦ u (φ k) y t)) x| ≤ M₂ ∧ |deriv (u (φ k) x) t| ≤ M_t := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦
        (hu_box_bound N (φ k) (hk.trans (hφ_mono.id_le k))).2.1 (x, t) hmem⟩
    exact ⟨le_of_tendsto hlim.1.abs (hev.mono fun _ h ↦ h.1),
      le_of_tendsto hlim.2.1.abs (hev.mono fun _ h ↦ h.2.1),
      le_of_tendsto hlim.2.2.1.abs (hev.mono fun _ h ↦ h.2.2.1),
      le_of_tendsto hlim.2.2.2.abs (hev.mono fun _ h ↦ h.2.2.2)⟩
  have hU_hold : ∀ x₁, ∀ t₁ ∈ Set.Icc 0 T, ∀ x₂, ∀ t₂ ∈ Set.Icc 0 T,
      let d := dist (ParabolicSpaceTime.ofCoords x₁ t₁)
        (ParabolicSpaceTime.ofCoords x₂ t₂)
      |deriv (deriv (fun y ↦ U y t₁)) x₁ - deriv (deriv (fun y ↦ U y t₂)) x₂| ≤
        C_glob * d ^ (α : ℝ) ∧
      |Ut x₁ t₁ - Ut x₂ t₂| ≤ C_glob * d ^ (α : ℝ) := by
    intro x₁ t₁ ht₁ x₂ t₂ ht₂
    let N := Nat.ceil (max |x₁| |x₂|)
    have hx₁_box : (x₁, t₁) ∈ exhaustionBox T_box N := by
      have h1 : |x₁| ≤ (N : ℝ) + 1 :=
        (le_max_left _ _).trans ((Nat.le_ceil _).trans (by linarith))
      exact mem_exhaustionBox.mpr ⟨abs_le.mp h1, ht₁⟩
    have hx₂_box : (x₂, t₂) ∈ exhaustionBox T_box N := by
      have h2 : |x₂| ≤ (N : ℝ) + 1 :=
        (le_max_right _ _).trans ((Nat.le_ceil _).trans (by linarith))
      exact mem_exhaustionBox.mpr ⟨abs_le.mp h2, ht₂⟩
    have L₁ := hpt_tend N x₁ t₁ hx₁_box
    have L₂ := hpt_tend N x₂ t₂ hx₂_box
    have hlim_xx := (L₁.2.2.1.sub L₂.2.2.1).abs
    have hlim_t := (L₁.2.2.2.sub L₂.2.2.2).abs
    have hev_hol : ∀ᶠ k in atTop,
        |deriv (deriv (fun y ↦ u (φ k) y t₁)) x₁ -
          deriv (deriv (fun y ↦ u (φ k) y t₂)) x₂| ≤
          C_glob * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
            (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) ∧
        |deriv (u (φ k) x₁) t₁ - deriv (u (φ k) x₂) t₂| ≤
          C_glob * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
            (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hhol := (hu_box_bound N (φ k) (hk.trans (hφ_mono.id_le k))).2.2
        (x₁, t₁) hx₁_box (x₂, t₂) hx₂_box
      exact ⟨hhol.2.2.1, hhol.2.2.2⟩
    exact ⟨le_of_tendsto hlim_xx (hev_hol.mono fun _ h ↦ h.1),
      le_of_tendsto hlim_t (hev_hol.mono fun _ h ↦ h.2)⟩
  have hU_init : ∀ x : ℝ, U x 0 = f x := by
    intro x
    let N := Nat.ceil |x|
    have hmem := hx_mem_box x 0 (left_mem_Icc.mpr hT.le)
    have htend := (hpt_tend N x 0 hmem).1
    have htend_abs : Tendsto (fun k ↦ |u (φ k) x 0 - f x|) atTop (𝓝 |U x 0 - f x|) :=
      (htend.sub tendsto_const_nhds).abs
    have hdelta_tend : Tendsto (fun k : ℕ ↦ M * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
      have hnat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.mul (hnat.comp hφ_mono.tendsto_atTop)
    have hev_le : ∀ᶠ k in atTop, |u (φ k) x 0 - f x| ≤ M * (1 / ((φ k : ℝ) + 1)) := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hkn : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have hx_le : |x| ≤ (φ k : ℝ) + 7 / 2 := by linarith [Nat.le_ceil |x|]
      exact hu_init_err (φ k) x hx_le
    have hzero : |U x 0 - f x| ≤ 0 := le_of_tendsto_of_tendsto htend_abs hdelta_tend hev_le
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  have hU_pde_eq : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Ut x t = deriv (deriv (fun y ↦ U y t)) x /
        (U x t * (1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ)) := by
    intro x t ht
    let N := Nat.ceil |x|
    have ht_icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
    have hmem := hx_mem_box x t ht_icc
    have hlim := hpt_tend N x t hmem
    have hu_pos : 0 < U x t := hm.trans_le (hU_range x t ht_icc).1
    have hden_pos : 0 < U x t * (1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ) :=
      mul_pos hu_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hrhs_tend : Tendsto (fun k ↦ deriv (deriv (fun y ↦ u (φ k) y t)) x /
          (u (φ k) x t * (1 + deriv (fun y ↦ u (φ k) y t) x ^ 2) ^ (3 / 2 : ℝ)))
        atTop (𝓝 (deriv (deriv (fun y ↦ U y t)) x /
          (U x t * (1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ)))) := by
      have hpow : Tendsto (fun k ↦ (1 + deriv (fun y ↦ u (φ k) y t) x ^ 2) ^ (3 / 2 : ℝ))
          atTop (𝓝 ((1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ))) :=
        (tendsto_const_nhds.add (hlim.2.1.pow 2)).rpow tendsto_const_nhds (Or.inr (by norm_num))
      exact hlim.2.2.1.div (hlim.1.mul hpow) hden_pos.ne'
    have hev_eq : ∀ᶠ k in atTop,
        deriv (u (φ k) x) t = deriv (deriv (fun y ↦ u (φ k) y t)) x /
          (u (φ k) x t * (1 + deriv (fun y ↦ u (φ k) y t) x ^ 2) ^ (3 / 2 : ℝ)) := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hkn : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have hx_lt : |x| < (φ k : ℝ) + 4 := by linarith [Nat.le_ceil |x|]
      exact (isGaussCurvatureFlowPDE_iff (u (φ k)) x t).mp
        (hu_pde (φ k) x (abs_lt.mp hx_lt) t ht.1)
    exact tendsto_nhds_unique (hlim.2.2.2.congr' hev_eq) hrhs_tend
  exact ⟨U, Ut, M₁, M₂, M_t, C_glob, hM₁_nn, hM₂_nn, hMt_nn, hC_glob_pos,
    hU_cont, hUx_cont, fun x t ht ↦ hx_deriv x t ⟨0, ht⟩, ht_deriv T hT ⟨0, le_rfl⟩,
    fun x t ht ↦ (htime_open x t ht.1 ⟨0, ht.2⟩).2, hU_range, hU_bd, hU_hold, hU_init,
    hU_pde_eq⟩

/-- **Repaired Theorem One (`main.tex` L60–65)**: for `f ∈ C^{2+α}(ℝ)` (`0 < α < 1`) satisfying
`f ≥ m > 0` and any finite time horizon `T > 0`, there exists a solution
`u ∈ TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT` to the Gauss curvature flow PDE with `u(·, 0) = f`
and `m ≤ u ≤ ‖f‖`. -/
theorem theoremOne_globalExistence {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    (f : CkHolderSpace 2 α ℝ ℝ) (hf_lo : ∀ x : ℝ, m ≤ f x) :
    ∃ u : ParabolicC2HolderSpace α ℝ ℝ hT,
      (∀ x : ℝ, u (ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) = f x) ∧
      (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T,
        m ≤ u (ParabolicSpaceTime.slabMk x t) ∧ u (ParabolicSpaceTime.slabMk x t) ≤ ‖f‖) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) T,
        IsGaussCurvatureFlowPDE (ParabolicC2HolderSpace.timeExtension hT.le u) x t) ∧
      (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T,
        ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) =
          ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1 /
            (u (ParabolicSpaceTime.slabMk x t) *
              (1 + (ParabolicC2HolderSpace.spatialFDerivL u
                (ParabolicSpaceTime.slabMk x t) 1) ^ 2) ^ (3 / 2 : ℝ))) := by
  let M : ℝ := ‖f‖
  have hM_nn : 0 ≤ M := norm_nonneg f
  have hf_hi : ∀ x : ℝ, f x ≤ M := fun x ↦ (abs_le.mp (ckHolder_c2_bounds f x).1).2
  obtain ⟨U, Ut, M₁, M₂, M_t, C_glob, hM₁_nn, hM₂_nn, hMt_nn, hC_glob_pos,
      hU_cont, hUx_cont, hx_deriv, ht_deriv, htime_deriv, hU_range, hU_bd, hU_hold, hU_init,
      hU_pde_eq⟩ := theoremOne_exhaustion_limit hα₀ hα₁ hT hm f hf_lo
  obtain ⟨w, hw_val, hw_x, hw_xx, hw_t, _⟩ :=
    parabolicC2HolderSpace_of_global_bounds hα₀ hT hM_nn hM₁_nn hM₂_nn hMt_nn
      hC_glob_pos.le hC_glob_pos.le hU_cont hUx_cont hx_deriv ht_deriv hU_bd hU_hold
  have hsig := parabolicC2_sigma_one_bounds hm hT (f := (f : ℝ → ℝ)) (M_up := M)
    hf_lo hf_hi (u := w)
    (fun x t ht_oo ↦ by
      rw [hw_t x t, hw_val x t, hw_x x t, hw_xx x t, modifiedDiffusivity_def,
        smoothTruncG_eq_id hm (by linarith [(hU_range x t.1 t.2).1]), one_div_mul_eq_div]
      exact hU_pde_eq x t.1 ht_oo)
    (fun x ↦ (hw_val x ⟨0, left_mem_Icc.mpr hT.le⟩).trans (hU_init x))
  refine ⟨w, fun x ↦ (hw_val x ⟨0, left_mem_Icc.mpr hT.le⟩).trans (hU_init x),
    fun x t ↦ (hsig x t).1, fun x t ht ↦ ?_, fun x t ↦ (hsig x t).2.2⟩
  let ts : Set.Icc (0 : ℝ) T := ⟨t, Set.Ioo_subset_Icc_self ht⟩
  have hfn_x : (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le w y t) =
      fun y ↦ w (ParabolicSpaceTime.slabMk y ts) :=
    funext fun y ↦ ParabolicC2HolderSpace.timeExtension_of_mem hT.le w y ts
  have hx_fn : deriv (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le w y t) =
      fun y ↦ ParabolicC2HolderSpace.spatialFDerivL w (ParabolicSpaceTime.slabMk y ts) 1 :=
    funext fun y ↦ by rw [hfn_x]; exact (w.hasSpatialFDerivAt ts y).hasDerivAt.deriv
  have hdt : deriv (fun s ↦ ParabolicC2HolderSpace.timeExtension hT.le w x s) t =
      ParabolicC2HolderSpace.timeDerivL w (ParabolicSpaceTime.slabMk x ts) :=
    w.deriv_eq x ts ht
  have hval : ParabolicC2HolderSpace.timeExtension hT.le w x t =
      w (ParabolicSpaceTime.slabMk x ts) :=
    ParabolicC2HolderSpace.timeExtension_of_mem hT.le w x ts
  have hdx : deriv (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le w y t) x =
      ParabolicC2HolderSpace.spatialFDerivL w (ParabolicSpaceTime.slabMk x ts) 1 :=
    congrFun hx_fn x
  have hdxx : deriv (deriv (fun y ↦ ParabolicC2HolderSpace.timeExtension hT.le w y t)) x =
      ParabolicC2HolderSpace.spatialSecondFDerivL w (ParabolicSpaceTime.slabMk x ts) 1 1 := by
    rw [hx_fn]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x
      (w.hasSpatialSecondFDerivAt ts x)).hasDerivAt.deriv
  rw [isGaussCurvatureFlowPDE_iff]
  exact hdt.trans ((hsig x ts).2.2.trans (congrArg₂ (· / ·) hdxx.symm
    (congrArg₂ (fun c d ↦ c * (1 + d ^ 2) ^ (3 / 2 : ℝ)) hval.symm hdx.symm)))

end

end Papers.arxiv_2401_02768
