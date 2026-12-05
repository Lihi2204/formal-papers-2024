module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingbo Xia, Congquan Yan, Danjun Zhao, and Jingming Zhu, "Roots and logarithms of multipliers",
arXiv:2405.14401 (staged LaTeX source; published in Proc. Amer. Math. Soc., 2025,
DOI: https://doi.org/10.1090/proc/17094), https://arxiv.org/abs/2405.14401.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.UnitBallSpace.BesovDirichlet

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Papers.arxiv_2405_14401.DifferentiationFormulas

/-!
# Roots, Reciprocals, and Logarithms of Multipliers on Besov--Dirichlet Spaces

Formalization of the boundedness lemma and multiplier theorems for the Besov--Dirichlet Hilbert
spaces $\mathcal{H}_{m,s}(\mathbb{B}_n)$ (`Complex.BesovDirichletSpace n m s`, $m \in \mathbb{N}$,
$-1 < s$): holomorphic extensions and product norm estimates, boundedness via reproducing kernels,
real powers $f^t$ and reciprocals $f^{-1}$ of lower-bounded multipliers, boundedness
characterization of $\log f$, and a concrete witness on `Complex.BesovDirichletSpace 2 1 1`.

## Main declarations

* `exists_differentiableOn_of_isMultiplier_besovDirichlet`,
  `differentiableOn_of_isMultiplier_besovDirichlet`, `norm_toRadialDerivBergman_of`,
  `norm_besovDirichlet_mul_le`:
  holomorphic extension, Bergman radial-derivative norm identity, and product norm estimate.
* `kerFun_besovDirichlet_ne_zero`, `adjoint_multiplierOp_kerFun_besovDirichlet`,
  `opNorm_multiplierOp_eq_opNorm_adjoint_besovDirichlet`,
  `norm_apply_le_opNorm_of_isMultiplier_besovDirichlet`,
  `bddAbove_range_norm_of_isMultiplier_besovDirichlet`,
  `sSup_range_norm_le_opNorm_besovDirichlet`,
  `exists_bound_of_isMultiplier_besovDirichlet`:
  reproducing-kernel adjoint eigenvalue proof of multiplier boundedness.
* `isMultiplier_exp_mul_log_of_isMultiplier_besovDirichlet`,
  `isMultiplier_unitBallRpow_of_isMultiplier_besovDirichlet`,
  `isMultiplier_rpow_of_isMultiplier_besovDirichlet`,
  `isMultiplier_inv_of_isMultiplier_besovDirichlet`:
  real powers $f^t$ and reciprocals $f^{-1}$ of lower-bounded multipliers.
* `isMultiplier_log_iff_bddAbove_besovDirichlet`,
  `isMultiplier_unitBallLog_iff_bddAbove_besovDirichlet`,
  `exists_log_isMultiplier_iff_bddAbove_besovDirichlet`:
  boundedness characterization of logarithmic multipliers.
* `besovDirichlet_fin2_roots_logs_witness`:
  concrete non-vacuity witness on `Complex.BesovDirichletSpace 2 1 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.14401`, Sections 1 and 2):
* Theorem 1.2 (Cao--He--Zhu): `isMultiplier_inv_of_isMultiplier_besovDirichlet`.
* Theorem 1.3 (real powers): `isMultiplier_exp_mul_log_of_isMultiplier_besovDirichlet`,
  `isMultiplier_unitBallRpow_of_isMultiplier_besovDirichlet`,
  `isMultiplier_rpow_of_isMultiplier_besovDirichlet`.
* Theorem 1.4 (logarithms): `isMultiplier_log_iff_bddAbove_besovDirichlet`,
  `isMultiplier_unitBallLog_iff_bddAbove_besovDirichlet`,
  `exists_log_isMultiplier_iff_bddAbove_besovDirichlet`.
* Lemma 2.1 (boundedness via reproducing kernels): `kerFun_besovDirichlet_ne_zero`
  through `exists_bound_of_isMultiplier_besovDirichlet`.

## Formalization Notes

None.
-/

public section

open Complex PaperLib.Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2405_14401

/-! ### Holomorphic Extension and Product Norm Estimate -/

section Helpers

/-- Every pointwise multiplier `f : unitBall n → ℂ` of `BesovDirichletSpace n m s` (with
`Fact (-1 < s)`) extends to a complex-differentiable function on `unitBall n`. -/
theorem exists_differentiableOn_of_isMultiplier_besovDirichlet {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f) :
    ∃ fExt : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ fExt (unitBall n) ∧ ∀ z : unitBall n, fExt z.1 = f z := by
  obtain ⟨F, hF⟩ := hf.mem_of_exists_one
    ⟨BesovDirichletSpace.constOne n m Fact.out, BesovDirichletSpace.constOne_apply n m⟩
  exact ⟨BesovDirichletSpace.representative F,
    BesovDirichletSpace.differentiableOn_representative F,
    fun z ↦ by rw [← BesovDirichletSpace.coe_apply F z, hF z]⟩

/-- If the restriction of `fExt : EuclideanSpace ℂ (Fin n) → ℂ` to `unitBall n` is a multiplier
of `BesovDirichletSpace n m s` (with `Fact (-1 < s)`), then `fExt` is complex differentiable on
`unitBall n`. -/
theorem differentiableOn_of_isMultiplier_besovDirichlet {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {fExt : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ fExt z.1)) :
    DifferentiableOn ℂ fExt (unitBall n) := by
  obtain ⟨g, hg_diff, hg_eq⟩ := exists_differentiableOn_of_isMultiplier_besovDirichlet hf
  exact hg_diff.congr fun z hz ↦ (hg_eq ⟨z, hz⟩).symm

/-- The weighted Bergman norm of the `m`-th radial derivative of `BesovDirichletSpace.of g hd hm`
equals `(eLpNorm (radialDeriv^[m] g) 2 (weightedBallMeasure n s)).toReal`. -/
theorem norm_toRadialDerivBergman_of {n m : ℕ} {s : ℝ}
    (g : EuclideanSpace ℂ (Fin n) → ℂ) (hd : DifferentiableOn ℂ g (unitBall n))
    (hm : MemLp (radialDeriv^[m] g) 2 (weightedBallMeasure n s)) :
    ‖BesovDirichletSpace.toRadialDerivBergman n m s (BesovDirichletSpace.of g hd hm)‖ =
      (eLpNorm (radialDeriv^[m] g) 2 (weightedBallMeasure n s)).toReal := by
  have hae : (BesovDirichletSpace.toRadialDerivBergman n m s (BesovDirichletSpace.of g hd hm) :
      Lp ℂ 2 (weightedBallMeasure n s)) =ᵐ[weightedBallMeasure n s] radialDeriv^[m] g := by
    have hR := iterate_radialDeriv_congr (isOpen_unitBall n)
      (fun z hz ↦ BesovDirichletSpace.representative_of g hd hm hz) m
    filter_upwards [WeightedBallBergmanSpace.coeFn_ae_eq_representative
        (BesovDirichletSpace.toRadialDerivBergman n m s (BesovDirichletSpace.of g hd hm)),
      ae_mem_ball_weightedBallMeasure n s] with z hz_rep hz
    have hz' : z ∈ unitBall n := by rwa [unitBall_def]
    rw [hz_rep, BesovDirichletSpace.representative_toRadialDerivBergman _ hz']
    exact hR hz'
  change ‖(BesovDirichletSpace.toRadialDerivBergman n m s
    (BesovDirichletSpace.of g hd hm) : Lp ℂ 2 (weightedBallMeasure n s))‖ = _
  rw [MeasureTheory.Lp.norm_def, eLpNorm_congr_ae hae]

/-- Besov--Dirichlet product norm estimate: if `φ` is holomorphic on `unitBall n`,
`h : BesovDirichletSpace n m s`, and `radialDeriv^[m] (φ * representative h)` lies in
`L²(weightedBallMeasure n s)`, then `φ * h` lies in `BesovDirichletSpace n m s` with
`‖g‖ ≤ ‖φ 0‖ * ‖h‖ + ‖R^m(φ * h)‖_s`. -/
theorem norm_besovDirichlet_mul_le {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : DifferentiableOn ℂ φ (unitBall n))
    (h : BesovDirichletSpace n m s)
    (hm : MemLp (radialDeriv^[m] (fun x ↦ φ x * BesovDirichletSpace.representative h x)) 2
      (weightedBallMeasure n s)) :
    ∃ g : BesovDirichletSpace n m s,
      (∀ z : unitBall n, g z = φ z.1 * h z) ∧
        ‖g‖ ≤ ‖φ 0‖ * ‖h‖ +
          (eLpNorm (radialDeriv^[m] (fun x ↦ φ x * BesovDirichletSpace.representative h x)) 2
            (weightedBallMeasure n s)).toReal := by
  let fn : EuclideanSpace ℂ (Fin n) → ℂ := fun x ↦ φ x * BesovDirichletSpace.representative h x
  have hfn_diff : DifferentiableOn ℂ fn (unitBall n) :=
    hφ.mul (BesovDirichletSpace.differentiableOn_representative h)
  let g : BesovDirichletSpace n m s := BesovDirichletSpace.of fn hfn_diff hm
  refine ⟨g, fun z ↦ ?_, ?_⟩
  · rw [BesovDirichletSpace.coe_apply, BesovDirichletSpace.representative_of fn hfn_diff hm z.2,
      BesovDirichletSpace.coe_apply]
  · have htri := BesovDirichletSpace.norm_le_abs_zero_add_norm_radialDeriv g
    have h0 := BesovDirichletSpace.representative_of fn hfn_diff hm (zero_mem_unitBall n)
    have hle0 : ‖BesovDirichletSpace.representative g 0‖ ≤ ‖φ 0‖ * ‖h‖ := by
      rw [h0, norm_mul]
      exact mul_le_mul_of_nonneg_left (BesovDirichletSpace.norm_zero_le h) (norm_nonneg _)
    have hR := norm_toRadialDerivBergman_of fn hfn_diff hm
    change ‖BesovDirichletSpace.toRadialDerivBergman n m s g‖ = _ at hR
    linarith

private lemma memLp_mul_of_continuousOn_bound {n : ℕ} {s : ℝ}
    {φ v : EuclideanSpace ℂ (Fin n) → ℂ} (hφ_cont : ContinuousOn φ (unitBall n))
    (hv_cont : ContinuousOn v (unitBall n)) (hv_lp : MemLp v 2 (weightedBallMeasure n s))
    {C : ℝ} (hφ_bound : ∀ z ∈ unitBall n, ‖φ z‖ ≤ C) :
    MemLp (fun x ↦ φ x * v x) 2 (weightedBallMeasure n s) := by
  refine hv_lp.of_le_mul (c := C) (aestronglyMeasurable_weightedBallMeasure_of_continuousOn ?_) ?_
  · rw [← unitBall_def]; exact hφ_cont.mul hv_cont
  · filter_upwards [ae_mem_ball_weightedBallMeasure n s] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hφ_bound x (by rwa [unitBall_def])) (norm_nonneg _)

private lemma memLp_sum_pow_mul_radialDeriv {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f)
    {fExt : EuclideanSpace ℂ (Fin n) → ℂ} (hfExt_diff : DifferentiableOn ℂ fExt (unitBall n))
    (hfExt_eq : ∀ z : unitBall n, fExt z.1 = f z)
    (h : BesovDirichletSpace n m s) (coeff : ℕ → EuclideanSpace ℂ (Fin n) → ℂ) (C : ℕ → ℝ)
    (hcont : ∀ k ∈ Finset.Icc 1 m, ContinuousOn (coeff k) (unitBall n))
    (hbdd : ∀ k ∈ Finset.Icc 1 m, ∀ z ∈ unitBall n, ‖coeff k z‖ ≤ C k) :
    MemLp (fun x ↦ ∑ k ∈ Finset.Icc 1 m, coeff k x *
      (radialDeriv^[m] (fun y ↦ fExt y ^ k * BesovDirichletSpace.representative h y)) x)
      2 (weightedBallMeasure n s) := by
  refine memLp_finsetSum (Finset.Icc 1 m) fun k hk ↦ ?_
  obtain ⟨hk_el, hhk⟩ := (RKHS.isMultiplier_iff (BesovDirichletSpace n m s) (f ^ k)).mp (hf.pow k) h
  have hcongr : Set.EqOn (BesovDirichletSpace.representative hk_el)
      (fun x ↦ fExt x ^ k * BesovDirichletSpace.representative h x) (unitBall n) := fun z hz ↦ by
    rw [← BesovDirichletSpace.coe_apply hk_el ⟨z, hz⟩, hhk ⟨z, hz⟩, Pi.pow_apply,
      ← hfExt_eq ⟨z, hz⟩, BesovDirichletSpace.coe_apply h ⟨z, hz⟩]
  have hae : radialDeriv^[m] (BesovDirichletSpace.representative hk_el) =ᵐ[weightedBallMeasure n s]
      radialDeriv^[m] (fun x ↦ fExt x ^ k * BesovDirichletSpace.representative h x) := by
    filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
    exact iterate_radialDeriv_congr (isOpen_unitBall n) hcongr m (by rwa [unitBall_def])
  exact memLp_mul_of_continuousOn_bound (hcont k hk)
    (differentiableOn_iterate_radialDeriv (isOpen_unitBall n)
      ((hfExt_diff.fun_pow k).mul (BesovDirichletSpace.differentiableOn_representative h)) m
      |>.continuousOn)
    ((BesovDirichletSpace.memLp_radialDeriv_representative hk_el).ae_eq hae) (hbdd k hk)

end Helpers

/-! ### Boundedness of Multipliers via Reproducing Kernels -/

section Boundedness

variable {n m : ℕ} {s : ℝ} [Fact (-1 < s)]

/-- At every point `w : unitBall n`, `RKHS.kerFun (BesovDirichletSpace n m s) w 1 ≠ 0`. -/
theorem kerFun_besovDirichlet_ne_zero (w : unitBall n) :
    RKHS.kerFun (BesovDirichletSpace n m s) w 1 ≠ 0 :=
  RKHS.kerFun_ne_zero_of_exists_ne_zero ⟨BesovDirichletSpace.constOne n m Fact.out, by simp⟩

/-- Reproducing-kernel adjoint eigenvalue identity on `BesovDirichletSpace n m s`:
`(multiplierOp _ hf).adjoint (kerFun _ w 1) = conj (f w) • kerFun _ w 1`. -/
theorem adjoint_multiplierOp_kerFun_besovDirichlet {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f) (w : unitBall n) :
    (RKHS.multiplierOp (BesovDirichletSpace n m s) hf).adjoint
        (RKHS.kerFun (BesovDirichletSpace n m s) w 1) =
      (starRingEnd ℂ (f w)) • RKHS.kerFun (BesovDirichletSpace n m s) w 1 :=
  RKHS.adjoint_multiplierOp_kerFun hf w

/-- Operator norm of `RKHS.multiplierOp (BesovDirichletSpace n m s) hf` equals its adjoint's. -/
theorem opNorm_multiplierOp_eq_opNorm_adjoint_besovDirichlet {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f) :
    ‖RKHS.multiplierOp (BesovDirichletSpace n m s) hf‖ =
      ‖(RKHS.multiplierOp (BesovDirichletSpace n m s) hf).adjoint‖ := by simp

/-- Pointwise norm bound: `‖f z‖ ≤ ‖RKHS.multiplierOp (BesovDirichletSpace n m s) hf‖`. -/
theorem norm_apply_le_opNorm_of_isMultiplier_besovDirichlet {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f) (z : unitBall n) :
    ‖f z‖ ≤ ‖RKHS.multiplierOp (BesovDirichletSpace n m s) hf‖ :=
  RKHS.norm_le_opNorm_multiplierOp hf (kerFun_besovDirichlet_ne_zero z)

/-- Every multiplier of `BesovDirichletSpace n m s` has bounded norm range on `unitBall n`. -/
theorem bddAbove_range_norm_of_isMultiplier_besovDirichlet {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f) :
    BddAbove (Set.range fun z : unitBall n ↦ ‖f z‖) :=
  ⟨‖RKHS.multiplierOp (BesovDirichletSpace n m s) hf‖, by
    rintro _ ⟨z, rfl⟩; exact norm_apply_le_opNorm_of_isMultiplier_besovDirichlet hf z⟩

/-- Supremum norm of a multiplier of `BesovDirichletSpace n m s` is at most
`‖multiplierOp _ hf‖`. -/
theorem sSup_range_norm_le_opNorm_besovDirichlet {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f) :
    sSup (Set.range fun z : unitBall n ↦ ‖f z‖) ≤
      ‖RKHS.multiplierOp (BesovDirichletSpace n m s) hf‖ := by
  have : Nonempty (unitBall n) := ⟨⟨0, zero_mem_unitBall n⟩⟩
  exact RKHS.sSup_range_norm_le_opNorm_multiplierOp hf
    fun _ ↦ ⟨BesovDirichletSpace.constOne n m Fact.out, by simp⟩

/-- Every multiplier of `BesovDirichletSpace n m s` admits a nonnegative uniform upper bound. -/
theorem exists_bound_of_isMultiplier_besovDirichlet {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : unitBall n, ‖f z‖ ≤ M :=
  ⟨‖RKHS.multiplierOp (BesovDirichletSpace n m s) hf‖, norm_nonneg _,
    norm_apply_le_opNorm_of_isMultiplier_besovDirichlet hf⟩

end Boundedness

/-! ### Real Powers and Reciprocals of Lower-Bounded Multipliers -/

section RootsAndReciprocals

private lemma iterate_radialDeriv_exp_mul_log_mul_eq_sum {n : ℕ} (m : ℕ) (t : ℝ)
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hg : DifferentiableOn ℂ g (unitBall n))
    (hh : DifferentiableOn ℂ h (unitBall n))
    (hexp : ∀ w ∈ unitBall n, Complex.exp (g w) = f w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    (radialDeriv^[m] (fun x ↦ Complex.exp ((t : ℂ) * g x) * h x)) z =
      (1 - ∑ k ∈ Finset.Icc 1 m, (powMultiplierCoeff m t k : ℂ)) *
          Complex.exp ((t : ℂ) * g z) * (radialDeriv^[m] h z) +
        ∑ k ∈ Finset.Icc 1 m,
          (powMultiplierCoeff m t k : ℂ) * Complex.exp (((t - (k : ℝ) : ℝ) : ℂ) * g z) *
            (radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z := by
  have hsub := iterate_radialDeriv_exp_mul_log_mul_sub m t hf hg hh hexp hz
  have hfz : f z ≠ 0 := hexp z hz ▸ Complex.exp_ne_zero (g z)
  have hexpand : Complex.exp ((t : ℂ) * g z) * ∑ k ∈ Finset.Icc 1 m,
      ((powMultiplierCoeff m t k : ℂ) / (f z) ^ k) *
        ((radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z - (f z) ^ k * (radialDeriv^[m] h z)) =
      (∑ k ∈ Finset.Icc 1 m, (powMultiplierCoeff m t k : ℂ) *
        Complex.exp (((t - (k : ℝ) : ℝ) : ℂ) * g z) *
        (radialDeriv^[m] (fun x ↦ f x ^ k * h x)) z) -
      (∑ k ∈ Finset.Icc 1 m, (powMultiplierCoeff m t k : ℂ)) *
        Complex.exp ((t : ℂ) * g z) * (radialDeriv^[m] h z) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow0 : (f z) ^ k ≠ 0 := pow_ne_zero k hfz
    have hratio : Complex.exp ((t : ℂ) * g z) / (f z) ^ k =
        Complex.exp (((t - (k : ℝ) : ℝ) : ℂ) * g z) := by
      rw [show (f z) ^ k = Complex.exp ((k : ℂ) * g z) by rw [← hexp z hz, ← Complex.exp_nat_mul],
        ← Complex.exp_sub]; congr 1; push_cast; ring
    rw [← hratio]; field_simp [hpow0]
  rw [hexpand] at hsub; linear_combination hsub

private lemma norm_exp_real_mul_le_of_bounds {r c M : ℝ} (hc : 0 < c)
    {w z : ℂ} (hexp : Complex.exp z = w) (hcw : c ≤ ‖w‖) (hwM : ‖w‖ ≤ M) :
    ‖Complex.exp ((r : ℂ) * z)‖ ≤ if 0 ≤ r then M ^ r else c ^ r := by
  have hnorm : ‖Complex.exp ((r : ℂ) * z)‖ = ‖w‖ ^ r := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show ‖w‖ = Real.exp z.re by rw [← hexp, Complex.norm_exp],
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  rw [hnorm]; split_ifs with hr
  · exact Real.rpow_le_rpow (norm_nonneg w) hwM hr
  · exact Real.rpow_le_rpow_of_nonpos hc hcw (not_le.mp hr).le

/-- **Branch-independent real-power multiplier theorem on `BesovDirichletSpace n m s`.**
If `f` is a multiplier of `BesovDirichletSpace n m s` (with `Fact (-1 < s)`), bounded below in
modulus by `c > 0` on `unitBall n`, and `g` is any holomorphic logarithm of `f` on `unitBall n`,
then `z ↦ exp (t * g z)` is a multiplier of `BesovDirichletSpace n m s` for every `t : ℝ`. -/
theorem isMultiplier_exp_mul_log_of_isMultiplier_besovDirichlet {n m : ℕ} {s : ℝ}
    [Fact (-1 < s)] {f : unitBall n → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall n, c ≤ ‖f z‖)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg_diff : DifferentiableOn ℂ g (unitBall n))
    (hexp : ∀ z : unitBall n, Complex.exp (g z.1) = f z) (t : ℝ) :
    RKHS.IsMultiplier (BesovDirichletSpace n m s)
      (fun z : unitBall n ↦ Complex.exp ((t : ℂ) * g z.1)) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hc
  obtain ⟨M, _, hM_le⟩ := exists_bound_of_isMultiplier_besovDirichlet hf
  obtain ⟨fExt, hfExt_diff, hfExt_eq⟩ := exists_differentiableOn_of_isMultiplier_besovDirichlet hf
  have hexp' : ∀ w ∈ unitBall n, Complex.exp (g w) = fExt w := fun w hw ↦
    (hexp ⟨w, hw⟩).trans (hfExt_eq ⟨w, hw⟩).symm
  let φ : EuclideanSpace ℂ (Fin n) → ℂ := fun x ↦ Complex.exp ((t : ℂ) * g x)
  have hφ_diff : DifferentiableOn ℂ φ (unitBall n) :=
    fun w hw ↦ ((hg_diff w hw).const_mul (t : ℂ)).cexp
  rw [RKHS.isMultiplier_iff]; intro h
  let H := BesovDirichletSpace.representative h
  have hH_diff := BesovDirichletSpace.differentiableOn_representative h
  let c0 : ℂ := 1 - ∑ k ∈ Finset.Icc 1 m, (powMultiplierCoeff m t k : ℂ)
  have hF0_mem : MemLp (fun x ↦ c0 * φ x * radialDeriv^[m] H x) 2 (weightedBallMeasure n s) :=
    memLp_mul_of_continuousOn_bound (continuousOn_const.mul hφ_diff.continuousOn)
      (differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hH_diff m).continuousOn
      (BesovDirichletSpace.memLp_radialDeriv_representative h)
      (C := ‖c0‖ * (if 0 ≤ t then M ^ t else c ^ t)) fun z hz ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_exp_real_mul_le_of_bounds hc_pos
          (hexp ⟨z, hz⟩) (hc_le ⟨z, hz⟩) (hM_le ⟨z, hz⟩)) (norm_nonneg c0)
  have hFk_sum : MemLp (fun x ↦ ∑ k ∈ Finset.Icc 1 m,
      ((powMultiplierCoeff m t k : ℂ) * Complex.exp (((t - (k : ℝ) : ℝ) : ℂ) * g x)) *
      (radialDeriv^[m] (fun y ↦ fExt y ^ k * H y)) x) 2 (weightedBallMeasure n s) :=
    memLp_sum_pow_mul_radialDeriv hf hfExt_diff hfExt_eq h _
      (fun k ↦ ‖(powMultiplierCoeff m t k : ℂ)‖ *
        (if 0 ≤ t - (k : ℝ) then M ^ (t - (k : ℝ)) else c ^ (t - (k : ℝ))))
      (fun k _ ↦ continuousOn_const.mul (DifferentiableOn.continuousOn fun w hw ↦
        ((hg_diff w hw).const_mul (((t - (k : ℝ) : ℝ) : ℂ))).cexp))
      fun k _ z hz ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_exp_real_mul_le_of_bounds hc_pos
          (hexp ⟨z, hz⟩) (hc_le ⟨z, hz⟩) (hM_le ⟨z, hz⟩)) (norm_nonneg _)
  have hm_lp : MemLp (radialDeriv^[m] (fun x ↦ φ x * H x)) 2 (weightedBallMeasure n s) :=
    (hF0_mem.add hFk_sum).ae_eq <| by
      filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
      exact (iterate_radialDeriv_exp_mul_log_mul_eq_sum m t hfExt_diff hg_diff hH_diff hexp'
        (by rwa [unitBall_def])).symm
  exact (norm_besovDirichlet_mul_le hφ_diff h hm_lp).imp fun w hw ↦ hw.1

/-- **Real-power multiplier theorem for `Complex.unitBallRpow`.** If the restriction of `fExt`
to `unitBall n` is a multiplier of `BesovDirichletSpace n m s` (with `Fact (-1 < s)`) and bounded
away from zero on `unitBall n`, then `unitBallRpow fExt t` restricted to `unitBall n` is a
multiplier of `BesovDirichletSpace n m s` for every `t : ℝ`. -/
theorem isMultiplier_unitBallRpow_of_isMultiplier_besovDirichlet {n m : ℕ} {s : ℝ}
    [Fact (-1 < s)] {fExt : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ fExt z.1))
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall n, c ≤ ‖fExt z.1‖) (t : ℝ) :
    RKHS.IsMultiplier (BesovDirichletSpace n m s)
      (fun z : unitBall n ↦ unitBallRpow fExt t z.1) := by
  have hfExt_diff := differentiableOn_of_isMultiplier_besovDirichlet hf
  have hfExt_ne : ∀ z ∈ unitBall n, fExt z ≠ 0 :=
    let ⟨_, _, hc_le⟩ := hc
    fun z hz h0 ↦ by have := hc_le ⟨z, hz⟩; rw [h0, norm_zero] at this; linarith
  simpa only [unitBallRpow_def] using isMultiplier_exp_mul_log_of_isMultiplier_besovDirichlet hf hc
    (differentiableOn_unitBallLog hfExt_diff hfExt_ne)
    (fun z ↦ exp_unitBallLog hfExt_diff hfExt_ne z.2) t

/-- **Existential real-power multiplier theorem on `BesovDirichletSpace n m s`.** If
`f : unitBall n → ℂ` is a multiplier of `BesovDirichletSpace n m s` (with `Fact (-1 < s)`)
satisfying `c ≤ ‖f z‖` on `unitBall n` for some `c > 0`, then for every `t : ℝ`, `f` admits a
holomorphic logarithm `g` on `unitBall n` such that `z ↦ exp (t * g z)` is a multiplier of
`BesovDirichletSpace n m s`. -/
theorem isMultiplier_rpow_of_isMultiplier_besovDirichlet {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall n, c ≤ ‖f z‖) (t : ℝ) :
    ∃ F : unitBall n → ℂ,
      (∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
        DifferentiableOn ℂ g (unitBall n) ∧
        (∀ z : unitBall n, Complex.exp (g z.1) = f z) ∧
        ∀ z : unitBall n, F z = Complex.exp ((t : ℂ) * g z.1)) ∧
      RKHS.IsMultiplier (BesovDirichletSpace n m s) F := by
  obtain ⟨fExt, hfExt_diff, hfExt_eq⟩ := exists_differentiableOn_of_isMultiplier_besovDirichlet hf
  have hfExt_ne : ∀ z ∈ unitBall n, fExt z ≠ 0 := let ⟨_, _, hc_le⟩ := hc; fun z hz h0 ↦ by
    have := (hc_le ⟨z, hz⟩).trans_eq (congrArg norm (hfExt_eq ⟨z, hz⟩).symm)
    rw [h0, norm_zero] at this; linarith
  have hg_diff := differentiableOn_unitBallLog hfExt_diff hfExt_ne
  have hexp : ∀ z : unitBall n, Complex.exp (unitBallLog fExt z.1) = f z := fun z ↦
    (exp_unitBallLog hfExt_diff hfExt_ne z.2).trans (hfExt_eq z)
  exact ⟨fun z ↦ Complex.exp ((t : ℂ) * unitBallLog fExt z.1),
    ⟨unitBallLog fExt, hg_diff, hexp, fun _ ↦ rfl⟩,
    isMultiplier_exp_mul_log_of_isMultiplier_besovDirichlet hf hc hg_diff hexp t⟩

/-- **Reciprocal multiplier theorem on `BesovDirichletSpace n m s`.** If `f : unitBall n → ℂ` is
a multiplier of `BesovDirichletSpace n m s` (with `Fact (-1 < s)`) and `c ≤ ‖f z‖` on
`unitBall n` for some `c > 0`, then `z ↦ (f z)⁻¹` is also a multiplier of
`BesovDirichletSpace n m s`. -/
theorem isMultiplier_inv_of_isMultiplier_besovDirichlet {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall n, c ≤ ‖f z‖) :
    RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ (f z)⁻¹) := by
  obtain ⟨F, ⟨g, _, hexp, hF_eq⟩, hF_mult⟩ :=
    isMultiplier_rpow_of_isMultiplier_besovDirichlet hf hc (-1)
  rwa [show (fun z : unitBall n ↦ (f z)⁻¹) = F from funext fun z ↦ by
    rw [hF_eq z, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, Complex.exp_neg, hexp z]]

end RootsAndReciprocals

/-! ### Logarithms of Non-Vanishing Multipliers -/

section Logarithms

/-- **Branch-independent logarithmic multiplier characterization on `BesovDirichletSpace n m s`.**
If `f : unitBall n → ℂ` is a multiplier of `BesovDirichletSpace n m s` (with `Fact (-1 < s)`) and
`g` is a holomorphic logarithm of `f` on `unitBall n`, then `z ↦ g z` is a multiplier of
`BesovDirichletSpace n m s` if and only if `g` is bounded on `unitBall n`. -/
theorem isMultiplier_log_iff_bddAbove_besovDirichlet {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg_diff : DifferentiableOn ℂ g (unitBall n))
    (hexp : ∀ z : unitBall n, Complex.exp (g z.1) = f z) :
    RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ g z.1) ↔
      BddAbove (Set.range fun z : unitBall n ↦ ‖g z.1‖) := by
  refine ⟨fun hg_mult ↦ bddAbove_range_norm_of_isMultiplier_besovDirichlet hg_mult, fun hbdd ↦ ?_⟩
  obtain ⟨M, hM⟩ := hbdd
  have hg_le : ∀ z : unitBall n, ‖g z.1‖ ≤ M := fun z ↦ hM ⟨z, rfl⟩
  obtain ⟨fExt, hfExt_diff, hfExt_eq⟩ := exists_differentiableOn_of_isMultiplier_besovDirichlet hf
  have hexp' : ∀ w ∈ unitBall n, Complex.exp (g w) = fExt w := fun w hw ↦
    (hexp ⟨w, hw⟩).trans (hfExt_eq ⟨w, hw⟩).symm
  have hfExt_ne : ∀ w ∈ unitBall n, fExt w ≠ 0 := fun w hw ↦ hexp' w hw ▸ Complex.exp_ne_zero (g w)
  rw [RKHS.isMultiplier_iff]; intro h
  let H := BesovDirichletSpace.representative h
  have hH_diff := BesovDirichletSpace.differentiableOn_representative h
  have hR_diff := differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hH_diff m
  have hR_lp := BesovDirichletSpace.memLp_radialDeriv_representative h
  let a0 : ℂ := -(∑ k ∈ Finset.Icc 1 m, (logMultiplierCoeff m k : ℂ))
  have hF0_mem : MemLp (fun x ↦ g x * radialDeriv^[m] H x) 2 (weightedBallMeasure n s) :=
    memLp_mul_of_continuousOn_bound hg_diff.continuousOn hR_diff.continuousOn hR_lp (C := M)
      fun z hz ↦ hg_le ⟨z, hz⟩
  have hF1_mem : MemLp (fun x ↦ a0 * radialDeriv^[m] H x) 2 (weightedBallMeasure n s) :=
    memLp_mul_of_continuousOn_bound continuousOn_const hR_diff.continuousOn hR_lp (C := ‖a0‖)
      fun _ _ ↦ le_rfl
  have hFk_sum : MemLp (fun x ↦ ∑ k ∈ Finset.Icc 1 m,
      ((logMultiplierCoeff m k : ℂ) * ((fExt x) ^ k)⁻¹) *
      (radialDeriv^[m] (fun y ↦ fExt y ^ k * H y)) x) 2 (weightedBallMeasure n s) :=
    memLp_sum_pow_mul_radialDeriv hf hfExt_diff hfExt_eq h _
      (fun k ↦ ‖(logMultiplierCoeff m k : ℂ)‖ * (Real.exp M) ^ k)
      (fun k _ ↦ continuousOn_const.mul
        ((hfExt_diff.fun_pow k).continuousOn.inv₀ fun z hz ↦ pow_ne_zero k (hfExt_ne z hz)))
      fun k _ z hz ↦ by
        rw [norm_mul, norm_inv, norm_pow, ← inv_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) ?_ k)
          (norm_nonneg _)
        have hlow : Real.exp (-M) ≤ ‖fExt z‖ := by
          rw [← hexp' z hz, Complex.norm_exp]
          exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (g z).re,
            (Complex.abs_re_le_norm (g z)).trans (hg_le ⟨z, hz⟩)])
        exact ((inv_le_inv₀ (norm_pos_iff.mpr (hfExt_ne z hz))
          (Real.exp_pos (-M))).mpr hlow).trans_eq (by rw [Real.exp_neg, inv_inv])
  have hm_lp : MemLp (radialDeriv^[m] (fun x ↦ g x * H x)) 2 (weightedBallMeasure n s) :=
    ((hF0_mem.add hF1_mem).add hFk_sum).ae_eq <| by
      filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
      exact (iterate_radialDeriv_log_mul_eq_sum m hfExt_diff hg_diff hH_diff hexp'
        (by rwa [unitBall_def])).symm
  exact (norm_besovDirichlet_mul_le hg_diff h hm_lp).imp fun w hw ↦ hw.1

/-- **Canonical logarithmic multiplier characterization for `Complex.unitBallLog`.** If the
restriction of `fExt` to `unitBall n` is a nowhere-vanishing multiplier of
`BesovDirichletSpace n m s` (with `Fact (-1 < s)`), then `unitBallLog fExt` is a multiplier of
`BesovDirichletSpace n m s` if and only if it is bounded on `unitBall n`. -/
theorem isMultiplier_unitBallLog_iff_bddAbove_besovDirichlet {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {fExt : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ fExt z.1))
    (hf_ne : ∀ z ∈ unitBall n, fExt z ≠ 0) :
    RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ unitBallLog fExt z.1) ↔
      BddAbove (Set.range fun z : unitBall n ↦ ‖unitBallLog fExt z.1‖) := by
  have hfExt_diff := differentiableOn_of_isMultiplier_besovDirichlet hf
  exact isMultiplier_log_iff_bddAbove_besovDirichlet hf
    (differentiableOn_unitBallLog hfExt_diff hf_ne)
    fun z ↦ exp_unitBallLog hfExt_diff hf_ne z.2

/-- **Existential logarithmic multiplier characterization on `BesovDirichletSpace n m s`.** If
`f : unitBall n → ℂ` is a nowhere-vanishing multiplier of `BesovDirichletSpace n m s` (with
`Fact (-1 < s)`), then `f` admits a holomorphic logarithm `g` on `unitBall n` such that `g` is a
multiplier of `BesovDirichletSpace n m s` if and only if `g` is bounded on `unitBall n`. -/
theorem exists_log_isMultiplier_iff_bddAbove_besovDirichlet {n m : ℕ} {s : ℝ} [Fact (-1 < s)]
    {f : unitBall n → ℂ} (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f)
    (hf_ne : ∀ z : unitBall n, f z ≠ 0) :
    ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ g (unitBall n) ∧
      (∀ z : unitBall n, Complex.exp (g z.1) = f z) ∧
      (RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ g z.1) ↔
        BddAbove (Set.range fun z : unitBall n ↦ ‖g z.1‖)) := by
  obtain ⟨fExt, hfExt_diff, hfExt_eq⟩ := exists_differentiableOn_of_isMultiplier_besovDirichlet hf
  have hfExt_ne : ∀ z ∈ unitBall n, fExt z ≠ 0 := fun z hz h0 ↦
    hf_ne ⟨z, hz⟩ ((hfExt_eq ⟨z, hz⟩).symm.trans h0)
  have hg_diff := differentiableOn_unitBallLog hfExt_diff hfExt_ne
  have hexp : ∀ z : unitBall n, Complex.exp (unitBallLog fExt z.1) = f z := fun z ↦
    (exp_unitBallLog hfExt_diff hfExt_ne z.2).trans (hfExt_eq z)
  exact ⟨unitBallLog fExt, hg_diff, hexp,
    isMultiplier_log_iff_bddAbove_besovDirichlet hf hg_diff hexp⟩

end Logarithms

/-! ### Non-Vacuity Concrete Witness on `BesovDirichletSpace 2 1 1` -/

section Witness

/-- Concrete non-vacuity witness on `BesovDirichletSpace 2 1 1`: for the affine multiplier
`f(z) = 2 + z_0`, we have `1 ≤ ‖f z‖ ≤ 3` on `unitBall 2`, so `f⁻¹`, `f^(1/2)`
(`unitBallRpow fExt (1 / 2)`), and `unitBallLog fExt` are all multipliers of
`BesovDirichletSpace 2 1 1`. -/
theorem besovDirichlet_fin2_roots_logs_witness :
    let hFact : Fact (-1 < (1 : ℝ)) := ⟨by norm_num⟩
    let fExt : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 2 + z 0
    let f : unitBall 2 → ℂ := fun z ↦ fExt z.1
    ∃ hf : RKHS.IsMultiplier (BesovDirichletSpace 2 1 1) f,
      (∀ z : unitBall 2, 1 ≤ ‖f z‖ ∧ ‖f z‖ ≤ 3) ∧
      RKHS.IsMultiplier (BesovDirichletSpace 2 1 1) (fun z : unitBall 2 ↦ (f z)⁻¹) ∧
      RKHS.IsMultiplier (BesovDirichletSpace 2 1 1)
        (fun z : unitBall 2 ↦ unitBallRpow fExt (1 / 2) z.1) ∧
      RKHS.IsMultiplier (BesovDirichletSpace 2 1 1)
        (fun z : unitBall 2 ↦ unitBallLog fExt z.1) := by
  intro hFact fExt f
  have hf : RKHS.IsMultiplier (BesovDirichletSpace 2 1 1) f :=
    (RKHS.isMultiplier_const (BesovDirichletSpace 2 1 1) 2).add
      (BesovDirichletSpace.isMultiplier_coord 2 1 0)
  have hf_bounds : ∀ z : unitBall 2, 1 ≤ ‖f z‖ ∧ ‖f z‖ ≤ 3 := fun z ↦ by
    have hz0 : ‖z.1 0‖ < 1 := (PiLp.norm_apply_le z.1 0).trans_lt (mem_unitBall_iff.mp z.2)
    have hlo : 1 ≤ ‖(2 : ℂ) + z.1 0‖ := by
      have h1 := norm_sub_norm_le (2 : ℂ) (-(z.1 0))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at h1; linarith
    exact ⟨hlo, (norm_add_le (2 : ℂ) (z.1 0)).trans (by rw [Complex.norm_ofNat]; linarith)⟩
  have hfExt_diff_all : Differentiable ℂ fExt :=
    (differentiable_const (2 : ℂ)).fun_add
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
  have hfExt_ne : ∀ z ∈ unitBall 2, fExt z ≠ 0 := fun z hz h0 ↦ by
    have := (hf_bounds ⟨z, hz⟩).1; dsimp only [f] at this; rw [h0, norm_zero] at this; linarith
  have hlog_eq : ∀ z : unitBall 2, unitBallLog fExt z.1 = Complex.log (fExt z.1) := by
    have hslit : ∀ z ∈ unitBall 2, fExt z ∈ Complex.slitPlane := fun z hz ↦ Or.inl <| by
      have hz0 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_unitBall_iff.mp hz)
      have hre : |(z 0).re| < 1 := (Complex.abs_re_le_norm (z 0)).trans_lt hz0
      have hre_val : (fExt z).re = 2 + (z 0).re := by simp [fExt]
      linarith [(abs_lt.mp hre).1]
    have hg_diff : DifferentiableOn ℂ (fun z ↦ Complex.log (fExt z)) (unitBall 2) := fun z hz ↦
      ((Complex.differentiableAt_log (hslit z hz)).comp z (hfExt_diff_all z)).differentiableWithinAt
    exact fun z ↦ (eqOn_unitBallLog_of_exp_eqOn hfExt_diff_all.differentiableOn hfExt_ne
      hg_diff.continuousOn (fun z hz ↦ Complex.exp_log (hfExt_ne z hz)) rfl z.2).symm
  have hlog_bdd : BddAbove (Set.range fun z : unitBall 2 ↦ ‖unitBallLog fExt z.1‖) := by
    refine ⟨Real.log 3 + Real.pi, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp only; rw [hlog_eq z]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (Complex.log (fExt z.1))
    have hre : |(Complex.log (fExt z.1)).re| ≤ Real.log 3 := by
      rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg (hf_bounds z).1)]
      exact Real.log_le_log (by linarith [(hf_bounds z).1]) (hf_bounds z).2
    linarith [Complex.log_im (fExt z.1) ▸ Complex.abs_arg_le_pi (fExt z.1)]
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ z : unitBall 2, c ≤ ‖f z‖ :=
    ⟨1, zero_lt_one, fun z ↦ (hf_bounds z).1⟩
  exact ⟨hf, hf_bounds, isMultiplier_inv_of_isMultiplier_besovDirichlet hf hc,
    isMultiplier_unitBallRpow_of_isMultiplier_besovDirichlet hf hc (1 / 2),
    (isMultiplier_unitBallLog_iff_bddAbove_besovDirichlet hf hfExt_ne).mpr hlog_bdd⟩

end Witness

end Papers.arxiv_2405_14401
