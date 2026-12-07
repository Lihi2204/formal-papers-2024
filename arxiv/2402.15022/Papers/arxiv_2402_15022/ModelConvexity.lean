module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15022.Defs

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2402_15022.ModelCalculus

/-!
# Regularized Taylor Model Convexity and Intended-Domain Witness

Proves the directional and operator-norm second-order Taylor remainder bounds, the convexity of
regularized higher-order Taylor models `mtaConModel` and
`mtaObjModel` when `M_q ≥ q * L_q` and `M_p ≥ p * L_p` (Nesterov 2021, Theorem 2; cited in Sections
3 and 5 of `arXiv:2402.15022`), and constructs a concrete non-degenerate intended-domain witness
satisfying all standing assumptions (Assumptions 1–3, convexity, and uniform convexity)
simultaneously on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2402_15022.abs_secondDeriv_sub_highOrderTaylorPoly_le`
- `Papers.arxiv_2402_15022.norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le`
- `Papers.arxiv_2402_15022.deriv2_regPowerTerm_ge`
- `Papers.arxiv_2402_15022.convexOn_mtaConModel_of_convexOn`
- `Papers.arxiv_2402_15022.convexOn_regPowerTerm`
- `Papers.arxiv_2402_15022.convexOn_mtaObjModel_of_convexOn`
- `Papers.arxiv_2402_15022.exists_mta_intended_domain_witness`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Section 2 (`(2.4)`, line 190): `abs_secondDeriv_sub_highOrderTaylorPoly_le`,
  `norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le`.
- Section 3 (lines 296–298) & Section 5 (lines 957–958), citing Nesterov 2021 Theorem 2:
  `deriv2_regPowerTerm_ge`, `convexOn_mtaConModel_of_convexOn`, `convexOn_regPowerTerm`,
  `convexOn_mtaObjModel_of_convexOn`.
- Joint satisfiability of Assumption 1, Assumption 3, and Section 5 convexity
  hypotheses: `exists_mta_intended_domain_witness`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

section NesterovConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiff_highOrderTaylorPoly (φ : E → ℝ) (p : ℕ) (x : E) :
    ContDiff ℝ 2 (fun w ↦ Optimization.highOrderTaylorPoly φ p x w) := by
  have heq : (fun w ↦ Optimization.highOrderTaylorPoly φ p x w) =
      fun w ↦ φ x + ∑ i ∈ Finset.Icc 1 p, (1 / (i.factorial : ℝ)) *
        iteratedFDeriv ℝ i φ x (fun _ : Fin i ↦ w - x) := funext fun w ↦ by
    simp [Optimization.highOrderTaylorPoly_def, Optimization.iteratedDirectionalDeriv_def]
  rw [heq]
  refine contDiff_const.add (ContDiff.sum fun i _ ↦ contDiff_const.mul ?_)
  exact (iteratedFDeriv ℝ i φ x).contDiff.comp
    (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const)

/-- Directional second-derivative Taylor remainder bound: for `p ≥ 2` and a `C^p` function `φ`
with `L_p`-Lipschitz `p`-th iterated Fréchet derivative, along every direction `v : E`,
`|D²φ(y)[v, v] - D²(T_p^φ(·; x))(y)[v, v]| ≤ (L_p / (p - 1)!) * ‖y - x‖ ^ (p - 1) * ‖v‖ ^ 2`. -/
theorem abs_secondDeriv_sub_highOrderTaylorPoly_le {φ : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ}
    (hcd : ContDiff ℝ p φ) (hlip : Optimization.HasLipschitzIteratedFDeriv φ p L_p) (x y v : E) :
    |Optimization.iteratedDirectionalDeriv φ 2 y v -
        Optimization.iteratedDirectionalDeriv
          (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) 2 y v| ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) * ‖v‖ ^ 2 := by
  let g : E → ℝ := fun z ↦ fderiv ℝ φ z v
  have hp1 : 1 ≤ p - 1 := by omega
  have hle_p : (((p - 1 : ℕ) : WithTop ℕ∞) + 1) ≤ (p : WithTop ℕ∞) := by
    have hnat : (p - 1) + 1 ≤ p := by omega
    exact_mod_cast hnat
  have hg_cd : ContDiff ℝ (p - 1) g :=
    (hcd.fderiv_right hle_p).clm_apply contDiff_const
  have hg_lip : Optimization.HasLipschitzIteratedFDeriv g (p - 1) (L_p * ‖v‖) :=
    (hlip.hasLipschitzIteratedDeriv_fderiv (by omega) hcd v).hasLipschitzIteratedFDeriv hg_cd
  have h1 : Optimization.iteratedDirectionalDeriv φ 2 y v = fderiv ℝ g y v := by
    rw [Optimization.iteratedDirectionalDeriv_two]
    have hcd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ φ) :=
      hcd.fderiv_right (by exact_mod_cast hp)
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) y := hcd1.differentiable one_ne_zero y
    have hclm := fderiv_clm_apply hd (differentiableAt_const v)
    have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hclm
    simpa [g, fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] using hval.symm
  have h2 : Optimization.iteratedDirectionalDeriv
        (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) 2 y v =
      fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly g (p - 1) x z) y v := by
    rw [Optimization.iteratedDirectionalDeriv_two]
    have hfun : (fun z ↦ fderiv ℝ (fun w ↦ Optimization.highOrderTaylorPoly φ p x w) z v) =
        fun z ↦ Optimization.highOrderTaylorPoly g (p - 1) x z := funext fun z ↦
      Optimization.fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv (by omega) hcd z v
    have hcd_tay : ContDiff ℝ (1 : ℕ)
        (fderiv ℝ (fun w ↦ Optimization.highOrderTaylorPoly φ p x w)) :=
      (contDiff_highOrderTaylorPoly φ p x).fderiv_right (by norm_num)
    have hd_tay : DifferentiableAt ℝ
        (fderiv ℝ (fun w ↦ Optimization.highOrderTaylorPoly φ p x w)) y :=
      hcd_tay.differentiable one_ne_zero y
    have hclm := fderiv_clm_apply hd_tay (differentiableAt_const v)
    have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hclm
    rw [← hfun]
    simpa [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] using hval.symm
  rw [h1, h2]
  have hbound := hg_lip.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hp1 hg_cd x y
  have heval :
      |fderiv ℝ g y v - fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly g (p - 1) x z) y v| =
      ‖(fderiv ℝ g y - fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly g (p - 1) x z) y) v‖ := by
    rw [Real.norm_eq_abs]; rfl
  rw [heval]
  calc ‖(fderiv ℝ g y -
          fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly g (p - 1) x z) y) v‖
      ≤ ‖fderiv ℝ g y -
          fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly g (p - 1) x z) y‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
    _ ≤ ((L_p * ‖v‖ / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg v)
    _ = (L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) * ‖v‖ ^ 2 := by ring

/-- Operator-norm second-derivative Taylor remainder bound: for `p ≥ 2` and a `C^p` function `φ`
with `L_p`-Lipschitz `p`-th iterated Fréchet derivative, the operator norm of
`D²φ(y) - D²(T_p^φ(·; x))(y)` is at most `(L_p / (p - 1)!) * ‖y - x‖ ^ (p - 1)`. -/
theorem norm_iteratedFDeriv_two_sub_highOrderTaylorPoly_le {φ : E → ℝ} {p : ℕ} (hp : 2 ≤ p)
    {L_p : ℝ} (hcd : ContDiff ℝ p φ) (hlip : Optimization.HasLipschitzIteratedFDeriv φ p L_p)
    (x y : E) :
    ‖iteratedFDeriv ℝ 2 φ y -
        iteratedFDeriv ℝ 2 (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) := by
  let L := iteratedFDeriv ℝ 2 φ y -
    iteratedFDeriv ℝ 2 (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) y
  have hcd2 : ContDiffAt ℝ 2 φ y := (hcd.of_le (by exact_mod_cast hp)).contDiffAt
  have htay2 : ContDiffAt ℝ 2 (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) y :=
    (contDiff_highOrderTaylorPoly φ p x).contDiffAt
  have hsym : ∀ (σ : Equiv.Perm (Fin 2)) (v : Fin 2 → E), L (v ∘ σ) = L v := fun σ v ↦ by
    change iteratedFDeriv ℝ 2 φ y (v ∘ σ) -
        iteratedFDeriv ℝ 2 (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) y (v ∘ σ) =
      iteratedFDeriv ℝ 2 φ y v -
        iteratedFDeriv ℝ 2 (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) y v
    rw [Optimization.iteratedFDeriv_perm_eq hcd2 σ v,
      Optimization.iteratedFDeriv_perm_eq htay2 σ v]
  have hM_nn : 0 ≤ (L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) := by
    have hL : 0 ≤ L_p := hlip.nonneg
    positivity
  have hdiag : ∀ v : E, |L (fun _ ↦ v)| ≤
      ((L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1)) * ‖v‖ ^ 2 := fun v ↦ by
    change |iteratedFDeriv ℝ 2 φ y (fun _ ↦ v) -
        iteratedFDeriv ℝ 2 (fun z ↦ Optimization.highOrderTaylorPoly φ p x z) y (fun _ ↦ v)| ≤ _
    rw [← Optimization.iteratedDirectionalDeriv_def, ← Optimization.iteratedDirectionalDeriv_def]
    exact abs_secondDeriv_sub_highOrderTaylorPoly_le hp hcd hlip x y v
  exact Optimization.norm_le_of_symmetric_diag_bound L hsym hM_nn hdiag

private lemma hasDerivAt_abs_pow_mul_self_zero {r : ℕ} (hr : 1 ≤ r) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ r * u) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm (a := fun u : ℝ ↦ |u| ^ r) ?_ ?_
  · intro u
    by_cases hu : u = 0
    · simp [hu, zero_pow (by omega : r ≠ 0)]
    · simp only [zero_add, abs_zero, zero_pow (by omega : r ≠ 0), zero_mul, sub_zero,
        smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_abs]
      have habs : |u| ≠ 0 := abs_ne_zero.mpr hu
      field_simp [habs]
      exact le_rfl
  · have hlim : Tendsto (fun u : ℝ ↦ |u| ^ r) (𝓝[≠] (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ r)) :=
      ((continuous_abs.pow r).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa [zero_pow (by omega : r ≠ 0)] using hlim

private lemma hasDerivAt_line_norm_sq (x y v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖(y + s • v) - x‖ ^ 2) (2 * ⟪(y + t • v) - x, v⟫) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ (y + s • v) - x) v t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    rw [one_smul] at h1
    exact (h1.const_add y).sub_const x
  have h0 := ((hasFDerivAt_id ((y + t • v) - x)).norm_sq).comp_hasDerivAt t hline
  have hd_eq : ((2 : ℕ) • (innerSL ℝ (id ((y + t • v) - x))).comp
      (ContinuousLinearMap.id ℝ E)) v = 2 * ⟪(y + t • v) - x, v⟫ := by
    have hsm : ((2 : ℕ) • (innerSL ℝ (id ((y + t • v) - x))).comp
        (ContinuousLinearMap.id ℝ E)) v =
        (2 : ℕ) • ((innerSL ℝ (id ((y + t • v) - x))).comp (ContinuousLinearMap.id ℝ E) v) := rfl
    rw [hsm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hd_eq] at h0
  exact h0

omit [InnerProductSpace ℝ E] in
private lemma norm_pow_eq_sq_rpow (z : E) (r : ℕ) :
    ‖z‖ ^ r = (‖z‖ ^ 2) ^ ((r : ℝ) / 2) := by
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
  have hmul : ((2 : ℕ) : ℝ) * ((r : ℝ) / 2) = (r : ℝ) := by push_cast; ring
  rw [hmul, Real.rpow_natCast]

private lemma hasDerivAt_regPowerTerm_line {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (x y v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c / ((k + 1).factorial : ℝ)) * ‖(y + s • v) - x‖ ^ (k + 1))
      ((c / (k.factorial : ℝ)) * ‖(y + t • v) - x‖ ^ (k - 1) * ⟪(y + t • v) - x, v⟫) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    rw [one_smul] at h1
    exact h1.const_add y
  have hcomp := (hasFDerivAt_regPowerTerm hk c x (y + t • v)).comp_hasDerivAt t hline
  have heq_f : ((fun z : E ↦ (c / ((k + 1).factorial : ℝ)) * ‖z - x‖ ^ (k + 1)) ∘
        fun s : ℝ ↦ y + s • v) =
      fun s : ℝ ↦ (c / ((k + 1).factorial : ℝ)) * ‖(y + s • v) - x‖ ^ (k + 1) := rfl
  have heq_d : (((c / (k.factorial : ℝ)) * ‖(y + t • v) - x‖ ^ (k - 1)) •
        innerSL ℝ ((y + t • v) - x)) v =
      (c / (k.factorial : ℝ)) * ‖(y + t • v) - x‖ ^ (k - 1) * ⟪(y + t • v) - x, v⟫ := by
    rw [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [heq_f, heq_d] at hcomp
  exact hcomp

/-- Second-derivative lower bound for `z ↦ (c / (k + 1)!) * ‖z - x‖ ^ (k + 1)` when `k ≥ 1` and
`c ≥ 0`: along any line `t ↦ y + t • v`, the second derivative at `t = 0` is at least
`(c / k!) * ‖y - x‖ ^ (k - 1) * ‖v‖ ^ 2`. -/
theorem deriv2_regPowerTerm_ge {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c) (x y v : E) :
    (c / (k.factorial : ℝ)) * ‖y - x‖ ^ (k - 1) * ‖v‖ ^ 2 ≤
      deriv (deriv fun t : ℝ ↦
        (c / ((k + 1).factorial : ℝ)) * ‖(y + t • v) - x‖ ^ (k + 1)) 0 := by
  let g : ℝ → ℝ := fun t ↦
    (c / (k.factorial : ℝ)) * ‖(y + t • v) - x‖ ^ (k - 1) * ⟪(y + t • v) - x, v⟫
  have hderiv_f : deriv (fun t : ℝ ↦
      (c / ((k + 1).factorial : ℝ)) * ‖(y + t • v) - x‖ ^ (k + 1)) = g :=
    funext fun t ↦ (hasDerivAt_regPowerTerm_line hk c x y v t).deriv
  rw [hderiv_f]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hg_eq : g = fun t ↦ c * ⟪y - x, v⟫ + (c * ‖v‖ ^ 2) * t := funext fun t ↦ by
      simp only [g, Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self, pow_zero, mul_one]
      have hsub : y + t • v - x = (y - x) + t • v := by abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    rw [hg_eq]
    have hd : HasDerivAt (fun t ↦ c * ⟪y - x, v⟫ + (c * ‖v‖ ^ 2) * t) (c * ‖v‖ ^ 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (c * ‖v‖ ^ 2) * t) (c * ‖v‖ ^ 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c * ‖v‖ ^ 2)
      exact h1.const_add (c * ⟪y - x, v⟫)
    rw [hd.deriv]; simp
  · by_cases hyx : y = x
    · subst hyx
      have hlhs : (c / (k.factorial : ℝ)) * ‖y - y‖ ^ (k - 1) * ‖v‖ ^ 2 = 0 := by
        rw [sub_self, norm_zero, zero_pow (by omega : k - 1 ≠ 0), mul_zero, zero_mul]
      rw [hlhs]
      have hg_eq : g = fun t ↦ ((c / (k.factorial : ℝ)) * ‖v‖ ^ (k + 1)) *
          (|t| ^ (k - 1) * t) := by
        ext t
        simp only [g, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hpow : ‖v‖ ^ (k - 1) * ‖v‖ ^ 2 = ‖v‖ ^ (k + 1) := by
          rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
        calc c / (k.factorial : ℝ) * (|t| ^ (k - 1) * ‖v‖ ^ (k - 1)) * (t * ‖v‖ ^ 2)
            = c / (k.factorial : ℝ) * (‖v‖ ^ (k - 1) * ‖v‖ ^ 2) * (|t| ^ (k - 1) * t) := by ring
          _ = c / (k.factorial : ℝ) * ‖v‖ ^ (k + 1) * (|t| ^ (k - 1) * t) := by rw [hpow]
      rw [hg_eq, ((hasDerivAt_abs_pow_mul_self_zero (by omega : 1 ≤ k - 1)).const_mul _).deriv,
        mul_zero]
    · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
      have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr hne
      have hline : HasDerivAt (fun s : ℝ ↦ (y + s • v) - x) v 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) 0 := (hasDerivAt_id 0).smul_const v
        rw [one_smul] at h1
        exact (h1.const_add y).sub_const x
      have hinner : HasDerivAt (fun s : ℝ ↦ ⟪(y + s • v) - x, v⟫) (‖v‖ ^ 2) 0 := by
        have h1 := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hline
        have heq : (innerSL ℝ v ∘ fun s : ℝ ↦ y + s • v - x) = fun s ↦ ⟪(y + s • v) - x, v⟫ :=
          funext fun s ↦ by simp [real_inner_comm]
        rw [heq] at h1
        simpa [real_inner_self_eq_norm_sq] using h1
      have hnorm_sq : HasDerivAt (fun s : ℝ ↦ ‖(y + s • v) - x‖ ^ 2) (2 * ⟪y - x, v⟫) 0 := by
        simpa using hasDerivAt_line_norm_sq x y v 0
      have hpow_d : HasDerivAt (fun s : ℝ ↦ ‖(y + s • v) - x‖ ^ (k - 1))
          (((k - 1 : ℕ) : ℝ) * ‖y - x‖ ^ ((k : ℝ) - 3) * ⟪y - x, v⟫) 0 := by
        have hfun : (fun s : ℝ ↦ ‖(y + s • v) - x‖ ^ (k - 1)) =
            fun s : ℝ ↦ (‖(y + s • v) - x‖ ^ 2) ^ (((k - 1 : ℕ) : ℝ) / 2) :=
          funext fun s ↦ norm_pow_eq_sq_rpow ((y + s • v) - x) (k - 1)
        rw [hfun]
        have hsq_pos : 0 < ‖(y + (0 : ℝ) • v) - x‖ ^ 2 := by simpa using pow_pos hnorm_pos 2
        have hr := (Real.hasDerivAt_rpow_const (p := ((k - 1 : ℕ) : ℝ) / 2)
          (Or.inl hsq_pos.ne')).comp 0 hnorm_sq
        have hval : ((k - 1 : ℕ) : ℝ) / 2 * (‖y + (0 : ℝ) • v - x‖ ^ 2) ^
              (((k - 1 : ℕ) : ℝ) / 2 - 1) * (2 * ⟪y - x, v⟫) =
            ((k - 1 : ℕ) : ℝ) * ‖y - x‖ ^ ((k : ℝ) - 3) * ⟪y - x, v⟫ := by
          simp only [zero_smul, add_zero]
          have h2 : (‖y - x‖ ^ 2) ^ (((k - 1 : ℕ) : ℝ) / 2 - 1) = ‖y - x‖ ^ ((k : ℝ) - 3) := by
            rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_mul hnorm_pos.le]
            congr 1
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            rw [hcast]; push_cast; ring
          rw [h2]; ring
        rw [hval] at hr
        exact hr
      have hg_d : HasDerivAt g
          ((c / (k.factorial : ℝ)) *
            ((((k - 1 : ℕ) : ℝ) * ‖y - x‖ ^ ((k : ℝ) - 3) * ⟪y - x, v⟫) * ⟪y - x, v⟫ +
              ‖y - x‖ ^ (k - 1) * ‖v‖ ^ 2)) 0 := by
        have hprod := (hpow_d.const_mul (c / (k.factorial : ℝ))).mul hinner
        have hval : c / (k.factorial : ℝ) *
              (((k - 1 : ℕ) : ℝ) * ‖y - x‖ ^ ((k : ℝ) - 3) * ⟪y - x, v⟫) *
                ⟪y + (0 : ℝ) • v - x, v⟫ +
            c / (k.factorial : ℝ) * ‖y + (0 : ℝ) • v - x‖ ^ (k - 1) * ‖v‖ ^ 2 =
          c / (k.factorial : ℝ) *
            ((((k - 1 : ℕ) : ℝ) * ‖y - x‖ ^ ((k : ℝ) - 3) * ⟪y - x, v⟫) * ⟪y - x, v⟫ +
              ‖y - x‖ ^ (k - 1) * ‖v‖ ^ 2) := by
          simp only [zero_smul, add_zero]; ring
        rw [hval] at hprod
        exact hprod
      rw [hg_d.deriv]
      have hterm_nn : 0 ≤ (c / (k.factorial : ℝ)) *
          ((((k - 1 : ℕ) : ℝ) * ‖y - x‖ ^ ((k : ℝ) - 3) * ⟪y - x, v⟫) * ⟪y - x, v⟫) := by
        have hsq : 0 ≤ ⟪y - x, v⟫ * ⟪y - x, v⟫ := mul_self_nonneg _
        have h1 : 0 ≤ (c / (k.factorial : ℝ)) * ((k - 1 : ℕ) : ℝ) * ‖y - x‖ ^ ((k : ℝ) - 3) :=
          mul_nonneg (mul_nonneg (div_nonneg hc (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (Real.rpow_nonneg hnorm_pos.le _)
        nlinarith
      linarith

/-- Convexity of the regularized higher-order Taylor model `y ↦ mtaConModel φ q M_q y x`: if
`φ : E → ℝ` is convex and `C^q` (`q ≥ 1`) with `L_q`-Lipschitz `q`-th iterated Fréchet derivative,
and `M_q ≥ q * L_q`, then `y ↦ mtaConModel φ q M_q y x` is convex on `Set.univ`. -/
theorem convexOn_mtaConModel_of_convexOn {φ : E → ℝ} {q : ℕ} (hq : 1 ≤ q) {L_q M_q : ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcd : ContDiff ℝ q φ)
    (hlip : Optimization.HasLipschitzIteratedFDeriv φ q L_q)
    (hMq : (q : ℝ) * L_q ≤ M_q) (x : E) :
    ConvexOn ℝ Set.univ (fun y ↦ mtaConModel φ q M_q y x) := by
  have hM_nn : 0 ≤ M_q := le_trans (mul_nonneg (Nat.cast_nonneg q) hlip.1) hMq
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  let v : E := y₂ - y₁
  let ψ : ℝ → ℝ := fun t ↦ mtaConModel φ q M_q (y₁ + t • v) x
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ y₁ + r • v) v s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r • v) ((1 : ℝ) • v) s := (hasDerivAt_id s).smul_const v
    rw [one_smul] at h1
    exact h1.const_add y₁
  let g_reg : ℝ → ℝ := fun s ↦
    (M_q / (q.factorial : ℝ)) * ‖(y₁ + s • v) - x‖ ^ (q - 1) * ⟪(y₁ + s • v) - x, v⟫
  have hψ_deriv_at : ∀ s : ℝ, HasDerivAt ψ
      (fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ q x z) (y₁ + s • v) v + g_reg s) s :=
    fun s ↦ by
      have hfd1 : DifferentiableAt ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ q x z)
          (y₁ + s • v) :=
        (Optimization.hasFDerivAt_highOrderTaylorPoly (g := φ) (p := q) (z := x)
          hcd.contDiffAt (y₁ + s • v)).differentiableAt
      have h1 : HasDerivAt (fun r : ℝ ↦ Optimization.highOrderTaylorPoly φ q x (y₁ + r • v))
          (fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ q x z) (y₁ + s • v) v) s := by
        simpa [Function.comp_def] using hfd1.hasFDerivAt.comp_hasDerivAt s (hline s)
      have h2 := hasDerivAt_regPowerTerm_line hq M_q x y₁ v s
      simp only [ψ, mtaConModel_def]
      exact h1.fun_add h2
  have hψ_diff : Differentiable ℝ ψ := fun s ↦ (hψ_deriv_at s).differentiableAt
  have hderiv_ψ : deriv ψ = fun s ↦
      fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ q x z) (y₁ + s • v) v + g_reg s :=
    funext fun s ↦ (hψ_deriv_at s).deriv
  have hψ'_diff : Differentiable ℝ (deriv ψ) := by
    rw [hderiv_ψ]
    intro t
    refine DifferentiableAt.fun_add ?_ ?_
    · have hcd_tay : ContDiff ℝ (1 : ℕ)
          (fderiv ℝ (fun w ↦ Optimization.highOrderTaylorPoly φ q x w)) :=
        (contDiff_highOrderTaylorPoly φ q x).fderiv_right (by norm_num)
      have hd1 : Differentiable ℝ
          (fun z ↦ fderiv ℝ (fun w ↦ Optimization.highOrderTaylorPoly φ q x w) z v) :=
        (hcd_tay.differentiable one_ne_zero).clm_apply (differentiable_const v)
      exact (hd1 (y₁ + t • v)).comp t (hline t).differentiableAt
    · rcases eq_or_lt_of_le hq with rfl | hq2
      · have hg_lin : g_reg = fun s ↦ M_q * ⟪y₁ - x, v⟫ + (M_q * ‖v‖ ^ 2) * s := funext fun s ↦ by
          simp only [g_reg, Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self, pow_zero,
            mul_one]
          have : y₁ + s • v - x = (y₁ - x) + s • v := by abel
          rw [this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
        rw [hg_lin]; fun_prop
      · by_cases hzero : y₁ + t • v = x
        · have hshift : g_reg = fun s ↦ ((M_q / (q.factorial : ℝ)) * ‖v‖ ^ (q + 1)) *
              (|s - t| ^ (q - 1) * (s - t)) := funext fun s ↦ by
            have hsub : y₁ + s • v - x = (s - t) • v := by
              calc y₁ + s • v - x = (y₁ + t • v - x) + (s - t) • v := by rw [sub_smul]; abel
                _ = (s - t) • v := by rw [hzero, sub_self, zero_add]
            simp only [g_reg, hsub, norm_smul, Real.norm_eq_abs, mul_pow,
              real_inner_smul_left, real_inner_self_eq_norm_sq]
            have hpow : ‖v‖ ^ (q - 1) * ‖v‖ ^ 2 = ‖v‖ ^ (q + 1) := by
              rw [← pow_add, show q - 1 + 2 = q + 1 by omega]
            calc M_q / (q.factorial : ℝ) * (|s - t| ^ (q - 1) * ‖v‖ ^ (q - 1)) *
                  ((s - t) * ‖v‖ ^ 2)
                = M_q / (q.factorial : ℝ) * (‖v‖ ^ (q - 1) * ‖v‖ ^ 2) *
                    (|s - t| ^ (q - 1) * (s - t)) := by ring
              _ = M_q / (q.factorial : ℝ) * ‖v‖ ^ (q + 1) *
                    (|s - t| ^ (q - 1) * (s - t)) := by rw [hpow]
          rw [hshift]
          have h0 := hasDerivAt_abs_pow_mul_self_zero (by omega : 1 ≤ q - 1)
          have hsub_d : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
          have hcomp := (h0.comp_of_eq t hsub_d (sub_self t).symm).const_mul
            ((M_q / (q.factorial : ℝ)) * ‖v‖ ^ (q + 1))
          exact hcomp.differentiableAt
        · have hnorm_ne : ‖(y₁ + t • v) - x‖ ^ 2 ≠ 0 :=
            pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzero))
          have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ ‖(y₁ + s • v) - x‖ ^ (q - 1)) t := by
            have hfun : (fun s : ℝ ↦ ‖(y₁ + s • v) - x‖ ^ (q - 1)) =
                fun s : ℝ ↦ (‖(y₁ + s • v) - x‖ ^ 2) ^ (((q - 1 : ℕ) : ℝ) / 2) :=
              funext fun s ↦ norm_pow_eq_sq_rpow ((y₁ + s • v) - x) (q - 1)
            rw [hfun]
            exact (Real.differentiableAt_rpow_const_of_ne (((q - 1 : ℕ) : ℝ) / 2) hnorm_ne).comp t
              (hasDerivAt_line_norm_sq x y₁ v t).differentiableAt
          have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ ⟪(y₁ + s • v) - x, v⟫) t := by
            have hcomp := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t ((hline t).sub_const x)
            have heq : (innerSL ℝ v ∘ fun s : ℝ ↦ y₁ + s • v - x) =
                fun s ↦ ⟪(y₁ + s • v) - x, v⟫ := funext fun s ↦ by simp [real_inner_comm]
            rw [heq] at hcomp
            exact hcomp.differentiableAt
          exact (h1.const_mul (M_q / (q.factorial : ℝ))).fun_mul h2
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine convexOn_of_deriv2_nonneg convex_univ hψ_diff.continuous.continuousOn
      hψ_diff.differentiableOn hψ'_diff.differentiableOn fun t _ ↦ ?_
    change 0 ≤ deriv (deriv ψ) t
    set y := y₁ + t • v
    have hshift_eq : deriv (deriv ψ) t =
        deriv (deriv (fun s : ℝ ↦ mtaConModel φ q M_q (y + s • v) x)) 0 := by
      have hfun : (fun s : ℝ ↦ mtaConModel φ q M_q (y + s • v) x) = fun s : ℝ ↦ ψ (t + s) := by
        ext s; simp only [ψ, y, add_smul, add_assoc]
      rw [hfun]
      have hd1 : deriv (fun s : ℝ ↦ ψ (t + s)) = fun s : ℝ ↦ deriv ψ (t + s) := funext fun s ↦ by
        have := (hψ_diff (t + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add t)
        simpa [Function.comp_def] using this.deriv
      rw [hd1]
      have hd2 := (hψ'_diff (t + 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      simpa [Function.comp_def] using hd2.deriv.symm
    rw [hshift_eq]
    let f₁ : ℝ → ℝ := fun s ↦ Optimization.highOrderTaylorPoly φ q x (y + s • v)
    let f₂ : ℝ → ℝ := fun s ↦ (M_q / ((q + 1).factorial : ℝ)) * ‖(y + s • v) - x‖ ^ (q + 1)
    have hline_y : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ y + r • v) v s := fun s ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ r • v) ((1 : ℝ) • v) s := (hasDerivAt_id s).smul_const v
      rw [one_smul] at h1
      exact h1.const_add y
    have hf₁_d : Differentiable ℝ f₁ := fun s ↦ by
      have hfd1 := Optimization.hasFDerivAt_highOrderTaylorPoly (g := φ) (p := q) (z := x)
        hcd.contDiffAt (y + s • v)
      exact (hfd1.comp_hasDerivAt s (hline_y s)).differentiableAt
    have hf₂_d : Differentiable ℝ f₂ := fun s ↦
      (hasDerivAt_regPowerTerm_line hq M_q x y v s).differentiableAt
    have hderiv_split : deriv (fun s ↦ mtaConModel φ q M_q (y + s • v) x) =
        fun s ↦ deriv f₁ s + deriv f₂ s := funext fun s ↦ by
      simp only [mtaConModel_def]
      change deriv (fun r ↦ f₁ r + f₂ r) s = _
      exact ((hf₁_d s).hasDerivAt.fun_add (hf₂_d s).hasDerivAt).deriv
    have hcd_tay := contDiff_highOrderTaylorPoly φ q x
    have hf₁'_eq : deriv f₁ = fun s ↦
        fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ q x z) (y + s • v) v :=
      funext fun s ↦ by
      have hcomp := ((hcd_tay.differentiable (by decide) (y + s • v)).hasFDerivAt).comp_hasDerivAt s
        (hline_y s)
      exact hcomp.deriv
    have hf₁'_d0 : HasDerivAt (deriv f₁)
        (Optimization.iteratedDirectionalDeriv
          (fun z ↦ Optimization.highOrderTaylorPoly φ q x z) 2 y v) 0 := by
      rw [hf₁'_eq]
      have hcd1 : ContDiff ℝ (1 : ℕ)
          (fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ q x z)) :=
        hcd_tay.fderiv_right (by norm_num)
      have hd_fderiv : DifferentiableAt ℝ
          (fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ q x z)) y :=
        hcd1.differentiable one_ne_zero y
      have hfd_v := hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
      have hline0 : HasDerivAt (fun r : ℝ ↦ y + r • v) v 0 := hline_y 0
      have hcomp := hfd_v.comp_hasDerivAt_of_eq 0 hline0 (by simp)
      simpa [Function.comp_def, Optimization.iteratedDirectionalDeriv_two] using hcomp
    have hf₂'_d0 : DifferentiableAt ℝ (deriv f₂) 0 := by
      have hsum_d0 : DifferentiableAt ℝ (fun s ↦ deriv f₁ s + deriv f₂ s) 0 := by
        rw [← hderiv_split]
        have hfun : (fun s : ℝ ↦ mtaConModel φ q M_q (y + s • v) x) = fun s : ℝ ↦ ψ (t + s) := by
          ext s; simp only [ψ, y, add_smul, add_assoc]
        rw [hfun]
        have hd1 : deriv (fun s : ℝ ↦ ψ (t + s)) = fun s : ℝ ↦ deriv ψ (t + s) := funext fun s ↦ by
          have := (hψ_diff (t + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add t)
          simpa [Function.comp_def] using this.deriv
        rw [hd1]
        exact (hψ'_diff (t + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add t).differentiableAt
      have heq : deriv f₂ = fun s ↦ (deriv f₁ s + deriv f₂ s) - deriv f₁ s :=
        funext fun s ↦ by ring
      rw [heq]
      exact hsum_d0.fun_sub hf₁'_d0.differentiableAt
    rw [hderiv_split, (hf₁'_d0.fun_add hf₂'_d0.hasDerivAt).deriv]
    have hreg_ge := deriv2_regPowerTerm_ge hq hM_nn x y v
    rcases eq_or_lt_of_le hq with rfl | hq2
    · have hT1_aff : Optimization.iteratedDirectionalDeriv
          (fun z ↦ Optimization.highOrderTaylorPoly φ 1 x z) 2 y v = 0 := by
        have hlin : fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ 1 x z) =
            fun _ ↦ fderiv ℝ φ x := funext fun z ↦ by
          have hfd := Optimization.hasFDerivAt_highOrderTaylorPoly (g := φ) (p := 1) (z := x)
            hcd.contDiffAt z
          have h1 : (∑ j ∈ Finset.range 1, (1 / (j.factorial : ℝ)) •
              ((iteratedFDeriv ℝ (j + 1) φ x).toContinuousLinearMap
                (fun _ : Fin (j + 1) ↦ z - x) 0)) = fderiv ℝ φ x := by
            ext u
            simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
              div_one, one_smul, ContinuousMultilinearMap.toContinuousLinearMap_apply]
            rw [iteratedFDeriv_one_apply]
            rfl
          rw [h1] at hfd; exact hfd.fderiv
        rw [Optimization.iteratedDirectionalDeriv_two, hlin, fderiv_const_apply]; simp
      rw [hT1_aff, zero_add]
      have hnn : 0 ≤ (M_q / ((1 : ℕ).factorial : ℝ)) * ‖y - x‖ ^ (1 - 1) * ‖v‖ ^ 2 := by positivity
      exact hnn.trans hreg_ge
    · have hphi_nn : 0 ≤ Optimization.iteratedDirectionalDeriv φ 2 y v := by
        have hcd2 : ContDiff ℝ 2 φ := hcd.of_le (by exact_mod_cast hq2)
        have hline_conv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ φ (y + s • v)) := by
          refine ⟨convex_univ, fun s₁ _ s₂ _ α β hα hβ hαβ ↦ ?_⟩
          have hpt : y + (α * s₁ + β * s₂) • v = α • (y + s₁ • v) + β • (y + s₂ • v) := by
            have hy : α • y + β • y = y := by rw [← add_smul, hαβ, one_smul]
            calc y + (α * s₁ + β * s₂) • v
                = (α • y + β • y) + ((α * s₁) • v + (β * s₂) • v) := by rw [hy, add_smul]
              _ = (α • y + α • (s₁ • v)) + (β • y + β • (s₂ • v)) := by
                    rw [mul_smul, mul_smul]; abel
              _ = α • (y + s₁ • v) + β • (y + s₂ • v) := by rw [← smul_add, ← smul_add]
          simpa [smul_eq_mul, hpt] using hconv.2 (Set.mem_univ (y + s₁ • v))
            (Set.mem_univ (y + s₂ • v)) hα hβ hαβ
        have hd1 : ∀ s, HasDerivAt (fun r : ℝ ↦ φ (y + r • v)) (fderiv ℝ φ (y + s • v) v) s :=
          fun s ↦ (hcd2.differentiable (by decide) (y + s • v)).hasFDerivAt.comp_hasDerivAt s
            (hline_y s)
        have hd2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (y + s • v) v)
            (Optimization.iteratedDirectionalDeriv φ 2 y v) 0 := by
          have hcd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ φ) := hcd2.fderiv_right (by norm_num)
          have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) y := hcd1.differentiable one_ne_zero y
          have hfd_v := hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
          have hcomp := hfd_v.comp_hasDerivAt_of_eq 0 (hline_y 0) (by simp)
          simpa [Function.comp_def, Optimization.iteratedDirectionalDeriv_two] using hcomp
        have hmono : Monotone (fun s : ℝ ↦ fderiv ℝ φ (y + s • v) v) := by
          have hderiv_eq : deriv (fun r : ℝ ↦ φ (y + r • v)) = fun s ↦ fderiv ℝ φ (y + s • v) v :=
            funext fun s ↦ (hd1 s).deriv
          rw [← hderiv_eq]
          have hmonoOn := hline_conv.monotoneOn_deriv (fun s _ ↦ (hd1 s).differentiableAt)
          exact fun s₁ s₂ hs ↦ hmonoOn (Set.mem_univ s₁) (Set.mem_univ s₂) hs
        exact ge_of_tendsto hd2.tendsto_slope_zero_right <|
          eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by
            simp only [zero_add, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr hs.le) (sub_nonneg.mpr (hmono hs.le))
      have hrem := abs_secondDeriv_sub_highOrderTaylorPoly_le hq2 hcd hlip x y v
      have hcoeff : L_q / ((q - 1).factorial : ℝ) ≤ M_q / (q.factorial : ℝ) := by
        have hfac : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
          simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
        rw [hfac, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : (0 : ℝ) < ((q - 1).factorial : ℝ) := by positivity
        nlinarith [hMq]
      have hle_reg : (L_q / ((q - 1).factorial : ℝ)) * ‖y - x‖ ^ (q - 1) * ‖v‖ ^ 2 ≤
          (M_q / (q.factorial : ℝ)) * ‖y - x‖ ^ (q - 1) * ‖v‖ ^ 2 := by
        gcongr
      linarith [(abs_le.mp hrem).2, hreg_ge]
  have hpt : a • y₁ + b • y₂ = y₁ + b • v := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul]; dsimp [v]; rw [smul_sub]; abel
  have hconv_line := hψ_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  simpa [ψ, hpt, smul_eq_mul, v] using hconv_line

/-- Convexity of the power regularizer `y ↦ (c / (k + 1)!) * ‖y - x‖ ^ (k + 1)` when `k ≥ 1` and
`c ≥ 0`. -/
theorem convexOn_regPowerTerm {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ConvexOn ℝ Set.univ (fun y : E ↦ (c / ((k + 1).factorial : ℝ)) * ‖y - x‖ ^ (k + 1)) := by
  have h0 := convexOn_mtaConModel_of_convexOn (φ := fun _ : E ↦ (0 : ℝ)) hk (L_q := 0) (M_q := c)
    (convexOn_const 0 convex_univ) contDiff_const
    ⟨le_rfl, fun _ _ ↦ by rw [iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]; simp⟩
    (by simpa using hc) x
  refine h0.congr fun y _ ↦ ?_
  simp only [mtaConModel_def, Optimization.highOrderTaylorPoly_def]
  have hsum : ∑ i ∈ Finset.Icc 1 k, (1 / (i.factorial : ℝ)) *
      Optimization.iteratedDirectionalDeriv (fun _ : E ↦ (0 : ℝ)) i x (y - x) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Optimization.iteratedDirectionalDeriv_const_of_ne_zero 0
        (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1), mul_zero]
  rw [hsum, zero_add, zero_add]

/-- Convexity of the doubly regularized Taylor objective model `y ↦ mtaObjModel F₀ p q M_p M y x`:
if `F₀` is convex and `C^p` (`p ≥ 1`) with `L_p`-Lipschitz `p`-th iterated Fréchet derivative,
`M_p ≥ p * L_p`, `q ≥ 1`, and `M ≥ 0`, then `y ↦ mtaObjModel F₀ p q M_p M y x` is convex on
`Set.univ`. -/
theorem convexOn_mtaObjModel_of_convexOn {F₀ : E → ℝ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L_p M_p M : ℝ} (hconv : ConvexOn ℝ Set.univ F₀) (hcd : ContDiff ℝ p F₀)
    (hlip : Optimization.HasLipschitzIteratedFDeriv F₀ p L_p)
    (hMp : (p : ℝ) * L_p ≤ M_p) (hM : 0 ≤ M) (x : E) :
    ConvexOn ℝ Set.univ (fun y ↦ mtaObjModel F₀ p q M_p M y x) := by
  have h1 := convexOn_mtaConModel_of_convexOn hp hconv hcd hlip hMp x
  have h2 := convexOn_regPowerTerm hq hM x
  exact (h1.add h2).congr fun y _ ↦ by simp [mtaObjModel_def, mtaConModel_def]

end NesterovConvexity

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete joint satisfiability witness on `EuclideanSpace ℝ (Fin 2)` with `m = 1` inequality
constraint and orders `p = 2`, `q = 2`: `F₀(x) = (1/2) ‖x‖^2`, `h(x) = 0`, and
`F₁(x) = (1/2) ‖x‖^2 - 1` jointly satisfy `HasSmoothData`, `HasFeasibleBoundedSublevels`,
`HasMFCQ`, convexity of `F₀` and `F₁`, and uniform convexity of `F₀` of order `(2, 1)`. -/
theorem exists_mta_intended_domain_witness :
    ∃ (F₀ h : EuclideanSpace ℝ (Fin 2) → ℝ) (F : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L_p : ℝ) (L_q : Fin 1 → ℝ),
      HasSmoothData F₀ h F 2 2 L_p L_q ∧
      HasFeasibleBoundedSublevels F₀ h F ∧
      HasMFCQ F ∧
      ConvexOn ℝ Set.univ F₀ ∧ (∀ i, ConvexOn ℝ Set.univ (F i)) ∧
      IsUniformlyConvexOfOrder F₀ 2 1 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let F₀ : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let h : E2 → ℝ := fun _ ↦ 0
  let F : Fin 1 → E2 → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1
  have hF₀_cd : ContDiff ℝ 2 F₀ := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hF₁_cd : ContDiff ℝ 2 (F 0) := hF₀_cd.sub contDiff_const
  have hF₀_grad : ∀ x : E2, HasGradientAt F₀ x x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)
    have hclm : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (id x)).comp (ContinuousLinearMap.id ℝ E2)) =
        InnerProductSpace.toDual ℝ E2 x := by
      ext v
      simp [nsmul_eq_mul]
    rw [hclm] at h1
    exact h1
  have hF₁_grad : ∀ x : E2, HasGradientAt (F 0) x x := fun x ↦ by
    have h1 := (hF₀_grad x).hasFDerivAt.sub_const 1
    exact hasGradientAt_iff_hasFDerivAt.mpr h1
  have hF₀_lip0 : Optimization.HasLipschitzIteratedDeriv F₀ 2 0 := by
    refine ⟨le_rfl, fun x y v _ ↦ ?_⟩
    have hconst : ∀ w : E2, Optimization.iteratedDirectionalDeriv F₀ 2 w v = ‖v‖ ^ 2 := fun w ↦ by
      simpa [F₀] using Optimization.iteratedDirectionalDeriv_two_add_quad
        (f := fun _ : E2 ↦ (0 : ℝ)) contDiffAt_const (1 / 2 : ℝ) 0 v (x := w)
    rw [hconst x, hconst y, sub_self, abs_zero, zero_mul]
  have hF₀_lip1 : Optimization.HasLipschitzIteratedFDeriv F₀ 2 1 :=
    (hF₀_lip0.mono zero_le_one).hasLipschitzIteratedFDeriv hF₀_cd
  have hF₁_lip0 : Optimization.HasLipschitzIteratedDeriv (F 0) 2 0 := by
    refine ⟨le_rfl, fun x y v _ ↦ ?_⟩
    have hconst : ∀ w : E2, Optimization.iteratedDirectionalDeriv (F 0) 2 w v = ‖v‖ ^ 2 :=
      fun w ↦ by
        have : F 0 = fun u ↦ (fun _ : E2 ↦ (-1 : ℝ)) u + (1 / 2 : ℝ) * ‖u - 0‖ ^ 2 := by
          ext u; simp [F]; ring
        rw [this]
        simpa using Optimization.iteratedDirectionalDeriv_two_add_quad
          (f := fun _ : E2 ↦ (-1 : ℝ)) contDiffAt_const (1 / 2 : ℝ) 0 v (x := w)
    rw [hconst x, hconst y, sub_self, abs_zero, zero_mul]
  have hF₁_lip1 : Optimization.HasLipschitzIteratedFDeriv (F 0) 2 1 :=
    (hF₁_lip0.mono zero_le_one).hasLipschitzIteratedFDeriv hF₁_cd
  have hF₀_conv : ConvexOn ℝ Set.univ F₀ := by
    have hreg := convexOn_regPowerTerm (E := E2) (k := 1) le_rfl (c := 1) zero_le_one 0
    refine hreg.congr fun x _ ↦ ?_
    simp [F₀, Nat.factorial_two]
  have hF₁_conv : ConvexOn ℝ Set.univ (F 0) :=
    hF₀_conv.add (convexOn_const (-1 : ℝ) convex_univ) |>.congr fun x _ ↦ by simp [F]; ring
  refine ⟨F₀, h, F, 1, fun _ ↦ 1, ?_, ?_, ?_, hF₀_conv, fun i ↦ by fin_cases i; exact hF₁_conv, ?_⟩
  · rw [hasSmoothData_iff]
    refine ⟨by decide, by decide, zero_lt_one, fun _ ↦ zero_lt_one, hF₀_cd, hF₀_lip1,
      fun i ↦ by fin_cases i; exact hF₁_cd,
      fun i ↦ by fin_cases i; exact hF₁_lip1,
      convexOn_const 0 convex_univ, continuous_const⟩
  · rw [hasFeasibleBoundedSublevels_iff]
    refine ⟨⟨0, mem_feasibleSet_iff.mpr fun i ↦ by fin_cases i; simp [F]⟩, fun x₀ _ ↦ ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall (0 : E2)]
    refine ⟨2, fun x hx ↦ ?_⟩
    have hx_feas := (mem_sublevelSet_iff.mp hx).1
    have hx0 : F 0 x ≤ 0 := mem_feasibleSet_iff.mp hx_feas 0
    simp only [Metric.mem_closedBall, dist_zero_right]
    dsimp [F] at hx0
    nlinarith [norm_nonneg x]
  · rw [hasMFCQ_iff]
    intro x _
    by_cases hx0 : x = 0
    · refine ⟨0, fun i hi ↦ ?_⟩
      fin_cases i
      simp [mem_activeSet_iff, F, hx0] at hi
    · refine ⟨-x, fun i _ ↦ ?_⟩
      fin_cases i
      rw [(hF₁_grad x).gradient, inner_neg_right, real_inner_self_eq_norm_sq]
      linarith [pow_pos (norm_pos_iff.mpr hx0) 2]
  · rw [isUniformlyConvexOfOrder_iff]
    refine ⟨by norm_num, zero_lt_one, fun x y ↦ ?_, hF₀_cd.differentiable (by decide)⟩
    rw [(hF₀_grad x).gradient, Real.rpow_two, norm_sub_sq_real, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm x y]
    simp only [F₀]
    linarith

end Witness

end Papers.arxiv_2402_15022
