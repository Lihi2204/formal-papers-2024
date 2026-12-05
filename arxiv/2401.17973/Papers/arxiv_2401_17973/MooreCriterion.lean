module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Moore's Interval Existence and Regularity Criterion

Formalizes Section 2 of *Validated numerics for algebraic path tracking*
(`arXiv:2401.17973v1`): Moore's criterion on a finite-dimensional real normed space $V$ with
quantitative operator-norm and residual bounds via Banach's fixed-point theorem.

## Main declarations

- `Papers.arxiv_2401_17973.mooreQuasiNewton`: the quasi-Newton map $g(y) = y - A(f(y))$.
- `Papers.arxiv_2401_17973.moore_fderiv_sub_norm_le`: operator norm bound
  $\|\mathrm{id}_V - A \circ \mathrm{d}f(y)\| \le \rho$ on $x + rB$.
- `Papers.arxiv_2401_17973.moore_quasiNewton_lipschitzOn`: $\rho$-Lipschitz continuity of $g$
  on $x + rB$.
- `Papers.arxiv_2401_17973.moore_quasiNewton_mapsTo`: contraction range $g(x + rB) \subseteq
  x + \rho r B$.
- `moore_criterion`: full quantitative Moore criterion, yielding unique root existence in $x +
  rB$, localization $\|x - \zeta\|
  \le \rho r$, invertibility of $A$ and $\mathrm{d}f(y)$, bounds $\|\mathrm{d}f(y)^{-1} A^{-1}\|
  \le (1 - \rho)^{-1}$ and $\|A\| \le (1 + \rho)\|\mathrm{d}f(y)^{-1}\|$, and residual-distance
  equivalence $(1 - \rho)\|y - \zeta\| \le \|Af(y)\| \le (1 + \rho)\|y - \zeta\|$.

## Source correspondence

- `\label{thm:moore}` (`path-continuation.tex:208-226`): `moore_criterion` (and sub-parts
  (i)--(v)).
- Proof steps `\label{eq:5}` and Banach contraction setup (`path-continuation.tex:244-278`):
  `moore_fderiv_sub_norm_le`, `moore_quasiNewton_lipschitzOn`, `moore_quasiNewton_mapsTo`.

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral Metric Set Topology
open scoped NNReal Pointwise

namespace Papers.arxiv_2401_17973

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The closed ball of radius `r` around `0` equals `r • closedBall 0 1` when `0 < r`. -/
theorem closedBall_zero_eq_smul_unitBall {r : ℝ} (hr : 0 < r) :
    Metric.closedBall (0 : V) r = r • Metric.closedBall (0 : V) 1 := by
  ext v
  simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
  constructor
  · intro hv
    refine ⟨r⁻¹ • v, ?_, smul_inv_smul₀ hr.ne' v⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_one₀ hr).mpr hv
  · rintro ⟨w, hw, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hw

omit [NormedSpace ℝ V] in
/-- Translating `closedBall 0 r` by `x` gives `closedBall x r`. -/
theorem vadd_closedBall_zero (x : V) (r : ℝ) :
    x +ᵥ Metric.closedBall (0 : V) r = Metric.closedBall x r := by
  ext y
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha
  · intro hy
    refine ⟨y - x, ?_, add_sub_cancel x y⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy

/-- The quasi-Newton map $g(y) = y - A(f(y))$ associated with $f : V \to V$ and $A : V \to_L V$. -/
@[expose]
def mooreQuasiNewton (f : V → V) (A : V →L[ℝ] V) (y : V) : V :=
  y - A (f y)

/-- Definitional unfolding of `mooreQuasiNewton`. -/
theorem mooreQuasiNewton_def (f : V → V) (A : V →L[ℝ] V) :
    mooreQuasiNewton f A = fun y ↦ y - A (f y) := rfl

/-- Pointwise evaluation of `mooreQuasiNewton`. -/
@[simp, grind =]
theorem mooreQuasiNewton_apply (f : V → V) (A : V →L[ℝ] V) (y : V) :
    mooreQuasiNewton f A y = y - A (f y) := rfl

/-- Fréchet derivative of `mooreQuasiNewton f A` at `y` whenever `f` is differentiable at `y`. -/
theorem hasFDerivAt_mooreQuasiNewton {f : V → V} (A : V →L[ℝ] V) {y : V}
    (hf : DifferentiableAt ℝ f y) :
    HasFDerivAt (mooreQuasiNewton f A)
      (ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f y)) y := by
  rw [mooreQuasiNewton_def]
  exact (hasFDerivAt_id y).sub (A.hasFDerivAt.comp y hf.hasFDerivAt)

/-- Derivative formula for `mooreQuasiNewton f A` at `y`. -/
theorem fderiv_mooreQuasiNewton {f : V → V} (A : V →L[ℝ] V) {y : V}
    (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ (mooreQuasiNewton f A) y = ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f y) :=
  (hasFDerivAt_mooreQuasiNewton A hf).fderiv

/-- From the Moore hypothesis on `closedBall 0 r`, the operator
`id - A ∘L fderiv ℝ f y` has operator norm at most `ρ` for every `y ∈ closedBall x r`. -/
theorem moore_fderiv_sub_norm_le {f : V → V} {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hr : 0 < r)
    {x : V} {A : V →L[ℝ] V}
    (hmoore : ∀ u ∈ Metric.closedBall (0 : V) r, ∀ v ∈ Metric.closedBall (0 : V) r,
      -A (f x) + (ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f (x + u))) v ∈
        Metric.closedBall (0 : V) (ρ * r))
    {y : V} (hy : y ∈ Metric.closedBall x r) :
    ‖ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f y)‖ ≤ ρ := by
  set L : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f y)
  have hu : y - x ∈ Metric.closedBall (0 : V) r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hxy : x + (y - x) = y := add_sub_cancel x y
  refine ContinuousLinearMap.opNorm_le_bound L hρ0 fun w ↦ ?_
  by_cases hw : w = 0
  · subst hw
    simp
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let c : ℝ := r / ‖w‖
  have hc_pos : 0 < c := div_pos hr hw_pos
  let v : V := c • w
  have hv_norm : ‖v‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact div_mul_cancel₀ r hw_pos.ne'
  have hv_mem : v ∈ Metric.closedBall (0 : V) r := by
    simp [Metric.mem_closedBall, hv_norm]
  have hneg_mem : -v ∈ Metric.closedBall (0 : V) r := by
    simp [Metric.mem_closedBall, hv_norm]
  have h1 := hmoore (y - x) hu v hv_mem
  have h2 := hmoore (y - x) hu (-v) hneg_mem
  rw [hxy, Metric.mem_closedBall, dist_zero_right] at h1 h2
  change ‖-A (f x) + L v‖ ≤ ρ * r at h1
  change ‖-A (f x) + L (-v)‖ ≤ ρ * r at h2
  have hLv : 2 * ‖L v‖ ≤ 2 * (ρ * r) := by
    have hsplit : (2 : ℝ) • L v = (-A (f x) + L v) - (-A (f x) + L (-v)) := by
      rw [map_neg, two_smul]
      abel
    have hnorm2 : ‖(2 : ℝ) • L v‖ = 2 * ‖L v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc
      2 * ‖L v‖ = ‖(-A (f x) + L v) - (-A (f x) + L (-v))‖ := by rw [← hsplit, hnorm2]
      _ ≤ ‖-A (f x) + L v‖ + ‖-A (f x) + L (-v)‖ := norm_sub_le _ _
      _ ≤ ρ * r + ρ * r := add_le_add h1 h2
      _ = 2 * (ρ * r) := by ring
  have hLv' : ‖L v‖ ≤ ρ * r := by linarith
  have hLv_eq : ‖L v‖ = c * ‖L w‖ := by
    rw [show L v = c • L w from L.map_smul c w, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  rw [hLv_eq] at hLv'
  dsimp only [c] at hLv'
  rw [div_mul_eq_mul_div, div_le_iff₀ hw_pos] at hLv'
  have hmul : r * ‖L w‖ ≤ r * (ρ * ‖w‖) := by linarith
  exact le_of_mul_le_mul_left hmul hr

/-- The quasi-Newton map `mooreQuasiNewton f A` is `ρ`-Lipschitz on `closedBall x r` under the
Moore criterion hypotheses. -/
theorem moore_quasiNewton_lipschitzOn {f : V → V} {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hr : 0 < r)
    {x : V} {A : V →L[ℝ] V} (hf : ContDiff ℝ 1 f)
    (hmoore : ∀ u ∈ Metric.closedBall (0 : V) r, ∀ v ∈ Metric.closedBall (0 : V) r,
      -A (f x) + (ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f (x + u))) v ∈
        Metric.closedBall (0 : V) (ρ * r)) :
    LipschitzOnWith (⟨ρ, hρ0⟩ : ℝ≥0) (mooreQuasiNewton f A) (Metric.closedBall x r) := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  refine (convex_closedBall x r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun y _ ↦ (hasFDerivAt_mooreQuasiNewton A (hdiff y)).hasFDerivWithinAt)
    fun y hy ↦ ?_
  change (‖ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f y)‖₊ : ℝ) ≤ ρ
  rw [coe_nnNorm]
  exact moore_fderiv_sub_norm_le hρ0 hr hmoore hy

/-- Under the Moore criterion hypotheses, `mooreQuasiNewton f A` maps `closedBall x r` into
`closedBall x (ρ * r)`. -/
theorem moore_quasiNewton_mapsTo [CompleteSpace V] {f : V → V} {ρ r : ℝ}
    {x : V} {A : V →L[ℝ] V} (hf : ContDiff ℝ 1 f)
    (hmoore : ∀ u ∈ Metric.closedBall (0 : V) r, ∀ v ∈ Metric.closedBall (0 : V) r,
      -A (f x) + (ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f (x + u))) v ∈
        Metric.closedBall (0 : V) (ρ * r)) :
    Set.MapsTo (mooreQuasiNewton f A) (Metric.closedBall x r) (Metric.closedBall x (ρ * r)) := by
  intro y hy
  let u : V := y - x
  have hu : u ∈ Metric.closedBall (0 : V) r := by
    simpa [u, Metric.mem_closedBall, dist_eq_norm] using hy
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_df : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  let γ : ℝ → V := fun t ↦ mooreQuasiNewton f A (x + t • u)
  let γ' : ℝ → V := fun t ↦ (ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f (x + t • u))) u
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    exact (hasFDerivAt_mooreQuasiNewton A (hdiff (x + t • u))).comp_hasDerivAt t hline
  have hcont_deriv : Continuous γ' := by
    have hline_cont : Continuous (fun t : ℝ ↦ x + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hop_cont : Continuous (fun t : ℝ ↦
        ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f (x + t • u))) :=
      continuous_const.sub
        ((ContinuousLinearMap.compL ℝ V V V A).continuous.comp (hcont_df.comp hline_cont))
    exact hop_cont.clm_apply continuous_const
  have hint : γ 1 - γ 0 = ∫ t in (0 : ℝ)..1, γ' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_deriv.intervalIntegrable 0 1)).symm
  have hdiff_x : mooreQuasiNewton f A y - x =
      ∫ t in (0 : ℝ)..1, (-A (f x) + γ' t) := by
    have hy_eq : γ 1 = mooreQuasiNewton f A y := by
      simp [γ, u, add_sub_cancel]
    have hx_eq : γ 0 = x - A (f x) := by
      simp [γ]
    have hsub : mooreQuasiNewton f A y - x = -A (f x) + (γ 1 - γ 0) := by
      rw [hy_eq, hx_eq]
      abel
    have hc : ∫ _ in (0 : ℝ)..1, (-A (f x)) = -A (f x) := by
      simp [intervalIntegral.integral_const]
    calc
      mooreQuasiNewton f A y - x = -A (f x) + (γ 1 - γ 0) := hsub
      _ = (∫ _ in (0 : ℝ)..1, (-A (f x))) + ∫ t in (0 : ℝ)..1, γ' t := by rw [hc, hint]
      _ = ∫ t in (0 : ℝ)..1, (-A (f x) + γ' t) :=
          (intervalIntegral.integral_add intervalIntegrable_const
            (hcont_deriv.intervalIntegrable 0 1)).symm
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖-A (f x) + γ' t‖ ≤ ρ * r := by
    intro t ht
    have htu : t • u ∈ Metric.closedBall (0 : V) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1.le]
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      calc
        t * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
        _ ≤ r := by simpa using hu
    have hmem := hmoore (t • u) htu u hu
    simpa [γ', Metric.mem_closedBall, dist_zero_right] using hmem
  have hnorm_int : ‖∫ t in (0 : ℝ)..1, (-A (f x) + γ' t)‖ ≤
      ∫ _ in (0 : ℝ)..1, (ρ * r) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hbound) intervalIntegrable_const
  have hrhs : ∫ _ in (0 : ℝ)..1, (ρ * r) = ρ * r := by
    simp [intervalIntegral.integral_const]
  rw [Metric.mem_closedBall, dist_eq_norm, hdiff_x]
  exact hnorm_int.trans_eq hrhs

end Helpers

section Invertibility

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real normed space, if `A ∘L B` is invertible then both `A` and `B` are
invertible as continuous linear maps. -/
private lemma isInvertible_of_comp_isInvertible {A B : V →L[ℝ] V}
    (hAB : (A.comp B).IsInvertible) : A.IsInvertible ∧ B.IsInvertible := by
  obtain ⟨E, hE⟩ := hAB
  have hA_surj : Function.Surjective (A : V →ₗ[ℝ] V) := by
    intro y
    refine ⟨B (E.symm y), ?_⟩
    have h1 : (A.comp B) (E.symm y) = E (E.symm y) := by rw [← hE]; rfl
    simpa using h1
  have hA_bij : Function.Bijective (A : V →ₗ[ℝ] V) :=
    ⟨LinearMap.injective_iff_surjective.mpr hA_surj, hA_surj⟩
  let eA : V ≃L[ℝ] V := (LinearEquiv.ofBijective (A : V →ₗ[ℝ] V) hA_bij).toContinuousLinearEquiv
  have hA_inv : A.IsInvertible := ⟨eA, ContinuousLinearMap.ext fun v ↦ rfl⟩
  have hB_eq : B = A.inverse.comp (A.comp B) := by
    rw [← ContinuousLinearMap.comp_assoc, hA_inv.inverse_comp_self, ContinuousLinearMap.id_comp]
  have hAB' : (A.comp B).IsInvertible := ⟨E, hE⟩
  have hB_inv : B.IsInvertible := by
    rw [hB_eq]
    exact hA_inv.inverse.comp hAB'
  exact ⟨hA_inv, hB_inv⟩

/-- **Moore's criterion**: Let `f : V → V` be continuously differentiable on a
finite-dimensional real normed space `V`, let `ρ ∈ (0, 1)`, `x : V`, `r > 0`, and `A : V →L[ℝ] V`.
Assume that for every `u, v ∈ closedBall 0 r`,
`-A (f x) + (id - A ∘L fderiv ℝ f (x + u)) v ∈ closedBall 0 (ρ * r)`.
Then there exists a unique zero `ζ ∈ closedBall x r` of `f`, satisfying:
(i) `‖x - ζ‖ ≤ ρ * r`, and for every `y ∈ closedBall x r`:
(ii) `A` and `fderiv ℝ f y` are invertible;
(iii) `‖(fderiv ℝ f y).inverse.comp A.inverse‖ ≤ (1 - ρ)⁻¹`;
(iv) `‖A‖ ≤ (1 + ρ) * ‖(fderiv ℝ f y).inverse‖`;
(v) `(1 - ρ) * ‖y - ζ‖ ≤ ‖A (f y)‖` and `‖A (f y)‖ ≤ (1 + ρ) * ‖y - ζ‖`. -/
theorem moore_criterion {f : V → V} {ρ r : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    {x : V} {A : V →L[ℝ] V} (hf : ContDiff ℝ 1 f)
    (hmoore : ∀ u ∈ Metric.closedBall (0 : V) r, ∀ v ∈ Metric.closedBall (0 : V) r,
      -A (f x) + (ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f (x + u))) v ∈
        Metric.closedBall (0 : V) (ρ * r)) :
    ∃ ζ ∈ Metric.closedBall x r,
      f ζ = 0 ∧
      (∀ ζ' ∈ Metric.closedBall x r, f ζ' = 0 → ζ' = ζ) ∧
      ‖x - ζ‖ ≤ ρ * r ∧
      ∀ y ∈ Metric.closedBall x r,
        A.IsInvertible ∧
        (fderiv ℝ f y).IsInvertible ∧
        ‖(fderiv ℝ f y).inverse.comp A.inverse‖ ≤ (1 - ρ)⁻¹ ∧
        ‖A‖ ≤ (1 + ρ) * ‖(fderiv ℝ f y).inverse‖ ∧
        (1 - ρ) * ‖y - ζ‖ ≤ ‖A (f y)‖ ∧
        ‖A (f y)‖ ≤ (1 + ρ) * ‖y - ζ‖ := by
  have hmaps_sub : Set.MapsTo (mooreQuasiNewton f A) (Metric.closedBall x r)
      (Metric.closedBall x (ρ * r)) :=
    moore_quasiNewton_mapsTo hf hmoore
  have hmaps : Set.MapsTo (mooreQuasiNewton f A) (Metric.closedBall x r)
      (Metric.closedBall x r) :=
    fun y hy ↦ (Metric.closedBall_subset_closedBall (by nlinarith)) (hmaps_sub hy)
  have hlip : LipschitzOnWith (⟨ρ, hρ0.le⟩ : ℝ≥0) (mooreQuasiNewton f A)
      (Metric.closedBall x r) :=
    moore_quasiNewton_lipschitzOn hρ0.le hr hf hmoore
  let gSub : Metric.closedBall x r → Metric.closedBall x r :=
    fun y ↦ ⟨mooreQuasiNewton f A y.1, hmaps y.2⟩
  have hcontract : ContractingWith (⟨ρ, hρ0.le⟩ : ℝ≥0) gSub := by
    refine ⟨hρ1, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    simpa [gSub, Subtype.dist_eq] using hlip.dist_le_mul a.1 a.2 b.1 b.2
  have hx_mem : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  let _ : CompleteSpace (Metric.closedBall x r) :=
    Metric.isClosed_closedBall.completeSpace_coe
  obtain ⟨ζSub, hfixSub, _, _⟩ :=
    hcontract.exists_fixedPoint ⟨x, hx_mem⟩ (edist_lt_top ⟨x, hx_mem⟩ (gSub ⟨x, hx_mem⟩)).ne
  let ζ : V := ζSub.1
  have hζ_mem : ζ ∈ Metric.closedBall x r := ζSub.2
  have hζ_fix : mooreQuasiNewton f A ζ = ζ := congrArg Subtype.val hfixSub
  have hpt : ∀ y ∈ Metric.closedBall x r,
      A.IsInvertible ∧ (fderiv ℝ f y).IsInvertible ∧
        ‖(fderiv ℝ f y).inverse.comp A.inverse‖ ≤ (1 - ρ)⁻¹ ∧
        ‖A‖ ≤ (1 + ρ) * ‖(fderiv ℝ f y).inverse‖ := by
    intro y hy
    let T : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - A.comp (fderiv ℝ f y)
    have hT_norm : ‖T‖ ≤ ρ := moore_fderiv_sub_norm_le hρ0.le hr hmoore hy
    have hT_lt : ‖T‖ < 1 := hT_norm.trans_lt hρ1
    have h1sub : ContinuousLinearMap.id ℝ V - T = A.comp (fderiv ℝ f y) := by
      simp [T]
    have hu : IsUnit (A.comp (fderiv ℝ f y)) := by
      rw [← h1sub]
      exact (Units.oneSub T hT_lt).isUnit
    have hAB_inv : (A.comp (fderiv ℝ f y)).IsInvertible := by
      obtain ⟨u, hu'⟩ := hu
      refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ V u, ?_⟩
      ext v
      exact congrArg (fun (L : V →L[ℝ] V) ↦ L v) hu'
    obtain ⟨hA_inv, hDf_inv⟩ := isInvertible_of_comp_isInvertible hAB_inv
    have hinv_eq : (fderiv ℝ f y).inverse.comp A.inverse =
        Ring.inverse ((1 : V →L[ℝ] V) - T) := by
      have hcomp_eq : (1 : V →L[ℝ] V) - T = A.comp (fderiv ℝ f y) := h1sub
      have hleft : ((fderiv ℝ f y).inverse.comp A.inverse).comp ((1 : V →L[ℝ] V) - T) =
          ContinuousLinearMap.id ℝ V := by
        rw [hcomp_eq]
        calc
          ((fderiv ℝ f y).inverse.comp A.inverse).comp (A.comp (fderiv ℝ f y))
            = (fderiv ℝ f y).inverse.comp ((A.inverse.comp A).comp (fderiv ℝ f y)) := by
              ext; simp
          _ = (fderiv ℝ f y).inverse.comp ((ContinuousLinearMap.id ℝ V).comp (fderiv ℝ f y)) := by
              rw [hA_inv.inverse_comp_self]
          _ = ContinuousLinearMap.id ℝ V := by
              simpa using hDf_inv.inverse_comp_self
      have hu1 : IsUnit ((1 : V →L[ℝ] V) - T) := hcomp_eq ▸ hu
      calc
        (fderiv ℝ f y).inverse.comp A.inverse
          = ((fderiv ℝ f y).inverse.comp A.inverse) * 1 := (mul_one _).symm
        _ = ((fderiv ℝ f y).inverse.comp A.inverse) *
              (((1 : V →L[ℝ] V) - T) * Ring.inverse ((1 : V →L[ℝ] V) - T)) := by
            rw [Ring.mul_inverse_cancel _ hu1]
        _ = (((fderiv ℝ f y).inverse.comp A.inverse) * ((1 : V →L[ℝ] V) - T)) *
              Ring.inverse ((1 : V →L[ℝ] V) - T) := (mul_assoc _ _ _).symm
        _ = Ring.inverse ((1 : V →L[ℝ] V) - T) := by
            change (((fderiv ℝ f y).inverse.comp A.inverse).comp ((1 : V →L[ℝ] V) - T)) *
              Ring.inverse ((1 : V →L[ℝ] V) - T) = _
            rw [hleft]
            exact one_mul _
    have hinv_norm : ‖(fderiv ℝ f y).inverse.comp A.inverse‖ ≤ (1 - ρ)⁻¹ := by
      rw [hinv_eq]
      have hne := NormedRing.norm_inverse_one_sub_le hT_lt
      have h1_le : ‖(1 : V →L[ℝ] V)‖ - 1 ≤ 0 := by
        rw [ContinuousLinearMap.one_def]
        exact sub_nonpos.mpr (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
      have hinv_mono : (1 - ‖T‖)⁻¹ ≤ (1 - ρ)⁻¹ :=
        inv_anti₀ (sub_pos.mpr hρ1) (sub_le_sub_left hT_norm 1)
      linarith
    have hA_eq : A = (A.comp (fderiv ℝ f y)).comp (fderiv ℝ f y).inverse := by
      calc
        A = A.comp (ContinuousLinearMap.id ℝ V) := (ContinuousLinearMap.comp_id A).symm
        _ = A.comp ((fderiv ℝ f y).comp (fderiv ℝ f y).inverse) := by
            rw [hDf_inv.self_comp_inverse]
        _ = (A.comp (fderiv ℝ f y)).comp (fderiv ℝ f y).inverse := by ext; simp
    have hA_bound : ‖A‖ ≤ (1 + ρ) * ‖(fderiv ℝ f y).inverse‖ := by
      have hAB_norm : ‖A.comp (fderiv ℝ f y)‖ ≤ 1 + ρ := by
        rw [← h1sub]
        calc
          ‖ContinuousLinearMap.id ℝ V - T‖ ≤ ‖ContinuousLinearMap.id ℝ V‖ + ‖T‖ := norm_sub_le _ _
          _ ≤ 1 + ρ := add_le_add (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V)) hT_norm
      calc
        ‖A‖ = ‖(A.comp (fderiv ℝ f y)).comp (fderiv ℝ f y).inverse‖ := by
            conv_lhs => rw [hA_eq]
        _ ≤ ‖A.comp (fderiv ℝ f y)‖ * ‖(fderiv ℝ f y).inverse‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 + ρ) * ‖(fderiv ℝ f y).inverse‖ :=
            mul_le_mul_of_nonneg_right hAB_norm (norm_nonneg _)
    exact ⟨hA_inv, hDf_inv, hinv_norm, hA_bound⟩
  have hA_inv_x : A.IsInvertible := (hpt x hx_mem).1
  have hA_inj : Function.Injective A := by
    obtain ⟨eA, rfl⟩ := hA_inv_x
    exact eA.injective
  have hf_zero : f ζ = 0 := by
    apply hA_inj
    rw [map_zero]
    have hsub : ζ - A (f ζ) = ζ := hζ_fix
    exact sub_eq_self.mp hsub
  have huniq : ∀ ζ' ∈ Metric.closedBall x r, f ζ' = 0 → ζ' = ζ := by
    intro ζ' hζ'_mem hfζ'
    have hfix' : mooreQuasiNewton f A ζ' = ζ' := by simp [hfζ']
    have hd : dist ζ' ζ ≤ ρ * dist ζ' ζ := by
      have h0 := hlip.dist_le_mul ζ' hζ'_mem ζ hζ_mem
      rw [hfix', hζ_fix] at h0
      exact h0
    have h0 : dist ζ' ζ = 0 := by nlinarith [dist_nonneg (x := ζ') (y := ζ)]
    exact dist_eq_zero.mp h0
  have hloc : ‖x - ζ‖ ≤ ρ * r := by
    have hmem : ζ ∈ Metric.closedBall x (ρ * r) := by
      rw [← hζ_fix]
      exact hmaps_sub hζ_mem
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hmem
    exact hmem
  refine ⟨ζ, hζ_mem, hf_zero, huniq, hloc, fun y hy ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hpt y hy
  have hlip_y : ‖mooreQuasiNewton f A y - ζ‖ ≤ ρ * ‖y - ζ‖ := by
    have h0 := hlip.dist_le_mul y hy ζ hζ_mem
    rw [hζ_fix, dist_eq_norm, dist_eq_norm] at h0
    exact h0
  have hAf_id : A (f y) = (y - ζ) - (mooreQuasiNewton f A y - ζ) := by
    simp only [mooreQuasiNewton_apply]
    abel
  have hv_lo : (1 - ρ) * ‖y - ζ‖ ≤ ‖A (f y)‖ := by
    have htri : ‖y - ζ‖ ≤ ‖A (f y)‖ + ‖mooreQuasiNewton f A y - ζ‖ := by
      have : y - ζ = A (f y) + (mooreQuasiNewton f A y - ζ) := by
        simp only [mooreQuasiNewton_apply]
        abel
      calc
        ‖y - ζ‖ = ‖A (f y) + (mooreQuasiNewton f A y - ζ)‖ := congrArg norm this
        _ ≤ ‖A (f y)‖ + ‖mooreQuasiNewton f A y - ζ‖ := norm_add_le _ _
    linarith
  have hv_hi : ‖A (f y)‖ ≤ (1 + ρ) * ‖y - ζ‖ := by
    calc
      ‖A (f y)‖ = ‖(y - ζ) - (mooreQuasiNewton f A y - ζ)‖ := by rw [hAf_id]
      _ ≤ ‖y - ζ‖ + ‖mooreQuasiNewton f A y - ζ‖ := norm_sub_le _ _
      _ ≤ ‖y - ζ‖ + ρ * ‖y - ζ‖ := add_le_add le_rfl hlip_y
      _ = (1 + ρ) * ‖y - ζ‖ := by ring
  exact ⟨h1, h2, h3, h4, hv_lo, hv_hi⟩

end Invertibility

end Papers.arxiv_2401_17973
