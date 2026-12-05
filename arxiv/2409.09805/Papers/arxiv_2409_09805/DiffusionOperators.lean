module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "On equilibrium
   in control problems with applications to evolution systems", arXiv:2409.09805 (v1),
   https://arxiv.org/abs/2409.09805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import Papers.arxiv_2409_09805.SemiObservabilityCore
public import TauCeti.Analysis.PDE.Spectrum.Interval

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Dirichlet Heat Semigroup Compactness and Binary Superposition Operators on $L^2(\Omega)$

This module establishes the functional-analytic and PDE operator foundations for Section 5
(*Application*) of Radu Precup and Andrei Stan, *On equilibrium in control problems with
applications to evolution systems* (`arXiv:2409.09805v1`), under standard Lean axioms:

1. **Dirichlet Laplacian contraction semigroup and compactness on bounded open $\Omega$**:
   contraction bound `C_A = 1` (`norm_dirichletSemigroupL2_realOperator_le_one`), compactness of
   the weak Dirichlet resolvent (`isCompactOperator_dirichletResolventL2`), and compactness of the
   Dirichlet heat semigroup (`isCompactSemigroup_dirichletSemigroupL2`) on $L^2(\Omega)$ for any
   bounded open set $\Omega \subset E$ without boundary regularity assumptions, together with exact
   spectral decay `‖S(t)‖ = exp(-t (π / (b - a))²)` on bounded open intervals `(a, b) ⊂ ℝ¹`
   (`norm_dirichletSemigroupL2_intervalDomain`).
2. **Binary Nemytskii superposition operators on $L^2(\Omega)$**: `HasPointwiseLinearGrowth`,
   `memLp_superpositionL2`, `superpositionL2`, a.e. evaluation (`coeFn_superpositionL2`), exact
   Minkowski $L^2$-Lipschitz and $L^2$-linear-growth bounds (`norm_superpositionL2_sub_le`,
   `norm_superpositionL2_le` with constant term $c \, m(\Omega)^{1/2}$), and Krasnoselskii
   continuity (`continuous_uncurry_superpositionL2`) on $L^2(\Omega) \times L^2(\Omega)$.

## Main declarations

* `Papers.arxiv_2409_09805.norm_dirichletSemigroupL2_realOperator_le_one`,
  `Papers.arxiv_2409_09805.isCompactOperator_dirichletResolventL2`,
  `Papers.arxiv_2409_09805.isCompactSemigroup_dirichletSemigroupL2`,
  `Papers.arxiv_2409_09805.norm_dirichletSemigroupL2_intervalDomain`
* `Papers.arxiv_2409_09805.HasPointwiseLinearGrowth`,
  `Papers.arxiv_2409_09805.memLp_superpositionL2`,
  `Papers.arxiv_2409_09805.superpositionL2`,
  `Papers.arxiv_2409_09805.coeFn_superpositionL2`,
  `Papers.arxiv_2409_09805.norm_superpositionL2_sub_le`,
  `Papers.arxiv_2409_09805.norm_superpositionL2_le`,
  `Papers.arxiv_2409_09805.continuous_uncurry_superpositionL2`

## Source correspondence

From `main.tex` (`arXiv:2409.09805v1`, Section 5, lines 1202--1251):

* Dirichlet Laplacian generator $A = \Delta$ with $D(A) = \{u \in H_0^1(\Omega) : \Delta u \in
  L^2(\Omega)\}$ and compact contraction semigroup $S(t)$ with $C_A = 1$ (lines 1230--1238):
  `TauCeti.PDE.dirichletLaplacianL2`, `TauCeti.PDE.dirichletSemigroupL2`,
  `norm_dirichletSemigroupL2_realOperator_le_one`, `isCompactSemigroup_dirichletSemigroupL2`.
* Superposition operators $F, G \colon L^2(\Omega)^2 \to L^2(\Omega)$ and operator bounds under
  $(\mathrm{c}_1)$, $(\mathrm{c}_2)$, $(\mathrm{c}_3)$ with $a_{13} = c_f m(\Omega)^{1/2}$ and
  $a_{23} = c_g m(\Omega)^{1/2}$ (lines 1202--1251):
  `HasPointwiseLinearGrowth`, `superpositionL2`, `norm_superpositionL2_sub_le`,
  `norm_superpositionL2_le`, `continuous_uncurry_superpositionL2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09805

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### 1. Compactness and contraction bound of `dirichletSemigroupL2` on bounded open sets -/

section DirichletSemigroupCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Operator-norm contraction bound `‖S(t)‖ ≤ 1` for the Dirichlet Laplacian semigroup on
`L²(Ω)`. -/
theorem norm_dirichletSemigroupL2_realOperator_le_one (Ω : Opens E) (t : ℝ) :
    ‖(TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t‖ ≤ 1 :=
  norm_realOperator_contraction_le_one (TauCeti.PDE.dirichletSemigroupL2 Ω) t

/-- On any bounded open set `Ω ⊆ E`, the `L²(Ω)` Dirichlet resolvent `R₂(λ)` is a compact operator
via the Rellich–Kondrachov compactness of `W^{1,2}_0(Ω) ↪ L²(Ω)`. -/
theorem isCompactOperator_dirichletResolventL2 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {lam : ℝ} (hlam : 0 < lam) :
    IsCompactOperator (TauCeti.PDE.dirichletResolventL2 Ω hlam) := by
  rw [TauCeti.PDE.dirichletResolventL2_def]
  exact (TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := 2)
    ENNReal.ofNat_ne_top hΩ).comp_clm (TauCeti.PDE.dirichletResolventW1p0 Ω hlam)

private lemma hasSum_real_exp_local (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma dirichletResolventL2_eigenvec (Ω : Opens E) {lam : ℝ} (hlam : 0 < lam)
    {w : TauCeti.W1p0 volume Ω 2} {e : Lp ℝ 2 (volume.restrict (Ω : Set E))} {κ : ℝ}
    (hκ : 0 ≤ κ) (hw_val : TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) = e)
    (hw_eig : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ * ⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) :
    TauCeti.PDE.dirichletResolventL2 Ω hlam e = (lam + κ)⁻¹ • e := by
  let _ : NormedAddCommGroup (TauCeti.W1p0 volume Ω 2) := TauCeti.W1p0.instNormedAddCommGroup
  let _ : InnerProductSpace ℝ (TauCeti.W1p0 volume Ω 2) := TauCeti.W1p0.instInnerProductSpace
  have hpos : 0 < lam + κ := by linarith
  have hW : (lam + κ)⁻¹ • w = TauCeti.PDE.dirichletResolventW1p0 Ω hlam e := by
    refine TauCeti.PDE.eq_dirichletResolventW1p0 Ω hlam fun v ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, TauCeti.PDE.dirichletForm_apply, hw_eig v, hw_val]
    have hmul : (lam + κ)⁻¹ * (κ * ⟪e, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ +
        lam * ⟪e, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) =
        ((lam + κ)⁻¹ * (lam + κ)) * ⟪e, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
      ring
    rw [hmul, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [TauCeti.PDE.dirichletResolventL2_apply, ← hW, ← TauCeti.W1p0.valueL_apply, map_smul,
    TauCeti.W1p0.valueL_apply, hw_val]

private lemma dirichletSemigroupL2_eigenvec (Ω : Opens E) (t : ℝ≥0)
    {w : TauCeti.W1p0 volume Ω 2} {e : Lp ℝ 2 (volume.restrict (Ω : Set E))} {κ : ℝ}
    (hκ : 0 ≤ κ) (hw_val : TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) = e)
    (hw_eig : ∀ v : TauCeti.W1p0 volume Ω 2,
      ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ * ⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) :
    TauCeti.PDE.dirichletSemigroupL2 Ω t e = Real.exp (-(t : ℝ) * κ) • e := by
  have hyos : ∀ {lam : ℝ} (hlam : 0 < lam),
      NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation
        (TauCeti.PDE.dirichletLaplacianL2 Ω) lam) e =
        Real.exp (-(t : ℝ) * lam * κ / (lam + κ)) • e := fun {lam} hlam ↦ by
    have hpos : 0 < lam + κ := by linarith
    set α : ℝ := lam * (lam + κ)⁻¹
    have hpow : ∀ n : ℕ, ((lam • LinearPMap.resolvent
        (TauCeti.PDE.dirichletLaplacianL2 Ω) lam) ^ n) e = α ^ n • e := fun n ↦ by
      induction n with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, smul_apply,
          TauCeti.PDE.resolvent_eq_dirichletResolventL2 Ω hlam, map_smul,
          dirichletResolventL2_eigenvec Ω hlam hκ hw_val hw_eig, smul_smul, smul_smul, pow_succ']
        congr 1; dsimp only [α]; ring
    have hsum1 := (TauCeti.PDE.hasSum_exp_yosida
      (TauCeti.PDE.dirichletLaplacianL2 Ω) lam t e).congr_fun fun n ↦ by
        rw [hpow n, smul_smul]
    have hsum2 := ((hasSum_real_exp_local ((t : ℝ) * lam * α)).mul_left
      (Real.exp (-((t : ℝ) * lam)))).smul_const e
    have hsum_eq : (Real.exp (-((t : ℝ) * lam)) * Real.exp ((t : ℝ) * lam * α)) • e =
        Real.exp (-(t : ℝ) * lam * κ / (lam + κ)) • e := by
      congr 1; rw [← Real.exp_add]; congr 1; dsimp only [α]; field_simp [hpos.ne']; ring
    rw [hsum_eq] at hsum2
    exact hsum1.unique (hsum2.congr_fun fun n ↦ by congr 1; rw [mul_pow]; ring)
  have hlim_exp : Tendsto (fun lam : ℝ ↦ Real.exp (-(t : ℝ) * lam * κ / (lam + κ)) • e)
      atTop (𝓝 (Real.exp (-(t : ℝ) * κ) • e)) := by
    refine ((Real.continuous_exp.tendsto _).comp ?_).smul_const e
    have hdiv : Tendsto (fun lam : ℝ ↦ (-(t : ℝ) * κ) / (1 + κ / lam)) atTop
        (𝓝 ((-(t : ℝ) * κ) / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    rw [add_zero, div_one] at hdiv
    refine hdiv.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ ?_)
    have hpos : 0 < lam + κ := by linarith
    field_simp [hlam.ne', hpos.ne']
  exact tendsto_nhds_unique
    (TauCeti.PDE.tendsto_exp_yosidaApproximation_dirichletSemigroupL2 Ω t e)
    (hlim_exp.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ (hyos hlam).symm))

private def boundedDiagCLM {ι : Type*} (m : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i, |m i| ≤ B) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun i ↦ m i * c i, (B • c).prop.mono' fun i ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg hB]
        exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)⟩
      map_add' := fun c d ↦ lp.ext (funext fun i ↦ mul_add (m i) (c i) (d i))
      map_smul' := fun r c ↦ lp.ext (funext fun i ↦ mul_left_comm (m i) r (c i)) }
    B fun c ↦ by
      calc ‖(⟨fun i ↦ m i * c i, _⟩ : lp (fun _ : ι ↦ ℝ) 2)‖
          ≤ ‖B • c‖ := lp.norm_mono two_ne_zero fun i ↦ by
            simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
              abs_of_nonneg hB]
            exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)
        _ = B * ‖c‖ := by rw [norm_smul, Real.norm_of_nonneg hB]

/-- On any bounded open set `Ω ⊆ E`, the Dirichlet Laplacian contraction semigroup on `L²(Ω)` is a
compact `C₀`-semigroup (`S(t)` is compact for every `t > 0`). -/
theorem isCompactSemigroup_dirichletSemigroupL2 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E)) :
    IsCompactSemigroup (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup := by
  let _ : NormedAddCommGroup (TauCeti.W1p0 volume Ω 2) := TauCeti.W1p0.instNormedAddCommGroup
  let _ : InnerProductSpace ℝ (TauCeti.W1p0 volume Ω 2) := TauCeti.W1p0.instInnerProductSpace
  rw [isCompactSemigroup_iff]
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  set H := Lp ℝ 2 (volume.restrict (Ω : Set E))
  set R₁ : H →L[ℝ] H := TauCeti.PDE.dirichletResolventL2 Ω one_pos
  have hR₁_comp : IsCompactOperator R₁ := isCompactOperator_dirichletResolventL2 hΩ one_pos
  have hR₁_symm : (R₁ : H →ₗ[ℝ] H).IsSymmetric := fun u v ↦
    TauCeti.PDE.dirichletResolventL2_symm Ω one_pos u v
  have hR₁_ker : LinearMap.ker (R₁ : H →ₗ[ℝ] H) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (TauCeti.PDE.dirichletResolventL2_injective Ω one_pos)
  obtain ⟨s, b, ν, hb_coe, hν_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hR₁_comp hR₁_symm hR₁_ker
  have hR₁_b : ∀ i : s, R₁ (b i) = ν i • b i := fun i ↦ by
    have h := Module.End.mem_eigenspace_iff.mp (hev i).1
    rwa [← hb_coe] at h
  have hν_pos : ∀ i : s, 0 < ν i := fun i ↦ by
    let u := TauCeti.PDE.dirichletResolventW1p0 Ω one_pos (b i)
    have hform := TauCeti.PDE.dirichletForm_dirichletResolventW1p0 Ω one_pos (b i) u
    rw [TauCeti.PDE.dirichletForm_apply, one_mul, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ← TauCeti.PDE.dirichletResolventL2_apply, hR₁_b i,
      real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one] at hform
    have hnn : 0 ≤ ν i := by
      nlinarith [sq_nonneg ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖,
        sq_nonneg ‖R₁ (b i)‖]
    exact lt_of_le_of_ne hnn (hν_ne i).symm
  have hν_le_one : ∀ i : s, ν i ≤ 1 := fun i ↦ by
    have h := TauCeti.PDE.norm_dirichletResolventL2_le Ω one_pos (b i)
    rw [inv_one, one_mul, hR₁_b i, norm_smul, Real.norm_of_nonneg (hν_pos i).le,
      b.orthonormal.1 i, mul_one] at h
    exact h
  let κ : s → ℝ := fun i ↦ (ν i)⁻¹ - 1
  have hκ_nn : ∀ i : s, 0 ≤ κ i := fun i ↦
    sub_nonneg.mpr (one_le_inv₀ (hν_pos i) |>.mpr (hν_le_one i))
  have hSt_b : ∀ i : s,
      TauCeti.PDE.dirichletSemigroupL2 Ω t (b i) = Real.exp (-(t : ℝ) * κ i) • b i := fun i ↦ by
    let u₀ := TauCeti.PDE.dirichletResolventW1p0 Ω one_pos (b i)
    let w : TauCeti.W1p0 volume Ω 2 := (ν i)⁻¹ • u₀
    have hw_val : TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) = b i := by
      rw [← TauCeti.W1p0.valueL_apply, map_smul, TauCeti.W1p0.valueL_apply,
        ← TauCeti.PDE.dirichletResolventL2_apply, hR₁_b i, smul_smul,
        inv_mul_cancel₀ (hν_ne i), one_smul]
    have hw_eig : ∀ v : TauCeti.W1p0 volume Ω 2,
        ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          κ i * ⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := fun v ↦ by
      have hgrad : TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) =
          (ν i)⁻¹ • TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω 2) := by
        rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_smul, map_smul,
          TauCeti.W1p.gradientL_apply]
      have hform := TauCeti.PDE.dirichletForm_dirichletResolventW1p0 Ω one_pos (b i) v
      rw [TauCeti.PDE.dirichletForm_apply, one_mul, ← TauCeti.PDE.dirichletResolventL2_apply,
        hR₁_b i, real_inner_smul_left] at hform
      rw [hgrad, real_inner_smul_left, hw_val]
      dsimp only [κ]
      have hsub : ⟪TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          (1 - ν i) * ⟪b i, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by linarith
      rw [hsub, ← mul_assoc]
      congr 1
      field_simp [(hν_ne i)]
    exact dirichletSemigroupL2_eigenvec Ω t (hκ_nn i) hw_val hw_eig
  let m : s → ℝ := fun i ↦ (1 + κ i) * Real.exp (-(t : ℝ) * κ i)
  let B : ℝ := 1 + (t : ℝ)⁻¹
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hm_bound : ∀ i : s, |m i| ≤ B := fun i ↦ by
    have hκi := hκ_nn i
    have hexp_pos : 0 < Real.exp (-(t : ℝ) * κ i) := Real.exp_pos _
    have hm_nn : 0 ≤ m i := mul_nonneg (by linarith) hexp_pos.le
    rw [abs_of_nonneg hm_nn]
    have hexp_le1 : Real.exp (-(t : ℝ) * κ i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hlin_exp : ((t : ℝ) * κ i) * Real.exp (-(t : ℝ) * κ i) ≤ 1 := by
      have h1 : (t : ℝ) * κ i ≤ Real.exp ((t : ℝ) * κ i) := by
        linarith [Real.add_one_le_exp ((t : ℝ) * κ i)]
      calc ((t : ℝ) * κ i) * Real.exp (-(t : ℝ) * κ i)
          ≤ Real.exp ((t : ℝ) * κ i) * Real.exp (-(t : ℝ) * κ i) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hκ_exp : κ i * Real.exp (-(t : ℝ) * κ i) ≤ (t : ℝ)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hlin_exp (inv_nonneg.mpr ht_pos.le)
      rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul, mul_one] at hmul
    dsimp [m, B]
    linarith
  let M_t : H →L[ℝ] H :=
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((boundedDiagCLM m hB_nn hm_bound).comp
        b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  have hMt_b : ∀ i : s, M_t (b i) = m i • b i := fun i ↦ by
    apply b.repr.injective
    have hrepr : b.repr (M_t (b i)) = boundedDiagCLM m hB_nn hm_bound (b.repr (b i)) :=
      b.repr.apply_symm_apply _
    rw [hrepr]
    ext j
    simp only [boundedDiagCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; rfl
    · rw [b.repr_apply_apply, b.orthonormal.2 hji, mul_zero, mul_zero]
  have hcomp_eq : R₁.comp M_t =
      (TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup t := by
    ext f : 1
    have h1 := ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul (R₁.comp M_t) b
      (fun i ↦ Real.exp (-(t : ℝ) * κ i)) (fun i ↦ by
        rw [ContinuousLinearMap.comp_apply, hMt_b i, map_smul, hR₁_b i, smul_smul]
        congr 1; dsimp [m, κ]; field_simp [hν_ne i]; ring) f
    have h2 := ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul
      ((TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup t) b
      (fun i ↦ Real.exp (-(t : ℝ) * κ i)) (fun i ↦ hSt_b i) f
    exact h1.unique h2
  change IsCompactOperator ((TauCeti.PDE.dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup t)
  rw [← hcomp_eq]
  exact hR₁_comp.comp_clm M_t

/-- Exact operator norm `‖S(t)‖ = exp(-t * (π / (b - a))²)` of `dirichletSemigroupL2` on a bounded
open interval `(a, b) ⊂ ℝ¹` (`a < b`) for `t ≥ 0`. -/
theorem norm_dirichletSemigroupL2_intervalDomain {a b t : ℝ} (hab : a < b) (ht : 0 ≤ t) :
    ‖(TauCeti.PDE.dirichletSemigroupL2 (TauCeti.PDE.intervalDomain a b)
        ).toStronglyContinuousSemigroup.realOperator t‖ =
      Real.exp (-t * (π / (b - a)) ^ 2) := by
  let Ω := TauCeti.PDE.intervalDomain a b
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    TauCeti.PDE.isBounded_intervalDomain
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    TauCeti.PDE.nonempty_intervalDomain_iff.mpr hab
  have hsymm : ∀ u v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u : TauCeti.W1p volume Ω 2)
        (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (v : TauCeti.W1p volume Ω 2)
        (u : TauCeti.W1p volume Ω 2) :=
    fun u v ↦ TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
      (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  refine (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (n := 0) hbdd).elim
    fun hcoeff hcoercive ↦ ?_
  have hfirst : TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive = (π / (b - a)) ^ 2 :=
    TauCeti.PDE.firstDirichletEigenvalue_laplacian_intervalDomain hab hcoeff hcoercive
  obtain ⟨basis, κ, u, hmono, hκ0, -, hu_val, hu_eig, hdecay⟩ :=
    TauCeti.PDE.exists_dirichletEigenbasis_modalParabolicSemigroup_decay
      hcoeff hcoercive hbdd hsymm hne
  have hu_grad : ∀ (k : ℕ) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (u k : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ k * ⟪TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := fun k v ↦ by
    rw [← TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
    exact hu_eig k v
  have heq := TauCeti.PDE.dirichletSemigroupL2_eq_modalParabolicSemigroup Ω hmono hu_val hu_grad
    t.toNNReal
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change ‖(TauCeti.PDE.dirichletSemigroupL2 Ω).toFun t.toNNReal‖ = _
  rw [heq, Real.coe_toNNReal t ht, (hdecay t ht).1, hfirst]

end DirichletSemigroupCompactness

/-! ### 2. Binary Nemytskii superposition operators on $L^2(\Omega)$ -/

section SuperpositionOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise affine linear growth of a binary nonlinearity `f : ℝ → ℝ → ℝ` on `ℝ × ℝ`. -/
def HasPointwiseLinearGrowth (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a₁ a₂ c : ℝ, ∀ p q : ℝ, |f p q| ≤ a₁ * |p| + a₂ * |q| + c

/-- Equational unfolding of `HasPointwiseLinearGrowth`. -/
theorem hasPointwiseLinearGrowth_def (f : ℝ → ℝ → ℝ) :
    HasPointwiseLinearGrowth f =
      (∃ a₁ a₂ c : ℝ, ∀ p q : ℝ, |f p q| ≤ a₁ * |p| + a₂ * |q| + c) := by rfl

/-- Logical unfolding of `HasPointwiseLinearGrowth`. -/
@[simp, grind =]
theorem hasPointwiseLinearGrowth_iff {f : ℝ → ℝ → ℝ} :
    HasPointwiseLinearGrowth f ↔
      ∃ a₁ a₂ c : ℝ, ∀ p q : ℝ, |f p q| ≤ a₁ * |p| + a₂ * |q| + c := by rfl

/-- Explicit pointwise linear growth implies `HasPointwiseLinearGrowth`. -/
theorem hasPointwiseLinearGrowth_of_linearGrowth {f : ℝ → ℝ → ℝ} {a₁ a₂ c : ℝ}
    (hf : ∀ p q : ℝ, |f p q| ≤ a₁ * |p| + a₂ * |q| + c) :
    HasPointwiseLinearGrowth f :=
  ⟨a₁, a₂, c, hf⟩

/-- Global pointwise Lipschitz continuity implies `HasPointwiseLinearGrowth` with constant term
`|f 0 0|`. -/
theorem hasPointwiseLinearGrowth_of_lipschitz {f : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ}
    (hf : ∀ p p' q q' : ℝ, |f p q - f p' q'| ≤ a₁ * |p - p'| + a₂ * |q - q'|) :
    HasPointwiseLinearGrowth f := by
  refine ⟨a₁, a₂, |f 0 0|, fun p q ↦ ?_⟩
  have h0 : |f p q - f 0 0| ≤ a₁ * |p| + a₂ * |q| := by
    simpa only [sub_zero] using hf p 0 q 0
  have htri : |f p q| ≤ |f p q - f 0 0| + |f 0 0| := by
    calc |f p q| = |(f p q - f 0 0) + f 0 0| := by ring_nf
      _ ≤ |f p q - f 0 0| + |f 0 0| := abs_add_le _ _
  linarith

/-- Joint continuity on `ℝ × ℝ` of a globally Lipschitz binary scalar function `f : ℝ → ℝ → ℝ`. -/
theorem continuous_uncurry_real_of_lipschitz {f : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hf : ∀ p p' q q' : ℝ, |f p q - f p' q'| ≤ a₁ * |p - p'| + a₂ * |q - q'|) :
    Continuous (Function.uncurry f) :=
  continuous_uncurry_of_lipschitz ha₁ ha₂ fun p p' q q' ↦ by
    simpa only [Real.norm_eq_abs] using hf p p' q q'

/-- On a bounded open set `Ω ⊆ E`, pointwise composition `x ↦ f(u(x), v(x))` of `u, v ∈ L²(Ω)`
with a continuous linear-growth nonlinearity `f : ℝ → ℝ → ℝ` belongs to `MemLp 2`. -/
theorem memLp_superpositionL2 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hf_growth : HasPointwiseLinearGrowth f)
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    MemLp (fun x ↦ f (u x) (v x)) 2 (volume.restrict (Ω : Set E)) := by
  let μ := volume.restrict (Ω : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨a₁, a₂, c, hfg⟩ := hf_growth
  let A₁ := max a₁ 0
  let A₂ := max a₂ 0
  let C := max c 0
  have hmeas : AEStronglyMeasurable (fun x ↦ f (u x) (v x)) μ :=
    hf_cont.comp_aestronglyMeasurable₂ (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)
  have hdom : MemLp (fun x ↦ A₁ * ‖u x‖ + A₂ * ‖v x‖ + C) 2 μ :=
    (((Lp.memLp u).norm.const_mul A₁).add ((Lp.memLp v).norm.const_mul A₂)).add (memLp_const C)
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : a₁ * |u x| ≤ A₁ * |u x| := mul_le_mul_of_nonneg_right (le_max_left a₁ 0) (abs_nonneg _)
  have h2 : a₂ * |v x| ≤ A₂ * |v x| := mul_le_mul_of_nonneg_right (le_max_left a₂ 0) (abs_nonneg _)
  have h3 : c ≤ C := le_max_left c 0
  linarith [hfg (u x) (v x)]

/-- Binary Nemytskii superposition operator `(u, v) ↦ (x ↦ f(u(x), v(x)))` on `L²(Ω)` for a
continuous nonlinearity `f : ℝ → ℝ → ℝ` of linear growth on a bounded open set `Ω ⊆ E`. -/
noncomputable def superpositionL2 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (f : ℝ → ℝ → ℝ) (hf_cont : Continuous (Function.uncurry f))
    (hf_growth : HasPointwiseLinearGrowth f)
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (memLp_superpositionL2 hΩ hf_cont hf_growth u v).toLp (fun x ↦ f (u x) (v x))

/-- Definitional expansion of `superpositionL2` via `MemLp.toLp`. -/
theorem superpositionL2_def {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (f : ℝ → ℝ → ℝ) (hf_cont : Continuous (Function.uncurry f))
    (hf_growth : HasPointwiseLinearGrowth f) :
    superpositionL2 hΩ f hf_cont hf_growth = fun u v ↦
      (memLp_superpositionL2 hΩ hf_cont hf_growth u v).toLp (fun x ↦ f (u x) (v x)) := by rfl

/-- Almost-everywhere evaluation of `superpositionL2` on `Ω`. -/
theorem coeFn_superpositionL2 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (f : ℝ → ℝ → ℝ) (hf_cont : Continuous (Function.uncurry f))
    (hf_growth : HasPointwiseLinearGrowth f)
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    (superpositionL2 hΩ f hf_cont hf_growth u v : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ f (u x) (v x) :=
  (memLp_superpositionL2 hΩ hf_cont hf_growth u v).coeFn_toLp

private lemma norm_lp_le_of_ae_le_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w z : Lp ℝ 2 μ} (hle : ∀ᵐ x ∂μ, ‖w x‖ ≤ ‖z x‖) : ‖w‖ ≤ ‖z‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top z)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable w) hle)

private lemma norm_const_one_L2 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E)) :
    have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
      isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    ‖(memLp_const (1 : ℝ)).toLp (fun _ : E ↦ (1 : ℝ)) (μ := volume.restrict (Ω : Set E))
      (p := 2)‖ ≤ (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2) := by
  intro _
  let μ := volume.restrict (Ω : Set E)
  rw [Lp.norm_def, eLpNorm_congr_ae (memLp_const (1 : ℝ)).coeFn_toLp,
    eLpNorm_const' (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
  simp only [eNorm_one, one_mul, ENNReal.toReal_ofNat, Measure.restrict_apply_univ,
    ← ENNReal.toReal_rpow]
  exact le_rfl

/-- Exact `L²(Ω)` Lipschitz estimate for `superpositionL2` under global pointwise Lipschitz
bounds via Minkowski's triangle inequality in `L²(Ω)`. -/
theorem norm_superpositionL2_sub_le {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hf_growth : HasPointwiseLinearGrowth f)
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hf_lip : ∀ p p' q q' : ℝ, |f p q - f p' q'| ≤ a₁ * |p - p'| + a₂ * |q - q'|)
    (u u' v v' : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ‖superpositionL2 hΩ f hf_cont hf_growth u v -
        superpositionL2 hΩ f hf_cont hf_growth u' v'‖ ≤
      a₁ * ‖u - u'‖ + a₂ * ‖v - v'‖ := by
  let μ := volume.restrict (Ω : Set E)
  let du : Lp ℝ 2 μ := (Lp.memLp (u - u')).norm.toLp (fun x ↦ ‖(u - u') x‖)
  let dv : Lp ℝ 2 μ := (Lp.memLp (v - v')).norm.toLp (fun x ↦ ‖(v - v') x‖)
  have hdu_norm : ‖du‖ = ‖u - u'‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.memLp (u - u')).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable (u - u')), ← Lp.norm_def]
  have hdv_norm : ‖dv‖ = ‖v - v'‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.memLp (v - v')).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable (v - v')), ← Lp.norm_def]
  let W : Lp ℝ 2 μ := a₁ • du + a₂ • dv
  have hae : ∀ᵐ x ∂μ,
      ‖(superpositionL2 hΩ f hf_cont hf_growth u v -
          superpositionL2 hΩ f hf_cont hf_growth u' v') x‖ ≤ ‖W x‖ := by
    filter_upwards [Lp.coeFn_sub (superpositionL2 hΩ f hf_cont hf_growth u v)
        (superpositionL2 hΩ f hf_cont hf_growth u' v'),
      coeFn_superpositionL2 hΩ f hf_cont hf_growth u v,
      coeFn_superpositionL2 hΩ f hf_cont hf_growth u' v',
      Lp.coeFn_add (a₁ • du) (a₂ • dv), Lp.coeFn_smul a₁ du, Lp.coeFn_smul a₂ dv,
      (Lp.memLp (u - u')).norm.coeFn_toLp, (Lp.memLp (v - v')).norm.coeFn_toLp,
      Lp.coeFn_sub u u', Lp.coeFn_sub v v'] with
      x hsub hfu hfu' hW hsm1 hsm2 hdu hdv hu_sub hv_sub
    rw [hsub, Pi.sub_apply, hfu, hfu', Real.norm_eq_abs, hW, Pi.add_apply, hsm1, hsm2,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hdu, hdv, hu_sub, hv_sub,
      Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hnn : 0 ≤ a₁ * |u x - u' x| + a₂ * |v x - v' x| := by positivity
    rw [abs_of_nonneg hnn]
    exact hf_lip (u x) (u' x) (v x) (v' x)
  calc ‖superpositionL2 hΩ f hf_cont hf_growth u v -
          superpositionL2 hΩ f hf_cont hf_growth u' v'‖
      ≤ ‖W‖ := norm_lp_le_of_ae_le_norm hae
    _ ≤ ‖a₁ • du‖ + ‖a₂ • dv‖ := norm_add_le _ _
    _ = a₁ * ‖u - u'‖ + a₂ * ‖v - v'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂,
          hdu_norm, hdv_norm]

/-- Exact `L²(Ω)` linear growth estimate for `superpositionL2` under pointwise linear growth with
constant term `c * m(Ω)^{1/2}`. -/
theorem norm_superpositionL2_le {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hf_growth : HasPointwiseLinearGrowth f)
    {a₁ a₂ c : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hc : 0 ≤ c)
    (hf_bound : ∀ p q : ℝ, |f p q| ≤ a₁ * |p| + a₂ * |q| + c)
    (u v : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ‖superpositionL2 hΩ f hf_cont hf_growth u v‖ ≤
      a₁ * ‖u‖ + a₂ * ‖v‖ + c * (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2) := by
  let μ := volume.restrict (Ω : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let u_abs : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp (fun x ↦ ‖u x‖)
  let v_abs : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp (fun x ↦ ‖v x‖)
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ : E ↦ (1 : ℝ))
  have hu_norm : ‖u_abs‖ = ‖u‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.memLp u).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable u), ← Lp.norm_def]
  have hv_norm : ‖v_abs‖ = ‖v‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.memLp v).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable v), ← Lp.norm_def]
  let W : Lp ℝ 2 μ := a₁ • u_abs + a₂ • v_abs + c • oneLp
  have hae : ∀ᵐ x ∂μ, ‖superpositionL2 hΩ f hf_cont hf_growth u v x‖ ≤ ‖W x‖ := by
    filter_upwards [coeFn_superpositionL2 hΩ f hf_cont hf_growth u v,
      Lp.coeFn_add (a₁ • u_abs + a₂ • v_abs) (c • oneLp),
      Lp.coeFn_add (a₁ • u_abs) (a₂ • v_abs),
      Lp.coeFn_smul a₁ u_abs, Lp.coeFn_smul a₂ v_abs, Lp.coeFn_smul c oneLp,
      (Lp.memLp u).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp,
      (memLp_const (1 : ℝ)).coeFn_toLp (μ := μ) (p := 2)] with
      x hfu hW1 hW2 hsm1 hsm2 hsm3 hu hv hone
    rw [hfu, Real.norm_eq_abs, hW1, Pi.add_apply, hW2, Pi.add_apply, hsm1, hsm2, hsm3,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hu, hv, hone, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hnn : 0 ≤ a₁ * |u x| + a₂ * |v x| + c := by positivity
    rw [abs_of_nonneg hnn]
    exact hf_bound (u x) (v x)
  calc ‖superpositionL2 hΩ f hf_cont hf_growth u v‖
      ≤ ‖W‖ := norm_lp_le_of_ae_le_norm hae
    _ ≤ ‖a₁ • u_abs + a₂ • v_abs‖ + ‖c • oneLp‖ := norm_add_le _ _
    _ ≤ ‖a₁ • u_abs‖ + ‖a₂ • v_abs‖ + ‖c • oneLp‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = a₁ * ‖u‖ + a₂ * ‖v‖ + c * ‖oneLp‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂,
          Real.norm_of_nonneg hc, hu_norm, hv_norm]
    _ ≤ a₁ * ‖u‖ + a₂ * ‖v‖ + c * (volume (Ω : Set E)).toReal ^ ((1 : ℝ) / 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_const_one_L2 hΩ) hc)

private lemma exists_strictMono_fast_subseq {Y : Type*} [PseudoMetricSpace Y]
    {z : ℕ → Y} {z₀ : Y} (hz : Tendsto z atTop (𝓝 z₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, dist (z (φ k)) z₀ ≤ (1 / 2 : ℝ) ^ k := by
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, dist (z n) z₀ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨N, fun n hn ↦ (hN n hn).le⟩
  choose N hN using hN
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun j prev ↦ max (prev + 1) (N (j + 1))) k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (le_max_left (φ k + 1) (N (k + 1)))
  refine ⟨φ, hφ_mono, fun k ↦ ?_⟩
  cases k with
  | zero => exact hN 0 (N 0) le_rfl
  | succ j => exact hN (j + 1) (φ (j + 1)) (le_max_right (φ j + 1) (N (j + 1)))

private lemma lp_le_tsum_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → Lp ℝ 2 μ} (hg_nn : ∀ k, 0 ≤ g k) (hsum : Summable g) (k₀ : ℕ) :
    g k₀ ≤ ∑' k, g k := by
  have hlim : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, g j) - g k₀) atTop
      (𝓝 ((∑' k, g k) - g k₀)) := hsum.hasSum.tendsto_sum_nat.sub tendsto_const_nhds
  have hmem : (∑' k, g k) - g k₀ ∈ {w : Lp ℝ 2 μ | 0 ≤ w} := by
    refine TauCeti.PDE.isClosed_nonneg_Lp.mem_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop k₀] with N hN
    have hk_mem : k₀ ∈ Finset.range N := Finset.mem_range.mpr hN
    change 0 ≤ (∑ j ∈ Finset.range N, g j) - g k₀
    rw [← Finset.sum_erase_add (Finset.range N) g hk_mem, add_sub_cancel_right]
    exact Finset.sum_nonneg fun j _ ↦ hg_nn j
  exact sub_nonneg.mp hmem

private lemma norm_lp_two_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℝ 2 μ) :
    ‖w‖ ≤ Real.sqrt (∫ x, (w x) ^ 2 ∂μ) := by
  have hsq : ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg w)]

/-- Krasnoselskii's theorem on `L²(Ω)`: for any continuous `f : ℝ → ℝ → ℝ` satisfying pointwise
linear growth on a bounded open set `Ω ⊆ E`, the binary superposition operator
`superpositionL2 : L²(Ω) × L²(Ω) → L²(Ω)` is continuous. -/
theorem continuous_uncurry_superpositionL2 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (f : ℝ → ℝ → ℝ) (hf_cont : Continuous (Function.uncurry f))
    (hf_growth : HasPointwiseLinearGrowth f) :
    Continuous (Function.uncurry (superpositionL2 hΩ f hf_cont hf_growth)) := by
  let μ := volume.restrict (Ω : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨a₁, a₂, c, hfg⟩ := id hf_growth
  let A₁ := max a₁ 0
  let A₂ := max a₂ 0
  let C := max c 0
  have hA₁ : 0 ≤ A₁ := le_max_right a₁ 0
  have hA₂ : 0 ≤ A₂ := le_max_right a₂ 0
  have hC : 0 ≤ C := le_max_right c 0
  have hfg' : ∀ p q : ℝ, |f p q| ≤ A₁ * |p| + A₂ * |q| + C := fun p q ↦ by
    have h1 : a₁ * |p| ≤ A₁ * |p| := mul_le_mul_of_nonneg_right (le_max_left a₁ 0) (abs_nonneg _)
    have h2 : a₂ * |q| ≤ A₂ * |q| := mul_le_mul_of_nonneg_right (le_max_left a₂ 0) (abs_nonneg _)
    linarith [hfg p q, le_max_left c 0]
  rw [continuous_iff_seqContinuous]
  intro pseq p₀ hp_lim
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hsub_lim : Tendsto (fun k ↦ pseq (ns k)) atTop (𝓝 p₀) := hp_lim.comp hns
  obtain ⟨φ₁, hφ₁_mono, hφ₁_dist⟩ := exists_strictMono_fast_subseq hsub_lim
  let u_sub : ℕ → Lp ℝ 2 μ := fun k ↦ (pseq (ns (φ₁ k))).1
  let v_sub : ℕ → Lp ℝ 2 μ := fun k ↦ (pseq (ns (φ₁ k))).2
  have hu_lim : Tendsto u_sub atTop (𝓝 p₀.1) :=
    continuous_fst.continuousAt.tendsto.comp (hsub_lim.comp hφ₁_mono.tendsto_atTop)
  have hv_lim : Tendsto v_sub atTop (𝓝 p₀.2) :=
    continuous_snd.continuousAt.tendsto.comp (hsub_lim.comp hφ₁_mono.tendsto_atTop)
  let g_term : ℕ → Lp ℝ 2 μ := fun k ↦
    (Lp.memLp (u_sub k - p₀.1)).norm.toLp (fun x ↦ ‖(u_sub k - p₀.1) x‖) +
      (Lp.memLp (v_sub k - p₀.2)).norm.toLp (fun x ↦ ‖(v_sub k - p₀.2) x‖)
  have hg_nn : ∀ k, 0 ≤ g_term k := fun k ↦ by
    let gu : Lp ℝ 2 μ := (Lp.memLp (u_sub k - p₀.1)).norm.toLp (fun x ↦ ‖(u_sub k - p₀.1) x‖)
    let gv : Lp ℝ 2 μ := (Lp.memLp (v_sub k - p₀.2)).norm.toLp (fun x ↦ ‖(v_sub k - p₀.2) x‖)
    have hgu : 0 ≤ gu := (Lp.coeFn_nonneg gu).mp
      ((Lp.memLp (u_sub k - p₀.1)).norm.coeFn_toLp.mono fun x hx ↦ by
        rw [Pi.zero_apply, hx]; exact norm_nonneg _)
    have hgv : 0 ≤ gv := (Lp.coeFn_nonneg gv).mp
      ((Lp.memLp (v_sub k - p₀.2)).norm.coeFn_toLp.mono fun x hx ↦ by
        rw [Pi.zero_apply, hx]; exact norm_nonneg _)
    exact add_nonneg hgu hgv
  have hg_sum : Summable g_term := by
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left 2) fun k ↦ ?_
    have hd := hφ₁_dist k
    rw [Prod.dist_eq, max_le_iff] at hd
    have hnu : ‖(Lp.memLp (u_sub k - p₀.1)).norm.toLp (fun x ↦ ‖(u_sub k - p₀.1) x‖)‖ ≤
        (1 / 2 : ℝ) ^ k := by
      rw [Lp.norm_def, eLpNorm_congr_ae (Lp.memLp (u_sub k - p₀.1)).norm.coeFn_toLp,
        eLpNorm_norm _ (Lp.aestronglyMeasurable (u_sub k - p₀.1)), ← Lp.norm_def, ← dist_eq_norm]
      exact hd.1
    have hnv : ‖(Lp.memLp (v_sub k - p₀.2)).norm.toLp (fun x ↦ ‖(v_sub k - p₀.2) x‖)‖ ≤
        (1 / 2 : ℝ) ^ k := by
      rw [Lp.norm_def, eLpNorm_congr_ae (Lp.memLp (v_sub k - p₀.2)).norm.coeFn_toLp,
        eLpNorm_norm _ (Lp.aestronglyMeasurable (v_sub k - p₀.2)), ← Lp.norm_def, ← dist_eq_norm]
      exact hd.2
    calc ‖g_term k‖
        ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := (norm_add_le _ _).trans (add_le_add hnu hnv)
      _ = 2 * (1 / 2 : ℝ) ^ k := by ring
  let S_env : Lp ℝ 2 μ := ∑' k, g_term k
  have hterm_le_S : ∀ k : ℕ, ∀ᵐ x ∂μ,
      |u_sub k x| ≤ |p₀.1 x| + S_env x ∧ |v_sub k x| ≤ |p₀.2 x| + S_env x := fun k ↦ by
    have hle_ae := (Lp.coeFn_le (g_term k) S_env).mpr (lp_le_tsum_of_nonneg hg_nn hg_sum k)
    filter_upwards [hle_ae,
      Lp.coeFn_add ((Lp.memLp (u_sub k - p₀.1)).norm.toLp (fun x ↦ ‖(u_sub k - p₀.1) x‖))
        ((Lp.memLp (v_sub k - p₀.2)).norm.toLp (fun x ↦ ‖(v_sub k - p₀.2) x‖)),
      (Lp.memLp (u_sub k - p₀.1)).norm.coeFn_toLp,
      (Lp.memLp (v_sub k - p₀.2)).norm.coeFn_toLp,
      Lp.coeFn_sub (u_sub k) p₀.1, Lp.coeFn_sub (v_sub k) p₀.2] with
      x hS hadd hu_n hv_n hu_s hv_s
    rw [hadd, Pi.add_apply, hu_n, hv_n, hu_s, hv_s, Pi.sub_apply, Pi.sub_apply,
      Real.norm_eq_abs, Real.norm_eq_abs] at hS
    have htri_u : |u_sub k x| ≤ |p₀.1 x| + |u_sub k x - p₀.1 x| := by
      calc |u_sub k x| = |p₀.1 x + (u_sub k x - p₀.1 x)| := by ring_nf
        _ ≤ |p₀.1 x| + |u_sub k x - p₀.1 x| := abs_add_le _ _
    have htri_v : |v_sub k x| ≤ |p₀.2 x| + |v_sub k x - p₀.2 x| := by
      calc |v_sub k x| = |p₀.2 x + (v_sub k x - p₀.2 x)| := by ring_nf
        _ ≤ |p₀.2 x| + |v_sub k x - p₀.2 x| := abs_add_le _ _
    exact ⟨by linarith [abs_nonneg (v_sub k x - p₀.2 x)],
      by linarith [abs_nonneg (u_sub k x - p₀.1 x)]⟩
  obtain ⟨φ₂, hφ₂_mono, hu_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃_mono, hv_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv_lim.comp hφ₂_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ (φ₃ j))
  refine ⟨ψ, ?_⟩
  let F₀ := superpositionL2 hΩ f hf_cont hf_growth p₀.1 p₀.2
  let F_seq : ℕ → Lp ℝ 2 μ := fun j ↦
    superpositionL2 hΩ f hf_cont hf_growth (pseq (ns (ψ j))).1 (pseq (ns (ψ j))).2
  let domFun : E → ℝ := fun x ↦
    A₁ * (|p₀.1 x| + |S_env x|) + A₂ * (|p₀.2 x| + |S_env x|) + C + |F₀ x|
  have hdom_mem : MemLp domFun 2 μ := by
    have h1 : MemLp (fun x ↦ |p₀.1 x| + |S_env x|) 2 μ := by
      simpa only [Pi.add_def, Real.norm_eq_abs] using
        (Lp.memLp p₀.1).norm.add (Lp.memLp S_env).norm
    have h2 : MemLp (fun x ↦ |p₀.2 x| + |S_env x|) 2 μ := by
      simpa only [Pi.add_def, Real.norm_eq_abs] using
        (Lp.memLp p₀.2).norm.add (Lp.memLp S_env).norm
    have h3 : MemLp (fun x ↦ |F₀ x|) 2 μ := by
      simpa only [Real.norm_eq_abs] using (Lp.memLp F₀).norm
    exact (((h1.const_mul A₁).add (h2.const_mul A₂)).add (memLp_const C)).add h3
  have hdom_int : Integrable (fun x ↦ (domFun x) ^ 2) μ := hdom_mem.integrable_sq
  have hae_all_env : ∀ᵐ x ∂μ, ∀ j : ℕ,
      |u_sub (φ₂ (φ₃ j)) x| ≤ |p₀.1 x| + S_env x ∧
      |v_sub (φ₂ (φ₃ j)) x| ≤ |p₀.2 x| + S_env x :=
    ae_all_iff.mpr fun j ↦ hterm_le_S (φ₂ (φ₃ j))
  have hae_F_seq : ∀ᵐ x ∂μ, ∀ j : ℕ,
      (F_seq j - F₀) x = f (u_sub (φ₂ (φ₃ j)) x) (v_sub (φ₂ (φ₃ j)) x) - f (p₀.1 x) (p₀.2 x) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (F_seq j) F₀,
      ae_all_iff.mpr fun j ↦ coeFn_superpositionL2 hΩ f hf_cont hf_growth
        (pseq (ns (ψ j))).1 (pseq (ns (ψ j))).2,
      coeFn_superpositionL2 hΩ f hf_cont hf_growth p₀.1 p₀.2] with x hsub hFj hF0 j
    rw [hsub j, Pi.sub_apply, hFj j, hF0]
  have hint_tendsto : Tendsto (fun j : ℕ ↦ ∫ x, ((F_seq j - F₀) x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hdom_lim :=
      tendsto_integral_of_dominated_convergence (fun x ↦ (domFun x) ^ 2)
        (fun j ↦ (Lp.memLp (F_seq j - F₀)).integrable_sq.aestronglyMeasurable)
        hdom_int
        (fun j ↦ by
          filter_upwards [hae_all_env, hae_F_seq,
            coeFn_superpositionL2 hΩ f hf_cont hf_growth p₀.1 p₀.2] with x henv hFeq hF0
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hFeq j]
          obtain ⟨heu, hev⟩ := henv j
          have hS_le : S_env x ≤ |S_env x| := le_abs_self _
          have hf_j : |f (u_sub (φ₂ (φ₃ j)) x) (v_sub (φ₂ (φ₃ j)) x)| ≤
              A₁ * (|p₀.1 x| + |S_env x|) + A₂ * (|p₀.2 x| + |S_env x|) + C := by
            have h0 := hfg' (u_sub (φ₂ (φ₃ j)) x) (v_sub (φ₂ (φ₃ j)) x)
            have h1 : A₁ * |u_sub (φ₂ (φ₃ j)) x| ≤ A₁ * (|p₀.1 x| + |S_env x|) :=
              mul_le_mul_of_nonneg_left (heu.trans (by linarith)) hA₁
            have h2 : A₂ * |v_sub (φ₂ (φ₃ j)) x| ≤ A₂ * (|p₀.2 x| + |S_env x|) :=
              mul_le_mul_of_nonneg_left (hev.trans (by linarith)) hA₂
            linarith
          have hdiff_abs : |f (u_sub (φ₂ (φ₃ j)) x) (v_sub (φ₂ (φ₃ j)) x) -
              f (p₀.1 x) (p₀.2 x)| ≤ domFun x := by
            have htri := abs_sub (f (u_sub (φ₂ (φ₃ j)) x) (v_sub (φ₂ (φ₃ j)) x))
              (f (p₀.1 x) (p₀.2 x))
            dsimp only [domFun]
            rw [hF0]
            linarith
          have hdom_nn : 0 ≤ domFun x := (abs_nonneg _).trans hdiff_abs
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg hdom_nn]))
        (by
          filter_upwards [hu_ae, hv_ae, hae_F_seq] with x hux hvx hFeq
          have hux' : Tendsto (fun j : ℕ ↦ u_sub (φ₂ (φ₃ j)) x) atTop (𝓝 (p₀.1 x)) :=
            hux.comp hφ₃_mono.tendsto_atTop
          have hpair : Tendsto (fun j : ℕ ↦ (u_sub (φ₂ (φ₃ j)) x, v_sub (φ₂ (φ₃ j)) x))
              atTop (𝓝 (p₀.1 x, p₀.2 x)) := hux'.prodMk_nhds hvx
          have hf_lim : Tendsto
              (fun j : ℕ ↦ f (u_sub (φ₂ (φ₃ j)) x) (v_sub (φ₂ (φ₃ j)) x) - f (p₀.1 x) (p₀.2 x))
              atTop (𝓝 0) := by
            simpa only [Function.comp_def, Function.uncurry_apply_pair, sub_self] using
              (hf_cont.continuousAt.tendsto.comp hpair).sub
                (tendsto_const_nhds (x := f (p₀.1 x) (p₀.2 x)))
          have hsq_lim : Tendsto (fun j : ℕ ↦
              (f (u_sub (φ₂ (φ₃ j)) x) (v_sub (φ₂ (φ₃ j)) x) - f (p₀.1 x) (p₀.2 x)) ^ 2)
              atTop (𝓝 0) := by
            simpa only [zero_pow two_ne_zero] using hf_lim.pow 2
          exact hsq_lim.congr fun j ↦ by rw [hFeq j])
    rwa [integral_const, smul_zero] at hdom_lim
  have hsqrt_lim : Tendsto (fun j : ℕ ↦ Real.sqrt (∫ x, ((F_seq j - F₀) x) ^ 2 ∂μ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hint_tendsto
  have hnorm_lim : Tendsto (fun j : ℕ ↦ ‖F_seq j - F₀‖) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ norm_lp_two_le_sqrt_integral_sq (F_seq j - F₀))
      hsqrt_lim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

end SuperpositionOperators

end Papers.arxiv_2409_09805

end

end
