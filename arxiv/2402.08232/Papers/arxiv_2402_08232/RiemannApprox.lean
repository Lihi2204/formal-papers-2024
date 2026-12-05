module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Integrating
   High-Dimensional Functions Deterministically", arXiv:2402.08232 (v1),
   https://arxiv.org/abs/2402.08232v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08232.Model
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Riemann Sum Approximation of High-Dimensional Hypergraph Integrals

This module formalizes the Lebesgue unit-cube integral of a separable hypergraph potential,
its equivalence with the product integral over `unitInterval`, the exact identification of the
left-endpoint cell-step integral with the discrete partition function `partitionFun`, the
multiplicative Riemann sum approximation bounds via gradient Lipschitz estimates, and the
deterministic grid-size selection achieving `1 / n` relative accuracy (`arXiv:2402.08232v1`,
Section 6).

## Main declarations

- `unitCube`, `unitCubeIntegral`, `unitCubeIntegral_eq_pi_unitInterval`: the unit hypercube
  `[0, 1]^V`, the Lebesgue integral of `hypergraphPotential H Φ` over `[0, 1]^V`, and its
  identification with the integral over `V → unitInterval` under the product volume measure.
- `cellGridPoint`, `abs_sub_cellGridPoint_le`, `integral_cellStep_eq_partitionFun_div`:
  left-endpoint cell-grid discretization on `V → unitInterval`, coordinatewise `1 / N`
  approximation bound, and equality of the cell-step integral with
  `partitionFun H Φ N (fun _ => none) / N ^ |V|`.
- `abs_edgePotential_sub_le`, `unitCubeIntegral_pos`, `riemannSum_approx_upper`,
  `riemannSum_approx_lower`: gradient Lipschitz bound on `unitBox e`, positivity of the
  unit-cube integral, and multiplicative `(1 ± √|V| * k / N) ^ |E|` bounds between the
  unit-cube integral and the normalized Riemann sum.
- `chosenGridSize`, `two_le_chosenGridSize`, `chosenGridSize_spec`,
  `riemannSum_chosenGridSize_bounds`: deterministic grid resolution
  `max 2 ⌈2 k |V|^{3/2} |E|⌉₊` and `1 ± 1 / |V|` relative error bounds for the normalized
  Riemann sum relative to `unitCubeIntegral H Φ`.

## Source correspondence

- Section 6 (`sections/integrals_arxiv.tex`): `unitCubeIntegral`, `cellGridPoint`,
  `integral_cellStep_eq_partitionFun_div`, `riemannSum_approx_upper`, `riemannSum_approx_lower`,
  `chosenGridSize`, `riemannSum_chosenGridSize_bounds`.

## Formalization Notes

In `sections/integrals_arxiv.tex` (Lemma 7), the lower inequality
`(1 - √n * k / N) ^ |E| ≤ (∫_{[0,1]^n} f) / (Z(G) / N^n)` omits the nonnegativity guard
`√n * k ≤ N` on each factor `1 - √n * k / N` before raising to `|E|`; `riemannSum_approx_lower`
includes `√|V| * k ≤ N` (`Counterexamples.riemannSum_approx_lower_counterexample`), which holds at
`chosenGridSize H k` (`chosenGridSize_spec`).
-/

@[expose] public section

open scoped Finset unitInterval
open Hypergraph MeasureTheory

namespace Papers.arxiv_2402_08232

section UnitCubeAndMeasure

/-- The unit hypercube `[0, 1]^V` inside `V → ℝ`. -/
def unitCube (V : Type*) : Set (V → ℝ) :=
  Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `unitCube`. -/
lemma unitCube_def (V : Type*) :
    unitCube V = Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1 := rfl

/-- Membership characterization for `unitCube V`. -/
@[simp, grind =]
theorem mem_unitCube_iff {V : Type*} {y : V → ℝ} :
    y ∈ unitCube V ↔ ∀ v : V, y v ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitCube_def, Set.mem_univ_pi]

/-- The unit hypercube `unitCube V` is measurable whenever `V` is countable. -/
@[measurability]
theorem measurableSet_unitCube (V : Type*) [Countable V] : MeasurableSet (unitCube V) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- Lebesgue integral of `hypergraphPotential H Φ` over the unit hypercube `[0, 1]^V`. -/
noncomputable def unitCubeIntegral {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) : ℝ :=
  ∫ y : V → ℝ, (unitCube V).indicator (hypergraphPotential H Φ) y

/-- Definitional unfolding of `unitCubeIntegral`. -/
lemma unitCubeIntegral_def {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) :
    unitCubeIntegral H Φ =
      ∫ y : V → ℝ, (unitCube V).indicator (hypergraphPotential H Φ) y := rfl

private def toRealPi (V : Type*) (x : V → unitInterval) : V → ℝ :=
  fun v => (x v : ℝ)

private def equivUnitCube (V : Type*) :
    (V → unitInterval) ≃ { y : V → ℝ // y ∈ unitCube V } where
  toFun x := ⟨toRealPi V x, mem_unitCube_iff.mpr fun v => (x v).2⟩
  invFun y v := ⟨y.1 v, (mem_unitCube_iff.mp y.2) v⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private def unitIntervalPiEquivUnitCube (V : Type*) :
    (V → unitInterval) ≃ᵐ { y : V → ℝ // y ∈ unitCube V } where
  toEquiv := equivUnitCube V
  measurable_toFun := Measurable.subtype_mk
    (Measurable.of_eval fun v => measurable_subtype_coe.comp (measurable_pi_apply v))
  measurable_invFun := Measurable.of_eval fun v => by
    dsimp [equivUnitCube]
    exact Measurable.subtype_mk ((measurable_pi_apply v).comp measurable_subtype_coe)

private lemma measurableEmbedding_toRealPi (V : Type*) [Countable V] :
    MeasurableEmbedding (toRealPi V) := by
  have hcomp : toRealPi V = Subtype.val ∘ (unitIntervalPiEquivUnitCube V) := by
    ext x; dsimp [toRealPi, unitIntervalPiEquivUnitCube, equivUnitCube]; rfl
  rw [hcomp]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_unitCube V)).comp
    (unitIntervalPiEquivUnitCube V).measurableEmbedding

private lemma map_toRealPi_eq_restrict_unitCube (V : Type*) [Fintype V] :
    Measure.map (toRealPi V) (Measure.pi fun _ : V => (volume : Measure unitInterval)) =
      (volume : Measure (V → ℝ)).restrict (unitCube V) := by
  let μIcc : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hmap : Measure.map (toRealPi V) (Measure.pi fun _ : V => (volume : Measure unitInterval)) =
      Measure.pi fun _ : V => μIcc := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hpre : toRealPi V ⁻¹' Set.univ.pi s =
        Set.univ.pi fun v : V => ((↑) : unitInterval → ℝ) ⁻¹' s v := by
      ext x; simp [toRealPi]
    rw [Measure.map_apply (measurableEmbedding_toRealPi V).measurable
      (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Measure.map_apply measurable_subtype_coe (hs v),
      _root_.unitInterval.measurePreserving_coe.map_eq]
  have hres : (volume : Measure (V → ℝ)).restrict (unitCube V) =
      Measure.pi fun _ : V => μIcc := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hinter : Set.univ.pi s ∩ unitCube V =
        Set.univ.pi fun v : V => s v ∩ Set.Icc (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_univ_pi, mem_unitCube_iff]
      exact forall_and.symm
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, volume_pi_pi]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Measure.restrict_apply (hs v)]
  exact hmap.trans hres.symm

/-- Equality between `unitCubeIntegral H Φ` and the Bochner integral of `hypergraphPotential H Φ`
over `V → unitInterval` equipped with the product volume measure. -/
theorem unitCubeIntegral_eq_pi_unitInterval {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) :
    unitCubeIntegral H Φ =
      ∫ x : V → unitInterval, hypergraphPotential H Φ (fun v => (x v : ℝ))
        ∂(Measure.pi fun _ : V => (volume : Measure unitInterval)) := by
  rw [unitCubeIntegral_def, integral_indicator (measurableSet_unitCube V),
    ← map_toRealPi_eq_restrict_unitCube V,
    (measurableEmbedding_toRealPi V).integral_map]
  rfl

end UnitCubeAndMeasure

section CellStepAndRiemannSum

/-- Left-endpoint grid approximation `v ↦ (cellIdx N (x v) : ℝ) / N` associated to
`x : V → unitInterval`. -/
noncomputable def cellGridPoint {V : Type*} (N : ℕ) (x : V → unitInterval) : V → ℝ :=
  fun v => (TauCeti.unitInterval.cellIdx N (x v) : ℝ) / N

/-- Definitional unfolding of `cellGridPoint`. -/
lemma cellGridPoint_def {V : Type*} (N : ℕ) (x : V → unitInterval) :
    cellGridPoint N x = fun v => (TauCeti.unitInterval.cellIdx N (x v) : ℝ) / N := rfl

/-- Coordinate evaluation of `cellGridPoint`. -/
@[simp]
theorem cellGridPoint_apply {V : Type*} (N : ℕ) (x : V → unitInterval) (v : V) :
    cellGridPoint N x v = (TauCeti.unitInterval.cellIdx N (x v) : ℝ) / N := rfl

/-- Every coordinate of `cellGridPoint N x` lies in `[0, 1]`. -/
theorem cellGridPoint_mem_Icc {V : Type*} (N : ℕ) (x : V → unitInterval) (v : V) :
    cellGridPoint N x v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [cellGridPoint_apply]; positivity,
    (TauCeti.unitInterval.cellIdx_div_le N (x v)).trans (x v).2.2⟩

/-- Coordinatewise `1 / N` approximation bound between `x : V → unitInterval` and
`cellGridPoint N x` when `0 < N`. -/
theorem abs_sub_cellGridPoint_le {V : Type*} {N : ℕ} (hN : 0 < N)
    (x : V → unitInterval) (v : V) :
    |(x v : ℝ) - cellGridPoint N x v| ≤ 1 / (N : ℝ) := by
  have hlo : cellGridPoint N x v ≤ (x v : ℝ) :=
    TauCeti.unitInterval.cellIdx_div_le N (x v)
  have hhi : (x v : ℝ) ≤ cellGridPoint N x v + 1 / (N : ℝ) := by
    have h := TauCeti.unitInterval.le_cellIdx_add_one_div hN (x v)
    rw [add_div] at h
    rw [cellGridPoint_apply]
    exact h
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- When `V(H) = Set.univ` and `N ≠ 0`, the integral of
`hypergraphPotential H Φ (cellGridPoint N x)` over `V → unitInterval` equals
`partitionFun H Φ N (fun _ => none) / N ^ Fintype.card V`. -/
theorem integral_cellStep_eq_partitionFun_div {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hV : V(H) = Set.univ)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) (N : ℕ) [NeZero N] :
    ∫ x : V → unitInterval, hypergraphPotential H Φ (cellGridPoint N x)
        ∂(Measure.pi fun _ : V => (volume : Measure unitInterval)) =
      partitionFun H Φ N (fun _ => none) / (N : ℝ) ^ Fintype.card V := by
  let f : (V → ℕ) → ℝ := fun idx => hypergraphPotential H Φ (fun v => (idx v : ℝ) / N)
  have hstep : (fun x : V → unitInterval => hypergraphPotential H Φ (cellGridPoint N x)) =
      fun x => f (fun v => TauCeti.unitInterval.cellIdx N (x v)) := by
    ext x; simp [f, cellGridPoint_def]
  rw [hstep, TauCeti.unitInterval.integral_pi_comp_cellIdx_eq_inv_smul_sum (NeZero.pos N) f,
    smul_eq_mul, inv_mul_eq_div]
  congr 1
  have hdom : gridDomain H N (fun _ => none) = Finset.univ := by
    ext y
    simp [mem_gridDomain_iff, hV]
  rw [partitionFun_def, hdom]
  simp only [f, gridPoint_def]
  convert rfl

private lemma continuous_restrictToEdge {V : Type*} (e : Finset V) :
    Continuous (restrictToEdge e) := by
  have h : restrictToEdge e =
      (WithLp.linearEquiv 2 ℝ (e → ℝ)).symm.toContinuousLinearMap ∘
        fun y : V → ℝ => fun u : e => y u.1 := by
    ext y u; rfl
  rw [h]
  exact ((WithLp.linearEquiv 2 ℝ (e → ℝ)).symm.toContinuousLinearMap).continuous.comp
    (continuous_pi fun u => continuous_apply u.1)

private lemma continuous_finset_prod_of_mem {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x : α => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s ha ih =>
    simp only [Finset.prod_cons]
    exact (hg a (Finset.mem_cons_self a s)).mul
      (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))

/-- Continuity of `x ↦ hypergraphPotential H Φ (fun v => (x v : ℝ))` on `V → unitInterval`
when each edge potential `Φ e` is differentiable on `unitBox e`. -/
theorem continuous_hypergraphPotential_unitInterval {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z) :
    Continuous (fun x : V → unitInterval => hypergraphPotential H Φ (fun v => (x v : ℝ))) := by
  simp_rw [hypergraphPotential_def]
  refine continuous_finset_prod_of_mem (edgeFinset H) _ fun e he => ?_
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hz : restrictToEdge e (fun v => (x v : ℝ)) ∈ unitBox e :=
    restrictToEdge_mem_unitBox e _ fun u _ => (x u).2
  have hmap : Continuous (fun y : V → unitInterval =>
      restrictToEdge e (fun v : V => (y v : ℝ))) :=
    (continuous_restrictToEdge e).comp
      (continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v))
  exact ContinuousAt.comp (g := Φ e)
    (f := fun y : V → unitInterval => restrictToEdge e (fun v : V => (y v : ℝ)))
    (hΦ e he _ hz).continuousAt (hmap.continuousAt (x := x))

/-- Integrability of `x ↦ hypergraphPotential H Φ (fun v => (x v : ℝ))` on `V → unitInterval`
when each edge potential `Φ e` is differentiable on `unitBox e`. -/
theorem integrable_hypergraphPotential_unitInterval {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z) :
    Integrable (fun x : V → unitInterval => hypergraphPotential H Φ (fun v => (x v : ℝ)))
      (Measure.pi fun _ : V => (volume : Measure unitInterval)) :=
  (continuous_hypergraphPotential_unitInterval H Φ hΦ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Integrability of the cell-step function `x ↦ hypergraphPotential H Φ (cellGridPoint N x)` on
`V → unitInterval` for any `N : ℕ`. -/
theorem integrable_hypergraphPotential_cellGridPoint {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) (N : ℕ) :
    Integrable (fun x : V → unitInterval => hypergraphPotential H Φ (cellGridPoint N x))
      (Measure.pi fun _ : V => (volume : Measure unitInterval)) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hconst : (fun x : V → unitInterval => hypergraphPotential H Φ (cellGridPoint 0 x)) =
        fun _ => hypergraphPotential H Φ 0 := by
      ext x
      have h0 : cellGridPoint 0 x = 0 := by ext v; simp
      rw [h0]
    rw [hconst]
    exact integrable_const _
  · let idxMap : (V → unitInterval) → (V → ℕ) :=
      fun x v => TauCeti.unitInterval.cellIdx N (x v)
    have hidxMeas : Measurable idxMap :=
      Measurable.of_eval fun v =>
        TauCeti.unitInterval.measurable_cellIdx.comp (measurable_pi_apply v)
    let valMap : (V → ℕ) → ℝ :=
      fun idx => hypergraphPotential H Φ (fun v => (idx v : ℝ) / N)
    have hcomp : (fun x : V → unitInterval => hypergraphPotential H Φ (cellGridPoint N x)) =
        valMap ∘ idxMap := by
      ext x; simp [valMap, idxMap, cellGridPoint_def]
    have hmeas : AEStronglyMeasurable
        (fun x : V → unitInterval => hypergraphPotential H Φ (cellGridPoint N x))
        (Measure.pi fun _ : V => (volume : Measure unitInterval)) := by
      rw [hcomp]
      exact (measurable_of_countable valMap).comp hidxMeas |>.aestronglyMeasurable
    have hbound : ∀ x : V → unitInterval,
        ‖hypergraphPotential H Φ (cellGridPoint N x)‖ ≤
          ∑ ψ : V → Fin N, ‖valMap (fun v => (ψ v : ℕ))‖ := by
      intro x
      let ψ₀ : V → Fin N :=
        fun v => ⟨TauCeti.unitInterval.cellIdx N (x v), TauCeti.unitInterval.cellIdx_lt hN (x v)⟩
      have hEq : hypergraphPotential H Φ (cellGridPoint N x) =
          valMap (fun v => (ψ₀ v : ℕ)) := by
        simp [valMap, ψ₀, cellGridPoint_def]
      rw [hEq]
      exact Finset.single_le_sum (fun ψ _ => norm_nonneg (valMap fun v => (ψ v : ℕ)))
        (Finset.mem_univ ψ₀)
    exact Integrable.of_bound hmeas (∑ ψ : V → Fin N, ‖valMap (fun v => (ψ v : ℕ))‖)
      (Filter.Eventually.of_forall hbound)

end CellStepAndRiemannSum

section RiemannSumApproximation

/-- Lipschitz bound on `unitBox e` derived from a uniform Euclidean norm bound on
`gradient (Φ e)`. -/
theorem abs_edgePotential_sub_le {V : Type*} (e : Finset V)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) {k : ℝ} {c : Finset V → ℝ}
    (hdiff : ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z)
    (hgrad : ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ k * c e)
    {z z' : EuclideanSpace ℝ e} (hz : z ∈ unitBox e) (hz' : z' ∈ unitBox e) :
    |Φ e z' - Φ e z| ≤ k * c e * ‖z' - z‖ := by
  have hfderiv : ∀ w ∈ unitBox e, ‖fderiv ℝ (Φ e) w‖ ≤ k * c e := by
    intro w hw
    rw [← toDual_gradient, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ e)).norm_map]
    exact hgrad w hw
  have hsub := (convex_unitBox e).norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv hz hz'
  simpa [Real.norm_eq_abs] using hsub

private lemma pi_unitInterval_univ_real {V : Type*} [Fintype V] :
    (Measure.pi fun _ : V => (volume : Measure unitInterval)).real Set.univ = 1 := by
  simp [measureReal_def]

/-- Positivity of `unitCubeIntegral H Φ` when edge potentials are bounded below by positive
constants `c e` and differentiable on `unitBox e`. -/
theorem unitCubeIntegral_pos {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    {c : Finset V → ℝ}
    (hc : ∀ e ∈ edgeFinset H, 0 < c e)
    (hΦ_lo : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, c e ≤ Φ e z)
    (hΦ_diff : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z) :
    0 < unitCubeIntegral H Φ := by
  rw [unitCubeIntegral_eq_pi_unitInterval]
  let μ : Measure (V → unitInterval) := Measure.pi fun _ : V => (volume : Measure unitInterval)
  let cProd : ℝ := ∏ e ∈ edgeFinset H, c e
  have hcProdPos : 0 < cProd := Finset.prod_pos hc
  have hle : ∀ x : V → unitInterval, cProd ≤ hypergraphPotential H Φ (fun v => (x v : ℝ)) := by
    intro x
    rw [hypergraphPotential_def]
    refine Finset.prod_le_prod₀ (fun e he => (hc e he).le) fun e he => ?_
    exact hΦ_lo e he _ (restrictToEdge_mem_unitBox e _ fun u _ => (x u).2)
  have hint : cProd ≤ ∫ x : V → unitInterval, hypergraphPotential H Φ (fun v => (x v : ℝ)) ∂μ := by
    have hconst : ∫ _ : V → unitInterval, cProd ∂μ = cProd := by
      rw [integral_const, pi_unitInterval_univ_real, one_smul]
    rw [← hconst]
    exact integral_mono (integrable_const cProd)
      (integrable_hypergraphPotential_unitInterval H Φ hΦ_diff) hle
  exact lt_of_lt_of_le hcProdPos hint

private lemma edgePotential_pointwise_sub_le {V : Type*} [Fintype V]
    (e : Finset V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    {k : ℝ} {c : Finset V → ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c e)
    (hdiff : ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z)
    (hgrad : ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ k * c e)
    {N : ℕ} (hN : 0 < N) (x : V → unitInterval) :
    |Φ e (restrictToEdge e (fun v => (x v : ℝ))) -
        Φ e (restrictToEdge e (cellGridPoint N x))| ≤
      (Real.sqrt (Fintype.card V) * k / N) * c e := by
  let y : V → ℝ := fun v => (x v : ℝ)
  let y' : V → ℝ := cellGridPoint N x
  have hy : restrictToEdge e y ∈ unitBox e :=
    restrictToEdge_mem_unitBox e y fun u _ => (x u).2
  have hy' : restrictToEdge e y' ∈ unitBox e :=
    restrictToEdge_mem_unitBox e y' fun u _ => cellGridPoint_mem_Icc N x u
  have hlip := abs_edgePotential_sub_le e Φ hdiff hgrad hy' hy
  have hcoord : ∀ u ∈ e, |y u - y' u| ≤ 1 / (N : ℝ) :=
    fun u _ => abs_sub_cellGridPoint_le hN x u
  have hnorm : ‖restrictToEdge e y - restrictToEdge e y'‖ ≤
      Real.sqrt (Fintype.card V) * (1 / (N : ℝ)) := by
    have h1 := norm_restrictToEdge_sub_le e y y' (by positivity) hcoord
    have hcard : Real.sqrt e.card ≤ Real.sqrt (Fintype.card V) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr e.card_le_univ)
    exact h1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hkc : 0 ≤ k * c e := mul_nonneg hk hc
  calc |Φ e (restrictToEdge e y) - Φ e (restrictToEdge e y')|
      ≤ k * c e * ‖restrictToEdge e y - restrictToEdge e y'‖ := hlip
    _ ≤ k * c e * (Real.sqrt (Fintype.card V) * (1 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hnorm hkc
    _ = (Real.sqrt (Fintype.card V) * k / N) * c e := by ring

private lemma riemannSum_denom_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] {c : Finset V → ℝ}
    (hc : ∀ e ∈ edgeFinset H, 0 < c e)
    (hΦ_lo : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, c e ≤ Φ e z) :
    0 < partitionFun H Φ N (fun _ => none) / (N : ℝ) ^ Fintype.card V := by
  have hZ : 0 < partitionFun H Φ N (fun _ => none) :=
    partitionFun_pos (fun e he z hz => lt_of_lt_of_le (hc e he) (hΦ_lo e he z hz)) N
      (fun u hu => by simp at hu)
  have hN : (0 : ℝ) < (N : ℝ) ^ Fintype.card V :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) _
  exact div_pos hZ hN

/-- Upper multiplicative Riemann sum approximation bound:
`unitCubeIntegral H Φ / (partitionFun H Φ N (fun _ => none) / N ^ |V|) ≤`
`(1 + √|V| * k / N) ^ |E|`. -/
theorem riemannSum_approx_upper {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hV : V(H) = Set.univ)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] {c : Finset V → ℝ} {k : ℝ}
    (hk : 0 ≤ k)
    (hc : ∀ e ∈ edgeFinset H, 0 < c e)
    (hΦ_lo : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, c e ≤ Φ e z)
    (hΦ_diff : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z)
    (hΦ_grad : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ k * c e) :
    unitCubeIntegral H Φ /
        (partitionFun H Φ N (fun _ => none) / (N : ℝ) ^ Fintype.card V) ≤
      (1 + Real.sqrt (Fintype.card V) * k / N) ^ (edgeFinset H).card := by
  let μ : Measure (V → unitInterval) := Measure.pi fun _ : V => (volume : Measure unitInterval)
  let ε : ℝ := Real.sqrt (Fintype.card V) * k / N
  have hε : 0 ≤ ε := by positivity
  have hpt : ∀ x : V → unitInterval,
      hypergraphPotential H Φ (fun v => (x v : ℝ)) ≤
        (1 + ε) ^ (edgeFinset H).card * hypergraphPotential H Φ (cellGridPoint N x) := by
    intro x
    rw [hypergraphPotential_def, hypergraphPotential_def, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ ?_ fun e he => ?_
    · exact fun e he => lt_of_lt_of_le (hc e he)
        (hΦ_lo e he _ (restrictToEdge_mem_unitBox e _ fun u _ => (x u).2)) |>.le
    · have hdiff_e := hΦ_diff e he
      have hgrad_e := hΦ_grad e he
      have hsub := (abs_le.mp (edgePotential_pointwise_sub_le e Φ hk (hc e he).le
        hdiff_e hgrad_e (NeZero.pos N) x)).2
      have hce : c e ≤ Φ e (restrictToEdge e (cellGridPoint N x)) :=
        hΦ_lo e he _ (restrictToEdge_mem_unitBox e _ fun u _ => cellGridPoint_mem_Icc N x u)
      have hmul : ε * c e ≤ ε * Φ e (restrictToEdge e (cellGridPoint N x)) :=
        mul_le_mul_of_nonneg_left hce hε
      linarith
  have hint : unitCubeIntegral H Φ ≤
      (1 + ε) ^ (edgeFinset H).card *
        (partitionFun H Φ N (fun _ => none) / (N : ℝ) ^ Fintype.card V) := by
    rw [unitCubeIntegral_eq_pi_unitInterval, ← integral_cellStep_eq_partitionFun_div hV Φ N,
      ← integral_const_mul]
    exact integral_mono (integrable_hypergraphPotential_unitInterval H Φ hΦ_diff)
      ((integrable_hypergraphPotential_cellGridPoint H Φ N).const_mul _) hpt
  exact (div_le_iff₀ (riemannSum_denom_pos H Φ N hc hΦ_lo)).mpr hint

/-- Lower multiplicative Riemann sum approximation bound under `√|V| * k ≤ N`:
`(1 - √|V| * k / N) ^ |E| ≤`
`unitCubeIntegral H Φ / (partitionFun H Φ N (fun _ => none) / N ^ |V|)`. -/
theorem riemannSum_approx_lower {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hV : V(H) = Set.univ)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] {c : Finset V → ℝ} {k : ℝ}
    (hk : 0 ≤ k)
    (hN : Real.sqrt (Fintype.card V) * k ≤ N)
    (hc : ∀ e ∈ edgeFinset H, 0 < c e)
    (hΦ_lo : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, c e ≤ Φ e z)
    (hΦ_diff : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z)
    (hΦ_grad : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ k * c e) :
    (1 - Real.sqrt (Fintype.card V) * k / N) ^ (edgeFinset H).card ≤
      unitCubeIntegral H Φ /
        (partitionFun H Φ N (fun _ => none) / (N : ℝ) ^ Fintype.card V) := by
  let μ : Measure (V → unitInterval) := Measure.pi fun _ : V => (volume : Measure unitInterval)
  let ε : ℝ := Real.sqrt (Fintype.card V) * k / N
  have hε0 : 0 ≤ ε := by positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hε1 : ε ≤ 1 := (div_le_one hNpos).mpr hN
  have hpt : ∀ x : V → unitInterval,
      (1 - ε) ^ (edgeFinset H).card * hypergraphPotential H Φ (cellGridPoint N x) ≤
        hypergraphPotential H Φ (fun v => (x v : ℝ)) := by
    intro x
    rw [hypergraphPotential_def, hypergraphPotential_def, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ ?_ fun e he => ?_
    · intro e he
      have hce : 0 < Φ e (restrictToEdge e (cellGridPoint N x)) :=
        lt_of_lt_of_le (hc e he)
          (hΦ_lo e he _ (restrictToEdge_mem_unitBox e _ fun u _ => cellGridPoint_mem_Icc N x u))
      exact mul_nonneg (sub_nonneg.mpr hε1) hce.le
    · have hdiff_e := hΦ_diff e he
      have hgrad_e := hΦ_grad e he
      have hsub := (abs_le.mp (edgePotential_pointwise_sub_le e Φ hk (hc e he).le
        hdiff_e hgrad_e (NeZero.pos N) x)).1
      have hce : c e ≤ Φ e (restrictToEdge e (cellGridPoint N x)) :=
        hΦ_lo e he _ (restrictToEdge_mem_unitBox e _ fun u _ => cellGridPoint_mem_Icc N x u)
      have hmul : ε * c e ≤ ε * Φ e (restrictToEdge e (cellGridPoint N x)) :=
        mul_le_mul_of_nonneg_left hce hε0
      linarith
  have hint : (1 - ε) ^ (edgeFinset H).card *
      (partitionFun H Φ N (fun _ => none) / (N : ℝ) ^ Fintype.card V) ≤
      unitCubeIntegral H Φ := by
    rw [unitCubeIntegral_eq_pi_unitInterval, ← integral_cellStep_eq_partitionFun_div hV Φ N,
      ← integral_const_mul]
    exact integral_mono ((integrable_hypergraphPotential_cellGridPoint H Φ N).const_mul _)
      (integrable_hypergraphPotential_unitInterval H Φ hΦ_diff) hpt
  exact (le_div_iff₀ (riemannSum_denom_pos H Φ N hc hΦ_lo)).mpr hint

end RiemannSumApproximation

section ChosenGridSizeBounds

/-- Deterministic grid size `max 2 ⌈2 k |V|^{3/2} |E|⌉₊` used to achieve `1 / |V|` relative
error for the normalized Riemann sum. -/
noncomputable def chosenGridSize {V : Type*} [Fintype V]
    (H : Hypergraph V) (k : ℝ) : ℕ :=
  max 2 ⌈2 * k * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * ((edgeFinset H).card : ℝ)⌉₊

/-- Definitional unfolding of `chosenGridSize`. -/
lemma chosenGridSize_def {V : Type*} [Fintype V]
    (H : Hypergraph V) (k : ℝ) :
    chosenGridSize H k =
      max 2 ⌈2 * k * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * ((edgeFinset H).card : ℝ)⌉₊ := rfl

/-- `chosenGridSize H k` is always nonzero. -/
instance neZero_chosenGridSize {V : Type*} [Fintype V]
    (H : Hypergraph V) (k : ℝ) : NeZero (chosenGridSize H k) :=
  ⟨by rw [chosenGridSize_def]; omega⟩

/-- The chosen grid size `chosenGridSize H k` is at least `2`. -/
theorem two_le_chosenGridSize {V : Type*} [Fintype V]
    (H : Hypergraph V) (k : ℝ) : 2 ≤ chosenGridSize H k :=
  le_max_left 2 _

private lemma rpow_three_halves_eq_mul_sqrt {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_add hnPos, Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma two_mul_card_le_chosenGridSize {V : Type*} [Fintype V]
    (H : Hypergraph V) (k : ℝ) (hn : 1 ≤ Fintype.card V) :
    2 * (Fintype.card V : ℝ) * ((edgeFinset H).card : ℝ) *
        (Real.sqrt (Fintype.card V) * k) ≤
      (chosenGridSize H k : ℝ) := by
  have h1 : 2 * k * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * ((edgeFinset H).card : ℝ) ≤
      (chosenGridSize H k : ℝ) := by
    rw [chosenGridSize_def]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  rw [rpow_three_halves_eq_mul_sqrt hn] at h1
  linarith

/-- For a nonempty vertex set (`1 ≤ Fintype.card V`), nonempty hyperedge set
(`1 ≤ (edgeFinset H).card`), and `0 < k`, `chosenGridSize H k` dominates `√|V| * k`. -/
theorem chosenGridSize_spec {V : Type*} [Fintype V]
    (H : Hypergraph V) {k : ℝ}
    (hn : 1 ≤ Fintype.card V) (hk : 0 < k) (hm : 1 ≤ (edgeFinset H).card) :
    Real.sqrt (Fintype.card V) * k ≤ chosenGridSize H k := by
  have hnR : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hmR : (1 : ℝ) ≤ (edgeFinset H).card := by exact_mod_cast hm
  have hsk : 0 ≤ Real.sqrt (Fintype.card V) * k := mul_nonneg (Real.sqrt_nonneg _) hk.le
  have hprod : 1 ≤ 2 * (Fintype.card V : ℝ) * ((edgeFinset H).card : ℝ) := by nlinarith
  calc Real.sqrt (Fintype.card V) * k
      = 1 * (Real.sqrt (Fintype.card V) * k) := (one_mul _).symm
    _ ≤ (2 * (Fintype.card V : ℝ) * ((edgeFinset H).card : ℝ)) *
          (Real.sqrt (Fintype.card V) * k) :=
        mul_le_mul_of_nonneg_right hprod hsk
    _ ≤ (chosenGridSize H k : ℝ) := two_mul_card_le_chosenGridSize H k hn

/-- Relative `1 / |V|` accuracy of the normalized Riemann sum at resolution `chosenGridSize H k`
compared to `unitCubeIntegral H Φ`. -/
theorem riemannSum_chosenGridSize_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hV : V(H) = Set.univ)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    {c : Finset V → ℝ} {k : ℝ}
    (hn : 1 ≤ Fintype.card V) (hk : 0 < k)
    (hc : ∀ e ∈ edgeFinset H, 0 < c e)
    (hΦ_lo : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, c e ≤ Φ e z)
    (hΦ_diff : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z)
    (hΦ_grad : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ k * c e) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      (partitionFun H Φ (chosenGridSize H k) (fun _ => none) /
        (chosenGridSize H k : ℝ) ^ Fintype.card V) / unitCubeIntegral H Φ ∧
    (partitionFun H Φ (chosenGridSize H k) (fun _ => none) /
      (chosenGridSize H k : ℝ) ^ Fintype.card V) / unitCubeIntegral H Φ ≤
      1 + 1 / (Fintype.card V : ℝ) := by
  let N : ℕ := chosenGridSize H k
  let n : ℕ := Fintype.card V
  let m : ℕ := (edgeFinset H).card
  let valI : ℝ := unitCubeIntegral H Φ
  let valR : ℝ := partitionFun H Φ N (fun _ => none) / (N : ℝ) ^ n
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnGe : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hIpos : 0 < valI := unitCubeIntegral_pos H Φ hc hΦ_lo hΦ_diff
  have hRpos : 0 < valR := riemannSum_denom_pos H Φ N hc hΦ_lo
  change 1 - 1 / (n : ℝ) ≤ valR / valI ∧ valR / valI ≤ 1 + 1 / (n : ℝ)
  rcases Nat.eq_zero_or_pos m with hm0 | hmPos
  · have hedgeEmpty : edgeFinset H = ∅ := Finset.card_eq_zero.mp hm0
    have hpotOne : ∀ y : V → ℝ, hypergraphPotential H Φ y = 1 := fun y => by
      rw [hypergraphPotential_def, hedgeEmpty, Finset.prod_empty]
    have hIone : valI = 1 := by
      simp [valI, unitCubeIntegral_eq_pi_unitInterval, hpotOne, integral_const]
    have hRone : valR = 1 := by
      have hdom : gridDomain H N (fun _ => none) = Finset.univ := by
        ext y; simp [mem_gridDomain_iff, hV]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      simp [valR, partitionFun_def, hdom, hpotOne, Finset.sum_const, nsmul_eq_mul, n,
        pow_ne_zero _ hNne]
    have hratio : valR / valI = 1 := by rw [hRone, hIone, div_one]
    rw [hratio]
    have hinvPos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hnPos
    exact ⟨by linarith, by linarith⟩
  · have hmPosR : (0 : ℝ) < m := Nat.cast_pos.mpr hmPos
    have hmGe : (1 : ℝ) ≤ m := by exact_mod_cast hmPos
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    let ε : ℝ := Real.sqrt n * k / (N : ℝ)
    have hε0 : 0 ≤ ε := by positivity
    have hNbound := two_mul_card_le_chosenGridSize H k hn
    change 2 * (n : ℝ) * (m : ℝ) * (Real.sqrt n * k) ≤ (N : ℝ) at hNbound
    have hε_le : ε ≤ 1 / (2 * (n : ℝ) * (m : ℝ)) := by
      rw [div_le_div_iff₀ hNpos (by positivity)]
      linarith
    have hratioPos : 0 < valI / valR := div_pos hIpos hRpos
    have hRI_eq : valR / valI = (valI / valR)⁻¹ := (inv_div valI valR).symm
    rw [hRI_eq]
    constructor
    · have hup := riemannSum_approx_upper hV Φ N hk.le hc hΦ_lo hΦ_diff hΦ_grad
      change valI / valR ≤ (1 + ε) ^ m at hup
      have hε_le' : ε ≤ 1 / ((n : ℝ) * (m : ℝ)) := by
        refine hε_le.trans (one_div_le_one_div_of_le (by positivity) ?_)
        nlinarith
      have hpow : (1 + ε) ^ m ≤ (1 + 1 / ((n : ℝ) * (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith) m
      have hexp1 : (1 + 1 / ((n : ℝ) * (m : ℝ))) ^ m ≤ Real.exp (1 / (n : ℝ)) := by
        calc (1 + 1 / ((n : ℝ) * (m : ℝ))) ^ m
            ≤ (Real.exp (1 / ((n : ℝ) * (m : ℝ)))) ^ m :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / ((n : ℝ) * (m : ℝ)))]) m
          _ = Real.exp ((m : ℝ) * (1 / ((n : ℝ) * (m : ℝ)))) :=
              (Real.exp_nat_mul _ m).symm
          _ = Real.exp (1 / (n : ℝ)) := by
              congr 1
              field_simp [hmPosR.ne', hnPos.ne']
      have hIR_le : valI / valR ≤ Real.exp (1 / (n : ℝ)) := hup.trans (hpow.trans hexp1)
      have hinv := inv_anti₀ hratioPos hIR_le
      rw [← Real.exp_neg] at hinv
      exact le_trans (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]) hinv
    · have hNspec : Real.sqrt n * k ≤ (N : ℝ) := chosenGridSize_spec H hn hk hmPos
      have hlo := riemannSum_approx_lower hV Φ N hk.le hNspec hc hΦ_lo hΦ_diff hΦ_grad
      change (1 - ε) ^ m ≤ valI / valR at hlo
      have h2nm : (2 : ℝ) ≤ 2 * (n : ℝ) * (m : ℝ) := by nlinarith
      have ha_le : 1 / (2 * (n : ℝ) * (m : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2nm
      have hpow : (1 - 1 / (2 * (n : ℝ) * (m : ℝ))) ^ m ≤ (1 - ε) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith) m
      have hbern : 1 - 1 / (2 * (n : ℝ)) ≤ (1 - 1 / (2 * (n : ℝ) * (m : ℝ))) ^ m := by
        have h := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ) * (m : ℝ)))) (by linarith) m
        have hlhs :
            1 + (m : ℝ) * (-(1 / (2 * (n : ℝ) * (m : ℝ)))) = 1 - 1 / (2 * (n : ℝ)) := by
          field_simp [hmPosR.ne', hnPos.ne']
          ring
        have hrhs : (1 + -(1 / (2 * (n : ℝ) * (m : ℝ)))) ^ m =
            (1 - 1 / (2 * (n : ℝ) * (m : ℝ))) ^ m := by
          ring
        linarith
      have hIR_ge : 1 - 1 / (2 * (n : ℝ)) ≤ valI / valR := hbern.trans (hpow.trans hlo)
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * (n : ℝ)) := by
        have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hpos : 0 < 1 - 1 / (2 * (n : ℝ)) := by linarith
      have hinv := inv_anti₀ hpos hIR_ge
      have halg : (1 - 1 / (2 * (n : ℝ)))⁻¹ ≤ 1 + 1 / (n : ℝ) := by
        rw [inv_eq_one_div, div_le_iff₀ hpos]
        have hdiff : (1 + 1 / (n : ℝ)) * (1 - 1 / (2 * (n : ℝ))) - 1 =
            ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
          field_simp [hnPos.ne']
          ring
        have hnonneg : 0 ≤ ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by positivity
        linarith
      exact hinv.trans halg

end ChosenGridSizeBounds

end Papers.arxiv_2402_08232
