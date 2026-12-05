module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Papers.arxiv_2412_09137.CorrelationDuality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Generalized Fokker-Planck Kinetic Equation with Initial Correlations

This module formalizes the generalized non-Markovian Fokker-Planck kinetic equation with initial
correlations and **Theorem 2** (`main.tex:760-837`).

## Main declarations

- `Papers.arxiv_2412_09137.fokkerPlanckCollisionOp`,
  `Papers.arxiv_2412_09137.fokkerPlanckRhs`: collision operator `∫ Λ^{*[◇+1]}(◇, 1) F_{1+1} du₁`
  and full right-hand side of `\label{ke}` and `\label{gke}` in `StateSector Ω μ 0`.
- `Papers.arxiv_2412_09137.coeFn_fokkerPlanckRhs_eq`: almost-everywhere explicit kernel
  representation matching `\label{gke}` (`main.tex:791-801`).
- `Papers.arxiv_2412_09137.hasDerivAt_evolvedReducedSector_zero`,
  `Papers.arxiv_2412_09137.hasDerivWithinAt_Ici_evolvedReducedSector_zero`,
  `Papers.arxiv_2412_09137.hasDerivAt_evolvedTracerState`,
  `Papers.arxiv_2412_09137.hasDerivAt_sectorPairing_evolvedTracerState`: global-in-time strong
  (`L^1`) and weak (`ObservableSector Ω 0`) differentiability solving `\label{ke}`.
- `Papers.arxiv_2412_09137.theorem2_fokkerPlanck_kinetic_cauchy`: **Theorem 2**
  (`main.tex:811-817`) establishing global-in-time strong and weak solutions to `\label{gke}` and
  `\label{gkei}` with closed-form `correlationFunctional` collision closure when `‖K(t)‖ < 1`.

## Source correspondence

Corresponds to Section 4 of V. I. Gerasimenko, *Towards kinetic equations of open systems of active
soft matter*, `arXiv:2412.09137` (`main.tex`, lines 760–837).

## Formalization Notes

See `Papers/arxiv_2412_09137/WitnessAndErrata.lean` and `README.md#formalization-notes` for
verified counterexamples in `\label{F_1(t)}`, `\label{scacu}` / `\label{rrrls}`,
and the convergence wording in `main.tex:721-722, 780-782, 811-817`.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### Collision Operator and Explicit Kernel Form -/

section KineticEquationOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private lemma mem_stateSector_zero (g : Lp ℝ 1 (configMeasure μ 0)) :
    g ∈ stateSectorSubmodule Ω μ 0 := by
  rw [mem_stateSectorSubmodule]; intro σ
  have hσ : σ = Equiv.refl (Fin 0) := Subsingleton.elim σ _
  subst hσ
  rw [show Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv (Equiv.refl (Fin 0)))
      (measurePreserving_permuteEnv μ (Equiv.refl (Fin 0))) = LinearIsometry.id by
    ext1 h; apply Lp.ext_iff.2
    refine (Lp.coeFn_compMeasurePreserving h
      (measurePreserving_permuteEnv μ (Equiv.refl (Fin 0)))).trans ?_
    filter_upwards with x; simp, LinearIsometry.id_apply]

/-- Collision integral operator `∫_{(𝓙 × 𝓤)} Λ^{*[◇+1]}(◇, 1) F_{1+1} du₁` mapping
`StateSector Ω μ 1` (`L^1_{1+1}`) boundedly into `StateSector Ω μ 0` (`L^1_{1+0}`). -/
def fokkerPlanckCollisionOp (sys : TwoBodyOpenSystem Ω μ) :
    StateSector Ω μ 1 →L[ℝ] StateSector Ω μ 0 :=
  LinearMap.mkContinuous
    { toFun := fun f₁₁ ↦
        ⟨marginalizeEnvTailLp μ 0 1 (dualIntOp (n := 1) sys 0 f₁₁.1),
          mem_stateSector_zero _⟩
      map_add' := fun f g ↦ Subtype.ext <| by simp only [Submodule.coe_add, map_add]
      map_smul' := fun r f ↦ Subtype.ext <| by
        simp only [RingHom.id_apply, Submodule.coe_smul, map_smul] }
    (2 * max 0 sys.rateIntBound)
    fun f₁₁ ↦ by
      change ‖marginalizeEnvTailLp μ 0 1 (dualIntOp (n := 1) sys 0 f₁₁.1)‖ ≤ _
      refine (norm_marginalizeEnvTailLp_apply_le μ _).trans ?_
      refine ((dualIntOp (n := 1) sys 0).le_opNorm f₁₁.1).trans ?_
      exact mul_le_mul_of_nonneg_right (norm_dualIntOp_le sys 0) (norm_nonneg f₁₁.1)

@[simp] theorem coe_fokkerPlanckCollisionOp_apply (sys : TwoBodyOpenSystem Ω μ)
    (f₁₁ : StateSector Ω μ 1) :
    (fokkerPlanckCollisionOp sys f₁₁).1 =
      marginalizeEnvTailLp μ 0 1 (dualIntOp (n := 1) sys 0 f₁₁.1) := by
  unfold fokkerPlanckCollisionOp; rfl

/-- Operator norm bound `‖fokkerPlanckCollisionOp sys‖ ≤ 2 * max 0 sys.rateIntBound`. -/
theorem norm_fokkerPlanckCollisionOp_le (sys : TwoBodyOpenSystem Ω μ) :
    ‖fokkerPlanckCollisionOp sys‖ ≤ 2 * max 0 sys.rateIntBound :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Right-hand side `Λ^{*[◇]}(◇) F_{1+0} + ε ∫ Λ^{*[◇+1]}(◇, 1) F_{1+1} du₁` of the generalized
Fokker-Planck kinetic equation (`\label{ke}`, `main.tex:771-801`). -/
def fokkerPlanckRhs (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (f₁₀ : StateSector Ω μ 0) (f₁₁ : StateSector Ω μ 1) : StateSector Ω μ 0 :=
  twoBodyDualGenerator sys ε 0 f₁₀ + ε • fokkerPlanckCollisionOp sys f₁₁

theorem fokkerPlanckRhs_def (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (f₁₀ : StateSector Ω μ 0) (f₁₁ : StateSector Ω μ 1) :
    fokkerPlanckRhs sys ε f₁₀ f₁₁ =
      twoBodyDualGenerator sys ε 0 f₁₀ + ε • fokkerPlanckCollisionOp sys f₁₁ := by
  unfold fokkerPlanckRhs; rfl

private def tailJoinEquiv01 : Config Ω 0 × (Fin 1 → Ω) ≃ᵐ Config Ω 1 :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Ω).prodCongr
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 0 ⊕ Fin 1 ↦ Ω)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (0 + 1) ↦ Ω) finSumFinEquiv)))

private lemma tailJoinEquiv01_apply (y : Config Ω 0) (z : Fin 1 → Ω) :
    tailJoinEquiv01 (Ω := Ω) (y, z) = (y.1, z) := by
  ext1
  · rfl
  · ext k
    rw [Fin.eq_zero k]
    change ((Equiv.piCongrLeft (fun _ : Fin (0 + 1) ↦ Ω) finSumFinEquiv)
      (Sum.elim y.2 z)) (finSumFinEquiv (Sum.inr 0)) = z 0
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

private lemma measurePreserving_tailJoinEquiv01 :
    MeasurePreserving (tailJoinEquiv01 (Ω := Ω))
      ((configMeasure μ 0).prod (Measure.pi fun _ : Fin 1 ↦ μ)) (configMeasure μ 1) := by
  rw [configMeasure_def, configMeasure_def]
  exact ((MeasurePreserving.id μ).prod
    ((measurePreserving_piCongrLeft (fun _ : Fin (0 + 1) ↦ μ) finSumFinEquiv).comp
      (measurePreserving_sumPiEquivProdPi_symm _))).comp
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩

/-- Explicit almost-everywhere kernel representation of `fokkerPlanckRhs` matching `\label{gke}`
(`main.tex:791-801`). -/
theorem coeFn_fokkerPlanckRhs_eq (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (f₁₀ : StateSector Ω μ 0) (f₁₁ : StateSector Ω μ 1) :
    ((fokkerPlanckRhs sys ε f₁₀ f₁₁).1 : Config Ω 0 → ℝ) =ᵐ[configMeasure μ 0]
      fun x : Config Ω 0 ↦
        ((∫ v, sys.rateTracer v * sys.kernelTracer x.1 v * f₁₀.1 (v, x.2) ∂μ) -
          sys.rateTracer x.1 * f₁₀.1 x) +
        ε * ∫ u₁ : Ω,
          ((∫ v, sys.rateInt v u₁ * sys.kernelInt x.1 v u₁ *
              f₁₁.1 (v, fun _ : Fin 1 ↦ u₁) ∂μ) -
            sys.rateInt x.1 u₁ * f₁₁.1 (x.1, fun _ : Fin 1 ↦ u₁)) ∂μ := by
  have hgen0 : (twoBodyDualGenerator sys ε 0 f₁₀).1 = dualTracerOp sys f₁₀.1 := by
    rw [coe_twoBodyDualGenerator_apply,
      show (Finset.univ : Finset (Fin 0)) = ∅ from by ext i; exact Fin.elim0 i,
      dualSubsetGenerator_true_empty]
  have htr : ((twoBodyDualGenerator sys ε 0 f₁₀).1 : Config Ω 0 → ℝ) =ᵐ[configMeasure μ 0]
      fun x : Config Ω 0 ↦
        (∫ v, sys.rateTracer v * sys.kernelTracer x.1 v * f₁₀.1 (v, x.2) ∂μ) -
          sys.rateTracer x.1 * f₁₀.1 x := by
    rw [hgen0]; exact coeFn_dualTracerOp sys f₁₀.1
  have hint_ae : ∀ᵐ y ∂(configMeasure μ 0), ∀ᵐ z ∂(Measure.pi fun _ : Fin 1 ↦ μ),
      (dualIntOp (n := 1) sys 0 f₁₁.1) (y.1, Fin.addCases (m := 0) (n := 1) y.2 z) =
        (∫ v, sys.rateInt v (z 0) * sys.kernelInt y.1 v (z 0) *
            f₁₁.1 (v, fun _ : Fin 1 ↦ z 0) ∂μ) -
          sys.rateInt y.1 (z 0) * f₁₁.1 (y.1, fun _ : Fin 1 ↦ z 0) := by
    have hq : QuasiMeasurePreserving (tailJoinEquiv01 (Ω := Ω))
        ((configMeasure μ 0).prod (Measure.pi fun _ : Fin 1 ↦ μ)) (configMeasure μ 1) :=
      (measurePreserving_tailJoinEquiv01 (Ω := Ω) (μ := μ)).quasiMeasurePreserving
    have hcomp := hq.ae_eq_comp (coeFn_dualIntOp (n := 1) sys 0 f₁₁.1)
    refine (Measure.ae_ae_of_ae_prod hcomp).mono fun y hy ↦ hy.mono fun z hz ↦ ?_
    dsimp only [Function.comp_def] at hz
    rw [tailJoinEquiv01_apply] at hz
    have hadd : (y.1, fun k : Fin 1 ↦ Fin.addCases (m := 0) (n := 1) y.2 z k) = (y.1, z) :=
      Prod.ext rfl (funext fun k ↦ by rw [Fin.eq_zero k]; rfl)
    have hconst : z = fun _ : Fin 1 ↦ z 0 := funext fun k ↦ by rw [Fin.eq_zero k]
    rw [hadd, hz]; dsimp only; rw [← hconst]
  have hcol : ((fokkerPlanckCollisionOp sys f₁₁).1 : Config Ω 0 → ℝ) =ᵐ[configMeasure μ 0]
      fun y : Config Ω 0 ↦
        ∫ u₁ : Ω,
          ((∫ v, sys.rateInt v u₁ * sys.kernelInt y.1 v u₁ *
              f₁₁.1 (v, fun _ : Fin 1 ↦ u₁) ∂μ) -
            sys.rateInt y.1 u₁ * f₁₁.1 (y.1, fun _ : Fin 1 ↦ u₁)) ∂μ := by
    rw [coe_fokkerPlanckCollisionOp_apply]
    filter_upwards [coeFn_marginalizeEnvTailLp μ (s := 0) (n := 1)
        (dualIntOp (n := 1) sys 0 f₁₁.1), hint_ae] with y hy1 hy2
    rw [hy1, integral_congr_ae hy2]
    exact (measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)).integral_comp' fun u₁ : Ω ↦
      (∫ v, sys.rateInt v u₁ * sys.kernelInt y.1 v u₁ * f₁₁.1 (v, fun _ : Fin 1 ↦ u₁) ∂μ) -
        sys.rateInt y.1 u₁ * f₁₁.1 (y.1, fun _ : Fin 1 ↦ u₁)
  rw [fokkerPlanckRhs_def]
  filter_upwards [Lp.coeFn_add (twoBodyDualGenerator sys ε 0 f₁₀).1
      (ε • fokkerPlanckCollisionOp sys f₁₁).1,
    Lp.coeFn_smul ε (fokkerPlanckCollisionOp sys f₁₁).1, htr, hcol] with x hadd hsmul hxtr hxcol
  change ((twoBodyDualGenerator sys ε 0 f₁₀).1 +
    (ε • fokkerPlanckCollisionOp sys f₁₁).1 : Lp ℝ 1 (configMeasure μ 0)) x = _
  rw [hadd, Pi.add_apply, Submodule.coe_smul, hsmul, Pi.smul_apply, smul_eq_mul, hxtr, hxcol]

end KineticEquationOperators

/-! ### Strong and Weak Differentiability and Theorem 2 -/

section KineticCauchyProblem

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private lemma norm_dualSubsetGenerator_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) :
    ‖dualSubsetGenerator sys ε hasTracer W‖ ≤
      (2 * max 0 sys.rateTracerBound +
        |ε| * (#W : ℝ) * (2 * max 0 sys.rateIntBound)) +
      (#W : ℝ) * (2 * max 0 sys.rateEnv1Bound) +
      (#W : ℝ) * (#W : ℝ) * (2 * max 0 sys.rateEnv2Bound) := by
  rw [dualSubsetGenerator_def]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · cases hasTracer
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]; positivity
    · simp only [↓reduceIte]
      refine (norm_add_le _ _).trans (add_le_add (norm_dualTracerOp_le sys) ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le W _).trans ?_) (abs_nonneg ε)
      exact (Finset.sum_le_sum fun i _ ↦ norm_dualIntOp_le sys i).trans_eq (by
        simp [Finset.sum_const, nsmul_eq_mul])
  · refine (norm_sum_le W _).trans ?_
    exact (Finset.sum_le_sum fun i _ ↦ norm_dualEnv1Op_le sys i).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul])
  · refine (norm_sum_le W _).trans ?_
    refine (Finset.sum_le_sum fun i₁ _ ↦ (norm_sum_le (W.erase i₁) _).trans
      ((Finset.sum_le_sum fun i₂ _ ↦ norm_dualEnv2Op_le sys i₁ i₂).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))).trans ?_
    have hsum : (∑ i₁ ∈ W, ((#(W.erase i₁) : ℝ) * (2 * max 0 sys.rateEnv2Bound))) ≤
        ∑ _i₁ ∈ W, ((#W : ℝ) * (2 * max 0 sys.rateEnv2Bound)) :=
      Finset.sum_le_sum fun i₁ _ ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.erase_subset i₁ W)) (by positivity)
    exact hsum.trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])

private lemma norm_dualSubsetGenerator_le_sq {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) :
    ‖dualSubsetGenerator sys ε hasTracer W‖ ≤
      ((n : ℝ) + 1) ^ 2 *
        (2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
          2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound) := by
  let C : ℝ := 2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
    2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound
  have hW : (#W : ℝ) ≤ (n : ℝ) + 1 := by
    have hc : #W ≤ n := W.card_le_univ.trans_eq (Fintype.card_fin n)
    have hcr : (#W : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc
    linarith
  have hWnn : (0 : ℝ) ≤ (#W : ℝ) := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsq : (#W : ℝ) * (#W : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [sq]; exact mul_le_mul hW hW hWnn (by positivity)
  have hlin : (#W : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
    hW.trans (by nlinarith)
  have h1le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  refine (norm_dualSubsetGenerator_le sys ε hasTracer W).trans ?_
  calc (2 * max 0 sys.rateTracerBound + |ε| * (#W : ℝ) * (2 * max 0 sys.rateIntBound)) +
        (#W : ℝ) * (2 * max 0 sys.rateEnv1Bound) +
        (#W : ℝ) * (#W : ℝ) * (2 * max 0 sys.rateEnv2Bound)
      ≤ ((n : ℝ) + 1) ^ 2 * (2 * max 0 sys.rateTracerBound) +
        ((n : ℝ) + 1) ^ 2 * (|ε| * (2 * max 0 sys.rateIntBound)) +
        ((n : ℝ) + 1) ^ 2 * (2 * max 0 sys.rateEnv1Bound) +
        ((n : ℝ) + 1) ^ 2 * (2 * max 0 sys.rateEnv2Bound) := by
        have ht : 0 ≤ 2 * max 0 sys.rateTracerBound := by positivity
        have hi : 0 ≤ |ε| * (2 * max 0 sys.rateIntBound) := by positivity
        have he1 : 0 ≤ 2 * max 0 sys.rateEnv1Bound := by positivity
        have he2 : 0 ≤ 2 * max 0 sys.rateEnv2Bound := by positivity
        have htr_le : 2 * max 0 sys.rateTracerBound ≤
            ((n : ℝ) + 1) ^ 2 * (2 * max 0 sys.rateTracerBound) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1le ht
        have hint_le : |ε| * (#W : ℝ) * (2 * max 0 sys.rateIntBound) ≤
            ((n : ℝ) + 1) ^ 2 * (|ε| * (2 * max 0 sys.rateIntBound)) := by
          rw [mul_comm |ε| (#W : ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_right hlin hi
        have he1_le : (#W : ℝ) * (2 * max 0 sys.rateEnv1Bound) ≤
            ((n : ℝ) + 1) ^ 2 * (2 * max 0 sys.rateEnv1Bound) :=
          mul_le_mul_of_nonneg_right hlin he1
        have he2_le : (#W : ℝ) * (#W : ℝ) * (2 * max 0 sys.rateEnv2Bound) ≤
            ((n : ℝ) + 1) ^ 2 * (2 * max 0 sys.rateEnv2Bound) :=
          mul_le_mul_of_nonneg_right hsq he2
        linarith
    _ = ((n : ℝ) + 1) ^ 2 * C := by simp only [C]; ring

private lemma sum_pow_two_lt_ke (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ]; omega

private lemma sum_filter_mem_parts_factorial_ke {α : Type*} [DecidableEq α] {s B : Finset α}
    (hBs : B ⊆ s) (hBne : B.Nonempty) :
    (∑ P ∈ (Finset.univ : Finset (Finpartition s)).filter (B ∈ ·.parts), (#P.parts - 1)!) =
      ∑ Q : Finpartition (s \ B), (#Q.parts)! := by
  symm; refine Finset.sum_bij (fun Q _ ↦ Finpartition.disjUnionCompl hBs (⊤ : Finpartition B) Q)
    (fun Q _ ↦ by simp [Finpartition.parts_top hBne.ne_empty])
    (fun Q₁ _ Q₂ _ h ↦ Finpartition.ext_of_part fun x hx ↦ by
      rw [← Finpartition.part_disjUnionCompl_of_notMem hBs ⊤ Q₁ (Finset.mem_sdiff.1 hx).1
          (Finset.mem_sdiff.1 hx).2,
        ← Finpartition.part_disjUnionCompl_of_notMem hBs ⊤ Q₂ (Finset.mem_sdiff.1 hx).1
          (Finset.mem_sdiff.1 hx).2, h])
    (fun P hP ↦ ⟨(P.sdiffParts (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hP).2)).copy
      (by simp), Finset.mem_univ _, by
        ext C; simp [Finpartition.parts_top hBne.ne_empty,
          Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hP).2)]⟩)
    (fun Q _ ↦ by
      rw [Finpartition.card_parts_disjUnionCompl, Finpartition.parts_top hBne.ne_empty,
        Finset.card_singleton, Nat.add_sub_cancel_left])

private lemma sum_finpartition_factorial_le_ke {α : Type*} [DecidableEq α] :
    ∀ m : ℕ, ∀ W : Finset α, #W = m → ∑ Q : Finpartition W, (#Q.parts)! ≤ 2 ^ m * m ! := by
  intro m; refine Nat.strongRecOn m fun m ih W hm ↦ ?_
  rcases m with _ | k
  · have hW : W = ∅ := Finset.card_eq_zero.1 hm; subst hW
    have huniq : (Finset.univ : Finset (Finpartition (∅ : Finset α))) = {⊥} := by
      ext Q; simpa using Finpartition.ext_of_part fun x hx ↦ (Finset.notMem_empty x hx).elim
    change (∑ Q ∈ (Finset.univ : Finset (Finpartition (∅ : Finset α))), (#Q.parts)!) ≤ _
    rw [huniq, Finset.sum_singleton, Finpartition.card_bot]; simp
  · have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    let Pset := W.powerset.filter Finset.Nonempty
    have hstep1 : (∑ Q : Finpartition W, (#Q.parts)!) =
        ∑ B ∈ Pset, ∑ Q ∈ (Finset.univ : Finset (Finpartition W)).filter (B ∈ ·.parts),
          (#Q.parts - 1)! := by
      have hQ : ∀ Q : Finpartition W, (#Q.parts)! =
          ∑ B ∈ Pset, if B ∈ Q.parts then (#Q.parts - 1)! else 0 := fun Q ↦ by
        have hsub : Q.parts ⊆ Pset := fun B hB ↦ Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Q.le hB), Q.nonempty_of_mem_parts hB⟩
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
          Finset.sum_const, smul_eq_mul, Nat.mul_factorial_pred
            (Q.parts_nonempty hWne.ne_empty).card_pos.ne']
      rw [Finset.sum_congr rfl fun Q _ ↦ hQ Q, Finset.sum_comm]
      simp only [Finset.sum_filter]
    have hstep2 : (∑ B ∈ Pset, ∑ Q ∈ (Finset.univ : Finset (Finpartition W)).filter
          (B ∈ ·.parts), (#Q.parts - 1)!) ≤
        ∑ B ∈ Pset, 2 ^ (k + 1 - #B) * (k + 1 - #B)! := Finset.sum_le_sum fun B hB ↦ by
      obtain ⟨hBW, hBne⟩ := Finset.mem_filter.1 hB
      have hBW' : B ⊆ W := Finset.mem_powerset.1 hBW
      rw [sum_filter_mem_parts_factorial_ke hBW' hBne]
      exact ih (k + 1 - #B) (Nat.sub_lt (by omega) hBne.card_pos) (W \ B)
        (by rw [Finset.card_sdiff_of_subset hBW', hm])
    have hstep3 : (∑ B ∈ Pset, 2 ^ (k + 1 - #B) * (k + 1 - #B)!) =
        ∑ d ∈ Finset.Icc 1 (k + 1), (k + 1).choose d * (2 ^ (k + 1 - d) * (k + 1 - d)!) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (k + 1)) (g := Finset.card)
        (fun B hB ↦ Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hB).2.card_pos,
          hm ▸ Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1)⟩)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
      have hfib : Pset.filter (fun B ↦ #B = d) = Finset.powersetCard d W := by
        ext B; simp only [Pset, Finset.mem_filter, Finset.powersetCard_eq_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h3⟩ ↦ ⟨⟨h1, Finset.card_pos.1 (by omega)⟩, h3⟩⟩
      rw [hfib, Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.1 hB).2],
        Finset.sum_const, Finset.card_powersetCard, hm, smul_eq_mul]
    have hstep4 : (∑ d ∈ Finset.Icc 1 (k + 1),
          (k + 1).choose d * (2 ^ (k + 1 - d) * (k + 1 - d)!)) ≤
        (k + 1)! * ∑ d ∈ Finset.Icc 1 (k + 1), 2 ^ (k + 1 - d) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
      calc (k + 1).choose d * (2 ^ (k + 1 - d) * (k + 1 - d)!)
          = ((k + 1).choose d * (k + 1 - d)!) * 2 ^ (k + 1 - d) := by ring
        _ ≤ (k + 1)! * 2 ^ (k + 1 - d) := Nat.mul_le_mul_right _
            ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos d))).trans_eq
              (Nat.choose_mul_factorial_mul_factorial (Finset.mem_Icc.1 hd).2))
    have hrev : (∑ d ∈ Finset.Icc 1 (k + 1), 2 ^ (k + 1 - d)) =
        ∑ j ∈ Finset.range (k + 1), 2 ^ j :=
      Finset.sum_bij (fun d _ ↦ k + 1 - d)
        (fun _ hd ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hd; omega))
        (fun _ h₁ _ h₂ h ↦ by have := Finset.mem_Icc.1 h₁; have := Finset.mem_Icc.1 h₂; omega)
        (fun j hj ↦ ⟨k + 1 - j, Finset.mem_Icc.2
          (by have := Finset.mem_range.1 hj; omega), by have := Finset.mem_range.1 hj; omega⟩)
        (fun _ _ ↦ rfl)
    exact hstep1.trans_le (hstep2.trans (hstep3.trans_le (hstep4.trans (by
      rw [hrev, mul_comm]; exact Nat.mul_le_mul_right _ (sum_pow_two_lt_ke (k + 1)).le))))

private lemma sum_finpartition_pred_factorial_option_le_ke {β : Type*} [DecidableEq β]
    (Z : Finset β) :
    (∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)), (#P.parts - 1)!) ≤
      2 ^ (#Z + 1) * (#Z)! := by
  let S : Finset (Option ↥Z) := Finset.univ; let R := S.erase none
  have hRcard : #R = #Z := by simp [R, S]
  have hpart : (∑ P : Finpartition S, (#P.parts - 1)!) =
      ∑ U ∈ R.powerset, ∑ P ∈ (Finset.univ : Finset (Finpartition S)).filter
        (insert none U ∈ ·.parts), (#P.parts - 1)! := by
    have hP : ∀ P : Finpartition S, (#P.parts - 1)! =
        ∑ U ∈ R.powerset, if insert none U ∈ P.parts then (#P.parts - 1)! else 0 := fun P ↦ by
      have hU : P.part none = insert none (P.part none \ {none}) := by
        ext o; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun ho ↦ by by_cases h : o = none; exacts [Or.inl h, Or.inr ⟨ho, h⟩],
          by rintro (rfl | ⟨ho, _⟩); exacts [P.mem_part (Finset.mem_univ none), ho]⟩
      have hmemR : P.part none \ {none} ∈ R.powerset := Finset.mem_powerset.2 fun o ho ↦
        Finset.mem_erase.2 ⟨mt Finset.mem_singleton.2 (Finset.mem_sdiff.1 ho).2, Finset.mem_univ o⟩
      have huniq : ∀ U ∈ R.powerset, insert none U ∈ P.parts ↔ U = P.part none \ {none} :=
        fun U hUR ↦ ⟨fun hins ↦ by
          have hp := P.part_eq_of_mem hins (Finset.mem_insert_self none U)
          have hnot : none ∉ U := fun hn ↦
            (Finset.mem_erase.1 (Finset.mem_powerset.1 hUR hn)).1 rfl
          ext o; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨fun hoU ↦ ⟨hp ▸ Finset.mem_insert_of_mem hoU,
            fun hm ↦ hnot (hm ▸ hoU)⟩, fun ⟨ho1, ho2⟩ ↦ ?_⟩
          rcases Finset.mem_insert.1 (hp ▸ ho1) with rfl | hoU
          · exact absurd rfl ho2
          · exact hoU,
          fun hEq ↦ hEq ▸ hU ▸ P.part_mem.2 (Finset.mem_univ none)⟩
      rw [← Finset.sum_filter, show R.powerset.filter (fun U ↦ insert none U ∈ P.parts) =
          {P.part none \ {none}} by
        ext U; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ (huniq U h1).1 h2, fun h ↦ h ▸ ⟨hmemR, (huniq _ hmemR).2 rfl⟩⟩,
        Finset.sum_singleton]
    rw [Finset.sum_congr rfl fun P _ ↦ hP P, Finset.sum_comm]; simp only [Finset.sum_filter]
  have hle1 : (∑ U ∈ R.powerset, ∑ P ∈ (Finset.univ : Finset (Finpartition S)).filter
        (insert none U ∈ ·.parts), (#P.parts - 1)!) ≤
      ∑ U ∈ R.powerset, 2 ^ (#Z - #U) * (#Z - #U)! := Finset.sum_le_sum fun U hUR ↦ by
    have hsubS : insert none U ⊆ S := fun _ _ ↦ Finset.mem_univ _
    rw [sum_filter_mem_parts_factorial_ke hsubS (Finset.insert_nonempty none U)]
    have hnot : none ∉ U := fun hn ↦ (Finset.mem_erase.1 (Finset.mem_powerset.1 hUR hn)).1 rfl
    have hleU : #U ≤ #Z := hRcard ▸ Finset.card_le_card (Finset.mem_powerset.1 hUR)
    exact sum_finpartition_factorial_le_ke (#Z - #U) (S \ insert none U) (by
      rw [Finset.card_sdiff_of_subset hsubS, Finset.card_insert_of_notMem hnot,
        show #S = #Z + 1 by simp [S]]; omega)
  have hle2 : (∑ U ∈ R.powerset, 2 ^ (#Z - #U) * (#Z - #U)!) =
      ∑ d ∈ Finset.range (#Z + 1), (#Z).choose d * (2 ^ (#Z - d) * (#Z - d)!) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (#Z + 1)) (g := Finset.card)
      (fun U hU ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
        (hRcard ▸ Finset.card_le_card (Finset.mem_powerset.1 hU))))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.powersetCard_eq_filter,
      Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_powersetCard.1 hU).2],
      Finset.sum_const, Finset.card_powersetCard, hRcard, smul_eq_mul]
  have hle3 : (∑ d ∈ Finset.range (#Z + 1), (#Z).choose d * (2 ^ (#Z - d) * (#Z - d)!)) ≤
      (#Z)! * ∑ d ∈ Finset.range (#Z + 1), 2 ^ (#Z - d) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    calc (#Z).choose d * (2 ^ (#Z - d) * (#Z - d)!)
        = ((#Z).choose d * (#Z - d)!) * 2 ^ (#Z - d) := by ring
      _ ≤ (#Z)! * 2 ^ (#Z - d) := Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos d))).trans_eq
            (Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.1 hd))))
  have h2 : (∑ d ∈ Finset.range (#Z + 1), 2 ^ (#Z - d)) =
      ∑ j ∈ Finset.range (#Z + 1), 2 ^ j := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k ↦ 2 ^ k) (#Z + 1)
  exact hpart.trans_le (hle1.trans (hle2.trans_le (hle3.trans (by
    rw [h2, mul_comm]; exact Nat.mul_le_mul_right _ (sum_pow_two_lt_ke (#Z + 1)).le))))

private lemma sum_finpartition_pred_factorial_mul_card_option_le {β : Type*} [DecidableEq β]
    (Z : Finset β) :
    (∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
        (#P.parts : ℝ) * ((#P.parts - 1)! : ℝ)) ≤
      ((#Z : ℝ) + 1) * ((2 : ℝ) ^ (#Z + 1) * ((#Z)! : ℝ)) := by
  have hpart_le : ∀ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
      (#P.parts : ℝ) ≤ (#Z : ℝ) + 1 := fun P ↦ by
    have hcard : #P.parts ≤ #(Finset.univ : Finset (Option ↥Z)) := by
      simpa only [Finpartition.card_bot] using Finpartition.card_mono (bot_le : ⊥ ≤ P)
    have hcard' : #P.parts ≤ #Z + 1 := by simpa using hcard
    exact_mod_cast hcard'
  calc (∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
          (#P.parts : ℝ) * ((#P.parts - 1)! : ℝ))
      ≤ ∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
          ((#Z : ℝ) + 1) * ((#P.parts - 1)! : ℝ) :=
        Finset.sum_le_sum fun P _ ↦
          mul_le_mul_of_nonneg_right (hpart_le P) (Nat.cast_nonneg _)
    _ = ((#Z : ℝ) + 1) * ∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
          ((#P.parts - 1)! : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((#Z : ℝ) + 1) * ((2 : ℝ) ^ (#Z + 1) * ((#Z)! : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (by exact_mod_cast sum_finpartition_pred_factorial_option_le_ke Z) (by positivity)

private lemma hasDerivAt_noncommProd_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (s : Finset ι) (A : ι → E →L[ℝ] E)
    (hc : (s : Set ι).Pairwise (Function.onFun Commute A)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ s.noncommProd (fun i ↦ NormedSpace.exp (τ • A i))
        (fun _ hi _ hj hij ↦ ((hc hi hj hij).smul_left τ).smul_right τ |>.exp))
      (∑ i ∈ s, A i * s.noncommProd (fun j ↦ NormedSpace.exp (t • A j))
        (fun _ hj _ hk hjk ↦ ((hc hj hk hjk).smul_left t).smul_right t |>.exp)) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasDerivAt_const t 1
  | insert a s ha ih =>
    have hca : ∀ j ∈ s, Commute (A a) (A j) := fun j hj ↦
      hc (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    have hc_s : (s : Set ι).Pairwise (Function.onFun Commute A) :=
      hc.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hprod_eq : (fun τ : ℝ ↦ (insert a s).noncommProd (fun i ↦ NormedSpace.exp (τ • A i))
        (fun i hi j hj hij ↦ ((hc hi hj hij).smul_left τ).smul_right τ |>.exp)) =
        (fun τ : ℝ ↦ NormedSpace.exp (τ • A a)) *
          (fun τ : ℝ ↦ s.noncommProd (fun j ↦ NormedSpace.exp (τ • A j))
            (fun j hj k hk hjk ↦ ((hc_s hj hk hjk).smul_left τ).smul_right τ |>.exp)) :=
      funext fun τ ↦ Finset.noncommProd_insert_of_notMem s a _ _ ha
    have hderiv := (hasDerivAt_exp_smul_const' (A a) t).mul (ih hc_s)
    rw [hprod_eq]
    refine hderiv.congr_deriv ?_
    have hcomm_exp_sum : ∀ i ∈ s,
        Commute (NormedSpace.exp (t • A a)) (A i) := fun i hi ↦
      (((hca i hi).symm.smul_right t).exp_right).symm
    have hins_prod : (insert a s).noncommProd (fun j ↦ NormedSpace.exp (t • A j))
        (fun j hj k hk hjk ↦ ((hc hj hk hjk).smul_left t).smul_right t |>.exp) =
        NormedSpace.exp (t • A a) *
          s.noncommProd (fun j ↦ NormedSpace.exp (t • A j))
            (fun j hj k hk hjk ↦ ((hc_s hj hk hjk).smul_left t).smul_right t |>.exp) :=
      Finset.noncommProd_insert_of_notMem s a (fun j ↦ NormedSpace.exp (t • A j)) _ ha
    rw [Finset.sum_insert ha, hins_prod, mul_assoc (A a), Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ ?_)
    change NormedSpace.exp (t • A a) * (A i * s.noncommProd (fun j ↦ NormedSpace.exp (t • A j))
      (fun j hj k hk hjk ↦ ((hc_s hj hk hjk).smul_left t).smul_right t |>.exp)) =
      A i * (NormedSpace.exp (t • A a) * s.noncommProd (fun j ↦ NormedSpace.exp (t • A j))
        (fun j hj k hk hjk ↦ ((hc_s hj hk hjk).smul_left t).smul_right t |>.exp))
    rw [← mul_assoc (NormedSpace.exp (t • A a)), (hcomm_exp_sum i hi).eq, mul_assoc]

private lemma hasDerivAt_dualCumulant_op (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) (t : ℝ) :
    ∃ D : Lp ℝ 1 (configMeasure μ m) →L[ℝ] Lp ℝ 1 (configMeasure μ m),
      HasDerivAt (fun τ : ℝ ↦ dualCumulant sys ε τ K Z hKZ) D t ∧
      (0 ≤ ε → 0 ≤ t → ‖D‖ ≤ ((#Z : ℝ) + 1) * ((2 : ℝ) ^ (#Z + 1) * ((#Z)! : ℝ)) *
        (((m : ℝ) + 1) ^ 2 *
          (2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
            2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound))) := by
  let A : Finset (Option ↥Z) → Lp ℝ 1 (configMeasure μ m) →L[ℝ] Lp ℝ 1 (configMeasure μ m) :=
    fun B ↦ dualSubsetGenerator sys ε (decluster K B).1 (decluster K B).2
  have hcA : ∀ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
      (P.parts : Set (Finset (Option ↥Z))).Pairwise (Function.onFun Commute A) :=
    fun P _ hB₁ _ hB₂ hne ↦ by
      obtain ⟨htr, hW⟩ := decluster_disjoint hKZ (P.disjoint hB₁ hB₂ hne)
      exact commute_dualSubsetGenerator sys ε htr hW
  let D := ∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
    ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
      ∑ B ∈ P.parts, A B * P.parts.noncommProd (fun C ↦ NormedSpace.exp (t • A C))
        (pairwise_commute_exp_dualDecluster sys ε t hKZ P)
  refine ⟨D, ?_, fun hε ht ↦ ?_⟩
  · have hfn' : (fun τ : ℝ ↦ dualCumulant sys ε τ K Z hKZ) =
        fun τ ↦ ∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
          ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
            P.parts.noncommProd (fun B ↦ NormedSpace.exp (τ • A B))
              (pairwise_commute_exp_dualDecluster sys ε τ hKZ P) := funext fun τ ↦
      dualCumulant_def sys ε τ K Z hKZ
    rw [hfn']
    refine HasDerivAt.fun_sum (u := Finset.univ) fun P _ ↦ ?_
    exact (hasDerivAt_noncommProd_exp P.parts A (hcA P) t).const_smul
      ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ))
  · let M := ((m : ℝ) + 1) ^ 2 *
      (2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
        2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound)
    have hM0 : 0 ≤ M := by positivity
    calc ‖D‖
        ≤ ∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
            ‖((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
              ∑ B ∈ P.parts, A B * P.parts.noncommProd (fun C ↦ NormedSpace.exp (t • A C))
                (pairwise_commute_exp_dualDecluster sys ε t hKZ P)‖ := norm_sum_le _ _
      _ ≤ ∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
            ((#P.parts - 1)! : ℝ) * ((#P.parts : ℝ) * M) := by
          refine Finset.sum_le_sum fun P _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hp : ‖P.parts.noncommProd (fun C ↦ NormedSpace.exp (t • A C))
              (pairwise_commute_exp_dualDecluster sys ε t hKZ P)‖ ≤ 1 :=
            P.parts.noncommProd_induction _ _ (fun T ↦ ‖T‖ ≤ 1)
              (fun X Y hX hY ↦ (ContinuousLinearMap.opNorm_comp_le X Y).trans
                ((mul_le_mul hX hY (norm_nonneg Y) zero_le_one).trans_eq (one_mul 1)))
              ContinuousLinearMap.norm_id_le fun B _ ↦ norm_exp_dualSubsetGenerator_le sys hε ht _ _
          refine (norm_sum_le P.parts _).trans ?_
          refine (Finset.sum_le_sum fun B _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul (norm_dualSubsetGenerator_le_sq sys ε _ _) hp
              (norm_nonneg _) hM0).trans_eq (mul_one M))
      _ = (∑ P : Finpartition (Finset.univ : Finset (Option ↥Z)),
            (#P.parts : ℝ) * ((#P.parts - 1)! : ℝ)) * M := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun P _ ↦ by ring
      _ ≤ ((#Z : ℝ) + 1) * ((2 : ℝ) ^ (#Z + 1) * ((#Z)! : ℝ)) * M :=
          mul_le_mul_of_nonneg_right (sum_finpartition_pred_factorial_mul_card_option_le Z) hM0

private lemma hasDerivAt_evolvedReducedSectorStep (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (s n : ℕ) (f : StateSector Ω μ (s + n)) (t : ℝ) :
    ∃ v : StateSector Ω μ s,
      HasDerivAt (fun τ : ℝ ↦ evolvedReducedSectorStep sys ε τ s n f) v t ∧
      (0 ≤ ε → 0 ≤ t → ‖v‖ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 1) *
        (((s + n : ℕ) : ℝ) + 1) ^ 2 *
        (2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
          2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound) * ‖f‖) := by
  obtain ⟨D, hD, hD_bd⟩ := hasDerivAt_dualCumulant_op sys ε (castAddFinset s n)
    (castAddCompl s n) disjoint_sdiff_self_right t
  have hDF := hD.clm_apply (hasDerivAt_const t f.1)
  rw [ContinuousLinearMap.map_zero, add_zero] at hDF
  have hMarg := ((marginalizeEnvTailLp μ s n).hasFDerivAt.comp_hasDerivAt t hDF).const_smul
    (1 / (n ! : ℝ))
  have hm_mem : (1 / (n ! : ℝ)) • marginalizeEnvTailLp μ s n (D f.1) ∈
      stateSectorSubmodule Ω μ s := by
    have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ • ((evolvedReducedSectorStep sys ε (t + h) s n f).1 -
        (evolvedReducedSectorStep sys ε t s n f).1)) (𝓝[≠] 0)
        (𝓝 ((1 / (n ! : ℝ)) • marginalizeEnvTailLp μ s n (D f.1))) := by
      have hMarg_eq : HasDerivAt (fun τ : ℝ ↦ (evolvedReducedSectorStep sys ε τ s n f).1)
          ((1 / (n ! : ℝ)) • marginalizeEnvTailLp μ s n (D f.1)) t :=
        hMarg.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
          coe_evolvedReducedSectorStep_apply sys ε τ s n f)
      exact hMarg_eq.tendsto_slope_zero
    have hmem_slope : ∀ h : ℝ, h⁻¹ • ((evolvedReducedSectorStep sys ε (t + h) s n f).1 -
        (evolvedReducedSectorStep sys ε t s n f).1) ∈ stateSectorSubmodule Ω μ s := fun h ↦
      (stateSectorSubmodule Ω μ s).smul_mem h⁻¹
        ((stateSectorSubmodule Ω μ s).sub_mem
          (evolvedReducedSectorStep sys ε (t + h) s n f).2
          (evolvedReducedSectorStep sys ε t s n f).2)
    exact (isClosed_stateSectorSubmodule Ω μ s).mem_of_tendsto hlim
      (Eventually.of_forall hmem_slope)
  let v : StateSector Ω μ s :=
    ⟨(1 / (n ! : ℝ)) • marginalizeEnvTailLp μ s n (D f.1), hm_mem⟩
  refine ⟨v, ?_, fun hε ht ↦ ?_⟩
  · have hnorm : ∀ τ, ‖evolvedReducedSectorStep sys ε τ s n f -
        evolvedReducedSectorStep sys ε t s n f - (τ - t) • v‖ =
        ‖(evolvedReducedSectorStep sys ε τ s n f).1 -
          (evolvedReducedSectorStep sys ε t s n f).1 - (τ - t) • v.1‖ := fun _ ↦ rfl
    rw [hasDerivAt_iff_tendsto]; simp_rw [hnorm]
    have hMarg_eq : HasDerivAt (fun τ : ℝ ↦ (evolvedReducedSectorStep sys ε τ s n f).1) v.1 t :=
      hMarg.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
        coe_evolvedReducedSectorStep_apply sys ε τ s n f)
    exact hasDerivAt_iff_tendsto.1 hMarg_eq
  · change ‖(1 / (n ! : ℝ)) • marginalizeEnvTailLp μ s n (D f.1)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖marginalizeEnvTailLp μ s n (D f.1)‖ ≤ ‖D‖ * ‖f‖ :=
      (norm_marginalizeEnvTailLp_apply_le μ _).trans (D.le_opNorm f.1)
    have hD1 := hD_bd hε ht
    rw [card_castAddCompl] at hD1
    have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    calc (1 / (n ! : ℝ)) * ‖marginalizeEnvTailLp μ s n (D f.1)‖
        ≤ (1 / (n ! : ℝ)) * (‖D‖ * ‖f‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 / (n ! : ℝ)) * ((((n : ℝ) + 1) * ((2 : ℝ) ^ (n + 1) * ((n ! : ℝ))) *
            ((((s + n : ℕ) : ℝ) + 1) ^ 2 *
              (2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
                2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound))) * ‖f‖) := by
          gcongr
      _ = ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 1) * (((s + n : ℕ) : ℝ) + 1) ^ 2 *
            (2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
              2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound) * ‖f‖ := by
          field_simp [hfact]

private lemma continuous_evolvedReducedSectorStep (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (s n : ℕ) (f : StateSector Ω μ (s + n)) :
    Continuous fun τ : ℝ ↦ evolvedReducedSectorStep sys ε τ s n f :=
  continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_evolvedReducedSectorStep sys ε s n f t).choose_spec.1.continuousAt

private lemma sectorPairing_fokkerPlanckRhs (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (b : ObservableSector Ω 0) (f₁₀ : StateSector Ω μ 0) (f₁₁ : StateSector Ω μ 1) :
    sectorPairing μ b (fokkerPlanckRhs sys ε f₁₀ f₁₁) =
      sectorPairing μ (twoBodyObsGenerator sys ε 0 b) f₁₀ +
        ε * sectorPairing μ
          ⟨obsIntOp sys 0 (omitEnvCLM 0 b.1), by
            rw [mem_observableSectorSubmodule, isEnvSymmetric_iff]
            intro σ x
            have hσ : ∀ i : Fin 1, σ i = i := fun i ↦ by omega
            have hpx : permuteEnv σ x = x := by ext <;> simp [permuteEnv_apply, hσ]
            rw [hpx]⟩ f₁₁ := by
  rw [fokkerPlanckRhs_def, sectorPairing_add_right, sectorPairing_smul_right]
  congr 1
  · rw [sectorPairing_def, sectorPairing_def, coe_twoBodyDualGenerator_apply,
      coe_twoBodyObsGenerator_apply]
    exact (integral_obsSubsetGenerator_mul_eq sys ε true Finset.univ b.1 f₁₀.1).symm
  · congr 1
    rw [sectorPairing_def, sectorPairing_def, coe_fokkerPlanckCollisionOp_apply]
    have hK : #(Finset.image (Fin.castAdd 1) (Finset.univ : Finset (Fin 0))) = 0 :=
      card_image_castAdd 0 1
    have hlift : liftEnvSubsetCLM (Finset.image (Fin.castAdd 1) Finset.univ) (hK.symm ▸ b.1) =
        omitEnvCLM (0 : Fin 1) b.1 := by
      ext x
      have hemb : ⇑((Finset.image (Fin.castAdd 1) (Finset.univ : Finset (Fin 0))).orderEmbOfFin
          hK) = Fin.castAdd 1 := (Finset.orderEmbOfFin_unique hK
        (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) fun i ↦ Fin.elim0 i).symm
      change liftEnvSubsetCLM (Finset.image (Fin.castAdd 1) Finset.univ) (hK.symm ▸ b.1) x = _
      have heq : ∀ {m : ℕ} (hm : #(Finset.image (Fin.castAdd 1) (Finset.univ : Finset (Fin 0))) =
          m) (g : BoundedBorelMap (Config Ω m) ℝ),
          liftEnvSubsetCLM (Finset.image (Fin.castAdd 1) Finset.univ) (hm.symm ▸ g) x =
            g (x.1, fun i ↦ x.2 ((Finset.image (Fin.castAdd 1) Finset.univ).orderEmbOfFin hm i)) :=
        by intro _ hm g; subst hm; simp [liftEnvSubsetCLM_apply, restrictEnv_apply]
      rw [heq hK b.1, hemb, omitEnvCLM_apply, omitEnv_apply]
      exact congrArg b.1 (Prod.ext rfl (funext fun i ↦ Fin.elim0 i))
    rw [← integral_liftEnvSubsetCLM_castAdd_mul μ b.1 (dualIntOp (n := 1) sys 0 f₁₁.1) hK,
      hlift, ← integral_obsIntOp_mul_eq sys 0]

private lemma summable_two_of_cube {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h_sum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * a m) :
    Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * a m :=
  Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (ha m)) (fun m ↦ by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1m : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
    calc (2 : ℝ) ^ (m + 1) * a m = 1 * ((2 : ℝ) ^ (m + 1) * a m) := (one_mul _).symm
      _ ≤ ((m : ℝ) + 1) ^ 3 * ((2 : ℝ) ^ (m + 1) * a m) :=
          mul_le_mul_of_nonneg_right h1m (mul_nonneg (by positivity) (ha m))
      _ = ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * a m := by ring) h_sum

private lemma summable_shift_two_ke {a : ℕ → ℝ}
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * a n) (s : ℕ) :
    Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * a (s + n) := by
  refine (((summable_nat_add_iff s).2 h_sum).mul_left ((2 : ℝ)⁻¹ ^ s)).congr fun n ↦ ?_
  rw [inv_pow, Nat.add_comm n s, show s + n + 1 = s + (n + 1) by omega, pow_add]
  field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]

private lemma commute_clm_exp_smul_ke {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (t : ℝ) :
    Commute L (NormedSpace.exp (t • L)) :=
  ((Commute.refl L).smul_right t).exp_right

private lemma dualBBGKYGenerator_evolveReducedSector_eq (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (B₀ : ∀ n, ObservableSector Ω n) (s : ℕ) :
    dualBBGKYGenerator sys ε (evolveReducedSector sys ε t B₀) s =
      evolveReducedSector sys ε t (dualBBGKYGenerator sys ε B₀) s := by
  have hev : evolveReducedSector sys ε t B₀ = reducedObsTerm (fun m ↦
      evolveObservableSector sys.toManyBody ε m t (unreducedObsTerm B₀ m)) :=
    funext (evolveReducedSector_eq_reducedObsTerm sys ε t B₀)
  rw [hev, ← reducedObsTerm_twoBodyObsGenerator,
    evolveReducedSector_eq_reducedObsTerm sys ε t (dualBBGKYGenerator sys ε B₀) s]
  congr 1; ext1 m
  let L : ObservableSector Ω m →L[ℝ] ObservableSector Ω m :=
    manyBodyObsGenerator sys.toManyBody ε m
  have hcomm : Commute L (NormedSpace.exp (t • L)) := commute_clm_exp_smul_ke L t
  have hexp_comm : L (NormedSpace.exp (t • L) (unreducedObsTerm B₀ m)) =
      NormedSpace.exp (t • L) (L (unreducedObsTerm B₀ m)) := by
    have hmul : L * NormedSpace.exp (t • L) = NormedSpace.exp (t • L) * L := hcomm.eq
    exact ContinuousLinearMap.ext_iff.1 hmul (unreducedObsTerm B₀ m)
  rw [twoBodyObsGenerator_eq_manyBody, unreducedObsTerm_dualBBGKYGenerator,
    twoBodyObsGenerator_eq_manyBody, evolveObservableSector_def]
  exact hexp_comm

private lemma norm_obsIntOp_le_ke {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    ‖obsIntOp sys i‖ ≤ 2 * max sys.rateIntBound 0 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦
    (BoundedBorelMap.norm_le (by positivity)).2 fun x ↦ ?_
  rw [obsIntOp_apply, Real.norm_eq_abs, abs_mul]
  have ha : |sys.rateInt x.1 (x.2 i)| ≤ max sys.rateIntBound 0 := by
    rw [abs_of_nonneg (sys.rateInt_nonneg _ _)]
    exact (sys.rateInt_le _ _).trans (le_max_left _ _)
  have hgain : |∫ v, sys.kernelInt v x.1 (x.2 i) * b (v, x.2) ∂μ| ≤ ‖b‖ := by
    have hkint : Integrable (fun v ↦ sys.kernelInt v x.1 (x.2 i)) μ := by
      by_contra hnot; linarith [integral_undef hnot, sys.integral_kernelInt x.1 (x.2 i)]
    calc |∫ v, sys.kernelInt v x.1 (x.2 i) * b (v, x.2) ∂μ|
        ≤ ∫ v, ‖sys.kernelInt v x.1 (x.2 i) * b (v, x.2)‖ ∂μ :=
          norm_integral_le_integral_norm (fun v ↦ sys.kernelInt v x.1 (x.2 i) * b (v, x.2))
      _ ≤ ∫ v, ‖b‖ * sys.kernelInt v x.1 (x.2 i) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hkint.const_mul ‖b‖) (Eventually.of_forall fun v ↦ ?_)
          dsimp only; rw [norm_mul, Real.norm_eq_abs,
            abs_of_nonneg (sys.kernelInt_nonneg v _ _), mul_comm ‖b‖]
          exact mul_le_mul_of_nonneg_left (BoundedBorelMap.norm_coe_le_norm b _)
            (sys.kernelInt_nonneg v _ _)
      _ = ‖b‖ := by rw [integral_const_mul, sys.integral_kernelInt, mul_one]
  have hdiff : |(∫ v, sys.kernelInt v x.1 (x.2 i) * b (v, x.2) ∂μ) - b x| ≤ 2 * ‖b‖ :=
    (abs_sub _ _).trans ((add_le_add hgain (BoundedBorelMap.norm_coe_le_norm b x)).trans_eq
      (two_mul ‖b‖).symm)
  calc |sys.rateInt x.1 (x.2 i)| * |(∫ v, sys.kernelInt v x.1 (x.2 i) * b (v, x.2) ∂μ) - b x|
      ≤ max sys.rateIntBound 0 * (2 * ‖b‖) :=
        mul_le_mul ha hdiff (abs_nonneg _) (le_max_right _ _)
    _ = 2 * max sys.rateIntBound 0 * ‖b‖ := by ring

private lemma norm_dualBBGKYGenerator_tracerOnly_one_le (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (b : ObservableSector Ω 0) :
    ‖dualBBGKYGenerator sys ε
        (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term 1‖ ≤
      |ε| * (2 * max sys.rateIntBound 0) * ‖b‖ := by
  have h1 : ‖(dualBBGKYGenerator sys ε
        (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term 1).1‖ =
      ‖ε • obsIntOp sys 0 (omitEnvCLM 0 b.1)‖ := by
    rw [coe_dualBBGKYGenerator_tracerOnly_one]
  have homit : ‖omitEnvCLM (Ω := Ω) (0 : Fin 1) b.1‖ ≤ ‖b‖ := by
    have hL : ‖omitEnvCLM (Ω := Ω) (0 : Fin 1)‖ ≤ 1 := by
      rw [omitEnvCLM_def]; exact BoundedBorelMap.norm_compL_le _ _
    exact ((omitEnvCLM (Ω := Ω) (0 : Fin 1)).le_opNorm b.1).trans
      ((mul_le_mul_of_nonneg_right hL (norm_nonneg b.1)).trans_eq (one_mul _))
  change ‖(dualBBGKYGenerator sys ε
    (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term 1).1‖ ≤ _
  rw [h1, norm_smul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
  exact ((obsIntOp sys 0).le_opNorm _).trans
    (mul_le_mul (norm_obsIntOp_le_ke sys 0) homit (norm_nonneg _) (by positivity))

private lemma norm_twoBodyObsGenerator_zero_le (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (b : ObservableSector Ω 0) :
    ‖twoBodyObsGenerator sys ε 0 b‖ ≤ 2 * max sys.rateTracerBound 0 * ‖b‖ := by
  change ‖(twoBodyObsGenerator sys ε 0 b).1‖ ≤ 2 * max sys.rateTracerBound 0 * ‖b‖
  refine (BoundedBorelMap.norm_le (by positivity)).2 fun x ↦ ?_
  rw [coe_twoBodyObsGenerator_apply, obsSubsetGenerator_def]
  simp only [↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, add_apply, smul_apply,
    zero_apply, BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply,
    BoundedBorelMap.zero_apply, smul_eq_mul, mul_zero, add_zero]
  rw [obsTracerOp_apply, Real.norm_eq_abs, abs_mul]
  have ha : |sys.rateTracer x.1| ≤ max sys.rateTracerBound 0 := by
    rw [abs_of_nonneg (sys.rateTracer_nonneg _)]
    exact (sys.rateTracer_le _).trans (le_max_left _ _)
  have hgain : |∫ v, sys.kernelTracer v x.1 * b.1 (v, x.2) ∂μ| ≤ ‖b‖ := by
    have hkint : Integrable (fun v ↦ sys.kernelTracer v x.1) μ := by
      by_contra hnot; linarith [integral_undef hnot, sys.integral_kernelTracer x.1]
    calc |∫ v, sys.kernelTracer v x.1 * b.1 (v, x.2) ∂μ|
        ≤ ∫ v, ‖sys.kernelTracer v x.1 * b.1 (v, x.2)‖ ∂μ :=
          norm_integral_le_integral_norm (fun v ↦ sys.kernelTracer v x.1 * b.1 (v, x.2))
      _ ≤ ∫ v, ‖b‖ * sys.kernelTracer v x.1 ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hkint.const_mul ‖b‖) (Eventually.of_forall fun v ↦ ?_)
          dsimp only; rw [norm_mul, Real.norm_eq_abs,
            abs_of_nonneg (sys.kernelTracer_nonneg v _), mul_comm ‖b‖]
          exact mul_le_mul_of_nonneg_left (BoundedBorelMap.norm_coe_le_norm b.1 _)
            (sys.kernelTracer_nonneg v _)
      _ = ‖b‖ := by rw [integral_const_mul, sys.integral_kernelTracer, mul_one]
  have hdiff : |(∫ v, sys.kernelTracer v x.1 * b.1 (v, x.2) ∂μ) - b.1 x| ≤ 2 * ‖b‖ :=
    (abs_sub _ _).trans ((add_le_add hgain (BoundedBorelMap.norm_coe_le_norm b.1 x)).trans_eq
      (two_mul ‖b‖).symm)
  calc |sys.rateTracer x.1| * |(∫ v, sys.kernelTracer v x.1 * b.1 (v, x.2) ∂μ) - b.1 x|
      ≤ max sys.rateTracerBound 0 * (2 * ‖b‖) :=
        mul_le_mul ha hdiff (abs_nonneg _) (le_max_right _ _)
    _ = 2 * max sys.rateTracerBound 0 * ‖b‖ := by ring

private noncomputable def dualTracerOnlyGenSeq (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (b : ObservableSector Ω 0) : ObservableSeq Ω 1 zero_lt_one where
  term := dualBBGKYGenerator sys ε
    (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term
  bddAbove := by
    refine ⟨max (2 * max sys.rateTracerBound 0 * ‖b‖)
      (|ε| * (2 * max sys.rateIntBound 0) * ‖b‖), ?_⟩
    rintro _ ⟨r, rfl⟩
    rcases r with _ | _ | r
    · simp only [one_pow, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        dualBBGKYGenerator_tracerOnly_zero]
      exact (norm_twoBodyObsGenerator_zero_le sys ε b).trans (le_max_left _ _)
    · simp only [Nat.zero_add, one_pow, Nat.factorial_one, Nat.cast_one, div_one, one_mul]
      exact (norm_dualBBGKYGenerator_tracerOnly_one_le sys ε b).trans (le_max_right _ _)
    · simp only [dualBBGKYGenerator_tracerOnly_add_two, norm_zero, mul_zero]
      exact le_max_of_le_left (by positivity)

private lemma hasDerivAt_obs_pairing_evolvedReducedSector_zero (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * ‖F₀ m‖)
    (b : ObservableSector Ω 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ ∑' s : ℕ, (1 / (s ! : ℝ)) *
        sectorPairing μ (evolveReducedSector sys ε τ
          (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term s) (F₀ s))
      (sectorPairing μ b (fokkerPlanckRhs sys ε
        (evolvedReducedSector sys ε t F₀ 0) (evolvedReducedSector sys ε t F₀ 1))) t := by
  let B₀ : ObservableSeq Ω 1 zero_lt_one :=
    tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b
  let G₀ : ObservableSeq Ω 1 zero_lt_one := dualTracerOnlyGenSeq sys ε b
  let g : ℕ → ℝ → ℝ := fun s τ ↦ (1 / (s ! : ℝ)) *
    sectorPairing μ (evolveReducedSector sys ε τ B₀.term s) (F₀ s)
  let g' : ℕ → ℝ → ℝ := fun s τ ↦ (1 / (s ! : ℝ)) *
    sectorPairing μ (evolveReducedSector sys ε τ G₀.term s) (F₀ s)
  let u : ℕ → ℝ := fun s ↦ Real.exp 2 * G₀.norm * ‖F₀ s‖
  have hu : Summable u := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h_sum).mul_left
      (Real.exp 2 * G₀.norm)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    exact (one_mul ‖F₀ m‖).symm.trans_le (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hg : ∀ s : ℕ, ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt (g s) (g' s τ) τ := fun s τ _ ↦ by
    let pairF : ObservableSector Ω s →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun o ↦ (1 / (s ! : ℝ)) * sectorPairing μ o (F₀ s)
        map_add' := fun o₁ o₂ ↦ by rw [sectorPairing_add_left, mul_add]
        map_smul' := fun r o ↦ by
          rw [RingHom.id_apply, smul_eq_mul, sectorPairing_smul_left]; ring }
      ((1 / (s ! : ℝ)) * ‖F₀ s‖) fun o ↦ by
        change ‖(1 / (s ! : ℝ)) * sectorPairing μ o (F₀ s)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (abs_sectorPairing_le μ o (F₀ s)) (by positivity)).trans_eq
          (by ring)
    have hder := pairF.hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_evolveReducedSector sys ε B₀.term s τ)
    change HasDerivAt (fun x ↦ pairF (evolveReducedSector sys ε x B₀.term s)) (g' s τ) τ
    refine hder.congr_deriv ?_
    change (1 / (s ! : ℝ)) * sectorPairing μ
        (dualBBGKYGenerator sys ε (evolveReducedSector sys ε τ B₀.term) s) (F₀ s) = g' s τ
    rw [dualBBGKYGenerator_evolveReducedSector_eq]; rfl
  have hg' : ∀ s : ℕ, ∀ τ ∈ Set.Ioi (0 : ℝ), ‖g' s τ‖ ≤ u s := fun s τ hτ ↦ by
    let t₀ : ℝ≥0 := ⟨τ, le_of_lt hτ⟩
    have hbd : (evolveReducedSeq sys hε t₀ G₀).norm ≤ Real.exp 2 * G₀.norm := by
      simpa only [mul_one] using norm_evolveReducedSeq_le sys hε t₀ G₀
    have hw : (1 ^ s / (s ! : ℝ)) * ‖evolveReducedSector sys ε τ G₀.term s‖ ≤
        (evolveReducedSeq sys hε t₀ G₀).norm := by
      have hw1 := (evolveReducedSeq sys hε t₀ G₀).weight_mul_term_norm_le s
      have hterm_eq : (evolveReducedSeq sys hε t₀ G₀).term s =
          evolveReducedSector sys ε τ G₀.term s :=
        evolveReducedSeq_term sys hε t₀ G₀ s
      exact hterm_eq ▸ hw1
    have hterm : (1 / (s ! : ℝ)) * ‖evolveReducedSector sys ε τ G₀.term s‖ ≤
        Real.exp 2 * G₀.norm := by
      simpa only [one_pow] using hw.trans hbd
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (s ! : ℝ))]
    calc (1 / (s ! : ℝ)) * |sectorPairing μ (evolveReducedSector sys ε τ G₀.term s) (F₀ s)|
        ≤ (1 / (s ! : ℝ)) * (‖evolveReducedSector sys ε τ G₀.term s‖ * ‖F₀ s‖) :=
          mul_le_mul_of_nonneg_left (abs_sectorPairing_le μ _ _) (by positivity)
      _ = ((1 / (s ! : ℝ)) * ‖evolveReducedSector sys ε τ G₀.term s‖) * ‖F₀ s‖ := by ring
      _ ≤ (Real.exp 2 * G₀.norm) * ‖F₀ s‖ := mul_le_mul_of_nonneg_right hterm (norm_nonneg _)
      _ = u s := rfl
  have hg0 : Summable fun s : ℕ ↦ g s (1 : ℝ) := by
    let B₁ := evolveReducedSeq sys hε (1 : ℝ≥0) B₀
    have hF_sum : Summable fun s : ℕ ↦ Real.exp 2 * B₀.norm * ‖F₀ s‖ :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := one_le_pow₀ (by norm_num)
        exact (one_mul ‖F₀ s‖).symm.trans_le (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
        h_sum).mul_left (Real.exp 2 * B₀.norm)
    refine Summable.of_norm_bounded hF_sum fun s ↦ ?_
    have hw : (1 / (s ! : ℝ)) * ‖evolveReducedSector sys ε 1 B₀.term s‖ ≤
        Real.exp 2 * B₀.norm := by
      have hw0 : (1 ^ s / (s ! : ℝ)) * ‖B₁.term s‖ ≤ B₁.norm := B₁.weight_mul_term_norm_le s
      have hterm_eq : B₁.term s = evolveReducedSector sys ε 1 B₀.term s :=
        evolveReducedSeq_term sys hε (1 : ℝ≥0) B₀ s
      have hbd1 : B₁.norm ≤ Real.exp 2 * B₀.norm := by
        simpa only [mul_one] using norm_evolveReducedSeq_le sys hε (1 : ℝ≥0) B₀
      rw [one_pow, hterm_eq] at hw0
      exact hw0.trans hbd1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (s ! : ℝ))]
    calc (1 / (s ! : ℝ)) * |sectorPairing μ (evolveReducedSector sys ε 1 B₀.term s) (F₀ s)|
        ≤ (1 / (s ! : ℝ)) * (‖evolveReducedSector sys ε 1 B₀.term s‖ * ‖F₀ s‖) :=
          mul_le_mul_of_nonneg_left (abs_sectorPairing_le μ _ _) (by positivity)
      _ = ((1 / (s ! : ℝ)) * ‖evolveReducedSector sys ε 1 B₀.term s‖) * ‖F₀ s‖ := by ring
      _ ≤ Real.exp 2 * B₀.norm * ‖F₀ s‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have htsum := hasDerivAt_tsum_of_isPreconnected (y₀ := (1 : ℝ)) hu isOpen_Ioi isPreconnected_Ioi
    hg hg' (Set.mem_Ioi.2 zero_lt_one) hg0 (Set.mem_Ioi.2 ht)
  refine htsum.congr_deriv ?_
  let tnn : ℝ≥0 := ⟨t, ht.le⟩
  have heval : (∑' s : ℕ, g' s t) =
      ∑' s : ℕ, (1 / (s ! : ℝ)) *
        sectorPairing μ ((evolveReducedSeq sys hε tnn G₀).term s) (F₀ s) :=
    tsum_congr fun s ↦ by rw [evolveReducedSeq_term]; rfl
  rw [heval, seqPairing_evolveReducedSeq_of_finiteSupport sys hε tnn G₀ 2
    (fun r hr ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; exact
      dualBBGKYGenerator_tracerOnly_add_two sys ε b k) F₀ h_sum,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.factorial_one, G₀,
    dualTracerOnlyGenSeq, dualBBGKYGenerator_tracerOnly_zero]
  change sectorPairing μ (twoBodyObsGenerator sys ε 0 b) (evolvedReducedSector sys ε t F₀ 0) +
      sectorPairing μ (dualBBGKYGenerator sys ε B₀.term 1) (evolvedReducedSector sys ε t F₀ 1) = _
  rw [sectorPairing_fokkerPlanckRhs]
  congr 1
  have hb1 : dualBBGKYGenerator sys ε B₀.term 1 =
      ε • ⟨obsIntOp sys 0 (omitEnvCLM 0 b.1), by
        rw [mem_observableSectorSubmodule, isEnvSymmetric_iff]
        intro σ x
        have hσ : ∀ i : Fin 1, σ i = i := fun i ↦ by omega
        have hpx : permuteEnv σ x = x := by ext <;> simp [permuteEnv_apply, hσ]
        rw [hpx]⟩ :=
    Subtype.ext (coe_dualBBGKYGenerator_tracerOnly_one sys ε b)
  rw [hb1, sectorPairing_smul_left]

private lemma summable_evolvedReducedSectorStep_deriv_bound (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (s : ℕ) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * ‖F₀ m‖) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 1) *
      (((s + n : ℕ) : ℝ) + 1) ^ 2 *
      (2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
        2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound) * ‖F₀ (s + n)‖ := by
  let C : ℝ := 2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
    2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound
  have hshift := ((summable_nat_add_iff s).2 h_sum).mul_left (C * ((2 : ℝ)⁻¹ ^ s))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hshift
  have hns : (n : ℝ) + 1 ≤ ((n + s : ℕ) : ℝ) + 1 := by
    have : n ≤ n + s := Nat.le_add_right n s; exact_mod_cast Nat.succ_le_succ this
  have hsn : (((s + n : ℕ) : ℝ) + 1) ^ 2 = (((n + s : ℕ) : ℝ) + 1) ^ 2 := by
    rw [Nat.add_comm s n]
  have hcube : ((n : ℝ) + 1) * (((n + s : ℕ) : ℝ) + 1) ^ 2 ≤
      (((n + s : ℕ) : ℝ) + 1) ^ 3 := by
    calc ((n : ℝ) + 1) * (((n + s : ℕ) : ℝ) + 1) ^ 2
        ≤ (((n + s : ℕ) : ℝ) + 1) * (((n + s : ℕ) : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hns (by positivity)
      _ = (((n + s : ℕ) : ℝ) + 1) ^ 3 := by ring
  calc ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 1) * (((s + n : ℕ) : ℝ) + 1) ^ 2 * C * ‖F₀ (s + n)‖
      = C * (2 : ℝ)⁻¹ ^ s *
          (((n : ℝ) + 1) * (((n + s : ℕ) : ℝ) + 1) ^ 2 *
            ((2 : ℝ) ^ s * (2 : ℝ) ^ (n + 1)) * ‖F₀ (s + n)‖) := by
        rw [hsn, inv_pow]; field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]
    _ ≤ C * (2 : ℝ)⁻¹ ^ s *
          ((((n + s : ℕ) : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (n + s + 1) * ‖F₀ (n + s)‖) := by
        have hpow : (2 : ℝ) ^ s * (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + s + 1) := by
          rw [← pow_add, show s + (n + 1) = n + s + 1 by omega]
        rw [hpow, Nat.add_comm s n]
        gcongr

/-- Continuity in time `t ∈ [0, ∞)` of each sector `evolvedReducedSector sys ε t F₀ s` under
`2 ^ (m + 1) ‖F₀ m‖` summability. -/
theorem continuousOn_evolvedReducedSector (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε)
    (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * ‖F₀ m‖) (s : ℕ) :
    ContinuousOn (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ s) (Set.Ici 0) := by
  have hfn : (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ s) =
      fun τ ↦ ∑' n : ℕ, evolvedReducedSectorStep sys ε τ s n (F₀ (s + n)) :=
    funext fun τ ↦ evolvedReducedSector_def sys ε τ F₀ s
  rw [hfn]
  exact continuousOn_tsum
    (fun n ↦ (continuous_evolvedReducedSectorStep sys ε s n (F₀ (s + n))).continuousOn)
    (summable_shift_two_ke h_sum s) fun n τ hτ ↦
      ((evolvedReducedSectorStep sys ε τ s n).le_opNorm (F₀ (s + n))).trans
        (mul_le_mul_of_nonneg_right
          (norm_evolvedReducedSectorStep_le sys hε hτ s n) (norm_nonneg _))

/-- Strong `L^1_{1+0}` differentiability on `(0, ∞)` of `t ↦ evolvedReducedSector sys ε t F₀ 0`,
solving the generalized Fokker-Planck kinetic equation. -/
theorem hasDerivAt_evolvedReducedSector_zero (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε)
    (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * ‖F₀ m‖)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ 0)
      (fokkerPlanckRhs sys ε (evolvedReducedSector sys ε t F₀ 0)
        (evolvedReducedSector sys ε t F₀ 1)) t := by
  have h2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * ‖F₀ m‖ :=
    summable_two_of_cube (fun _ ↦ norm_nonneg _) h_sum
  let g : ℕ → ℝ → StateSector Ω μ 0 :=
    fun n τ ↦ evolvedReducedSectorStep sys ε τ 0 n (F₀ (0 + n))
  let g' : ℕ → ℝ → StateSector Ω μ 0 := fun n τ ↦
    (hasDerivAt_evolvedReducedSectorStep sys ε 0 n (F₀ (0 + n)) τ).choose
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 1) *
    (((0 + n : ℕ) : ℝ) + 1) ^ 2 *
    (2 * max 0 sys.rateTracerBound + |ε| * (2 * max 0 sys.rateIntBound) +
      2 * max 0 sys.rateEnv1Bound + 2 * max 0 sys.rateEnv2Bound) * ‖F₀ (0 + n)‖
  have hu : Summable u := summable_evolvedReducedSectorStep_deriv_bound sys ε 0 F₀ h_sum
  have hg : ∀ n τ, τ ∈ Set.Ioi (0 : ℝ) → HasDerivAt (g n) (g' n τ) τ := fun n τ _ ↦
    (hasDerivAt_evolvedReducedSectorStep sys ε 0 n (F₀ (0 + n)) τ).choose_spec.1
  have hg' : ∀ n τ, τ ∈ Set.Ioi (0 : ℝ) → ‖g' n τ‖ ≤ u n := fun n τ hτ ↦
    (hasDerivAt_evolvedReducedSectorStep sys ε 0 n (F₀ (0 + n)) τ).choose_spec.2 hε hτ.le
  have hg0 : Summable fun n : ℕ ↦ g n 1 :=
    summable_evolvedReducedSector_terms sys hε zero_le_one F₀ 0 (summable_shift_two_ke h2 0)
  have hfn : (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ 0) = fun τ ↦ ∑' n : ℕ, g n τ :=
    funext fun τ ↦ evolvedReducedSector_def sys ε τ F₀ 0
  have hstrong : HasDerivAt (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ 0)
      (∑' n : ℕ, g' n t) t := by
    rw [hfn]
    exact hasDerivAt_tsum_of_isPreconnected (y₀ := (1 : ℝ)) hu isOpen_Ioi isPreconnected_Ioi
      hg hg' (Set.mem_Ioi.2 zero_lt_one) hg0 (Set.mem_Ioi.2 ht)
  let F_deriv : StateSector Ω μ 0 := ∑' n : ℕ, g' n t
  let F_rhs : StateSector Ω μ 0 := fokkerPlanckRhs sys ε
    (evolvedReducedSector sys ε t F₀ 0) (evolvedReducedSector sys ε t F₀ 1)
  have heq_val : F_deriv = F_rhs := by
    apply Subtype.ext
    refine eq_of_forall_integral_boundedBorelMap_mul_eq fun b0 ↦ ?_
    let b : ObservableSector Ω 0 := ⟨b0, by
      rw [mem_observableSectorSubmodule]; exact isEnvSymmetric_zero_sector b0⟩
    have hweak1 : HasDerivAt (fun τ : ℝ ↦ sectorPairing μ b (evolvedReducedSector sys ε τ F₀ 0))
        (sectorPairing μ b F_deriv) t := by
      let pairS : StateSector Ω μ 0 →L[ℝ] ℝ := LinearMap.mkContinuous
        { toFun := fun f ↦ sectorPairing μ b f
          map_add' := fun f₁ f₂ ↦ sectorPairing_add_right μ b f₁ f₂
          map_smul' := fun r f ↦ by
            rw [RingHom.id_apply, smul_eq_mul]; exact sectorPairing_smul_right μ r b f }
        ‖b‖ fun f ↦ by
          change ‖sectorPairing μ b f‖ ≤ ‖b‖ * ‖f‖
          rw [Real.norm_eq_abs]; exact abs_sectorPairing_le μ b f
      exact pairS.hasFDerivAt.comp_hasDerivAt t hstrong
    have hweak_eq : (fun τ : ℝ ↦ sectorPairing μ b (evolvedReducedSector sys ε τ F₀ 0)) =ᶠ[𝓝 t]
        fun τ : ℝ ↦ ∑' s : ℕ, (1 / (s ! : ℝ)) *
          sectorPairing μ (evolveReducedSector sys ε τ
            (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term s) (F₀ s) := by
      filter_upwards [eventually_gt_nhds ht] with τ hτ
      let tnn : ℝ≥0 := ⟨τ, hτ.le⟩
      have hdu := seqPairing_evolveReducedSeq_of_finiteSupport sys hε tnn
        (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b) 1
        (fun r hr ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; exact
          tracerOnlyReducedObservable_succ b k) F₀ h2
      change (sectorPairing μ b (evolvedReducedSector sys ε τ F₀ 0)) = _
      have hdu' : (∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ
            (evolveReducedSector sys ε τ
              (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term s)
            (F₀ s)) = sectorPairing μ b (evolvedReducedSector sys ε τ F₀ 0) := by
        have ht_coe : (tnn : ℝ) = τ := rfl
        simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
          div_one, one_mul, evolveReducedSeq_term, tracerOnlyReducedObservable_zero, ht_coe] at hdu
        exact hdu
      exact hdu'.symm
    have hweak2 : HasDerivAt (fun τ : ℝ ↦ sectorPairing μ b (evolvedReducedSector sys ε τ F₀ 0))
        (sectorPairing μ b F_rhs) t :=
      (hasDerivAt_obs_pairing_evolvedReducedSector_zero sys hε F₀ h2 b ht).congr_of_eventuallyEq
        hweak_eq
    have hp := hweak1.unique hweak2
    simpa only [sectorPairing_def] using hp
  exact hstrong.congr_deriv heq_val

/-- Right-hand differentiability at `t = 0` on `Set.Ici 0` for
`evolvedReducedSector sys ε · F₀ 0`, extending `hasDerivAt_evolvedReducedSector_zero` to
`[0, ∞)`. -/
theorem hasDerivWithinAt_Ici_evolvedReducedSector_zero (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * ‖F₀ m‖)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ 0)
      (fokkerPlanckRhs sys ε (evolvedReducedSector sys ε t F₀ 0)
        (evolvedReducedSector sys ε t F₀ 1)) (Set.Ici t) t := by
  have h2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * ‖F₀ m‖ :=
    summable_two_of_cube (fun _ ↦ norm_nonneg _) h_sum
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hdiff : DifferentiableOn ℝ (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ 0)
        (Set.Ioi 0) :=
      fun τ hτ ↦ (hasDerivAt_evolvedReducedSector_zero sys hε F₀ h_sum hτ).differentiableAt
        |>.differentiableWithinAt
    have hcont : ContinuousWithinAt (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ 0)
        (Set.Ioi 0) 0 :=
      (continuousOn_evolvedReducedSector sys hε F₀ h2 0 0 (Set.mem_Ici.2 le_rfl)).mono
        Set.Ioi_subset_Ici_self
    have hc1 : ContinuousWithinAt (fun τ : ℝ ↦ evolvedReducedSector sys ε τ F₀ 1)
        (Set.Ioi 0) 0 :=
      (continuousOn_evolvedReducedSector sys hε F₀ h2 1 0 (Set.mem_Ici.2 le_rfl)).mono
        Set.Ioi_subset_Ici_self
    let L0 := twoBodyDualGenerator sys ε 0
    let L1 := ε • fokkerPlanckCollisionOp sys
    have htend0 : Tendsto (fun τ : ℝ ↦ L0 (evolvedReducedSector sys ε τ F₀ 0)) (𝓝[>] 0)
        (𝓝 (L0 (evolvedReducedSector sys ε 0 F₀ 0))) :=
      L0.continuous.continuousAt.tendsto.comp hcont
    have htend1 : Tendsto (fun τ : ℝ ↦ L1 (evolvedReducedSector sys ε τ F₀ 1)) (𝓝[>] 0)
        (𝓝 (L1 (evolvedReducedSector sys ε 0 F₀ 1))) :=
      L1.continuous.continuousAt.tendsto.comp hc1
    have htend_rhs : Tendsto (fun τ : ℝ ↦ fokkerPlanckRhs sys ε (evolvedReducedSector sys ε τ F₀ 0)
          (evolvedReducedSector sys ε τ F₀ 1)) (𝓝[>] 0)
        (𝓝 (fokkerPlanckRhs sys ε (evolvedReducedSector sys ε 0 F₀ 0)
          (evolvedReducedSector sys ε 0 F₀ 1))) := by
      simp only [fokkerPlanckRhs_def, ← smul_apply]
      exact htend0.add htend1
    have hlim' : Tendsto (fun τ : ℝ ↦ deriv (fun r ↦ evolvedReducedSector sys ε r F₀ 0) τ)
        (𝓝[>] 0) (𝓝 (fokkerPlanckRhs sys ε (evolvedReducedSector sys ε 0 F₀ 0)
          (evolvedReducedSector sys ε 0 F₀ 1))) :=
      htend_rhs.congr' (by
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
        exact (hasDerivAt_evolvedReducedSector_zero sys hε F₀ h_sum hτ).deriv.symm)
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont self_mem_nhdsWithin hlim'
  · exact (hasDerivAt_evolvedReducedSector_zero sys hε F₀ h_sum ht_pos).hasDerivWithinAt

/-- Strong `L^1_{1+0}` differentiability on `(0, ∞)` of `evolvedTracerState` solving `\label{ke}`.
-/
theorem hasDerivAt_evolvedTracerState (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε)
    (F₁₀ : StateSector Ω μ 0)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))
    (h_env_sum : Summable fun m : ℕ ↦
      ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ evolvedTracerState sys ε τ F₁₀ F_env hF_env g hg_sym)
      (fokkerPlanckRhs sys ε
        (evolvedTracerState sys ε t F₁₀ F_env hF_env g hg_sym)
        (evolvedReducedSector sys ε t (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) 1))
      t := by
  have hF_sum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) *
      ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      calc ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) *
              ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ m‖
          ≤ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖ * ‖F₁₀‖) := by
            gcongr; exact norm_correlatedSectorState_le μ F_env hF_env g hg_sym F₁₀ m
        _ = ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖) * ‖F₁₀‖ := by ring)
      (h_env_sum.mul_right ‖F₁₀‖)
  have hres := hasDerivAt_evolvedReducedSector_zero sys hε _ hF_sum ht
  have heq : (fun τ ↦ evolvedTracerState sys ε τ F₁₀ F_env hF_env g hg_sym) =
      fun τ ↦ evolvedReducedSector sys ε τ (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) 0 :=
    funext fun τ ↦ evolvedTracerState_def sys ε τ F₁₀ F_env hF_env g hg_sym
  rw [heq, evolvedTracerState_def]
  exact hres

/-- Weak (generalized) differentiability of `t ↦ sectorPairing μ b (evolvedTracerState ...)` for
arbitrary `ObservableSector Ω 0` test functions `b` requiring only `2^(n+1) ‖g_n‖ ‖F_env n‖`
summability (Theorem 2 weak regime, `main.tex:815-816`). -/
theorem hasDerivAt_sectorPairing_evolvedTracerState (sys : TwoBodyOpenSystem Ω μ)
    {ε : ℝ} (hε : 0 ≤ ε) (F₁₀ : StateSector Ω μ 0)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))
    (h_env2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖))
    (b : ObservableSector Ω 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ sectorPairing μ b
        (evolvedTracerState sys ε τ F₁₀ F_env hF_env g hg_sym))
      (sectorPairing μ b (fokkerPlanckRhs sys ε
        (evolvedTracerState sys ε t F₁₀ F_env hF_env g hg_sym)
        (evolvedReducedSector sys ε t (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) 1)))
      t := by
  let F₀ := correlatedSectorState μ F_env hF_env g hg_sym F₁₀
  have h2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * ‖F₀ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      calc (2 : ℝ) ^ (m + 1) * ‖F₀ m‖
          ≤ (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖ * ‖F₁₀‖) := by
            gcongr; exact norm_correlatedSectorState_le μ F_env hF_env g hg_sym F₁₀ m
        _ = (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖) * ‖F₁₀‖ := by ring)
      (h_env2.mul_right ‖F₁₀‖)
  have hweak_eq : (fun τ : ℝ ↦ sectorPairing μ b
        (evolvedTracerState sys ε τ F₁₀ F_env hF_env g hg_sym)) =ᶠ[𝓝 t]
      fun τ : ℝ ↦ ∑' s : ℕ, (1 / (s ! : ℝ)) *
        sectorPairing μ (evolveReducedSector sys ε τ
          (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term s) (F₀ s) := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    let tnn : ℝ≥0 := ⟨τ, hτ.le⟩
    have hdu := seqPairing_evolveReducedSeq_of_finiteSupport sys hε tnn
      (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b) 1
      (fun r hr ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; exact
        tracerOnlyReducedObservable_succ b k) F₀ h2
    have hdu' : (∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ
          (evolveReducedSector sys ε τ
            (tracerOnlyReducedObservable (γ := 1) (hγ := zero_lt_one) b).term s) (F₀ s)) =
        sectorPairing μ b (evolvedTracerState sys ε τ F₁₀ F_env hF_env g hg_sym) := by
      have hterm0 : evolvedTracerState sys ε τ F₁₀ F_env hF_env g hg_sym =
          evolvedReducedSector sys ε τ F₀ 0 :=
        evolvedTracerState_def sys ε τ F₁₀ F_env hF_env g hg_sym
      have ht_coe : (tnn : ℝ) = τ := rfl
      rw [hterm0]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, evolveReducedSeq_term, tracerOnlyReducedObservable_zero, ht_coe] at hdu
      exact hdu
    exact hdu'.symm
  have hobs :=
    (hasDerivAt_obs_pairing_evolvedReducedSector_zero sys hε F₀ h2 b ht).congr_of_eventuallyEq
      hweak_eq
  have htr : evolvedTracerState sys ε t F₁₀ F_env hF_env g hg_sym =
      evolvedReducedSector sys ε t F₀ 0 :=
    evolvedTracerState_def sys ε t F₁₀ F_env hF_env g hg_sym
  exact htr ▸ hobs

/-- **Theorem 2** (`main.tex:811-817`): Global-in-time solution of the Cauchy problem for the
generalized Fokker-Planck kinetic equation with initial correlations. Given a correlated initial
family `(F₁₀, F_env, g)` with `F_{0+0}^0 = 1` a.e.,
`g_{1+0} = 1`, and `2^(m+1) ‖g_m‖ ‖F_env m‖` summability:
1. Initial condition `F_{1+0}(0) = F₁₀`.
2. Continuity on `[0, ∞)` in `StateSector Ω μ 0` (`L^1_{1+0}`) and weak (generalized) Cauchy
   solution for every `b : ObservableSector Ω 0` on `(0, ∞)`.
3. Under `(m + 1)^3 2^(m + 1) ‖g_m‖ ‖F_env m‖` summability, `t ↦ F_{1+0}(t)` is a strong
   (classical) `L^1_{1+0}` solution on `[0, ∞)` (two-sided on `(0, ∞)`, right-hand on `[0, ∞)`).
4. Explicit almost-everywhere kernel identity matching `\label{gke}` (`main.tex:791-801`).
5. Whenever `‖tracerPerturbationOp ...‖ < 1` at time `t ≥ 0`, the binary sector `F_{1+1}(t)`
   equals `correlationFunctional ... 1 (F_{1+0}(t))`, closing `\label{gke}` in `F_{1+0}(t)`. -/
theorem theorem2_fokkerPlanck_kinetic_cauchy (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε)
    (F₁₀ : StateSector Ω μ 0)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1)
    (h_env2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖)) :
    let F₀ := correlatedSectorState μ F_env hF_env g hg_sym F₁₀
    let F₁₀t : ℝ → StateSector Ω μ 0 := fun t ↦ evolvedTracerState sys ε t F₁₀ F_env hF_env g hg_sym
    let F₁₁t : ℝ → StateSector Ω μ 1 := fun t ↦ evolvedReducedSector sys ε t F₀ 1
    F₁₀t 0 = F₁₀ ∧
    ContinuousOn F₁₀t (Set.Ici 0) ∧
    (∀ (b : ObservableSector Ω 0) {t : ℝ}, 0 < t →
      HasDerivAt (fun τ : ℝ ↦ sectorPairing μ b (F₁₀t τ))
        (sectorPairing μ b (fokkerPlanckRhs sys ε (F₁₀t t) (F₁₁t t))) t) ∧
    (Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖)) →
      ∀ {t : ℝ}, 0 ≤ t →
        HasDerivWithinAt F₁₀t (fokkerPlanckRhs sys ε (F₁₀t t) (F₁₁t t)) (Set.Ici t) t ∧
        (0 < t → HasDerivAt F₁₀t (fokkerPlanckRhs sys ε (F₁₀t t) (F₁₁t t)) t)) ∧
    (∀ t : ℝ, ((fokkerPlanckRhs sys ε (F₁₀t t) (F₁₁t t)).1 : Config Ω 0 → ℝ) =ᵐ[configMeasure μ 0]
      fun x : Config Ω 0 ↦
        ((∫ v, sys.rateTracer v * sys.kernelTracer x.1 v * (F₁₀t t).1 (v, x.2) ∂μ) -
          sys.rateTracer x.1 * (F₁₀t t).1 x) +
        ε * ∫ u₁ : Ω,
          ((∫ v, sys.rateInt v u₁ * sys.kernelInt x.1 v u₁ *
              (F₁₁t t).1 (v, fun _ : Fin 1 ↦ u₁) ∂μ) -
            sys.rateInt x.1 u₁ * (F₁₁t t).1 (x.1, fun _ : Fin 1 ↦ u₁)) ∂μ) ∧
    (∀ {t : ℝ}, 0 ≤ t →
      ∀ hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1,
        fokkerPlanckRhs sys ε (F₁₀t t) (F₁₁t t) =
          fokkerPlanckRhs sys ε (F₁₀t t)
            (correlationFunctional sys ε t F_env hF_env g hg_sym hK 1 (F₁₀t t))) := by
  intro F₀ F₁₀t F₁₁t
  have h2F₀ : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * ‖F₀ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      calc (2 : ℝ) ^ (m + 1) * ‖F₀ m‖
          ≤ (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖ * ‖F₁₀‖) := by
            gcongr; exact norm_correlatedSectorState_le μ F_env hF_env g hg_sym F₁₀ m
        _ = (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖) * ‖F₁₀‖ := by ring)
      (h_env2.mul_right ‖F₁₀‖)
  have hF_eq : F₁₀t = fun t ↦ evolvedReducedSector sys ε t F₀ 0 :=
    funext fun t ↦ evolvedTracerState_def sys ε t F₁₀ F_env hF_env g hg_sym
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [F₁₀t]; rw [evolvedTracerState_def, evolvedReducedSector_zero_time]
    exact correlatedSectorState_zero μ F_env hF_env g hg_sym F₁₀ hF_env0 hg0
  · rw [hF_eq]; exact continuousOn_evolvedReducedSector sys hε F₀ h2F₀ 0
  · intro b t ht
    exact hasDerivAt_sectorPairing_evolvedTracerState sys hε F₁₀ F_env hF_env g hg_sym h_env2 b ht
  · intro h_cube t ht
    have h_cubeF₀ : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * ‖F₀ m‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
        calc ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * ‖F₀ m‖
            ≤ ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖ * ‖F₁₀‖) := by
              gcongr; exact norm_correlatedSectorState_le μ F_env hF_env g hg_sym F₁₀ m
          _ = ((m : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖) * ‖F₁₀‖ := by ring)
        (h_cube.mul_right ‖F₁₀‖)
    rw [hF_eq]
    exact ⟨hasDerivWithinAt_Ici_evolvedReducedSector_zero sys hε F₀ h_cubeF₀ ht,
      fun ht_pos ↦ hasDerivAt_evolvedReducedSector_zero sys hε F₀ h_cubeF₀ ht_pos⟩
  · intro t
    exact coeFn_fokkerPlanckRhs_eq sys ε (F₁₀t t) (F₁₁t t)
  · intro t ht hK
    rw [correlationFunctional_evolvedTracerState sys F_env hF_env g hg_sym hε ht F₁₀
      hF_env0 hg0 h_env2 hK 1]

end KineticCauchyProblem

end

end Papers.arxiv_2412_09137
