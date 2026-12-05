module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.QMS.FODCProp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Intertwining Curvature Bounds and Operator-Mean Gradient Estimates for QMS

Formalizes Section 3 (lines 1046–1132) of Münch, Wirth, and Zhang (`arXiv:2401.05179v1`):

1. **Gradient estimate $\mathrm{GE}_\Lambda(K, \infty)$** (`SatisfiesGradEst` for self-adjoint
   observables and `SatisfiesGradEstAll` for arbitrary matrices) and its independence from the
   choice of first-order differential calculus (`satisfiesGradEst_iff_of_fodc`,
   `satisfiesGradEstAll_iff_of_fodc`).
2. **Intertwining curvature lower bound** (`HasIntertwiningCurvature`), its consequence for
   Bakry–Émery curvature on all matrices (`HasIntertwiningCurvature.bakryEmery`), and its
   infinitesimal $\Gamma_2$-type characterization
   (`hasIntertwiningCurvature_iff_exists_vecGenerator`, `prop:Gamma_2_intertwining_QMS`).
3. **Gradient estimate from intertwining curvature**
   (`HasIntertwiningCurvature.satisfiesGradEstAll` and `HasIntertwiningCurvature.satisfiesGradEst`,
   `thm:grad_est_from_intertwining_QMS` and `rmk:Bakry-Emery_from_intertwining_QMS`), proved via
   Donoghue's interpolation theorem (`Matrix.IsOperatorMean.donoghue_interpolation_hilbert`).

## Formalization notes

* In `Draft_2024_01_09_f.tex` lines 1070–1073 (`HasIntertwiningCurvature` conditions (a)–(d)),
  the conditions are written for $t \in \mathbb{R}$, while the semigroup parameter domain is
  $t \ge 0$ (`hasIntertwiningCurvature_neg_time_counterexample` in `QMS.Intertwining` shows
  condition (d) fails at $t = -1 < 0$ for every $K < 1$ when $K = 1/2$ holds for $t \ge 0$).
* In `Draft_2024_01_09_f.tex` line 1080, the
  intertwining relation is printed as $\vec{\mathcal{L}}\partial = \partial\vec{\mathcal{L}}$ (a
  typographical error for $\vec{\mathcal{L}}\partial = \partial\mathcal{L}$). Notice that
  $\vec{\mathcal{L}} V_s = V_s \vec{\mathcal{L}}$ is not needed as an extra hypothesis because
  frequency-difference symmetrization recovers it automatically.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

section IntertwiningQMS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {σ : Matrix ι ι ℂ} {hσ : σ.PosDef} {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

/-- The trace-dual semigroup $P_t^\dagger(\rho)$ preserves positive definiteness for $t \ge 0$. -/
lemma semigroupExp_traceAdjoint_posDef (hσ : σ.PosDef) (hL : IsQMSGenerator L)
    (hsym : IsGNSSymmetric σ L) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (traceAdjoint (semigroupExp L t) ρ).PosDef :=
  traceAdjoint_posDef_of_posDef hσ (hL t ht).2 (hL t ht).1 (hsym t ht) hρ

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

/-- The gradient estimate $\mathrm{GE}_\Lambda(K, \infty)$ for self-adjoint matrices:
$\Vert \partial(P_t A) \Vert_{\Lambda, \rho}^2 \le e^{-2Kt} \Vert \partial A \Vert_{\Lambda,
P_t^\dagger \rho}^2$ for all Hermitian $A$, positive definite $\rho$, and $t \ge 0$. -/
def SatisfiesGradEst (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L)
    (C : FirstOrderDiffCalc hσ L) (Λ : ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ (A : Matrix ι ι ℂ), A.IsHermitian → ∀ {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) {t : ℝ}
    (ht : 0 ≤ t),
    weightedNormSq C Λ hρ (C.partialMap (semigroupExp L t A)) ≤
      Real.exp (-2 * K * t) *
        weightedNormSq C Λ (semigroupExp_traceAdjoint_posDef hσ hL hsym hρ ht) (C.partialMap A)

/-- The stronger gradient estimate $\mathrm{GE}_\Lambda(K, \infty)$ holding for all matrices
$A \in M_n(\mathbb{C})$ (not necessarily self-adjoint). -/
def SatisfiesGradEstAll (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L)
    (C : FirstOrderDiffCalc hσ L) (Λ : ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ (A : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) {t : ℝ} (ht : 0 ≤ t),
    weightedNormSq C Λ hρ (C.partialMap (semigroupExp L t A)) ≤
      Real.exp (-2 * K * t) *
        weightedNormSq C Λ (semigroupExp_traceAdjoint_posDef hσ hL hsym hρ ht) (C.partialMap A)

lemma SatisfiesGradEstAll.toSatisfiesGradEst {hL : IsQMSGenerator L} {hsym : IsGNSSymmetric σ L}
    {C : FirstOrderDiffCalc hσ L} {Λ : ℝ → ℝ → ℝ} {K : ℝ}
    (h : SatisfiesGradEstAll hL hsym C Λ K) : SatisfiesGradEst hL hsym C Λ K :=
  fun A _ {_} hρ {_} ht ↦ h A hρ ht

/-- Independence of $\mathrm{GE}_\Lambda(K, \infty)$ from the choice of first-order differential
calculus. -/
theorem satisfiesGradEst_iff_of_fodc (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L)
    (C C' : FirstOrderDiffCalc hσ L) (Λ : ℝ → ℝ → ℝ) (K : ℝ) :
    SatisfiesGradEst hL hsym C Λ K ↔ SatisfiesGradEst hL hsym C' Λ K := by
  refine ⟨fun h A hA {ρ} hρ {t} ht ↦ ?_, fun h A hA {ρ} hρ {t} ht ↦ ?_⟩
  · rw [weightedNormSq_partialMap_eq C C', weightedNormSq_partialMap_eq C C']
    exact h A hA hρ ht
  · rw [← weightedNormSq_partialMap_eq C C', ← weightedNormSq_partialMap_eq C C']
    exact h A hA hρ ht

/-- Independence of the all-matrix gradient estimate from the choice of first-order differential
calculus. -/
theorem satisfiesGradEstAll_iff_of_fodc (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L)
    (C C' : FirstOrderDiffCalc hσ L) (Λ : ℝ → ℝ → ℝ) (K : ℝ) :
    SatisfiesGradEstAll hL hsym C Λ K ↔ SatisfiesGradEstAll hL hsym C' Λ K := by
  refine ⟨fun h A {ρ} hρ {t} ht ↦ ?_, fun h A {ρ} hρ {t} ht ↦ ?_⟩
  · rw [weightedNormSq_partialMap_eq C C', weightedNormSq_partialMap_eq C C']
    exact h A hρ ht
  · rw [← weightedNormSq_partialMap_eq C C', ← weightedNormSq_partialMap_eq C C']
    exact h A hρ ht

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

/-- Intertwining curvature lower bound $K \in \mathbb{R}$ for a GNS-symmetric QMS with
first-order differential calculus $(F, (V_t), \mathcal{J}, \partial)$: existence of a strongly
continuous semigroup $(\vec P_t)_{t \ge 0}$ on $F$ satisfying (a) $\vec P_t \partial =
\partial P_t$, (b) $\mathcal{J}\vec P_t = \vec P_t\mathcal{J}$, (c) $\vec P_t V_s = V_s\vec P_t$,
and (d) $(\vec P_t \xi \mid \vec P_t \xi) \le e^{-2Kt} P_t(\xi \mid \xi)$ for $t \ge 0$. -/
def HasIntertwiningCurvature (C : FirstOrderDiffCalc hσ L) (K : ℝ) : Prop :=
  ∃ Pvec : ℝ → (C.F →ₗ[ℂ] C.F),
    Pvec 0 = LinearMap.id ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Pvec (s + t) = (Pvec s).comp (Pvec t)) ∧
    (∀ ξ : C.F, ContinuousOn (fun t : ℝ ↦ toGNSBimodule C.F hσ (Pvec t ξ)) (Set.Ici 0)) ∧
    (∀ (t : ℝ) (A : Matrix ι ι ℂ), 0 ≤ t →
      Pvec t (C.partialMap A) = C.partialMap (semigroupExp L t A)) ∧
    (∀ (t : ℝ) (ξ : C.F), 0 ≤ t → C.J (Pvec t ξ) = Pvec t (C.J ξ)) ∧
    (∀ (s t : ℝ) (ξ : C.F), 0 ≤ t → Pvec t (C.V s ξ) = C.V s (Pvec t ξ)) ∧
    (∀ (t : ℝ) (ξ : C.F), 0 ≤ t →
      (((Real.exp (-2 * K * t) : ℝ) : ℂ) •
        semigroupExp L t (HilbertCStarBimodule.modInner ξ ξ) -
        HilbertCStarBimodule.modInner (Pvec t ξ) (Pvec t ξ)).PosSemidef)

section WithCalculus

variable (C : FirstOrderDiffCalc hσ L)

/-- Intertwining curvature lower bound $K$ implies the Bakry–Émery gradient estimate
$\Gamma(P_t A) \le e^{-2Kt} P_t \Gamma(A)$ for all $A \in M_n(\mathbb{C})$ (`rmk:Bakry-Emery`). -/
theorem HasIntertwiningCurvature.bakryEmery {K : ℝ} (hK : HasIntertwiningCurvature C K)
    (A : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (((Real.exp (-2 * K * t) : ℝ) : ℂ) • semigroupExp L t (carreDuChamp L A A) -
      carreDuChamp L (semigroupExp L t A) (semigroupExp L t A)).PosSemidef := by
  obtain ⟨Pvec, -, -, -, hinter, -, -, hcurv⟩ := hK
  have h := hcurv t (C.partialMap A) ht
  rwa [hinter t A ht, C.modInner_partialMap A A,
    C.modInner_partialMap (semigroupExp L t A) (semigroupExp L t A)] at h

section GeneratorCharacterization

private lemma continuous_clm_of_pointwise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : ℝ → (E →L[ℂ] E)}
    (hcont : ∀ x : E, Continuous (fun t : ℝ ↦ V t x)) : Continuous V := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let b := Module.finBasis ℂ E
  let d := Module.finrank ℂ E
  let ψ : (E →L[ℂ] E) →ₗ[ℂ] (Fin d → E) :=
    { toFun := fun T i ↦ T (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ψ := fun S T h ↦ ContinuousLinearMap.ext fun x ↦ by
    have h1 : S.toLinearMap = T.toLinearMap := b.ext fun i ↦ congrFun h i
    exact congrArg (fun f : E →ₗ[ℂ] E ↦ f x) h1
  let e : (E →L[ℂ] E) ≃ₗ[ℂ] LinearMap.range ψ := LinearEquiv.ofInjective ψ hinj
  let he := e.toContinuousLinearEquiv
  have hcomp : Continuous (fun t ↦ he (V t)) :=
    Continuous.subtype_mk (continuous_pi fun i ↦ hcont (b i)) _
  have h2 : (fun t ↦ he.symm (he (V t))) = V := funext fun t ↦ he.symm_apply_apply (V t)
  rw [← h2]; exact he.symm.continuous.comp hcomp

private lemma exists_neg_generator_of_semigroup_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {P : ℝ → (E →L[ℂ] E)}
    (hP0 : P 0 = ContinuousLinearMap.id ℂ E)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    (hcont : ∀ ξ : E, ContinuousOn (fun t ↦ P t ξ) (Set.Ici 0)) :
    ∃ G : E →L[ℂ] E, ∀ ξ : E, HasDerivWithinAt (fun t ↦ P t ξ) (-(G ξ)) (Set.Ici 0) 0 := by
  let b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E := Module.finBasis ℂ E
  have hP_cont : ContinuousOn P (Set.Ici 0) := by
    let Φ : (Fin (Module.finrank ℂ E) → E) →ₗ[ℂ] (E →L[ℂ] E) :=
      { toFun := fun v ↦ (b.constr ℂ v).toContinuousLinearMap
        map_add' := fun u v ↦ ContinuousLinearMap.ext fun ξ ↦ by
          change b.constr ℂ (u + v) ξ = b.constr ℂ u ξ + b.constr ℂ v ξ
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun c u ↦ ContinuousLinearMap.ext fun ξ ↦ by
          change b.constr ℂ (c • u) ξ = c • b.constr ℂ u ξ
          rw [map_smul, LinearMap.smul_apply] }
    refine (Φ.continuous_of_finiteDimensional.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ hcont (b i))).congr fun t _ ↦
      ContinuousLinearMap.coe_injective
        (b.ext fun i ↦ (b.constr_basis ℂ (fun j ↦ P t (b j)) i).symm)
  let Q : ℝ → (E →L[ℂ] E) := fun t ↦ P (max t 0)
  have hQ_eq : ∀ {t : ℝ}, 0 ≤ t → Q t = P t := fun ht ↦ congrArg P (max_eq_left ht)
  have hQ0 : Q 0 = 1 := by rw [hQ_eq le_rfl, hP0]; rfl
  have hQ_cont : Continuous Q :=
    hP_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp (hQ_cont.continuousAt (x := 0)) (1 / 2 : ℝ)
    (by norm_num)
  let δ₀ : ℝ := δ / 2; have hδ₀ : 0 < δ₀ := half_pos hδ
  let J : E →L[ℂ] E := ∫ s in (0 : ℝ)..δ₀, Q s
  have hnorm_sub : ‖(1 : E →L[ℂ] E) - δ₀⁻¹ • J‖ < 1 := by
    have h1 : (1 : E →L[ℂ] E) - δ₀⁻¹ • J = δ₀⁻¹ • ∫ s in (0 : ℝ)..δ₀, (1 - Q s) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hQ_cont.intervalIntegrable 0 δ₀), intervalIntegral.integral_const, sub_zero, smul_sub,
        smul_smul, inv_mul_cancel₀ hδ₀.ne', one_smul]
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ₀.le)]
    have hbound : ‖∫ s in (0 : ℝ)..δ₀, ((1 : E →L[ℂ] E) - Q s)‖ ≤ (1 / 2 : ℝ) * |δ₀ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le hδ₀.le] at hs
      have hqs := hdist (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith [hs.2, show δ₀ = δ / 2 from rfl] : dist s 0 < δ)
      rw [dist_eq_norm, hQ0, norm_sub_rev] at hqs; exact hqs.le
    rw [sub_zero, abs_of_pos hδ₀] at hbound
    exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hδ₀.le)).trans_lt
      (by field_simp [hδ₀.ne']; norm_num)
  have hJ_unit : IsUnit J := by
    have hu : IsUnit (δ₀⁻¹ • J) := by
      simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hnorm_sub
    have hδ_unit : IsUnit (δ₀ • (1 : E →L[ℂ] E)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Ne.isUnit hδ₀.ne').map (algebraMap ℝ (E →L[ℂ] E))
    have hmul : (δ₀ • (1 : E →L[ℂ] E)) * (δ₀⁻¹ • J) = J := by
      rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hδ₀.ne', one_smul]
    exact hmul ▸ hδ_unit.mul hu
  obtain ⟨uJ, huJ⟩ := hJ_unit
  let Jinv : E →L[ℂ] E := ↑(uJ⁻¹)
  have hJ_mul_inv : J * Jinv = 1 := huJ ▸ Units.mul_inv uJ
  have hP_eq : ∀ {t : ℝ}, 0 ≤ t → P t = (∫ s in t..(t + δ₀), Q s) * Jinv := fun {t} ht ↦ by
    have hL_int : (P t).comp J = ∫ s in (0 : ℝ)..δ₀, (P t).comp (Q s) := by
      let multL := (ContinuousLinearMap.compL ℂ E E E (P t)).restrictScalars ℝ
      simpa [multL, J, intervalIntegral.integral_of_le hδ₀.le] using
        (multL.integral_comp_comm ((hQ_cont.intervalIntegrable 0 δ₀).1)).symm
    have hcongr : (∫ s in (0 : ℝ)..δ₀, (P t).comp (Q s)) = ∫ s in (0 : ℝ)..δ₀, Q (s + t) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hδ₀.le] at hs
      rw [hQ_eq hs.1, hQ_eq (add_nonneg hs.1 ht), ← hadd t s ht hs.1, add_comm]
    have hcomp : P t * J = ∫ s in t..(t + δ₀), Q s := by
      rw [ContinuousLinearMap.mul_def, hL_int, hcongr, intervalIntegral.integral_comp_add_right,
        zero_add, add_comm δ₀ t]
    rw [← mul_one (P t), ← hJ_mul_inv, ← mul_assoc, hcomp]
  let Gfun : ℝ → (E →L[ℂ] E) := fun t ↦ (∫ s in t..(t + δ₀), Q s) * Jinv
  have hG_deriv : HasDerivAt Gfun ((Q δ₀ - Q 0) * Jinv) 0 := by
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Q s) (Q (0 + δ₀)) (0 + δ₀) :=
      intervalIntegral.integral_hasDerivAt_right (hQ_cont.intervalIntegrable 0 (0 + δ₀))
        hQ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hQ_cont.continuousAt
    have hsc := hftc.scomp 0 ((hasDerivAt_id' (0 : ℝ)).add_const δ₀)
    have hd1 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(t + δ₀), Q s) (Q δ₀) 0 :=
      (hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Q s) (Q 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hQ_cont.intervalIntegrable 0 0)
        hQ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hQ_cont.continuousAt
    let multR := ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip Jinv).restrictScalars ℝ
    refine ((multR.hasFDerivAt.comp_hasDerivAt 0 (hd1.sub hd2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv rfl
    change Gfun t = ((∫ s in (0 : ℝ)..(t + δ₀), Q s) - ∫ s in (0 : ℝ)..t, Q s) * Jinv
    rw [intervalIntegral.integral_interval_sub_left (hQ_cont.intervalIntegrable 0 (t + δ₀))
      (hQ_cont.intervalIntegrable 0 t)]
  let G : E →L[ℂ] E := -((Q δ₀ - Q 0) * Jinv)
  refine ⟨G, fun ξ ↦ ?_⟩
  let ev : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E ξ).restrictScalars ℝ
  have hev : HasDerivWithinAt (fun t : ℝ ↦ Gfun t ξ) (-(G ξ)) (Set.Ici 0) 0 :=
    ((ev.hasFDerivAt.comp_hasDerivAt 0 hG_deriv).hasDerivWithinAt).congr_deriv (by simp [ev, G])
  exact hev.congr (fun t ht ↦ DFunLike.congr_fun (hP_eq ht) ξ)
    (DFunLike.congr_fun (hP_eq le_rfl) ξ)

private lemma hasDerivAt_negExp_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    (G : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • G) x)
      (-(G (NormedSpace.exp ((-t) • G) x))) t := by
  let _ : NormedAlgebra ℝ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℝ ℂ _
  have hcomp := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) G (-t)).scomp t (hasDerivAt_neg t)
  rw [show ((fun u : ℝ ↦ NormedSpace.exp (u • G)) ∘ Neg.neg) =
      fun u : ℝ ↦ NormedSpace.exp ((-u) • G) from funext fun _ ↦ rfl] at hcomp
  have hderiv : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • G))
      (-(G.comp (NormedSpace.exp ((-t) • G)))) t := by
    convert hcomp using 1; rw [← ContinuousLinearMap.mul_def, neg_one_smul]
  let ev := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  simpa only [Function.comp_def, ev, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, map_neg, ContinuousLinearMap.comp_apply] using
    ev.hasFDerivAt.comp_hasDerivAt t hderiv

/-- Infinitesimal $\Gamma_2$-type characterization of intertwining curvature with explicit
modular-group commutation (`prop:Gamma_2_intertwining_QMS`). -/
theorem hasIntertwiningCurvature_iff_exists_vecGenerator_comm_V
    (hL : IsQMSGenerator L) (K : ℝ) :
    HasIntertwiningCurvature C K ↔
      ∃ Lvec : C.F →ₗ[ℂ] C.F,
        (∀ A : Matrix ι ι ℂ, Lvec (C.partialMap A) = C.partialMap (L A)) ∧
        (∀ ξ : C.F, C.J (Lvec ξ) = Lvec (C.J ξ)) ∧
        (∀ (s : ℝ) (ξ : C.F), Lvec (C.V s ξ) = C.V s (Lvec ξ)) ∧
        ∀ ξ : C.F,
          ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec ξ) ξ +
            HilbertCStarBimodule.modInner ξ (Lvec ξ) -
            L (HilbertCStarBimodule.modInner ξ ξ)) -
            (K : ℂ) • HilbertCStarBimodule.modInner ξ ξ).PosSemidef := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  let Jlin : GNSBimodule C.F hσ →ₗ[ℝ] GNSBimodule C.F hσ :=
    { toFun := fun x ↦ toGNSBimodule C.F hσ (C.J x.toVal)
      map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
      map_smul' := fun r x ↦ by
        apply GNSBimodule.ext
        change C.J ((r : ℂ) • x.toVal) = (r : ℂ) • C.J x.toVal
        rw [C.J.map_smulₛₗ, Complex.conj_ofReal] }
  let Jclm : GNSBimodule C.F hσ →L[ℝ] GNSBimodule C.F hσ :=
    ⟨Jlin, AddMonoidHomClass.continuous_of_bound Jlin 1 fun x ↦ by
      rw [one_mul]; refine le_of_eq ?_
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
        norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (gnsBimoduleInner σ (C.J x.toVal) (C.J x.toVal)).re =
        (gnsBimoduleInner σ x.toVal x.toVal).re
      rw [C.J_inner]⟩
  constructor
  · rintro ⟨Pvec, hP0, hadd, hcont, hinter, hJ, hV, hcurv⟩
    let Pop : ℝ → (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) := fun t ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ toGNSBimodule C.F hσ (Pvec t x.toVal)
          map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
          map_smul' := fun c x ↦ by apply GNSBimodule.ext; simp [map_smul] }
    have hPop0 : Pop 0 = ContinuousLinearMap.id ℂ _ := ContinuousLinearMap.ext fun x ↦ by
      apply GNSBimodule.ext; change Pvec 0 x.toVal = x.toVal; rw [hP0]; rfl
    have hPop_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Pop (s + t) = (Pop s).comp (Pop t) :=
      fun s t hs ht ↦ ContinuousLinearMap.ext fun x ↦ by
        apply GNSBimodule.ext; change Pvec (s + t) x.toVal = Pvec s (Pvec t x.toVal)
        rw [hadd s t hs ht]; rfl
    obtain ⟨G, hG⟩ := exists_neg_generator_of_semigroup_Ici hPop0 hPop_add
      fun x ↦ hcont x.toVal
    let Lvec : C.F →ₗ[ℂ] C.F :=
      { toFun := fun ξ ↦ (G (toGNSBimodule C.F hσ ξ)).toVal
        map_add' := fun ξ η ↦ by simp [map_add]
        map_smul' := fun c ξ ↦ by simp [map_smul] }
    have hderiv : ∀ ξ : C.F,
        HasDerivWithinAt (fun t : ℝ ↦ toGNSBimodule C.F hσ (Pvec t ξ))
          (-(toGNSBimodule C.F hσ (Lvec ξ))) (Set.Ici 0) 0 := fun ξ ↦ hG (toGNSBimodule C.F hσ ξ)
    refine ⟨Lvec, ?_, ?_, ?_, ?_⟩
    · intro A
      open scoped Matrix.Norms.L2Operator in
      let partCLM : Matrix ι ι ℂ →L[ℝ] GNSBimodule C.F hσ :=
        (LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ toGNSBimodule C.F hσ (C.partialMap B)
            map_add' := fun x y ↦ GNSBimodule.ext (map_add C.partialMap x y)
            map_smul' := fun c x ↦ GNSBimodule.ext (map_smul C.partialMap c x) }).restrictScalars ℝ
      have hd1 := hderiv (C.partialMap A)
      have hd2 : HasDerivWithinAt (fun t : ℝ ↦ toGNSBimodule C.F hσ (Pvec t (C.partialMap A)))
          (-(toGNSBimodule C.F hσ (C.partialMap (L A)))) (Set.Ici 0) 0 := by
        open scoped Matrix.Norms.L2Operator in
        have hg := ((partCLM.hasFDerivAt (x := semigroupExp L 0 A)).comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_semigroupExp L A 0)).hasDerivWithinAt (s := Set.Ici 0)
        simp only [Function.comp_def, partCLM, ContinuousLinearMap.coe_restrictScalars',
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          semigroupExp_zero, LinearMap.id_coe, id_eq, map_neg] at hg
        exact hg.congr (fun t ht ↦ congrArg (toGNSBimodule C.F hσ) (hinter t A ht))
          (congrArg (toGNSBimodule C.F hσ) (hinter 0 A le_rfl))
      have heq := neg_inj.mp ((hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hd2.derivWithin (uniqueDiffWithinAt_Ici 0)))
      exact congrArg GNSBimodule.toVal heq
    · intro ξ
      have hd1 := hderiv (C.J ξ)
      have hd2 : HasDerivWithinAt (fun t : ℝ ↦ toGNSBimodule C.F hσ (Pvec t (C.J ξ)))
          (-(toGNSBimodule C.F hσ (C.J (Lvec ξ)))) (Set.Ici 0) 0 := by
        have hg := Jclm.hasFDerivAt.comp_hasDerivWithinAt 0 (hderiv ξ)
        have hg' : HasDerivWithinAt (fun t : ℝ ↦ toGNSBimodule C.F hσ (C.J (Pvec t ξ)))
            (-(toGNSBimodule C.F hσ (C.J (Lvec ξ)))) (Set.Ici 0) 0 :=
          hg.congr (fun _ _ ↦ rfl) rfl |>.congr_deriv (by
            change Jclm (-(toGNSBimodule C.F hσ (Lvec ξ))) = _
            rw [map_neg]; rfl)
        exact hg'.congr (fun t ht ↦ congrArg (toGNSBimodule C.F hσ) (hJ t ξ ht).symm)
          (congrArg (toGNSBimodule C.F hσ) (hJ 0 ξ le_rfl).symm)
      have heq := neg_inj.mp ((hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hd2.derivWithin (uniqueDiffWithinAt_Ici 0)))
      exact (congrArg GNSBimodule.toVal heq).symm
    · intro s ξ
      let VsCLM : GNSBimodule C.F hσ →L[ℝ] GNSBimodule C.F hσ :=
        (LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ toGNSBimodule C.F hσ (C.V s x.toVal)
            map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
            map_smul' := fun (c : ℂ) x ↦ by apply GNSBimodule.ext; simp }).restrictScalars ℝ
      have hd1 := hderiv (C.V s ξ)
      have hd2 : HasDerivWithinAt (fun t : ℝ ↦ toGNSBimodule C.F hσ (Pvec t (C.V s ξ)))
          (-(toGNSBimodule C.F hσ (C.V s (Lvec ξ)))) (Set.Ici 0) 0 := by
        have hg := VsCLM.hasFDerivAt.comp_hasDerivWithinAt 0 (hderiv ξ)
        have hg' : HasDerivWithinAt (fun t : ℝ ↦ toGNSBimodule C.F hσ (C.V s (Pvec t ξ)))
            (-(toGNSBimodule C.F hσ (C.V s (Lvec ξ)))) (Set.Ici 0) 0 :=
          hg.congr (fun _ _ ↦ rfl) rfl |>.congr_deriv (by
            change VsCLM (-(toGNSBimodule C.F hσ (Lvec ξ))) = _
            rw [map_neg]; rfl)
        exact hg'.congr (fun t ht ↦ congrArg (toGNSBimodule C.F hσ) (hV s t ξ ht))
          (congrArg (toGNSBimodule C.F hσ) (hV s 0 ξ le_rfl))
      have heq := neg_inj.mp ((hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hd2.derivWithin (uniqueDiffWithinAt_Ici 0)))
      exact congrArg GNSBimodule.toVal heq
    · intro ξ
      let M0 := HilbertCStarBimodule.modInner ξ ξ
      let G2 := (1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec ξ) ξ +
        HilbertCStarBimodule.modInner ξ (Lvec ξ) - L M0) - (K : ℂ) • M0
      have hHerm : G2.IsHermitian := by
        have hM0 : M0ᴴ = M0 := (HilbertCStarBimodule.modInner_self_posSemidef ξ).isHermitian.eq
        have hLM0 : (L M0)ᴴ = L M0 := by
          rw [← hL.isStarPreserving.map_conjTranspose, hM0]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
          modInner_conjTranspose, modInner_conjTranspose, hLM0, hM0]
        simp [G2, add_comm]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun w ↦ ?_⟩
      let φ : Matrix ι ι ℂ →L[ℝ] ℝ :=
        Complex.reCLM.comp ((LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ star w ⬝ᵥ (M *ᵥ w)
            map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
            map_smul' := fun (c : ℂ) A ↦ by
              rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
          ).restrictScalars ℝ)
      let bF := Module.finBasis ℂ (GNSBimodule C.F hσ)
      let fRe : Fin (Module.finrank ℂ (GNSBimodule C.F hσ)) → GNSBimodule C.F hσ →L[ℝ] ℝ :=
        fun i ↦ Complex.reCLM.comp ((bF.coord i).toContinuousLinearMap.restrictScalars ℝ)
      let fIm : Fin (Module.finrank ℂ (GNSBimodule C.F hσ)) → GNSBimodule C.F hσ →L[ℝ] ℝ :=
        fun i ↦ Complex.imCLM.comp ((bF.coord i).toContinuousLinearMap.restrictScalars ℝ)
      have hdecompF : ∀ x : GNSBimodule C.F hσ,
          x = ∑ i, (fRe i x • bF i + fIm i x • (Complex.I • bF i)) := fun x ↦ by
        conv_lhs => rw [← bF.sum_repr x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hz : bF.repr x i = (fRe i x : ℂ) + (fIm i x : ℂ) * Complex.I :=
          (Complex.re_add_im _).symm
        change (bF.repr x i) • bF i = (fRe i x : ℂ) • bF i + (fIm i x : ℂ) • (Complex.I • bF i)
        rw [hz, add_smul, mul_smul]
      have hbilinWithin : ∀ (B : GNSBimodule C.F hσ →ₗ[ℝ] GNSBimodule C.F hσ →ₗ[ℝ] ℝ)
          (γ : ℝ → GNSBimodule C.F hσ) (γ' : GNSBimodule C.F hσ),
          HasDerivWithinAt γ γ' (Set.Ici 0) 0 →
          HasDerivWithinAt (fun t : ℝ ↦ B (γ t) (γ t))
            (B γ' (γ 0) + B (γ 0) γ') (Set.Ici 0) 0 := fun B γ γ' hγ ↦ by
        have hbilin_expand : ∀ x y : GNSBimodule C.F hσ, B x y =
            ∑ i, ∑ j,
              ((fRe i x * fRe j y) * B (bF i) (bF j) +
               (fRe i x * fIm j y) * B (bF i) (Complex.I • bF j) +
               (fIm i x * fRe j y) * B (Complex.I • bF i) (bF j) +
               (fIm i x * fIm j y) * B (Complex.I • bF i) (Complex.I • bF j)) := by
          intro x y
          conv_lhs => arg 1; arg 2; rw [hdecompF x]
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
            LinearMap.smul_apply]
          conv_lhs => arg 1; arg 2; arg 2; rw [hdecompF y]
          conv_lhs => arg 2; arg 2; arg 2; rw [hdecompF y]
          simp only [map_sum, map_add, map_smul, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hexp : (fun t : ℝ ↦ B (γ t) (γ t)) = fun t : ℝ ↦
            ∑ i, ∑ j,
              ((fRe i (γ t) * fRe j (γ t)) * B (bF i) (bF j) +
               (fRe i (γ t) * fIm j (γ t)) * B (bF i) (Complex.I • bF j) +
               (fIm i (γ t) * fRe j (γ t)) * B (Complex.I • bF i) (bF j) +
               (fIm i (γ t) * fIm j (γ t)) * B (Complex.I • bF i) (Complex.I • bF j)) := by
          ext t; exact hbilin_expand (γ t) (γ t)
        rw [hexp]
        have hdRe : ∀ i, HasDerivWithinAt (fun t ↦ fRe i (γ t)) (fRe i γ') (Set.Ici 0) 0 :=
          fun i ↦ (fRe i).hasFDerivAt.comp_hasDerivWithinAt 0 hγ
        have hdIm : ∀ i, HasDerivWithinAt (fun t ↦ fIm i (γ t)) (fIm i γ') (Set.Ici 0) 0 :=
          fun i ↦ (fIm i).hasFDerivAt.comp_hasDerivWithinAt 0 hγ
        refine (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
            ((((((hdRe i).mul (hdRe j)).mul_const (B (bF i) (bF j))).fun_add
              (((hdRe i).mul (hdIm j)).mul_const (B (bF i) (Complex.I • bF j)))).fun_add
              (((hdIm i).mul (hdRe j)).mul_const (B (Complex.I • bF i) (bF j)))).fun_add
              (((hdIm i).mul (hdIm j)).mul_const (B (Complex.I • bF i) (Complex.I • bF j))))
          ).congr_deriv ?_
        rw [hbilin_expand γ' (γ 0), hbilin_expand (γ 0) γ', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      let Binn : GNSBimodule C.F hσ →ₗ[ℝ] GNSBimodule C.F hσ →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦
            { toFun := fun y ↦ φ (HilbertCStarBimodule.modInner x.toVal y.toVal)
              map_add' := fun y₁ y₂ ↦ by simp [HilbertCStarBimodule.modInner_add_right, map_add]
              map_smul' := fun r y ↦ by
                change φ (HilbertCStarBimodule.modInner x.toVal ((r : ℂ) • y.toVal)) =
                  r * φ (HilbertCStarBimodule.modInner x.toVal y.toVal)
                rw [HilbertCStarBimodule.modInner_smul_right, Complex.coe_smul, map_smul,
                  smul_eq_mul] }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
            simp [HilbertCStarBimodule.modInner_add_left, map_add]
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
            change φ (HilbertCStarBimodule.modInner ((r : ℂ) • x.toVal) y.toVal) =
              r * φ (HilbertCStarBimodule.modInner x.toVal y.toVal)
            rw [HilbertCStarBimodule.modInner_smul_left, Complex.star_def, Complex.conj_ofReal,
              Complex.coe_smul, map_smul, smul_eq_mul] }
      have hB_deriv : HasDerivWithinAt
          (fun t : ℝ ↦ φ (HilbertCStarBimodule.modInner (Pvec t ξ) (Pvec t ξ)))
          (-(φ (HilbertCStarBimodule.modInner (Lvec ξ) ξ +
            HilbertCStarBimodule.modInner ξ (Lvec ξ)))) (Set.Ici 0) 0 := by
        have hb := hbilinWithin Binn (fun t ↦ toGNSBimodule C.F hσ (Pvec t ξ))
          (-(toGNSBimodule C.F hσ (Lvec ξ))) (hderiv ξ)
        simp only [hP0, LinearMap.id_coe, id_eq] at hb
        refine hb.congr_deriv ?_
        change φ (HilbertCStarBimodule.modInner (-Lvec ξ) ξ) +
          φ (HilbertCStarBimodule.modInner ξ (-Lvec ξ)) = _
        rw [← neg_one_smul ℂ (Lvec ξ), HilbertCStarBimodule.modInner_smul_left,
          HilbertCStarBimodule.modInner_smul_right]
        simp only [star_neg, star_one, neg_smul, one_smul, map_neg, map_add]
        ring
      let ψ : ℝ → ℝ := fun t ↦
        φ (((Real.exp (-2 * K * t) : ℝ) : ℂ) • semigroupExp L t M0 -
          HilbertCStarBimodule.modInner (Pvec t ξ) (Pvec t ξ))
      have hψ_eq : ψ = fun t ↦ Real.exp (-2 * K * t) * φ (semigroupExp L t M0) -
          φ (HilbertCStarBimodule.modInner (Pvec t ξ) (Pvec t ξ)) := by
        ext t; simp only [ψ, map_sub, Complex.coe_smul, map_smul, smul_eq_mul]
      have hψ_deriv : HasDerivWithinAt ψ (2 * φ G2) (Set.Ici 0) 0 := by
        rw [hψ_eq]
        have hexp : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-2 * K * t)) (-2 * K)
            (Set.Ici 0) 0 := by
          refine ((Real.hasDerivAt_exp (-2 * K * 0)).comp 0
            ((hasDerivAt_id 0).const_mul (-2 * K))).hasDerivWithinAt.congr_deriv ?_
          rw [mul_zero, Real.exp_zero]; ring
        have hsem : HasDerivWithinAt (fun t : ℝ ↦ φ (semigroupExp L t M0)) (-φ (L M0))
            (Set.Ici 0) 0 := by
          open scoped Matrix.Norms.L2Operator in
          have hd := ((φ.hasFDerivAt (x := semigroupExp L 0 M0)).comp_hasDerivAt (0 : ℝ)
            (hasDerivAt_semigroupExp L M0 0)).hasDerivWithinAt (s := Set.Ici 0)
          rw [map_neg, semigroupExp_zero, LinearMap.id_apply] at hd
          exact hd
        refine ((hexp.mul hsem).sub hB_deriv).congr_deriv ?_
        have hG2_eq : 2 * φ G2 = φ ((2 : ℂ) • G2) := by
          have h2c : ((2 : ℂ) • G2) = (2 : ℝ) • G2 := Complex.coe_smul 2 G2
          rw [h2c, map_smul, smul_eq_mul]
        have h2G2 : (2 : ℂ) • G2 = HilbertCStarBimodule.modInner (Lvec ξ) ξ +
            HilbertCStarBimodule.modInner ξ (Lvec ξ) - L M0 - ((2 * K : ℝ) : ℂ) • M0 := by
          simp only [G2, smul_sub, smul_smul]; norm_num
        rw [hG2_eq, h2G2]
        simp only [semigroupExp_zero, LinearMap.id_coe, id_eq, map_sub,
          Complex.coe_smul, map_smul, smul_eq_mul, mul_zero, Real.exp_zero]
        ring
      have htend := ((hasDerivWithinAt_iff_tendsto_slope.mp hψ_deriv).mono_left
        (nhdsWithin_mono 0 fun y (hy : y ∈ Set.Ioi (0 : ℝ)) ↦ ⟨le_of_lt hy, ne_of_gt hy⟩)).congr'
        (Filter.Eventually.of_forall fun _ ↦ by rw [slope_def_field, sub_zero])
      have hslope : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ (ψ t - ψ 0) / t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hψ0 : ψ 0 = 0 := by
          simp only [ψ, hP0, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul,
            semigroupExp_zero, LinearMap.id_coe, id_eq]
          dsimp only [M0]; rw [sub_self, map_zero]
        rw [hψ0, sub_zero]
        have hre_t : 0 ≤ ψ t :=
          (RCLike.nonneg_iff.mp
            ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hcurv t ξ ht.le)).2 w)).1
        exact div_nonneg hre_t ht.le
      have h2φ : 0 ≤ 2 * φ G2 := ge_of_tendsto htend hslope
      have hre : 0 ≤ (star w ⬝ᵥ (G2 *ᵥ w)).re := by
        change 0 ≤ φ G2; linarith
      rwa [RCLike.nonneg_iff, and_iff_left (hHerm.im_star_dotProduct_mulVec_self w)]
  · rintro ⟨Lvec, hinter, hJ, hV, hG2⟩
    open scoped Matrix.Norms.L2Operator in
    let A : GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ toGNSBimodule C.F hσ (Lvec x.toVal)
          map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
          map_smul' := fun c x ↦ by apply GNSBimodule.ext; simp }
    let _ : NormedAlgebra ℚ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    let _ : NormedAlgebra ℝ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    let _ : NormedAlgebra ℝ (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    let Pvec : ℝ → (C.F →ₗ[ℂ] C.F) := fun t ↦
      { toFun := fun ξ ↦
          (NormedSpace.exp ((-t) • A) (toGNSBimodule C.F hσ ξ)).toVal
        map_add' := fun ξ η ↦ by simp [map_add]
        map_smul' := fun c ξ ↦ by
          change (NormedSpace.exp ((-t) • A) (toGNSBimodule C.F hσ (c • ξ))).toVal =
            c • (NormedSpace.exp ((-t) • A) (toGNSBimodule C.F hσ ξ)).toVal
          rw [LinearEquiv.map_smul, map_smul]; rfl }
    refine ⟨Pvec, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext ξ; simp [Pvec]; rfl
    · intro s t _ _
      ext ξ
      have hcomm : Commute ((-s) • A) ((-t) • A) :=
        ((Commute.refl A).smul_left (-s)).smul_right (-t)
      change (NormedSpace.exp ((-(s + t)) • A) (toGNSBimodule C.F hσ ξ)).toVal =
        (NormedSpace.exp ((-s) • A) (NormedSpace.exp ((-t) • A) (toGNSBimodule C.F hσ ξ))).toVal
      rw [neg_add, add_smul, NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp]
    · intro ξ
      have hcont_exp : Continuous (fun t : ℝ ↦ NormedSpace.exp ((-t) • A)
          (toGNSBimodule C.F hσ ξ)) := by
        have h1 : Continuous (fun t : ℝ ↦ (-t) • A) := continuous_neg.smul continuous_const
        let evX := ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (toGNSBimodule C.F hσ ξ)
        exact evX.continuous.comp (NormedSpace.exp_continuous.comp h1)
      exact hcont_exp.continuousOn
    · intro t M _
      let partCLM : Matrix ι ι ℂ →L[ℂ] GNSBimodule C.F hσ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ toGNSBimodule C.F hσ (C.partialMap B)
            map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
            map_smul' := fun c x ↦ by apply GNSBimodule.ext; simp }
      let Lclm : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := L.toContinuousLinearMap
      have hpow : ∀ (k : ℕ) (B : Matrix ι ι ℂ),
          (A ^ k) (partCLM B) = partCLM ((Lclm ^ k) B) := by
        intro k; induction k with
        | zero => intro B; simp
        | succ k ih =>
          intro B
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
          apply GNSBimodule.ext
          change Lvec (C.partialMap ((Lclm ^ k) B)) = C.partialMap (L ((Lclm ^ k) B))
          exact hinter _
      let evA : (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) →L[ℝ] GNSBimodule C.F hσ :=
        (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (partCLM M)).restrictScalars ℝ
      let evL : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →L[ℝ] GNSBimodule C.F hσ :=
        (partCLM.comp (ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) M)).restrictScalars ℝ
      have hsum1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • A)).map evA evA.continuous
      have hsum2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • Lclm)).map evL
        evL.continuous
      have hpartR : ∀ (r : ℝ) (B : Matrix ι ι ℂ), partCLM (r • B) = r • partCLM B :=
        fun r B ↦ (partCLM.restrictScalars ℝ).map_smul r B
      have heq : NormedSpace.exp ((-t) • A) (partCLM M) =
          partCLM (NormedSpace.exp ((-t) • Lclm) M) := by
        refine hsum1.unique (hsum2.congr_fun fun k ↦ ?_)
        change ((k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (partCLM M) =
          partCLM (((k.factorial : ℝ)⁻¹ • (((-t) • Lclm) ^ k)) M)
        simp_rw [smul_pow, FunLike.coe_smul, Pi.smul_apply]
        rw [hpartR, hpartR, hpow k M]
      have hsc : ((-t) • Lclm) = ((-t : ℂ) • Lclm) := by
        rw [← Complex.ofReal_neg]; exact (Complex.coe_smul (-t) Lclm).symm
      have heq' : NormedSpace.exp ((-t) • A) (partCLM M) =
          partCLM (NormedSpace.exp ((-t : ℂ) • Lclm) M) := by
        rwa [hsc] at heq
      exact congrArg (fun x : GNSBimodule C.F hσ ↦ x.toVal) heq'
    · intro t ξ _
      have hpow_J : ∀ (k : ℕ) (x : GNSBimodule C.F hσ),
          Jclm ((A ^ k) x) = (A ^ k) (Jclm x) := by
        intro k; induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, ← ih]
          apply GNSBimodule.ext
          change C.J (Lvec ((A ^ k) x).toVal) = Lvec (C.J ((A ^ k) x).toVal)
          exact hJ _
      have hsumE := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • A)
      let ev1 : (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) →L[ℝ] GNSBimodule C.F hσ :=
        Jclm.comp ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ)
          (toGNSBimodule C.F hσ ξ)).restrictScalars ℝ)
      let ev2 : (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) →L[ℝ] GNSBimodule C.F hσ :=
        (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ)
          (Jclm (toGNSBimodule C.F hσ ξ))).restrictScalars ℝ
      have heq := (hsumE.map ev1 ev1.continuous).unique ((hsumE.map ev2 ev2.continuous).congr_fun
        fun k ↦ ?_)
      · exact congrArg GNSBimodule.toVal heq
      · change Jclm (((k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (toGNSBimodule C.F hσ ξ)) =
          ((k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (Jclm (toGNSBimodule C.F hσ ξ))
        simp_rw [smul_pow, FunLike.coe_smul, Pi.smul_apply]
        rw [Jclm.map_smul, Jclm.map_smul, hpow_J k _]
    · intro s t ξ _
      let VsCLM : GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ toGNSBimodule C.F hσ (C.V s x.toVal)
            map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
            map_smul' := fun c x ↦ by apply GNSBimodule.ext; simp }
      have hpow_V : ∀ (k : ℕ) (x : GNSBimodule C.F hσ),
          (A ^ k) (VsCLM x) = VsCLM ((A ^ k) x) := by
        intro k; induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, ih]
          apply GNSBimodule.ext
          change Lvec (C.V s ((A ^ k) x).toVal) = C.V s (Lvec ((A ^ k) x).toVal)
          exact hV s _
      have hsumE := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • A)
      let ev1 : (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) →L[ℝ] GNSBimodule C.F hσ :=
        (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ)
          (VsCLM (toGNSBimodule C.F hσ ξ))).restrictScalars ℝ
      let ev2 : (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) →L[ℝ] GNSBimodule C.F hσ :=
        (VsCLM.restrictScalars ℝ).comp ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ)
          (toGNSBimodule C.F hσ ξ)).restrictScalars ℝ)
      have hVsR : ∀ (r : ℝ) (x : GNSBimodule C.F hσ), VsCLM (r • x) = r • VsCLM x :=
        fun r x ↦ (VsCLM.restrictScalars ℝ).map_smul r x
      have heq := (hsumE.map ev1 ev1.continuous).unique ((hsumE.map ev2 ev2.continuous).congr_fun
        fun k ↦ ?_)
      · exact congrArg GNSBimodule.toVal heq
      · change ((k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (VsCLM (toGNSBimodule C.F hσ ξ)) =
          VsCLM (((k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (toGNSBimodule C.F hσ ξ))
        simp_rw [smul_pow, FunLike.coe_smul, Pi.smul_apply]
        rw [hVsR, hVsR, hpow_V k _]
    · intro t ξ ht
      have hHerm : (((Real.exp (-2 * K * t) : ℝ) : ℂ) •
          semigroupExp L t (HilbertCStarBimodule.modInner ξ ξ) -
          HilbertCStarBimodule.modInner (Pvec t ξ) (Pvec t ξ)).IsHermitian := by
        have hM0 : (HilbertCStarBimodule.modInner ξ ξ)ᴴ = HilbertCStarBimodule.modInner ξ ξ :=
          (HilbertCStarBimodule.modInner_self_posSemidef ξ).isHermitian.eq
        have hPt : (semigroupExp L t (HilbertCStarBimodule.modInner ξ ξ))ᴴ =
            semigroupExp L t (HilbertCStarBimodule.modInner ξ ξ) := by
          rw [← (hL t ht).2.isStarPreserving.map_conjTranspose, hM0]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          modInner_conjTranspose, hPt, Complex.star_def, Complex.conj_ofReal]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun w ↦ ?_⟩
      rw [RCLike.nonneg_iff, and_iff_left (hHerm.im_star_dotProduct_mulVec_self w)]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp only [Pvec, LinearMap.coe_mk, AddHom.coe_mk, neg_mul, mul_zero, Real.exp_zero,
          Complex.ofReal_one, semigroupExp_zero, LinearMap.id_coe, id_eq, one_smul,
          neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
          RCLike.re_to_complex]
        change 0 ≤ (star w ⬝ᵥ
          (HilbertCStarBimodule.modInner ξ ξ - HilbertCStarBimodule.modInner ξ ξ) *ᵥ w).re
        rw [sub_self, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
      · let φ : Matrix ι ι ℂ →L[ℝ] ℝ :=
          Complex.reCLM.comp ((LinearMap.toContinuousLinearMap
            { toFun := fun M ↦ star w ⬝ᵥ (M *ᵥ w)
              map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
              map_smul' := fun (c : ℂ) A ↦ by
                rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
            ).restrictScalars ℝ)
        let bF := Module.finBasis ℂ (GNSBimodule C.F hσ)
        let fRe : Fin (Module.finrank ℂ (GNSBimodule C.F hσ)) → GNSBimodule C.F hσ →L[ℝ] ℝ :=
          fun i ↦ Complex.reCLM.comp ((bF.coord i).toContinuousLinearMap.restrictScalars ℝ)
        let fIm : Fin (Module.finrank ℂ (GNSBimodule C.F hσ)) → GNSBimodule C.F hσ →L[ℝ] ℝ :=
          fun i ↦ Complex.imCLM.comp ((bF.coord i).toContinuousLinearMap.restrictScalars ℝ)
        have hdecompF : ∀ x : GNSBimodule C.F hσ,
            x = ∑ i, (fRe i x • bF i + fIm i x • (Complex.I • bF i)) := fun x ↦ by
          conv_lhs => rw [← bF.sum_repr x]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hz : bF.repr x i = (fRe i x : ℂ) + (fIm i x : ℂ) * Complex.I :=
            (Complex.re_add_im _).symm
          change (bF.repr x i) • bF i = (fRe i x : ℂ) • bF i + (fIm i x : ℂ) • (Complex.I • bF i)
          rw [hz, add_smul, mul_smul]
        have hbilinAt : ∀ (B : GNSBimodule C.F hσ →ₗ[ℝ] GNSBimodule C.F hσ →ₗ[ℝ] ℝ)
            (γ : ℝ → GNSBimodule C.F hσ) (γ' : GNSBimodule C.F hσ) (s : ℝ),
            HasDerivAt γ γ' s →
            HasDerivAt (fun u : ℝ ↦ B (γ u) (γ u)) (B γ' (γ s) + B (γ s) γ') s :=
          fun B γ γ' s hγ ↦ by
            have hbilin_expand : ∀ x y : GNSBimodule C.F hσ, B x y =
                ∑ i, ∑ j,
                  ((fRe i x * fRe j y) * B (bF i) (bF j) +
                   (fRe i x * fIm j y) * B (bF i) (Complex.I • bF j) +
                   (fIm i x * fRe j y) * B (Complex.I • bF i) (bF j) +
                   (fIm i x * fIm j y) * B (Complex.I • bF i) (Complex.I • bF j)) := by
              intro x y
              conv_lhs => arg 1; arg 2; rw [hdecompF x]
              rw [map_sum, LinearMap.sum_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
                LinearMap.smul_apply]
              conv_lhs => arg 1; arg 2; arg 2; rw [hdecompF y]
              conv_lhs => arg 2; arg 2; arg 2; rw [hdecompF y]
              simp only [map_sum, map_add, map_smul, smul_eq_mul, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            have hexp : (fun u : ℝ ↦ B (γ u) (γ u)) = fun u : ℝ ↦
                ∑ i, ∑ j,
                  ((fRe i (γ u) * fRe j (γ u)) * B (bF i) (bF j) +
                   (fRe i (γ u) * fIm j (γ u)) * B (bF i) (Complex.I • bF j) +
                   (fIm i (γ u) * fRe j (γ u)) * B (Complex.I • bF i) (bF j) +
                   (fIm i (γ u) * fIm j (γ u)) * B (Complex.I • bF i) (Complex.I • bF j)) := by
              ext u; exact hbilin_expand (γ u) (γ u)
            rw [hexp]
            have hdRe : ∀ i, HasDerivAt (fun u ↦ fRe i (γ u)) (fRe i γ') s :=
              fun i ↦ (fRe i).hasFDerivAt.comp_hasDerivAt s hγ
            have hdIm : ∀ i, HasDerivAt (fun u ↦ fIm i (γ u)) (fIm i γ') s :=
              fun i ↦ (fIm i).hasFDerivAt.comp_hasDerivAt s hγ
            refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
              HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
                ((((((hdRe i).mul (hdRe j)).mul_const (B (bF i) (bF j))).fun_add
                  (((hdRe i).mul (hdIm j)).mul_const (B (bF i) (Complex.I • bF j)))).fun_add
                  (((hdIm i).mul (hdRe j)).mul_const (B (Complex.I • bF i) (bF j)))).fun_add
                  (((hdIm i).mul (hdIm j)).mul_const (B (Complex.I • bF i) (Complex.I • bF j))))
              ).congr_deriv ?_
            rw [hbilin_expand γ' (γ s), hbilin_expand (γ s) γ', ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        let γ : ℝ → GNSBimodule C.F hσ := fun s ↦
          NormedSpace.exp ((-(t - s)) • A) (toGNSBimodule C.F hσ ξ)
        have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (A (γ s)) s := fun s ↦ by
          have hd := (hasDerivAt_negExp_apply A (toGNSBimodule C.F hσ ξ) (t - s)).scomp s
            ((hasDerivAt_const s t).sub (hasDerivAt_id' s))
          refine hd.congr_deriv ?_
          simp [γ]
        let g : ℝ → ℝ := fun s ↦
          Real.exp (-2 * K * s) *
            φ (semigroupExp L s (HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal))
        let g' : ℝ → ℝ := fun s ↦
          2 * Real.exp (-2 * K * s) *
            φ (semigroupExp L s
              ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec (γ s).toVal) (γ s).toVal +
                HilbertCStarBimodule.modInner (γ s).toVal (Lvec (γ s).toVal) -
                L (HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal)) -
                (K : ℂ) • HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
          have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * K * u))
              (-2 * K * Real.exp (-2 * K * s)) s := by
            refine ((Real.hasDerivAt_exp (-2 * K * s)).comp s
              ((hasDerivAt_id s).const_mul (-2 * K))).congr_deriv ?_
            ring
          let b_mat := Module.finBasis ℂ (Matrix ι ι ℂ)
          have hdecomp : ∀ M : Matrix ι ι ℂ, M = ∑ k, b_mat.repr M k • b_mat k := fun M ↦
            (b_mat.sum_repr M).symm
          let reCoord : _ → Matrix ι ι ℂ →L[ℝ] ℝ := fun k ↦
            Complex.reCLM.comp ((b_mat.coord k).toContinuousLinearMap.restrictScalars ℝ)
          let imCoord : _ → Matrix ι ι ℂ →L[ℝ] ℝ := fun k ↦
            Complex.imCLM.comp ((b_mat.coord k).toContinuousLinearMap.restrictScalars ℝ)
          have hsem_eq : (fun u : ℝ ↦
              φ (semigroupExp L u (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal))) =
              fun u : ℝ ↦ ∑ k,
                ((reCoord k (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal)) *
                  φ (semigroupExp L u (b_mat k)) +
                (imCoord k (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal)) *
                  φ (semigroupExp L u (Complex.I • b_mat k))) := by
            ext u
            have hM := hdecomp (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal)
            conv_lhs => rw [hM]
            simp only [map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hz : b_mat.repr (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal) k =
                (reCoord k (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal) : ℂ) +
                (imCoord k (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal) : ℂ) *
                  Complex.I :=
              (Complex.re_add_im _).symm
            rw [hz, add_smul, mul_smul, map_add, map_add,
              map_smul (semigroupExp L u), map_smul (semigroupExp L u),
              Complex.coe_smul, Complex.coe_smul,
              map_smul φ, map_smul φ, smul_eq_mul, smul_eq_mul]
          have hre_deriv : ∀ k, HasDerivAt
              (fun u : ℝ ↦
                reCoord k (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal))
              (reCoord k (HilbertCStarBimodule.modInner (Lvec (γ s).toVal) (γ s).toVal +
                HilbertCStarBimodule.modInner (γ s).toVal (Lvec (γ s).toVal))) s := fun k ↦ by
            let Bk : GNSBimodule C.F hσ →ₗ[ℝ] GNSBimodule C.F hσ →ₗ[ℝ] ℝ :=
              { toFun := fun x ↦
                  { toFun := fun y ↦ reCoord k (HilbertCStarBimodule.modInner x.toVal y.toVal)
                    map_add' := fun y₁ y₂ ↦ by
                      simp [HilbertCStarBimodule.modInner_add_right, map_add]
                    map_smul' := fun r y ↦ by
                      change reCoord k (HilbertCStarBimodule.modInner x.toVal ((r : ℂ) • y.toVal)) =
                        r * reCoord k (HilbertCStarBimodule.modInner x.toVal y.toVal)
                      rw [HilbertCStarBimodule.modInner_smul_right, Complex.coe_smul, map_smul,
                        smul_eq_mul] }
                map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
                  simp [HilbertCStarBimodule.modInner_add_left, map_add]
                map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
                  change reCoord k (HilbertCStarBimodule.modInner ((r : ℂ) • x.toVal) y.toVal) =
                    r * reCoord k (HilbertCStarBimodule.modInner x.toVal y.toVal)
                  rw [HilbertCStarBimodule.modInner_smul_left, Complex.star_def,
                    Complex.conj_ofReal, Complex.coe_smul, map_smul, smul_eq_mul] }
            convert hbilinAt Bk γ (A (γ s)) s (hγ_deriv s) using 1
            simp [Bk, A, map_add]; rfl
          have him_deriv : ∀ k, HasDerivAt
              (fun u : ℝ ↦
                imCoord k (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal))
              (imCoord k (HilbertCStarBimodule.modInner (Lvec (γ s).toVal) (γ s).toVal +
                HilbertCStarBimodule.modInner (γ s).toVal (Lvec (γ s).toVal))) s := fun k ↦ by
            let Bk : GNSBimodule C.F hσ →ₗ[ℝ] GNSBimodule C.F hσ →ₗ[ℝ] ℝ :=
              { toFun := fun x ↦
                  { toFun := fun y ↦ imCoord k (HilbertCStarBimodule.modInner x.toVal y.toVal)
                    map_add' := fun y₁ y₂ ↦ by
                      simp [HilbertCStarBimodule.modInner_add_right, map_add]
                    map_smul' := fun r y ↦ by
                      change imCoord k (HilbertCStarBimodule.modInner x.toVal ((r : ℂ) • y.toVal)) =
                        r * imCoord k (HilbertCStarBimodule.modInner x.toVal y.toVal)
                      rw [HilbertCStarBimodule.modInner_smul_right, Complex.coe_smul, map_smul,
                        smul_eq_mul] }
                map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
                  simp [HilbertCStarBimodule.modInner_add_left, map_add]
                map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
                  change imCoord k (HilbertCStarBimodule.modInner ((r : ℂ) • x.toVal) y.toVal) =
                    r * imCoord k (HilbertCStarBimodule.modInner x.toVal y.toVal)
                  rw [HilbertCStarBimodule.modInner_smul_left, Complex.star_def,
                    Complex.conj_ofReal, Complex.coe_smul, map_smul, smul_eq_mul] }
            convert hbilinAt Bk γ (A (γ s)) s (hγ_deriv s) using 1
            simp [Bk, A, map_add]; rfl
          have hφ_sem : ∀ M : Matrix ι ι ℂ, HasDerivAt (fun u : ℝ ↦ φ (semigroupExp L u M))
              (-φ (L (semigroupExp L s M))) s := fun M ↦ by
            have hd := φ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_semigroupExp L M s)
            rw [map_neg] at hd
            exact hd
          have hsum_deriv : HasDerivAt
              (fun u : ℝ ↦
                φ (semigroupExp L u (HilbertCStarBimodule.modInner (γ u).toVal (γ u).toVal)))
              (φ (semigroupExp L s
                (HilbertCStarBimodule.modInner (Lvec (γ s).toVal) (γ s).toVal +
                  HilbertCStarBimodule.modInner (γ s).toVal (Lvec (γ s).toVal) -
                  L (HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal)))) s := by
            rw [hsem_eq]
            convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
              ((hre_deriv k).mul (hφ_sem (b_mat k))).add
                ((him_deriv k).mul (hφ_sem (Complex.I • b_mat k))) using 1
            let D1 := HilbertCStarBimodule.modInner (Lvec (γ s).toVal) (γ s).toVal +
              HilbertCStarBimodule.modInner (γ s).toVal (Lvec (γ s).toVal)
            let D0 := HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal
            have hφ_decomp : ∀ M : Matrix ι ι ℂ, φ (semigroupExp L s M) =
                ∑ k, ((reCoord k M) * φ (semigroupExp L s (b_mat k)) +
                  (imCoord k M) * φ (semigroupExp L s (Complex.I • b_mat k))) := fun M ↦ by
              conv_lhs => rw [hdecomp M]
              simp only [map_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hz : b_mat.repr M k = (reCoord k M : ℂ) + (imCoord k M : ℂ) * Complex.I :=
                (Complex.re_add_im _).symm
              rw [hz, add_smul, mul_smul, map_add, map_add,
                map_smul (semigroupExp L s), map_smul (semigroupExp L s),
                Complex.coe_smul, Complex.coe_smul,
                map_smul φ, map_smul φ, smul_eq_mul, smul_eq_mul]
            have hD1_eq := hφ_decomp D1
            have hLD0_eq : φ (semigroupExp L s (L D0)) =
                ∑ k, ((reCoord k D0) * φ (L (semigroupExp L s (b_mat k))) +
                  (imCoord k D0) * φ (L (semigroupExp L s (Complex.I • b_mat k)))) := by
              have hcomm : φ (semigroupExp L s (L D0)) = φ (L (semigroupExp L s D0)) :=
                congrArg φ (LinearMap.congr_fun (semigroupExp_comm_self L s) D0)
              rw [hcomm]
              conv_lhs => arg 2; arg 2; rw [hdecomp D0]
              simp only [map_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hz : b_mat.repr D0 k = (reCoord k D0 : ℂ) + (imCoord k D0 : ℂ) * Complex.I :=
                (Complex.re_add_im _).symm
              rw [hz, add_smul, mul_smul, map_add, map_add, map_add,
                map_smul (semigroupExp L s), map_smul (semigroupExp L s),
                map_smul L, map_smul L,
                Complex.coe_smul, Complex.coe_smul,
                map_smul φ, map_smul φ, smul_eq_mul, smul_eq_mul]
            rw [map_sub, map_sub, hD1_eq, hLD0_eq, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hring : ∀ a b c d : ℝ, (a + b) - (c + d) = (a + -c) + (b + -d) :=
              fun _ _ _ _ ↦ by ring
            rw [hring]; ring
          refine (hexp.mul hsum_deriv).congr_deriv ?_
          have hhalf : φ (semigroupExp L s ((1 / 2 : ℂ) •
              (HilbertCStarBimodule.modInner (Lvec (γ s).toVal) (γ s).toVal +
                HilbertCStarBimodule.modInner (γ s).toVal (Lvec (γ s).toVal) -
                L (HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal)))) =
              (1 / 2 : ℝ) * φ (semigroupExp L s
                (HilbertCStarBimodule.modInner (Lvec (γ s).toVal) (γ s).toVal +
                  HilbertCStarBimodule.modInner (γ s).toVal (Lvec (γ s).toVal) -
                  L (HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal))) := by
            rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
              map_smul (semigroupExp L s) ((1 / 2 : ℝ) : ℂ)]
            change φ ((1 / 2 : ℝ) • semigroupExp L s _) = _
            rw [map_smul φ, smul_eq_mul]
          have hKterm : φ (semigroupExp L s ((K : ℂ) •
              HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal)) =
              K * φ (semigroupExp L s (HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal)) := by
            rw [map_smul (semigroupExp L s) ((K : ℝ) : ℂ)]
            change φ (K • semigroupExp L s
              (HilbertCStarBimodule.modInner (γ s).toVal (γ s).toVal)) = _
            rw [map_smul φ, smul_eq_mul]
          dsimp only [g']
          conv_rhs => rw [map_sub (semigroupExp L s), map_sub φ, hhalf, hKterm]
          ring
        have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
            (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
            fun s hs ↦ ?_
          rw [interior_Icc] at hs
          rw [(hg_deriv s).deriv]
          have hpos_mat := (hL s hs.1.le).2.posSemidef (hG2 (γ s).toVal)
          have hnonneg_w := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos_mat).2 w
          exact mul_nonneg (by positivity) ((RCLike.nonneg_iff.mp hnonneg_w).1)
        have h0t := hg_mono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
        have hg0 : g 0 = φ (HilbertCStarBimodule.modInner (Pvec t ξ) (Pvec t ξ)) := by
          simp [g, γ, Pvec]
        have hgt : g t = φ (((Real.exp (-2 * K * t) : ℝ) : ℂ) •
            semigroupExp L t (HilbertCStarBimodule.modInner ξ ξ)) := by
          dsimp [g, γ]
          rw [sub_self, neg_zero, zero_smul, NormedSpace.exp_zero,
            one_apply_eq_self, map_smul, smul_eq_mul]
          rfl
        rw [hg0, hgt] at h0t
        have hsub := sub_nonneg.mpr h0t
        rw [← map_sub] at hsub
        exact hsub

omit [Nonempty ι] in
private lemma matrixCpow_mul_self_comm {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) (z : ℂ) :
    matrixCpow σ z * σ = σ * matrixCpow σ z := by
  have h := (matrixCpow_commute hσ z 1).eq
  rwa [matrixCpow_one hσ] at h

/-- Modular equivariance of the bimodule inner product:
$(V_t \xi \mid V_t \eta) = \Delta_\sigma^{it}(\xi \mid \eta)$ for all $t \in \mathbb{R}$. -/
lemma modInner_V (t : ℝ) (ξ η : C.F) :
    HilbertCStarBimodule.modInner (C.V t ξ) (C.V t η) =
      modularPower σ (Complex.I * t) (HilbertCStarBimodule.modInner ξ η) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_normTrace_mul_eq_zero fun A ↦ ?_
  rw [Matrix.mul_sub, normTrace_sub, sub_eq_zero]
  have hdet : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  let B : Matrix ι ι ℂ := A * σ⁻¹
  have hBσ : B * σ = A := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul σ hdet, Matrix.mul_one]
  have hR : HilbertCStarBimodule.rightAct (C.V t η) B =
      C.V t (HilbertCStarBimodule.rightAct η (modularPower σ (-Complex.I * t) B)) := by
    have hb := C.V_bimod t 1 η (modularPower σ (-Complex.I * t) B)
    rw [HilbertCStarBimodule.leftAct_one, modularPower_one_mat hσ, HilbertCStarBimodule.leftAct_one,
      ← modularPower_add hσ, show Complex.I * (t : ℂ) + -Complex.I * t = 0 by ring,
      modularPower_zero hσ] at hb
    exact hb.symm
  calc normTrace (A * HilbertCStarBimodule.modInner (C.V t ξ) (C.V t η))
      = normTrace (HilbertCStarBimodule.modInner (C.V t ξ) (C.V t η) * (B * σ)) := by
        rw [← hBσ, normTrace_mul_comm]
    _ = gnsBimoduleInner σ (C.V t ξ) (HilbertCStarBimodule.rightAct (C.V t η) B) := by
        rw [← Matrix.mul_assoc, ← modInner_rightAct_right, gnsBimoduleInner_def]
    _ = gnsBimoduleInner σ (C.V t ξ)
          (C.V t (HilbertCStarBimodule.rightAct η (modularPower σ (-Complex.I * t) B))) := by
        rw [hR]
    _ = gnsBimoduleInner σ ξ
          (HilbertCStarBimodule.rightAct η (modularPower σ (-Complex.I * t) B)) :=
        C.V_isometry t _ _
    _ = normTrace (HilbertCStarBimodule.modInner ξ η *
          (matrixCpow σ (-Complex.I * t) * (A * σ⁻¹) * matrixCpow σ (Complex.I * t)) * σ) := by
        simp only [gnsBimoduleInner_def, modInner_rightAct_right, modularPower_def, neg_mul,
          neg_neg, B]
    _ = normTrace (A * modularPower σ (Complex.I * t) (HilbertCStarBimodule.modInner ξ η)) := by
        have hinner_eq :
            matrixCpow σ (-Complex.I * t) * (A * σ⁻¹) * matrixCpow σ (Complex.I * t) * σ =
              matrixCpow σ (-Complex.I * t) * A * matrixCpow σ (Complex.I * t) := by
          calc matrixCpow σ (-Complex.I * t) * (A * σ⁻¹) * matrixCpow σ (Complex.I * t) * σ
              = matrixCpow σ (-Complex.I * t) * A * σ⁻¹ *
                  (matrixCpow σ (Complex.I * t) * σ) := by simp only [Matrix.mul_assoc]
            _ = matrixCpow σ (-Complex.I * t) * A * σ⁻¹ *
                  (σ * matrixCpow σ (Complex.I * t)) := by
                rw [matrixCpow_mul_self_comm hσ (Complex.I * t)]
            _ = matrixCpow σ (-Complex.I * t) * A * (σ⁻¹ * σ) *
                  matrixCpow σ (Complex.I * t) := by simp only [Matrix.mul_assoc]
            _ = matrixCpow σ (-Complex.I * t) * A * matrixCpow σ (Complex.I * t) := by
                rw [Matrix.nonsing_inv_mul σ hdet, Matrix.mul_one]
        rw [Matrix.mul_assoc (HilbertCStarBimodule.modInner ξ η) _ σ, hinner_eq]
        rw [← Matrix.mul_assoc, normTrace_mul_comm _ (matrixCpow σ (Complex.I * t))]
        simp only [modularPower_def, Matrix.mul_assoc, neg_mul]
        rw [normTrace_mul_comm A _]
        simp only [Matrix.mul_assoc]

private lemma fodcGenerator_isSkewSymmetric :
    ∀ x y : GNSBimodule C.F hσ,
      ⟪fodcGenerator C x, y⟫_ℂ = -⟪x, fodcGenerator C y⟫_ℂ := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  intro x y
  have hconst : ∀ t : ℝ, ⟪NormedSpace.exp ((t : ℂ) • fodcGenerator C) x,
      NormedSpace.exp ((t : ℂ) • fodcGenerator C) y⟫_ℂ = ⟪x, y⟫_ℂ := fun t ↦ by
    have hx : toGNSBimodule C.F hσ x.toVal = x := rfl
    have hy : toGNSBimodule C.F hσ y.toVal = y := rfl
    rw [← hx, ← hy, exp_fodcGenerator_real C t x.toVal, exp_fodcGenerator_real C t y.toVal]
    exact C.V_isometry t x.toVal y.toVal
  have hV : ∀ ζ : GNSBimodule C.F hσ,
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C) ζ)
        (fodcGenerator C ζ) 0 := fun ζ ↦ by
    let _ : NormedAlgebra ℝ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    have hof : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C))
        (fodcGenerator C) 0 := by
      simpa [Complex.coe_smul] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) (fodcGenerator C) 0
    have hclm := ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) ζ).restrictScalars
      ℝ).hasFDerivAt (x := NormedSpace.exp ((0 : ℂ) • fodcGenerator C)) |>.comp_hasDerivAt 0 hof
    simpa [Function.comp_def] using hclm
  have hd : HasDerivAt (fun t : ℝ ↦ ⟪NormedSpace.exp ((t : ℂ) • fodcGenerator C) x,
      NormedSpace.exp ((t : ℂ) • fodcGenerator C) y⟫_ℂ)
      (⟪fodcGenerator C x, y⟫_ℂ + ⟪x, fodcGenerator C y⟫_ℂ) 0 := by
    simpa [add_comm] using (hV x).inner ℂ (hV y)
  have hc : HasDerivAt (fun t : ℝ ↦ ⟪NormedSpace.exp ((t : ℂ) • fodcGenerator C) x,
      NormedSpace.exp ((t : ℂ) • fodcGenerator C) y⟫_ℂ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) ⟪x, y⟫_ℂ).congr_of_eventuallyEq (Filter.Eventually.of_forall hconst)
  exact eq_neg_of_add_eq_zero_left (hc.unique hd).symm

private lemma conj_vecGenerator_preserves
    (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L) (K : ℝ)
    (T : C.F →ₗ[ℂ] C.F)
    (hinter : ∀ A : Matrix ι ι ℂ, T (C.partialMap A) = C.partialMap (L A))
    (hJ : ∀ ξ : C.F, C.J (T ξ) = T (C.J ξ))
    (hG2 : ∀ ξ : C.F,
      ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (T ξ) ξ +
        HilbertCStarBimodule.modInner ξ (T ξ) -
        L (HilbertCStarBimodule.modInner ξ ξ)) -
        (K : ℂ) • HilbertCStarBimodule.modInner ξ ξ).PosSemidef)
    (t : ℝ) :
    let Tt : C.F →ₗ[ℂ] C.F := (C.V t).comp (T.comp (C.V (-t)))
    (∀ A : Matrix ι ι ℂ, Tt (C.partialMap A) = C.partialMap (L A)) ∧
    (∀ ξ : C.F, C.J (Tt ξ) = Tt (C.J ξ)) ∧
    ∀ ξ : C.F,
      ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Tt ξ) ξ +
        HilbertCStarBimodule.modInner ξ (Tt ξ) -
        L (HilbertCStarBimodule.modInner ξ ξ)) -
        (K : ℂ) • HilbertCStarBimodule.modInner ξ ξ).PosSemidef := by
  intro Tt
  have hVid : ∀ ζ : C.F, C.V t (C.V (-t) ζ) = ζ := fun ζ ↦ by
    rw [← LinearMap.comp_apply, ← C.V_add, add_neg_cancel, C.V_zero, LinearMap.id_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro A
    dsimp only [Tt, LinearMap.comp_apply]
    have h1 : C.V (-t) (C.partialMap A) = C.partialMap (modularPower σ (Complex.I * (-t : ℝ)) A) :=
      (C.partialMap_modular (-t) A).symm
    rw [h1, hinter, ← C.partialMap_modular t,
      hL.isGNSSymmetric_commute_modularPower hσ hsym (Complex.I * (-t : ℝ)) A,
      ← modularPower_add hσ]
    have hexp0 : Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [hexp0, modularPower_zero hσ]
  · intro ξ
    dsimp only [Tt, LinearMap.comp_apply]
    rw [C.J_comm_V, hJ, C.J_comm_V]
  · intro ξ
    dsimp only [Tt, LinearMap.comp_apply]
    set η : C.F := C.V (-t) ξ
    have hξ : ξ = C.V t η := (hVid ξ).symm
    have hG2η := hG2 η
    let U : Matrix ι ι ℂ := matrixCpow σ (Complex.I * t)
    have hUconj : Uᴴ = matrixCpow σ (-Complex.I * t) := by
      rw [matrixCpow_conjTranspose hσ]; congr 1; simp [mul_comm]
    have hmod_eq : ∀ X : Matrix ι ι ℂ,
        modularPower σ (Complex.I * t) X = U * X * Uᴴ := fun X ↦ by
      rw [modularPower_def, hUconj, neg_mul]
    have hLinner0 : L (HilbertCStarBimodule.modInner (C.V t η) (C.V t η)) =
        U * L (HilbertCStarBimodule.modInner η η) * Uᴴ := by
      rw [modInner_V C t η η,
        hL.isGNSSymmetric_commute_modularPower hσ hsym (Complex.I * t) _, hmod_eq]
    have hinner1 : HilbertCStarBimodule.modInner (C.V t (T η)) (C.V t η) =
        U * HilbertCStarBimodule.modInner (T η) η * Uᴴ := by rw [modInner_V C t (T η) η, hmod_eq]
    have hinner2 : HilbertCStarBimodule.modInner (C.V t η) (C.V t (T η)) =
        U * HilbertCStarBimodule.modInner η (T η) * Uᴴ := by rw [modInner_V C t η (T η), hmod_eq]
    have hinner0 : HilbertCStarBimodule.modInner (C.V t η) (C.V t η) =
        U * HilbertCStarBimodule.modInner η η * Uᴴ := by rw [modInner_V C t η η, hmod_eq]
    have hconj_eq :
        ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (C.V t (T η)) (C.V t η) +
          HilbertCStarBimodule.modInner (C.V t η) (C.V t (T η)) -
          L (HilbertCStarBimodule.modInner (C.V t η) (C.V t η))) -
          (K : ℂ) • HilbertCStarBimodule.modInner (C.V t η) (C.V t η)) =
        U * (((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (T η) η +
          HilbertCStarBimodule.modInner η (T η) -
          L (HilbertCStarBimodule.modInner η η)) -
          (K : ℂ) • HilbertCStarBimodule.modInner η η)) * Uᴴ := by
      rw [hLinner0, hinner1, hinner2, hinner0]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hξ, hconj_eq]
    exact hG2η.mul_mul_conjTranspose_same U

private lemma exists_vecGenerator_comm_V_of_exists_vecGenerator
    (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L) (K : ℝ)
    (Lvec : C.F →ₗ[ℂ] C.F)
    (hinter : ∀ A : Matrix ι ι ℂ, Lvec (C.partialMap A) = C.partialMap (L A))
    (hJ : ∀ ξ : C.F, C.J (Lvec ξ) = Lvec (C.J ξ))
    (hG2 : ∀ ξ : C.F,
      ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec ξ) ξ +
        HilbertCStarBimodule.modInner ξ (Lvec ξ) -
        L (HilbertCStarBimodule.modInner ξ ξ)) -
        (K : ℂ) • HilbertCStarBimodule.modInner ξ ξ).PosSemidef) :
    ∃ Lvec' : C.F →ₗ[ℂ] C.F,
      (∀ A : Matrix ι ι ℂ, Lvec' (C.partialMap A) = C.partialMap (L A)) ∧
      (∀ ξ : C.F, C.J (Lvec' ξ) = Lvec' (C.J ξ)) ∧
      (∀ (s : ℝ) (ξ : C.F), Lvec' (C.V s ξ) = C.V s (Lvec' ξ)) ∧
      ∀ ξ : C.F,
        ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec' ξ) ξ +
          HilbertCStarBimodule.modInner ξ (Lvec' ξ) -
          L (HilbertCStarBimodule.modInner ξ ξ)) -
          (K : ℂ) • HilbertCStarBimodule.modInner ξ ξ).PosSemidef := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  let E := GNSBimodule C.F hσ
  let d := Module.finrank ℂ E
  let H : E →ₗ[ℂ] E := (Complex.I • fodcGenerator C).toLinearMap
  have hH_sym : H.IsSymmetric := fun x y ↦ by
    change ⟪Complex.I • fodcGenerator C x, y⟫_ℂ = ⟪x, Complex.I • fodcGenerator C y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_I,
      fodcGenerator_isSkewSymmetric C x y]; ring
  let b : OrthonormalBasis (Fin d) ℂ E := hH_sym.eigenvectorBasis rfl
  let μ : Fin d → ℝ := hH_sym.eigenvalues rfl
  have hG_eig : ∀ i : Fin d, fodcGenerator C (b i) = (-Complex.I * (μ i : ℂ)) • b i := fun i ↦ by
    have hHi : Complex.I • fodcGenerator C (b i) = (μ i : ℂ) • b i :=
      hH_sym.apply_eigenvectorBasis rfl i
    calc fodcGenerator C (b i)
        = (-Complex.I) • (Complex.I • fodcGenerator C (b i)) := by
          rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = (-Complex.I) • ((μ i : ℂ) • b i) := by rw [hHi]
      _ = (-Complex.I * (μ i : ℂ)) • b i := by rw [smul_smul]
  have hV_eig : ∀ (t : ℝ) (i : Fin d),
      C.V t (b i).toVal = Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ)) • (b i).toVal := by
    intro t i
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    have hpow : ∀ n : ℕ, (((t : ℂ) • fodcGenerator C) ^ n) (b i) =
        ((-Complex.I * (μ i : ℂ) * (t : ℂ)) ^ n) • b i := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
          map_smul, smul_apply, hG_eig i, smul_smul, smul_smul, pow_succ']
        congr 1; ring
    have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • fodcGenerator C)).mapL
      (ContinuousLinearMap.apply ℂ E (b i))
    have hsum_eig : HasSum (fun n : ℕ ↦
        ((n.factorial : ℂ)⁻¹ * (-Complex.I * (μ i : ℂ) * (t : ℂ)) ^ n) • b i)
        (Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ)) • b i) := by
      have hexp :=
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-Complex.I * (μ i : ℂ) * (t : ℂ)))
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      simpa [smul_eq_mul] using hexp.smul_const (b i)
    have hexp_eq : NormedSpace.exp ((t : ℂ) • fodcGenerator C) (b i) =
        Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ)) • b i := by
      refine hsum.unique (hsum_eig.congr_fun fun n ↦ ?_)
      simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow n, smul_smul]
    have hv := exp_fodcGenerator_real C t (b i).toVal
    have hbi : toGNSBimodule C.F hσ (b i).toVal = b i := rfl
    rw [hbi, hexp_eq] at hv
    exact congrArg GNSBimodule.toVal hv.symm
  let Good : (C.F →ₗ[ℂ] C.F) → Prop := fun T ↦
    (∀ A : Matrix ι ι ℂ, T (C.partialMap A) = C.partialMap (L A)) ∧
    (∀ ξ : C.F, C.J (T ξ) = T (C.J ξ)) ∧
    ∀ ξ : C.F,
      ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (T ξ) ξ +
        HilbertCStarBimodule.modInner ξ (T ξ) -
        L (HilbertCStarBimodule.modInner ξ ξ)) -
        (K : ℂ) • HilbertCStarBimodule.modInner ξ ξ).PosSemidef
  let step : ℝ → (C.F →ₗ[ℂ] C.F) → (C.F →ₗ[ℂ] C.F) := fun ω T ↦
    (1 / 2 : ℂ) • (T + (C.V (Real.pi / ω)).comp (T.comp (C.V (-Real.pi / ω))))
  have hstep_pres : ∀ (ω : ℝ) (T : C.F →ₗ[ℂ] C.F), Good T → Good (step ω T) := by
    rintro ω T ⟨hTi, hTJ, hTG⟩
    have hconj := conj_vecGenerator_preserves C hL hsym K T hTi hTJ hTG (Real.pi / ω)
    rw [show -(Real.pi / ω) = -Real.pi / ω by ring] at hconj
    rcases hconj with ⟨hci, hcJ, hcG⟩
    refine ⟨fun A ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
    · simp only [step, LinearMap.smul_apply, LinearMap.add_apply, hTi A, hci A]
      rw [← two_smul ℂ (C.partialMap (L A)), smul_smul]; norm_num
    · simp only [step, LinearMap.smul_apply, LinearMap.add_apply, map_smulₛₗ, map_add, hTJ ξ,
        hcJ ξ, one_div, map_inv₀, Complex.conj_ofNat]
    · set M := HilbertCStarBimodule.modInner ξ ξ
      set T' := (C.V (Real.pi / ω)).comp (T.comp (C.V (-Real.pi / ω)))
      have hG_comb :
          ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (step ω T ξ) ξ +
            HilbertCStarBimodule.modInner ξ (step ω T ξ) - L M) - (K : ℂ) • M) =
          (1 / 2 : ℝ) •
            (((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (T ξ) ξ +
              HilbertCStarBimodule.modInner ξ (T ξ) - L M) - (K : ℂ) • M) +
             ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (T' ξ) ξ +
              HilbertCStarBimodule.modInner ξ (T' ξ) - L M) - (K : ℂ) • M)) := by
        have hstep_ξ : step ω T ξ = (1 / 2 : ℂ) • (T ξ + T' ξ) := rfl
        rw [hstep_ξ, HilbertCStarBimodule.modInner_smul_left,
          HilbertCStarBimodule.modInner_smul_right,
          HilbertCStarBimodule.modInner_add_left, HilbertCStarBimodule.modInner_add_right,
          show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]
        ext p q
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
          smul_eq_mul]
        push_cast; ring
      rw [hG_comb]
      exact (hTG ξ |>.add (hcG ξ)).smul (by norm_num)
  let freqs : List ℝ :=
    ((Finset.univ : Finset (Fin d × Fin d)).image fun p ↦ μ p.1 - μ p.2).filter (· ≠ 0) |>.toList
  let Lvec' : C.F →ₗ[ℂ] C.F := freqs.foldl (fun T ω ↦ step ω T) Lvec
  have hfold_pres : ∀ (l : List ℝ) (T : C.F →ₗ[ℂ] C.F),
      Good T → Good (l.foldl (fun S ω ↦ step ω S) T) := by
    intro l; induction l with
    | nil => intro T hT; exact hT
    | cons ω l ih => intro T hT; rw [List.foldl_cons]; exact ih (step ω T) (hstep_pres ω T hT)
  rcases hfold_pres freqs Lvec ⟨hinter, hJ, hG2⟩ with ⟨hinter', hJ', hG2'⟩
  have hV_inner : ∀ (t : ℝ) (i : Fin d) (ζ : C.F),
      ⟪b i, toGNSBimodule C.F hσ (C.V t ζ)⟫_ℂ =
        Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ)) *
          ⟪b i, toGNSBimodule C.F hσ ζ⟫_ℂ := by
    intro t i ζ
    have hVid : C.V t (C.V (-t) (b i).toVal) = (b i).toVal := by
      rw [← LinearMap.comp_apply, ← C.V_add, add_neg_cancel, C.V_zero, LinearMap.id_apply]
    have hadj : gnsBimoduleInner σ (C.V t ζ) (b i).toVal =
        gnsBimoduleInner σ ζ (C.V (-t) (b i).toVal) := by
      conv_lhs => rw [← hVid]
      exact C.V_isometry t _ _
    have hVi : toGNSBimodule C.F hσ (C.V (-t) (b i).toVal) =
        Complex.exp (-Complex.I * (μ i : ℂ) * ((-t : ℝ) : ℂ)) • b i :=
      GNSBimodule.ext (hV_eig (-t) i)
    calc ⟪b i, toGNSBimodule C.F hσ (C.V t ζ)⟫_ℂ
        = star ⟪toGNSBimodule C.F hσ (C.V t ζ), b i⟫_ℂ := (inner_conj_symm _ _).symm
      _ = star ⟪toGNSBimodule C.F hσ ζ, toGNSBimodule C.F hσ (C.V (-t) (b i).toVal)⟫_ℂ :=
          congrArg star hadj
      _ = ⟪toGNSBimodule C.F hσ (C.V (-t) (b i).toVal), toGNSBimodule C.F hσ ζ⟫_ℂ :=
          inner_conj_symm _ _
      _ = ⟪Complex.exp (-Complex.I * (μ i : ℂ) * ((-t : ℝ) : ℂ)) • b i,
            toGNSBimodule C.F hσ ζ⟫_ℂ := by rw [hVi]
      _ = star (Complex.exp (-Complex.I * (μ i : ℂ) * ((-t : ℝ) : ℂ))) *
            ⟪b i, toGNSBimodule C.F hσ ζ⟫_ℂ := inner_smul_left _ _ _
      _ = Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ)) *
            ⟪b i, toGNSBimodule C.F hσ ζ⟫_ℂ := by
          congr 1; rw [RCLike.star_def, ← Complex.exp_conj]; congr 1
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
          ring
  have hstep_entry : ∀ (ω : ℝ) (T : C.F →ₗ[ℂ] C.F) (i j : Fin d),
      ⟪b i, toGNSBimodule C.F hσ (step ω T (b j).toVal)⟫_ℂ =
        ((1 + Complex.exp (-Complex.I * ((μ i - μ j : ℝ) : ℂ) * ((Real.pi / ω : ℝ) : ℂ))) /
          2) *
          ⟪b i, toGNSBimodule C.F hσ (T (b j).toVal)⟫_ℂ := by
    intro ω T i j
    have hstep_val : toGNSBimodule C.F hσ (step ω T (b j).toVal) =
        (1 / 2 : ℂ) • (toGNSBimodule C.F hσ (T (b j).toVal) +
          toGNSBimodule C.F hσ (C.V (Real.pi / ω) (T (C.V (-Real.pi / ω) (b j).toVal)))) :=
      rfl
    rw [hstep_val, inner_smul_right, inner_add_right, hV_inner (Real.pi / ω) i,
      hV_eig (-Real.pi / ω) j]
    have hsmul : toGNSBimodule C.F hσ
        (T (Complex.exp (-Complex.I * (μ j : ℂ) * ((-Real.pi / ω : ℝ) : ℂ)) • (b j).toVal)) =
        Complex.exp (-Complex.I * (μ j : ℂ) * ((-Real.pi / ω : ℝ) : ℂ)) •
          toGNSBimodule C.F hσ (T (b j).toVal) := by rw [map_smul]; rfl
    rw [hsmul, inner_smul_right, ← mul_assoc, ← Complex.exp_add]
    have hexp : -Complex.I * (μ i : ℂ) * ((Real.pi / ω : ℝ) : ℂ) +
        -Complex.I * (μ j : ℂ) * ((-Real.pi / ω : ℝ) : ℂ) =
        -Complex.I * ((μ i - μ j : ℝ) : ℂ) * ((Real.pi / ω : ℝ) : ℂ) := by push_cast; ring
    rw [hexp]; ring
  have hfold_entry : ∀ (l : List ℝ) (T : C.F →ₗ[ℂ] C.F) (i j : Fin d),
      (∀ ω ∈ l, ω ≠ 0) →
      (μ i = μ j ∨ (μ i - μ j) ∈ l) →
      ⟪b i, toGNSBimodule C.F hσ ((l.foldl (fun S ω ↦ step ω S) T) (b j).toVal)⟫_ℂ =
        if μ i = μ j then ⟪b i, toGNSBimodule C.F hσ (T (b j).toVal)⟫_ℂ else 0 := by
    intro l
    induction l with
    | nil =>
      intro T i j _ hmem
      rcases hmem with hij | hfalse
      · simp [hij]
      · simp at hfalse
    | cons ω l ih =>
      intro T i j hnz hmem
      have hlnz : ∀ ω' ∈ l, ω' ≠ 0 := fun ω' hω' ↦ hnz ω' (List.mem_cons_of_mem ω hω')
      rw [List.foldl_cons]
      by_cases hij : μ i = μ j
      · have ih_eq := ih (step ω T) i j hlnz (Or.inl hij)
        simp only [hij, ↓reduceIte] at ih_eq ⊢
        rw [ih_eq, hstep_entry ω T i j, hij, sub_self, Complex.ofReal_zero, mul_zero, zero_mul,
          Complex.exp_zero]
        norm_num
      · simp only [hij, ↓reduceIte]
        rcases hmem with hij' | hcons
        · exact absurd hij' hij
        · rw [List.mem_cons] at hcons
          rcases hcons with rfl | hl
          · have hzero : ⟪b i, toGNSBimodule C.F hσ (step (μ i - μ j) T (b j).toVal)⟫_ℂ = 0 := by
              rw [hstep_entry (μ i - μ j) T i j]
              have hdiv : ((μ i - μ j : ℝ) : ℂ) * ((Real.pi / (μ i - μ j) : ℝ) : ℂ) =
                  (Real.pi : ℂ) := by
                exact_mod_cast mul_div_cancel₀ Real.pi (sub_ne_zero.mpr hij)
              rw [mul_assoc, hdiv, neg_mul, Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ),
                Complex.exp_pi_mul_I]
              norm_num
            by_cases hin : (μ i - μ j) ∈ l
            · exact (ih (step (μ i - μ j) T) i j hlnz (Or.inr hin)).trans (ite_eq_right hij)
            · clear ih
              suffices hvan : ∀ (l' : List ℝ) (S : C.F →ₗ[ℂ] C.F),
                  ⟪b i, toGNSBimodule C.F hσ (S (b j).toVal)⟫_ℂ = 0 →
                  ⟪b i, toGNSBimodule C.F hσ
                    ((l'.foldl (fun U ω' ↦ step ω' U) S) (b j).toVal)⟫_ℂ = 0 from
                hvan l (step (μ i - μ j) T) hzero
              intro l'
              induction l' with
              | nil => intro S hS; exact hS
              | cons ω' l' ihl' =>
                intro S hS; rw [List.foldl_cons]
                exact ihl' (step ω' S) (by rw [hstep_entry ω' S i j, hS, mul_zero])
          · exact (ih (step ω T) i j hlnz (Or.inr hl)).trans (ite_eq_right hij)
  have hLvec'_entry : ∀ i j : Fin d,
      ⟪b i, toGNSBimodule C.F hσ (Lvec' (b j).toVal)⟫_ℂ =
        if μ i = μ j then ⟪b i, toGNSBimodule C.F hσ (Lvec (b j).toVal)⟫_ℂ else 0 := by
    intro i j
    refine hfold_entry freqs Lvec i j (fun ω hω ↦ (Finset.mem_filter.mp
      (Finset.mem_toList.mp hω)).2) ?_
    by_cases hij : μ i = μ j
    · exact Or.inl hij
    · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, sub_ne_zero.mpr hij⟩))
  have hV'_comm : ∀ (s : ℝ) (ξ : C.F), Lvec' (C.V s ξ) = C.V s (Lvec' ξ) := by
    intro s ξ
    have hbasis_eq : ∀ j : Fin d, Lvec' (C.V s (b j).toVal) = C.V s (Lvec' (b j).toVal) := by
      intro j
      apply (toGNSBimodule C.F hσ).injective
      refine ext_inner_left ℂ fun x ↦ ?_
      rw [(b.sum_repr' x).symm]
      simp only [sum_inner, inner_smul_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [hV_eig s j, hV_inner s i]
      have hsmul : toGNSBimodule C.F hσ
          (Lvec' (Complex.exp (-Complex.I * (μ j : ℂ) * (s : ℂ)) • (b j).toVal)) =
          Complex.exp (-Complex.I * (μ j : ℂ) * (s : ℂ)) •
            toGNSBimodule C.F hσ (Lvec' (b j).toVal) := by rw [map_smul]; rfl
      rw [hsmul, inner_smul_right, hLvec'_entry i j]
      by_cases hij : μ i = μ j <;> simp [hij]
    have hsum_val : ∀ s' : Finset (Fin d),
        (∑ j ∈ s', ⟪b j, toGNSBimodule C.F hσ ξ⟫_ℂ • b j).toVal =
          ∑ j ∈ s', ⟪b j, toGNSBimodule C.F hσ ξ⟫_ℂ • (b j).toVal := fun s' ↦ by
      induction s' using Finset.induction_on with
      | empty => rfl
      | insert j s' hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, gnsBimodule_toVal_add,
          gnsBimodule_toVal_smul, ih]
    have hξ_eq : ξ = ∑ j : Fin d, ⟪b j, toGNSBimodule C.F hσ ξ⟫_ℂ • (b j).toVal := by
      have h1 := congrArg GNSBimodule.toVal (b.sum_repr' (toGNSBimodule C.F hσ ξ)).symm
      exact h1.trans (hsum_val Finset.univ)
    conv_lhs => rw [hξ_eq]
    conv_rhs => rw [hξ_eq]
    simp only [map_sum, map_smul, hbasis_eq]
  exact ⟨Lvec', hinter', hJ', hV'_comm, hG2'⟩

/-- Infinitesimal $\Gamma_2$-type characterization of intertwining curvature
(`prop:Gamma_2_intertwining_QMS`, `Draft_2024_01_09_f.tex` lines 1079–1085). -/
theorem hasIntertwiningCurvature_iff_exists_vecGenerator (hL : IsQMSGenerator L)
    (hsym : IsGNSSymmetric σ L) (K : ℝ) :
    HasIntertwiningCurvature C K ↔
      ∃ Lvec : C.F →ₗ[ℂ] C.F,
        (∀ A : Matrix ι ι ℂ, Lvec (C.partialMap A) = C.partialMap (L A)) ∧
        (∀ ξ : C.F, C.J (Lvec ξ) = Lvec (C.J ξ)) ∧
        ∀ ξ : C.F,
          ((1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec ξ) ξ +
            HilbertCStarBimodule.modInner ξ (Lvec ξ) -
            L (HilbertCStarBimodule.modInner ξ ξ)) -
            (K : ℂ) • HilbertCStarBimodule.modInner ξ ξ).PosSemidef := by
  rw [hasIntertwiningCurvature_iff_exists_vecGenerator_comm_V C hL K]
  constructor
  · rintro ⟨Lvec, hinter, hJ, -, hG2⟩
    exact ⟨Lvec, hinter, hJ, hG2⟩
  · rintro ⟨Lvec, hinter, hJ, hG2⟩
    exact exists_vecGenerator_comm_V_of_exists_vecGenerator C hL hsym K Lvec hinter hJ hG2

end GeneratorCharacterization

end WithCalculus

end IntertwiningQMS

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
