module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_10032.PosteriorPrior
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Truncated Shifted Posterior: KL Divergence Bound and Support Quadratic-Form Bound

Formalizes Section 4 (Steps 3–4) and Appendix G of Nikita Puchkin and Maxim Rakhuba,
*Dimension-free Structured Covariance Estimation* (`arXiv:2402.10032v1`):

- **Kullback–Leibler divergence bound (Step 4)** (`toReal_klDiv_truncatedPosterior_eq`,
  `toReal_klDiv_truncatedPosterior_le`): Radon–Nikodym identity, central-symmetry cancellation,
  and `KL(ρ_{U,V}, μ) ≤ 2 log 2 + (α + β) / 2` for `‖U‖_F = ‖V‖_F = 1`.
- **Support quadratic-form bound (Lemma 4.4, Appendix G)**
  (`frobenius_norm_sq_sqrt_kronecker_sqrt_le_of_mem_posteriorSupport`,
  `ae_frobenius_norm_sq_sqrt_kronecker_sqrt_le`,
  `exists_counterexample_lemma_support_const_thirteen`):
  sharp bound `‖Σ^{1/2}(P ⊗ Q)Σ^{1/2}‖_F² ≤ 52 (∑_j ‖Φ_j‖ ‖Ψ_j‖)²` on `Υ(U, V)` and explicit
  counterexample refuting the stated constant `13`.

## Source correspondence & errata

Corresponds to `main_colt.tex` (`arXiv:2402.10032v1`):
Step 4 (`\eqref{eq:kl_bound}`, lines 579–620) and Lemma 4.4 (`\label{lem:support}`, lines 542–550;
Appendix G, lines 1182–1274).

- **Erratum (Lemma 4.4, line 547 & Appendix G, lines 1253–1272)**: states `13 = 1 + 4 + 4 + 4`,
  omitting the outer factor of `4` from the four-term Cauchy–Schwarz split (`4 * 13 = 52`). For
  `K = p = q = 1`, `Φ₁ = Ψ₁ = U = V = [1]`, `(P, Q) = ([3], [2]) ∈ Υ(U, V)`, we have
  `‖Σ^{1/2}(P ⊗ Q)Σ^{1/2}‖_F² = 36 > 13` (`exists_counterexample_lemma_support_const_thirteen`).
-/

public section

open Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Real Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2402_10032

private noncomputable def opNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖M‖

private lemma opNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    0 ≤ opNorm M := by open scoped Matrix.Norms.L2Operator in exact norm_nonneg M

private lemma measurable_matrix {α m n : Type*} [MeasurableSpace α] {f : α → Matrix m n ℝ}
    (hf : ∀ i j, Measurable (fun a ↦ f a i j)) : Measurable f := by
  change Measurable (fun a (i : m) (j : n) ↦ f a i j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j; exact hf i j

private lemma measurable_priorLeftMap {p : Type*} (α : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (p × p) ↦
      (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i)) := measurable_matrix fun i j ↦
    measurable_const.mul ((measurable_pi_apply (j, i)).comp (WithLp.measurable_ofLp 2 _))

private lemma measurable_trace_mul_left {p : Type*} [Fintype p] (U : Matrix p p ℝ) :
    Measurable (fun X : Matrix p p ℝ ↦ (U * X).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (Matrix.measurable_apply (i := j) (j := i))

private lemma measurable_frobenius_norm_sq {m n α : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace α] {f : α → Matrix m n ℝ} (hf : ∀ i j, Measurable (fun a ↦ f a i j)) :
    Measurable (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖f a‖ ^ 2)) := by
  have heq : (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖f a‖ ^ 2)) =
      fun a ↦ ∑ i : m, ∑ j : n, f a i j ^ 2 := by ext a; open scoped Matrix.Norms.Frobenius in
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]; simp
  rw [heq]; exact Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (hf i j).pow_const 2

private lemma measurable_shiftPair {p q : Type*} (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1 + U, pq.2 + V)) :=
  (measurable_matrix fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).add measurable_const).prodMk
    (measurable_matrix fun i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).add measurable_const)


private lemma integrable_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [show (fun a ↦ ∑ i ∈ insert x t, f i a) = fun a ↦ f x a + ∑ i ∈ t, f i a by
      ext a; exact Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_eval_stdGaussian {ι : Type*} [Fintype ι] (c : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x.ofLp c) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa using IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ ι))
    (EuclideanSpace.proj (𝕜 := ℝ) c) 2 (by simp)


private lemma posSemidef_sum_smul {K n : Type*} [Fintype K]
    {w : K → ℝ} (hw : ∀ j, 0 ≤ w j) {M : K → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) :
    (∑ j : K, w j • M j).PosSemidef :=
  Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦
    (hM j).smul (hw j)

private lemma posSemidef_sum_kronecker {K p q : Type*} [Fintype K] [Finite p] [Finite q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef) :
    (∑ j : K, Φ j ⊗ₖ Ψ j).PosSemidef :=
  Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦
    (hΦ j).kronecker (hΨ j)

private lemma trace_sum_kronecker_quadratic {K p q : Type*} [Fintype K] [Fintype p] [Fintype q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (X : Matrix p p ℝ) (Y : Matrix q q ℝ) :
    ((∑ j : K, Φ j ⊗ₖ Ψ j) * (X ⊗ₖ Y)ᵀ * (∑ k : K, Φ k ⊗ₖ Ψ k) * (X ⊗ₖ Y)).trace =
      ∑ j : K, ∑ k : K, (Φ j * Xᵀ * Φ k * X).trace * (Ψ j * Yᵀ * Ψ k * Y).trace := by
  simp only [Finset.sum_mul, Finset.mul_sum, trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    trace_kronecker]



/-! ### 4. Step 4 Kullback–Leibler Divergence Bound (`\eqref{eq:kl_bound}`) -/

section KLBound

private lemma measurableEquiv_map_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun b ↦ f (e.symm b)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  change ∫⁻ a in e ⁻¹' s, f a ∂μ = ∫⁻ y in s, (f ∘ e.symm) y ∂(μ.map e)
  rw [setLIntegral_map (g := (e : α → β)) hs (hf.comp e.symm.measurable) e.measurable]
  exact setLIntegral_congr_fun (e.measurable hs) (fun a _ ↦ by simp)

private lemma pi_withDensity_fin {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]; ext s hs; simp [hs]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have h1 := (measurePreserving_piFinSuccAbove (fun i ↦ (μ i).withDensity (f i)) 0).map_eq
    have h2 := (measurePreserving_piFinSuccAbove μ 0).map_eq
    have hm_prod : Measurable (fun z : α 0 × ((j : Fin n) → α (Fin.succAbove 0 j)) ↦
        f 0 z.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (z.2 j)) :=
      ((hf 0).comp measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦
        (hf (Fin.succAbove 0 j)).comp ((measurable_pi_apply j).comp measurable_snd))
    have h3 : ((μ 0).withDensity (f 0)).prod (Measure.pi fun j : Fin n ↦
        (μ (Fin.succAbove 0 j)).withDensity (f (Fin.succAbove 0 j))) =
        ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ (Fin.succAbove 0 j))).withDensity
          (fun z ↦ f 0 z.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (z.2 j)) := by
      rw [ih (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ hf (Fin.succAbove 0 j))]
      exact prod_withDensity (hf 0) (Finset.measurable_prod _ fun j _ ↦
        (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j))
    have hL : Measure.pi (fun i ↦ (μ i).withDensity (f i)) = (((μ 0).withDensity (f 0)).prod
        (Measure.pi fun j : Fin n ↦
          (μ (Fin.succAbove 0 j)).withDensity (f (Fin.succAbove 0 j)))).map e.symm := by
      rw [← h1, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    have hR : ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ (Fin.succAbove 0 j))).map e.symm =
        Measure.pi μ := by
      rw [← h2, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    rw [hL, h3, measurableEquiv_map_withDensity e.symm _ hm_prod, hR]
    congr 1 with x; rw [MeasurableEquiv.symm_symm]
    exact (Fin.prod_univ_succ fun i ↦ f i (x i)).symm

private lemma pi_withDensity {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e
  have h1 := (measurePreserving_piCongrLeft
    (fun k ↦ (μ (e.symm k)).withDensity (f (e.symm k))) e).map_eq
  have h2 := (measurePreserving_piCongrLeft (fun k ↦ μ (e.symm k)) e).map_eq
  have hL : Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi (fun k ↦ (μ (e.symm k)).withDensity (f (e.symm k)))).map ePi.symm := by
    rw [← h1, Measure.map_map ePi.symm.measurable ePi.measurable, ePi.symm_comp_self,
      Measure.map_id]; simp only [Equiv.symm_apply_apply]
  have hR : (Measure.pi (fun k ↦ μ (e.symm k))).map ePi.symm = Measure.pi μ := by
    rw [← h2, Measure.map_map ePi.symm.measurable ePi.measurable, ePi.symm_comp_self,
      Measure.map_id]; simp only [Equiv.symm_apply_apply]
  have hm_pi : Measurable (fun x : Fin (Fintype.card ι) → ℝ ↦ ∏ k, f (e.symm k) (x k)) :=
    Finset.measurable_prod _ fun k _ ↦ (hf (e.symm k)).comp (measurable_pi_apply k)
  rw [hL, pi_withDensity_fin (fun k ↦ μ (e.symm k)) (fun k ↦ hf (e.symm k)),
    measurableEquiv_map_withDensity ePi.symm _ hm_pi, hR]
  congr 1 with x
  rw [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_piCongrLeft]
  change ∏ k, f (e.symm k) ((Equiv.piCongrLeft (fun _ ↦ ℝ) e) x k) = ∏ i, f i (x i)
  simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  exact e.symm.prod_comp (fun i ↦ f i (x i))

private lemma gaussianReal_eq_withDensity_zero (u : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal u v = (gaussianReal 0 v).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp ((u * x - u ^ 2 / 2) / v))) := by
  rw [gaussianReal_of_var_ne_zero u hv, gaussianReal_of_var_ne_zero 0 hv,
    ← withDensity_mul volume (measurable_gaussianPDF 0 v) (by fun_prop)]
  congr 1 with x
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x)]
  congr 1; simp only [gaussianPDFReal, sub_zero]
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add]; congr 2; field_simp [hv_pos.ne']; ring

private noncomputable def piToMatrixEquiv (p : Type*) :
    (p × p → ℝ) ≃ᵐ Matrix p p ℝ where
  toFun w := Matrix.of fun i j ↦ w (j, i)
  invFun M ji := M ji.2 ji.1
  left_inv := fun _ ↦ by ext ⟨_, _⟩; rfl
  right_inv := fun _ ↦ by ext _ _; rfl
  measurable_toFun := measurable_matrix fun i j ↦ measurable_pi_apply (j, i)
  measurable_invFun := by rw [measurable_pi_iff]; rintro ⟨j, i⟩; exact Matrix.measurable_apply

private lemma priorLeft_eq_map_pi {p : Type*} [Fintype p] {α : ℝ} (hα : 0 < α) :
    priorLeft (p := p) α =
      (Measure.pi (fun _ : p × p ↦ gaussianReal 0 ⟨α⁻¹, inv_nonneg.mpr hα.le⟩)).map
        (piToMatrixEquiv p) := by
  have hmap_g : (fun _ : p × p ↦ (gaussianReal (0 : ℝ) 1).map ((Real.sqrt α)⁻¹ * ·)) =
      fun _ : p × p ↦ gaussianReal 0 ⟨α⁻¹, inv_nonneg.mpr hα.le⟩ := by
    funext _; rw [gaussianReal_map_const_mul, mul_zero]; refine congrArg (gaussianReal 0) ?_
    ext; simp [inv_pow, Real.sq_sqrt hα.le]; rfl
  rw [priorLeft_def, ← map_pi_eq_stdGaussian,
    Measure.map_map (measurable_priorLeftMap α) (by fun_prop),
    show ((fun x : EuclideanSpace ℝ (p × p) ↦
        (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i)) ∘ WithLp.toLp 2) =
      (piToMatrixEquiv p) ∘ (fun (w : p × p → ℝ) (ji : p × p) ↦ (Real.sqrt α)⁻¹ * w ji) by
      ext w i j; simp [piToMatrixEquiv],
    ← Measure.map_map (piToMatrixEquiv p).measurable (by fun_prop),
    Measure.pi_map_pi (fun _ ↦ by fun_prop), hmap_g]

private lemma measurable_gaussianShiftDensity {p : Type*} [Fintype p] (α : ℝ) (U : Matrix p p ℝ) :
    Measurable (fun X : Matrix p p ℝ ↦ ENNReal.ofReal (Real.exp (α * (Uᵀ * X).trace -
      α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) / 2))) :=
  Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
    ((measurable_const.mul (measurable_trace_mul_left Uᵀ)).sub measurable_const))

private lemma measurable_pairShiftDensity {p q : Type*} [Fintype p] [Fintype q]
    (α β : ℝ) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ ENNReal.ofReal (Real.exp
      (α * (Uᵀ * pq.1).trace - α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) / 2 +
       β * (Vᵀ * pq.2).trace - β * (open scoped Matrix.Norms.Frobenius in ‖V‖ ^ 2) / 2))) := by
  have heq : (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ ENNReal.ofReal (Real.exp
        (α * (Uᵀ * pq.1).trace - α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) / 2 +
         β * (Vᵀ * pq.2).trace - β * (open scoped Matrix.Norms.Frobenius in ‖V‖ ^ 2) / 2))) =
      fun pq ↦ ENNReal.ofReal (Real.exp (α * (Uᵀ * pq.1).trace -
          α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) / 2)) *
        ENNReal.ofReal (Real.exp (β * (Vᵀ * pq.2).trace -
          β * (open scoped Matrix.Norms.Frobenius in ‖V‖ ^ 2) / 2)) := by
    ext pq; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  rw [heq]; exact ((measurable_gaussianShiftDensity α U).comp measurable_fst).mul
    ((measurable_gaussianShiftDensity β V).comp measurable_snd)

private lemma priorLeft_map_add_eq_withDensity {p : Type*} [Fintype p] {α : ℝ} (hα : 0 < α)
    (U : Matrix p p ℝ) : (priorLeft α).map (· + U) =
      (priorLeft α).withDensity (fun X : Matrix p p ℝ ↦
        ENNReal.ofReal (Real.exp (α * (Uᵀ * X).trace -
          α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) / 2))) := by
  let v : ℝ≥0 := ⟨α⁻¹, inv_nonneg.mpr hα.le⟩
  have hv : v ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; simp [v, hα.ne'] at this
  let g1 : p × p → ℝ → ℝ≥0∞ := fun ji x ↦
    ENNReal.ofReal (Real.exp ((U ji.2 ji.1 * x - U ji.2 ji.1 ^ 2 / 2) / (v : ℝ)))
  have hm1 (ji : p × p) : Measurable (g1 ji) :=
    Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp (by fun_prop))
  have : ∀ ji : p × p, SigmaFinite ((gaussianReal 0 v).withDensity (g1 ji)) :=
    fun _ ↦ SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ by simp [g1])
  have hm2 : Measurable (fun w : p × p → ℝ ↦ ∏ ji : p × p, g1 ji (w ji)) :=
    Finset.measurable_prod _ fun ji _ ↦ (hm1 ji).comp (measurable_pi_apply ji)
  have hm_add : Measurable (fun X : Matrix p p ℝ ↦ X + U) :=
    measurable_matrix fun i j ↦ (Matrix.measurable_apply (i := i) (j := j)).add measurable_const
  have hpi_map : Measure.map (fun (w : p × p → ℝ) (ji : p × p) ↦ w ji + U ji.2 ji.1)
      (Measure.pi fun _ : p × p ↦ gaussianReal 0 v) =
      Measure.pi fun ji : p × p ↦ (gaussianReal 0 v).map (· + U ji.2 ji.1) :=
    Measure.pi_map_pi fun _ ↦ (measurable_id.add measurable_const).aemeasurable
  have hpi_add : (priorLeft α).map (· + U) =
      (Measure.pi (fun ji : p × p ↦ gaussianReal (U ji.2 ji.1) v)).map (piToMatrixEquiv p) := by
    rw [priorLeft_eq_map_pi hα, Measure.map_map hm_add (piToMatrixEquiv p).measurable,
      show ((fun X : Matrix p p ℝ ↦ X + U) ∘ piToMatrixEquiv p) =
        (piToMatrixEquiv p) ∘ (fun (w : p × p → ℝ) (ji : p × p) ↦ w ji + U ji.2 ji.1) by
        ext w i j; simp [piToMatrixEquiv],
      ← Measure.map_map (piToMatrixEquiv p).measurable (by fun_prop), hpi_map]
    congr 1; congr 1 with ji; rw [gaussianReal_map_add_const, zero_add]
  have hpi : (Measure.pi fun ji : p × p ↦ gaussianReal (U ji.2 ji.1) v) =
      Measure.pi fun ji : p × p ↦ (gaussianReal 0 v).withDensity (g1 ji) :=
    congrArg Measure.pi (funext fun ji ↦ gaussianReal_eq_withDensity_zero (U ji.2 ji.1) hv)
  rw [hpi_add, hpi, pi_withDensity (fun _ ↦ gaussianReal 0 v) hm1,
    measurableEquiv_map_withDensity (piToMatrixEquiv p) _ hm2, ← priorLeft_eq_map_pi hα]
  congr 1 with X
  have hprod : (∏ ji : p × p, g1 ji ((piToMatrixEquiv p).symm X ji)) = ENNReal.ofReal (Real.exp
      (∑ ji : p × p, (U ji.2 ji.1 * X ji.2 ji.1 - U ji.2 ji.1 ^ 2 / 2) * α)) := by
    dsimp [g1, v]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
    congr 2; refine Finset.sum_congr rfl fun ji _ ↦ ?_
    change (U ji.2 ji.1 * X ji.2 ji.1 - U ji.2 ji.1 ^ 2 / 2) / α⁻¹ = _
    rw [div_inv_eq_mul]
  rw [hprod]; congr 2
  have hsum_tr : ∑ ji : p × p, U ji.2 ji.1 * X ji.2 ji.1 = (Uᵀ * X).trace := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hsum_norm : ∑ ji : p × p, U ji.2 ji.1 ^ 2 =
      (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Fintype.sum_prod_type, Finset.sum_comm]; simp
  calc ∑ ji : p × p, (U ji.2 ji.1 * X ji.2 ji.1 - U ji.2 ji.1 ^ 2 / 2) * α
      = (∑ ji : p × p, U ji.2 ji.1 * X ji.2 ji.1) * α -
          (∑ ji : p × p, U ji.2 ji.1 ^ 2) * (α / 2) := by
        simp only [sub_mul, div_mul_eq_mul_div, mul_div_assoc, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
    _ = α * (Uᵀ * X).trace - α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) / 2 := by
        rw [hsum_tr, hsum_norm]; ring

/-- Exact Radon–Nikodym representation `shiftedPrior α β U V = (priorMeasure α β).withDensity g`. -/
theorem shiftedPrior_eq_withDensity {p q : Type*} [Fintype p] [Fintype q]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    shiftedPrior α β U V = (priorMeasure α β).withDensity (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
        ENNReal.ofReal (Real.exp
          (α * (Uᵀ * pq.1).trace - α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) / 2 +
           β * (Vᵀ * pq.2).trace - β * (open scoped Matrix.Norms.Frobenius in ‖V‖ ^ 2) / 2))) := by
  have hmU : Measurable (fun X : Matrix p p ℝ ↦ X + U) :=
    measurable_matrix fun i j ↦ (Matrix.measurable_apply (i := i) (j := j)).add measurable_const
  have hmV : Measurable (fun Y : Matrix q q ℝ ↦ Y + V) :=
    measurable_matrix fun i j ↦ (Matrix.measurable_apply (i := i) (j := j)).add measurable_const
  have hmap : shiftedPrior α β U V =
      ((priorLeft α).map (· + U)).prod ((priorRight β).map (· + V)) := by
    rw [shiftedPrior_def, priorMeasure_def, Measure.map_prod_map _ _ hmU hmV]; rfl
  rw [hmap, priorLeft_map_add_eq_withDensity hα U,
    show priorRight β = priorLeft β from rfl, priorLeft_map_add_eq_withDensity hβ V,
    prod_withDensity (measurable_gaussianShiftDensity α U) (measurable_gaussianShiftDensity β V),
    priorMeasure_def]
  congr 1 with ⟨X, Y⟩
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring

private lemma measurable_neg_mat {p : Type*} : Measurable (Neg.neg : Matrix p p ℝ → Matrix p p ℝ) :=
  measurable_matrix fun i j ↦ (Matrix.measurable_apply (i := i) (j := j)).neg

private lemma priorLeft_map_neg {p : Type*} [Fintype p] (α : ℝ) :
    (priorLeft (p := p) α).map Neg.neg = priorLeft α := by
  rw [priorLeft_def, Measure.map_map measurable_neg_mat (measurable_priorLeftMap α)]
  let e : EuclideanSpace ℝ (p × p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (p × p) :=
    { toFun := fun x ↦ -x, invFun := fun x ↦ -x, left_inv := neg_neg, right_inv := neg_neg,
      map_add' := neg_add, map_smul' := fun _ _ ↦ by simp, norm_map' := norm_neg }
  rw [show (Neg.neg ∘ fun x : EuclideanSpace ℝ (p × p) ↦
      (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i)) = (fun x : EuclideanSpace ℝ (p × p) ↦
        (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i)) ∘ e by ext x i j; simp [e],
    ← Measure.map_map (measurable_priorLeftMap α) e.continuous.measurable, stdGaussian_map e]

private noncomputable def negPairEquiv {p q : Type*} :
    (Matrix p p ℝ × Matrix q q ℝ) ≃ᵐ (Matrix p p ℝ × Matrix q q ℝ) where
  toFun pq := (-pq.1, -pq.2)
  invFun pq := (-pq.1, -pq.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := (measurable_neg_mat.comp measurable_fst).prodMk
    (measurable_neg_mat.comp measurable_snd)
  measurable_invFun := (measurable_neg_mat.comp measurable_fst).prodMk
    (measurable_neg_mat.comp measurable_snd)

private lemma truncatedPosterior_zero_map_neg {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ) :
    (truncatedPosterior Φ Ψ α β 0 0).map (fun pq ↦ (-pq.1, -pq.2)) =
      truncatedPosterior Φ Ψ α β 0 0 := by
  have hpre : (negPairEquiv (p := p) (q := q)) ⁻¹' posteriorSupport Φ Ψ α β 0 0 =
      posteriorSupport Φ Ψ α β 0 0 := Set.ext fun pq ↦ neg_mem_posteriorSupport_zero_iff Φ Ψ α β pq
  have hpm : (priorMeasure (p := p) (q := q) α β).map (fun pq ↦ (-pq.1, -pq.2)) =
      priorMeasure α β := by
    rw [priorMeasure_def, show (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, -pq.2)) =
      Prod.map Neg.neg Neg.neg from rfl,
      ← Measure.map_prod_map _ _ measurable_neg_mat measurable_neg_mat,
      priorLeft_map_neg, show priorRight β = priorLeft β from rfl, priorLeft_map_neg]
  rw [show (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, -pq.2)) = negPairEquiv from rfl,
    truncatedPosterior_def, ProbabilityTheory.cond, shiftedPrior_def]
  rw [show (priorMeasure α β).map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      (pq.1 + 0, pq.2 + 0)) = priorMeasure α β by simp,
    Measure.map_smul _ negPairEquiv.measurable.aemeasurable]
  congr 1; ext s hs
  rw [Measure.map_apply negPairEquiv.measurable hs,
    Measure.restrict_apply ((negPairEquiv (p := p) (q := q)).measurable hs),
    Measure.restrict_apply hs]
  have hpm2 : (priorMeasure (p := p) (q := q) α β).map (negPairEquiv (p := p) (q := q)) =
      priorMeasure α β := hpm
  conv_rhs => rw [← hpm2, Measure.map_apply negPairEquiv.measurable
    (hs.inter (measurableSet_posteriorSupport _ _ _ _ _ _))]
  have hpre_s : (negPairEquiv (p := p) (q := q)) ⁻¹' (s ∩ posteriorSupport Φ Ψ α β 0 0) =
      (negPairEquiv (p := p) (q := q)) ⁻¹' s ∩ posteriorSupport Φ Ψ α β 0 0 := by
    rw [Set.preimage_inter, hpre]
  exact congrArg (priorMeasure α β) hpre_s.symm

private lemma integrable_trace_left_priorLeft {p : Type*} [Fintype p] (α : ℝ) (U : Matrix p p ℝ) :
    Integrable (fun X : Matrix p p ℝ ↦ (Uᵀ * X).trace) (priorLeft α) := by
  rw [priorLeft_def, integrable_map_measure (measurable_trace_mul_left Uᵀ).aestronglyMeasurable
    (measurable_priorLeftMap α).aemeasurable]
  simp only [Function.comp_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine integrable_sum _ fun i _ ↦ integrable_sum _ fun j _ ↦ ?_
  rw [show (fun x : EuclideanSpace ℝ (p × p) ↦ U j i * ((Real.sqrt α)⁻¹ * x.ofLp (i, j))) =
      fun x ↦ (U j i * (Real.sqrt α)⁻¹) * x.ofLp (i, j) by ext; ring]
  exact ((memLp_eval_stdGaussian (i, j)).integrable one_le_two).const_mul _

private lemma integrable_trace_truncatedPosterior {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (U : Matrix p p ℝ) (W : Matrix q q ℝ) (U₀ : Matrix p p ℝ) (V₀ : Matrix q q ℝ) :
    Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (Uᵀ * pq.1).trace)
      (truncatedPosterior Φ Ψ α β U₀ V₀) ∧
    Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (Wᵀ * pq.2).trace)
      (truncatedPosterior Φ Ψ α β U₀ V₀) := by
  have hdom := truncatedPosterior_le_four_smul_shiftedPrior hΦ hΨ hα hβ U₀ V₀
  have hm1 : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (Uᵀ * pq.1).trace) :=
    (measurable_trace_mul_left Uᵀ).comp measurable_fst
  have hm2 : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (Wᵀ * pq.2).trace) :=
    (measurable_trace_mul_left Wᵀ).comp measurable_snd
  refine ⟨Integrable.mono_measure (Integrable.smul_measure ?_ (by norm_num)) hdom,
    Integrable.mono_measure (Integrable.smul_measure ?_ (by norm_num)) hdom⟩
  · rw [shiftedPrior_def, integrable_map_measure hm1.aestronglyMeasurable
      (measurable_shiftPair U₀ V₀).aemeasurable,
      show ((fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (Uᵀ * pq.1).trace) ∘
        fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1 + U₀, pq.2 + V₀)) =
        fun pq ↦ (Uᵀ * pq.1).trace + (Uᵀ * U₀).trace by
        ext pq; simp [Matrix.mul_add, trace_add], priorMeasure_def]
    exact ((integrable_trace_left_priorLeft α U).comp_fst (ν := priorRight β)).add
      (integrable_const _)
  · rw [shiftedPrior_def, integrable_map_measure hm2.aestronglyMeasurable
      (measurable_shiftPair U₀ V₀).aemeasurable,
      show ((fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (Wᵀ * pq.2).trace) ∘
        fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1 + U₀, pq.2 + V₀)) =
        fun pq ↦ (Wᵀ * pq.2).trace + (Wᵀ * V₀).trace by
        ext pq; simp [Matrix.mul_add, trace_add], priorMeasure_def]
    exact ((integrable_trace_left_priorLeft β W).comp_snd (μ := priorLeft α)).add
      (integrable_const _)

private lemma integral_trace_truncatedPosterior_zero {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    (∫ pq : Matrix p p ℝ × Matrix q q ℝ, (Uᵀ * pq.1).trace
      ∂(truncatedPosterior Φ Ψ α β 0 0) = 0) ∧
    (∫ pq : Matrix p p ℝ × Matrix q q ℝ, (Vᵀ * pq.2).trace
      ∂(truncatedPosterior Φ Ψ α β 0 0) = 0) := by
  have hneg_meas : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, -pq.2)) :=
    (measurable_neg_mat.comp measurable_fst).prodMk (measurable_neg_mat.comp measurable_snd)
  have hodd (g : Matrix p p ℝ × Matrix q q ℝ → ℝ) (hm : Measurable g)
      (hneg : ∀ pq, g (-pq.1, -pq.2) = -g pq) :
      ∫ pq, g pq ∂(truncatedPosterior Φ Ψ α β 0 0) = 0 := by
    have h1 : ∫ pq, g pq ∂(truncatedPosterior Φ Ψ α β 0 0) =
        ∫ pq, g (-pq.1, -pq.2) ∂(truncatedPosterior Φ Ψ α β 0 0) := by
      conv_lhs => rw [← truncatedPosterior_zero_map_neg Φ Ψ α β]
      rw [integral_map hneg_meas.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hneg] at h1; rw [integral_neg] at h1; linarith
  exact ⟨hodd _ ((measurable_trace_mul_left Uᵀ).comp measurable_fst) (fun _ ↦ by simp [trace_neg]),
    hodd _ ((measurable_trace_mul_left Vᵀ).comp measurable_snd) (fun _ ↦ by simp [trace_neg])⟩

private lemma truncatedPosterior_eq_withDensity {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    let S := posteriorSupport Φ Ψ α β U V
    let Z := (priorMeasure α β).real (posteriorSupport Φ Ψ α β 0 0)
    truncatedPosterior Φ Ψ α β U V =
      (priorMeasure α β).withDensity (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
        S.indicator (fun pq ↦ ENNReal.ofReal (Z⁻¹ * Real.exp
          (α * (Uᵀ * pq.1).trace - α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) / 2 +
          β * (Vᵀ * pq.2).trace -
          β * (open scoped Matrix.Norms.Frobenius in ‖V‖ ^ 2) / 2))) pq) := by
  intro S Z
  have hS : MeasurableSet S := measurableSet_posteriorSupport Φ Ψ α β U V
  have hZ_pos : 0 < Z := by
    dsimp [Z]; linarith [one_fourth_le_priorMeasure_real_posteriorSupport_zero hΦ hΨ hα hβ]
  have hZ_eq : (shiftedPrior α β U V S)⁻¹ = ENNReal.ofReal Z⁻¹ := by
    rw [shiftedPrior_posteriorSupport, ← ENNReal.ofReal_toReal
      (measure_ne_top (priorMeasure α β) (posteriorSupport Φ Ψ α β 0 0)),
      ENNReal.ofReal_inv_of_pos hZ_pos]; rfl
  rw [truncatedPosterior_def, ProbabilityTheory.cond, shiftedPrior_eq_withDensity hα hβ U V,
    restrict_withDensity hS]
  ext s hs
  rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_pairShiftDensity α β U V),
    ← shiftedPrior_eq_withDensity hα hβ U V, hZ_eq,
    ← lintegral_indicator hs, ← lintegral_indicator hs, ← lintegral_indicator hS]
  refine lintegral_congr (fun pq ↦ ?_)
  by_cases hS_mem : pq ∈ S
  · by_cases hs_mem : pq ∈ s
    · simp [hS_mem, hs_mem, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
    · simp [hS_mem, hs_mem]
  · by_cases hs_mem : pq ∈ s
    · simp [hS_mem, hs_mem]
    · simp [hS_mem, hs_mem]

private lemma ae_mem_posteriorSupport_truncatedPosterior {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    ∀ᵐ pq ∂(truncatedPosterior Φ Ψ α β U V), pq ∈ posteriorSupport Φ Ψ α β U V := by
  rw [ae_iff, truncatedPosterior_def, ProbabilityTheory.cond, smul_apply]
  change ((shiftedPrior α β U V) (posteriorSupport Φ Ψ α β U V))⁻¹ •
    ((shiftedPrior α β U V).restrict (posteriorSupport Φ Ψ α β U V))
      (posteriorSupport Φ Ψ α β U V)ᶜ = 0
  rw [Measure.restrict_apply (measurableSet_posteriorSupport _ _ _ _ _ _).compl,
    Set.compl_inter_self, measure_empty, smul_zero]

private lemma trace_transpose_mul_self_eq_frobenius_sq {p : Type*} [Fintype p] (U : Matrix p p ℝ) :
    (Uᵀ * U).trace = (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

/-- **Step 4 KL finiteness and exact identity**: for `0 < α`, `0 < β`, and positive semidefinite
`Φ j`, `Ψ j`, `klDiv (truncatedPosterior Φ Ψ α β U V) (priorMeasure α β) ≠ ⊤` and its real value
equals `-log Z + (α ‖U‖_F² + β ‖V‖_F²) / 2`. -/
theorem toReal_klDiv_truncatedPosterior_eq {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    klDiv (truncatedPosterior Φ Ψ α β U V) (priorMeasure α β) ≠ ⊤ ∧
      (klDiv (truncatedPosterior Φ Ψ α β U V) (priorMeasure α β)).toReal =
        -Real.log ((priorMeasure α β).real (posteriorSupport Φ Ψ α β 0 0)) +
          (α * (open scoped Matrix.Norms.Frobenius in ‖U‖ ^ 2) +
           β * (open scoped Matrix.Norms.Frobenius in ‖V‖ ^ 2)) / 2 := by
  open scoped Matrix.Norms.Frobenius in
  have := isProbabilityMeasure_truncatedPosterior hΦ hΨ hα hβ U V
  have := isProbabilityMeasure_truncatedPosterior hΦ hΨ hα hβ 0 0
  let S := posteriorSupport Φ Ψ α β U V
  let Z := (priorMeasure α β).real (posteriorSupport Φ Ψ α β 0 0)
  let L : Matrix p p ℝ × Matrix q q ℝ → ℝ := fun pq ↦
    α * (Uᵀ * pq.1).trace - α * ‖U‖ ^ 2 / 2 + β * (Vᵀ * pq.2).trace - β * ‖V‖ ^ 2 / 2
  have hZ_pos : 0 < Z := by
    dsimp [Z]; linarith [one_fourth_le_priorMeasure_real_posteriorSupport_zero hΦ hΨ hα hβ]
  have hdens := truncatedPosterior_eq_withDensity hΦ hΨ hα hβ U V
  have hac : truncatedPosterior Φ Ψ α β U V ≪ priorMeasure α β := by
    rw [hdens]; exact withDensity_absolutelyContinuous _ _
  have hg_meas : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      S.indicator (fun pq ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (L pq))) pq) := by
    have hmul : (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (L pq))) =
        fun pq ↦ ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (Real.exp
          (α * (Uᵀ * pq.1).trace - α * ‖U‖ ^ 2 / 2 +
           β * (Vᵀ * pq.2).trace - β * ‖V‖ ^ 2 / 2)) := by
      ext pq; rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
    rw [hmul]
    exact (measurable_const.mul (measurable_pairShiftDensity α β U V)).indicator
      (measurableSet_posteriorSupport _ _ _ _ _ _)
  have hrn_post : (truncatedPosterior Φ Ψ α β U V).rnDeriv (priorMeasure α β)
      =ᵐ[truncatedPosterior Φ Ψ α β U V]
      fun pq ↦ S.indicator (fun pq ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (L pq))) pq := by
    refine hac.ae_eq ?_; conv_lhs => rw [hdens]
    exact Measure.rnDeriv_withDensity (priorMeasure α β) hg_meas
  have hllr_ae : llr (truncatedPosterior Φ Ψ α β U V) (priorMeasure α β)
      =ᵐ[truncatedPosterior Φ Ψ α β U V] fun pq ↦ -Real.log Z + L pq := by
    filter_upwards [hrn_post, ae_mem_posteriorSupport_truncatedPosterior Φ Ψ α β U V]
      with pq hrn hpq
    dsimp only [llr]; rw [hrn, Set.indicator_of_mem hpq,
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_nonneg _)),
      Real.log_mul (inv_ne_zero hZ_pos.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  have hint_uv := integrable_trace_truncatedPosterior hΦ hΨ hα hβ U V U V
  have hL_meas : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ -Real.log Z + L pq) :=
    measurable_const.add ((((measurable_const.mul
      ((measurable_trace_mul_left Uᵀ).comp measurable_fst)).sub measurable_const).add
      (measurable_const.mul ((measurable_trace_mul_left Vᵀ).comp measurable_snd))).sub
      measurable_const)
  have hint_rhs : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ -Real.log Z + L pq)
      (truncatedPosterior Φ Ψ α β U V) := by
    rw [show (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ -Real.log Z + L pq) =
        fun pq ↦ (α * (Uᵀ * pq.1).trace + β * (Vᵀ * pq.2).trace) +
          (-Real.log Z - α * ‖U‖ ^ 2 / 2 - β * ‖V‖ ^ 2 / 2) by ext pq; simp only [L]; ring]
    exact ((hint_uv.1.const_mul α).add (hint_uv.2.const_mul β)).add (integrable_const _)
  refine ⟨klDiv_ne_top hac (hint_rhs.congr hllr_ae.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr_ae,
    truncatedPosterior_eq_map_add, integral_map (measurable_shiftPair U V).aemeasurable
      hL_meas.aestronglyMeasurable]
  have hshift : (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ -Real.log Z + L (pq.1 + U, pq.2 + V)) =
      fun pq ↦ (α * (Uᵀ * pq.1).trace + β * (Vᵀ * pq.2).trace) +
        (-Real.log Z + (α * ‖U‖ ^ 2 + β * ‖V‖ ^ 2) / 2) := by
    ext pq; simp only [L]; rw [Matrix.mul_add, trace_add, Matrix.mul_add, trace_add,
      trace_transpose_mul_self_eq_frobenius_sq U, trace_transpose_mul_self_eq_frobenius_sq V]; ring
  have hint0 := integrable_trace_truncatedPosterior hΦ hΨ hα hβ U V 0 0
  have hint_lin : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      α * (Uᵀ * pq.1).trace + β * (Vᵀ * pq.2).trace) (truncatedPosterior Φ Ψ α β 0 0) :=
    (hint0.1.const_mul α).add (hint0.2.const_mul β)
  simp_rw [hshift]; rw [integral_add hint_lin (integrable_const _),
    integral_add (hint0.1.const_mul α) (hint0.2.const_mul β), integral_const_mul,
    integral_const_mul, (integral_trace_truncatedPosterior_zero Φ Ψ α β U V).1,
    (integral_trace_truncatedPosterior_zero Φ Ψ α β U V).2]; simp [Z]

/-- **Step 4 Kullback–Leibler divergence bound (`\eqref{eq:kl_bound}`)**:
for `‖U‖_F = ‖V‖_F = 1`, `KL(ρ_{U,V}, μ) ≤ 2 log 2 + (α + β) / 2`. -/
theorem toReal_klDiv_truncatedPosterior_le {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {U : Matrix p p ℝ} {V : Matrix q q ℝ}
    (hU : open scoped Matrix.Norms.Frobenius in ‖U‖ = 1)
    (hV : open scoped Matrix.Norms.Frobenius in ‖V‖ = 1) :
    (klDiv (truncatedPosterior Φ Ψ α β U V) (priorMeasure α β)).toReal ≤
      2 * Real.log 2 + (α + β) / 2 := by
  rw [(toReal_klDiv_truncatedPosterior_eq hΦ hΨ hα hβ U V).2, hU, hV]
  have hlog : Real.log (1 / 4 : ℝ) ≤
      Real.log ((priorMeasure α β).real (posteriorSupport Φ Ψ α β 0 0)) :=
    Real.log_le_log (by norm_num)
      (one_fourth_le_priorMeasure_real_posteriorSupport_zero hΦ hΨ hα hβ)
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

end KLBound

/-! ### 5. Lemma 4.4 (`\label{lem:support}`, Appendix G) and Sharp Constant Counterexample -/

section LemmaSupport

private lemma frobenius_norm_sq_kronecker {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A ⊗ₖ B‖ ^ 2) =
      (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) *
        (open scoped Matrix.Norms.Frobenius in ‖B‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_def, frobenius_norm_def, frobenius_norm_def,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']; simp only [Real.rpow_two]
  let e : (m × n) × (p × q) ≃ (m × p) × (n × q) :=
    { toFun := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)),
      invFun := fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2)),
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  exact (Fintype.sum_equiv e (fun x ↦ ‖A x.1.1 x.1.2‖ ^ 2 * ‖B x.2.1 x.2.2‖ ^ 2)
    (fun y ↦ ‖(A ⊗ₖ B) y.1 y.2‖ ^ 2) fun x ↦ by simp [e, kroneckerMap_apply, mul_pow]).symm

private lemma frobenius_norm_sq_add_four_le {m n : Type*} [Fintype m] [Fintype n]
    (A₁ A₂ A₃ A₄ : Matrix m n ℝ) : open scoped Matrix.Norms.Frobenius in
    ‖A₁ + A₂ + A₃ + A₄‖ ^ 2 ≤ 4 * ‖A₁‖ ^ 2 + 4 * ‖A₂‖ ^ 2 + 4 * ‖A₃‖ ^ 2 + 4 * ‖A₄‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have htri : ‖A₁ + A₂ + A₃ + A₄‖ ≤ ‖A₁‖ + ‖A₂‖ + ‖A₃‖ + ‖A₄‖ := by
    calc ‖A₁ + A₂ + A₃ + A₄‖ ≤ ‖A₁ + A₂ + A₃‖ + ‖A₄‖ := norm_add_le _ _
      _ ≤ ‖A₁ + A₂‖ + ‖A₃‖ + ‖A₄‖ := by linarith [norm_add_le (A₁ + A₂) A₃]
      _ ≤ ‖A₁‖ + ‖A₂‖ + ‖A₃‖ + ‖A₄‖ := by linarith [norm_add_le A₁ A₂]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖A₁‖ - ‖A₂‖), sq_nonneg (‖A₁‖ - ‖A₃‖), sq_nonneg (‖A₁‖ - ‖A₄‖),
    sq_nonneg (‖A₂‖ - ‖A₃‖), sq_nonneg (‖A₂‖ - ‖A₄‖), sq_nonneg (‖A₃‖ - ‖A₄‖)]

private lemma trace_mul_transpose_mul_mul_eq_frobenius_sq_sqrt {n : Type*}
    [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (M : Matrix n n ℝ) : (A * Mᵀ * B * M).trace =
      (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt B * M * CFC.sqrt A‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  have htr {C : Matrix n n ℝ} : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
  symm; rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, htr, htr]
  calc _ = (CFC.sqrt A * (Mᵀ * (CFC.sqrt B * CFC.sqrt B) * M * CFC.sqrt A)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Mᵀ * (CFC.sqrt B * CFC.sqrt B) * M * CFC.sqrt A) * CFC.sqrt A).trace :=
        trace_mul_comm _ _
    _ = (Mᵀ * B * M * A).trace := by
        rw [CFC.sqrt_mul_sqrt_self B hB.nonneg, Matrix.mul_assoc _ (CFC.sqrt A),
          CFC.sqrt_mul_sqrt_self A hA.nonneg]
    _ = (A * Mᵀ * B * M).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

private lemma trace_mul_transpose_mul_mul_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (M : Matrix n n ℝ) :
    0 ≤ (A * Mᵀ * B * M).trace ∧ (A * Mᵀ * B * M).trace ≤
        opNorm A * (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) * opNorm B := by
  rw [trace_mul_transpose_mul_mul_eq_frobenius_sq_sqrt hA hB M]
  refine ⟨sq_nonneg _, (frobenius_norm_sqrt_mul_mul_sqrt_le hB hA M).trans_eq ?_⟩
  change opNorm B * _ * opNorm A = opNorm A * _ * opNorm B; ring

private lemma posSemidef_trace_le_sqrt_mul_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {c : ℝ} (hc : opEffectiveRank M ^ 2 ≤ c) :
    M.trace ≤ Real.sqrt c * opNorm M := by
  by_cases hM0 : M = 0
  · open scoped Matrix.Norms.L2Operator in simp [hM0, opNorm]
  · rw [← opEffectiveRank_mul_l2_opNorm hM0]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hc) (opNorm_nonneg M)

private lemma bound_weighted_trace_sq {K m n : Type*} [Fintype K] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : K → Matrix m m ℝ} {B : K → Matrix n n ℝ}
    (hA : ∀ j, (A j).PosSemidef) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ j, opEffectiveRank (A j) ^ 2 ≤ c) :
    (4 / c) * (∑ j : K, opNorm (B j) * (A j).trace) ^ 2 ≤
      4 * (∑ j : K, opNorm (B j) * opNorm (A j)) ^ 2 := by
  have hsum_le : ∑ j : K, opNorm (B j) * (A j).trace ≤
      Real.sqrt c * ∑ j : K, opNorm (B j) * opNorm (A j) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    calc opNorm (B j) * (A j).trace ≤ opNorm (B j) * (Real.sqrt c * opNorm (A j)) :=
          mul_le_mul_of_nonneg_left (posSemidef_trace_le_sqrt_mul_opNorm (hc j)) (opNorm_nonneg _)
      _ = Real.sqrt c * (opNorm (B j) * opNorm (A j)) := by ring
  have hsq : (∑ j : K, opNorm (B j) * (A j).trace) ^ 2 ≤
      c * (∑ j : K, opNorm (B j) * opNorm (A j)) ^ 2 :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (opNorm_nonneg _) (hA j).trace_nonneg) hsum_le 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hc_pos.le])
  calc (4 / c) * (∑ j : K, opNorm (B j) * (A j).trace) ^ 2
      ≤ (4 / c) * (c * (∑ j : K, opNorm (B j) * opNorm (A j)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * (∑ j : K, opNorm (B j) * opNorm (A j)) ^ 2 := by field_simp [hc_pos.ne']

private lemma sum_mul_trace_mul_transpose_eq {K n : Type*} [Fintype K] [Fintype n]
    (w : K → ℝ) (M : K → Matrix n n ℝ) (X : Matrix n n ℝ) :
    ∑ j : K, ∑ k : K, w j * w k * (M j * Xᵀ * M k * X).trace =
      ((∑ j : K, w j • M j) * Xᵀ * (∑ j : K, w j • M j) * X).trace := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    trace_sum, trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma frobenius_norm_sq_sqrt_kronecker_right_le {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    (ΔP : Matrix p p ℝ) {V : Matrix q q ℝ} (hV : open scoped Matrix.Norms.Frobenius in ‖V‖ = 1) :
    (open scoped Matrix.Norms.Frobenius in
      ‖CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j) * (ΔP ⊗ₖ V) * CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j)‖ ^ 2) ≤
    (open scoped Matrix.Norms.Frobenius in
      ‖CFC.sqrt (∑ j : K, opNorm (Ψ j) • Φ j) * ΔP *
        CFC.sqrt (∑ j : K, opNorm (Ψ j) • Φ j)‖ ^ 2) := by open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_sqrt_mul_mul_sqrt (posSemidef_sum_kronecker hΦ hΨ),
    trace_sum_kronecker_quadratic,
    frobenius_norm_sq_sqrt_mul_mul_sqrt (posSemidef_sum_smul (fun j ↦ opNorm_nonneg (Ψ j)) hΦ),
    ← sum_mul_trace_mul_transpose_eq (fun j ↦ opNorm (Ψ j)) Φ ΔP]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  calc (Φ j * ΔPᵀ * Φ k * ΔP).trace * (Ψ j * Vᵀ * Ψ k * V).trace
      ≤ (Φ j * ΔPᵀ * Φ k * ΔP).trace * (opNorm (Ψ j) * ‖V‖ ^ 2 * opNorm (Ψ k)) :=
        mul_le_mul_of_nonneg_left (trace_mul_transpose_mul_mul_bounds (hΨ j) (hΨ k) V).2
          (trace_mul_transpose_mul_mul_bounds (hΦ j) (hΦ k) ΔP).1
    _ = opNorm (Ψ j) * opNorm (Ψ k) * (Φ j * ΔPᵀ * Φ k * ΔP).trace := by rw [hV]; ring

private lemma frobenius_norm_sq_sqrt_kronecker_left_le {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {U : Matrix p p ℝ} (hU : open scoped Matrix.Norms.Frobenius in ‖U‖ = 1) (ΔQ : Matrix q q ℝ) :
    (open scoped Matrix.Norms.Frobenius in
      ‖CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j) * (U ⊗ₖ ΔQ) * CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j)‖ ^ 2) ≤
    (open scoped Matrix.Norms.Frobenius in
      ‖CFC.sqrt (∑ j : K, opNorm (Φ j) • Ψ j) * ΔQ *
        CFC.sqrt (∑ j : K, opNorm (Φ j) • Ψ j)‖ ^ 2) := by open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_sqrt_mul_mul_sqrt (posSemidef_sum_kronecker hΦ hΨ),
    trace_sum_kronecker_quadratic,
    frobenius_norm_sq_sqrt_mul_mul_sqrt (posSemidef_sum_smul (fun j ↦ opNorm_nonneg (Φ j)) hΨ),
    ← sum_mul_trace_mul_transpose_eq (fun j ↦ opNorm (Φ j)) Ψ ΔQ]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  calc (Φ j * Uᵀ * Φ k * U).trace * (Ψ j * ΔQᵀ * Ψ k * ΔQ).trace
      ≤ (opNorm (Φ j) * ‖U‖ ^ 2 * opNorm (Φ k)) * (Ψ j * ΔQᵀ * Ψ k * ΔQ).trace :=
        mul_le_mul_of_nonneg_right (trace_mul_transpose_mul_mul_bounds (hΦ j) (hΦ k) U).2
          (trace_mul_transpose_mul_mul_bounds (hΨ j) (hΨ k) ΔQ).1
    _ = opNorm (Φ j) * opNorm (Φ k) * (Ψ j * ΔQᵀ * Ψ k * ΔQ).trace := by rw [hU]; ring

/-- **Lemma 4.4 (`\label{lem:support}`, Appendix G)**: on `posteriorSupport Φ Ψ α β U V` with
`‖U‖_F = ‖V‖_F = 1`, `‖Σ^{1/2}(P ⊗ Q)Σ^{1/2}‖_F² ≤ 52 (∑_j ‖Φ_j‖ ‖Ψ_j‖)²`. -/
theorem frobenius_norm_sq_sqrt_kronecker_sqrt_le_of_mem_posteriorSupport
    {K p q : Type*} [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα : ∀ j, opEffectiveRank (Φ j) ^ 2 ≤ α) (hβ : ∀ j, opEffectiveRank (Ψ j) ^ 2 ≤ β)
    {U : Matrix p p ℝ} {V : Matrix q q ℝ} (hU : open scoped Matrix.Norms.Frobenius in ‖U‖ = 1)
    (hV : open scoped Matrix.Norms.Frobenius in ‖V‖ = 1)
    {pq : Matrix p p ℝ × Matrix q q ℝ} (hpq : pq ∈ posteriorSupport Φ Ψ α β U V) :
    (open scoped Matrix.Norms.Frobenius in
      ‖CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j) * (pq.1 ⊗ₖ pq.2) * CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j)‖ ^ 2) ≤
      52 * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 := by
  let Sigma := ∑ j : K, Φ j ⊗ₖ Ψ j
  let S : ℝ := ∑ j : K, opNorm (Φ j) * opNorm (Ψ j)
  have hSigma : Sigma.PosSemidef := posSemidef_sum_kronecker hΦ hΨ
  obtain ⟨hsup1, hsup2, hsup3⟩ := hpq
  let ΔP := pq.1 - U; let ΔQ := pq.2 - V
  have hdecomp : CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2) * CFC.sqrt Sigma =
      CFC.sqrt Sigma * (ΔP ⊗ₖ ΔQ) * CFC.sqrt Sigma +
      CFC.sqrt Sigma * (U ⊗ₖ ΔQ) * CFC.sqrt Sigma + CFC.sqrt Sigma * (ΔP ⊗ₖ V) * CFC.sqrt Sigma +
      CFC.sqrt Sigma * (U ⊗ₖ V) * CFC.sqrt Sigma := by
    rw [show pq.1 = ΔP + U from (sub_add_cancel pq.1 U).symm,
      show pq.2 = ΔQ + V from (sub_add_cancel pq.2 V).symm,
      add_kronecker, kronecker_add, kronecker_add]; simp only [Matrix.mul_add, Matrix.add_mul]; abel
  have hb_T4 : (open scoped Matrix.Norms.Frobenius in
      ‖CFC.sqrt Sigma * (U ⊗ₖ V) * CFC.sqrt Sigma‖ ^ 2) ≤ opNorm Sigma ^ 2 := by
    calc (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt Sigma * (U ⊗ₖ V) * CFC.sqrt Sigma‖ ^ 2)
        ≤ opNorm Sigma * (open scoped Matrix.Norms.Frobenius in ‖U ⊗ₖ V‖ ^ 2) * opNorm Sigma :=
          frobenius_norm_sqrt_mul_mul_sqrt_le hSigma hSigma (U ⊗ₖ V)
      _ = opNorm Sigma ^ 2 := by rw [frobenius_norm_sq_kronecker, hU, hV, one_pow, mul_one]; ring
  have hb_opSigma : opNorm Sigma ^ 2 ≤ S ^ 2 := by
    have hlin : opNorm Sigma ≤ S := by open scoped Matrix.Norms.L2Operator in
      calc opNorm Sigma ≤ ∑ j : K, ‖Φ j ⊗ₖ Ψ j‖ := norm_sum_le _ _
        _ = S := Finset.sum_congr rfl fun j _ ↦ l2_opNorm_kronecker (Φ j) (Ψ j)
    exact pow_le_pow_left₀ (opNorm_nonneg Sigma) hlin 2
  have hb_term2 : (4 / α) * (∑ j : K, opNorm (Ψ j) * (Φ j).trace) ^ 2 ≤ 4 * S ^ 2 :=
    (bound_weighted_trace_sq hΦ hα_pos hα).trans_eq (by
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  have hb_term3 : (4 / β) * (∑ j : K, opNorm (Φ j) * (Ψ j).trace) ^ 2 ≤ 4 * S ^ 2 :=
    bound_weighted_trace_sq hΨ hβ_pos hβ
  have hb_term1 : 4 * Sigma.trace ^ 2 / (α * β) ≤ 4 * S ^ 2 := by
    have htr_le : Sigma.trace ≤ (Real.sqrt α * Real.sqrt β) * S := by
      rw [show Sigma.trace = ∑ j : K, (Φ j).trace * (Ψ j).trace by
        simp [Sigma, trace_sum, trace_kronecker]]
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      calc (Φ j).trace * (Ψ j).trace
          ≤ (Real.sqrt α * opNorm (Φ j)) * (Real.sqrt β * opNorm (Ψ j)) :=
            mul_le_mul (posSemidef_trace_le_sqrt_mul_opNorm (hα j))
              (posSemidef_trace_le_sqrt_mul_opNorm (hβ j)) (hΨ j).trace_nonneg
              (mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _))
        _ = Real.sqrt α * Real.sqrt β * (opNorm (Φ j) * opNorm (Ψ j)) := by ring
    have hsq : Sigma.trace ^ 2 ≤ (α * β) * S ^ 2 :=
      (pow_le_pow_left₀ hSigma.trace_nonneg htr_le 2).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt hα_pos.le, Real.sq_sqrt hβ_pos.le])
    calc 4 * Sigma.trace ^ 2 / (α * β) = (4 / (α * β)) * Sigma.trace ^ 2 := by ring
      _ ≤ (4 / (α * β)) * ((α * β) * S ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4 * S ^ 2 := by field_simp [hα_pos.ne', hβ_pos.ne']
  open scoped Matrix.Norms.Frobenius in
  have hfour := frobenius_norm_sq_add_four_le
    (CFC.sqrt Sigma * (ΔP ⊗ₖ ΔQ) * CFC.sqrt Sigma) (CFC.sqrt Sigma * (U ⊗ₖ ΔQ) * CFC.sqrt Sigma)
    (CFC.sqrt Sigma * (ΔP ⊗ₖ V) * CFC.sqrt Sigma) (CFC.sqrt Sigma * (U ⊗ₖ V) * CFC.sqrt Sigma)
  rw [← hdecomp] at hfour
  have hb_T2 := (frobenius_norm_sq_sqrt_kronecker_left_le hΦ hΨ hU ΔQ).trans hsup3
  have hb_T3 := (frobenius_norm_sq_sqrt_kronecker_right_le hΦ hΨ ΔP hV).trans hsup2
  dsimp only [Sigma] at hfour hb_T4 hb_term1 hb_opSigma
  dsimp only [opNorm] at hb_T4 hb_term1 hb_term2 hb_term3 hb_opSigma S
  change ‖CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j) * (pq.1 ⊗ₖ pq.2) *
    CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j)‖ ^ 2 ≤ 52 * S ^ 2
  linarith [hfour, hsup1, hb_T2, hb_T3, hb_T4, hb_term1, hb_term2, hb_term3, hb_opSigma]

/-- Almost-sure form of **Lemma 4.4**: under
`truncatedPosterior Φ Ψ α β U V`, `‖Σ^{1/2}(P ⊗ Q)Σ^{1/2}‖_F² ≤ 52 (∑_j ‖Φ_j‖ ‖Ψ_j‖)²`
holds almost surely. -/
theorem ae_frobenius_norm_sq_sqrt_kronecker_sqrt_le
    {K p q : Type*} [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα : ∀ j, opEffectiveRank (Φ j) ^ 2 ≤ α) (hβ : ∀ j, opEffectiveRank (Ψ j) ^ 2 ≤ β)
    {U : Matrix p p ℝ} {V : Matrix q q ℝ} (hU : open scoped Matrix.Norms.Frobenius in ‖U‖ = 1)
    (hV : open scoped Matrix.Norms.Frobenius in ‖V‖ = 1) :
    ∀ᵐ pq : Matrix p p ℝ × Matrix q q ℝ ∂(truncatedPosterior Φ Ψ α β U V),
      (open scoped Matrix.Norms.Frobenius in
        ‖CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j) * (pq.1 ⊗ₖ pq.2) * CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j)‖ ^ 2) ≤
        52 * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
          (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 := by
  filter_upwards [ae_mem_posteriorSupport_truncatedPosterior Φ Ψ α β U V] with pq hpq
  exact frobenius_norm_sq_sqrt_kronecker_sqrt_le_of_mem_posteriorSupport
    hΦ hΨ hα_pos hβ_pos hα hβ hU hV hpq

/-- Counterexample demonstrating that the constant `13` in Lemma 4.4 (`\label{lem:support}`,
line 547) cannot hold: for `K = p = q = 1`, `Φ₁ = Ψ₁ = U = V = [1]`, and
`(P, Q) = ([3], [2]) ∈ Υ(U, V)`, `‖Σ^{1/2}(P ⊗ Q)Σ^{1/2}‖_F² = 36 > 13`. -/
theorem exists_counterexample_lemma_support_const_thirteen :
    ∃ (Φ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (Ψ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (U : Matrix (Fin 1) (Fin 1) ℝ) (V : Matrix (Fin 1) (Fin 1) ℝ)
      (pq : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ),
      (∀ j, (Φ j).PosSemidef) ∧ (∀ j, (Ψ j).PosSemidef) ∧ 0 < priorAlpha Φ ∧ 0 < priorBeta Ψ ∧
      (open scoped Matrix.Norms.Frobenius in ‖U‖ = 1) ∧
      (open scoped Matrix.Norms.Frobenius in ‖V‖ = 1) ∧
      pq ∈ posteriorSupport Φ Ψ (priorAlpha Φ) (priorBeta Ψ) U V ∧
      (open scoped Matrix.Norms.Frobenius in
        13 * (∑ j : Fin 1, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
          (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 <
        ‖CFC.sqrt (∑ j : Fin 1, Φ j ⊗ₖ Ψ j) * (pq.1 ⊗ₖ pq.2) *
          CFC.sqrt (∑ j : Fin 1, Φ j ⊗ₖ Ψ j)‖ ^ 2) := by open scoped Matrix.Norms.Frobenius in
  let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1; let I11 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
  let Φ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ I1
  let pq : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := ((3 : ℝ) • I1, (2 : ℝ) • I1)
  have h1_op : opNorm I1 = 1 := by open scoped Matrix.Norms.L2Operator in simp [opNorm, I1]
  have h1_tr : I1.trace = 1 := by simp [I1]
  have h11_tr : I11.trace = 1 := by simp [I11]
  have h1_frob : ‖I1‖ = 1 := by rw [frobenius_norm_def]; simp [I1]
  have h11_frob : ‖I11‖ = 1 := by rw [frobenius_norm_def]; simp [I11, Fintype.sum_prod_type]
  have h1_rank : opEffectiveRank I1 = 1 := by
    rw [opEffectiveRank_def]; change I1.trace / opNorm I1 = 1; simp [h1_tr, h1_op]
  have hα_eq : priorAlpha Φ = 1 := by rw [priorAlpha_def]; simp [Φ, h1_rank]
  have hβ_eq : priorBeta Φ = 1 := by rw [priorBeta_def]; simp [Φ, h1_rank]
  have hSigma_eq : (∑ j : Fin 1, Φ j ⊗ₖ Φ j) = I11 := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; exact one_kronecker_one
  have hp_sub : (3 : ℝ) • I1 - I1 = (2 : ℝ) • I1 := by
    ext i j; fin_cases i; fin_cases j; simp [I1]; norm_num
  have hq_sub : (2 : ℝ) • I1 - I1 = (1 : ℝ) • I1 := by
    ext i j; fin_cases i; fin_cases j; simp [I1]; norm_num
  have hkr (a b c : ℝ) (hc : a * b = c) : (a • I1) ⊗ₖ (b • I1) = c • I11 := by
    ext ⟨i, k⟩ ⟨j, l⟩; fin_cases i; fin_cases k; fin_cases j; fin_cases l
    simp [I1, I11, kroneckerMap_apply, hc]
  refine ⟨Φ, Φ, I1, I1, pq, fun _ ↦ Matrix.PosSemidef.one, fun _ ↦ Matrix.PosSemidef.one,
    by simp [hα_eq], by simp [hβ_eq], h1_frob, h1_frob, ?_, ?_⟩
  · rw [mem_posteriorSupport_iff]
    dsimp only [Φ, pq]
    change ‖CFC.sqrt (∑ j, Φ j ⊗ₖ Φ j) * ((3 : ℝ) • I1 - I1) ⊗ₖ ((2 : ℝ) • I1 - I1) *
        CFC.sqrt (∑ j, Φ j ⊗ₖ Φ j)‖ ^ 2 ≤ 4 * (∑ j, Φ j ⊗ₖ Φ j).trace ^ 2 / (priorAlpha Φ *
        priorBeta Φ) ∧
      ‖CFC.sqrt (∑ j, opNorm (Φ j) • Φ j) * ((3 : ℝ) • I1 - I1) *
        CFC.sqrt (∑ j, opNorm (Φ j) • Φ j)‖ ^ 2 ≤ 4 / priorAlpha Φ *
        (∑ j, opNorm (Φ j) * (Φ j).trace) ^ 2 ∧
      ‖CFC.sqrt (∑ j, opNorm (Φ j) • Φ j) * ((2 : ℝ) • I1 - I1) *
        CFC.sqrt (∑ j, opNorm (Φ j) • Φ j)‖ ^ 2 ≤ 4 / priorBeta Φ *
        (∑ j, opNorm (Φ j) * (Φ j).trace) ^ 2
    rw [hSigma_eq, CFC.sqrt_one, one_mul, mul_one, hα_eq, hβ_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only [Φ]
    rw [h1_op, one_smul, CFC.sqrt_one, one_mul, mul_one, hp_sub, hq_sub, hkr 2 1 2 (mul_one 2),
      one_smul]
    change ‖(2 : ℝ) • I11‖ ^ 2 ≤ 4 * I11.trace ^ 2 / 1 ∧
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) * ((2 : ℝ) • I1)‖ ^ 2 ≤ 4 / 1 * (1 * I1.trace) ^ 2 ∧
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) * I1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 ≤
        4 / 1 * (1 * I1.trace) ^ 2
    rw [one_mul, mul_one, norm_smul, Real.norm_ofNat, h11_frob, mul_one, h11_tr, h1_tr]
    have h2I1 : ‖(2 : ℝ) • I1‖ = 2 := by rw [norm_smul, Real.norm_ofNat, h1_frob, mul_one]
    have h1I1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) * I1‖ = 1 := by rw [one_mul, h1_frob]
    rw [h2I1, h1I1]; norm_num
  · dsimp only [Φ, pq]; rw [hSigma_eq, CFC.sqrt_one, one_mul, mul_one,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change 13 * (opNorm I1 * opNorm I1) ^ 2 < ‖((3 : ℝ) • I1) ⊗ₖ ((2 : ℝ) • I1)‖ ^ 2
    rw [h1_op, hkr 3 2 6 (by norm_num), norm_smul, Real.norm_ofNat, h11_frob]; norm_num

end LemmaSupport

end Papers.arxiv_2402_10032
