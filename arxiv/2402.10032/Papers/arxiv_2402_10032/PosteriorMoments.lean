module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_10032.KroneckerRearrangement
public import Papers.arxiv_2402_10032.PosteriorConcentration
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Marginal Symmetry, Unbiasedness, and Second Moment of the Truncated Posterior

Formalizes the marginal symmetry, unbiasedness, and expected quadratic-form bound under the
truncated shifted Gaussian posterior `ρ_{U,V}` (`truncatedPosterior Φ Ψ α β U V`) in Section 4
(Steps 2–3) of Nikita Puchkin and Maxim Rakhuba, *Dimension-free Structured Covariance Estimation*
(`arXiv:2402.10032v1`):

- **Marginal sign-flip invariance** (`truncatedPosterior_zero_map_neg_fst`,
  `truncatedPosterior_zero_map_neg_snd`): invariance of `truncatedPosterior Φ Ψ α β 0 0` under
  `(P, Q) ↦ (-P, Q)` and `(P, Q) ↦ (P, -Q)`.
- **Unbiasedness for bilinear and Kronecker traces**
  (`integral_trace_mul_transpose_mul_truncatedPosterior`,
  `integral_trace_kronecker_mul_truncatedPosterior`): `𝔼_{(P,Q)~ρ_{U,V}}[Tr(Zᵀ Qᵀ Z P)] =
  Tr(Zᵀ Vᵀ Z U)` and `𝔼_{(P,Q)~ρ_{U,V}}[Tr((P ⊗ Q) M)] = Tr((U ⊗ V) M)`.
- **Posterior second moment bound**
  (`integral_frobenius_norm_sq_sqrt_kronecker_sqrt_truncatedPosterior_le`): marginal parity
  cancellation eliminates all cross-terms in `P = P₀ + U` and `Q = Q₀ + V`, recovering the exact
  constant `13` in expectation:
  `∫ ‖Σ^{1/2}(P ⊗ Q)Σ^{1/2}‖_F^2 ∂ρ_{U,V} ≤ 13 (∑_j ‖Φ_j‖ ‖Ψ_j‖)^2`.

## Source correspondence & errata

Corresponds to `main_colt.tex` (`arXiv:2402.10032v1`): Section 4,
`\eqref{eq:pac-bayes}` (line 524) and Step 3 (`\eqref{eq:exp_moment_bound}`, lines 555–571).
While Lemma 4.4 has sharp pointwise constant `52` on `Υ(U, V)`
(`PosteriorConcentration.lean`), marginal parity symmetry under `ρ_{U,V}` yields the exact
constant `13` in expectation.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2402_10032

section PosteriorSymmetry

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

private lemma measurable_neg_mat {p : Type*} :
    Measurable (Neg.neg : Matrix p p ℝ → Matrix p p ℝ) :=
  measurable_matrix fun i j ↦ (Matrix.measurable_apply (i := i) (j := j)).neg

private lemma measurable_shiftPair {p q : Type*} (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1 + U, pq.2 + V)) :=
  (measurable_matrix fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).add measurable_const).prodMk
    (measurable_matrix fun i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).add measurable_const)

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

private noncomputable def negFstPairEquiv {p q : Type*} :
    (Matrix p p ℝ × Matrix q q ℝ) ≃ᵐ (Matrix p p ℝ × Matrix q q ℝ) where
  toFun pq := (-pq.1, pq.2)
  invFun pq := (-pq.1, pq.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := (measurable_neg_mat.comp measurable_fst).prodMk measurable_snd
  measurable_invFun := (measurable_neg_mat.comp measurable_fst).prodMk measurable_snd

private noncomputable def negSndPairEquiv {p q : Type*} :
    (Matrix p p ℝ × Matrix q q ℝ) ≃ᵐ (Matrix p p ℝ × Matrix q q ℝ) where
  toFun pq := (pq.1, -pq.2)
  invFun pq := (pq.1, -pq.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := measurable_fst.prodMk (measurable_neg_mat.comp measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_neg_mat.comp measurable_snd)

private lemma neg_kronecker {m n p q : Type*} (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerMap_apply]

private lemma kronecker_neg {m n p q : Type*} (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerMap_apply]

private lemma add_kronecker {m n p q : Type*} (A B : Matrix m n ℝ) (C : Matrix p q ℝ) :
    (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerMap_apply, add_mul]

private lemma kronecker_add {m n p q : Type*} (A : Matrix m n ℝ) (B C : Matrix p q ℝ) :
    A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerMap_apply, mul_add]

private lemma neg_fst_mem_posteriorSupport_zero_iff {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (pq : Matrix p p ℝ × Matrix q q ℝ) :
    (-pq.1, pq.2) ∈ posteriorSupport Φ Ψ α β 0 0 ↔ pq ∈ posteriorSupport Φ Ψ α β 0 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp only [mem_posteriorSupport_iff, sub_zero, neg_kronecker, Matrix.mul_neg,
    Matrix.neg_mul, norm_neg]

private lemma neg_snd_mem_posteriorSupport_zero_iff {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (pq : Matrix p p ℝ × Matrix q q ℝ) :
    (pq.1, -pq.2) ∈ posteriorSupport Φ Ψ α β 0 0 ↔ pq ∈ posteriorSupport Φ Ψ α β 0 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp only [mem_posteriorSupport_iff, sub_zero, kronecker_neg, Matrix.mul_neg,
    Matrix.neg_mul, norm_neg]

/-- Marginal invariance of `truncatedPosterior Φ Ψ α β 0 0` under `(P, Q) ↦ (-P, Q)`. -/
theorem truncatedPosterior_zero_map_neg_fst {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ) :
    (truncatedPosterior Φ Ψ α β 0 0).map (fun pq ↦ (-pq.1, pq.2)) =
      truncatedPosterior Φ Ψ α β 0 0 := by
  have hpre : (negFstPairEquiv (p := p) (q := q)) ⁻¹' posteriorSupport Φ Ψ α β 0 0 =
      posteriorSupport Φ Ψ α β 0 0 :=
    Set.ext fun pq ↦ neg_fst_mem_posteriorSupport_zero_iff Φ Ψ α β pq
  have hpm : (priorMeasure (p := p) (q := q) α β).map (fun pq ↦ (-pq.1, pq.2)) =
      priorMeasure α β := by
    rw [priorMeasure_def, show (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, pq.2)) =
      Prod.map Neg.neg id from rfl,
      ← Measure.map_prod_map _ _ measurable_neg_mat measurable_id,
      priorLeft_map_neg, Measure.map_id]
  rw [show (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, pq.2)) = negFstPairEquiv from rfl,
    truncatedPosterior_def, ProbabilityTheory.cond, shiftedPrior_def,
    show (priorMeasure α β).map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      (pq.1 + 0, pq.2 + 0)) = priorMeasure α β by simp,
    Measure.map_smul _ negFstPairEquiv.measurable.aemeasurable]
  congr 1; ext s hs
  rw [Measure.map_apply negFstPairEquiv.measurable hs,
    Measure.restrict_apply ((negFstPairEquiv (p := p) (q := q)).measurable hs),
    Measure.restrict_apply hs]
  have hpm2 : (priorMeasure (p := p) (q := q) α β).map (negFstPairEquiv (p := p) (q := q)) =
      priorMeasure α β := hpm
  conv_rhs => rw [← hpm2, Measure.map_apply negFstPairEquiv.measurable
    (hs.inter (measurableSet_posteriorSupport _ _ _ _ _ _))]
  have hpre_s : (negFstPairEquiv (p := p) (q := q)) ⁻¹' (s ∩ posteriorSupport Φ Ψ α β 0 0) =
      (negFstPairEquiv (p := p) (q := q)) ⁻¹' s ∩ posteriorSupport Φ Ψ α β 0 0 := by
    rw [Set.preimage_inter, hpre]
  exact congrArg (priorMeasure α β) hpre_s.symm

/-- Marginal invariance of `truncatedPosterior Φ Ψ α β 0 0` under `(P, Q) ↦ (P, -Q)`. -/
theorem truncatedPosterior_zero_map_neg_snd {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ) :
    (truncatedPosterior Φ Ψ α β 0 0).map (fun pq ↦ (pq.1, -pq.2)) =
      truncatedPosterior Φ Ψ α β 0 0 := by
  have hpre : (negSndPairEquiv (p := p) (q := q)) ⁻¹' posteriorSupport Φ Ψ α β 0 0 =
      posteriorSupport Φ Ψ α β 0 0 :=
    Set.ext fun pq ↦ neg_snd_mem_posteriorSupport_zero_iff Φ Ψ α β pq
  have hpm : (priorMeasure (p := p) (q := q) α β).map (fun pq ↦ (pq.1, -pq.2)) =
      priorMeasure α β := by
    rw [priorMeasure_def, show (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1, -pq.2)) =
      Prod.map id Neg.neg from rfl,
      ← Measure.map_prod_map _ _ measurable_id measurable_neg_mat,
      Measure.map_id, show priorRight β = priorLeft β from rfl, priorLeft_map_neg]
  rw [show (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1, -pq.2)) = negSndPairEquiv from rfl,
    truncatedPosterior_def, ProbabilityTheory.cond, shiftedPrior_def,
    show (priorMeasure α β).map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      (pq.1 + 0, pq.2 + 0)) = priorMeasure α β by simp,
    Measure.map_smul _ negSndPairEquiv.measurable.aemeasurable]
  congr 1; ext s hs
  rw [Measure.map_apply negSndPairEquiv.measurable hs,
    Measure.restrict_apply ((negSndPairEquiv (p := p) (q := q)).measurable hs),
    Measure.restrict_apply hs]
  have hpm2 : (priorMeasure (p := p) (q := q) α β).map (negSndPairEquiv (p := p) (q := q)) =
      priorMeasure α β := hpm
  conv_rhs => rw [← hpm2, Measure.map_apply negSndPairEquiv.measurable
    (hs.inter (measurableSet_posteriorSupport _ _ _ _ _ _))]
  have hpre_s : (negSndPairEquiv (p := p) (q := q)) ⁻¹' (s ∩ posteriorSupport Φ Ψ α β 0 0) =
      (negSndPairEquiv (p := p) (q := q)) ⁻¹' s ∩ posteriorSupport Φ Ψ α β 0 0 := by
    rw [Set.preimage_inter, hpre]
  exact congrArg (priorMeasure α β) hpre_s.symm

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

private lemma integrable_entry_priorLeft {p : Type*} [Fintype p] (α : ℝ) (i j : p) :
    Integrable (fun X : Matrix p p ℝ ↦ X i j) (priorLeft α) := by
  rw [priorLeft_def, integrable_map_measure
    (Matrix.measurable_apply (i := i) (j := j)).aestronglyMeasurable
    (measurable_priorLeftMap α).aemeasurable]
  simp only [Function.comp_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact ((memLp_eval_stdGaussian (j, i)).integrable one_le_two).const_mul _

private lemma integrable_entry_mul_entry_priorMeasure {p q : Type*} [Fintype p] [Fintype q]
    (α β : ℝ) (i j : p) (k l : q) :
    Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ pq.1 i j * pq.2 k l)
      (priorMeasure α β) := by
  rw [priorMeasure_def]
  exact (integrable_entry_priorLeft α i j).mul_prod (integrable_entry_priorLeft β k l)

private lemma integrable_bilin_shiftedPrior {p q : Type*} [Fintype p] [Fintype q]
    (α β : ℝ) (U₀ : Matrix p p ℝ) (V₀ : Matrix q q ℝ)
    (g : Matrix p p ℝ → Matrix q q ℝ → ℝ)
    (hg : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, g P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀) :
    Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ g pq.1 pq.2)
      (shiftedPrior α β U₀ V₀) := by
  rcases hg with ⟨c, d₁, d₂, d₀, hrep⟩
  rw [shiftedPrior_def]
  have hm : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ g pq.1 pq.2) := by
    simp_rw [hrep]
    exact (((Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul (((Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)))).add
      (Finset.measurable_sum _ fun a _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp measurable_fst))).add
      (Finset.measurable_sum _ fun b _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp measurable_snd))).add measurable_const
  rw [integrable_map_measure hm.aestronglyMeasurable (measurable_shiftPair U₀ V₀).aemeasurable]
  have heq : (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ g (pq.1 + U₀) (pq.2 + V₀)) =
      fun pq ↦ (∑ a : p × p, ∑ b : q × q, c a b * (pq.1 a.1 a.2 * pq.2 b.1 b.2)) +
        (∑ a : p × p, (d₁ a + ∑ b : q × q, c a b * V₀ b.1 b.2) * pq.1 a.1 a.2) +
        (∑ b : q × q, (d₂ b + ∑ a : p × p, c a b * U₀ a.1 a.2) * pq.2 b.1 b.2) +
        ((∑ a : p × p, ∑ b : q × q, c a b * (U₀ a.1 a.2 * V₀ b.1 b.2)) +
          (∑ a : p × p, d₁ a * U₀ a.1 a.2) + (∑ b : q × q, d₂ b * V₀ b.1 b.2) + d₀) := by
    ext pq
    simp only [hrep, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      mul_assoc]
    have hcomm : (∑ a : p × p, ∑ b : q × q, c a b * (U₀ a.1 a.2 * pq.2 b.1 b.2)) =
        ∑ b : q × q, ∑ a : p × p, c a b * (U₀ a.1 a.2 * pq.2 b.1 b.2) := Finset.sum_comm
    have hcomm2 : (∑ a : p × p, ∑ b : q × q, c a b * (pq.1 a.1 a.2 * V₀ b.1 b.2)) =
        ∑ a : p × p, ∑ b : q × q, c a b * (V₀ b.1 b.2 * pq.1 a.1 a.2) :=
      Finset.sum_congr (ι := p × p) (M := ℝ) rfl fun a _ ↦
        Finset.sum_congr (ι := q × q) (M := ℝ) rfl fun b _ ↦ by ring
    rw [hcomm, hcomm2]; ring
  rw [Function.comp_def, heq]
  refine (((integrable_sum _ fun a _ ↦ integrable_sum _ fun b _ ↦
    (integrable_entry_mul_entry_priorMeasure α β a.1 a.2 b.1 b.2).const_mul _).add
    (integrable_sum _ fun a _ ↦ ?_)).add
    (integrable_sum _ fun b _ ↦ ?_)).add (integrable_const _)
  · rw [priorMeasure_def]
    exact ((integrable_entry_priorLeft α a.1 a.2).comp_fst (ν := priorRight β)).const_mul _
  · rw [priorMeasure_def]
    exact ((integrable_entry_priorLeft β b.1 b.2).comp_snd (μ := priorLeft α)).const_mul _

private lemma integrable_bilin_truncatedPosterior {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U₀ : Matrix p p ℝ) (V₀ : Matrix q q ℝ)
    (g : Matrix p p ℝ → Matrix q q ℝ → ℝ)
    (hg : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, g P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀) :
    Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ g pq.1 pq.2)
      (truncatedPosterior Φ Ψ α β U₀ V₀) :=
  Integrable.mono_measure ((integrable_bilin_shiftedPrior α β U₀ V₀ g hg).smul_measure
    (by norm_num)) (truncatedPosterior_le_four_smul_shiftedPrior hΦ hΨ hα hβ U₀ V₀)

private lemma integral_odd_fst_truncatedPosterior_zero {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    {g : Matrix p p ℝ × Matrix q q ℝ → ℝ} (hm : Measurable g)
    (hneg : ∀ pq, g (-pq.1, pq.2) = -g pq) :
    ∫ pq, g pq ∂(truncatedPosterior Φ Ψ α β 0 0) = 0 := by
  have hm_neg : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, pq.2)) :=
    (measurable_neg_mat.comp measurable_fst).prodMk measurable_snd
  have h1 : ∫ pq, g pq ∂(truncatedPosterior Φ Ψ α β 0 0) =
      ∫ pq, g (-pq.1, pq.2) ∂(truncatedPosterior Φ Ψ α β 0 0) := by
    conv_lhs => rw [← truncatedPosterior_zero_map_neg_fst Φ Ψ α β]
    rw [integral_map hm_neg.aemeasurable hm.aestronglyMeasurable]
  simp_rw [hneg] at h1; rw [integral_neg] at h1; linarith

private lemma integral_odd_snd_truncatedPosterior_zero {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    {g : Matrix p p ℝ × Matrix q q ℝ → ℝ} (hm : Measurable g)
    (hneg : ∀ pq, g (pq.1, -pq.2) = -g pq) :
    ∫ pq, g pq ∂(truncatedPosterior Φ Ψ α β 0 0) = 0 := by
  have hm_neg : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1, -pq.2)) :=
    measurable_fst.prodMk (measurable_neg_mat.comp measurable_snd)
  have h1 : ∫ pq, g pq ∂(truncatedPosterior Φ Ψ α β 0 0) =
      ∫ pq, g (pq.1, -pq.2) ∂(truncatedPosterior Φ Ψ α β 0 0) := by
    conv_lhs => rw [← truncatedPosterior_zero_map_neg_snd Φ Ψ α β]
    rw [integral_map hm_neg.aemeasurable hm.aestronglyMeasurable]
  simp_rw [hneg] at h1; rw [integral_neg] at h1; linarith

private lemma trace_mul_transpose_mul_mul_bilin {p q : Type*} [Fintype p] [Fintype q]
    (Z : Matrix q p ℝ) (P : Matrix p p ℝ) (Q : Matrix q q ℝ) :
    (Zᵀ * Qᵀ * Z * P).trace = ∑ a : p × p, ∑ b : q × q,
      (Z b.2 a.2 * Z b.1 a.1) * (P a.1 a.2 * Q b.1 b.2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset p) = _) fun i _ ↦
    Finset.sum_congr (rfl : (Finset.univ : Finset p) = _) fun j _ ↦
    Finset.sum_congr (rfl : (Finset.univ : Finset q) = _) fun k _ ↦
    Finset.sum_congr (rfl : (Finset.univ : Finset q) = _) fun l _ ↦ by ring

private lemma trace_kronecker_mul_bilin {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix (p × q) (p × q) ℝ) (P : Matrix p p ℝ) (Q : Matrix q q ℝ) :
    ((P ⊗ₖ Q) * M).trace = ∑ a : p × p, ∑ b : q × q,
      (M (a.2, b.2) (a.1, b.1)) * (P a.1 a.2 * Q b.1 b.2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
    Fintype.sum_prod_type]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Unbiasedness of `truncatedPosterior Φ Ψ α β U V` for the bilinear quadratic-form trace
`(P, Q) ↦ (Zᵀ * Qᵀ * Z * P).trace`. -/
theorem integral_trace_mul_transpose_mul_truncatedPosterior {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (Z : Matrix q p ℝ) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    ∫ pq : Matrix p p ℝ × Matrix q q ℝ, (Zᵀ * pq.2ᵀ * Z * pq.1).trace
      ∂(truncatedPosterior Φ Ψ α β U V) = (Zᵀ * Vᵀ * Z * U).trace := by
  have := isProbabilityMeasure_truncatedPosterior hΦ hΨ hα hβ 0 0
  let f1 (P : Matrix p p ℝ) (Q : Matrix q q ℝ) : ℝ := (Zᵀ * Qᵀ * Z * P).trace
  let f2 (P : Matrix p p ℝ) (Q : Matrix q q ℝ) : ℝ := (Zᵀ * Qᵀ * Z * U).trace
  let f3 (P : Matrix p p ℝ) (Q : Matrix q q ℝ) : ℝ := (Zᵀ * Vᵀ * Z * P).trace
  have hrep1' : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, f1 P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀ :=
    ⟨fun a b ↦ Z b.2 a.2 * Z b.1 a.1, fun _ ↦ 0, fun _ ↦ 0, 0, fun P Q ↦ by
      simp [f1, trace_mul_transpose_mul_mul_bilin]⟩
  have hrep2' : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, f2 P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀ :=
    ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun b ↦ ∑ a : p × p, (Z b.2 a.2 * Z b.1 a.1) * U a.1 a.2, 0,
      fun P Q ↦ by
        simp only [f2, trace_mul_transpose_mul_mul_bilin, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr (ι := q × q) (M := ℝ) rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr (ι := p × p) (M := ℝ) rfl fun a _ ↦ by ring⟩
  have hrep3' : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, f3 P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀ :=
    ⟨fun _ _ ↦ 0, fun a ↦ ∑ b : q × q, (Z b.2 a.2 * Z b.1 a.1) * V b.1 b.2, fun _ ↦ 0, 0,
      fun P Q ↦ by
        simp only [f3, trace_mul_transpose_mul_mul_bilin, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add]
        refine Finset.sum_congr (ι := p × p) (M := ℝ) rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr (ι := q × q) (M := ℝ) rfl fun b _ ↦ by ring⟩
  have hi1 := integrable_bilin_truncatedPosterior hΦ hΨ hα hβ 0 0 f1 hrep1'
  have hi2 := integrable_bilin_truncatedPosterior hΦ hΨ hα hβ 0 0 f2 hrep2'
  have hi3 := integrable_bilin_truncatedPosterior hΦ hΨ hα hβ 0 0 f3 hrep3'
  have hm1 : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ f1 pq.1 pq.2) := by
    simp only [f1, trace_mul_transpose_mul_mul_bilin]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul ((Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd))
  have hm2 : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ f2 pq.1 pq.2) := by
    simp only [f2, trace_mul_transpose_mul_mul_bilin]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul (measurable_const.mul (Matrix.measurable_apply.comp measurable_snd))
  have hm3 : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ f3 pq.1 pq.2) := by
    simp only [f3, trace_mul_transpose_mul_mul_bilin]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul ((Matrix.measurable_apply.comp measurable_fst).mul measurable_const)
  rw [truncatedPosterior_eq_map_add,
    integral_map (measurable_shiftPair U V).aemeasurable hm1.aestronglyMeasurable]
  have hsplit : (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ f1 (pq.1 + U) (pq.2 + V)) =
      fun pq ↦ ((f1 pq.1 pq.2 + f2 pq.1 pq.2) + f3 pq.1 pq.2) + (Zᵀ * Vᵀ * Z * U).trace := by
    ext ⟨P, Q⟩; simp only [f1, f2, f3, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_add]; ring
  dsimp only; rw [hsplit]
  have hi12 : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      f1 pq.1 pq.2 + f2 pq.1 pq.2) (truncatedPosterior Φ Ψ α β 0 0) := hi1.add hi2
  have hi123 : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      (f1 pq.1 pq.2 + f2 pq.1 pq.2) + f3 pq.1 pq.2) (truncatedPosterior Φ Ψ α β 0 0) :=
    hi12.add hi3
  rw [integral_add hi123 (integrable_const _), integral_add hi12 hi3, integral_add hi1 hi2,
    integral_odd_fst_truncatedPosterior_zero Φ Ψ α β hm1
      (fun _ ↦ by simp [f1, Matrix.trace_neg]),
    integral_odd_snd_truncatedPosterior_zero Φ Ψ α β hm2
      (fun _ ↦ by simp [f2, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.trace_neg]),
    integral_odd_fst_truncatedPosterior_zero Φ Ψ α β hm3
      (fun _ ↦ by simp [f3, Matrix.trace_neg])]
  simp

/-- Unbiasedness of `truncatedPosterior Φ Ψ α β U V` for the Kronecker trace
`(P, Q) ↦ ((P ⊗ₖ Q) * M).trace`. -/
theorem integral_trace_kronecker_mul_truncatedPosterior {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (M : Matrix (p × q) (p × q) ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    ∫ pq : Matrix p p ℝ × Matrix q q ℝ, ((pq.1 ⊗ₖ pq.2) * M).trace
      ∂(truncatedPosterior Φ Ψ α β U V) = ((U ⊗ₖ V) * M).trace := by
  have := isProbabilityMeasure_truncatedPosterior hΦ hΨ hα hβ 0 0
  let f1 (P : Matrix p p ℝ) (Q : Matrix q q ℝ) : ℝ := ((P ⊗ₖ Q) * M).trace
  let f2 (P : Matrix p p ℝ) (Q : Matrix q q ℝ) : ℝ := ((U ⊗ₖ Q) * M).trace
  let f3 (P : Matrix p p ℝ) (Q : Matrix q q ℝ) : ℝ := ((P ⊗ₖ V) * M).trace
  have hrep1' : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, f1 P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀ :=
    ⟨fun a b ↦ M (a.2, b.2) (a.1, b.1), fun _ ↦ 0, fun _ ↦ 0, 0, fun P Q ↦ by
      simp [f1, trace_kronecker_mul_bilin]⟩
  have hrep2' : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, f2 P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀ :=
    ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun b ↦ ∑ a : p × p, M (a.2, b.2) (a.1, b.1) * U a.1 a.2, 0,
      fun P Q ↦ by
        simp only [f2, trace_kronecker_mul_bilin, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr (ι := q × q) (M := ℝ) rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr (ι := p × p) (M := ℝ) rfl fun a _ ↦ by ring⟩
  have hrep3' : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, f3 P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀ :=
    ⟨fun _ _ ↦ 0, fun a ↦ ∑ b : q × q, M (a.2, b.2) (a.1, b.1) * V b.1 b.2, fun _ ↦ 0, 0,
      fun P Q ↦ by
        simp only [f3, trace_kronecker_mul_bilin, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add]
        refine Finset.sum_congr (ι := p × p) (M := ℝ) rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr (ι := q × q) (M := ℝ) rfl fun b _ ↦ by ring⟩
  have hi1 := integrable_bilin_truncatedPosterior hΦ hΨ hα hβ 0 0 f1 hrep1'
  have hi2 := integrable_bilin_truncatedPosterior hΦ hΨ hα hβ 0 0 f2 hrep2'
  have hi3 := integrable_bilin_truncatedPosterior hΦ hΨ hα hβ 0 0 f3 hrep3'
  have hm1 : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ f1 pq.1 pq.2) := by
    simp only [f1, trace_kronecker_mul_bilin]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul ((Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd))
  have hm2 : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ f2 pq.1 pq.2) := by
    simp only [f2, trace_kronecker_mul_bilin]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul (measurable_const.mul (Matrix.measurable_apply.comp measurable_snd))
  have hm3 : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ f3 pq.1 pq.2) := by
    simp only [f3, trace_kronecker_mul_bilin]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul ((Matrix.measurable_apply.comp measurable_fst).mul measurable_const)
  rw [truncatedPosterior_eq_map_add,
    integral_map (measurable_shiftPair U V).aemeasurable hm1.aestronglyMeasurable]
  have hsplit : (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ f1 (pq.1 + U) (pq.2 + V)) =
      fun pq ↦ ((f1 pq.1 pq.2 + f2 pq.1 pq.2) + f3 pq.1 pq.2) + ((U ⊗ₖ V) * M).trace := by
    ext ⟨P, Q⟩; simp only [f1, f2, f3, add_kronecker, kronecker_add, Matrix.add_mul,
      Matrix.trace_add]; ring
  dsimp only; rw [hsplit]
  have hi12 : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      f1 pq.1 pq.2 + f2 pq.1 pq.2) (truncatedPosterior Φ Ψ α β 0 0) := hi1.add hi2
  have hi123 : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      (f1 pq.1 pq.2 + f2 pq.1 pq.2) + f3 pq.1 pq.2) (truncatedPosterior Φ Ψ α β 0 0) :=
    hi12.add hi3
  rw [integral_add hi123 (integrable_const _), integral_add hi12 hi3, integral_add hi1 hi2,
    integral_odd_fst_truncatedPosterior_zero Φ Ψ α β hm1
      (fun _ ↦ by simp [f1, neg_kronecker, Matrix.trace_neg]),
    integral_odd_snd_truncatedPosterior_zero Φ Ψ α β hm2
      (fun _ ↦ by simp [f2, kronecker_neg, Matrix.trace_neg]),
    integral_odd_fst_truncatedPosterior_zero Φ Ψ α β hm3
      (fun _ ↦ by simp [f3, neg_kronecker, Matrix.trace_neg])]
  simp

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
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    trace_kronecker]

private lemma frobenius_norm_sq_kronecker' {m n p q : Type*}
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

private lemma measurable_conj_frobenius_norm_sq {n α : Type*} [Fintype n] [MeasurableSpace α]
    (A : Matrix n n ℝ) {f : α → Matrix n n ℝ} (hf : ∀ i j, Measurable (fun a ↦ f a i j)) :
    Measurable (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖A * f a * A‖ ^ 2)) := by
  have heq : (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖A * f a * A‖ ^ 2)) =
      fun a ↦ ∑ i : n, ∑ j : n, (∑ k : n, ∑ l : n, A i k * f a k l * A l j) ^ 2 := by
    ext a; open scoped Matrix.Norms.Frobenius in
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [heq]; refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
    (measurable_const.mul (hf k l)).mul measurable_const).pow_const 2

private lemma frobenius_norm_sq_add_two_sum {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : open scoped Matrix.Norms.Frobenius in
    ‖A + B‖ ^ 2 + ‖-A + B‖ ^ 2 = 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [show -A + B = B - A from by abel, add_comm A B]
  have h := norm_add_sq_real B A
  have h2 := norm_sub_sq_real B A
  linarith

private lemma frobenius_norm_sq_add_two_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : open scoped Matrix.Norms.Frobenius in
    ‖A + B‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  have h := frobenius_norm_sq_add_two_sum A B
  linarith [sq_nonneg ‖-A + B‖]

private lemma integral_frobenius_norm_sq_conj_truncatedPosterior_le {K p q : Type*}
    [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα : ∀ j, opEffectiveRank (Φ j) ^ 2 ≤ α) (hβ : ∀ j, opEffectiveRank (Ψ j) ^ 2 ≤ β)
    {U : Matrix p p ℝ} {V : Matrix q q ℝ} (hU : open scoped Matrix.Norms.Frobenius in ‖U‖ = 1)
    (hV : open scoped Matrix.Norms.Frobenius in ‖V‖ = 1)
    (R : Matrix (p × q) (p × q) ℝ) (hR_eq : R = CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j)) :
    ∫ pq : Matrix p p ℝ × Matrix q q ℝ,
      (open scoped Matrix.Norms.Frobenius in ‖R * (pq.1 ⊗ₖ pq.2) * R‖ ^ 2)
      ∂(truncatedPosterior Φ Ψ α β U V) ≤
      13 * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 := by
  have := isProbabilityMeasure_truncatedPosterior hΦ hΨ hα_pos hβ_pos 0 0
  have := isProbabilityMeasure_truncatedPosterior hΦ hΨ hα_pos hβ_pos U V
  let ρ₀ := truncatedPosterior Φ Ψ α β 0 0
  let Sigma : Matrix (p × q) (p × q) ℝ := ∑ j : K, Φ j ⊗ₖ Ψ j
  have hSigma : Sigma.PosSemidef := posSemidef_sum_kronecker hΦ hΨ
  let T₁ : Matrix p p ℝ × Matrix q q ℝ → Matrix (p × q) (p × q) ℝ := fun pq ↦ R * (pq.1 ⊗ₖ pq.2) * R
  let T₂ : Matrix p p ℝ × Matrix q q ℝ → Matrix (p × q) (p × q) ℝ := fun pq ↦ R * (U ⊗ₖ pq.2) * R
  let T₃ : Matrix p p ℝ × Matrix q q ℝ → Matrix (p × q) (p × q) ℝ := fun pq ↦ R * (pq.1 ⊗ₖ V) * R
  let T₄ : Matrix (p × q) (p × q) ℝ := R * (U ⊗ₖ V) * R
  let S : ℝ := ∑ j : K, opNorm (Φ j) * opNorm (Ψ j)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _)
  have hopSigma : opNorm Sigma ≤ S := by
    dsimp only [opNorm, Sigma, S]
    open scoped Matrix.Norms.L2Operator in
    calc ‖∑ j : K, Φ j ⊗ₖ Ψ j‖ ≤ ∑ j : K, ‖Φ j ⊗ₖ Ψ j‖ :=
          norm_sum_le (Finset.univ : Finset K) fun j ↦ Φ j ⊗ₖ Ψ j
      _ = ∑ j : K, ‖Φ j‖ * ‖Ψ j‖ := Finset.sum_congr rfl fun j _ ↦ l2_opNorm_kronecker (Φ j) (Ψ j)
  open scoped Matrix.Norms.Frobenius in
  have hmT1 : Measurable (fun pq ↦ ‖T₁ pq‖ ^ 2) := measurable_conj_frobenius_norm_sq R fun a b ↦
    (Matrix.measurable_apply.comp measurable_fst).mul (Matrix.measurable_apply.comp measurable_snd)
  have hmT2 : Measurable (fun pq ↦ ‖T₂ pq‖ ^ 2) := measurable_conj_frobenius_norm_sq R fun a b ↦
    measurable_const.mul (Matrix.measurable_apply.comp measurable_snd)
  have hmT3 : Measurable (fun pq ↦ ‖T₃ pq‖ ^ 2) := measurable_conj_frobenius_norm_sq R fun a b ↦
    (Matrix.measurable_apply.comp measurable_fst).mul measurable_const
  have hm13 : Measurable (fun pq ↦ ‖T₁ pq + T₃ pq‖ ^ 2) := by
    have h13 : ∀ pq, T₁ pq + T₃ pq = R * (pq.1 ⊗ₖ pq.2 + pq.1 ⊗ₖ V) * R := fun pq ↦ by
      dsimp only [T₁, T₃]; simp only [Matrix.mul_add, Matrix.add_mul]
    simp_rw [h13]
    exact measurable_conj_frobenius_norm_sq R
      (f := fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ pq.1 ⊗ₖ pq.2 + pq.1 ⊗ₖ V) fun a b ↦
      ((Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)).add
        ((Matrix.measurable_apply.comp measurable_fst).mul measurable_const)
  have hm24 : Measurable (fun pq ↦ ‖T₂ pq + T₄‖ ^ 2) := by
    have h24 : ∀ pq, T₂ pq + T₄ = R * (U ⊗ₖ pq.2 + U ⊗ₖ V) * R := fun pq ↦ by
      dsimp only [T₂, T₄]; simp only [Matrix.mul_add, Matrix.add_mul]
    simp_rw [h24]
    exact measurable_conj_frobenius_norm_sq R
      (f := fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ U ⊗ₖ pq.2 + U ⊗ₖ V) fun a b ↦
      (measurable_const.mul (Matrix.measurable_apply.comp measurable_snd)).add measurable_const
  have hmAll : Measurable (fun pq ↦ ‖(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2) := by
    have hall : ∀ pq, (T₁ pq + T₃ pq) + (T₂ pq + T₄) =
        R * ((pq.1 ⊗ₖ pq.2 + pq.1 ⊗ₖ V) + (U ⊗ₖ pq.2 + U ⊗ₖ V)) * R := fun pq ↦ by
      dsimp only [T₁, T₂, T₃, T₄]; simp only [Matrix.mul_add, Matrix.add_mul]
    simp_rw [hall]
    exact measurable_conj_frobenius_norm_sq R
      (f := fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
        (pq.1 ⊗ₖ pq.2 + pq.1 ⊗ₖ V) + (U ⊗ₖ pq.2 + U ⊗ₖ V)) fun a b ↦
      (((Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)).add
        ((Matrix.measurable_apply.comp measurable_fst).mul measurable_const)).add
        ((measurable_const.mul (Matrix.measurable_apply.comp measurable_snd)).add measurable_const)
  have hmFst : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, pq.2)) :=
    (measurable_neg_mat.comp measurable_fst).prodMk measurable_snd
  have hmSnd : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1, -pq.2)) :=
    measurable_fst.prodMk (measurable_neg_mat.comp measurable_snd)
  have hae0 : ∀ᵐ pq ∂ρ₀, pq ∈ posteriorSupport Φ Ψ α β 0 0 := by
    rw [ae_iff]; dsimp only [ρ₀]
    rw [truncatedPosterior_def, ProbabilityTheory.cond, smul_apply]
    change ((shiftedPrior α β 0 0) (posteriorSupport Φ Ψ α β 0 0))⁻¹ •
      ((shiftedPrior α β 0 0).restrict (posteriorSupport Φ Ψ α β 0 0))
        (posteriorSupport Φ Ψ α β 0 0)ᶜ = 0
    rw [Measure.restrict_apply (measurableSet_posteriorSupport _ _ _ _ _ _).compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  have hT1_ae : ∀ᵐ pq ∂ρ₀, ‖T₁ pq‖ ^ 2 ≤ 4 * S ^ 2 := by
    filter_upwards [hae0] with pq hpq
    rw [mem_posteriorSupport_iff, sub_zero, sub_zero] at hpq
    dsimp only at hpq; rw [← hR_eq] at hpq
    have htr : Sigma.trace ≤ (Real.sqrt α * Real.sqrt β) * S := by
      rw [show Sigma.trace = ∑ j : K, (Φ j).trace * (Ψ j).trace by
        simp [Sigma, trace_sum, trace_kronecker]]
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : (Φ j).trace ≤ Real.sqrt α * opNorm (Φ j) := by
        by_cases hz : Φ j = 0
        · rw [hz, Matrix.trace_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _)
        · have hmul := opEffectiveRank_mul_l2_opNorm hz
          dsimp only [opNorm]
          rw [← hmul]
          exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (hα j)) (opNorm_nonneg (Φ j))
      have h2 : (Ψ j).trace ≤ Real.sqrt β * opNorm (Ψ j) := by
        by_cases hz : Ψ j = 0
        · rw [hz, Matrix.trace_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _)
        · have hmul := opEffectiveRank_mul_l2_opNorm hz
          dsimp only [opNorm]
          rw [← hmul]
          exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (hβ j)) (opNorm_nonneg (Ψ j))
      calc (Φ j).trace * (Ψ j).trace
          ≤ (Real.sqrt α * opNorm (Φ j)) * (Real.sqrt β * opNorm (Ψ j)) :=
            mul_le_mul h1 h2 (hΨ j).trace_nonneg (mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _))
        _ = Real.sqrt α * Real.sqrt β * (opNorm (Φ j) * opNorm (Ψ j)) := by ring
    have hsq : Sigma.trace ^ 2 ≤ (α * β) * S ^ 2 :=
      (pow_le_pow_left₀ hSigma.trace_nonneg htr 2).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt hα_pos.le, Real.sq_sqrt hβ_pos.le])
    have hb1 : 4 * Sigma.trace ^ 2 / (α * β) ≤ 4 * S ^ 2 := by
      calc 4 * Sigma.trace ^ 2 / (α * β) = (4 / (α * β)) * Sigma.trace ^ 2 := by ring
        _ ≤ (4 / (α * β)) * ((α * β) * S ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * S ^ 2 := by field_simp [hα_pos.ne', hβ_pos.ne']
    exact hpq.1.trans hb1
  have hT2_ae : ∀ᵐ pq ∂ρ₀, ‖T₂ pq‖ ^ 2 ≤ 4 * S ^ 2 := by
    filter_upwards [hae0] with pq hpq
    rw [mem_posteriorSupport_iff, sub_zero, sub_zero] at hpq
    have hleft : ‖T₂ pq‖ ^ 2 ≤ (4 / β) * (∑ j : K, opNorm (Φ j) * (Ψ j).trace) ^ 2 := by
      dsimp only [T₂]; rw [hR_eq]
      exact (frobenius_norm_sq_sqrt_kronecker_left_le hΦ hΨ hU pq.2).trans hpq.2.2
    have hsum_le : ∑ j : K, opNorm (Φ j) * (Ψ j).trace ≤ Real.sqrt β * S := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have h2 : (Ψ j).trace ≤ Real.sqrt β * opNorm (Ψ j) := by
        by_cases hz : Ψ j = 0
        · rw [hz, Matrix.trace_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _)
        · have hmul := opEffectiveRank_mul_l2_opNorm hz
          dsimp only [opNorm]
          rw [← hmul]
          exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (hβ j)) (opNorm_nonneg (Ψ j))
      calc opNorm (Φ j) * (Ψ j).trace ≤ opNorm (Φ j) * (Real.sqrt β * opNorm (Ψ j)) :=
            mul_le_mul_of_nonneg_left h2 (opNorm_nonneg _)
        _ = Real.sqrt β * (opNorm (Φ j) * opNorm (Ψ j)) := by ring
    have hsq : (∑ j : K, opNorm (Φ j) * (Ψ j).trace) ^ 2 ≤ β * S ^ 2 :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (opNorm_nonneg _) (hΨ j).trace_nonneg) hsum_le 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hβ_pos.le])
    have hb2 : (4 / β) * (∑ j : K, opNorm (Φ j) * (Ψ j).trace) ^ 2 ≤ 4 * S ^ 2 := by
      calc (4 / β) * (∑ j : K, opNorm (Φ j) * (Ψ j).trace) ^ 2
          ≤ (4 / β) * (β * S ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * S ^ 2 := by field_simp [hβ_pos.ne']
    exact hleft.trans hb2
  have hT3_ae : ∀ᵐ pq ∂ρ₀, ‖T₃ pq‖ ^ 2 ≤ 4 * S ^ 2 := by
    filter_upwards [hae0] with pq hpq
    rw [mem_posteriorSupport_iff, sub_zero, sub_zero] at hpq
    have hright : ‖T₃ pq‖ ^ 2 ≤ (4 / α) * (∑ j : K, opNorm (Ψ j) * (Φ j).trace) ^ 2 := by
      dsimp only [T₃]; rw [hR_eq]
      exact (frobenius_norm_sq_sqrt_kronecker_right_le hΦ hΨ pq.1 hV).trans hpq.2.1
    have hsum_le : ∑ j : K, opNorm (Ψ j) * (Φ j).trace ≤ Real.sqrt α * S := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : (Φ j).trace ≤ Real.sqrt α * opNorm (Φ j) := by
        by_cases hz : Φ j = 0
        · rw [hz, Matrix.trace_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _)
        · have hmul := opEffectiveRank_mul_l2_opNorm hz
          dsimp only [opNorm]
          rw [← hmul]
          exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (hα j)) (opNorm_nonneg (Φ j))
      calc opNorm (Ψ j) * (Φ j).trace ≤ opNorm (Ψ j) * (Real.sqrt α * opNorm (Φ j)) :=
            mul_le_mul_of_nonneg_left h1 (opNorm_nonneg _)
        _ = Real.sqrt α * (opNorm (Φ j) * opNorm (Ψ j)) := by ring
    have hsq : (∑ j : K, opNorm (Ψ j) * (Φ j).trace) ^ 2 ≤ α * S ^ 2 :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (opNorm_nonneg _) (hΦ j).trace_nonneg) hsum_le 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hα_pos.le])
    have hb3 : (4 / α) * (∑ j : K, opNorm (Ψ j) * (Φ j).trace) ^ 2 ≤ 4 * S ^ 2 := by
      calc (4 / α) * (∑ j : K, opNorm (Ψ j) * (Φ j).trace) ^ 2
          ≤ (4 / α) * (α * S ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * S ^ 2 := by field_simp [hα_pos.ne']
    exact hright.trans hb3
  have hT4 : ‖T₄‖ ^ 2 ≤ S ^ 2 := by
    calc ‖T₄‖ ^ 2 ≤ opNorm Sigma * ‖U ⊗ₖ V‖ ^ 2 * opNorm Sigma := by
          dsimp only [T₄]; rw [hR_eq]
          exact frobenius_norm_sqrt_mul_mul_sqrt_le hSigma hSigma (U ⊗ₖ V)
      _ = opNorm Sigma ^ 2 := by rw [frobenius_norm_sq_kronecker', hU, hV, one_pow, mul_one]; ring
      _ ≤ S ^ 2 := pow_le_pow_left₀ (opNorm_nonneg Sigma) hopSigma 2
  have hiT1 : Integrable (fun pq ↦ ‖T₁ pq‖ ^ 2) ρ₀ :=
    Integrable.of_bound hmT1.aestronglyMeasurable (4 * S ^ 2)
      (hT1_ae.mono fun pq hpq ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpq)
  have hiT2 : Integrable (fun pq ↦ ‖T₂ pq‖ ^ 2) ρ₀ :=
    Integrable.of_bound hmT2.aestronglyMeasurable (4 * S ^ 2)
      (hT2_ae.mono fun pq hpq ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpq)
  have hiT3 : Integrable (fun pq ↦ ‖T₃ pq‖ ^ 2) ρ₀ :=
    Integrable.of_bound hmT3.aestronglyMeasurable (4 * S ^ 2)
      (hT3_ae.mono fun pq hpq ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpq)
  have hi13 : Integrable (fun pq ↦ ‖T₁ pq + T₃ pq‖ ^ 2) ρ₀ :=
    Integrable.of_bound hm13.aestronglyMeasurable (16 * S ^ 2) (by
      filter_upwards [hT1_ae, hT3_ae] with pq h1 h3
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h2 := frobenius_norm_sq_add_two_le (T₁ pq) (T₃ pq)
      linarith only [h1, h3, h2])
  have hi24 : Integrable (fun pq ↦ ‖T₂ pq + T₄‖ ^ 2) ρ₀ :=
    Integrable.of_bound hm24.aestronglyMeasurable (10 * S ^ 2) (by
      filter_upwards [hT2_ae] with pq h2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := frobenius_norm_sq_add_two_le (T₂ pq) T₄
      linarith only [h2, hT4, h1])
  have hiAll : Integrable (fun pq ↦ ‖(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2) ρ₀ :=
    Integrable.of_bound hmAll.aestronglyMeasurable (52 * S ^ 2) (by
      filter_upwards [hT1_ae, hT2_ae, hT3_ae] with pq h1 h2 h3
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have ha := frobenius_norm_sq_add_two_le (T₁ pq + T₃ pq) (T₂ pq + T₄)
      have hb := frobenius_norm_sq_add_two_le (T₁ pq) (T₃ pq)
      have hc := frobenius_norm_sq_add_two_le (T₂ pq) T₄
      linarith only [h1, h2, h3, hT4, ha, hb, hc])
  have hshift_eq : ∫ pq : Matrix p p ℝ × Matrix q q ℝ, ‖R * (pq.1 ⊗ₖ pq.2) * R‖ ^ 2
      ∂(truncatedPosterior Φ Ψ α β U V) =
      ∫ pq : Matrix p p ℝ × Matrix q q ℝ, ‖(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2 ∂ρ₀ := by
    have hm_orig :
        Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ ‖R * (pq.1 ⊗ₖ pq.2) * R‖ ^ 2) :=
      measurable_conj_frobenius_norm_sq R fun a b ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          (Matrix.measurable_apply.comp measurable_snd)
    rw [truncatedPosterior_eq_map_add,
      integral_map (measurable_shiftPair U V).aemeasurable hm_orig.aestronglyMeasurable]
    congr 1 with ⟨P, Q⟩
    dsimp only [T₁, T₂, T₃, T₄]
    rw [add_kronecker, kronecker_add, kronecker_add]
    simp only [Matrix.mul_add, Matrix.add_mul]
  have hstep1 : ∫ pq, ‖(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2 ∂ρ₀ =
      (∫ pq, ‖T₁ pq + T₃ pq‖ ^ 2 ∂ρ₀) + ∫ pq, ‖T₂ pq + T₄‖ ^ 2 ∂ρ₀ := by
    have hiNeg13 : Integrable (fun pq ↦ ‖-(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2) ρ₀ := by
      have hrew : (fun pq ↦ ‖-(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2) =
          fun pq ↦ ‖(T₁ (-pq.1, pq.2) + T₃ (-pq.1, pq.2)) + (T₂ (-pq.1, pq.2) + T₄)‖ ^ 2 := by
        ext ⟨P, Q⟩; dsimp only [T₁, T₂, T₃, T₄]
        rw [neg_kronecker, neg_kronecker, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.neg_mul, neg_add]
      have hmap : ρ₀ = ρ₀.map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, pq.2)) := by
        dsimp only [ρ₀]; exact (truncatedPosterior_zero_map_neg_fst Φ Ψ α β).symm
      rw [hrew]; rw [hmap] at hiAll
      exact (integrable_map_measure hmAll.aestronglyMeasurable hmFst.aemeasurable).mp hiAll
    have hsum := integral_add hiAll hiNeg13
    have hcongr : ∫ pq, (‖(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2 +
        ‖-(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2) ∂ρ₀ =
        ∫ pq, 2 * (‖T₁ pq + T₃ pq‖ ^ 2 + ‖T₂ pq + T₄‖ ^ 2) ∂ρ₀ := by
      congr 1 with pq; exact frobenius_norm_sq_add_two_sum (T₁ pq + T₃ pq) (T₂ pq + T₄)
    rw [hcongr, integral_const_mul, integral_add hi13 hi24] at hsum
    have heq0 : ∫ pq, ‖-(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2 ∂ρ₀ =
        ∫ pq, ‖(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2 ∂ρ₀ := by
      have hrew : (fun pq ↦ ‖-(T₁ pq + T₃ pq) + (T₂ pq + T₄)‖ ^ 2) =
          fun pq ↦ ‖(T₁ (-pq.1, pq.2) + T₃ (-pq.1, pq.2)) + (T₂ (-pq.1, pq.2) + T₄)‖ ^ 2 := by
        ext ⟨P, Q⟩; dsimp only [T₁, T₂, T₃, T₄]
        rw [neg_kronecker, neg_kronecker, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.neg_mul, neg_add]
      have hmap : ρ₀ = ρ₀.map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (-pq.1, pq.2)) := by
        dsimp only [ρ₀]; exact (truncatedPosterior_zero_map_neg_fst Φ Ψ α β).symm
      rw [hrew]; conv_rhs => rw [hmap]
      exact (integral_map hmFst.aemeasurable hmAll.aestronglyMeasurable).symm
    linarith only [hsum, heq0]
  have hstep13 : ∫ pq, ‖T₁ pq + T₃ pq‖ ^ 2 ∂ρ₀ =
      (∫ pq, ‖T₁ pq‖ ^ 2 ∂ρ₀) + ∫ pq, ‖T₃ pq‖ ^ 2 ∂ρ₀ := by
    have hiNeg3 : Integrable (fun pq ↦ ‖-T₃ pq + T₁ pq‖ ^ 2) ρ₀ := by
      have hrew : (fun pq ↦ ‖-T₃ pq + T₁ pq‖ ^ 2) =
          fun pq ↦ ‖T₁ (pq.1, -pq.2) + T₃ (pq.1, -pq.2)‖ ^ 2 := by
        ext ⟨P, Q⟩; dsimp only [T₁, T₃]
        rw [kronecker_neg, Matrix.mul_neg, Matrix.neg_mul, ← norm_neg (-T₃ (P, Q) + T₁ (P, Q))]
        congr 2; dsimp only [T₁, T₃]; abel
      have hmap : ρ₀ = ρ₀.map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1, -pq.2)) := by
        dsimp only [ρ₀]; exact (truncatedPosterior_zero_map_neg_snd Φ Ψ α β).symm
      rw [hrew]; rw [hmap] at hi13
      exact (integrable_map_measure hm13.aestronglyMeasurable hmSnd.aemeasurable).mp hi13
    have hsum := integral_add hi13 hiNeg3
    have hcongr : ∫ pq, (‖T₁ pq + T₃ pq‖ ^ 2 + ‖-T₃ pq + T₁ pq‖ ^ 2) ∂ρ₀ =
        ∫ pq, 2 * (‖T₃ pq‖ ^ 2 + ‖T₁ pq‖ ^ 2) ∂ρ₀ := by
      congr 1 with pq; rw [add_comm (T₁ pq) (T₃ pq)]
      exact frobenius_norm_sq_add_two_sum (T₃ pq) (T₁ pq)
    rw [hcongr, integral_const_mul, integral_add hiT3 hiT1] at hsum
    have heq0 : ∫ pq, ‖-T₃ pq + T₁ pq‖ ^ 2 ∂ρ₀ = ∫ pq, ‖T₁ pq + T₃ pq‖ ^ 2 ∂ρ₀ := by
      have hrew : (fun pq ↦ ‖-T₃ pq + T₁ pq‖ ^ 2) =
          fun pq ↦ ‖T₁ (pq.1, -pq.2) + T₃ (pq.1, -pq.2)‖ ^ 2 := by
        ext ⟨P, Q⟩; dsimp only [T₁, T₃]
        rw [kronecker_neg, Matrix.mul_neg, Matrix.neg_mul, ← norm_neg (-T₃ (P, Q) + T₁ (P, Q))]
        congr 2; dsimp only [T₁, T₃]; abel
      have hmap : ρ₀ = ρ₀.map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1, -pq.2)) := by
        dsimp only [ρ₀]; exact (truncatedPosterior_zero_map_neg_snd Φ Ψ α β).symm
      rw [hrew]; conv_rhs => rw [hmap]
      exact (integral_map hmSnd.aemeasurable hm13.aestronglyMeasurable).symm
    linarith only [hsum, heq0]
  have hstep24 : ∫ pq, ‖T₂ pq + T₄‖ ^ 2 ∂ρ₀ = (∫ pq, ‖T₂ pq‖ ^ 2 ∂ρ₀) + ‖T₄‖ ^ 2 := by
    have hiNeg2 : Integrable (fun pq ↦ ‖-T₂ pq + T₄‖ ^ 2) ρ₀ := by
      have hrew : (fun pq ↦ ‖-T₂ pq + T₄‖ ^ 2) = fun pq ↦ ‖T₂ (pq.1, -pq.2) + T₄‖ ^ 2 := by
        ext ⟨P, Q⟩; dsimp only [T₂, T₄]; rw [kronecker_neg, Matrix.mul_neg, Matrix.neg_mul]
      have hmap : ρ₀ = ρ₀.map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1, -pq.2)) := by
        dsimp only [ρ₀]; exact (truncatedPosterior_zero_map_neg_snd Φ Ψ α β).symm
      rw [hrew]; rw [hmap] at hi24
      exact (integrable_map_measure hm24.aestronglyMeasurable hmSnd.aemeasurable).mp hi24
    have hsum := integral_add hi24 hiNeg2
    have hcongr : ∫ pq, (‖T₂ pq + T₄‖ ^ 2 + ‖-T₂ pq + T₄‖ ^ 2) ∂ρ₀ =
        ∫ pq, 2 * (‖T₂ pq‖ ^ 2 + ‖T₄‖ ^ 2) ∂ρ₀ := by
      congr 1 with pq; exact frobenius_norm_sq_add_two_sum (T₂ pq) T₄
    rw [hcongr, integral_const_mul, integral_add hiT2 (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hsum
    have heq0 : ∫ pq, ‖-T₂ pq + T₄‖ ^ 2 ∂ρ₀ = ∫ pq, ‖T₂ pq + T₄‖ ^ 2 ∂ρ₀ := by
      have hrew : (fun pq ↦ ‖-T₂ pq + T₄‖ ^ 2) = fun pq ↦ ‖T₂ (pq.1, -pq.2) + T₄‖ ^ 2 := by
        ext ⟨P, Q⟩; dsimp only [T₂, T₄]; rw [kronecker_neg, Matrix.mul_neg, Matrix.neg_mul]
      have hmap : ρ₀ = ρ₀.map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1, -pq.2)) := by
        dsimp only [ρ₀]; exact (truncatedPosterior_zero_map_neg_snd Φ Ψ α β).symm
      rw [hrew]; conv_rhs => rw [hmap]
      exact (integral_map hmSnd.aemeasurable hm24.aestronglyMeasurable).symm
    linarith only [hsum, heq0]
  have hbT1 : ∫ pq, ‖T₁ pq‖ ^ 2 ∂ρ₀ ≤ 4 * S ^ 2 :=
    (integral_mono_ae hiT1 (integrable_const _) hT1_ae).trans_eq (by simp)
  have hbT2 : ∫ pq, ‖T₂ pq‖ ^ 2 ∂ρ₀ ≤ 4 * S ^ 2 :=
    (integral_mono_ae hiT2 (integrable_const _) hT2_ae).trans_eq (by simp)
  have hbT3 : ∫ pq, ‖T₃ pq‖ ^ 2 ∂ρ₀ ≤ 4 * S ^ 2 :=
    (integral_mono_ae hiT3 (integrable_const _) hT3_ae).trans_eq (by simp)
  have hcomb : ∫ pq : Matrix p p ℝ × Matrix q q ℝ, ‖R * (pq.1 ⊗ₖ pq.2) * R‖ ^ 2
      ∂(truncatedPosterior Φ Ψ α β U V) ≤ 13 * S ^ 2 := by
    linarith only [hshift_eq, hstep1, hstep13, hstep24, hbT1, hbT2, hbT3, hT4]
  exact hcomb

/-- Marginal parity cancellation of cross-terms under `truncatedPosterior Φ Ψ α β U V`:
the posterior second moment obeys the exact constant-`13` bound
`∫ ‖Σ^{1/2}(P ⊗ Q)Σ^{1/2}‖_F^2 ∂ρ_{U,V} ≤ 13 (∑_j ‖Φ_j‖ ‖Ψ_j‖)^2`, even though pointwise on the
support `Υ(U, V)` the sharp constant is `52`. -/
theorem integral_frobenius_norm_sq_sqrt_kronecker_sqrt_truncatedPosterior_le {K p q : Type*}
    [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα : ∀ j, opEffectiveRank (Φ j) ^ 2 ≤ α) (hβ : ∀ j, opEffectiveRank (Ψ j) ^ 2 ≤ β)
    {U : Matrix p p ℝ} {V : Matrix q q ℝ} (hU : open scoped Matrix.Norms.Frobenius in ‖U‖ = 1)
    (hV : open scoped Matrix.Norms.Frobenius in ‖V‖ = 1) :
    ∫ pq : Matrix p p ℝ × Matrix q q ℝ,
      (open scoped Matrix.Norms.Frobenius in
        ‖CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j) * (pq.1 ⊗ₖ pq.2) *
          CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j)‖ ^ 2)
      ∂(truncatedPosterior Φ Ψ α β U V) ≤
      13 * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 :=
  integral_frobenius_norm_sq_conj_truncatedPosterior_le hΦ hΨ hα_pos hβ_pos hα hβ hU hV _ rfl

end PosteriorSymmetry

end Papers.arxiv_2402_10032
