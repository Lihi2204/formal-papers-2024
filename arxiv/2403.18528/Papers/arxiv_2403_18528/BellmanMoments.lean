module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18528.Filtering

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Assumption 3.1, Schur Bounds, Measurable Argmin Selection, and Weighted Moments

Formalizes Assumption 3.1 (`HasPosDefPostReturnCov`), quadratic Schur-complement optimality and
strict positivity bounds, Borel-measurable lexicographic $\arg\min$ selection on the attention
simplex $\Delta_{\mathrm{att}}(\Lambda)$, weighted Gaussian moments (`dpReturnSecondMoment`,
`dpReturnFirstMoment`, `dpWeightExpectation`), dominated-convergence continuity in
$(\Lambda, \bm{f}, \bm{\lambda}, \tilde{\bm{s}})$, and strict positive definiteness of the
Bellman block matrix (Section 3 of Cui, Gao, and Kong, `arXiv:2403.18528`).

## Main declarations

- `Papers.arxiv_2403_18528.HasPosDefPostReturnCov`: Assumption 3.1 requiring
  $\bm{\Sigma}_{\bm{b},t+}(\bm{\lambda}_t) \succ 0$ for all feasible
  $\bm{\lambda}_t \in \Delta_{\mathrm{att}}(\Lambda_0)$.
- `Papers.arxiv_2403_18528.schur_complement_pos`,
  `Papers.arxiv_2403_18528.min_quad_eq_schur`,
  `Papers.arxiv_2403_18528.min_quad_ge_schur`: quadratic completion of squares and strict
  positivity of the Schur complement.
- `Papers.arxiv_2403_18528.exists_measurable_argmin_attentionSimplex`: Borel-measurable
  lexicographic minimizer selector over $\Delta_{\mathrm{att}}(\Lambda)$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.dpReturnSecondMoment`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpReturnFirstMoment`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpWeightExpectation`: conditional posterior
  weighted moments together with integrability, continuity, and `posDef_dpBlockCost`.

## Source correspondence

- Section 3, Assumption 3.1 (`asmp:1`) and Theorem 3.1 (`thm:opt`, `eq:lambda`) proof steps on
  Schur complements, measurable attention minimizers, and positive definiteness of the Bellman
  block matrix: all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section AssumptionAndMatrixSchur

/-- Positive-definiteness hypothesis on the posterior return covariance matrix: for every feasible
attention allocation $\bm{\lambda}_t \in \Delta_{\mathrm{att}}(\Lambda_0)$,
$\bm{\Sigma}_{\bm{b},t+}(\bm{\lambda}_t)$ is positive definite. -/
class HasPosDefPostReturnCov {n k T : ℕ} (P : AttentionLQProblem n k T) : Prop where
  /-- Positive definiteness of `P.postReturnCov lam` on `attentionSimplex k P.lambda0`. -/
  posDef_postReturnCov : ∀ lam ∈ attentionSimplex k P.lambda0, (P.postReturnCov lam).PosDef

/-- Definitional characterization of `HasPosDefPostReturnCov`. -/
lemma hasPosDefPostReturnCov_iff {n k T : ℕ} (P : AttentionLQProblem n k T) :
    HasPosDefPostReturnCov P ↔
      ∀ lam ∈ attentionSimplex k P.lambda0, (P.postReturnCov lam).PosDef :=
  ⟨fun h ↦ h.posDef_postReturnCov, fun h ↦ ⟨h⟩⟩

/-- Positive definiteness of the prior return covariance matrix under `HasPosDefPostReturnCov P`. -/
lemma posDef_priorReturnCov_of_hasPosDefPostReturnCov {n k T : ℕ} (P : AttentionLQProblem n k T)
    [HasPosDefPostReturnCov P] : P.priorReturnCov.PosDef := by
  have h := HasPosDefPostReturnCov.posDef_postReturnCov (P := P) 0
    (zero_mem_attentionSimplex P.lambda0_nonneg)
  simpa only [AttentionLQProblem.postReturnCov_zero] using h

/-- Monotonicity of `attentionSimplex k Λ` in the resource capacity `Λ`. -/
lemma attentionSimplex_subset_of_le {k : ℕ} {Λ₁ Λ₂ : ℝ} (hΛ : Λ₁ ≤ Λ₂) :
    attentionSimplex k Λ₁ ⊆ attentionSimplex k Λ₂ := fun _ hlam ↦
  ⟨hlam.1, hlam.2.trans hΛ⟩

/-- Remaining attention budget along any attention policy never exceeds initial capacity `λ₀`. -/
lemma GaussianShockSpace.remBudget_le_lambda0 {n k T : ℕ} {P : AttentionLQProblem n k T}
    (S : GaussianShockSpace P) (π : AttentionPolicy k T) (ω : S.Ω) (t : ℕ) :
    S.remBudget π ω t ≤ P.lambda0 := by
  induction t with
  | zero => simp [S.remBudget_zero]
  | succ t ih =>
    by_cases ht : t < T
    · rw [S.remBudget_succ π ω ht]
      have hmem := π.mem_simplex ⟨t, ht⟩ (S.remBudget_nonneg π ω t) (S.factor ω t)
      have hsum : 0 ≤ ∑ j, π.alloc ⟨t, ht⟩ (S.remBudget π ω t) (S.factor ω t) j :=
        Finset.sum_nonneg fun j _ ↦ hmem.1 j
      linarith
    · rw [S.remBudget_succ_ge π ω ht]
      exact ih

private lemma gaussianReal_isOpenPosMeasure_zero_one :
    Measure.IsOpenPosMeasure (gaussianReal (0 : ℝ) 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine ⟨fun U hUo hUne ↦ ?_⟩
  rw [MeasureTheory.withDensity_apply' _ U]
  intro hzero
  have hpos : ∫⁻ x in U, gaussianPDF 0 1 x = 0 := hzero
  rw [setLIntegral_eq_zero_iff hUo.measurableSet (measurable_gaussianPDF 0 1)] at hpos
  have hae : ∀ᵐ x ∂(volume.restrict U), False :=
    (ae_restrict_iff' hUo.measurableSet).mpr hpos |>.mono fun x hx ↦
      (gaussianPDF_pos 0 one_ne_zero x).ne' hx
  have hU0 : volume U = 0 := by
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hae
  exact (hUo.measure_pos volume hUne).ne' hU0

/-- Every nonempty open set in `EuclideanSpace ℝ (Fin k)` has positive standard Gaussian measure. -/
lemma stdGaussian_isOpenPosMeasure (k : ℕ) :
    Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  let : Measure.IsOpenPosMeasure (gaussianReal (0 : ℝ) 1) :=
    gaussianReal_isOpenPosMeasure_zero_one
  let : Measure.IsOpenPosMeasure (Measure.pi fun _ : Fin k ↦ gaussianReal (0 : ℝ) 1) :=
    inferInstance
  rw [← map_pi_eq_stdGaussian]
  have hcont : Continuous (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := by fun_prop
  exact hcont.isOpenPosMeasure_map (WithLp.equiv 2 (Fin k → ℝ)).symm.surjective

/-- Positive definiteness of a block matrix `stageCostMatrix A p q` implies positivity of its Schur
complement `q - p ⬝ᵥ (A⁻¹ *ᵥ p)`. -/
lemma schur_complement_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    {q : ℝ} (hB : (stageCostMatrix A p q).PosDef) :
    0 < q - p ⬝ᵥ (A⁻¹ *ᵥ p) := by
  have hA : A.PosDef := by
    have hsub : (stageCostMatrix A p q).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
    rw [← hsub]
    exact hB.submatrix Sum.inl_injective
  have hinv := hA.inv
  have hA_det : A.det ≠ 0 := hA.det_pos.ne'
  let v : Fin n ⊕ Unit → ℝ := Sum.elim (-(A⁻¹ *ᵥ p)) (fun _ ↦ 1)
  have hv : v ≠ 0 := fun h ↦ by have := congrFun h (Sum.inr ()); simp [v] at this
  have hpos := hB.dotProduct_mulVec_pos hv
  have hval : star v ⬝ᵥ stageCostMatrix A p q *ᵥ v = q - p ⬝ᵥ (A⁻¹ *ᵥ p) := by
    simp only [star_trivial, v]; rw [dotProduct_stageCostMatrix_mulVec]
    have h1 : A *ᵥ -(A⁻¹ *ᵥ p) = -p := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
        (isUnit_iff_ne_zero.mpr hA_det), Matrix.one_mulVec]
    have h2 : (-(A⁻¹ *ᵥ p)) ⬝ᵥ -p = p ⬝ᵥ (A⁻¹ *ᵥ p) := by simp [dotProduct_neg, dotProduct_comm]
    have h3 : (-(A⁻¹ *ᵥ p)) ⬝ᵥ p = -(p ⬝ᵥ (A⁻¹ *ᵥ p)) := by rw [neg_dotProduct, dotProduct_comm]
    rw [h1, h2, h3]; ring
  simpa only [hval] using hpos

/-- Completing the square for a quadratic form with positive definite matrix `A`: the minimum over
`v` is attained at `uStar = (-x) • (A⁻¹ *ᵥ p)` with value `(q - p ⬝ᵥ (A⁻¹ *ᵥ p)) * x ^ 2`. -/
lemma min_quad_eq_schur {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    {q : ℝ} (hA : A.PosDef) (x : ℝ) :
    let uStar : Fin n → ℝ := (-x) • (A⁻¹ *ᵥ p)
    ∀ v : Fin n → ℝ,
      v ⬝ᵥ (A *ᵥ v) + 2 * (v ⬝ᵥ p) * x + q * x ^ 2 =
        (q - p ⬝ᵥ (A⁻¹ *ᵥ p)) * x ^ 2 + (v - uStar) ⬝ᵥ (A *ᵥ (v - uStar)) := by
  intro uStar v
  have hA_det : A.det ≠ 0 := hA.det_pos.ne'
  have hsymm : Aᵀ = A := hA.isHermitian
  have hAuStar : A *ᵥ uStar = (-x) • p := by
    simp only [uStar, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det), Matrix.one_mulVec]
  have hvA : uStar ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ uStar) := by
    calc uStar ⬝ᵥ (A *ᵥ v) = (uStar ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec uStar A v
      _ = (Aᵀ *ᵥ uStar) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose A uStar]
      _ = (A *ᵥ uStar) ⬝ᵥ v := by rw [hsymm]
      _ = v ⬝ᵥ (A *ᵥ uStar) := dotProduct_comm _ _
  have hvAu : (v - uStar) ⬝ᵥ (A *ᵥ (v - uStar)) =
      v ⬝ᵥ (A *ᵥ v) - 2 * (v ⬝ᵥ (A *ᵥ uStar)) + uStar ⬝ᵥ (A *ᵥ uStar) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hvA]; ring
  have huAu : uStar ⬝ᵥ (A *ᵥ uStar) = p ⬝ᵥ (A⁻¹ *ᵥ p) * x ^ 2 := by
    rw [hAuStar]; simp only [uStar, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (A⁻¹ *ᵥ p) p]; ring
  have hcross : v ⬝ᵥ (A *ᵥ uStar) = -(v ⬝ᵥ p) * x := by
    rw [hAuStar, dotProduct_smul, smul_eq_mul]; ring
  rw [hvAu, huAu, hcross]; ring

/-- Lower bound on a positive definite block quadratic form by its Schur complement. -/
lemma min_quad_ge_schur {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    {q : ℝ} (hA : A.PosDef) (x : ℝ) (v : Fin n → ℝ) :
    (q - p ⬝ᵥ (A⁻¹ *ᵥ p)) * x ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) + 2 * (v ⬝ᵥ p) * x + q * x ^ 2 := by
  rw [min_quad_eq_schur hA x v]
  linarith [show 0 ≤ (v - (-x) • (A⁻¹ *ᵥ p)) ⬝ᵥ (A *ᵥ (v - (-x) • (A⁻¹ *ᵥ p))) from by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _]

private lemma integrable_poly_of_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) (multivariateGaussian m S) := by
  have hmem := IsGaussian.memLp_id (multivariateGaussian m S) 2 (by simp)
  simpa using hmem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

private lemma l2_norm_ofLp_sq_le {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |z.ofLp i| ≤ ‖z‖ := by
  simpa using PiLp.norm_apply_le z i

end AssumptionAndMatrixSchur

section LexicographicArgmin

private lemma isClosed_argminSet_prefix {X : Type*} [TopologicalSpace X] {k : ℕ}
    {F : X → (Fin k → ℝ) → ℝ} (hF : Continuous (Function.uncurry F)) :
    IsClosed {p : X × (Fin k → ℝ) | p.2 ∈ unitAttentionSimplex k ∧
      ∀ mu ∈ unitAttentionSimplex k, F p.1 p.2 ≤ F p.1 mu} := by
  have hmem : IsClosed {p : X × (Fin k → ℝ) | p.2 ∈ unitAttentionSimplex k} :=
    (isClosed_attentionSimplex k 1).preimage continuous_snd
  have hmin : IsClosed {p : X × (Fin k → ℝ) |
      ∀ mu ∈ unitAttentionSimplex k, F p.1 p.2 ≤ F p.1 mu} := by
    rw [show {p : X × (Fin k → ℝ) | ∀ mu ∈ unitAttentionSimplex k, F p.1 p.2 ≤ F p.1 mu} =
        ⋂ mu ∈ unitAttentionSimplex k,
          {p : X × (Fin k → ℝ) | F p.1 p.2 ≤ F p.1 mu} by ext p; simp]
    refine isClosed_biInter fun mu _ ↦
      isClosed_le hF (hF.comp (continuous_fst.prodMk continuous_const))
  exact hmem.inter hmin

private lemma isClosed_proj_left_of_isCompact_right {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {S : Set (X × Y)}
    (hS : IsClosed S) (hSK : S ⊆ Set.univ ×ˢ K) :
    IsClosed {x : X | ∃ y : Y, (x, y) ∈ S} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hdisj : ({x} ×ˢ K) ⊆ Sᶜ := by
    rintro ⟨a, y⟩ ⟨rfl, _⟩ hmem
    exact hx ⟨y, hmem⟩
  obtain ⟨U, V, hUo, _, hxU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hS.isOpen_compl hdisj
  refine ⟨U, fun x' hx' ⟨y, hyS⟩ ↦ ?_, hUo, hxU rfl⟩
  have hyK : y ∈ K := (hSK hyS).2
  exact hUV ⟨hx', hKV hyK⟩ hyS

private noncomputable def lexOptCoord {X : Type*} {k : ℕ}
    (M : X → Set (Fin k → ℝ)) : (j : ℕ) → X → ℝ
  | 0, _ => 0
  | j + 1, x =>
    if hj : j < k then
      sInf {r : ℝ | ∃ mu ∈ M x, (∀ i : Fin k, i.1 < j → mu i = lexOptCoord M (i.1 + 1) x) ∧
        mu ⟨j, hj⟩ = r}
    else 0
termination_by j => j

private lemma lexOptCoord_eq_lt {X : Type*} {k : ℕ} (M : X → Set (Fin k → ℝ)) {j : ℕ}
    (hj : j < k) (x : X) :
    lexOptCoord M (j + 1) x =
      sInf {r : ℝ | ∃ mu ∈ M x, (∀ i : Fin k, i.1 < j → mu i = lexOptCoord M (i.1 + 1) x) ∧
        mu ⟨j, hj⟩ = r} := by
  rw [lexOptCoord]
  simp only [hj, ↓reduceDIte]

private lemma isClosed_prefix_eq {k : ℕ} (m : ℕ) (c : Fin k → ℝ) :
    IsClosed {mu : Fin k → ℝ | ∀ i : Fin k, i.1 < m → mu i = c i} := by
  rw [show {mu : Fin k → ℝ | ∀ i : Fin k, i.1 < m → mu i = c i} =
      ⋂ (i : Fin k), ⋂ (_ : i.1 < m), {mu : Fin k → ℝ | mu i = c i} by
    ext mu; simp]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply i) continuous_const

private lemma lexOptCoord_spec {X : Type*} {k : ℕ}
    {M : X → Set (Fin k → ℝ)} (hM_nonempty : ∀ x, (M x).Nonempty)
    (hM_sub : ∀ x, M x ⊆ unitAttentionSimplex k)
    (hM_closed : ∀ x, IsClosed (M x)) :
    ∀ m ≤ k, ∀ x, ∃ mu ∈ M x, ∀ i : Fin k, i.1 < m → mu i = lexOptCoord M (i.1 + 1) x := by
  intro m hm x
  induction m with
  | zero =>
    obtain ⟨mu, hmu⟩ := hM_nonempty x
    exact ⟨mu, hmu, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have hm' : m < k := hm
    obtain ⟨mu0, hmu0M, hmu0eq⟩ := ih (Nat.le_of_lt hm')
    let S : Set (Fin k → ℝ) :=
      {mu ∈ M x | ∀ i : Fin k, i.1 < m → mu i = lexOptCoord M (i.1 + 1) x}
    have hS_ne : S.Nonempty := ⟨mu0, hmu0M, hmu0eq⟩
    have hS_closed : IsClosed S :=
      (hM_closed x).inter (isClosed_prefix_eq m fun i ↦ lexOptCoord M (i.1 + 1) x)
    have hS_compact : IsCompact S :=
      (isCompact_unitAttentionSimplex k).of_isClosed_subset hS_closed
        (fun mu hmu ↦ hM_sub x hmu.1)
    let R : Set ℝ := (fun mu : Fin k → ℝ ↦ mu ⟨m, hm'⟩) '' S
    have hR_compact : IsCompact R := hS_compact.image (continuous_apply (⟨m, hm'⟩ : Fin k))
    have hR_ne : R.Nonempty := hS_ne.image _
    obtain ⟨r0, hr0, hr0min⟩ := hR_compact.exists_isMinOn hR_ne continuousOn_id
    rcases hr0 with ⟨mu1, hmu1S, rfl⟩
    have hsInf : sInf R = mu1 ⟨m, hm'⟩ := by
      have hmem := hR_compact.sInf_mem hR_ne
      exact le_antisymm (csInf_le hR_compact.bddBelow (Set.mem_image_of_mem _ hmu1S))
        (hr0min hmem)
    have hR_eq : R = {r : ℝ | ∃ mu ∈ M x,
        (∀ i : Fin k, i.1 < m → mu i = lexOptCoord M (i.1 + 1) x) ∧ mu ⟨m, hm'⟩ = r} := by
      ext r; simp [R, S, and_assoc]
    have hcoord : lexOptCoord M (m + 1) x = mu1 ⟨m, hm'⟩ := by
      rw [lexOptCoord_eq_lt M hm' x, ← hR_eq, hsInf]
    refine ⟨mu1, hmu1S.1, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
    · exact hmu1S.2 i hi_lt
    · have him : i = ⟨m, hm'⟩ := Fin.ext hi_eq
      subst him
      exact hcoord.symm

private lemma exists_mem_closed_fiber_eq_le_iff_approx {X : Type*} {k : ℕ}
    (M : X → Set (Fin k → ℝ)) (hM_sub : ∀ x, M x ⊆ unitAttentionSimplex k)
    (hM_closed : ∀ x, IsClosed (M x))
    (m : ℕ) (hm : m < k) (phi : (i : Fin k) → i.1 < m → X → ℝ) (c : ℝ) (x : X) :
    (∃ mu ∈ M x, (∀ (i : Fin k) (hi : i.1 < m), mu i = phi i hi x) ∧ mu ⟨m, hm⟩ ≤ c) ↔
      ∀ N : ℕ, ∃ q : {i : Fin k // i.1 < m} → ℚ,
        (∀ (i : Fin k) (hi : i.1 < m), |(q ⟨i, hi⟩ : ℝ) - phi i hi x| ≤ ((N : ℝ) + 1)⁻¹) ∧
        (∃ mu ∈ M x,
          (∀ (i : Fin k) (hi : i.1 < m), |mu i - (q ⟨i, hi⟩ : ℝ)| ≤ ((N : ℝ) + 1)⁻¹) ∧
            mu ⟨m, hm⟩ ≤ c) := by
  constructor
  · rintro ⟨mu, hmuM, hmu_eq, hmu_le⟩ N
    have hq_exists : ∀ idx : {i : Fin k // i.1 < m},
        ∃ q : ℚ, |(q : ℝ) - phi idx.1 idx.2 x| ≤ ((N : ℝ) + 1)⁻¹ := by
      intro idx
      have hpos : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      obtain ⟨q, hql, hqr⟩ := exists_rat_btwn
        (sub_lt_self (phi idx.1 idx.2 x) hpos)
      exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq_exists
    refine ⟨q, fun i hi ↦ hq ⟨i, hi⟩, mu, hmuM, fun i hi ↦ ?_, hmu_le⟩
    rw [hmu_eq i hi, abs_sub_comm]
    exact hq ⟨i, hi⟩
  · intro hN
    choose q hq_phi mu hmuM hmu_q hmu_le using hN
    have hcomp : IsCompact (M x) :=
      (isCompact_unitAttentionSimplex k).of_isClosed_subset (hM_closed x) (hM_sub x)
    obtain ⟨nu, hnuM, φ, hφ_strict, hφ_tend⟩ := hcomp.tendsto_subseq hmuM
    refine ⟨nu, hnuM, fun i hi ↦ ?_, ?_⟩
    · have hcoord_tend : Filter.Tendsto (fun r ↦ mu (φ r) i) Filter.atTop (nhds (nu i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hφ_tend
      have hbound : ∀ r, |mu (φ r) i - phi i hi x| ≤ 2 * (((φ r : ℝ) + 1)⁻¹) := fun r ↦ by
        calc |mu (φ r) i - phi i hi x|
            = |(mu (φ r) i - (q (φ r) ⟨i, hi⟩ : ℝ)) +
                ((q (φ r) ⟨i, hi⟩ : ℝ) - phi i hi x)| := by ring_nf
          _ ≤ |mu (φ r) i - (q (φ r) ⟨i, hi⟩ : ℝ)| +
                |(q (φ r) ⟨i, hi⟩ : ℝ) - phi i hi x| := abs_add_le _ _
          _ ≤ ((φ r : ℝ) + 1)⁻¹ + ((φ r : ℝ) + 1)⁻¹ :=
                add_le_add (hmu_q (φ r) i hi) (hq_phi (φ r) i hi)
          _ = 2 * (((φ r : ℝ) + 1)⁻¹) := by ring
      have hinv_tend : Filter.Tendsto (fun r ↦ 2 * (((φ r : ℝ) + 1)⁻¹)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have h2 := tendsto_inv_atTop_zero.comp (h1.comp hφ_strict.tendsto_atTop)
        simpa using h2.const_mul 2
      have hdiff_tend : Filter.Tendsto (fun r ↦ |mu (φ r) i - phi i hi x|) Filter.atTop
          (nhds |nu i - phi i hi x|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
          hcoord_tend
      have hle0 : |nu i - phi i hi x| ≤ 0 :=
        le_of_tendsto_of_tendsto hdiff_tend hinv_tend (Filter.Eventually.of_forall hbound)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
    · have hcoord_tend : Filter.Tendsto (fun r ↦ mu (φ r) ⟨m, hm⟩) Filter.atTop
          (nhds (nu ⟨m, hm⟩)) :=
        (continuous_apply (⟨m, hm⟩ : Fin k)).continuousAt.tendsto.comp hφ_tend
      exact le_of_tendsto hcoord_tend (Filter.Eventually.of_forall fun r ↦ hmu_le (φ r))

private lemma measurable_lexOptCoord_of_prev {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (M : X → Set (Fin k → ℝ)) (hM_nonempty : ∀ x, (M x).Nonempty)
    (hM_sub : ∀ x, M x ⊆ unitAttentionSimplex k)
    (hM_closed : IsClosed {p : X × (Fin k → ℝ) | p.2 ∈ M p.1})
    (m : ℕ) (hm : m < k)
    (hih : ∀ (i : Fin k), i.1 < m → Measurable (lexOptCoord M (i.1 + 1))) :
    Measurable (lexOptCoord M (m + 1)) := by
  have hM_closed_fib : ∀ x, IsClosed (M x) := fun x ↦
    hM_closed.preimage (continuous_const.prodMk continuous_id)
  refine measurable_of_Iic fun c ↦ ?_
  have hpre : lexOptCoord M (m + 1) ⁻¹' Set.Iic c =
      {x : X | ∃ mu ∈ M x, (∀ i : Fin k, i.1 < m → mu i = lexOptCoord M (i.1 + 1) x) ∧
        mu ⟨m, hm⟩ ≤ c} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    constructor
    · intro hle
      let S : Set (Fin k → ℝ) :=
        {mu ∈ M x | ∀ i : Fin k, i.1 < m → mu i = lexOptCoord M (i.1 + 1) x}
      obtain ⟨mu0, hmu0M, hmu0eq⟩ := lexOptCoord_spec hM_nonempty hM_sub hM_closed_fib m hm.le x
      have hS_ne : S.Nonempty := ⟨mu0, hmu0M, hmu0eq⟩
      have hS_closed : IsClosed S :=
        (hM_closed_fib x).inter (isClosed_prefix_eq m fun i ↦ lexOptCoord M (i.1 + 1) x)
      have hS_comp : IsCompact S :=
        (isCompact_unitAttentionSimplex k).of_isClosed_subset hS_closed
          (fun mu hmu ↦ hM_sub x hmu.1)
      let R : Set ℝ := (fun mu : Fin k → ℝ ↦ mu ⟨m, hm⟩) '' S
      have hR_comp : IsCompact R := hS_comp.image (continuous_apply (⟨m, hm⟩ : Fin k))
      have hR_ne : R.Nonempty := hS_ne.image _
      have hR_eq : R = {r : ℝ | ∃ mu ∈ M x,
          (∀ i : Fin k, i.1 < m → mu i = lexOptCoord M (i.1 + 1) x) ∧ mu ⟨m, hm⟩ = r} := by
        ext r; simp [R, S, and_assoc]
      have hmem := hR_comp.sInf_mem hR_ne
      rw [hR_eq] at hmem
      rcases hmem with ⟨mu, hmuM, hmu_eq, hmu_inf⟩
      refine ⟨mu, hmuM, hmu_eq, ?_⟩
      rw [hmu_inf, ← lexOptCoord_eq_lt M hm x]
      exact hle
    · rintro ⟨mu, hmuM, hmu_eq, hmu_le⟩
      rw [lexOptCoord_eq_lt M hm x]
      let S : Set (Fin k → ℝ) :=
        {nu ∈ M x | ∀ i : Fin k, i.1 < m → nu i = lexOptCoord M (i.1 + 1) x}
      have hS_closed : IsClosed S :=
        (hM_closed_fib x).inter (isClosed_prefix_eq m fun i ↦ lexOptCoord M (i.1 + 1) x)
      have hS_comp : IsCompact S :=
        (isCompact_unitAttentionSimplex k).of_isClosed_subset hS_closed
          (fun nu hnu ↦ hM_sub x hnu.1)
      have hbdd : BddBelow {r : ℝ | ∃ nu ∈ M x,
          (∀ i : Fin k, i.1 < m → nu i = lexOptCoord M (i.1 + 1) x) ∧ nu ⟨m, hm⟩ = r} := by
        have hR_eq : ((fun nu : Fin k → ℝ ↦ nu ⟨m, hm⟩) '' S) =
            {r : ℝ | ∃ nu ∈ M x,
              (∀ i : Fin k, i.1 < m → nu i = lexOptCoord M (i.1 + 1) x) ∧ nu ⟨m, hm⟩ = r} := by
          ext r; simp [S, and_assoc]
        rw [← hR_eq]
        exact (hS_comp.image (continuous_apply (⟨m, hm⟩ : Fin k))).bddBelow
      exact le_trans (csInf_le hbdd ⟨mu, hmuM, hmu_eq, rfl⟩) hmu_le
  rw [hpre]
  let phi : (i : Fin k) → i.1 < m → X → ℝ := fun i _ ↦ lexOptCoord M (i.1 + 1)
  have heq_set :
      {x : X | ∃ mu ∈ M x,
        (∀ i : Fin k, i.1 < m → mu i = lexOptCoord M (i.1 + 1) x) ∧ mu ⟨m, hm⟩ ≤ c} =
      ⋂ N : ℕ, ⋃ q : {i : Fin k // i.1 < m} → ℚ,
        ({x : X | ∀ (i : Fin k) (hi : i.1 < m), |(q ⟨i, hi⟩ : ℝ) - phi i hi x| ≤ ((N : ℝ) + 1)⁻¹} ∩
          {x : X | ∃ mu ∈ M x,
            (∀ (i : Fin k) (hi : i.1 < m), |mu i - (q ⟨i, hi⟩ : ℝ)| ≤ ((N : ℝ) + 1)⁻¹) ∧
              mu ⟨m, hm⟩ ≤ c}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    exact exists_mem_closed_fiber_eq_le_iff_approx M hM_sub hM_closed_fib m hm phi c x
  rw [heq_set]
  refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun q ↦ ?_
  have hm1 : MeasurableSet {x : X |
      ∀ (i : Fin k) (hi : i.1 < m), |(q ⟨i, hi⟩ : ℝ) - phi i hi x| ≤ ((N : ℝ) + 1)⁻¹} := by
    rw [show {x : X |
        ∀ (i : Fin k) (hi : i.1 < m), |(q ⟨i, hi⟩ : ℝ) - phi i hi x| ≤ ((N : ℝ) + 1)⁻¹} =
        ⋂ (i : Fin k), ⋂ (hi : i.1 < m),
          {x : X | |(q ⟨i, hi⟩ : ℝ) - phi i hi x| ≤ ((N : ℝ) + 1)⁻¹} by ext x; simp]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ ?_
    exact ((continuous_abs.comp (continuous_const.sub continuous_id)).measurable.comp
      (hih i hi)) measurableSet_Iic
  have hm2 : MeasurableSet {x : X | ∃ mu ∈ M x,
      (∀ (i : Fin k) (hi : i.1 < m), |mu i - (q ⟨i, hi⟩ : ℝ)| ≤ ((N : ℝ) + 1)⁻¹) ∧
        mu ⟨m, hm⟩ ≤ c} := by
    let S : Set (X × (Fin k → ℝ)) :=
      {p : X × (Fin k → ℝ) | p.2 ∈ M p.1 ∧
        (∀ (i : Fin k) (hi : i.1 < m), |p.2 i - (q ⟨i, hi⟩ : ℝ)| ≤ ((N : ℝ) + 1)⁻¹) ∧
        p.2 ⟨m, hm⟩ ≤ c}
    have hS_closed : IsClosed S := by
      have h2 : IsClosed {p : X × (Fin k → ℝ) |
          ∀ (i : Fin k) (hi : i.1 < m), |p.2 i - (q ⟨i, hi⟩ : ℝ)| ≤ ((N : ℝ) + 1)⁻¹} := by
        rw [show {p : X × (Fin k → ℝ) |
            ∀ (i : Fin k) (hi : i.1 < m), |p.2 i - (q ⟨i, hi⟩ : ℝ)| ≤ ((N : ℝ) + 1)⁻¹} =
            ⋂ (i : Fin k), ⋂ (hi : i.1 < m),
              {p : X × (Fin k → ℝ) | |p.2 i - (q ⟨i, hi⟩ : ℝ)| ≤ ((N : ℝ) + 1)⁻¹} by ext p; simp]
        refine isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ ?_
        exact isClosed_le (continuous_abs.comp (((continuous_apply i).comp continuous_snd).sub
          continuous_const)) continuous_const
      have h3 : IsClosed {p : X × (Fin k → ℝ) | p.2 ⟨m, hm⟩ ≤ c} :=
        isClosed_le ((continuous_apply (⟨m, hm⟩ : Fin k)).comp continuous_snd) continuous_const
      exact hM_closed.inter (h2.inter h3)
    have hSK : S ⊆ Set.univ ×ˢ unitAttentionSimplex k := fun p hp ↦ ⟨trivial, hM_sub p.1 hp.1⟩
    exact (isClosed_proj_left_of_isCompact_right (isCompact_unitAttentionSimplex k) hS_closed
      hSK).measurableSet
  exact hm1.inter hm2

/-- Borel-measurable lexicographic minimizer selection over the unit attention simplex for a
jointly continuous objective `F`. -/
lemma exists_measurable_argmin_unitAttentionSimplex {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    {F : X → (Fin k → ℝ) → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∃ g : X → Fin k → ℝ,
      Measurable g ∧
        ∀ x, g x ∈ unitAttentionSimplex k ∧
          ∀ mu ∈ unitAttentionSimplex k, F x (g x) ≤ F x mu := by
  let M : X → Set (Fin k → ℝ) := fun x ↦
    {mu ∈ unitAttentionSimplex k | ∀ nu ∈ unitAttentionSimplex k, F x mu ≤ F x nu}
  have hM_ne : ∀ x, (M x).Nonempty := fun x ↦ by
    obtain ⟨mu, hmu, hmin⟩ := (isCompact_unitAttentionSimplex k).exists_isMinOn
      (nonempty_unitAttentionSimplex k)
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨mu, hmu, fun nu hnu ↦ hmin hnu⟩
  have hM_sub : ∀ x, M x ⊆ unitAttentionSimplex k := fun x mu hmu ↦ hmu.1
  have hM_closed : IsClosed {p : X × (Fin k → ℝ) | p.2 ∈ M p.1} :=
    isClosed_argminSet_prefix hF
  have hM_closed_fib : ∀ x, IsClosed (M x) := fun x ↦
    hM_closed.preimage (continuous_const.prodMk continuous_id)
  have hmeas_all : ∀ m ≤ k, Measurable (lexOptCoord M m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        rw [show lexOptCoord M 0 = fun _ ↦ 0 from funext fun _ ↦ by rw [lexOptCoord]]
        exact measurable_const
      | succ m =>
        exact measurable_lexOptCoord_of_prev M hM_ne hM_sub hM_closed m hm
          fun i hi ↦ ih (i.1 + 1) (Nat.succ_lt_succ hi) (by omega)
  let g : X → Fin k → ℝ := fun x i ↦ lexOptCoord M (i.1 + 1) x
  refine ⟨g, measurable_pi_iff.mpr fun i ↦ hmeas_all (i.1 + 1) i.isLt, fun x ↦ ?_⟩
  obtain ⟨mu, hmu, heq⟩ := lexOptCoord_spec hM_ne hM_sub hM_closed_fib k le_rfl x
  have hge : g x = mu := funext fun i ↦ (heq i i.isLt).symm
  rw [hge]
  exact hmu

/-- Borel-measurable selector minimizing a jointly continuous objective `F Λ f lam` over
`attentionSimplex k Λ` for all `Λ ≥ 0`. -/
lemma exists_measurable_argmin_attentionSimplex {k : ℕ}
    {F : ℝ → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hF : Continuous (fun p : (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) ↦ F p.1.1 p.1.2 p.2)) :
    ∃ opt : ℝ → (Fin k → ℝ) → (Fin k → ℝ),
      Measurable (Function.uncurry opt) ∧
        (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, opt Λ f ∈ attentionSimplex k Λ) ∧
        (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, ∀ lam ∈ attentionSimplex k Λ,
          F Λ f (opt Λ f) ≤ F Λ f lam) := by
  let G : (ℝ × (Fin k → ℝ)) → (Fin k → ℝ) → ℝ := fun x mu ↦ F x.1 x.2 (x.1 • mu)
  have hG : Continuous (Function.uncurry G) := by
    let p1 : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) → ℝ := fun p ↦ p.1.1
    let p2 : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) → Fin k → ℝ := fun p ↦ p.1.2
    let p3 : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) → Fin k → ℝ := fun p ↦ p.2
    have hp1 : Continuous p1 := continuous_fst.comp continuous_fst
    have hp2 : Continuous p2 := continuous_snd.comp continuous_fst
    have hp3 : Continuous p3 := continuous_snd
    exact hF.comp ((hp1.prodMk hp2).prodMk (hp1.smul hp3))
  obtain ⟨g, hg_meas, hg_spec⟩ := exists_measurable_argmin_unitAttentionSimplex hG
  let opt : ℝ → (Fin k → ℝ) → (Fin k → ℝ) := fun Λ f ↦
    if 0 ≤ Λ then Λ • g (Λ, f) else 0
  refine ⟨opt, ?_, ?_, ?_⟩
  · refine Measurable.ite (measurableSet_le measurable_const measurable_fst) ?_ measurable_const
    exact measurable_fst.smul (hg_meas.comp (measurable_fst.prodMk measurable_snd))
  · intro Λ hΛ f
    simp only [opt, hΛ, ↓reduceIte]
    have hmem : g (Λ, f) ∈ unitAttentionSimplex k := (hg_spec (Λ, f)).1
    rw [← smul_image_unitAttentionSimplex hΛ]
    exact ⟨g (Λ, f), hmem, rfl⟩
  · intro Λ hΛ f lam hlam
    simp only [opt, hΛ, ↓reduceIte]
    rw [← smul_image_unitAttentionSimplex hΛ] at hlam
    rcases hlam with ⟨mu, hmu, rfl⟩
    exact (hg_spec (Λ, f)).2 mu hmu

end LexicographicArgmin

section WeightedGaussianMoments

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Weighted conditional return second-moment matrix
`M22 = E_{t+}[h(Λ', f') b bᵀ]`. -/
noncomputable def dpReturnSecondMoment (h : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ fVec : EuclideanSpace ℝ (Fin k),
      h ΛNext fVec.ofLp *
        (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)
      ∂(P.postFactorLaw lam f sNorm)

/-- Weighted conditional return first-moment vector
`m1 = E_{t+}[h(Λ', f') b]`. -/
noncomputable def dpReturnFirstMoment (h : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : Fin n → ℝ :=
  fun i ↦
    ∫ fVec : EuclideanSpace ℝ (Fin k),
      h ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i
      ∂(P.postFactorLaw lam f sNorm)

/-- Weighted conditional expectation `m0 = E_{t+}[h(Λ', f')]`. -/
noncomputable def dpWeightExpectation (h : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : ℝ :=
  ∫ fVec : EuclideanSpace ℝ (Fin k), h ΛNext fVec.ofLp ∂(P.postFactorLaw lam f sNorm)

/-- Definitional unfolding of `dpReturnSecondMoment`. -/
lemma dpReturnSecondMoment_def (h : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.dpReturnSecondMoment h lam f sNorm ΛNext =
      Matrix.of fun i j ↦
        ∫ fVec : EuclideanSpace ℝ (Fin k),
          h ΛNext fVec.ofLp *
            (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)
          ∂(P.postFactorLaw lam f sNorm) := rfl

/-- Definitional unfolding of `dpReturnFirstMoment`. -/
lemma dpReturnFirstMoment_def (h : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.dpReturnFirstMoment h lam f sNorm ΛNext =
      fun i ↦
        ∫ fVec : EuclideanSpace ℝ (Fin k),
          h ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i
          ∂(P.postFactorLaw lam f sNorm) := rfl

/-- Definitional unfolding of `dpWeightExpectation`. -/
lemma dpWeightExpectation_def (h : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.dpWeightExpectation h lam f sNorm ΛNext =
      ∫ fVec : EuclideanSpace ℝ (Fin k), h ΛNext fVec.ofLp
        ∂(P.postFactorLaw lam f sNorm) := rfl

private lemma continuous_mulVec_ofLp {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin r) ↦ M *ᵥ z.ofLp) :=
  (continuous_const.matrix_mulVec continuous_id).comp (by fun_prop)

private lemma integrable_coord_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i) (multivariateGaussian m S) := by
  simpa using (IsGaussian.memLp_dual (multivariateGaussian m S)
    (EuclideanSpace.proj i) 1 (by simp)).integrable le_rfl

private lemma integrable_coord_mul_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ z.ofLp i * z.ofLp j) (multivariateGaussian m S) :=
  (IsGaussian.memLp_dual (multivariateGaussian m S)
    (EuclideanSpace.proj i) 2 (by simp)).integrable_mul
    (IsGaussian.memLp_dual (multivariateGaussian m S) (EuclideanSpace.proj j) 2 (by simp))

/-- Integrability of weighted return moments up to second order under `postFactorLaw` when the
weight function `h Λ f` is bounded on `Λ ≥ 0`. -/
lemma dpMoment_integrable_of_bound {h : ℝ → (Fin k → ℝ) → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry h))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ h Λ f ∧ h Λ f ≤ C)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛ : 0 ≤ ΛNext) :
    (Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦ h ΛNext fVec.ofLp)
      (P.postFactorLaw lam f sNorm)) ∧
    (∀ i, Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
      h ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i) (P.postFactorLaw lam f sNorm)) ∧
    (∀ i j, Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
      h ΛNext fVec.ofLp *
        (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j))
      (P.postFactorLaw lam f sNorm)) := by
  let μ := P.postFactorLaw lam f sNorm
  have hh_meas : Continuous (fun fVec : EuclideanSpace ℝ (Fin k) ↦ h ΛNext fVec.ofLp) :=
    (hh_cont.comp (continuous_const.prodMk continuous_id)).comp (by fun_prop)
  have hint0 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦ h ΛNext fVec.ofLp) μ := by
    refine (integrable_const C).mono' hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hb := hh_bound ΛNext z.ofLp hΛ
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hpol_b (i j : Fin n) : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
      (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j) μ := by
    have hmul_c : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        P.c i * P.c j + P.c i * (P.D *ᵥ fVec.ofLp) j + P.c j * (P.D *ᵥ fVec.ofLp) i +
          ∑ l1 : Fin k, ∑ l2 : Fin k, P.D i l1 * P.D j l2 * (fVec.ofLp l1 * fVec.ofLp l2))
        μ := by
      have hDl (r : Fin n) : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          (P.D *ᵥ fVec.ofLp) r) μ := by
        simp only [Matrix.mulVec, dotProduct]
        exact integrable_finsetSum _ fun l _ ↦
          (integrable_coord_gaussian (WithLp.toLp 2 (P.postFactorMean f sNorm lam))
            (P.postFactorCov lam) l).const_mul (P.D r l)
      have hquad : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          ∑ l1 : Fin k, ∑ l2 : Fin k, P.D i l1 * P.D j l2 * (fVec.ofLp l1 * fVec.ofLp l2)) μ :=
        integrable_finsetSum _ fun l1 _ ↦ integrable_finsetSum _ fun l2 _ ↦
          (integrable_coord_mul_gaussian _ _ l1 l2).const_mul _
      exact (((integrable_const _).add ((hDl j).const_mul _)).add ((hDl i).const_mul _)).add hquad
    refine hmul_c.congr (Filter.Eventually.of_forall fun fVec ↦ ?_)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hsum_eq :
        (∑ x : Fin k, P.D i x * fVec.ofLp x) * (∑ x : Fin k, P.D j x * fVec.ofLp x) =
          ∑ l1 : Fin k, ∑ l2 : Fin k, P.D i l1 * P.D j l2 * (fVec.ofLp l1 * fVec.ofLp l2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l2 _ ↦ by ring
    linear_combination -hsum_eq
  have hnorm_b (i : Fin n) : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
      |(P.c + P.D *ᵥ fVec.ofLp) i|) μ := by
    have hb_int : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        (P.c + P.D *ᵥ fVec.ofLp) i) μ := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (integrable_const _).add
        (integrable_finsetSum _ fun l _ ↦
          (integrable_coord_gaussian (WithLp.toLp 2 (P.postFactorMean f sNorm lam))
            (P.postFactorCov lam) l).const_mul _)
    exact hb_int.abs
  refine ⟨hint0, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hmeas : Continuous (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        h ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i) :=
      hh_meas.mul ((continuous_apply i).comp (continuous_const.add
        (continuous_mulVec_ofLp P.D)))
    refine ((hnorm_b i).const_mul C).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hb := hh_bound ΛNext z.ofLp hΛ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
  · have hmeas : Continuous (fun fVec : EuclideanSpace ℝ (Fin k) ↦
        h ΛNext fVec.ofLp *
          (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)) :=
      hh_meas.mul (continuous_const.add (((continuous_apply i).comp (continuous_const.add
        (continuous_mulVec_ofLp P.D))).mul
        ((continuous_apply j).comp (continuous_const.add (continuous_mulVec_ofLp P.D)))))
    have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦
        C * (|P.sigmaEps i j| +
          ((P.c + P.D *ᵥ z.ofLp) i ^ 2 + (P.c + P.D *ᵥ z.ofLp) j ^ 2))) μ := by
      have hsq := ((integrable_const |P.sigmaEps i j|).add
        ((hpol_b i i).add (hpol_b j j))).const_mul C
      exact hsq.congr (Filter.Eventually.of_forall fun z ↦ by simp only [Pi.add_apply, pow_two])
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    have hb := hh_bound ΛNext z.ofLp hΛ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    refine mul_le_mul hb.2 ?_ (abs_nonneg _) hC
    calc |P.sigmaEps i j + (P.c + P.D *ᵥ z.ofLp) i * (P.c + P.D *ᵥ z.ofLp) j|
        ≤ |P.sigmaEps i j| + |(P.c + P.D *ᵥ z.ofLp) i * (P.c + P.D *ᵥ z.ofLp) j| :=
          abs_add_le _ _
      _ ≤ |P.sigmaEps i j| + ((P.c + P.D *ᵥ z.ofLp) i ^ 2 + (P.c + P.D *ᵥ z.ofLp) j ^ 2) := by
          gcongr
          rw [abs_mul]
          nlinarith [sq_abs ((P.c + P.D *ᵥ z.ofLp) i), sq_abs ((P.c + P.D *ᵥ z.ofLp) j),
            sq_nonneg (|(P.c + P.D *ᵥ z.ofLp) i| - |(P.c + P.D *ᵥ z.ofLp) j|)]

/-- Rewriting an integral against `P.postFactorLaw lam f sNorm` as an integral against the standard
Gaussian via the matrix square root of `P.postFactorCov lam`. -/
lemma postFactorLaw_integral_eq_stdGaussian {g : (Fin k → ℝ) → ℝ}
    (hg : Continuous g) (lam f sNorm : Fin k → ℝ) :
    (∫ fVec : EuclideanSpace ℝ (Fin k), g fVec.ofLp ∂(P.postFactorLaw lam f sNorm)) =
      ∫ z : EuclideanSpace ℝ (Fin k),
        g (P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  rw [P.postFactorLaw_def, multivariateGaussian,
    integral_map (f := fun fVec : EuclideanSpace ℝ (Fin k) ↦ g fVec.ofLp) (by fun_prop)
      (hg.comp (by fun_prop)).aestronglyMeasurable]
  simp

/-- Rewriting an integral against `P.signalLaw lam f` as an integral against the standard Gaussian
via the matrix square root of `P.signalInnovCov lam`. -/
lemma signalLaw_integral_eq_stdGaussian {g : (Fin k → ℝ) → ℝ}
    (hg : Continuous g) (lam f : Fin k → ℝ) :
    (∫ sVec : EuclideanSpace ℝ (Fin k), g sVec.ofLp ∂(P.signalLaw lam f)) =
      ∫ z : EuclideanSpace ℝ (Fin k),
        g (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
          CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  rw [P.signalLaw_def, multivariateGaussian,
    integral_map (f := fun sVec : EuclideanSpace ℝ (Fin k) ↦ g sVec.ofLp) (by fun_prop)
      (hg.comp (by fun_prop)).aestronglyMeasurable]
  simp

/-- Joint continuity of `(f, sNorm, lam) ↦ P.postFactorMean f sNorm lam`. -/
lemma continuous_postFactorMean :
    Continuous (fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.postFactorMean p.1.1 p.1.2 p.2) := by
  have hprior : Continuous (fun f : Fin k → ℝ ↦ P.priorFactorMean f) :=
    continuous_const.matrix_mulVec continuous_id
  have hH : Continuous (fun lam : Fin k → ℝ ↦ signalObsMat P.theta lam) :=
    continuous_signalObsMat P.theta
  have hK : Continuous (fun lam : Fin k → ℝ ↦ P.signalGain lam) :=
    P.continuous_signalGain
  simp_rw [postFactorMean_def]
  exact (hprior.comp (continuous_fst.comp continuous_fst)).add
    ((hK.comp continuous_snd).matrix_mulVec
      ((continuous_snd.comp continuous_fst).sub
        ((hH.comp continuous_snd).matrix_mulVec
          (hprior.comp (continuous_fst.comp continuous_fst)))))

private lemma norm_mulVec_ofLp_le {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (i : Fin m) :
    |(M *ᵥ z.ofLp) i| ≤ (∑ j : Fin r, |M i j|) * ‖z‖ := by
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j : Fin r, M i j * z.ofLp j|
      ≤ ∑ j : Fin r, |M i j * z.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin r, |M i j| * |z.ofLp j| := by simp [abs_mul]
    _ ≤ ∑ j : Fin r, |M i j| * ‖z‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (l2_norm_ofLp_sq_le z j) (abs_nonneg _)
    _ = (∑ j : Fin r, |M i j|) * ‖z‖ := (Finset.sum_mul _ _ _).symm

private lemma continuous_postFactorArg_q {n k T : ℕ} (P : AttentionLQProblem n k T) :
    Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
        EuclideanSpace ℝ (Fin k) ↦
      P.postFactorMean q.1.1.2 q.1.2.2 q.1.2.1 +
        CFC.sqrt (P.postFactorCov q.1.2.1) *ᵥ q.2.ofLp) := by
  have hmean : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
      EuclideanSpace ℝ (Fin k) ↦
      P.postFactorMean q.1.1.2 q.1.2.2 q.1.2.1) :=
    P.continuous_postFactorMean.comp
      (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  have hsqrt : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
      EuclideanSpace ℝ (Fin k) ↦
      CFC.sqrt (P.postFactorCov q.1.2.1) *ᵥ q.2.ofLp) :=
    (P.continuous_sqrt_postFactorCov.comp
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).matrix_mulVec
      (continuous_id.comp (by fun_prop))
  exact hmean.add hsqrt

private lemma continuous_dpWeight_q {n k T : ℕ} (P : AttentionLQProblem n k T)
    {h : ℝ → (Fin k → ℝ) → ℝ} (hh_cont : Continuous (Function.uncurry h)) :
    Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
        EuclideanSpace ℝ (Fin k) ↦
      h (max 0 q.1.1.1)
        (P.postFactorMean q.1.1.2 q.1.2.2 q.1.2.1 +
          CFC.sqrt (P.postFactorCov q.1.2.1) *ᵥ q.2.ofLp)) :=
  hh_cont.comp
    ((continuous_const.max (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
      P.continuous_postFactorArg_q)

/-- Joint continuity of the weighted expectation `dpWeightExpectation` in `(Λ, f, lam, sNorm)`. -/
lemma continuous_dpWeightExpectation {h : ℝ → (Fin k → ℝ) → ℝ}
    {C : ℝ} (_hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry h))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ h Λ f ∧ h Λ f ≤ C) :
    Continuous (fun p : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) ↦
      P.dpWeightExpectation h p.2.1 p.1.2 p.2.2 (max 0 p.1.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨Λ₀, f₀⟩, ⟨lam₀, s₀⟩⟩
  let F : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) →
      EuclideanSpace ℝ (Fin k) → ℝ := fun p z ↦
    h (max 0 p.1.1)
      (P.postFactorMean p.1.2 p.2.2 p.2.1 +
        CFC.sqrt (P.postFactorCov p.2.1) *ᵥ z.ofLp)
  have heq : (fun p : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) ↦
      P.dpWeightExpectation h p.2.1 p.1.2 p.2.2 (max 0 p.1.1)) =
      fun p ↦ ∫ z : EuclideanSpace ℝ (Fin k), F p z
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    funext p
    rw [dpWeightExpectation_def]
    exact P.postFactorLaw_integral_eq_stdGaussian
      (hh_cont.comp (continuous_const.prodMk continuous_id)) p.2.1 p.1.2 p.2.2
  rw [heq]
  have hcontF : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
      EuclideanSpace ℝ (Fin k) ↦ F q.1 q.2) := P.continuous_dpWeight_q hh_cont
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun p ↦
      (hcontF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ Filter.Eventually.of_forall fun z ↦ ?_)
    (integrable_const C)
    (Filter.Eventually.of_forall fun z ↦
      (hcontF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hb := hh_bound (max 0 p.1.1)
    (P.postFactorMean p.1.2 p.2.2 p.2.1 + CFC.sqrt (P.postFactorCov p.2.1) *ᵥ z.ofLp)
    (le_max_left 0 p.1.1)
  dsimp only [F]
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

/-- Coordinatewise joint continuity of the weighted return first moment `dpReturnFirstMoment` in
`(Λ, f, lam, sNorm)`. -/
lemma continuous_dpReturnFirstMoment {h : ℝ → (Fin k → ℝ) → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry h))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ h Λ f ∧ h Λ f ≤ C) (i : Fin n) :
    Continuous (fun p : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) ↦
      P.dpReturnFirstMoment h p.2.1 p.1.2 p.2.2 (max 0 p.1.1) i) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let arg : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) →
      EuclideanSpace ℝ (Fin k) → (Fin k → ℝ) := fun p z ↦
    P.postFactorMean p.1.2 p.2.2 p.2.1 + CFC.sqrt (P.postFactorCov p.2.1) *ᵥ z.ofLp
  let F : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) →
      EuclideanSpace ℝ (Fin k) → ℝ := fun p z ↦
    h (max 0 p.1.1) (arg p z) * (P.c + P.D *ᵥ arg p z) i
  have heq : (fun p : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) ↦
      P.dpReturnFirstMoment h p.2.1 p.1.2 p.2.2 (max 0 p.1.1) i) =
      fun p ↦ ∫ z : EuclideanSpace ℝ (Fin k), F p z
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    funext p
    rw [dpReturnFirstMoment_def]
    exact P.postFactorLaw_integral_eq_stdGaussian
      (g := fun v ↦ h (max 0 p.1.1) v * (P.c + P.D *ᵥ v) i)
      ((hh_cont.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_apply i).comp
          (continuous_const.add (continuous_const.matrix_mulVec continuous_id))))
      p.2.1 p.1.2 p.2.2
  rw [heq]
  have harg : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
      EuclideanSpace ℝ (Fin k) ↦ arg q.1 q.2) :=
    P.continuous_postFactorArg_q
  have hcontF : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
      EuclideanSpace ℝ (Fin k) ↦ F q.1 q.2) :=
    (P.continuous_dpWeight_q hh_cont).mul
      ((continuous_apply i).comp (continuous_const.add (continuous_const.matrix_mulVec harg)))
  let A_f : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) → ℝ := fun p ↦
    |(P.c + P.D *ᵥ P.postFactorMean p.1.2 p.2.2 p.2.1) i|
  let B_f : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) → ℝ := fun p ↦
    ∑ j : Fin k, |(P.D * CFC.sqrt (P.postFactorCov p.2.1)) i j|
  have hA_cont : Continuous A_f := by
    refine continuous_abs.comp ((continuous_apply i).comp (continuous_const.add ?_))
    exact continuous_const.matrix_mulVec (P.continuous_postFactorMean.comp
      (((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd)))
  have hB_cont : Continuous B_f := by
    dsimp only [B_f]
    refine continuous_finsetSum Finset.univ fun l _ ↦ continuous_abs.comp ?_
    exact (continuous_apply l).comp ((continuous_apply i).comp
      (continuous_const.matrix_mul (P.continuous_sqrt_postFactorCov.comp
        (continuous_fst.comp continuous_snd))))
  let M1 : ℝ := A_f p₀ + 1
  let M2 : ℝ := B_f p₀ + 1
  have hnhd1 : ∀ᶠ p in 𝓝 p₀, A_f p < M1 :=
    hA_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hnhd2 : ∀ᶠ p in 𝓝 p₀, B_f p < M2 :=
    hB_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hbound_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ C * (M1 + M2 * ‖z‖))
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    have hnorm : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖)
        (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
      have hmem := (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin k))) (1 : ℕ) (by simp))
      simpa only [pow_one, id_eq] using hmem.integrable_norm_pow (by norm_num : (1 : ℕ) ≠ 0)
    exact ((integrable_const M1).add (hnorm.const_mul M2)).const_mul C
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun p ↦
      (hcontF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hnhd1.and hnhd2).mono fun p ⟨hp1, hp2⟩ ↦ Filter.Eventually.of_forall fun z ↦ ?_)
    hbound_int
    (Filter.Eventually.of_forall fun z ↦
      (hcontF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hb := hh_bound (max 0 p.1.1) (arg p z) (le_max_left 0 p.1.1)
  have hdecomp : (P.c + P.D *ᵥ arg p z) i =
      (P.c + P.D *ᵥ P.postFactorMean p.1.2 p.2.2 p.2.1) i +
        ((P.D * CFC.sqrt (P.postFactorCov p.2.1)) *ᵥ z.ofLp) i := by
    simp [arg, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
  refine mul_le_mul hb.2 ?_ (abs_nonneg _) hC
  rw [hdecomp]
  calc |(P.c + P.D *ᵥ P.postFactorMean p.1.2 p.2.2 p.2.1) i +
          ((P.D * CFC.sqrt (P.postFactorCov p.2.1)) *ᵥ z.ofLp) i|
      ≤ A_f p + |((P.D * CFC.sqrt (P.postFactorCov p.2.1)) *ᵥ z.ofLp) i| := abs_add_le _ _
    _ ≤ A_f p + B_f p * ‖z‖ := add_le_add (le_refl _) (norm_mulVec_ofLp_le _ z i)
    _ ≤ M1 + M2 * ‖z‖ := add_le_add hp1.le (mul_le_mul_of_nonneg_right hp2.le (norm_nonneg z))

/-- Entrywise joint continuity of the weighted return second moment `dpReturnSecondMoment` in
`(Λ, f, lam, sNorm)`. -/
lemma continuous_dpReturnSecondMoment {h : ℝ → (Fin k → ℝ) → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry h))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ h Λ f ∧ h Λ f ≤ C) (i j : Fin n) :
    Continuous (fun p : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) ↦
      P.dpReturnSecondMoment h p.2.1 p.1.2 p.2.2 (max 0 p.1.1) i j) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let arg : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) →
      EuclideanSpace ℝ (Fin k) → (Fin k → ℝ) := fun p z ↦
    P.postFactorMean p.1.2 p.2.2 p.2.1 + CFC.sqrt (P.postFactorCov p.2.1) *ᵥ z.ofLp
  let F : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) →
      EuclideanSpace ℝ (Fin k) → ℝ := fun p z ↦
    h (max 0 p.1.1) (arg p z) *
      (P.sigmaEps i j + (P.c + P.D *ᵥ arg p z) i * (P.c + P.D *ᵥ arg p z) j)
  have heq : (fun p : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) ↦
      P.dpReturnSecondMoment h p.2.1 p.1.2 p.2.2 (max 0 p.1.1) i j) =
      fun p ↦ ∫ z : EuclideanSpace ℝ (Fin k), F p z
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    funext p
    rw [dpReturnSecondMoment_def]
    simp only [Matrix.of_apply]
    have hD : Continuous (fun v : Fin k → ℝ ↦ P.c + P.D *ᵥ v) :=
      continuous_const.add (continuous_const.matrix_mulVec continuous_id)
    exact P.postFactorLaw_integral_eq_stdGaussian
      (g := fun v ↦ h (max 0 p.1.1) v *
        (P.sigmaEps i j + (P.c + P.D *ᵥ v) i * (P.c + P.D *ᵥ v) j))
      ((hh_cont.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_const.add (((continuous_apply i).comp hD).mul ((continuous_apply j).comp hD))))
      p.2.1 p.1.2 p.2.2
  rw [heq]
  have harg : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
      EuclideanSpace ℝ (Fin k) ↦ arg q.1 q.2) :=
    P.continuous_postFactorArg_q
  have hcontF : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
      EuclideanSpace ℝ (Fin k) ↦ F q.1 q.2) := by
    have hb : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ))) ×
        EuclideanSpace ℝ (Fin k) ↦ P.c + P.D *ᵥ arg q.1 q.2) :=
      continuous_const.add (continuous_const.matrix_mulVec harg)
    exact (P.continuous_dpWeight_q hh_cont).mul
      (continuous_const.add (((continuous_apply i).comp hb).mul ((continuous_apply j).comp hb)))
  let A_f (r : Fin n) : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) → ℝ := fun p ↦
    |(P.c + P.D *ᵥ P.postFactorMean p.1.2 p.2.2 p.2.1) r|
  let B_f (r : Fin n) : (ℝ × (Fin k → ℝ)) × ((Fin k → ℝ) × (Fin k → ℝ)) → ℝ := fun p ↦
    ∑ l : Fin k, |(P.D * CFC.sqrt (P.postFactorCov p.2.1)) r l|
  have hA_cont (r : Fin n) : Continuous (A_f r) := by
    refine continuous_abs.comp ((continuous_apply r).comp (continuous_const.add ?_))
    exact continuous_const.matrix_mulVec (P.continuous_postFactorMean.comp
      (((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd)))
  have hB_cont (r : Fin n) : Continuous (B_f r) := by
    dsimp only [B_f]
    refine continuous_finsetSum Finset.univ fun l _ ↦ continuous_abs.comp ?_
    exact (continuous_apply l).comp ((continuous_apply r).comp
      (continuous_const.matrix_mul (P.continuous_sqrt_postFactorCov.comp
        (continuous_fst.comp continuous_snd))))
  let M1 : ℝ := max (A_f i p₀) (A_f j p₀) + 1
  let M2 : ℝ := max (B_f i p₀) (B_f j p₀) + 1
  have hnhd : ∀ᶠ p in 𝓝 p₀, A_f i p < M1 ∧ A_f j p < M1 ∧ B_f i p < M2 ∧ B_f j p < M2 :=
    ((hA_cont i).continuousAt.eventually
        (gt_mem_nhds (by dsimp [M1]; linarith [le_max_left (A_f i p₀) (A_f j p₀)]))).and
      (((hA_cont j).continuousAt.eventually
          (gt_mem_nhds (by dsimp [M1]; linarith [le_max_right (A_f i p₀) (A_f j p₀)]))).and
        (((hB_cont i).continuousAt.eventually
            (gt_mem_nhds (by dsimp [M2]; linarith [le_max_left (B_f i p₀) (B_f j p₀)]))).and
          ((hB_cont j).continuousAt.eventually
            (gt_mem_nhds (by dsimp [M2]; linarith [le_max_right (B_f i p₀) (B_f j p₀)])))))
  let c0 : ℝ := C * (|P.sigmaEps i j| + 2 * M1 ^ 2)
  let c2 : ℝ := C * (2 * M2 ^ 2)
  have hbound_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ c0 + c2 * ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    have hp := integrable_poly_of_gaussian (0 : EuclideanSpace ℝ (Fin k)) 1
    rw [multivariateGaussian_zero_one] at hp
    exact (integrable_const c0).add (hp.const_mul c2)
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun p ↦
      (hcontF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (hnhd.mono fun p ⟨hiA, hjA, hiB, hjB⟩ ↦ Filter.Eventually.of_forall fun z ↦ ?_)
    hbound_int
    (Filter.Eventually.of_forall fun z ↦
      (hcontF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hb := hh_bound (max 0 p.1.1) (arg p z) (le_max_left 0 p.1.1)
  have hbr (r : Fin n) (hAr : A_f r p < M1) (hBr : B_f r p < M2) :
      |(P.c + P.D *ᵥ arg p z) r| ≤ M1 + M2 * ‖z‖ := by
    have hdecomp : (P.c + P.D *ᵥ arg p z) r =
        (P.c + P.D *ᵥ P.postFactorMean p.1.2 p.2.2 p.2.1) r +
          ((P.D * CFC.sqrt (P.postFactorCov p.2.1)) *ᵥ z.ofLp) r := by
      simp [arg, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      ring
    rw [hdecomp]
    calc |(P.c + P.D *ᵥ P.postFactorMean p.1.2 p.2.2 p.2.1) r +
            ((P.D * CFC.sqrt (P.postFactorCov p.2.1)) *ᵥ z.ofLp) r|
        ≤ A_f r p + |((P.D * CFC.sqrt (P.postFactorCov p.2.1)) *ᵥ z.ofLp) r| := abs_add_le _ _
      _ ≤ A_f r p + B_f r p * ‖z‖ := add_le_add (le_refl _) (norm_mulVec_ofLp_le _ z r)
      _ ≤ M1 + M2 * ‖z‖ := add_le_add hAr.le (mul_le_mul_of_nonneg_right hBr.le (norm_nonneg z))
  have hi_le := hbr i hiA hiB
  have hj_le := hbr j hjA hjB
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
  have hnorm_b : |P.sigmaEps i j + (P.c + P.D *ᵥ arg p z) i * (P.c + P.D *ᵥ arg p z) j| ≤
      |P.sigmaEps i j| + 2 * M1 ^ 2 + 2 * M2 ^ 2 * ‖z‖ ^ 2 := by
    have hab : |P.sigmaEps i j + (P.c + P.D *ᵥ arg p z) i * (P.c + P.D *ᵥ arg p z) j| ≤
        |P.sigmaEps i j| + |(P.c + P.D *ᵥ arg p z) i| * |(P.c + P.D *ᵥ arg p z) j| := by
      simpa only [← abs_mul] using abs_add_le (P.sigmaEps i j)
        ((P.c + P.D *ᵥ arg p z) i * (P.c + P.D *ᵥ arg p z) j)
    have hprod : |(P.c + P.D *ᵥ arg p z) i| * |(P.c + P.D *ᵥ arg p z) j| ≤
        (M1 + M2 * ‖z‖) * (M1 + M2 * ‖z‖) :=
      mul_le_mul hi_le hj_le (abs_nonneg _) (by
        have : 0 ≤ A_f i p := abs_nonneg _
        have : 0 ≤ B_f i p := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith [norm_nonneg z, hiA, hiB])
    nlinarith [sq_nonneg (M1 - M2 * ‖z‖)]
  calc h (max 0 p.1.1) (arg p z) *
        |P.sigmaEps i j + (P.c + P.D *ᵥ arg p z) i * (P.c + P.D *ᵥ arg p z) j|
      ≤ C * (|P.sigmaEps i j| + 2 * M1 ^ 2 + 2 * M2 ^ 2 * ‖z‖ ^ 2) :=
        mul_le_mul hb.2 hnorm_b (abs_nonneg _) hC
    _ = c0 + c2 * ‖z‖ ^ 2 := by dsimp [c0, c2]; ring

/-- Joint continuity of signal-law expectations of bounded continuous functions in
`(Λ, f, lam)`. -/
lemma continuous_signalIntegral_of_bound
    {g : ℝ → (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hg_cont : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      g q.1.1.1 q.1.1.2 q.1.2 q.2))
    (hg_bound : ∀ Λ f lam sNorm, 0 ≤ Λ → 0 ≤ g Λ f lam sNorm ∧ g Λ f lam sNorm ≤ C) :
    Continuous (fun p : (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      ∫ sVec : EuclideanSpace ℝ (Fin k), g (max 0 p.1.1) p.1.2 p.2 sVec.ofLp
        ∂(P.signalLaw p.2 p.1.2)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let F : (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) → ℝ := fun p z ↦
    g (max 0 p.1.1) p.1.2 p.2
      (signalObsMat P.theta p.2 *ᵥ P.priorFactorMean p.1.2 +
        CFC.sqrt (P.signalInnovCov p.2) *ᵥ z.ofLp)
  have heq : (fun p : (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      ∫ sVec : EuclideanSpace ℝ (Fin k), g (max 0 p.1.1) p.1.2 p.2 sVec.ofLp
        ∂(P.signalLaw p.2 p.1.2)) =
      fun p ↦ ∫ z : EuclideanSpace ℝ (Fin k), F p z
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    funext p
    exact P.signalLaw_integral_eq_stdGaussian
      (g := fun sNorm ↦ g (max 0 p.1.1) p.1.2 p.2 sNorm)
      (hg_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_const |>.prodMk
        continuous_id)) p.2 p.1.2
  rw [heq]
  have hsqrt_cov : Continuous (fun lam : Fin k → ℝ ↦ CFC.sqrt (P.signalInnovCov lam)) :=
    P.continuous_sqrt_signalInnovCov
  have hcontF : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) ×
      EuclideanSpace ℝ (Fin k) ↦ F q.1 q.2) := by
    have hmax : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) ×
        EuclideanSpace ℝ (Fin k) ↦ max (0 : ℝ) q.1.1.1) :=
      continuous_const.max (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have hf : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) ×
        EuclideanSpace ℝ (Fin k) ↦ q.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hlam : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) ×
        EuclideanSpace ℝ (Fin k) ↦ q.1.2) :=
      continuous_snd.comp continuous_fst
    have hprior : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) ×
        EuclideanSpace ℝ (Fin k) ↦
        signalObsMat P.theta q.1.2 *ᵥ P.priorFactorMean q.1.1.2) :=
      (continuous_signalObsMat P.theta |>.comp hlam).matrix_mulVec
        ((continuous_const.matrix_mulVec continuous_id).comp hf)
    have hnoise : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) ×
        EuclideanSpace ℝ (Fin k) ↦
        CFC.sqrt (P.signalInnovCov q.1.2) *ᵥ q.2.ofLp) :=
      (hsqrt_cov.comp hlam).matrix_mulVec (continuous_id.comp (by fun_prop))
    exact hg_cont.comp (((hmax.prodMk hf).prodMk hlam).prodMk (hprior.add hnoise))
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun p ↦
      (hcontF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ Filter.Eventually.of_forall fun z ↦ ?_)
    (integrable_const C)
    (Filter.Eventually.of_forall fun z ↦
      (hcontF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hb := hg_bound (max 0 p.1.1) p.1.2 p.2
    (signalObsMat P.theta p.2 *ᵥ P.priorFactorMean p.1.2 +
      CFC.sqrt (P.signalInnovCov p.2) *ᵥ z.ofLp)
    (le_max_left 0 p.1.1)
  dsimp only [F]
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

/-- Strict positive definiteness of the Bellman block quadratic matrix under
`HasPosDefPostReturnCov P` whenever the continuation value coefficient `h ΛNext f` is strictly
positive and bounded. -/
lemma posDef_dpBlockCost [HasPosDefPostReturnCov P] (t : Fin T)
    {h : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry h))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ h Λ f ∧ h Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < h Λ f)
    {lam : Fin k → ℝ} (hlam : lam ∈ attentionSimplex k P.lambda0)
    (f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    (stageCostMatrix (P.A t + P.dpReturnSecondMoment h lam f sNorm ΛNext)
      (P.p t + P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)
      (P.q t + P.a t ^ 2 * P.dpWeightExpectation h lam f sNorm ΛNext)).PosDef := by
  have hint := dpMoment_integrable_of_bound P hC hh_cont hh_bound lam f sNorm hΛNext
  have hSymm_eps : P.sigmaEps.IsSymm := P.sigmaEps_posSemidef.isHermitian.isSymm
  have hSymm_M22 : (P.dpReturnSecondMoment h lam f sNorm ΛNext).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, dpReturnSecondMoment_def, Matrix.of_apply]
    congr 1; funext fVec
    rw [show P.sigmaEps j i = P.sigmaEps i j from hSymm_eps.apply i j]
    ring
  have hSymm_block :
      (stageCostMatrix (P.A t + P.dpReturnSecondMoment h lam f sNorm ΛNext)
        (P.p t + P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)
        (P.q t + P.a t ^ 2 * P.dpWeightExpectation h lam f sNorm ΛNext)).IsHermitian := by
    rw [stageCostMatrix_def, Matrix.isHermitian_fromBlocks_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (P.A_posSemidef t).isHermitian.add hSymm_M22
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm_block ?_
  rintro w hw
  let u : Fin n → ℝ := w ∘ Sum.inl
  let v : ℝ := w (Sum.inr ())
  have hw_eq : w = Sum.elim u (fun _ ↦ v) := by
    ext (i | _) <;> rfl
  rw [hw_eq, star_trivial, dotProduct_stageCostMatrix_mulVec]
  have hBnonneg : 0 ≤ P.stageCost t u v := P.stageCost_nonneg t u v
  have hquad_pos :
      0 < u ⬝ᵥ (P.dpReturnSecondMoment h lam f sNorm ΛNext *ᵥ u) +
        2 * (u ⬝ᵥ (P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)) * v +
        P.a t ^ 2 * P.dpWeightExpectation h lam f sNorm ΛNext * v ^ 2 := by
    let Φ : (Fin k → ℝ) → ℝ := fun fVec ↦
      h ΛNext fVec * ((u ⬝ᵥ (P.sigmaEps *ᵥ u)) +
        (u ⬝ᵥ (P.c + P.D *ᵥ fVec) + P.a t * v) ^ 2)
    have hΦ_cont : Continuous Φ := by
      have hh1 : Continuous (fun fVec ↦ h ΛNext fVec) :=
        hh_cont.comp (continuous_const.prodMk continuous_id)
      have hb1 : Continuous (fun fVec : Fin k → ℝ ↦ u ⬝ᵥ (P.c + P.D *ᵥ fVec)) :=
        continuous_const.dotProduct
          (continuous_const.add (continuous_const.matrix_mulVec continuous_id))
      exact hh1.mul (continuous_const.add ((hb1.add continuous_const).pow 2))
    have hquad_eps (w : Fin n → ℝ) : u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ w) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (P.sigmaEps i j + w i * w j) := by
      have h1 : u ⬝ᵥ (P.sigmaEps *ᵥ u) =
          ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * P.sigmaEps i j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (u ⬝ᵥ w) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (w i * w j) := by
        simp only [dotProduct, pow_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hΦ_int : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦ Φ fVec.ofLp)
        (P.postFactorLaw lam f sNorm) := by
      have ht1 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          h ΛNext fVec.ofLp * (u ⬝ᵥ (P.sigmaEps *ᵥ u))) (P.postFactorLaw lam f sNorm) :=
        hint.1.mul_const _
      have ht2 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          ∑ i : Fin n, ∑ j : Fin n,
            (u i * u j) * (h ΛNext fVec.ofLp *
              (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)))
          (P.postFactorLaw lam f sNorm) :=
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hint.2.2 i j).const_mul _
      have ht3 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          2 * P.a t * v * ∑ i : Fin n, u i * (h ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i))
          (P.postFactorLaw lam f sNorm) :=
        (integrable_finsetSum _ fun i _ ↦ (hint.2.1 i).const_mul _).const_mul _
      have ht4 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          (P.a t * v) ^ 2 * h ΛNext fVec.ofLp) (P.postFactorLaw lam f sNorm) :=
        hint.1.const_mul _
      have hsub : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp * P.sigmaEps i j))
          (P.postFactorLaw lam f sNorm) :=
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hint.1.mul_const (P.sigmaEps i j)).const_mul (u i * u j)
      have hcomb := (((ht2.add ht3).add ht4).sub hsub).add ht1
      refine hcomb.congr (Filter.Eventually.of_forall fun fVec ↦ ?_)
      have hsum1 :
          ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp *
            (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)) =
          h ΛNext fVec.ofLp * (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2) := by
        rw [hquad_eps (P.c + P.D *ᵥ fVec.ofLp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum2 :
          ∑ i : Fin n, u i * (h ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i) =
          h ΛNext fVec.ofLp * (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsum3 :
          ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp * P.sigmaEps i j) =
          h ΛNext fVec.ofLp * (u ⬝ᵥ (P.sigmaEps *ᵥ u)) := by
        have h1 : u ⬝ᵥ (P.sigmaEps *ᵥ u) =
            ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * P.sigmaEps i j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      change (∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp *
          (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j))) +
          2 * P.a t * v * ∑ i : Fin n, u i * (h ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i) +
          (P.a t * v) ^ 2 * h ΛNext fVec.ofLp -
          ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp * P.sigmaEps i j) +
          h ΛNext fVec.ofLp * (u ⬝ᵥ (P.sigmaEps *ᵥ u)) =
        Φ fVec.ofLp
      rw [hsum1, hsum2, hsum3]
      dsimp only [Φ]; ring
    have heq_int :
        u ⬝ᵥ (P.dpReturnSecondMoment h lam f sNorm ΛNext *ᵥ u) +
          2 * (u ⬝ᵥ (P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)) * v +
          P.a t ^ 2 * P.dpWeightExpectation h lam f sNorm ΛNext * v ^ 2 =
        ∫ fVec : EuclideanSpace ℝ (Fin k), Φ fVec.ofLp ∂(P.postFactorLaw lam f sNorm) := by
      let μ := P.postFactorLaw lam f sNorm
      have huM : u ⬝ᵥ (P.dpReturnSecondMoment h lam f sNorm ΛNext *ᵥ u) =
          ∫ fVec : EuclideanSpace ℝ (Fin k),
            h ΛNext fVec.ofLp *
              (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2) ∂μ := by
        have hstep1 : u ⬝ᵥ (P.dpReturnSecondMoment h lam f sNorm ΛNext *ᵥ u) =
            ∑ i : Fin n, ∑ j : Fin n,
              ∫ fVec : EuclideanSpace ℝ (Fin k), (u i * u j) * (h ΛNext fVec.ofLp *
                (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j))
              ∂μ := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dpReturnSecondMoment_def, Matrix.of_apply, integral_const_mul]; ring
        rw [hstep1]
        have hinner (i : Fin n) :
            (∑ j : Fin n,
              ∫ fVec : EuclideanSpace ℝ (Fin k), (u i * u j) * (h ΛNext fVec.ofLp *
                (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j))
              ∂μ) =
            ∫ fVec : EuclideanSpace ℝ (Fin k),
              ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp *
                (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j))
              ∂μ :=
          (integral_finsetSum _ fun j _ ↦ (hint.2.2 i j).const_mul (u i * u j)).symm
        simp_rw [hinner]
        rw [← integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ (hint.2.2 i j).const_mul (u i * u j)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ ?_)
        change ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp *
            (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)) =
          h ΛNext fVec.ofLp * (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2)
        rw [hquad_eps (P.c + P.D *ᵥ fVec.ofLp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have huP : 2 * (u ⬝ᵥ (P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)) * v =
          ∫ fVec : EuclideanSpace ℝ (Fin k),
            2 * P.a t * v * (h ΛNext fVec.ofLp * (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp))) ∂μ := by
        have h1 : 2 * (u ⬝ᵥ (P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)) * v =
            ∑ i : Fin n, ∫ fVec : EuclideanSpace ℝ (Fin k),
              (2 * P.a t * v * u i) * (h ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i) ∂μ := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dpReturnFirstMoment_def, integral_const_mul]; ring
        rw [h1, ← integral_finsetSum _ fun i _ ↦ (hint.2.1 i).const_mul _]
        refine integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ ?_)
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have huQ : P.a t ^ 2 * P.dpWeightExpectation h lam f sNorm ΛNext * v ^ 2 =
          ∫ fVec : EuclideanSpace ℝ (Fin k),
            (P.a t * v) ^ 2 * h ΛNext fVec.ofLp ∂μ := by
        rw [dpWeightExpectation_def, mul_right_comm, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ ?_)
        dsimp only; ring
      have hInt1 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          h ΛNext fVec.ofLp *
            (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2)) μ := by
        have hsumInt : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
            ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp *
              (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j))) μ :=
          integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ (hint.2.2 i j).const_mul (u i * u j)
        refine hsumInt.congr (Filter.Eventually.of_forall fun fVec ↦ ?_)
        change ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (h ΛNext fVec.ofLp *
            (P.sigmaEps i j + (P.c + P.D *ᵥ fVec.ofLp) i * (P.c + P.D *ᵥ fVec.ofLp) j)) =
          h ΛNext fVec.ofLp * (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2)
        rw [hquad_eps (P.c + P.D *ᵥ fVec.ofLp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hInt2 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          2 * P.a t * v * (h ΛNext fVec.ofLp * (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)))) μ :=
        (integrable_finsetSum _ fun i _ ↦ (hint.2.1 i).const_mul (2 * P.a t * v * u i)).congr
          (Filter.Eventually.of_forall fun fVec ↦ by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring)
      have hInt3 : Integrable (fun fVec : EuclideanSpace ℝ (Fin k) ↦
          (P.a t * v) ^ 2 * h ΛNext fVec.ofLp) μ := hint.1.const_mul _
      rw [huM, huP, huQ, ← integral_add hInt1 hInt2]
      have h12 :
          (∫ fVec : EuclideanSpace ℝ (Fin k),
              (h ΛNext fVec.ofLp *
                  (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2) +
                2 * P.a t * v * (h ΛNext fVec.ofLp * (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)))) ∂μ) +
            (∫ fVec : EuclideanSpace ℝ (Fin k), (P.a t * v) ^ 2 * h ΛNext fVec.ofLp ∂μ) =
            ∫ fVec : EuclideanSpace ℝ (Fin k),
              ((h ΛNext fVec.ofLp *
                  (u ⬝ᵥ (P.sigmaEps *ᵥ u) + (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)) ^ 2) +
                2 * P.a t * v * (h ΛNext fVec.ofLp * (u ⬝ᵥ (P.c + P.D *ᵥ fVec.ofLp)))) +
                (P.a t * v) ^ 2 * h ΛNext fVec.ofLp) ∂μ :=
        (integral_add (hInt1.add hInt2) hInt3).symm
      change _ + _ = _
      rw [h12]
      refine integral_congr_ae (Filter.Eventually.of_forall fun fVec ↦ ?_)
      simp only [Φ]; ring
    rw [heq_int]
    let Ψ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦
      Φ (P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ z.ofLp)
    have hEqStd :
        (∫ fVec : EuclideanSpace ℝ (Fin k), Φ fVec.ofLp ∂(P.postFactorLaw lam f sNorm)) =
          ∫ z : EuclideanSpace ℝ (Fin k), Ψ z ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) :=
      P.postFactorLaw_integral_eq_stdGaussian hΦ_cont lam f sNorm
    rw [hEqStd]
    have hΨ_cont : Continuous Ψ :=
      hΦ_cont.comp (continuous_const.add ((continuous_const.matrix_mulVec continuous_id).comp
        (by fun_prop)))
    have hΨ_int : Integrable Ψ (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
      have hmap : MeasurePreserving
          (fun z : EuclideanSpace ℝ (Fin k) ↦
            WithLp.toLp 2 (P.postFactorMean f sNorm lam) +
              Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (P.postFactorCov lam)) z)
          (stdGaussian (EuclideanSpace ℝ (Fin k))) (P.postFactorLaw lam f sNorm) :=
        ⟨by fun_prop, (P.postFactorLaw_def lam f sNorm).symm⟩
      have hcomp := (integrable_map_measure hΦ_int.1 (by fun_prop)).mp
        (by simpa only [hmap.map_eq] using hΦ_int)
      have hvec (z : EuclideanSpace ℝ (Fin k)) :
          (WithLp.toLp 2 (P.postFactorMean f sNorm lam) +
              Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (P.postFactorCov lam)) z).ofLp =
            P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ z.ofLp := by
        ext i; simp
      refine hcomp.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      change Φ (WithLp.toLp 2 (P.postFactorMean f sNorm lam) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (P.postFactorCov lam)) z).ofLp = Ψ z
      rw [hvec z]
    have hΨ_nonneg : ∀ z, 0 ≤ Ψ z := fun z ↦ by
      have hpos := (hh_pos ΛNext (P.postFactorMean f sNorm lam +
        CFC.sqrt (P.postFactorCov lam) *ᵥ z.ofLp) hΛNext).le
      have heps : 0 ≤ u ⬝ᵥ (P.sigmaEps *ᵥ u) := by
        simpa only [star_trivial] using P.sigmaEps_posSemidef.dotProduct_mulVec_nonneg u
      exact mul_nonneg hpos (add_nonneg heps (sq_nonneg _))
    let : Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
      stdGaussian_isOpenPosMeasure k
    have hne : ∃ z₀ : EuclideanSpace ℝ (Fin k), Ψ z₀ ≠ 0 := by
      by_cases hu0 : u = 0
      · have hv0 : v ≠ 0 := by
          intro hvv
          apply hw
          ext (i | _)
          · exact congrFun hu0 i
          · exact hvv
        let z₀ : EuclideanSpace ℝ (Fin k) := 0
        let f₀ := P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ z₀.ofLp
        have hΦ0 : 0 < Φ f₀ := by
          have h1 : 0 < h ΛNext f₀ := hh_pos ΛNext f₀ hΛNext
          have h2 : (u ⬝ᵥ (P.c + P.D *ᵥ f₀) + P.a t * v) ^ 2 = (P.a t * v) ^ 2 := by
            simp [hu0]
          have h3 : 0 < (P.a t * v) ^ 2 := sq_pos_iff.mpr (mul_ne_zero (P.a_pos t).ne' hv0)
          have h4 : 0 ≤ u ⬝ᵥ (P.sigmaEps *ᵥ u) := by simp [hu0]
          exact mul_pos h1 (by linarith)
        exact ⟨z₀, hΦ0.ne'⟩
      · have hpd : (P.postReturnCov lam).PosDef :=
          HasPosDefPostReturnCov.posDef_postReturnCov lam hlam
        have hpos_ret : 0 < u ⬝ᵥ (P.postReturnCov lam *ᵥ u) := by
          simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hu0
        let y : Fin k → ℝ := CFC.sqrt (P.postFactorCov lam) *ᵥ (P.Dᵀ *ᵥ u)
        have hsq : CFC.sqrt (P.postFactorCov lam) * CFC.sqrt (P.postFactorCov lam) =
            P.postFactorCov lam :=
          CFC.sqrt_mul_sqrt_self _ (P.posSemidef_postFactorCov lam).nonneg
        have hsymm_s : (CFC.sqrt (P.postFactorCov lam))ᵀ = CFC.sqrt (P.postFactorCov lam) :=
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.isSymm
        have hquad_vec (z : Fin k → ℝ) :
            u ⬝ᵥ (P.D *ᵥ (CFC.sqrt (P.postFactorCov lam) *ᵥ z)) = y ⬝ᵥ z := by
          calc u ⬝ᵥ (P.D *ᵥ (CFC.sqrt (P.postFactorCov lam) *ᵥ z))
              = (u ᵥ* P.D) ⬝ᵥ (CFC.sqrt (P.postFactorCov lam) *ᵥ z) := dotProduct_mulVec _ _ _
            _ = (P.Dᵀ *ᵥ u) ⬝ᵥ (CFC.sqrt (P.postFactorCov lam) *ᵥ z) := by
                rw [Matrix.mulVec_transpose]
            _ = ((P.Dᵀ *ᵥ u) ᵥ* CFC.sqrt (P.postFactorCov lam)) ⬝ᵥ z := dotProduct_mulVec _ _ _
            _ = ((CFC.sqrt (P.postFactorCov lam))ᵀ *ᵥ (P.Dᵀ *ᵥ u)) ⬝ᵥ z := by
                rw [← Matrix.mulVec_transpose]
            _ = y ⬝ᵥ z := by rw [hsymm_s]
        have hnorm : u ⬝ᵥ ((P.D * P.postFactorCov lam * P.Dᵀ) *ᵥ u) = y ⬝ᵥ y := by
          have h1 : (P.D * P.postFactorCov lam * P.Dᵀ) *ᵥ u =
              P.D *ᵥ (CFC.sqrt (P.postFactorCov lam) *ᵥ y) := by
            calc (P.D * P.postFactorCov lam * P.Dᵀ) *ᵥ u
                = (P.D * (CFC.sqrt (P.postFactorCov lam) * CFC.sqrt (P.postFactorCov lam)) *
                    P.Dᵀ) *ᵥ u := by rw [hsq]
              _ = P.D *ᵥ (CFC.sqrt (P.postFactorCov lam) *ᵥ
                    (CFC.sqrt (P.postFactorCov lam) *ᵥ (P.Dᵀ *ᵥ u))) := by
                  simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = P.D *ᵥ (CFC.sqrt (P.postFactorCov lam) *ᵥ y) := rfl
          rw [h1, hquad_vec y]
        have hdecomp : u ⬝ᵥ (P.postReturnCov lam *ᵥ u) = y ⬝ᵥ y + u ⬝ᵥ (P.sigmaEps *ᵥ u) := by
          rw [postReturnCov_def, Matrix.add_mulVec, dotProduct_add, hnorm]
        by_cases heps : 0 < u ⬝ᵥ (P.sigmaEps *ᵥ u)
        · let z₀ : EuclideanSpace ℝ (Fin k) := 0
          have hΦ0 : 0 < Φ (P.postFactorMean f sNorm lam +
              CFC.sqrt (P.postFactorCov lam) *ᵥ z₀.ofLp) :=
            mul_pos (hh_pos ΛNext _ hΛNext) (by linarith [sq_nonneg (u ⬝ᵥ (P.c + P.D *ᵥ
              (P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ z₀.ofLp)) +
              P.a t * v)])
          exact ⟨z₀, hΦ0.ne'⟩
        · have heps0 : u ⬝ᵥ (P.sigmaEps *ᵥ u) ≤ 0 := not_lt.mp heps
          have hy_pos : 0 < y ⬝ᵥ y := by linarith
          let z₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 y
          let f₀ := P.postFactorMean f sNorm lam
          let s_sign : ℝ := if 0 ≤ u ⬝ᵥ (P.c + P.D *ᵥ f₀) + P.a t * v then 1 else -1
          let z₁ : EuclideanSpace ℝ (Fin k) := s_sign • z₀
          have hinner : u ⬝ᵥ (P.D *ᵥ (CFC.sqrt (P.postFactorCov lam) *ᵥ z₁.ofLp)) =
              s_sign * (y ⬝ᵥ y) := by
            have h1 : z₁.ofLp = s_sign • z₀.ofLp := rfl
            rw [h1, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
              hquad_vec z₀.ofLp]
          have hlin_nz : u ⬝ᵥ (P.c + P.D *ᵥ
              (f₀ + CFC.sqrt (P.postFactorCov lam) *ᵥ z₁.ofLp)) + P.a t * v ≠ 0 := by
            have hrewrite :
                u ⬝ᵥ (P.c + P.D *ᵥ (f₀ + CFC.sqrt (P.postFactorCov lam) *ᵥ z₁.ofLp)) +
                    P.a t * v =
                  (u ⬝ᵥ (P.c + P.D *ᵥ f₀) + P.a t * v) + s_sign * (y ⬝ᵥ y) := by
              rw [Matrix.mulVec_add, dotProduct_add u P.c _,
                dotProduct_add u (P.D *ᵥ f₀) _, dotProduct_add u P.c (P.D *ᵥ f₀), ← hinner]
              ring
            rw [hrewrite]
            by_cases hbase : 0 ≤ u ⬝ᵥ (P.c + P.D *ᵥ f₀) + P.a t * v
            · simp only [s_sign, hbase, ↓reduceIte, one_mul]
              linarith
            · simp only [s_sign, hbase, ↓reduceIte, neg_mul, one_mul]
              linarith [not_le.mp hbase]
          have hΦ1 : 0 < Φ (f₀ + CFC.sqrt (P.postFactorCov lam) *ᵥ z₁.ofLp) := by
            have h1 : 0 < h ΛNext (f₀ + CFC.sqrt (P.postFactorCov lam) *ᵥ z₁.ofLp) :=
              hh_pos ΛNext _ hΛNext
            have h2 : 0 ≤ u ⬝ᵥ (P.sigmaEps *ᵥ u) := by
              simpa only [star_trivial] using P.sigmaEps_posSemidef.dotProduct_mulVec_nonneg u
            have h3 : 0 < (u ⬝ᵥ (P.c + P.D *ᵥ
                (f₀ + CFC.sqrt (P.postFactorCov lam) *ᵥ z₁.ofLp)) + P.a t * v) ^ 2 :=
              sq_pos_iff.mpr hlin_nz
            exact mul_pos h1 (by linarith)
          exact ⟨z₁, hΦ1.ne'⟩
    obtain ⟨z₀, hz₀⟩ := hne
    exact integral_pos_of_integrable_nonneg_ne_zero hΨ_cont hΨ_int hΨ_nonneg hz₀
  rw [P.stageCost_def t u v] at hBnonneg
  have hexpand :
      u ⬝ᵥ ((P.A t + P.dpReturnSecondMoment h lam f sNorm ΛNext) *ᵥ u) +
        2 * (u ⬝ᵥ (P.p t + P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)) * v +
        (P.q t + P.a t ^ 2 * P.dpWeightExpectation h lam f sNorm ΛNext) * v ^ 2 =
      (u ⬝ᵥ (P.A t *ᵥ u) + 2 * (u ⬝ᵥ P.p t) * v + P.q t * v ^ 2) +
        (u ⬝ᵥ (P.dpReturnSecondMoment h lam f sNorm ΛNext *ᵥ u) +
          2 * (u ⬝ᵥ (P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)) * v +
          P.a t ^ 2 * P.dpWeightExpectation h lam f sNorm ΛNext * v ^ 2) := by
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_add]
    ring
  rw [hexpand]
  linarith

end AttentionLQProblem

end WeightedGaussianMoments

end Papers.arxiv_2403_18528
