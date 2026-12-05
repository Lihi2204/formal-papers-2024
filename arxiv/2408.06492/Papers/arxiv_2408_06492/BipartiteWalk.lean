module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.HilbertSpaces

/-!
# Reversible Bipartite Markov Operators and Weighted Graph Random Walks

Operator-theoretic framework for reversible bipartite Markov chains $(d, d^*)$ and weighted-graph
random walk contractions from Section 2.1, Section 2.3, Section 2.5, and the Section 3.9 Appendix
of Nikita Lvov, *A Random Walk on the Category of Finite Abelian $p$-groups* (`arXiv:2408.06492v1`):

1. **Bipartite reversible Markov operators**: given vertex sets $V_0, V_1$ with positive weights
   $\mu_0, \mu_1$ and a nonnegative edge-weight kernel $\rho : V_0 \to V_1 \to \mathbb{R}$ whose
   marginals equal $\mu_0$ and $\mu_1$, constructs the continuous linear contractions
   `bipartiteFwdCLM` ($L^2(V_0, \mu_0)^* \to L^2(V_1, \mu_1)^*$) and `bipartiteBwdCLM`
   ($L^2(V_1, \mu_1)^* \to L^2(V_0, \mu_0)^*$), proves exact Hilbert-space adjointness, deduces
   self-adjointness of both compositions $B \circ F$ and $F \circ B$, and establishes $L^1$
   contraction and $L^2 \hookrightarrow L^1$ compatibility.
2. **Weighted graph random walk operator**: proves boundedness ($\|W\| \le 1$), self-adjointness,
   invariance of the stationary measure $\mu$, and $\|W\| = 1$ when $\sum_v \mu(v) = 1$, together
   with the bipartite disjoint-union graph realization on $V_0 \oplus V_1$.

## Main declarations

* **Bipartite contractions and adjointness**:
  `Papers.arxiv_2408_06492.bipartiteFwdCLM`,
  `Papers.arxiv_2408_06492.bipartiteBwdCLM`,
  `Papers.arxiv_2408_06492.inner_bipartiteFwdCLM_eq`,
  `Papers.arxiv_2408_06492.adjoint_bipartiteBwdCLM`,
  `Papers.arxiv_2408_06492.adjoint_bipartiteFwdCLM`,
  `Papers.arxiv_2408_06492.isSelfAdjoint_bipartiteBwd_comp_fwd`,
  `Papers.arxiv_2408_06492.isSelfAdjoint_bipartiteFwd_comp_bwd`,
  `Papers.arxiv_2408_06492.bipartiteFwdL1`,
  `Papers.arxiv_2408_06492.bipartiteBwdL1`,
  `Papers.arxiv_2408_06492.bipartiteFwdL1_comp_dualMeasureL2ToL1CLM`,
  `Papers.arxiv_2408_06492.bipartiteBwdL1_comp_dualMeasureL2ToL1CLM`.
* **Weighted graph random walk and bipartite sum chain**:
  `Papers.arxiv_2408_06492.weightedGraphWalkCLM`,
  `Papers.arxiv_2408_06492.opNorm_weightedGraphWalkCLM_le_one`,
  `Papers.arxiv_2408_06492.isSelfAdjoint_weightedGraphWalkCLM`,
  `Papers.arxiv_2408_06492.stationaryMeasure`,
  `Papers.arxiv_2408_06492.weightedGraphWalkCLM_stationaryMeasure`,
  `Papers.arxiv_2408_06492.opNorm_weightedGraphWalkCLM_eq_one`,
  `Papers.arxiv_2408_06492.bipartiteSumTransProb`,
  `Papers.arxiv_2408_06492.bipartiteSumReversible_iff`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* `\label{eqn:markov}`, Section 2.3.2 Reformulation, and Section 2.5 —
  `bipartiteFwdCLM`, `bipartiteBwdCLM`, `adjoint_bipartiteBwdCLM`,
  `isSelfAdjoint_bipartiteBwd_comp_fwd`, `isSelfAdjoint_bipartiteFwd_comp_bwd`,
  `bipartiteSumTransProb`, `bipartiteSumReversible_iff`.
* `\label{thm:boundedoperator}` and `\label{lem:weightedgraphaverage}` —
  `weightedGraphWalkCLM`, `opNorm_weightedGraphWalkCLM_le_one`,
  `isSelfAdjoint_weightedGraphWalkCLM`, `stationaryMeasure`, `opNorm_weightedGraphWalkCLM_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Set
open scoped InnerProduct InnerProductSpace Topology ENNReal

/-! ### 1. Reversible Bipartite Markov Contractions -/

section Bipartite

private lemma summable_prod_sq_bipartite {V₀ V₁ : Type*} (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (ν₀ : DualMeasureL2 μ₀ hμ₀) :
    Summable (fun p : V₀ × V₁ ↦ (ν₀ p.1) ^ 2 * (ρ p.1 p.2 / (μ₀ p.1) ^ 2)) ∧
      (∑' p : V₀ × V₁, (ν₀ p.1) ^ 2 * (ρ p.1 p.2 / (μ₀ p.1) ^ 2)) = ‖ν₀‖ ^ 2 := by
  have hnn : 0 ≤ fun p : V₀ × V₁ ↦ (ν₀ p.1) ^ 2 * (ρ p.1 p.2 / (μ₀ p.1) ^ 2) := fun p ↦
    mul_nonneg (sq_nonneg _) (div_nonneg (hρ_nn p.1 p.2) (sq_nonneg _))
  have hrow : ∀ v : V₀,
      HasSum (fun w : V₁ ↦ (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2)) ((ν₀ v) ^ 2 / μ₀ v) := fun v ↦ by
    have hmul := (hρ₀ v).mul_left ((ν₀ v / μ₀ v) ^ 2)
    have hval : (ν₀ v / μ₀ v) ^ 2 * μ₀ v = (ν₀ v) ^ 2 / μ₀ v := by
      have hne : μ₀ v ≠ 0 := (hμ₀ v).ne'
      field_simp [hne]
    rw [hval] at hmul
    have hfn : (fun w : V₁ ↦ (ν₀ v / μ₀ v) ^ 2 * ρ v w) =
        fun w ↦ (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) := funext fun _ ↦ by ring
    rwa [hfn] at hmul
  have hprod : Summable (fun p : V₀ × V₁ ↦ (ν₀ p.1) ^ 2 * (ρ p.1 p.2 / (μ₀ p.1) ^ 2)) :=
    (summable_prod_of_nonneg hnn).mpr ⟨fun v ↦ (hrow v).summable,
      (dualMeasureL2_summable_sq_div ν₀).congr fun v ↦ ((hrow v).tsum_eq).symm⟩
  refine ⟨hprod, ?_⟩
  rw [hprod.tsum_prod' fun v ↦ (hrow v).summable, dualMeasureL2_norm_sq_eq_tsum]
  exact tsum_congr fun v ↦ (hrow v).tsum_eq

/-- For every $\nu_0 \in L^2(V_0, \mu_0)^*$ and $w \in V_1$, the forward bipartite transition
series $\sum_{v \in V_0} \nu_0(v) \rho(v, w) / \mu_0(v)$ is summable. -/
theorem summable_bipartiteFwd {V₀ V₁ : Type*} (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v)
    (μ₁ : V₁ → ℝ) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (ν₀ : DualMeasureL2 μ₀ hμ₀) (w : V₁) :
    Summable (fun v : V₀ ↦ ν₀ v * (ρ v w / μ₀ v)) := by
  have hprod := (summable_prod_sq_bipartite μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀).1
  have hswap : Summable (fun p : V₁ × V₀ ↦ (ν₀ p.2) ^ 2 * (ρ p.2 p.1 / (μ₀ p.2) ^ 2)) :=
    ((Equiv.prodComm V₁ V₀).summable_iff).mpr hprod
  have hnn : 0 ≤ fun p : V₁ × V₀ ↦ (ν₀ p.2) ^ 2 * (ρ p.2 p.1 / (μ₀ p.2) ^ 2) := fun p ↦
    mul_nonneg (sq_nonneg _) (div_nonneg (hρ_nn p.2 p.1) (sq_nonneg _))
  have hcol_sq := ((summable_prod_of_nonneg hnn).mp hswap).1 w
  refine Summable.of_norm_bounded (((hcol_sq.add (hρ₁ w).summable).div_const 2)) fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hρ_nn v w) (hμ₀ v).le)]
  have hsq : 0 ≤ (|ν₀ v| / μ₀ v - 1) ^ 2 * ρ v w := mul_nonneg (sq_nonneg _) (hρ_nn v w)
  have hexp : (|ν₀ v| / μ₀ v - 1) ^ 2 * ρ v w =
      (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) - 2 * (|ν₀ v| * (ρ v w / μ₀ v)) + ρ v w := by
    calc
      (|ν₀ v| / μ₀ v - 1) ^ 2 * ρ v w =
          (|ν₀ v| ^ 2 / (μ₀ v) ^ 2 - 2 * (|ν₀ v| / μ₀ v) + 1) * ρ v w := by ring
      _ = ((ν₀ v) ^ 2 / (μ₀ v) ^ 2 - 2 * (|ν₀ v| / μ₀ v) + 1) * ρ v w := by rw [sq_abs]
      _ = (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) - 2 * (|ν₀ v| * (ρ v w / μ₀ v)) + ρ v w := by ring
  linarith

/-- Dual-$L^2$ summability and Cauchy--Schwarz norm bound for the forward bipartite operator. -/
theorem summable_bipartiteFwd_sq_div_le {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (ν₀ : DualMeasureL2 μ₀ hμ₀) :
    Summable (fun w : V₁ ↦ (∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)) ^ 2 / μ₁ w) ∧
      (∑' w : V₁, (∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)) ^ 2 / μ₁ w) ≤ ‖ν₀‖ ^ 2 := by
  obtain ⟨hprod, hprod_eq⟩ := summable_prod_sq_bipartite μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀
  have hswap : Summable (fun p : V₁ × V₀ ↦ (ν₀ p.2) ^ 2 * (ρ p.2 p.1 / (μ₀ p.2) ^ 2)) :=
    ((Equiv.prodComm V₁ V₀).summable_iff).mpr hprod
  have hnn : 0 ≤ fun p : V₁ × V₀ ↦ (ν₀ p.2) ^ 2 * (ρ p.2 p.1 / (μ₀ p.2) ^ 2) := fun p ↦
    mul_nonneg (sq_nonneg _) (div_nonneg (hρ_nn p.2 p.1) (sq_nonneg _))
  obtain ⟨hcol_sq, hsum_col_sq⟩ := (summable_prod_of_nonneg hnn).mp hswap
  have hpw : ∀ w : V₁,
      (∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)) ^ 2 / μ₁ w ≤
        ∑' v : V₀, (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) := fun w ↦ by
    rw [div_le_iff₀ (hμ₁ w)]
    have hfin : ∀ s : Finset V₀,
        (∑ v ∈ s, ν₀ v * (ρ v w / μ₀ v)) ^ 2 ≤
          (∑' v : V₀, (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2)) * μ₁ w := fun s ↦ by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun v ↦ (ν₀ v / μ₀ v) * Real.sqrt (ρ v w)) (fun v ↦ Real.sqrt (ρ v w))
      have hlhs : ∑ v ∈ s, (ν₀ v / μ₀ v) * Real.sqrt (ρ v w) * Real.sqrt (ρ v w) =
          ∑ v ∈ s, ν₀ v * (ρ v w / μ₀ v) :=
        Finset.sum_congr rfl fun v _ ↦ by
          rw [mul_assoc, Real.mul_self_sqrt (hρ_nn v w)]; ring
      have hr1 : ∑ v ∈ s, ((ν₀ v / μ₀ v) * Real.sqrt (ρ v w)) ^ 2 ≤
          ∑' v : V₀, (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) := by
        have heq : ∑ v ∈ s, ((ν₀ v / μ₀ v) * Real.sqrt (ρ v w)) ^ 2 =
            ∑ v ∈ s, (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [mul_pow, Real.sq_sqrt (hρ_nn v w)]; ring
        rw [heq]
        exact (hcol_sq w).sum_le_tsum s fun v _ ↦
          mul_nonneg (sq_nonneg _) (div_nonneg (hρ_nn v w) (sq_nonneg _))
      have hr2 : ∑ v ∈ s, (Real.sqrt (ρ v w)) ^ 2 ≤ μ₁ w := by
        have heq : ∑ v ∈ s, (Real.sqrt (ρ v w)) ^ 2 = ∑ v ∈ s, ρ v w :=
          Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (hρ_nn v w)
        rw [heq, ← (hρ₁ w).tsum_eq]
        exact (hρ₁ w).summable.sum_le_tsum s fun v _ ↦ hρ_nn v w
      rw [hlhs] at hcs
      exact hcs.trans (mul_le_mul hr1 hr2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (div_nonneg (hρ_nn v w) (sq_nonneg _))))
    have htend : Tendsto (fun s : Finset V₀ ↦ (∑ v ∈ s, ν₀ v * (ρ v w / μ₀ v)) ^ 2) atTop
        (nhds ((∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.comp
        (summable_bipartiteFwd μ₀ hμ₀ μ₁ ρ hρ_nn hρ₀ hρ₁ ν₀ w).hasSum
    exact le_of_tendsto' htend hfin
  have hsumm_out : Summable (fun w : V₁ ↦ (∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)) ^ 2 / μ₁ w) :=
    Summable.of_nonneg_of_le (fun w ↦ div_nonneg (sq_nonneg _) (hμ₁ w).le) hpw hsum_col_sq
  refine ⟨hsumm_out, ?_⟩
  calc
    (∑' w : V₁, (∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)) ^ 2 / μ₁ w) ≤
        ∑' w : V₁, ∑' v : V₀, (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) :=
      hsumm_out.tsum_le_tsum hpw hsum_col_sq
    _ = ∑' p : V₁ × V₀, (ν₀ p.2) ^ 2 * (ρ p.2 p.1 / (μ₀ p.2) ^ 2) :=
      (hswap.tsum_prod' hcol_sq).symm
    _ = ∑' p : V₀ × V₁, (ν₀ p.1) ^ 2 * (ρ p.1 p.2 / (μ₀ p.1) ^ 2) :=
      (Equiv.prodComm V₁ V₀).tsum_eq
        (fun p : V₀ × V₁ ↦ (ν₀ p.1) ^ 2 * (ρ p.1 p.2 / (μ₀ p.1) ^ 2))
    _ = ‖ν₀‖ ^ 2 := hprod_eq

/-- Forward continuous linear Markov contraction $L^2(V_0, \mu_0)^* \to L^2(V_1, \mu_1)^*$
induced by a reversible bipartite edge measure $\rho : V_0 \to V_1 \to \mathbb{R}$, mapping
$\nu_0 \mapsto (w \mapsto \sum_{v \in V_0} \nu_0(v) \rho(v, w) / \mu_0(v))$. -/
noncomputable def bipartiteFwdCLM {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    DualMeasureL2 μ₀ hμ₀ →L[ℝ] DualMeasureL2 μ₁ hμ₁ :=
  LinearMap.mkContinuous
    { toFun := fun ν₀ ↦ dualMeasureL2OfFun μ₁ hμ₁
        (fun w ↦ ∑' v : V₀, ν₀ v * (ρ v w / μ₀ v))
        (summable_bipartiteFwd_sq_div_le μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀).1
      map_add' := fun ν₀ ν₀' ↦ by
        ext w
        simp only [dualMeasureL2OfFun_apply, SimpleGraph.weightedL2_apply_add, add_mul]
        exact (summable_bipartiteFwd μ₀ hμ₀ μ₁ ρ hρ_nn hρ₀ hρ₁ ν₀ w).tsum_add
          (summable_bipartiteFwd μ₀ hμ₀ μ₁ ρ hρ_nn hρ₀ hρ₁ ν₀' w)
      map_smul' := fun c ν₀ ↦ by
        ext w
        simp only [RingHom.id_apply, dualMeasureL2OfFun_apply, SimpleGraph.weightedL2_apply_smul,
          mul_assoc, tsum_mul_left] }
    1 fun (ν₀ : DualMeasureL2 μ₀ hμ₀) ↦ by
      rw [one_mul]
      have hsq : ‖dualMeasureL2OfFun μ₁ hμ₁ (fun w ↦ ∑' v : V₀, ν₀ v * (ρ v w / μ₀ v))
          (summable_bipartiteFwd_sq_div_le μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀).1‖ ^ 2 ≤
          ‖ν₀‖ ^ 2 := by
        rw [dualMeasureL2_norm_sq_eq_tsum]
        simpa only [dualMeasureL2OfFun_apply] using
          (summable_bipartiteFwd_sq_div_le μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀).2
      exact le_of_sq_le_sq hsq (norm_nonneg ν₀)

@[simp, grind =]
lemma bipartiteFwdCLM_apply {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (ν₀ : DualMeasureL2 μ₀ hμ₀) (w : V₁) :
    bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀ w =
      ∑' v : V₀, ν₀ v * (ρ v w / μ₀ v) := by
  exact dualMeasureL2OfFun_apply _ _ _
    (summable_bipartiteFwd_sq_div_le μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀).1 w

lemma bipartiteFwdCLM_def {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (ν₀ : DualMeasureL2 μ₀ hμ₀) :
    bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀ =
      dualMeasureL2OfFun μ₁ hμ₁ (fun w ↦ ∑' v : V₀, ν₀ v * (ρ v w / μ₀ v))
        (summable_bipartiteFwd_sq_div_le μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀).1 := by
  ext w
  rw [bipartiteFwdCLM_apply, dualMeasureL2OfFun_apply]

/-- The forward bipartite operator `bipartiteFwdCLM` has operator norm at most $1$. -/
theorem opNorm_bipartiteFwdCLM_le_one {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    ‖bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁‖ ≤ 1 :=
  by exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Backward continuous linear Markov contraction $L^2(V_1, \mu_1)^* \to L^2(V_0, \mu_0)^*$
induced by $\rho : V_0 \to V_1 \to \mathbb{R}$, mapping
$\nu_1 \mapsto (v \mapsto \sum_{w \in V_1} \nu_1(w) \rho(v, w) / \mu_1(w))$. -/
noncomputable def bipartiteBwdCLM {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    DualMeasureL2 μ₁ hμ₁ →L[ℝ] DualMeasureL2 μ₀ hμ₀ :=
  bipartiteFwdCLM μ₁ hμ₁ μ₀ hμ₀ (Function.swap ρ) (fun w v ↦ hρ_nn v w) hρ₁ hρ₀

lemma bipartiteBwdCLM_def {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ =
      bipartiteFwdCLM μ₁ hμ₁ μ₀ hμ₀ (Function.swap ρ) (fun w v ↦ hρ_nn v w) hρ₁ hρ₀ := by rfl

/-- For every $\nu_1 \in L^2(V_1, \mu_1)^*$ and $v \in V_0$, the backward bipartite transition
series $\sum_{w \in V_1} \nu_1(w) \rho(v, w) / \mu_1(w)$ is summable. -/
theorem summable_bipartiteBwd {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (ν₁ : DualMeasureL2 μ₁ hμ₁) (v : V₀) :
    Summable (fun w : V₁ ↦ ν₁ w * (ρ v w / μ₁ w)) :=
  summable_bipartiteFwd μ₁ hμ₁ μ₀ (Function.swap ρ) (fun w v' ↦ hρ_nn v' w) hρ₁ hρ₀ ν₁ v

@[simp, grind =]
lemma bipartiteBwdCLM_apply {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (ν₁ : DualMeasureL2 μ₁ hμ₁) (v : V₀) :
    bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₁ v =
      ∑' w : V₁, ν₁ w * (ρ v w / μ₁ w) := by
  exact bipartiteFwdCLM_apply μ₁ hμ₁ μ₀ hμ₀ (Function.swap ρ) (fun w v' ↦ hρ_nn v' w) hρ₁ hρ₀ ν₁ v

/-- The backward bipartite operator `bipartiteBwdCLM` has operator norm at most $1$. -/
theorem opNorm_bipartiteBwdCLM_le_one {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    ‖bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁‖ ≤ 1 :=
  opNorm_bipartiteFwdCLM_le_one μ₁ hμ₁ μ₀ hμ₀ (Function.swap ρ) (fun w v ↦ hρ_nn v w) hρ₁ hρ₀

/-- Hilbert-space adjointness identity between `bipartiteFwdCLM` and `bipartiteBwdCLM`:
$\langle \nu_1, F \nu_0 \rangle_{L^2(\mu_1)^*} =
\langle B \nu_1, \nu_0 \rangle_{L^2(\mu_0)^*}$. -/
theorem inner_bipartiteFwdCLM_eq {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (ν₀ : DualMeasureL2 μ₀ hμ₀) (ν₁ : DualMeasureL2 μ₁ hμ₁) :
    ⟪ν₁, bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀⟫_ℝ =
      ⟪bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₁, ν₀⟫_ℝ := by
  have hp₀ := (summable_prod_sq_bipartite μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀).1
  have hp₁ : Summable (fun p : V₀ × V₁ ↦ (ν₁ p.2) ^ 2 * (ρ p.1 p.2 / (μ₁ p.2) ^ 2)) :=
    ((Equiv.prodComm V₀ V₁).summable_iff).mpr
      (summable_prod_sq_bipartite μ₁ hμ₁ (Function.swap ρ) (fun w v ↦ hρ_nn v w) hρ₁ ν₁).1
  have hprod : Summable (fun p : V₀ × V₁ ↦ ν₀ p.1 * ν₁ p.2 * ρ p.1 p.2 / (μ₀ p.1 * μ₁ p.2)) := by
    refine Summable.of_norm_bounded ((hp₀.add hp₁).div_const 2) fun ⟨v, w⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (hρ_nn v w),
      abs_of_pos (mul_pos (hμ₀ v) (hμ₁ w))]
    have hsq : 0 ≤ (|ν₀ v| / μ₀ v - |ν₁ w| / μ₁ w) ^ 2 * ρ v w :=
      mul_nonneg (sq_nonneg _) (hρ_nn v w)
    have hexp : (|ν₀ v| / μ₀ v - |ν₁ w| / μ₁ w) ^ 2 * ρ v w =
        (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) + (ν₁ w) ^ 2 * (ρ v w / (μ₁ w) ^ 2) -
          2 * (|ν₀ v| * |ν₁ w| * ρ v w / (μ₀ v * μ₁ w)) := by
      calc
        (|ν₀ v| / μ₀ v - |ν₁ w| / μ₁ w) ^ 2 * ρ v w =
            (|ν₀ v| ^ 2 / (μ₀ v) ^ 2 + |ν₁ w| ^ 2 / (μ₁ w) ^ 2 -
              2 * (|ν₀ v| * |ν₁ w| / (μ₀ v * μ₁ w))) * ρ v w := by ring
        _ = ((ν₀ v) ^ 2 / (μ₀ v) ^ 2 + (ν₁ w) ^ 2 / (μ₁ w) ^ 2 -
              2 * (|ν₀ v| * |ν₁ w| / (μ₀ v * μ₁ w))) * ρ v w := by rw [sq_abs, sq_abs]
        _ = (ν₀ v) ^ 2 * (ρ v w / (μ₀ v) ^ 2) + (ν₁ w) ^ 2 * (ρ v w / (μ₁ w) ^ 2) -
              2 * (|ν₀ v| * |ν₁ w| * ρ v w / (μ₀ v * μ₁ w)) := by ring
    linarith
  rw [dualMeasureL2_inner_eq_tsum, dualMeasureL2_inner_eq_tsum]
  have hlhs : (∑' w : V₁, ν₁ w * bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₀ w / μ₁ w) =
      ∑' w : V₁, ∑' v : V₀, ν₀ v * ν₁ w * ρ v w / (μ₀ v * μ₁ w) :=
    tsum_congr fun w ↦ by
      rw [bipartiteFwdCLM_apply, mul_div_right_comm, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
  have hrhs : (∑' v : V₀, bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ ν₁ v * ν₀ v / μ₀ v) =
      ∑' v : V₀, ∑' w : V₁, ν₀ v * ν₁ w * ρ v w / (μ₀ v * μ₁ w) :=
    tsum_congr fun v ↦ by
      rw [bipartiteBwdCLM_apply, mul_comm _ (ν₀ v), mul_div_right_comm, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
  rw [hlhs, hrhs, hprod.tsum_comm]

/-- The Hilbert-space adjoint of `bipartiteBwdCLM` equals `bipartiteFwdCLM`. -/
@[simp, grind =]
theorem adjoint_bipartiteBwdCLM {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    (bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁)† =
      bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ :=
  ContinuousLinearMap.ext fun ν₀ ↦ ext_inner_left ℝ fun ν₁ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_bipartiteFwdCLM_eq]

/-- The Hilbert-space adjoint of `bipartiteFwdCLM` equals `bipartiteBwdCLM`. -/
@[simp, grind =]
theorem adjoint_bipartiteFwdCLM {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    (bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁)† =
      bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁ := by
  rw [← adjoint_bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁,
    ContinuousLinearMap.adjoint_adjoint]

/-- The round-trip operator `B ∘L F` on $L^2(V_0, \mu_0)^*$ is self-adjoint with operator norm at
most $1$. -/
theorem isSelfAdjoint_bipartiteBwd_comp_fwd {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    IsSelfAdjoint
      ((bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁).comp
        (bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
    adjoint_bipartiteFwdCLM, adjoint_bipartiteBwdCLM]

/-- The dual round-trip operator `F ∘L B` on $L^2(V_1, \mu_1)^*$ is self-adjoint. -/
theorem isSelfAdjoint_bipartiteFwd_comp_bwd {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    IsSelfAdjoint
      ((bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁).comp
        (bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
    adjoint_bipartiteBwdCLM, adjoint_bipartiteFwdCLM]

/-- Pointwise summability and $L^1$-contraction bound for the forward bipartite operator on
`MeasureL1 V₀`. -/
theorem summable_bipartiteFwdL1 {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (ν₀ : MeasureL1 V₀) :
    (∀ w : V₁, Summable (fun v : V₀ ↦ ν₀ v * (ρ v w / μ₀ v))) ∧
      Summable (fun w : V₁ ↦ |∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)|) ∧
      (∑' w : V₁, |∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)|) ≤ ‖ν₀‖ := by
  have hnn : 0 ≤ fun p : V₀ × V₁ ↦ |ν₀ p.1| * (ρ p.1 p.2 / μ₀ p.1) := fun p ↦
    mul_nonneg (abs_nonneg _) (div_nonneg (hρ_nn p.1 p.2) (hμ₀ p.1).le)
  have hrow : ∀ v : V₀, HasSum (fun w : V₁ ↦ |ν₀ v| * (ρ v w / μ₀ v)) |ν₀ v| := fun v ↦ by
    have hmul := (hρ₀ v).mul_left (|ν₀ v| / μ₀ v)
    rw [div_mul_cancel₀ _ (hμ₀ v).ne'] at hmul
    have hfn : (fun w : V₁ ↦ (|ν₀ v| / μ₀ v) * ρ v w) =
        fun w ↦ |ν₀ v| * (ρ v w / μ₀ v) := funext fun _ ↦ by ring
    rwa [hfn] at hmul
  have hprod : Summable (fun p : V₀ × V₁ ↦ |ν₀ p.1| * (ρ p.1 p.2 / μ₀ p.1)) :=
    (summable_prod_of_nonneg hnn).mpr ⟨fun v ↦ (hrow v).summable,
      (measureL1_summable_abs ν₀).congr fun v ↦ ((hrow v).tsum_eq).symm⟩
  have hswap : Summable (fun p : V₁ × V₀ ↦ |ν₀ p.2| * (ρ p.2 p.1 / μ₀ p.2)) :=
    ((Equiv.prodComm V₁ V₀).summable_iff).mpr hprod
  have hnn_swap : 0 ≤ fun p : V₁ × V₀ ↦ |ν₀ p.2| * (ρ p.2 p.1 / μ₀ p.2) := fun p ↦
    mul_nonneg (abs_nonneg _) (div_nonneg (hρ_nn p.2 p.1) (hμ₀ p.2).le)
  obtain ⟨hcol_abs, hsum_col_abs⟩ := (summable_prod_of_nonneg hnn_swap).mp hswap
  have hcol : ∀ w : V₁, Summable (fun v : V₀ ↦ ν₀ v * (ρ v w / μ₀ v)) := fun w ↦
    Summable.of_norm_bounded (hcol_abs w) fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hρ_nn v w) (hμ₀ v).le)]
  have hbound : ∀ w : V₁, |∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)| ≤
      ∑' v : V₀, |ν₀ v| * (ρ v w / μ₀ v) := fun w ↦ by
    have hn := norm_tsum_le_tsum_norm (hcol w).norm
    rw [Real.norm_eq_abs] at hn
    exact hn.trans_eq (tsum_congr fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hρ_nn v w) (hμ₀ v).le)])
  have hsumm_out : Summable (fun w : V₁ ↦ |∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound hsum_col_abs
  refine ⟨hcol, hsumm_out, ?_⟩
  calc
    (∑' w : V₁, |∑' v : V₀, ν₀ v * (ρ v w / μ₀ v)|) ≤
        ∑' w : V₁, ∑' v : V₀, |ν₀ v| * (ρ v w / μ₀ v) :=
      hsumm_out.tsum_le_tsum hbound hsum_col_abs
    _ = ∑' p : V₁ × V₀, |ν₀ p.2| * (ρ p.2 p.1 / μ₀ p.2) :=
      (hswap.tsum_prod' hcol_abs).symm
    _ = ∑' p : V₀ × V₁, |ν₀ p.1| * (ρ p.1 p.2 / μ₀ p.1) :=
      (Equiv.prodComm V₁ V₀).tsum_eq (fun p : V₀ × V₁ ↦ |ν₀ p.1| * (ρ p.1 p.2 / μ₀ p.1))
    _ = ∑' v : V₀, ∑' w : V₁, |ν₀ v| * (ρ v w / μ₀ v) :=
      hprod.tsum_prod' fun v ↦ (hrow v).summable
    _ = ∑' v : V₀, |ν₀ v| := tsum_congr fun v ↦ (hrow v).tsum_eq
    _ = ‖ν₀‖ := (measureL1_norm_eq_tsum ν₀).symm

/-- Forward $L^1$-contraction $L^1(V_0) \to L^1(V_1)$ mapping
$\nu_0 \mapsto (w \mapsto \sum_{v \in V_0} \nu_0(v) \rho(v, w) / \mu_0(v))$. -/
noncomputable def bipartiteFwdL1 {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) :
    MeasureL1 V₀ →L[ℝ] MeasureL1 V₁ :=
  LinearMap.mkContinuous
    { toFun := fun ν₀ ↦ measureL1OfFun
        (fun w ↦ ∑' v : V₀, ν₀ v * (ρ v w / μ₀ v))
        (summable_bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀).2.1
      map_add' := fun ν₀ ν₀' ↦ by
        ext w
        simp only [measureL1OfFun_apply, lp.coeFn_add, Pi.add_apply, add_mul]
        exact ((summable_bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀).1 w).tsum_add
          ((summable_bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀').1 w)
      map_smul' := fun c ν₀ ↦ by
        ext w
        simp only [RingHom.id_apply, measureL1OfFun_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, mul_assoc, tsum_mul_left] }
    1 fun (ν₀ : MeasureL1 V₀) ↦ by
      change ‖measureL1OfFun _ (summable_bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀).2.1‖ ≤ 1 * ‖ν₀‖
      rw [one_mul, measureL1_norm_eq_tsum]
      simpa only [measureL1OfFun_apply] using
        (summable_bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀).2.2

@[simp, grind =]
lemma bipartiteFwdL1_apply {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (ν₀ : MeasureL1 V₀) (w : V₁) :
    bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀ w = ∑' v : V₀, ν₀ v * (ρ v w / μ₀ v) := by
  exact measureL1OfFun_apply _ (summable_bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀).2.1 w

lemma bipartiteFwdL1_def {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (ν₀ : MeasureL1 V₀) :
    (bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀ : V₁ → ℝ) =
      fun w ↦ ∑' v : V₀, ν₀ v * (ρ v w / μ₀ v) :=
  funext fun w ↦ bipartiteFwdL1_apply μ₀ hμ₀ ρ hρ_nn hρ₀ ν₀ w

/-- `bipartiteFwdL1` has operator norm at most $1$. -/
theorem opNorm_bipartiteFwdL1_le_one {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) :
    ‖bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀‖ ≤ 1 :=
  by exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Backward $L^1$-contraction $L^1(V_1) \to L^1(V_0)$ mapping
$\nu_1 \mapsto (v \mapsto \sum_{w \in V_1} \nu_1(w) \rho(v, w) / \mu_1(w))$. -/
noncomputable def bipartiteBwdL1 {V₀ V₁ : Type*}
    (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    MeasureL1 V₁ →L[ℝ] MeasureL1 V₀ :=
  bipartiteFwdL1 μ₁ hμ₁ (Function.swap ρ) (fun w v ↦ hρ_nn v w) hρ₁

lemma bipartiteBwdL1_def {V₀ V₁ : Type*}
    (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    bipartiteBwdL1 μ₁ hμ₁ ρ hρ_nn hρ₁ =
      bipartiteFwdL1 μ₁ hμ₁ (Function.swap ρ) (fun w v ↦ hρ_nn v w) hρ₁ := by rfl

@[simp, grind =]
lemma bipartiteBwdL1_apply {V₀ V₁ : Type*}
    (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) (ν₁ : MeasureL1 V₁) (v : V₀) :
    bipartiteBwdL1 μ₁ hμ₁ ρ hρ_nn hρ₁ ν₁ v = ∑' w : V₁, ν₁ w * (ρ v w / μ₁ w) := by
  exact bipartiteFwdL1_apply μ₁ hμ₁ (Function.swap ρ) (fun w v' ↦ hρ_nn v' w) hρ₁ ν₁ v

/-- `bipartiteBwdL1` has operator norm at most $1$. -/
theorem opNorm_bipartiteBwdL1_le_one {V₀ V₁ : Type*}
    (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w) (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w)) :
    ‖bipartiteBwdL1 μ₁ hμ₁ ρ hρ_nn hρ₁‖ ≤ 1 :=
  opNorm_bipartiteFwdL1_le_one μ₁ hμ₁ (Function.swap ρ) (fun w v ↦ hρ_nn v w) hρ₁

/-- Compatibility of `bipartiteFwdL1` and `bipartiteFwdCLM` under the canonical
$L^2 \hookrightarrow L^1$ embeddings when $\mu_0$ and $\mu_1$ are probability measures. -/
theorem bipartiteFwdL1_comp_dualMeasureL2ToL1CLM {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (hμ₀_sum : HasSum μ₀ 1) (hμ₁_sum : HasSum μ₁ 1) :
    (bipartiteFwdL1 μ₀ hμ₀ ρ hρ_nn hρ₀).comp (dualMeasureL2ToL1CLM μ₀ hμ₀ hμ₀_sum) =
      (dualMeasureL2ToL1CLM μ₁ hμ₁ hμ₁_sum).comp
        (bipartiteFwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁) := by
  ext ν₀ w; simp

/-- Compatibility of `bipartiteBwdL1` and `bipartiteBwdCLM` under the canonical
$L^2 \hookrightarrow L^1$ embeddings when $\mu_0$ and $\mu_1$ are probability measures. -/
theorem bipartiteBwdL1_comp_dualMeasureL2ToL1CLM {V₀ V₁ : Type*}
    (μ₀ : V₀ → ℝ) (hμ₀ : ∀ v, 0 < μ₀ v) (μ₁ : V₁ → ℝ) (hμ₁ : ∀ w, 0 < μ₁ w)
    (ρ : V₀ → V₁ → ℝ) (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ₀ : ∀ v, HasSum (fun w ↦ ρ v w) (μ₀ v)) (hρ₁ : ∀ w, HasSum (fun v ↦ ρ v w) (μ₁ w))
    (hμ₀_sum : HasSum μ₀ 1) (hμ₁_sum : HasSum μ₁ 1) :
    (bipartiteBwdL1 μ₁ hμ₁ ρ hρ_nn hρ₁).comp (dualMeasureL2ToL1CLM μ₁ hμ₁ hμ₁_sum) =
      (dualMeasureL2ToL1CLM μ₀ hμ₀ hμ₀_sum).comp
        (bipartiteBwdCLM μ₀ hμ₀ μ₁ hμ₁ ρ hρ_nn hρ₀ hρ₁) := by
  ext ν₁ v; simp

end Bipartite

/-! ### 2. Weighted Graph Random Walk Operators and Bipartite State-Space Chains -/

section WeightedGraphWalk

variable {V : Type*} (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (ρ : V → V → ℝ)

/-- Continuous linear random walk operator on $L^2(V, \mu)^*$ associated to a symmetric nonnegative
edge weight $\rho : V \to V \to \mathbb{R}$ with vertex marginals $\sum_{w \in V} \rho(v, w) =
\mu(v)$, mapping $\nu \mapsto (v \mapsto \sum_{w \in V} \nu(w) \rho(v, w) / \mu(w))$. -/
noncomputable def weightedGraphWalkCLM (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ_symm : ∀ v w, ρ v w = ρ w v) (hρ_sum : ∀ v, HasSum (fun w ↦ ρ v w) (μ v)) :
    DualMeasureL2 μ hμ →L[ℝ] DualMeasureL2 μ hμ :=
  bipartiteBwdCLM μ hμ μ hμ ρ hρ_nn hρ_sum fun w ↦ (funext fun v ↦ hρ_symm w v) ▸ hρ_sum w

lemma weightedGraphWalkCLM_def (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ_symm : ∀ v w, ρ v w = ρ w v) (hρ_sum : ∀ v, HasSum (fun w ↦ ρ v w) (μ v)) :
    weightedGraphWalkCLM μ hμ ρ hρ_nn hρ_symm hρ_sum =
      bipartiteBwdCLM μ hμ μ hμ ρ hρ_nn hρ_sum
        (fun w ↦ (funext fun v ↦ hρ_symm w v) ▸ hρ_sum w) := by rfl

@[simp, grind =]
lemma weightedGraphWalkCLM_apply (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ_symm : ∀ v w, ρ v w = ρ w v) (hρ_sum : ∀ v, HasSum (fun w ↦ ρ v w) (μ v))
    (ν : DualMeasureL2 μ hμ) (v : V) :
    weightedGraphWalkCLM μ hμ ρ hρ_nn hρ_symm hρ_sum ν v =
      ∑' w : V, ν w * (ρ v w / μ w) := by
  exact bipartiteBwdCLM_apply μ hμ μ hμ ρ hρ_nn hρ_sum
    (fun w ↦ (funext fun v' ↦ hρ_symm w v') ▸ hρ_sum w) ν v

/-- The weighted random walk operator `weightedGraphWalkCLM` is bounded on $L^2(V, \mu)^*$ with
operator norm at most $1$. -/
theorem opNorm_weightedGraphWalkCLM_le_one (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ_symm : ∀ v w, ρ v w = ρ w v) (hρ_sum : ∀ v, HasSum (fun w ↦ ρ v w) (μ v)) :
    ‖weightedGraphWalkCLM μ hμ ρ hρ_nn hρ_symm hρ_sum‖ ≤ 1 :=
  opNorm_bipartiteBwdCLM_le_one μ hμ μ hμ ρ hρ_nn hρ_sum
    (fun w ↦ (funext fun v ↦ hρ_symm w v) ▸ hρ_sum w)

/-- Because $\rho(v, w) = \rho(w, v)$, the weighted random walk operator `weightedGraphWalkCLM` is
self-adjoint on $L^2(V, \mu)^*$. -/
theorem isSelfAdjoint_weightedGraphWalkCLM (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ_symm : ∀ v w, ρ v w = ρ w v) (hρ_sum : ∀ v, HasSum (fun w ↦ ρ v w) (μ v)) :
    IsSelfAdjoint (weightedGraphWalkCLM μ hμ ρ hρ_nn hρ_symm hρ_sum) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', weightedGraphWalkCLM_def, adjoint_bipartiteBwdCLM]
  ext ν v
  rw [bipartiteFwdCLM_apply, bipartiteBwdCLM_apply]
  exact tsum_congr fun w ↦ by rw [hρ_symm w v]

/-- When $\mu$ is a probability measure ($\sum_{v \in V} \mu(v) = 1$), $\mu$ itself lies in
`DualMeasureL2 μ hμ` with unit norm. -/
noncomputable def stationaryMeasure (hμ_sum : HasSum μ 1) : DualMeasureL2 μ hμ :=
  dualMeasureL2OfFun μ hμ μ <|
    hμ_sum.summable.congr fun v ↦ by
      have hne : μ v ≠ 0 := (hμ v).ne'
      field_simp [hne]

lemma stationaryMeasure_def (hμ_sum : HasSum μ 1) :
    (stationaryMeasure μ hμ hμ_sum : V → ℝ) = μ := by
  ext v; exact dualMeasureL2OfFun_apply _ _ _ _ v

@[simp, grind =]
lemma stationaryMeasure_apply (hμ_sum : HasSum μ 1) (v : V) :
    stationaryMeasure μ hμ hμ_sum v = μ v := by
  exact dualMeasureL2OfFun_apply _ _ _ _ v

@[simp, grind =]
lemma norm_stationaryMeasure (hμ_sum : HasSum μ 1) :
    ‖stationaryMeasure μ hμ hμ_sum‖ = 1 := by
  have hsq : ‖stationaryMeasure μ hμ hμ_sum‖ ^ 2 = 1 := by
    rw [dualMeasureL2_norm_sq_eq_tsum]
    have hcongr : (fun v : V ↦ (stationaryMeasure μ hμ hμ_sum v) ^ 2 / μ v) = μ := by
      ext v; rw [stationaryMeasure_apply, sq, mul_div_cancel_right₀ _ (hμ v).ne']
    rw [hcongr, hμ_sum.tsum_eq]
  nlinarith [norm_nonneg (stationaryMeasure μ hμ hμ_sum)]

/-- The stationary probability measure $\mu \in L^2(V, \mu)^*$ is fixed by
`weightedGraphWalkCLM`. -/
@[simp, grind =]
theorem weightedGraphWalkCLM_stationaryMeasure (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ_symm : ∀ v w, ρ v w = ρ w v) (hρ_sum : ∀ v, HasSum (fun w ↦ ρ v w) (μ v))
    (hμ_sum : HasSum μ 1) :
    weightedGraphWalkCLM μ hμ ρ hρ_nn hρ_symm hρ_sum (stationaryMeasure μ hμ hμ_sum) =
      stationaryMeasure μ hμ hμ_sum := by
  ext v
  rw [weightedGraphWalkCLM_apply, stationaryMeasure_apply]
  have hcongr : (fun w : V ↦ stationaryMeasure μ hμ hμ_sum w * (ρ v w / μ w)) =
      fun w ↦ ρ v w := by
    ext w; rw [stationaryMeasure_apply, mul_div_cancel₀ _ (hμ w).ne']
  rw [hcongr, (hρ_sum v).tsum_eq]

/-- When $\sum_{v \in V} \mu(v) = 1$, the weighted random walk operator has operator norm $1$. -/
theorem opNorm_weightedGraphWalkCLM_eq_one (hρ_nn : ∀ v w, 0 ≤ ρ v w)
    (hρ_symm : ∀ v w, ρ v w = ρ w v) (hρ_sum : ∀ v, HasSum (fun w ↦ ρ v w) (μ v))
    (hμ_sum : HasSum μ 1) :
    ‖weightedGraphWalkCLM μ hμ ρ hρ_nn hρ_symm hρ_sum‖ = 1 := by
  refine le_antisymm (opNorm_weightedGraphWalkCLM_le_one μ hμ ρ hρ_nn hρ_symm hρ_sum) ?_
  have h1 := (weightedGraphWalkCLM μ hμ ρ hρ_nn hρ_symm hρ_sum).le_opNorm
    (stationaryMeasure μ hμ hμ_sum)
  rwa [weightedGraphWalkCLM_stationaryMeasure, norm_stationaryMeasure, mul_one] at h1

end WeightedGraphWalk

section BipartiteSumChain

/-- Transition probability kernel on the bipartite state space $V_0 \oplus V_1$ built from forward
transitions $P_{\mathrm{fwd}} : V_0 \to V_1 \to \mathbb{R}$ and backward transitions
$P_{\mathrm{bwd}} : V_1 \to V_0 \to \mathbb{R}$, vanishing within $V_0$ and within $V_1$
(Section 2.3.2 Reformulation). -/
def bipartiteSumTransProb {V₀ V₁ : Type*} (Pfwd : V₀ → V₁ → ℝ) (Pbwd : V₁ → V₀ → ℝ) :
    V₀ ⊕ V₁ → V₀ ⊕ V₁ → ℝ
  | Sum.inl v, Sum.inr w => Pfwd v w
  | Sum.inr w, Sum.inl v => Pbwd w v
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

@[simp, grind =]
lemma bipartiteSumTransProb_inl_inr {V₀ V₁ : Type*} (Pfwd : V₀ → V₁ → ℝ) (Pbwd : V₁ → V₀ → ℝ)
    (v : V₀) (w : V₁) :
    bipartiteSumTransProb Pfwd Pbwd (Sum.inl v) (Sum.inr w) = Pfwd v w := by rfl

@[simp, grind =]
lemma bipartiteSumTransProb_inr_inl {V₀ V₁ : Type*} (Pfwd : V₀ → V₁ → ℝ) (Pbwd : V₁ → V₀ → ℝ)
    (w : V₁) (v : V₀) :
    bipartiteSumTransProb Pfwd Pbwd (Sum.inr w) (Sum.inl v) = Pbwd w v := by rfl

@[simp, grind =]
lemma bipartiteSumTransProb_inl_inl {V₀ V₁ : Type*} (Pfwd : V₀ → V₁ → ℝ) (Pbwd : V₁ → V₀ → ℝ)
    (v v' : V₀) :
    bipartiteSumTransProb Pfwd Pbwd (Sum.inl v) (Sum.inl v') = 0 := by rfl

@[simp, grind =]
lemma bipartiteSumTransProb_inr_inr {V₀ V₁ : Type*} (Pfwd : V₀ → V₁ → ℝ) (Pbwd : V₁ → V₀ → ℝ)
    (w w' : V₁) :
    bipartiteSumTransProb Pfwd Pbwd (Sum.inr w) (Sum.inr w') = 0 := by rfl

/-- Vertex weight on $V_0 \oplus V_1$ combining $\mu_0$ on $V_0$ and $\mu_1$ on $V_1$. -/
def bipartiteSumWeight {V₀ V₁ : Type*} (μ₀ : V₀ → ℝ) (μ₁ : V₁ → ℝ) : V₀ ⊕ V₁ → ℝ :=
  Sum.elim μ₀ μ₁

@[simp, grind =]
lemma bipartiteSumWeight_inl {V₀ V₁ : Type*} (μ₀ : V₀ → ℝ) (μ₁ : V₁ → ℝ) (v : V₀) :
    bipartiteSumWeight μ₀ μ₁ (Sum.inl v) = μ₀ v := by rfl

@[simp, grind =]
lemma bipartiteSumWeight_inr {V₀ V₁ : Type*} (μ₀ : V₀ → ℝ) (μ₁ : V₁ → ℝ) (w : V₁) :
    bipartiteSumWeight μ₀ μ₁ (Sum.inr w) = μ₁ w := by rfl

/-- Detailed-balance reversibility of `bipartiteSumTransProb Pfwd Pbwd` with respect to
`bipartiteSumWeight μ₀ μ₁` holds if and only if $\mu_0(v) P_{\mathrm{fwd}}(v, w) =
\mu_1(w) P_{\mathrm{bwd}}(w, v)$ for all $v \in V_0$ and $w \in V_1$. -/
theorem bipartiteSumReversible_iff {V₀ V₁ : Type*} (μ₀ : V₀ → ℝ) (μ₁ : V₁ → ℝ)
    (Pfwd : V₀ → V₁ → ℝ) (Pbwd : V₁ → V₀ → ℝ) :
    (∀ x y : V₀ ⊕ V₁,
      bipartiteSumWeight μ₀ μ₁ x * bipartiteSumTransProb Pfwd Pbwd x y =
        bipartiteSumWeight μ₀ μ₁ y * bipartiteSumTransProb Pfwd Pbwd y x) ↔
      ∀ (v : V₀) (w : V₁), μ₀ v * Pfwd v w = μ₁ w * Pbwd w v := by
  constructor
  · intro h v w
    exact h (Sum.inl v) (Sum.inr w)
  · rintro h (v | w) (v' | w')
    · simp
    · exact h v w'
    · exact (h v' w).symm
    · simp

end BipartiteSumChain

end Papers.arxiv_2408_06492
