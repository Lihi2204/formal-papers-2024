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

public import Papers.arxiv_2408_06492.BipartiteWalk
public import Papers.arxiv_2408_06492.Defs
public import Papers.arxiv_2408_06492.HilbertSpaces
public import Papers.arxiv_2408_06492.MatrixMainRelation
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.Reversibility

/-!
# Hilbert-Space and $L^1$ Markov Operators on $X_0$ and $X_k$

Instantiation of the reversible bipartite Markov operator and weighted-graph random walk
framework on $X_0$ and $X_k$ from Sections 1.2, 2.1, 2.3, 2.5, and 3.1 of Nikita Lvov,
*A Random Walk on the Category of Finite Abelian $p$-groups* (`arXiv:2408.06492v1`):
weighted Hilbert/$L^1$ space abbreviations (`DualMeasureL2X0`, `DualMeasureL2Xk`, `FuncL2X0`,
`dualMeasureL2ToL1X0`, `dualMeasureL2ToL1Xk`), bipartite Hilbert-space operators (`dkStarCLM`,
`dkCLM`, `dStarCLM`, `dCLM`, `delta0KCLM`, `delta0CLM`), their $L^1$ contractions (`dkStarL1`,
`dkL1`, `dStarL1`, `dL1`, `delta0KL1`, `delta0L1`), operator-level composability
(`thm:composability`, `cor:composability`), and the weighted bipartite graph random walk
`bipartiteWalkCLM` on $X_0 \oplus X_k$ (`cor:weightedgraph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Set
open scoped InnerProduct InnerProductSpace Topology ENNReal

/-! ### 1. Convenient Weighted Space Abbreviations -/

section SpaceAbbreviations

/-- Dual weighted Hilbert space $L^2(X_0, \mu_0)^*$ on finite abelian $p$-groups. -/
abbrev DualMeasureL2X0 (p : ℕ) [Fact p.Prime] : Type _ := DualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _)

/-- Dual weighted Hilbert space $L^2(X_k, \mu_k)^*$ on rank-$k$ $\mathbb{Z}_p$-modules. -/
abbrev DualMeasureL2Xk (p k : ℕ) [Fact p.Prime] : Type _ :=
  DualMeasureL2 (muk p k) (fun _ ↦ muk_pos _)

/-- Weighted function Hilbert space $L^2(X_0, \mu_0)$ on finite abelian $p$-groups. -/
abbrev FuncL2X0 (p : ℕ) [Fact p.Prime] : Type _ := FuncL2 (mu0 p) (fun _ ↦ mu0_pos _)

/-- Canonical contraction embedding $L^2(X_0, \mu_0)^* \hookrightarrow L^1(X_0)$. -/
noncomputable abbrev dualMeasureL2ToL1X0 (p : ℕ) [Fact p.Prime] :
    DualMeasureL2X0 p →L[ℝ] MeasureL1 (X0 p) :=
  dualMeasureL2ToL1CLM (mu0 p) (fun _ ↦ mu0_pos _) (hasSum_mu0_one p)

/-- Canonical contraction embedding $L^2(X_k, \mu_k)^* \hookrightarrow L^1(X_k)$. -/
noncomputable abbrev dualMeasureL2ToL1Xk (p k : ℕ) [Fact p.Prime] :
    DualMeasureL2Xk p k →L[ℝ] MeasureL1 (Xk p k) :=
  dualMeasureL2ToL1CLM (muk p k) (fun _ ↦ muk_pos _) (hasSum_muk_one p k)

@[grind =] lemma dualMeasureL2ToL1X0_apply (p : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2X0 p) (G : X0 p) : dualMeasureL2ToL1X0 p ν G = ν G :=
  dualMeasureL2ToL1CLM_apply _ _ _ ν G

@[grind =] lemma dualMeasureL2ToL1Xk_apply (p k : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2Xk p k) (H : Xk p k) : dualMeasureL2ToL1Xk p k ν H = ν H :=
  dualMeasureL2ToL1CLM_apply _ _ _ ν H

end SpaceAbbreviations

/-! ### 2. Bipartite Hilbert-Space Operators on $L^2(X_0, \mu_0)^*$ and $L^2(X_k, \mu_k)^*$ -/

section HilbertBipartiteOperators

/-- Nonnegativity of the bipartite edge kernel $\mu_0(G) d^{*k}(G, H)$. -/
theorem bipartiteEdge_nonneg (p k : ℕ) [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    0 ≤ mu0 p G * probDkStar p k G H := mul_nonneg (mu0_pos G).le (probDkStar_nonneg G H)

/-- Left marginal sum $\sum_{H \in X_k} \mu_0(G) d^{*k}(G, H) = \mu_0(G)$. -/
theorem hasSum_bipartiteEdge_left (p k : ℕ) [Fact p.Prime] (G : X0 p) :
    HasSum (fun H : Xk p k ↦ mu0 p G * probDkStar p k G H) (mu0 p G) := by
  simpa only [mul_one] using (hasSum_probDkStar_one (p := p) (k := k) G).mul_left (mu0 p G)

/-- Right marginal sum $\sum_{G \in X_0} \mu_0(G) d^{*k}(G, H) = \mu_k(H)$. -/
theorem hasSum_bipartiteEdge_right (p k : ℕ) [Fact p.Prime] (H : Xk p k) :
    HasSum (fun G : X0 p ↦ mu0 p G * probDkStar p k G H) (muk p k H) :=
  (by simpa only [mul_one] using (hasSum_probDk_one H).mul_left (muk p k H) :
    HasSum (fun G : X0 p ↦ muk p k H * probDk p k H G) (muk p k H)).congr_fun
    fun G ↦ kgeneralselfadjtheorem G H

/-- Nonnegativity of the backward bipartite edge kernel $\mu_k(H) d^k(H, G)$. -/
theorem bipartiteBwdEdge_nonneg (p k : ℕ) [Fact p.Prime] (H : Xk p k) (G : X0 p) :
    0 ≤ muk p k H * probDk p k H G := mul_nonneg (muk_pos H).le (probDk_nonneg H G)

/-- Left marginal sum $\sum_{G \in X_0} \mu_k(H) d^k(H, G) = \mu_k(H)$. -/
theorem hasSum_bipartiteBwdEdge_left (p k : ℕ) [Fact p.Prime] (H : Xk p k) :
    HasSum (fun G : X0 p ↦ muk p k H * probDk p k H G) (muk p k H) := by
  simpa only [mul_one] using (hasSum_probDk_one H).mul_left (muk p k H)

/-- Right marginal sum $\sum_{H \in X_k} \mu_k(H) d^k(H, G) = \mu_0(G)$. -/
theorem hasSum_bipartiteBwdEdge_right (p k : ℕ) [Fact p.Prime] (G : X0 p) :
    HasSum (fun H : Xk p k ↦ muk p k H * probDk p k H G) (mu0 p G) :=
  (by simpa only [mul_one] using (hasSum_probDkStar_one (p := p) (k := k) G).mul_left (mu0 p G) :
    HasSum (fun H : Xk p k ↦ mu0 p G * probDkStar p k G H) (mu0 p G)).congr_fun
    fun H ↦ (kgeneralselfadjtheorem G H).symm

/-- Nonnegativity of the symmetric edge kernel $\mu_0(G) \Delta_0^{\mathbb{Z}_p^k}(G, G')$. -/
theorem probDelta0K_edge_nonneg (p k : ℕ) [Fact p.Prime] (G G' : X0 p) :
    0 ≤ mu0 p G * probDelta0K p k G G' := mul_nonneg (mu0_pos G).le (probDelta0K_nonneg G G')

/-- Marginal sum $\sum_{G' \in X_0} \mu_0(G) \Delta_0^{\mathbb{Z}_p^k}(G, G') = \mu_0(G)$. -/
theorem hasSum_probDelta0K_edge (p k : ℕ) [Fact p.Prime] (G : X0 p) :
    HasSum (fun G' : X0 p ↦ mu0 p G * probDelta0K p k G G') (mu0 p G) := by
  simpa only [mul_one] using (hasSum_probDelta0K_one (p := p) (k := k) G).mul_left (mu0 p G)

/-- Forward bipartite Markov operator $d^{*k} : L^2(X_0, \mu_0)^* \to L^2(X_k, \mu_k)^*$. -/
noncomputable def dkStarCLM (p k : ℕ) [Fact p.Prime]
    : DualMeasureL2X0 p →L[ℝ] DualMeasureL2Xk p k :=
  bipartiteFwdCLM (mu0 p) (fun _ ↦ mu0_pos _) (muk p k) (fun _ ↦ muk_pos _)
    (fun G H ↦ mu0 p G * probDkStar p k G H) (bipartiteEdge_nonneg p k)
    (hasSum_bipartiteEdge_left p k) (hasSum_bipartiteEdge_right p k)

lemma dkStarCLM_def (p k : ℕ) [Fact p.Prime] :
    dkStarCLM p k = bipartiteFwdCLM (mu0 p) (fun _ ↦ mu0_pos _) (muk p k) (fun _ ↦ muk_pos _)
      (fun G H ↦ mu0 p G * probDkStar p k G H) (bipartiteEdge_nonneg p k)
      (hasSum_bipartiteEdge_left p k) (hasSum_bipartiteEdge_right p k) := by rfl

@[simp, grind =] lemma dkStarCLM_apply (p k : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2X0 p) (H : Xk p k) :
    dkStarCLM p k ν H = ∑' G : X0 p, ν G * probDkStar p k G H := by
  rw [dkStarCLM_def, bipartiteFwdCLM_apply]
  exact tsum_congr fun G ↦ by rw [mul_div_cancel_left₀ _ (mu0_pos G).ne']

/-- Backward bipartite Markov operator $d^k : L^2(X_k, \mu_k)^* \to L^2(X_0, \mu_0)^*$. -/
noncomputable def dkCLM (p k : ℕ) [Fact p.Prime] : DualMeasureL2Xk p k →L[ℝ] DualMeasureL2X0 p :=
  bipartiteFwdCLM (muk p k) (fun _ ↦ muk_pos _) (mu0 p) (fun _ ↦ mu0_pos _)
    (fun H G ↦ muk p k H * probDk p k H G) (bipartiteBwdEdge_nonneg p k)
    (hasSum_bipartiteBwdEdge_left p k) (hasSum_bipartiteBwdEdge_right p k)

lemma dkCLM_def (p k : ℕ) [Fact p.Prime] :
    dkCLM p k = bipartiteFwdCLM (muk p k) (fun _ ↦ muk_pos _) (mu0 p) (fun _ ↦ mu0_pos _)
      (fun H G ↦ muk p k H * probDk p k H G) (bipartiteBwdEdge_nonneg p k)
      (hasSum_bipartiteBwdEdge_left p k) (hasSum_bipartiteBwdEdge_right p k) := by rfl

@[simp, grind =] lemma dkCLM_apply (p k : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2Xk p k) (G : X0 p) :
    dkCLM p k ν G = ∑' H : Xk p k, ν H * probDk p k H G := by
  rw [dkCLM_def, bipartiteFwdCLM_apply]
  exact tsum_congr fun H ↦ by rw [mul_div_cancel_left₀ _ (muk_pos H).ne']

/-- Identification of `dkCLM` with the backward operator of $\mu_0(G) d^{*k}(G, H)$ via
reversibility. -/
theorem dkCLM_eq_bipartiteBwdCLM (p k : ℕ) [Fact p.Prime] :
    dkCLM p k = bipartiteBwdCLM (mu0 p) (fun _ ↦ mu0_pos _) (muk p k) (fun _ ↦ muk_pos _)
      (fun G H ↦ mu0 p G * probDkStar p k G H) (bipartiteEdge_nonneg p k)
      (hasSum_bipartiteEdge_left p k) (hasSum_bipartiteEdge_right p k) := by
  ext ν G
  rw [dkCLM_apply, bipartiteBwdCLM_apply]
  exact tsum_congr fun H ↦ by
    rw [kgeneralselfadjtheorem G H, mul_div_cancel_left₀ _ (muk_pos H).ne']

/-- Rank-$1$ forward Markov operator $d^* : L^2(X_0, \mu_0)^* \to L^2(X_1, \mu_1)^*$. -/
noncomputable def dStarCLM (p : ℕ) [Fact p.Prime] :
    DualMeasureL2X0 p →L[ℝ] DualMeasureL2Xk p 1 := dkStarCLM p 1

lemma dStarCLM_def (p : ℕ) [Fact p.Prime] : dStarCLM p = dkStarCLM p 1 := by rfl

@[simp, grind =] lemma dStarCLM_apply (p : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2X0 p) (H : Xk p 1) :
    dStarCLM p ν H = ∑' G : X0 p, ν G * probDStar p G H := by
  simp only [dStarCLM_def, dkStarCLM_apply, probDStar_apply]

/-- Rank-$1$ backward Markov operator $d : L^2(X_1, \mu_1)^* \to L^2(X_0, \mu_0)^*$. -/
noncomputable def dCLM (p : ℕ) [Fact p.Prime] :
    DualMeasureL2Xk p 1 →L[ℝ] DualMeasureL2X0 p := dkCLM p 1

lemma dCLM_def (p : ℕ) [Fact p.Prime] : dCLM p = dkCLM p 1 := by rfl

@[simp, grind =] lemma dCLM_apply (p : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2Xk p 1) (G : X0 p) :
    dCLM p ν G = ∑' H : Xk p 1, ν H * probD p H G := by
  simp only [dCLM_def, dkCLM_apply, probD_apply]

/-- Composite Cohen–Lenstra operator $\Delta_0^{\mathbb{Z}_p^k} = d^k \circ d^{*k}$. -/
noncomputable def delta0KCLM (p k : ℕ) [Fact p.Prime] :
    DualMeasureL2X0 p →L[ℝ] DualMeasureL2X0 p := (dkCLM p k).comp (dkStarCLM p k)

lemma delta0KCLM_def (p k : ℕ) [Fact p.Prime] :
    delta0KCLM p k = (dkCLM p k).comp (dkStarCLM p k) := by rfl

/-- Rank-$1$ Cohen–Lenstra operator $\Delta_0 = d \circ d^*$ on $L^2(X_0, \mu_0)^*$. -/
noncomputable def delta0CLM (p : ℕ) [Fact p.Prime] :
    DualMeasureL2X0 p →L[ℝ] DualMeasureL2X0 p := delta0KCLM p 1

lemma delta0CLM_def (p : ℕ) [Fact p.Prime] : delta0CLM p = delta0KCLM p 1 := by rfl

/-- Hilbert-space adjoint identity $(d^k)^* = d^{*k}$. -/
@[simp, grind =] theorem adjoint_dkCLM (p k : ℕ) [Fact p.Prime] :
    ContinuousLinearMap.adjoint (dkCLM p k) = dkStarCLM p k := by
  rw [dkCLM_eq_bipartiteBwdCLM, dkStarCLM_def]
  exact adjoint_bipartiteBwdCLM _ _ _ _ _ _ _ _

/-- Hilbert-space adjoint identity $(d^{*k})^* = d^k$. -/
@[simp, grind =] theorem adjoint_dkStarCLM (p k : ℕ) [Fact p.Prime] :
    ContinuousLinearMap.adjoint (dkStarCLM p k) = dkCLM p k := by
  rw [dkStarCLM_def, dkCLM_eq_bipartiteBwdCLM]
  exact adjoint_bipartiteFwdCLM _ _ _ _ _ _ _ _

/-- Rank-$1$ Hilbert-space adjoint identity $d^* = d^*$. -/
@[simp, grind =] theorem adjoint_dCLM (p : ℕ) [Fact p.Prime] :
    ContinuousLinearMap.adjoint (dCLM p) = dStarCLM p := adjoint_dkCLM p 1

/-- Rank-$1$ Hilbert-space adjoint identity $(d^*)^* = d$. -/
@[simp, grind =] theorem adjoint_dStarCLM (p : ℕ) [Fact p.Prime] :
    ContinuousLinearMap.adjoint (dStarCLM p) = dCLM p := adjoint_dkStarCLM p 1

/-- Inner-product adjointness $\langle d^{*k} \nu_0, \nu_1 \rangle =
\langle \nu_0, d^k \nu_1 \rangle$. -/
theorem inner_dkStarCLM_eq (p k : ℕ) [Fact p.Prime]
    (ν₀ : DualMeasureL2X0 p) (ν₁ : DualMeasureL2Xk p k) :
    ⟪dkStarCLM p k ν₀, ν₁⟫_ℝ = ⟪ν₀, dkCLM p k ν₁⟫_ℝ := by
  rw [← adjoint_dkCLM p k, ContinuousLinearMap.adjoint_inner_left]

/-- $\Delta_0^{\mathbb{Z}_p^k} = d^k \circ d^{*k}$ is self-adjoint on $L^2(X_0, \mu_0)^*$. -/
theorem isSelfAdjoint_delta0KCLM (p k : ℕ) [Fact p.Prime] : IsSelfAdjoint (delta0KCLM p k) := by
  rw [delta0KCLM_def, dkCLM_eq_bipartiteBwdCLM, dkStarCLM_def]
  exact isSelfAdjoint_bipartiteBwd_comp_fwd _ _ _ _ _ _ _ _

/-- $\Delta_0 = d \circ d^*$ is self-adjoint on $L^2(X_0, \mu_0)^*$. -/
theorem isSelfAdjoint_delta0CLM (p : ℕ) [Fact p.Prime] : IsSelfAdjoint (delta0CLM p) :=
  isSelfAdjoint_delta0KCLM p 1

/-- The dual round-trip operator $d^{*k} \circ d^k$ is self-adjoint on $L^2(X_k, \mu_k)^*$. -/
theorem isSelfAdjoint_dkStar_comp_dk (p k : ℕ) [Fact p.Prime] :
    IsSelfAdjoint ((dkStarCLM p k).comp (dkCLM p k)) := by
  rw [dkStarCLM_def, dkCLM_eq_bipartiteBwdCLM]
  exact isSelfAdjoint_bipartiteFwd_comp_bwd _ _ _ _ _ _ _ _

/-- The rank-$1$ dual round-trip operator $d^* \circ d$ is self-adjoint on $L^2(X_1, \mu_1)^*$. -/
theorem isSelfAdjoint_dStar_comp_d (p : ℕ) [Fact p.Prime] :
    IsSelfAdjoint ((dStarCLM p).comp (dCLM p)) := isSelfAdjoint_dkStar_comp_dk p 1

private lemma tsum_bipartite_comp_of_summable_abs {p k : ℕ} [Fact p.Prime]
    {ν : X0 p → ℝ} (hν : Summable (fun G : X0 p ↦ |ν G|)) (G' : X0 p) :
    (∑' H : Xk p k, (∑' G : X0 p, ν G * probDkStar p k G H) * probDk p k H G') =
      ∑' G : X0 p, ν G * probDelta0K p k G G' := by
  let f : X0 p × Xk p k → ℝ := fun q ↦ ν q.1 * probDkStar p k q.1 q.2 * probDk p k q.2 G'
  have hrow : ∀ G : X0 p,
      HasSum (fun H : Xk p k ↦ |ν G| * probDkStar p k G H) |ν G| := fun G ↦ by
    simpa only [mul_one] using (hasSum_probDkStar_one (p := p) (k := k) G).mul_left |ν G|
  have hdom : Summable (fun q : X0 p × Xk p k ↦ |ν q.1| * probDkStar p k q.1 q.2) :=
    (summable_prod_of_nonneg fun q ↦
      mul_nonneg (abs_nonneg _) (probDkStar_nonneg q.1 q.2)).mpr
      ⟨fun G ↦ (hrow G).summable, hν.congr fun G ↦ ((hrow G).tsum_eq).symm⟩
  have hf : Summable f := hdom.of_norm_bounded fun ⟨G, H⟩ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (probDkStar_nonneg G H),
      abs_of_nonneg (probDk_nonneg H G')]
    exact mul_le_of_le_one_right
      (mul_nonneg (abs_nonneg _) (probDkStar_nonneg G H)) (probDk_le_one H G')
  calc
    (∑' H : Xk p k, (∑' G : X0 p, ν G * probDkStar p k G H) * probDk p k H G') =
        ∑' H : Xk p k, ∑' G : X0 p, f (G, H) := tsum_congr fun H ↦ (tsum_mul_right).symm
    _ = ∑' G : X0 p, ∑' H : Xk p k, f (G, H) := hf.tsum_comm
    _ = ∑' G : X0 p, ν G * probDelta0K p k G G' :=
      tsum_congr fun G ↦ by simp_rw [f, mul_assoc]; rw [tsum_mul_left, probDelta0K_def]

/-- Pointwise kernel formula $(\Delta_0^{\mathbb{Z}_p^k} \nu)(G') =
\sum_{G \in X_0} \nu(G) \Delta_0^{\mathbb{Z}_p^k}(G, G')$. -/
@[simp, grind =] lemma delta0KCLM_apply (p k : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2X0 p) (G' : X0 p) :
    delta0KCLM p k ν G' = ∑' G : X0 p, ν G * probDelta0K p k G G' := by
  rw [delta0KCLM_def, ContinuousLinearMap.comp_apply, dkCLM_apply]
  simp_rw [dkStarCLM_apply]
  exact tsum_bipartite_comp_of_summable_abs
    (dualMeasureL2_summable_abs_of_hasSum_one (hasSum_mu0_one p) ν).1 G'

/-- Pointwise kernel formula $(\Delta_0 \nu)(G') = \sum_{G \in X_0} \nu(G) \Delta_0(G, G')$. -/
@[simp, grind =] lemma delta0CLM_apply (p : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2X0 p) (G' : X0 p) :
    delta0CLM p ν G' = ∑' G : X0 p, ν G * probDelta0 p G G' := by
  simp only [delta0CLM_def, delta0KCLM_apply, probDelta0_apply]

/-- Realization of `delta0KCLM p k` as the reversible weighted-graph random walk operator on
$X_0$ with symmetric edge weights $\mu_0(G) \Delta_0^{\mathbb{Z}_p^k}(G, G')$. -/
theorem delta0KCLM_eq_weightedGraphWalkCLM (p k : ℕ) [Fact p.Prime] :
    delta0KCLM p k = weightedGraphWalkCLM (mu0 p) (fun _ ↦ mu0_pos _)
      (fun G G' ↦ mu0 p G * probDelta0K p k G G')
      (probDelta0K_edge_nonneg p k) (fun G G' ↦ probDelta0K_reversible G G')
      (hasSum_probDelta0K_edge p k) := by
  ext ν G'; rw [delta0KCLM_apply, weightedGraphWalkCLM_apply]
  exact tsum_congr fun G ↦ by
    rw [probDelta0K_reversible G' G, mul_div_cancel_left₀ _ (mu0_pos G).ne']

/-- Boundedness $\|d^{*k}\| \le 1$ (`\label{thm:boundedoperator}`, L5508). -/
theorem opNorm_dkStarCLM_le_one (p k : ℕ) [Fact p.Prime] : ‖dkStarCLM p k‖ ≤ 1 :=
  opNorm_bipartiteFwdCLM_le_one _ _ _ _ _ _ _ _

/-- Boundedness $\|d^k\| \le 1$ (`\label{thm:boundedoperator}`, L5508). -/
theorem opNorm_dkCLM_le_one (p k : ℕ) [Fact p.Prime] : ‖dkCLM p k‖ ≤ 1 :=
  opNorm_bipartiteFwdCLM_le_one _ _ _ _ _ _ _ _

/-- Boundedness $\|\Delta_0^{\mathbb{Z}_p^k}\| \le 1$ (`\label{thm:boundedoperator}`, L5508). -/
theorem opNorm_delta0KCLM_le_one (p k : ℕ) [Fact p.Prime] : ‖delta0KCLM p k‖ ≤ 1 := by
  rw [delta0KCLM_eq_weightedGraphWalkCLM]; exact opNorm_weightedGraphWalkCLM_le_one _ _ _ _ _ _

/-- Boundedness $\|\Delta_0\| \le 1$ (`\label{thm:boundedoperator}`, L5508). -/
theorem opNorm_delta0CLM_le_one (p : ℕ) [Fact p.Prime] : ‖delta0CLM p‖ ≤ 1 :=
  opNorm_delta0KCLM_le_one p 1

/-- The Cohen–Lenstra probability measure $\mu_0$ as a unit-norm element of $L^2(X_0, \mu_0)^*$. -/
noncomputable def stationaryMeasureX0 (p : ℕ) [Fact p.Prime] : DualMeasureL2X0 p :=
  stationaryMeasure (mu0 p) (fun _ ↦ mu0_pos _) (hasSum_mu0_one p)

lemma stationaryMeasureX0_def (p : ℕ) [Fact p.Prime] :
    stationaryMeasureX0 p =
      stationaryMeasure (mu0 p) (fun _ ↦ mu0_pos _) (hasSum_mu0_one p) := by rfl

@[simp, grind =] lemma stationaryMeasureX0_apply (p : ℕ) [Fact p.Prime] (G : X0 p) :
    stationaryMeasureX0 p G = mu0 p G := by rw [stationaryMeasureX0_def, stationaryMeasure_apply]

/-- Stationarity $\Delta_0^{\mathbb{Z}_p^k} \mu_0 = \mu_0$. -/
@[simp, grind =] theorem delta0KCLM_stationaryMeasureX0 (p k : ℕ) [Fact p.Prime] :
    delta0KCLM p k (stationaryMeasureX0 p) = stationaryMeasureX0 p := by
  rw [delta0KCLM_eq_weightedGraphWalkCLM, stationaryMeasureX0_def]
  exact weightedGraphWalkCLM_stationaryMeasure _ _ _ _ _ _ (hasSum_mu0_one p)

/-- Stationarity $\Delta_0 \mu_0 = \mu_0$. -/
@[simp, grind =] theorem delta0CLM_stationaryMeasureX0 (p : ℕ) [Fact p.Prime] :
    delta0CLM p (stationaryMeasureX0 p) = stationaryMeasureX0 p :=
  delta0KCLM_stationaryMeasureX0 p 1

/-- Exact operator norm $\|\Delta_0^{\mathbb{Z}_p^k}\| = 1$. -/
theorem opNorm_delta0KCLM_eq_one (p k : ℕ) [Fact p.Prime] : ‖delta0KCLM p k‖ = 1 := by
  rw [delta0KCLM_eq_weightedGraphWalkCLM]
  exact opNorm_weightedGraphWalkCLM_eq_one _ _ _ _ _ _ (hasSum_mu0_one p)

/-- Exact operator norm $\|\Delta_0\| = 1$. -/
theorem opNorm_delta0CLM_eq_one (p : ℕ) [Fact p.Prime] : ‖delta0CLM p‖ = 1 :=
  opNorm_delta0KCLM_eq_one p 1

private lemma tsum_finsuppSingle_mul {α : Type*} (a : α) (f : α → ℝ) :
    (∑' x : α, (Finsupp.single a (1 : ℝ) x) * f x) = f a := by
  classical
  have hfn : (fun x : α ↦ (Finsupp.single a (1 : ℝ) x) * f x) =
      fun x ↦ if a = x then f a else 0 := by
    ext x; rw [Finsupp.single_apply]; split_ifs with h <;> simp [h]
  rw [hfn]; exact tsum_ite_eq' a (fun _ ↦ f a)

/-- Action of $d^k$ on a point mass $\delta_H \in L^2(X_k, \mu_k)^*$. -/
@[grind =] theorem dkCLM_finsuppSingle (p k : ℕ) [Fact p.Prime] (H : Xk p k) (G : X0 p) :
    dkCLM p k (finsuppToDualMeasureL2 (muk p k) (fun _ ↦ muk_pos _) (Finsupp.single H 1)) G =
      probDk p k H G := by
  rw [dkCLM_apply]; simp_rw [SimpleGraph.finsuppToWeightedL2_apply]
  exact tsum_finsuppSingle_mul H (fun H' ↦ probDk p k H' G)

/-- Action of $d^{*k}$ on a point mass $\delta_G \in L^2(X_0, \mu_0)^*$. -/
@[grind =] theorem dkStarCLM_finsuppSingle (p k : ℕ) [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    dkStarCLM p k (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) (Finsupp.single G 1)) H =
      probDkStar p k G H := by
  rw [dkStarCLM_apply]; simp_rw [SimpleGraph.finsuppToWeightedL2_apply]
  exact tsum_finsuppSingle_mul G (fun G' ↦ probDkStar p k G' H)

/-- Action of $\Delta_0^{\mathbb{Z}_p^k}$ on a point mass $\delta_G \in L^2(X_0, \mu_0)^*$. -/
@[grind =] theorem delta0KCLM_finsuppSingle (p k : ℕ) [Fact p.Prime] (G G' : X0 p) :
    delta0KCLM p k (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) (Finsupp.single G 1)) G' =
      probDelta0K p k G G' := by
  rw [delta0KCLM_apply]; simp_rw [SimpleGraph.finsuppToWeightedL2_apply]
  exact tsum_finsuppSingle_mul G (fun G₁ ↦ probDelta0K p k G₁ G')

end HilbertBipartiteOperators

/-! ### 3. Bipartite $L^1$ Contractions and Compatibility with $L^2^* \hookrightarrow L^1$ -/

section L1Operators

/-- Forward $L^1$ Markov contraction $d^{*k} : L^1(X_0) \to L^1(X_k)$. -/
noncomputable def dkStarL1 (p k : ℕ) [Fact p.Prime] : MeasureL1 (X0 p) →L[ℝ] MeasureL1 (Xk p k) :=
  bipartiteFwdL1 (mu0 p) (fun _ ↦ mu0_pos _) (fun G H ↦ mu0 p G * probDkStar p k G H)
    (bipartiteEdge_nonneg p k) (hasSum_bipartiteEdge_left p k)

lemma dkStarL1_def (p k : ℕ) [Fact p.Prime] :
    dkStarL1 p k = bipartiteFwdL1 (mu0 p) (fun _ ↦ mu0_pos _)
      (fun G H ↦ mu0 p G * probDkStar p k G H) (bipartiteEdge_nonneg p k)
      (hasSum_bipartiteEdge_left p k) := by rfl

@[simp, grind =] lemma dkStarL1_apply (p k : ℕ) [Fact p.Prime]
    (ν : MeasureL1 (X0 p)) (H : Xk p k) :
    dkStarL1 p k ν H = ∑' G : X0 p, ν G * probDkStar p k G H := by
  rw [dkStarL1_def, bipartiteFwdL1_apply]
  exact tsum_congr fun G ↦ by rw [mul_div_cancel_left₀ _ (mu0_pos G).ne']

/-- Backward $L^1$ Markov contraction $d^k : L^1(X_k) \to L^1(X_0)$. -/
noncomputable def dkL1 (p k : ℕ) [Fact p.Prime] : MeasureL1 (Xk p k) →L[ℝ] MeasureL1 (X0 p) :=
  bipartiteFwdL1 (muk p k) (fun _ ↦ muk_pos _) (fun H G ↦ muk p k H * probDk p k H G)
    (bipartiteBwdEdge_nonneg p k) (hasSum_bipartiteBwdEdge_left p k)

lemma dkL1_def (p k : ℕ) [Fact p.Prime] :
    dkL1 p k = bipartiteFwdL1 (muk p k) (fun _ ↦ muk_pos _)
      (fun H G ↦ muk p k H * probDk p k H G) (bipartiteBwdEdge_nonneg p k)
      (hasSum_bipartiteBwdEdge_left p k) := by rfl

@[simp, grind =] lemma dkL1_apply (p k : ℕ) [Fact p.Prime]
    (ν : MeasureL1 (Xk p k)) (G : X0 p) :
    dkL1 p k ν G = ∑' H : Xk p k, ν H * probDk p k H G := by
  rw [dkL1_def, bipartiteFwdL1_apply]
  exact tsum_congr fun H ↦ by rw [mul_div_cancel_left₀ _ (muk_pos H).ne']

/-- Rank-$1$ forward $L^1$ Markov contraction $d^* : L^1(X_0) \to L^1(X_1)$. -/
noncomputable def dStarL1 (p : ℕ) [Fact p.Prime] :
    MeasureL1 (X0 p) →L[ℝ] MeasureL1 (Xk p 1) := dkStarL1 p 1

lemma dStarL1_def (p : ℕ) [Fact p.Prime] : dStarL1 p = dkStarL1 p 1 := by rfl

@[simp, grind =] lemma dStarL1_apply (p : ℕ) [Fact p.Prime]
    (ν : MeasureL1 (X0 p)) (H : Xk p 1) :
    dStarL1 p ν H = ∑' G : X0 p, ν G * probDStar p G H := by
  simp only [dStarL1_def, dkStarL1_apply, probDStar_apply]

/-- Rank-$1$ backward $L^1$ Markov contraction $d : L^1(X_1) \to L^1(X_0)$. -/
noncomputable def dL1 (p : ℕ) [Fact p.Prime] :
    MeasureL1 (Xk p 1) →L[ℝ] MeasureL1 (X0 p) := dkL1 p 1

lemma dL1_def (p : ℕ) [Fact p.Prime] : dL1 p = dkL1 p 1 := by rfl

@[simp, grind =] lemma dL1_apply (p : ℕ) [Fact p.Prime]
    (ν : MeasureL1 (Xk p 1)) (G : X0 p) :
    dL1 p ν G = ∑' H : Xk p 1, ν H * probD p H G := by
  simp only [dL1_def, dkL1_apply, probD_apply]

/-- Composite $L^1$ Markov operator $\Delta_0^{\mathbb{Z}_p^k} = d^k \circ d^{*k}$. -/
noncomputable def delta0KL1 (p k : ℕ) [Fact p.Prime] :
    MeasureL1 (X0 p) →L[ℝ] MeasureL1 (X0 p) := (dkL1 p k).comp (dkStarL1 p k)

lemma delta0KL1_def (p k : ℕ) [Fact p.Prime] :
    delta0KL1 p k = (dkL1 p k).comp (dkStarL1 p k) := by rfl

@[simp, grind =] lemma delta0KL1_apply (p k : ℕ) [Fact p.Prime]
    (ν : MeasureL1 (X0 p)) (G' : X0 p) :
    delta0KL1 p k ν G' = ∑' G : X0 p, ν G * probDelta0K p k G G' := by
  rw [delta0KL1_def, ContinuousLinearMap.comp_apply, dkL1_apply]
  simp_rw [dkStarL1_apply]
  exact tsum_bipartite_comp_of_summable_abs (measureL1_summable_abs ν) G'

/-- Rank-$1$ $L^1$ Markov operator $\Delta_0 = d \circ d^*$ on $L^1(X_0)$. -/
noncomputable def delta0L1 (p : ℕ) [Fact p.Prime] :
    MeasureL1 (X0 p) →L[ℝ] MeasureL1 (X0 p) := delta0KL1 p 1

lemma delta0L1_def (p : ℕ) [Fact p.Prime] : delta0L1 p = delta0KL1 p 1 := by rfl

@[simp, grind =] lemma delta0L1_apply (p : ℕ) [Fact p.Prime]
    (ν : MeasureL1 (X0 p)) (G' : X0 p) :
    delta0L1 p ν G' = ∑' G : X0 p, ν G * probDelta0 p G G' := by
  simp only [delta0L1_def, delta0KL1_apply, probDelta0_apply]

/-- $L^1$ contraction bound $\|d^{*k}\|_{L^1 \to L^1} \le 1$. -/
theorem opNorm_dkStarL1_le_one (p k : ℕ) [Fact p.Prime] : ‖dkStarL1 p k‖ ≤ 1 :=
  opNorm_bipartiteFwdL1_le_one _ _ _ _ _

/-- $L^1$ contraction bound $\|d^k\|_{L^1 \to L^1} \le 1$. -/
theorem opNorm_dkL1_le_one (p k : ℕ) [Fact p.Prime] : ‖dkL1 p k‖ ≤ 1 :=
  opNorm_bipartiteFwdL1_le_one _ _ _ _ _

/-- $L^1$ contraction bound $\|\Delta_0^{\mathbb{Z}_p^k}\|_{L^1 \to L^1} \le 1$. -/
theorem opNorm_delta0KL1_le_one (p k : ℕ) [Fact p.Prime] : ‖delta0KL1 p k‖ ≤ 1 := by
  calc ‖delta0KL1 p k‖ ≤ ‖dkL1 p k‖ * ‖dkStarL1 p k‖ := (dkL1 p k).opNorm_comp_le (dkStarL1 p k)
    _ ≤ 1 * 1 := mul_le_mul (opNorm_dkL1_le_one p k) (opNorm_dkStarL1_le_one p k)
      (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- $L^1$ contraction bound $\|\Delta_0\|_{L^1 \to L^1} \le 1$. -/
theorem opNorm_delta0L1_le_one (p : ℕ) [Fact p.Prime] : ‖delta0L1 p‖ ≤ 1 :=
  opNorm_delta0KL1_le_one p 1

/-- Action of $d^k$ on a point mass $\delta_H \in L^1(X_k)$. -/
@[grind =] theorem dkL1_finsuppSingle (p k : ℕ) [Fact p.Prime] (H : Xk p k) (G : X0 p) :
    dkL1 p k (finsuppToMeasureL1 (Xk p k) (Finsupp.single H 1)) G = probDk p k H G := by
  rw [dkL1_apply]; simp_rw [finsuppToMeasureL1_apply]
  exact tsum_finsuppSingle_mul H (fun H' ↦ probDk p k H' G)

/-- Action of $\Delta_0^{\mathbb{Z}_p^k}$ on a point mass $\delta_G \in L^1(X_0)$. -/
@[grind =] theorem delta0KL1_finsuppSingle (p k : ℕ) [Fact p.Prime] (G G' : X0 p) :
    delta0KL1 p k (finsuppToMeasureL1 (X0 p) (Finsupp.single G 1)) G' = probDelta0K p k G G' := by
  rw [delta0KL1_apply]; simp_rw [finsuppToMeasureL1_apply]
  exact tsum_finsuppSingle_mul G (fun G₁ ↦ probDelta0K p k G₁ G')

/-- Compatibility of `dkStarL1` and `dkStarCLM` under $L^2^* \hookrightarrow L^1$. -/
theorem dkStarL1_comp_dualMeasureL2ToL1 (p k : ℕ) [Fact p.Prime] :
    (dkStarL1 p k).comp (dualMeasureL2ToL1X0 p) =
      (dualMeasureL2ToL1Xk p k).comp (dkStarCLM p k) := by ext ν H; simp

/-- Compatibility of `dkL1` and `dkCLM` under $L^2^* \hookrightarrow L^1$. -/
theorem dkL1_comp_dualMeasureL2ToL1 (p k : ℕ) [Fact p.Prime] :
    (dkL1 p k).comp (dualMeasureL2ToL1Xk p k) =
      (dualMeasureL2ToL1X0 p).comp (dkCLM p k) := by ext ν G; simp

/-- Compatibility of `delta0KL1` and `delta0KCLM` under $L^2^* \hookrightarrow L^1$. -/
theorem delta0KL1_comp_dualMeasureL2ToL1 (p k : ℕ) [Fact p.Prime] :
    (delta0KL1 p k).comp (dualMeasureL2ToL1X0 p) =
      (dualMeasureL2ToL1X0 p).comp (delta0KCLM p k) := by ext ν G'; simp

/-- Compatibility of `delta0L1` and `delta0CLM` under $L^2^* \hookrightarrow L^1$. -/
theorem delta0L1_comp_dualMeasureL2ToL1 (p : ℕ) [Fact p.Prime] :
    (delta0L1 p).comp (dualMeasureL2ToL1X0 p) =
      (dualMeasureL2ToL1X0 p).comp (delta0CLM p) := delta0KL1_comp_dualMeasureL2ToL1 p 1

end L1Operators

/-! ### 4. Operator-Level Composability (`thm:composability`, `cor:composability`) -/

section OperatorComposability

private lemma tsum_delta0K_comp_of_summable_abs {p : ℕ} [Fact p.Prime] (k l : ℕ)
    {ν : X0 p → ℝ} (hν : Summable (fun G : X0 p ↦ |ν G|)) (G' : X0 p) :
    (∑' G₁ : X0 p, (∑' G : X0 p, ν G * probDelta0K p l G G₁) * probDelta0K p k G₁ G') =
      ∑' G : X0 p, ν G * probDelta0K p (k + l) G G' := by
  let f : X0 p × X0 p → ℝ := fun q ↦ ν q.1 * probDelta0K p l q.1 q.2 * probDelta0K p k q.2 G'
  have hrow : ∀ G : X0 p,
      HasSum (fun G₁ : X0 p ↦ |ν G| * probDelta0K p l G G₁) |ν G| := fun G ↦ by
    simpa only [mul_one] using (hasSum_probDelta0K_one (p := p) (k := l) G).mul_left |ν G|
  have hdom : Summable (fun q : X0 p × X0 p ↦ |ν q.1| * probDelta0K p l q.1 q.2) :=
    (summable_prod_of_nonneg fun q ↦
      mul_nonneg (abs_nonneg _) (probDelta0K_nonneg q.1 q.2)).mpr
      ⟨fun G ↦ (hrow G).summable, hν.congr fun G ↦ ((hrow G).tsum_eq).symm⟩
  have hf : Summable f := hdom.of_norm_bounded fun ⟨G, G₁⟩ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (probDelta0K_nonneg G G₁),
      abs_of_nonneg (probDelta0K_nonneg G₁ G')]
    exact mul_le_of_le_one_right
      (mul_nonneg (abs_nonneg _) (probDelta0K_nonneg G G₁)) (probDelta0K_le_one G₁ G')
  calc
    (∑' G₁ : X0 p, (∑' G : X0 p, ν G * probDelta0K p l G G₁) * probDelta0K p k G₁ G') =
        ∑' G₁ : X0 p, ∑' G : X0 p, f (G, G₁) := tsum_congr fun G₁ ↦ (tsum_mul_right).symm
    _ = ∑' G : X0 p, ∑' G₁ : X0 p, f (G, G₁) := hf.tsum_comm
    _ = ∑' G : X0 p, ν G * probDelta0K p (k + l) G G' :=
      tsum_congr fun G ↦ by
        simp_rw [f, mul_assoc]; rw [tsum_mul_left, probDelta0K_comp l k G G', Nat.add_comm l k]

/-- At $k = 0$, $\Delta_0^{\mathbb{Z}_p^0} = \mathrm{id}$ on $L^2(X_0, \mu_0)^*$. -/
theorem delta0KCLM_zero (p : ℕ) [Fact p.Prime] :
    delta0KCLM p 0 = ContinuousLinearMap.id ℝ (DualMeasureL2X0 p) := by
  ext ν G'; rw [delta0KCLM_apply, ContinuousLinearMap.id_apply]
  have hfn : (fun G : X0 p ↦ ν G * probDelta0K p 0 G G') =
      fun G ↦ if G = G' then ν G' else 0 := by
    ext G; rw [probDelta0K_zero]; split_ifs with h <;> simp [h]
  rw [hfn]; exact tsum_ite_eq G' (fun _ ↦ ν G')

/-- **Theorem 2.14 (`\label{thm:composability}`, L3165)**:
$\Delta_0^{\mathbb{Z}_p^k} \circ \Delta_0^{\mathbb{Z}_p^l} = \Delta_0^{\mathbb{Z}_p^{k+l}}$ on
$L^2(X_0, \mu_0)^*$. -/
theorem delta0KCLM_comp (p k l : ℕ) [Fact p.Prime] :
    (delta0KCLM p k).comp (delta0KCLM p l) = delta0KCLM p (k + l) := by
  ext ν G'; rw [ContinuousLinearMap.comp_apply, delta0KCLM_apply, delta0KCLM_apply]
  simp_rw [delta0KCLM_apply]
  exact tsum_delta0K_comp_of_summable_abs k l
    (dualMeasureL2_summable_abs_of_hasSum_one (hasSum_mu0_one p) ν).1 G'

/-- **Corollary (`\label{cor:composability}`, L3172)**:
$\Delta_0^k = \Delta_0^{\mathbb{Z}_p^k}$ on $L^2(X_0, \mu_0)^*$. -/
theorem pow_delta0CLM (p k : ℕ) [Fact p.Prime] : (delta0CLM p) ^ k = delta0KCLM p k := by
  induction k with
  | zero => rw [pow_zero]; exact (delta0KCLM_zero p).symm
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih, delta0CLM_def, delta0KCLM_comp,
      Nat.add_comm 1 k]

/-- At $k = 0$, $\Delta_0^{\mathbb{Z}_p^0} = \mathrm{id}$ on $L^1(X_0)$. -/
theorem delta0KL1_zero (p : ℕ) [Fact p.Prime] :
    delta0KL1 p 0 = ContinuousLinearMap.id ℝ (MeasureL1 (X0 p)) := by
  ext ν G'; rw [delta0KL1_apply, ContinuousLinearMap.id_apply]
  have hfn : (fun G : X0 p ↦ ν G * probDelta0K p 0 G G') =
      fun G ↦ if G = G' then ν G' else 0 := by
    ext G; rw [probDelta0K_zero]; split_ifs with h <;> simp [h]
  rw [hfn]; exact tsum_ite_eq G' (fun _ ↦ ν G')

/-- **Theorem 2.14 (`\label{thm:composability}`, L3165)**:
$\Delta_0^{\mathbb{Z}_p^k} \circ \Delta_0^{\mathbb{Z}_p^l} = \Delta_0^{\mathbb{Z}_p^{k+l}}$ on
$L^1(X_0)$. -/
theorem delta0KL1_comp (p k l : ℕ) [Fact p.Prime] :
    (delta0KL1 p k).comp (delta0KL1 p l) = delta0KL1 p (k + l) := by
  ext ν G'; rw [ContinuousLinearMap.comp_apply, delta0KL1_apply, delta0KL1_apply]
  simp_rw [delta0KL1_apply]
  exact tsum_delta0K_comp_of_summable_abs k l (measureL1_summable_abs ν) G'

/-- **Corollary (`\label{cor:composability}`, L3172)**:
$\Delta_0^k = \Delta_0^{\mathbb{Z}_p^k}$ on $L^1(X_0)$. -/
theorem pow_delta0L1 (p k : ℕ) [Fact p.Prime] : (delta0L1 p) ^ k = delta0KL1 p k := by
  induction k with
  | zero => rw [pow_zero]; exact (delta0KL1_zero p).symm
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih, delta0L1_def, delta0KL1_comp,
      Nat.add_comm 1 k]

end OperatorComposability

/-! ### 5. Weighted Bipartite Graph Random Walk Operator on $X_0 \oplus X_k$ -/

section WeightedBipartiteWalk

private lemma tsum_sum_type {α β : Type*} {f : α ⊕ β → ℝ} (hsum : Summable f) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + ∑' b : β, f (Sum.inr b) :=
  ((hsum.comp_injective Sum.inl_injective).hasSum.sum
    (hsum.comp_injective Sum.inr_injective).hasSum).tsum_eq

/-- Normalized stationary probability weight $\frac{1}{2}(\mu_0 \sqcup \mu_k)$ on
$X_0 \oplus X_k$. -/
noncomputable def bipartiteWalkWeight (p k : ℕ) [Fact p.Prime] (x : X0 p ⊕ Xk p k) : ℝ :=
  (1 / 2 : ℝ) * bipartiteSumWeight (mu0 p) (muk p k) x

lemma bipartiteWalkWeight_def (p k : ℕ) [Fact p.Prime] :
    bipartiteWalkWeight p k =
      fun x : X0 p ⊕ Xk p k ↦ (1 / 2 : ℝ) * bipartiteSumWeight (mu0 p) (muk p k) x := by rfl

@[simp, grind =] lemma bipartiteWalkWeight_apply_inl (p k : ℕ) [Fact p.Prime] (G : X0 p) :
    bipartiteWalkWeight p k (Sum.inl G) = (1 / 2 : ℝ) * mu0 p G := by
  simp [bipartiteWalkWeight_def]

@[simp, grind =] lemma bipartiteWalkWeight_apply_inr (p k : ℕ) [Fact p.Prime] (H : Xk p k) :
    bipartiteWalkWeight p k (Sum.inr H) = (1 / 2 : ℝ) * muk p k H := by
  simp [bipartiteWalkWeight_def]

/-- Positivity of `bipartiteWalkWeight p k`. -/
theorem bipartiteWalkWeight_pos (p k : ℕ) [Fact p.Prime] (x : X0 p ⊕ Xk p k) :
    0 < bipartiteWalkWeight p k x := by
  cases x with
  | inl G => rw [bipartiteWalkWeight_apply_inl]; exact mul_pos (by norm_num) (mu0_pos G)
  | inr H => rw [bipartiteWalkWeight_apply_inr]; exact mul_pos (by norm_num) (muk_pos H)

/-- Total mass normalization $\sum_{x \in X_0 \oplus X_k} w(x) = 1$. -/
theorem hasSum_bipartiteWalkWeight_one (p k : ℕ) [Fact p.Prime] :
    HasSum (bipartiteWalkWeight p k) 1 := by
  have h1 : HasSum (bipartiteWalkWeight p k ∘ Sum.inl) (1 / 2 : ℝ) :=
    (by simpa only [mul_one] using (hasSum_mu0_one p).mul_left (1 / 2 : ℝ) :
      HasSum (fun G : X0 p ↦ (1 / 2 : ℝ) * mu0 p G) (1 / 2 : ℝ)).congr_fun
      fun G ↦ bipartiteWalkWeight_apply_inl p k G
  have h2 : HasSum (bipartiteWalkWeight p k ∘ Sum.inr) (1 / 2 : ℝ) :=
    (by simpa only [mul_one] using (hasSum_muk_one p k).mul_left (1 / 2 : ℝ) :
      HasSum (fun H : Xk p k ↦ (1 / 2 : ℝ) * muk p k H) (1 / 2 : ℝ)).congr_fun
      fun H ↦ bipartiteWalkWeight_apply_inr p k H
  convert h1.sum h2; norm_num

/-- Symmetric edge weight on $X_0 \oplus X_k$ induced by $(d^{*k}, d^k)$. -/
noncomputable def bipartiteWalkEdgeWeight (p k : ℕ) [Fact p.Prime] (x y : X0 p ⊕ Xk p k) : ℝ :=
  bipartiteWalkWeight p k x * bipartiteSumTransProb (probDkStar p k) (probDk p k) x y

lemma bipartiteWalkEdgeWeight_def (p k : ℕ) [Fact p.Prime] (x y : X0 p ⊕ Xk p k) :
    bipartiteWalkEdgeWeight p k x y =
      bipartiteWalkWeight p k x * bipartiteSumTransProb (probDkStar p k) (probDk p k) x y := by rfl

@[simp, grind =] lemma bipartiteWalkEdgeWeight_apply_inl_inr (p k : ℕ) [Fact p.Prime]
    (G : X0 p) (H : Xk p k) :
    bipartiteWalkEdgeWeight p k (Sum.inl G) (Sum.inr H) =
      (1 / 2 : ℝ) * mu0 p G * probDkStar p k G H := by simp [bipartiteWalkEdgeWeight_def, mul_assoc]

@[simp, grind =] lemma bipartiteWalkEdgeWeight_apply_inr_inl (p k : ℕ) [Fact p.Prime]
    (H : Xk p k) (G : X0 p) :
    bipartiteWalkEdgeWeight p k (Sum.inr H) (Sum.inl G) =
      (1 / 2 : ℝ) * muk p k H * probDk p k H G := by simp [bipartiteWalkEdgeWeight_def, mul_assoc]

@[simp, grind =] lemma bipartiteWalkEdgeWeight_apply_inl_inl (p k : ℕ) [Fact p.Prime]
    (G G' : X0 p) : bipartiteWalkEdgeWeight p k (Sum.inl G) (Sum.inl G') = 0 := by
  simp [bipartiteWalkEdgeWeight_def]

@[simp, grind =] lemma bipartiteWalkEdgeWeight_apply_inr_inr (p k : ℕ) [Fact p.Prime]
    (H H' : Xk p k) : bipartiteWalkEdgeWeight p k (Sum.inr H) (Sum.inr H') = 0 := by
  simp [bipartiteWalkEdgeWeight_def]

/-- Nonnegativity of `bipartiteWalkEdgeWeight p k`. -/
theorem bipartiteWalkEdgeWeight_nonneg (p k : ℕ) [Fact p.Prime] (x y : X0 p ⊕ Xk p k) :
    0 ≤ bipartiteWalkEdgeWeight p k x y := by
  cases x <;> cases y <;> simp only [bipartiteWalkEdgeWeight_apply_inl_inl,
    bipartiteWalkEdgeWeight_apply_inl_inr, bipartiteWalkEdgeWeight_apply_inr_inl,
    bipartiteWalkEdgeWeight_apply_inr_inr, le_refl]
  · exact mul_nonneg (mul_nonneg (by norm_num) (mu0_pos _).le) (probDkStar_nonneg _ _)
  · exact mul_nonneg (mul_nonneg (by norm_num) (muk_pos _).le) (probDk_nonneg _ _)

/-- Symmetry of `bipartiteWalkEdgeWeight p k`. -/
theorem bipartiteWalkEdgeWeight_symm (p k : ℕ) [Fact p.Prime] (x y : X0 p ⊕ Xk p k) :
    bipartiteWalkEdgeWeight p k x y = bipartiteWalkEdgeWeight p k y x := by
  simp only [bipartiteWalkEdgeWeight_def, bipartiteWalkWeight, mul_assoc,
    bipartiteSumReversible_dk_dkStar p k x y]

/-- Vertex-marginal sum $\sum_{y \in X_0 \oplus X_k} \rho(x, y) = w(x)$. -/
theorem hasSum_bipartiteWalkEdgeWeight (p k : ℕ) [Fact p.Prime] (x : X0 p ⊕ Xk p k) :
    HasSum (fun y : X0 p ⊕ Xk p k ↦ bipartiteWalkEdgeWeight p k x y)
      (bipartiteWalkWeight p k x) := by
  cases x with
  | inl G =>
    rw [bipartiteWalkWeight_apply_inl]
    have h1 : HasSum ((fun y ↦ bipartiteWalkEdgeWeight p k (Sum.inl G) y) ∘ Sum.inl) 0 :=
      hasSum_zero.congr_fun fun G' ↦ bipartiteWalkEdgeWeight_apply_inl_inl p k G G'
    have h2 : HasSum ((fun y ↦ bipartiteWalkEdgeWeight p k (Sum.inl G) y) ∘ Sum.inr)
        ((1 / 2 : ℝ) * mu0 p G) :=
      (by simpa only [mul_assoc, mul_one] using
        (hasSum_probDkStar_one (p := p) (k := k) G).mul_left ((1 / 2 : ℝ) * mu0 p G) :
        HasSum (fun H : Xk p k ↦ (1 / 2 : ℝ) * mu0 p G * probDkStar p k G H)
          ((1 / 2 : ℝ) * mu0 p G)).congr_fun
        fun H ↦ bipartiteWalkEdgeWeight_apply_inl_inr p k G H
    convert h1.sum h2; rw [zero_add]
  | inr H =>
    rw [bipartiteWalkWeight_apply_inr]
    have h1 : HasSum ((fun y ↦ bipartiteWalkEdgeWeight p k (Sum.inr H) y) ∘ Sum.inl)
        ((1 / 2 : ℝ) * muk p k H) :=
      (by simpa only [mul_assoc, mul_one] using
        (hasSum_probDk_one H).mul_left ((1 / 2 : ℝ) * muk p k H) :
        HasSum (fun G : X0 p ↦ (1 / 2 : ℝ) * muk p k H * probDk p k H G)
          ((1 / 2 : ℝ) * muk p k H)).congr_fun
        fun G ↦ bipartiteWalkEdgeWeight_apply_inr_inl p k H G
    have h2 : HasSum ((fun y ↦ bipartiteWalkEdgeWeight p k (Sum.inr H) y) ∘ Sum.inr) 0 :=
      hasSum_zero.congr_fun fun H' ↦ bipartiteWalkEdgeWeight_apply_inr_inr p k H H'
    convert h1.sum h2; rw [add_zero]

/-- Weighted bipartite graph random walk operator on $L^2(X_0 \oplus X_k, w)^*$
(`cor:weightedgraph:intro` L1008, `cor:weightedgraph` L1805). -/
noncomputable def bipartiteWalkCLM (p k : ℕ) [Fact p.Prime] :
    DualMeasureL2 (bipartiteWalkWeight p k) (bipartiteWalkWeight_pos p k) →L[ℝ]
      DualMeasureL2 (bipartiteWalkWeight p k) (bipartiteWalkWeight_pos p k) :=
  weightedGraphWalkCLM (bipartiteWalkWeight p k) (bipartiteWalkWeight_pos p k)
    (bipartiteWalkEdgeWeight p k) (bipartiteWalkEdgeWeight_nonneg p k)
    (bipartiteWalkEdgeWeight_symm p k) (hasSum_bipartiteWalkEdgeWeight p k)

lemma bipartiteWalkCLM_def (p k : ℕ) [Fact p.Prime] :
    bipartiteWalkCLM p k = weightedGraphWalkCLM (bipartiteWalkWeight p k)
      (bipartiteWalkWeight_pos p k) (bipartiteWalkEdgeWeight p k)
      (bipartiteWalkEdgeWeight_nonneg p k) (bipartiteWalkEdgeWeight_symm p k)
      (hasSum_bipartiteWalkEdgeWeight p k) := by rfl

/-- Self-adjointness of `bipartiteWalkCLM` on $L^2(X_0 \oplus X_k, w)^*$. -/
theorem isSelfAdjoint_bipartiteWalkCLM (p k : ℕ) [Fact p.Prime] :
    IsSelfAdjoint (bipartiteWalkCLM p k) := isSelfAdjoint_weightedGraphWalkCLM _ _ _ _ _ _

/-- Contraction bound $\|W_{X_0 \oplus X_k}\| \le 1$. -/
theorem opNorm_bipartiteWalkCLM_le_one (p k : ℕ) [Fact p.Prime] :
    ‖bipartiteWalkCLM p k‖ ≤ 1 := opNorm_weightedGraphWalkCLM_le_one _ _ _ _ _ _

/-- Exact operator norm $\|W_{X_0 \oplus X_k}\| = 1$. -/
theorem opNorm_bipartiteWalkCLM_eq_one (p k : ℕ) [Fact p.Prime] :
    ‖bipartiteWalkCLM p k‖ = 1 :=
  opNorm_weightedGraphWalkCLM_eq_one _ _ _ _ _ _ (hasSum_bipartiteWalkWeight_one p k)

/-- Pointwise evaluation of `bipartiteWalkCLM` at $G \in X_0$ matches $d^k$. -/
@[simp, grind =] theorem bipartiteWalkCLM_apply_inl (p k : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2 (bipartiteWalkWeight p k) (bipartiteWalkWeight_pos p k)) (G : X0 p) :
    bipartiteWalkCLM p k ν (Sum.inl G) = ∑' H : Xk p k, ν (Sum.inr H) * probDk p k H G := by
  rw [bipartiteWalkCLM_def, weightedGraphWalkCLM_apply]
  have hsum := summable_bipartiteBwd (bipartiteWalkWeight p k) (bipartiteWalkWeight p k)
    (bipartiteWalkWeight_pos p k) (bipartiteWalkEdgeWeight p k)
    (bipartiteWalkEdgeWeight_nonneg p k) (hasSum_bipartiteWalkEdgeWeight p k)
    (fun y ↦ (funext fun x ↦ bipartiteWalkEdgeWeight_symm p k y x) ▸
      hasSum_bipartiteWalkEdgeWeight p k y) ν (Sum.inl G)
  rw [tsum_sum_type hsum]
  have hz : (∑' G' : X0 p, ν (Sum.inl G') * (bipartiteWalkEdgeWeight p k (Sum.inl G)
      (Sum.inl G') / bipartiteWalkWeight p k (Sum.inl G'))) = 0 := by simp
  rw [hz, zero_add]
  refine tsum_congr fun H ↦ ?_
  rw [bipartiteWalkEdgeWeight_symm p k (Sum.inl G) (Sum.inr H), bipartiteWalkEdgeWeight_def,
    bipartiteSumTransProb_inr_inl,
    mul_div_cancel_left₀ _ (bipartiteWalkWeight_pos p k (Sum.inr H)).ne']

/-- Pointwise evaluation of `bipartiteWalkCLM` at $H \in X_k$ matches $d^{*k}$. -/
@[simp, grind =] theorem bipartiteWalkCLM_apply_inr (p k : ℕ) [Fact p.Prime]
    (ν : DualMeasureL2 (bipartiteWalkWeight p k) (bipartiteWalkWeight_pos p k)) (H : Xk p k) :
    bipartiteWalkCLM p k ν (Sum.inr H) = ∑' G : X0 p, ν (Sum.inl G) * probDkStar p k G H := by
  rw [bipartiteWalkCLM_def, weightedGraphWalkCLM_apply]
  have hsum := summable_bipartiteBwd (bipartiteWalkWeight p k) (bipartiteWalkWeight p k)
    (bipartiteWalkWeight_pos p k) (bipartiteWalkEdgeWeight p k)
    (bipartiteWalkEdgeWeight_nonneg p k) (hasSum_bipartiteWalkEdgeWeight p k)
    (fun y ↦ (funext fun x ↦ bipartiteWalkEdgeWeight_symm p k y x) ▸
      hasSum_bipartiteWalkEdgeWeight p k y) ν (Sum.inr H)
  rw [tsum_sum_type hsum]
  have hz : (∑' H' : Xk p k, ν (Sum.inr H') * (bipartiteWalkEdgeWeight p k (Sum.inr H)
      (Sum.inr H') / bipartiteWalkWeight p k (Sum.inr H'))) = 0 := by simp
  rw [hz, add_zero]
  refine tsum_congr fun G ↦ ?_
  rw [bipartiteWalkEdgeWeight_symm p k (Sum.inr H) (Sum.inl G), bipartiteWalkEdgeWeight_def,
    bipartiteSumTransProb_inl_inr,
    mul_div_cancel_left₀ _ (bipartiteWalkWeight_pos p k (Sum.inl G)).ne']

end WeightedBipartiteWalk

end Papers.arxiv_2408_06492
