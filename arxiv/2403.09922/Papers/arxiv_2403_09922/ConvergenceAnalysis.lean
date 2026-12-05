module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import Papers.arxiv_2403_09922.FejerConvergence
public import Papers.arxiv_2403_09922.ProximalAlgorithm
public import Papers.arxiv_2403_09922.PseudoconvexGeometry

import Papers.arxiv_2403_09922.FritzJohnOptimality
import Papers.arxiv_2403_09922.SubdifferentialCalculus

/-!
# Convergence Analysis of the Refined Vectorial Proximal Point Algorithm

Formalization of the main convergence theorems for G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal Algorithm for Nonconvex
Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Section 4 (`main.tex` lines 471–638):

- **Section 4.1 (`\label{maintheorem}`, Theorem 5)**: Pareto criticality of cluster points in the
  general locally Lipschitz nonconvex regime
  (`isMordukhovichParetoCritical_of_clusterPt_proximalSeq` for strong cluster points in complete
  real Hilbert spaces and
  `isMordukhovichParetoCritical_of_clusterPt_toWeakSpace_of_finiteDimensional`
  for weak cluster points in finite dimensions).
- **Section 4.2 (Theorem 6, Steps 1–5)**: Under `ℝ^m_+`-completeness (`IsParetoCompleteOn`) and
  Mordukhovich pseudoconvexity (`IsMordukhovichPseudoconvexVec`), every trajectory `x` generated
  by the refined vectorial PPA (`IsProximalAlgorithmSeq`) converges weakly in any complete real
  Hilbert space (and strongly in finite dimensions or under relative-ball / strong-cluster
  regularity) to a unique point `xHat ∈ paretoLowerSet Ω F x` with `‖x (k + 1) - x k‖ → 0`,
  where `xHat` is unconditionally both Mordukhovich Pareto critical and weakly Pareto efficient
  for `F` on `Ω`.

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Pareto lower-bound set**: `paretoLowerSet`, `paretoLowerSet_def`, `mem_paretoLowerSet_iff`,
  `paretoLowerSet_subset`, `paretoLowerSet_subset_improveSet`,
  `nonempty_paretoLowerSet_of_isParetoCompleteOn`.
- **Section 4.1 — Locally Lipschitz convergence (Theorem 5, `\label{maintheorem}`)**:
  `isMordukhovichParetoCritical_of_clusterPt_proximalSeq`,
  `isMordukhovichParetoCritical_of_clusterPt_proximalSeq_of_pos`,
  `isMordukhovichParetoCritical_of_clusterPt_proximalSeq_of_norm_eq_one`,
  `IsProximalAlgorithmSeq.isMordukhovichParetoCritical_of_clusterPt`,
  `isMordukhovichParetoCritical_of_clusterPt_toWeakSpace_of_finiteDimensional`,
  `IsProximalAlgorithmSeq.isMordukhovichParetoCritical_of_clusterPt_toWeakSpace_*`.
- **Section 4.2 — Pseudoconvexity convergence (Theorem 6, Steps 1–5)**:
  `isMordukhovichParetoCritical_of_isWeaklyEfficient`,
  `IsMordukhovichPseudoconvexVec.isWeaklyEfficient_of_isMordukhovichParetoCritical`,
  `proximal_step_norm_sub_sq_eq_of_kkt`,
  `proximal_step_norm_sub_succ_sq_le_of_pseudoconvex`,
  `proximalSeq_isFejerMonotone_of_pseudoconvex`,
  `IsMordukhovichPseudoconvexVec.mem_paretoLowerSet_of_clusterPt_toWeakSpace`,
  `proximalSeq_tendsto_toWeakSpace_and_norm_sub_zero_of_pseudoconvex`,
  `proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient`,
  `proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient_of_norm_eq_one`,
  `proximalSeq_tendsto_and_isWeaklyEfficient_of_finiteDimensional`,
  `proximalSeq_tendsto_and_isWeaklyEfficient_of_inter_ball`,
  `proximalSeq_tendsto_and_isWeaklyEfficient_of_clusterPt`.

## Source correspondence

- `main.tex` lines 486–545 (`\label{maintheorem}`, Theorem 5):
  `isMordukhovichParetoCritical_of_clusterPt_proximalSeq`,
  `isMordukhovichParetoCritical_of_clusterPt_toWeakSpace_of_finiteDimensional`.
- `main.tex` lines 592–638 (Theorem 6, Steps 1–5):
  `paretoLowerSet`, `proximal_step_norm_sub_sq_eq_of_kkt`,
  `proximalSeq_isFejerMonotone_of_pseudoconvex`,
  `IsMordukhovichPseudoconvexVec.mem_paretoLowerSet_of_clusterPt_toWeakSpace`,
  `proximalSeq_tendsto_toWeakSpace_and_norm_sub_zero_of_pseudoconvex`,
  `proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient`,
  `proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient_of_norm_eq_one`,
  `proximalSeq_tendsto_and_isWeaklyEfficient_of_finiteDimensional`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Metric Set Topology Multiobjective VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal Pointwise

private lemma continuous_toWeakSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Continuous (toWeakSpace ℝ H) :=
  WeakBilin.continuous_of_continuous_eval _ fun f ↦ f.continuous

private lemma tendsto_finset_sum_nhds {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) {f : α → ℕ → E} {a : α → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Pareto lower-bound set `E` and `ℝ^m_+`-completeness -/

section ParetoLowerSet

/-- The Pareto lower-bound set `E := {z ∈ Ω | ∀ k, F z ≤ F (x k)}` along a trajectory `x`
(`main.tex` line 599). -/
def paretoLowerSet {U ι : Type*} (Ω : Set U) (F : U → ι → ℝ) (x : ℕ → U) : Set U :=
  {z ∈ Ω | ∀ k : ℕ, F z ≤ F (x k)}

theorem paretoLowerSet_def {U ι : Type*} (Ω : Set U) (F : U → ι → ℝ) (x : ℕ → U) :
    paretoLowerSet Ω F x = {z ∈ Ω | ∀ k : ℕ, F z ≤ F (x k)} := rfl

@[simp, grind =]
theorem mem_paretoLowerSet_iff {U ι : Type*} {Ω : Set U} {F : U → ι → ℝ} {x : ℕ → U} {z : U} :
    z ∈ paretoLowerSet Ω F x ↔ z ∈ Ω ∧ ∀ k : ℕ, F z ≤ F (x k) := Iff.rfl

/-- Every point of `paretoLowerSet Ω F x` belongs to `Ω`. -/
theorem paretoLowerSet_subset {U ι : Type*} (Ω : Set U) (F : U → ι → ℝ) (x : ℕ → U) :
    paretoLowerSet Ω F x ⊆ Ω := fun _ hz ↦ hz.1

/-- Every point of `paretoLowerSet Ω F x` belongs to `improveSet Ω F (x k)` for all `k`. -/
theorem paretoLowerSet_subset_improveSet {U ι : Type*} (Ω : Set U) (F : U → ι → ℝ) (x : ℕ → U)
    (k : ℕ) : paretoLowerSet Ω F x ⊆ improveSet Ω F (x k) :=
  fun _ hz ↦ ⟨hz.1, hz.2 k⟩

/-- Under `IsParetoCompleteOn Ω F (x 0)`, `paretoLowerSet Ω F x` is nonempty whenever `x` is
feasible and objective-nonincreasing. -/
theorem nonempty_paretoLowerSet_of_isParetoCompleteOn {U ι : Type*} {Ω : Set U} {F : U → ι → ℝ}
    {x : ℕ → U} (hcomp : IsParetoCompleteOn Ω F (x 0)) (hxΩ : ∀ k, x k ∈ Ω)
    (hmon : ∀ k, F (x (k + 1)) ≤ F (x k)) : (paretoLowerSet Ω F x).Nonempty :=
  hcomp x rfl hxΩ hmon

end ParetoLowerSet

/-! ### 2. Section 4.1: Locally Lipschitz Convergence (Theorem 5, `\label{maintheorem}`) -/

section LocallyLipschitzConvergence

/-- **Theorem 5 (`\label{maintheorem}`, `main.tex` line 486 — Hilbert strong cluster point form)**:
in a complete real inner product space `H`, if `Ω` is closed and convex, each coordinate `F · i` is
locally Lipschitz everywhere, `0 < a ≤ lam k ≤ b`, `0 < c ≤ eps k i ≤ d`, `x` is an unstopped
proximal sequence with `B ≤ F (x k) i`, then every strong cluster point `xHat` of `x` is
Mordukhovich Pareto critical for `F` on `Ω`. -/
theorem isMordukhovichParetoCritical_of_clusterPt_proximalSeq {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d B : ℝ} {xHat : H}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hB : ∀ k i, B ≤ F (x k) i)
    (hx : IsUnstoppedProximalSeq Ω F lam eps x)
    (hcl : ClusterPt xHat (map x atTop)) :
    IsMordukhovichParetoCritical Ω F xHat := by
  classical
  cases nonempty_fintype ι
  have hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    tendsto_norm_sub_zero_of_proximal_seq ha hc hlam_ge heps_ge hx.2 hB
  obtain ⟨φ₀, hφ₀, hlim₀⟩ := MapClusterPt.tendsto_subseq hcl
  let ψ₀ : ℕ → ℕ := fun n ↦ φ₀ (n + 1) - 1
  have hψ₀_succ : ∀ n, ψ₀ n + 1 = φ₀ (n + 1) := fun n ↦ by
    have hpos : 1 ≤ φ₀ (n + 1) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hφ₀ (Nat.zero_lt_succ n)))
    exact Nat.sub_add_cancel hpos
  have hψ₀ : StrictMono ψ₀ := fun m n hmn ↦ by
    have h1 : ψ₀ m + 1 < ψ₀ n + 1 := by
      rw [hψ₀_succ m, hψ₀_succ n]; exact hφ₀ (Nat.add_lt_add_right hmn 1)
    exact Nat.lt_of_succ_lt_succ h1
  have hlim_succ : Tendsto (fun n ↦ x (ψ₀ n + 1)) atTop (𝓝 xHat) := by
    have h1 : Tendsto (fun n ↦ x (φ₀ (n + 1))) atTop (𝓝 xHat) :=
      hlim₀.comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun n ↦ by rw [hψ₀_succ n]
  have hxHat_mem : xHat ∈ Ω :=
    hΩ_closed.mem_of_tendsto hlim_succ (Eventually.of_forall fun n ↦ hx.mem (ψ₀ n + 1))
  choose Ki Ui hUi hLipi using fun i ↦ hLip i xHat
  let K : ℝ≥0 := Finset.univ.sup Ki
  let U : Set H := interior (⋂ i : ι, Ui i)
  have hU_nhds : U ∈ 𝓝 xHat := interior_mem_nhds.2 (Filter.iInter_mem.2 hUi)
  have hLip_U : ∀ i, LipschitzOnWith K (fun z ↦ F z i) U := fun i ↦
    (hLipi i).mono (interior_subset.trans (Set.iInter_subset Ui i))
      |>.weaken (Finset.le_sup (Finset.mem_univ i))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim_succ.eventually hU_nhds)
  let ψ : ℕ → ℕ := fun n ↦ ψ₀ (n + N₀)
  have hψ : StrictMono ψ := fun m n hmn ↦ hψ₀ (Nat.add_lt_add_right hmn N₀)
  have hxψ_lim : Tendsto (fun n ↦ x (ψ n + 1)) atTop (𝓝 xHat) :=
    hlim_succ.comp (tendsto_add_atTop_nat N₀)
  have hxψ_U : ∀ n, x (ψ n + 1) ∈ U := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hU_nhds_n : ∀ n, U ∈ 𝓝 (x (ψ n + 1)) := fun n ↦
    isOpen_interior.mem_nhds (hxψ_U n)
  have hkkt : ∀ n : ℕ, ∃ (τ : ℝ) (α β : ι → ℝ) (u₁ u₂ : ι → H) (ω : H),
      0 < τ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      ∑ i, (α i + β i) = 1 ∧
      (∀ i, u₁ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) (x (ψ n + 1))) ∧
      (∀ i, u₂ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) (x (ψ n + 1))) ∧
      ω ∈ Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω (x (ψ n + 1)) ∧
      ∑ i, (α i • u₁ i + β i • u₂ i) +
        lam (ψ n) • ∑ i, (eps (ψ n) i * α i) • (x (ψ n + 1) - x (ψ n)) + τ • ω = 0 := fun n ↦
    hx.exists_kkt_multipliers hΩ_closed (ψ n) fun i ↦ ⟨K, U, hU_nhds_n n, hLip_U i⟩
  choose τSeq αSeq βSeq u₁Seq u₂Seq ωSeq hτ_pos hα_nn hβ_nn hαβ_sum hu₁_mem hu₂_mem
    hω_mem hcomb using hkkt
  let wTilSeq : ℕ → H := fun n ↦ τSeq n • ωSeq n
  have hwTil_nc : ∀ n, wTilSeq n ∈ hilbertMordukhovichNormalCone Ω (x (ψ n + 1)) := fun n ↦
    smul_mem_hilbertMordukhovichNormalCone (hτ_pos n).le (hω_mem n).2
  have hu₁_norm : ∀ n i, ‖u₁Seq n i‖ ≤ K := fun n i ↦
    norm_le_of_mem_hilbertMordukhovichSubdiffReal (hU_nhds_n n) (hLip_U i) (hu₁_mem n i)
  have hu₂_norm : ∀ n i, ‖u₂Seq n i‖ ≤ K := fun n i ↦
    norm_le_of_mem_hilbertMordukhovichSubdiffReal (hU_nhds_n n) (hLip_U i) (hu₂_mem n i)
  have hα_le : ∀ n i, αSeq n i ≤ 1 := fun n i ↦ by
    have h1 := Finset.single_le_sum (fun j _ ↦ add_nonneg (hα_nn n j) (hβ_nn n j))
      (Finset.mem_univ i)
    linarith [hαβ_sum n, hβ_nn n i]
  have hβ_le : ∀ n i, βSeq n i ≤ 1 := fun n i ↦ by
    have h1 := Finset.single_le_sum (fun j _ ↦ add_nonneg (hα_nn n j) (hβ_nn n j))
      (Finset.mem_univ i)
    linarith [hαβ_sum n, hα_nn n i]
  have hb_nonneg : 0 ≤ b := le_trans ha.le ((hlam_ge 0).trans (hlam_le 0))
  have hd_nonneg : 0 ≤ d :=
    le_trans hc.le ((heps_ge 0 (Classical.arbitrary ι)).trans (heps_le 0 (Classical.arbitrary ι)))
  have hstep_ψ : Tendsto (fun n ↦ ‖x (ψ n + 1) - x (ψ n)‖) atTop (𝓝 0) :=
    hstep_zero.comp hψ.tendsto_atTop
  obtain ⟨M_step, hM_step⟩ :=
    isBounded_iff_forall_norm_le.mp (hstep_ψ.cauchySeq.isBounded_range)
  have hstep_le : ∀ n, ‖x (ψ n + 1) - x (ψ n)‖ ≤ max M_step 0 := fun n ↦ by
    have h1 : ‖‖x (ψ n + 1) - x (ψ n)‖‖ ≤ M_step := hM_step _ (mem_range_self n)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact le_trans h1 (le_max_left _ _)
  let C_vec : ℝ := (K : ℝ) + b * d * max M_step 0 + 1
  have hC_vec : 0 ≤ C_vec := by dsimp [C_vec]; positivity
  have hwTil_norm : ∀ n, ‖wTilSeq n‖ ≤ C_vec := fun n ↦ by
    have heq : wTilSeq n = -(∑ i, (αSeq n i • u₁Seq n i + βSeq n i • u₂Seq n i) +
        lam (ψ n) • ∑ i, (eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n))) := by
      have h1 := hcomb n
      dsimp [wTilSeq]
      calc τSeq n • ωSeq n = (∑ i, (αSeq n i • u₁Seq n i + βSeq n i • u₂Seq n i) +
            lam (ψ n) • ∑ i, (eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n)) +
            τSeq n • ωSeq n) -
          (∑ i, (αSeq n i • u₁Seq n i + βSeq n i • u₂Seq n i) +
            lam (ψ n) • ∑ i, (eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n))) := by abel
        _ = _ := by rw [h1, zero_sub]
    rw [heq, norm_neg]
    have hsum1 : ‖∑ i, (αSeq n i • u₁Seq n i + βSeq n i • u₂Seq n i)‖ ≤ K := by
      calc ‖∑ i, (αSeq n i • u₁Seq n i + βSeq n i • u₂Seq n i)‖
          ≤ ∑ i, ‖αSeq n i • u₁Seq n i + βSeq n i • u₂Seq n i‖ := norm_sum_le _ _
        _ ≤ ∑ i, ((αSeq n i + βSeq n i) * (K : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have htri := norm_add_le (αSeq n i • u₁Seq n i) (βSeq n i • u₂Seq n i)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hα_nn n i),
            Real.norm_of_nonneg (hβ_nn n i)] at htri
          nlinarith [hu₁_norm n i, hu₂_norm n i, hα_nn n i, hβ_nn n i]
        _ = (∑ i, (αSeq n i + βSeq n i)) * (K : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = K := by rw [hαβ_sum n, one_mul]
    have hsum2 : ‖lam (ψ n) • ∑ i, (eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n))‖ ≤
        b * d * max M_step 0 := by
      rw [norm_smul, Real.norm_of_nonneg (le_trans ha.le (hlam_ge (ψ n)))]
      have hinner_sum : ‖∑ i, (eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n))‖ ≤
          d * max M_step 0 := by
        calc ‖∑ i, (eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n))‖
            ≤ ∑ i, ‖(eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n))‖ := norm_sum_le _ _
          _ ≤ ∑ i, (d * (αSeq n i + βSeq n i)) * max M_step 0 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg
              (mul_nonneg (le_trans hc.le (heps_ge (ψ n) i)) (hα_nn n i))]
            have hcoeff : eps (ψ n) i * αSeq n i ≤ d * (αSeq n i + βSeq n i) := by
              nlinarith [heps_le (ψ n) i, hα_nn n i, hβ_nn n i, hd_nonneg]
            exact mul_le_mul hcoeff (hstep_le n) (norm_nonneg _)
              (mul_nonneg hd_nonneg (add_nonneg (hα_nn n i) (hβ_nn n i)))
          _ = d * (∑ i, (αSeq n i + βSeq n i)) * max M_step 0 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = d * max M_step 0 := by rw [hαβ_sum n, mul_one]
      have h1 : lam (ψ n) * ‖∑ i, (eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n))‖ ≤
          b * (d * max M_step 0) :=
        mul_le_mul (hlam_le (ψ n)) hinner_sum (norm_nonneg _) hb_nonneg
      linarith [show b * (d * max M_step 0) = b * d * max M_step 0 by ring]
    have htri := norm_add_le (∑ i, (αSeq n i • u₁Seq n i + βSeq n i • u₂Seq n i))
      (lam (ψ n) • ∑ i, (eps (ψ n) i * αSeq n i) • (x (ψ n + 1) - x (ψ n)))
    dsimp [C_vec]; linarith
  let μSeq : ℕ → ι ⊕ ι → ℝ := fun n s ↦ Sum.elim (αSeq n) (βSeq n) s
  obtain ⟨φ₁, μ, hφ₁, hμ_nn, _, hμ_lim⟩ :=
    exists_subseq_tendsto_Icc_finset (μ := μSeq) Finset.univ
      (fun n s _ ↦ by cases s with | inl i => exact hα_nn n i | inr i => exact hβ_nn n i)
      (fun n s _ ↦ by cases s with | inl i => exact hα_le n i | inr i => exact hβ_le n i)
  let vecSeq : ℕ → (ι ⊕ ι) ⊕ Unit → H := fun n q ↦ match q with
    | Sum.inl (Sum.inl i) => u₁Seq (φ₁ n) i
    | Sum.inl (Sum.inr i) => u₂Seq (φ₁ n) i
    | Sum.inr () => wTilSeq (φ₁ n)
  have hbdm : 0 ≤ b * d * max M_step 0 :=
    mul_nonneg (mul_nonneg hb_nonneg hd_nonneg) (le_max_right _ _)
  obtain ⟨φ₂, vec, hφ₂, _, hvec_weak⟩ :=
    exists_subseq_tendsto_weak_finset (u := vecSeq) Finset.univ hC_vec fun n q _ ↦ by
      rcases q with (i | i) | ⟨⟩
      · dsimp [vecSeq, C_vec]; linarith [hu₁_norm (φ₁ n) i, hbdm]
      · dsimp [vecSeq, C_vec]; linarith [hu₂_norm (φ₁ n) i, hbdm]
      · dsimp [vecSeq]; exact hwTil_norm (φ₁ n)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let α : ι → ℝ := fun i ↦ μ (Sum.inl i)
  let β : ι → ℝ := fun i ↦ μ (Sum.inr i)
  let u₁ : ι → H := fun i ↦ vec (Sum.inl (Sum.inl i))
  let u₂ : ι → H := fun i ↦ vec (Sum.inl (Sum.inr i))
  let wTil : H := vec (Sum.inr ())
  have hα_lim : ∀ i, Tendsto (fun n ↦ αSeq (φ n) i) atTop (𝓝 (α i)) := fun i ↦
    (hμ_lim (Sum.inl i) (Finset.mem_univ _)).comp hφ₂.tendsto_atTop
  have hβ_lim : ∀ i, Tendsto (fun n ↦ βSeq (φ n) i) atTop (𝓝 (β i)) := fun i ↦
    (hμ_lim (Sum.inr i) (Finset.mem_univ _)).comp hφ₂.tendsto_atTop
  have hu₁_weak : ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ H (u₁Seq (φ n) i)) atTop
      (𝓝 (toWeakSpace ℝ H (u₁ i))) := fun i ↦
    hvec_weak (Sum.inl (Sum.inl i)) (Finset.mem_univ _)
  have hu₂_weak : ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ H (u₂Seq (φ n) i)) atTop
      (𝓝 (toWeakSpace ℝ H (u₂ i))) := fun i ↦
    hvec_weak (Sum.inl (Sum.inr i)) (Finset.mem_univ _)
  have hwTil_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (wTilSeq (φ n))) atTop
      (𝓝 (toWeakSpace ℝ H wTil)) :=
    hvec_weak (Sum.inr ()) (Finset.mem_univ _)
  have hx_sub_lim : Tendsto (fun n ↦ x (ψ (φ n) + 1)) atTop (𝓝 xHat) :=
    hxψ_lim.comp hφ.tendsto_atTop
  have hαβ_lim_sum : ∑ i, (α i + β i) = 1 := by
    have hlim : Tendsto (fun n ↦ ∑ i, (αSeq (φ n) i + βSeq (φ n) i)) atTop
        (𝓝 (∑ i, (α i + β i))) :=
      tendsto_finset_sum_nhds Finset.univ fun i _ ↦ (hα_lim i).add (hβ_lim i)
    have hconst : (fun n ↦ ∑ i, (αSeq (φ n) i + βSeq (φ n) i)) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ hαβ_sum (φ n)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hu₁_lim_mem : ∀ i, u₁ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xHat := fun i ↦
    mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak hU_nhds (hLip_U i) hx_sub_lim
      (fun n ↦ hu₁_mem (φ n) i) (hu₁_weak i)
  have hu₂_lim_mem : ∀ i, u₂ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xHat := fun i ↦
    mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak hU_nhds (hLip_U i) hx_sub_lim
      (fun n ↦ hu₂_mem (φ n) i) (hu₂_weak i)
  have hwTil_lim_mem : wTil ∈ hilbertMordukhovichNormalCone Ω xHat :=
    mem_hilbertMordukhovichNormalCone_of_tendsto_norm_weak_convex hΩ_closed hΩ_conv
      (fun n ↦ hx.mem (ψ (φ n) + 1)) hx_sub_lim (fun n ↦ hwTil_nc (φ n)) hwTil_weak
  have hcomb_lim : ∑ i, (α i • u₁ i + β i • u₂ i) + wTil = 0 := by
    let lhsSeq : ℕ → H := fun n ↦
      ∑ i, (αSeq (φ n) i • u₁Seq (φ n) i + βSeq (φ n) i • u₂Seq (φ n) i) + wTilSeq (φ n)
    let proxSeq : ℕ → H := fun n ↦
      lam (ψ (φ n)) • ∑ i, (eps (ψ (φ n)) i * αSeq (φ n) i) • (x (ψ (φ n) + 1) - x (ψ (φ n)))
    have hlhs_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (lhsSeq n)) atTop
        (𝓝 (toWeakSpace ℝ H (∑ i, (α i • u₁ i + β i • u₂ i) + wTil))) := by
      simp only [lhsSeq, map_add, map_sum]
      refine (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        ((hα_lim i).smul (hu₁_weak i)).add ((hβ_lim i).smul (hu₂_weak i))).add hwTil_weak
    have hprox_norm0 : Tendsto proxSeq atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using (hstep_ψ.comp hφ.tendsto_atTop).const_mul (b * d))
      dsimp [proxSeq]
      rw [norm_smul, Real.norm_of_nonneg (le_trans ha.le (hlam_ge _))]
      have hinner : ‖∑ i, (eps (ψ (φ n)) i * αSeq (φ n) i) • (x (ψ (φ n) + 1) - x (ψ (φ n)))‖ ≤
          d * ‖x (ψ (φ n) + 1) - x (ψ (φ n))‖ := by
        calc ‖∑ i, (eps (ψ (φ n)) i * αSeq (φ n) i) • (x (ψ (φ n) + 1) - x (ψ (φ n)))‖
            ≤ ∑ i, ‖(eps (ψ (φ n)) i * αSeq (φ n) i) • (x (ψ (φ n) + 1) - x (ψ (φ n)))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i, (d * (αSeq (φ n) i + βSeq (φ n) i)) * ‖x (ψ (φ n) + 1) - x (ψ (φ n))‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg
              (mul_nonneg (le_trans hc.le (heps_ge _ i)) (hα_nn _ i))]
            have hcoeff : eps (ψ (φ n)) i * αSeq (φ n) i ≤ d * (αSeq (φ n) i + βSeq (φ n) i) := by
              nlinarith [heps_le (ψ (φ n)) i, hα_nn (φ n) i, hβ_nn (φ n) i, hd_nonneg]
            exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
          _ = d * (∑ i, (αSeq (φ n) i + βSeq (φ n) i)) * ‖x (ψ (φ n) + 1) - x (ψ (φ n))‖ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = d * ‖x (ψ (φ n) + 1) - x (ψ (φ n))‖ := by rw [hαβ_sum (φ n), mul_one]
      have hmul := mul_le_mul (hlam_le (ψ (φ n))) hinner (norm_nonneg _) hb_nonneg
      linarith [show b * (d * ‖x (ψ (φ n) + 1) - x (ψ (φ n))‖) =
        b * d * ‖x (ψ (φ n) + 1) - x (ψ (φ n))‖ by ring]
    have hlhs_zero : Tendsto (fun n ↦ toWeakSpace ℝ H (lhsSeq n)) atTop
        (𝓝 (toWeakSpace ℝ H 0)) := by
      have heq_neg : lhsSeq = fun n ↦ -proxSeq n := funext fun n ↦ by
        have h1 := hcomb (φ n)
        dsimp [lhsSeq, proxSeq, wTilSeq] at h1 ⊢
        calc ∑ i, (αSeq (φ n) i • u₁Seq (φ n) i + βSeq (φ n) i • u₂Seq (φ n) i) +
              τSeq (φ n) • ωSeq (φ n)
            = (∑ i, (αSeq (φ n) i • u₁Seq (φ n) i + βSeq (φ n) i • u₂Seq (φ n) i) +
                lam (ψ (φ n)) • ∑ i, (eps (ψ (φ n)) i * αSeq (φ n) i) •
                  (x (ψ (φ n) + 1) - x (ψ (φ n))) + τSeq (φ n) • ωSeq (φ n)) -
              lam (ψ (φ n)) • ∑ i, (eps (ψ (φ n)) i * αSeq (φ n) i) •
                (x (ψ (φ n) + 1) - x (ψ (φ n))) := by abel
          _ = _ := by rw [h1, zero_sub]
      rw [heq_neg]
      have h := continuous_toWeakSpace.continuousAt.tendsto.comp hprox_norm0.neg
      simpa only [Function.comp_def, neg_zero] using h
    exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hlhs_weak hlhs_zero)
  have hneg_wTil : -(∑ i, (α i • u₁ i + β i • u₂ i)) = wTil := by
    calc -(∑ i, (α i • u₁ i + β i • u₂ i))
        = -(∑ i, (α i • u₁ i + β i • u₂ i) + wTil) + wTil := by abel
      _ = wTil := by rw [hcomb_lim, neg_zero, zero_add]
  refine isMordukhovichParetoCritical_of_neg_sum_add_mem_normalCone hΩ_conv hxHat_mem
    (fun i ↦ hμ_nn (Sum.inl i) (Finset.mem_univ _))
    (fun i ↦ hμ_nn (Sum.inr i) (Finset.mem_univ _))
    hαβ_lim_sum hu₁_lim_mem hu₂_lim_mem ?_
  rwa [hneg_wTil]

/-- Positive-objective specialization of `isMordukhovichParetoCritical_of_clusterPt_proximalSeq`
when `∀ z i, 0 < F z i`. -/
theorem isMordukhovichParetoCritical_of_clusterPt_proximalSeq_of_pos {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d : ℝ} {xHat : H}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hpos : ∀ z i, 0 < F z i)
    (hx : IsUnstoppedProximalSeq Ω F lam eps x)
    (hcl : ClusterPt xHat (map x atTop)) :
    IsMordukhovichParetoCritical Ω F xHat := by
  classical
  cases nonempty_fintype ι
  exact isMordukhovichParetoCritical_of_clusterPt_proximalSeq hΩ_closed hΩ_conv hLip ha hlam_ge
    hlam_le hc heps_ge heps_le (fun k i ↦ (hpos (x k) i).le) hx hcl

/-- Unit-Euclidean-direction specialization (`∑ i, (eps k i) ^ 2 = 1`, `main.tex` line 364) of
`isMordukhovichParetoCritical_of_clusterPt_proximalSeq_of_pos`. -/
theorem isMordukhovichParetoCritical_of_clusterPt_proximalSeq_of_norm_eq_one {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c : ℝ} {xHat : H}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_norm : ∀ k, ∑ i, (eps k i) ^ 2 = 1)
    (hpos : ∀ z i, 0 < F z i)
    (hx : IsUnstoppedProximalSeq Ω F lam eps x)
    (hcl : ClusterPt xHat (map x atTop)) :
    IsMordukhovichParetoCritical Ω F xHat := by
  have heps_le : ∀ k i, eps k i ≤ 1 := fun k i ↦ by
    have hsq : (eps k i) ^ 2 ≤ 1 := by
      have h1 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (eps k j)) (Finset.mem_univ i)
      linarith [heps_norm k]
    nlinarith [le_trans hc.le (heps_ge k i)]
  exact isMordukhovichParetoCritical_of_clusterPt_proximalSeq_of_pos hΩ_closed hΩ_conv hLip
    ha hlam_ge hlam_le hc heps_ge heps_le hpos hx hcl

/-- Theorem 5 (`\label{maintheorem}`) for `IsProximalAlgorithmSeq` (with stopping rule). -/
theorem IsProximalAlgorithmSeq.isMordukhovichParetoCritical_of_clusterPt {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d B : ℝ} {xHat : H}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hB : ∀ k i, B ≤ F (x k) i)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x)
    (hcl : ClusterPt xHat (map x atTop)) :
    IsMordukhovichParetoCritical Ω F xHat := by
  classical
  cases nonempty_fintype ι
  by_cases hstop : ∃ k₀, IsMordukhovichParetoCritical Ω F (x k₀)
  · obtain ⟨k₀, hcrit⟩ := hstop
    have hconst : ∀ᶠ k in atTop, x k = x k₀ :=
      eventually_atTop.2 ⟨k₀, fun k hk ↦ by
        have h := hx.eventually_const_of_isMordukhovichParetoCritical hcrit (k - k₀)
        rwa [Nat.add_sub_of_le hk] at h⟩
    have hlim : Tendsto x atTop (𝓝 (x k₀)) :=
      tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)
    obtain ⟨φ, _, hφlim⟩ := MapClusterPt.tendsto_subseq hcl
    have heq : xHat = x k₀ :=
      tendsto_nhds_unique hφlim (hlim.comp ‹StrictMono φ›.tendsto_atTop)
    rwa [heq]
  · exact isMordukhovichParetoCritical_of_clusterPt_proximalSeq hΩ_closed hΩ_conv hLip ha hlam_ge
      hlam_le hc heps_ge heps_le hB
      (hx.isUnstoppedProximalSeq_of_forall_not_critical fun k hk ↦ hstop ⟨k, hk⟩) hcl

private lemma continuous_toWeakSpace_symm_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    Continuous (toWeakSpace ℝ H).symm := by
  let b_onb := stdOrthonormalBasis ℝ H
  have heq : (⇑(toWeakSpace ℝ H).symm : WeakSpace ℝ H → H) =
      fun w ↦ ∑ i, ⟪b_onb i, (toWeakSpace ℝ H).symm w⟫_ℝ • b_onb i := by
    ext w; exact (b_onb.sum_repr' ((toWeakSpace ℝ H).symm w)).symm
  rw [heq]
  have hcoord (i : Fin (Module.finrank ℝ H)) :
      Continuous (fun w : WeakSpace ℝ H ↦ ⟪b_onb i, (toWeakSpace ℝ H).symm w⟫_ℝ) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (b_onb i))
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ H)),
      Continuous (fun w : WeakSpace ℝ H ↦
        ∑ i ∈ s, ⟪b_onb i, (toWeakSpace ℝ H).symm w⟫_ℝ • b_onb i) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | cons i s _ ih =>
      simp only [Finset.sum_cons]; exact ((hcoord i).smul continuous_const).add ih
  exact hsum Finset.univ

/-- **Finite-dimensional weak cluster point form of Theorem 5 (`\label{maintheorem}`)**: on
`[FiniteDimensional ℝ H]`, every weak cluster point `xHat` of `x` is Mordukhovich Pareto critical
for `F` on `Ω`. -/
theorem isMordukhovichParetoCritical_of_clusterPt_toWeakSpace_of_finiteDimensional {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d B : ℝ} {xHat : H}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hB : ∀ k i, B ≤ F (x k) i)
    (hx : IsUnstoppedProximalSeq Ω F lam eps x)
    (hcl : ClusterPt (toWeakSpace ℝ H xHat) (map (toWeakSpace ℝ H ∘ x) atTop)) :
    IsMordukhovichParetoCritical Ω F xHat := by
  have hmap : ClusterPt ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H xHat))
      (map (toWeakSpace ℝ H).symm (map (toWeakSpace ℝ H ∘ x) atTop)) :=
    hcl.map continuous_toWeakSpace_symm_of_finiteDimensional.continuousAt tendsto_map
  rw [Filter.map_map] at hmap
  exact isMordukhovichParetoCritical_of_clusterPt_proximalSeq hΩ_closed hΩ_conv hLip
    ha hlam_ge hlam_le hc heps_ge heps_le hB hx
    (by simpa only [comp_def, LinearEquiv.symm_apply_apply] using hmap)

/-- Finite-dimensional weak cluster point form of Theorem 5 for `IsProximalAlgorithmSeq`. -/
theorem
  IsProximalAlgorithmSeq.isMordukhovichParetoCritical_of_clusterPt_toWeakSpace_of_finiteDimensional
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d B : ℝ} {xHat : H}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hB : ∀ k i, B ≤ F (x k) i)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x)
    (hcl : ClusterPt (toWeakSpace ℝ H xHat) (map (toWeakSpace ℝ H ∘ x) atTop)) :
    IsMordukhovichParetoCritical Ω F xHat := by
  have hmap : ClusterPt ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H xHat))
      (map (toWeakSpace ℝ H).symm (map (toWeakSpace ℝ H ∘ x) atTop)) :=
    hcl.map continuous_toWeakSpace_symm_of_finiteDimensional.continuousAt tendsto_map
  rw [Filter.map_map] at hmap
  exact hx.isMordukhovichParetoCritical_of_clusterPt hΩ_closed hΩ_conv hLip
    ha hlam_ge hlam_le hc heps_ge heps_le hB
    (by simpa only [comp_def, LinearEquiv.symm_apply_apply] using hmap)

end LocallyLipschitzConvergence

/-! ### 3. Section 4.2: Pseudoconvexity Convergence (Theorem 6, Steps 1–5) -/

section PseudoconvexConvergence

/-- Every weakly Pareto efficient point of a locally Lipschitz vector objective on a closed convex
subset `Ω` of a complete real Hilbert space `H` is Mordukhovich Pareto critical (Theorem 3 with
`κ := Empty` combined with normal-cone multiplier sufficiency). -/
theorem isMordukhovichParetoCritical_of_isWeaklyEfficient {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {xStar : H}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (fun z ↦ F z i) U)
    (hW : IsWeaklyEfficient Ω F xStar) :
    IsMordukhovichParetoCritical Ω F xStar := by
  classical
  cases nonempty_fintype ι
  let g : Empty → H → ℝ := Empty.elim
  have hΩ_eq : ineqConstraintSet Ω g = Ω := by
    ext z; simp only [mem_ineqConstraintSet_iff, IsEmpty.forall_iff, and_true]
  obtain ⟨α, β, u, v, hα, -, hsum, -, hu, -, hnc⟩ :=
    exists_fritzJohn_normalCone_of_isWeaklyEfficient hΩ_closed (hΩ_eq.symm ▸ hW.mem)
      hF_lip (fun j ↦ j.elim) (hΩ_eq.symm ▸ hW)
  simp only [Fintype.sum_empty, add_zero] at hsum hnc
  exact isMordukhovichParetoCritical_of_neg_sum_mem_normalCone hΩ_conv hW.mem
    hα (by linarith) hu hnc

/-- Under `IsMordukhovichPseudoconvexVec F`, every Mordukhovich Pareto critical point of `F` on `Ω`
is weakly Pareto efficient on `Ω` (Proposition 4, `main.tex` line 563). -/
theorem IsMordukhovichPseudoconvexVec.isWeaklyEfficient_of_isMordukhovichParetoCritical
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set H} {F : H → ι → ℝ} (hF : IsMordukhovichPseudoconvexVec F) {x : H}
    (hcrit : IsMordukhovichParetoCritical Ω F x) : IsWeaklyEfficient Ω F x :=
  hF.isWeaklyEfficient_of_forall_exists_subdiff_nonneg hcrit.1 hcrit.2

private lemma stopped_mem_paretoLowerSet_and_tendsto {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) {k₀ : ℕ}
    (hcrit : IsMordukhovichParetoCritical Ω F (x k₀)) :
    x k₀ ∈ paretoLowerSet Ω F x ∧
      Tendsto x atTop (𝓝 (x k₀)) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have heq_of_ge : ∀ {k : ℕ}, k₀ ≤ k → x k = x k₀ := fun {k} hk ↦ by
    have h := hx.eventually_const_of_isMordukhovichParetoCritical hcrit (k - k₀)
    rwa [Nat.add_sub_of_le hk] at h
  have hE : x k₀ ∈ paretoLowerSet Ω F x := by
    refine ⟨hx.mem k₀, fun k ↦ ?_⟩
    by_cases hk : k ≤ k₀
    · exact hx.antitone_obj hk
    · rw [heq_of_ge (le_of_not_ge hk)]
  have hconst : ∀ᶠ k in atTop, x k = x k₀ :=
    eventually_atTop.2 ⟨k₀, fun _ hk ↦ heq_of_ge hk⟩
  have hstrong : Tendsto x atTop (𝓝 (x k₀)) :=
    tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)
  have hstep0 : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩)
    dsimp only
    rw [heq_of_ge (Nat.le_add_right_of_le hk), heq_of_ge hk, sub_self, norm_zero]
  exact ⟨hE, hstrong, hstep0⟩

/-- **Step 1 algebraic identity (`\label{teoconveqquasi1}`, `main.tex` lines 606–612)**: from the
stepwise KKT equation
`∑ i, (α i • u₁ i + β i • u₂ i) + lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω = 0`
with `θ := lam * ∑ i, α i * eps i > 0`, every anchor `xStar : H` satisfies
`‖xk - xStar‖ ^ 2 = ‖xNext - xk‖ ^ 2 + ‖xNext - xStar‖ ^ 2 +`
`(2 / θ) * ∑ i, (α i * ⟪u₁ i, xNext - xStar⟫_ℝ + β i * ⟪u₂ i, xNext - xStar⟫_ℝ) +`
`(2 / θ) * τ * ⟪ω, xNext - xStar⟫_ℝ`. -/
theorem proximal_step_norm_sub_sq_eq_of_kkt {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι]
    {xk xNext xStar : H} {lam τ : ℝ} {eps : ι → ℝ} {α β : ι → ℝ} {u₁ u₂ : ι → H} {ω : H}
    (hθ : 0 < lam * ∑ i, α i * eps i)
    (hcomb : ∑ i, (α i • u₁ i + β i • u₂ i) +
      lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω = 0) :
    ‖xk - xStar‖ ^ 2 = ‖xNext - xk‖ ^ 2 + ‖xNext - xStar‖ ^ 2 +
      (2 / (lam * ∑ i, α i * eps i)) *
        ∑ i, (α i * ⟪u₁ i, xNext - xStar⟫_ℝ + β i * ⟪u₂ i, xNext - xStar⟫_ℝ) +
      (2 / (lam * ∑ i, α i * eps i)) * τ * ⟪ω, xNext - xStar⟫_ℝ := by
  set θ : ℝ := lam * ∑ i, α i * eps i
  have hprox_simp : lam • ∑ i, (eps i * α i) • (xNext - xk) = θ • (xNext - xk) := by
    rw [← Finset.sum_smul, smul_smul]
    refine congrArg (· • (xNext - xk)) ?_
    dsimp [θ]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hprox_simp] at hcomb
  have hinner0 : ⟪∑ i, (α i • u₁ i + β i • u₂ i) + θ • (xNext - xk) + τ • ω,
      xNext - xStar⟫_ℝ = 0 := by
    rw [hcomb, inner_zero_left]
  rw [inner_add_left, inner_add_left, sum_inner, real_inner_smul_left,
    real_inner_smul_left] at hinner0
  have hsum_inner : ∑ i, ⟪α i • u₁ i + β i • u₂ i, xNext - xStar⟫_ℝ =
      ∑ i, (α i * ⟪u₁ i, xNext - xStar⟫_ℝ + β i * ⟪u₂ i, xNext - xStar⟫_ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hsum_inner] at hinner0
  have hmul := congrArg ((2 / θ) * ·) hinner0
  simp only [mul_zero] at hmul
  have hcancel : (2 / θ) * (θ * ⟪xNext - xk, xNext - xStar⟫_ℝ) =
      2 * ⟪xNext - xk, xNext - xStar⟫_ℝ := by
    field_simp [hθ.ne']
  have hpar : ‖xk - xStar‖ ^ 2 =
      ‖xNext - xk‖ ^ 2 + ‖xNext - xStar‖ ^ 2 - 2 * ⟪xNext - xk, xNext - xStar⟫_ℝ := by
    have hsplit : xk - xStar = (xNext - xStar) - (xNext - xk) := by abel
    rw [hsplit, norm_sub_sq_real, real_inner_comm (xNext - xStar) (xNext - xk)]; ring
  linarith

/-- **Step 1 descent inequality under Mordukhovich pseudoconvexity (`main.tex` line 623)**: if `Ω`
is convex, `F` is locally Lipschitz and Mordukhovich pseudoconvex, `xStar ∈ improveSet Ω F xNext`,
and the stepwise KKT system holds with `0 < lam`, `0 < eps i`, `0 < τ`, `α ≠ 0`, then
`‖xNext - xk‖ ^ 2 ≤ ‖xk - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2`. -/
theorem proximal_step_norm_sub_succ_sq_le_of_pseudoconvex {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]
    {Ω : Set H} {F : H → ι → ℝ} (hΩ_conv : Convex ℝ Ω)
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    {xk xNext xStar : H} (hxNext : xNext ∈ Ω) (hxStar : xStar ∈ improveSet Ω F xNext)
    {lam τ : ℝ} {eps : ι → ℝ} {α β : ι → ℝ} {u₁ u₂ : ι → H} {ω : H}
    (hlam : 0 < lam) (heps : ∀ i, 0 < eps i) (hτ : 0 < τ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (hα_ne : α ≠ 0)
    (hu₁ : ∀ i, u₁ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext)
    (hu₂ : ∀ i, u₂ i ∈ hilbertMordukhovichSubdiffReal (fun z ↦ F z i) xNext)
    (hω : ω ∈ hilbertMordukhovichNormalCone Ω xNext)
    (hcomb : ∑ i, (α i • u₁ i + β i • u₂ i) +
      lam • ∑ i, (eps i * α i) • (xNext - xk) + τ • ω = 0) :
    ‖xNext - xk‖ ^ 2 ≤ ‖xk - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2 := by
  obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.1 hα_ne
  have hi₀_pos : 0 < α i₀ := lt_of_le_of_ne (hα i₀) (Ne.symm hi₀_ne)
  have hsum_pos : 0 < ∑ i, α i * eps i := by
    have h1 := Finset.single_le_sum (fun i _ ↦ mul_nonneg (hα i) (heps i).le)
      (Finset.mem_univ i₀)
    have h2 : 0 < α i₀ * eps i₀ := mul_pos hi₀_pos (heps i₀)
    linarith
  set θ : ℝ := lam * ∑ i, α i * eps i
  have hθ : 0 < θ := mul_pos hlam hsum_pos
  have hid := proximal_step_norm_sub_sq_eq_of_kkt (xStar := xStar) hθ hcomb
  have hterm1 : 0 ≤ (2 / θ) * ∑ i, α i * ⟪u₁ i, xNext - xStar⟫_ℝ :=
    hF.div_mul_sum_inner_sub_nonneg_of_le hLip hxStar.2 hu₁ hα hθ
  have hterm2 : 0 ≤ (2 / θ) * ∑ i, β i * ⟪u₂ i, xNext - xStar⟫_ℝ :=
    hF.div_mul_sum_inner_sub_nonneg_of_le hLip hxStar.2 hu₂ hβ hθ
  have hsum_split : (2 / θ) *
      ∑ i, (α i * ⟪u₁ i, xNext - xStar⟫_ℝ + β i * ⟪u₂ i, xNext - xStar⟫_ℝ) =
      (2 / θ) * ∑ i, α i * ⟪u₁ i, xNext - xStar⟫_ℝ +
      (2 / θ) * ∑ i, β i * ⟪u₂ i, xNext - xStar⟫_ℝ := by
    rw [Finset.sum_add_distrib, mul_add]
  have hnc_le : ⟪ω, xStar - xNext⟫_ℝ ≤ 0 :=
    (mem_hilbertMordukhovichNormalCone_iff_of_convex hΩ_conv hxNext).mp hω xStar hxStar.1
  have hnc_ge : 0 ≤ ⟪ω, xNext - xStar⟫_ℝ := by
    rwa [← neg_sub xNext xStar, inner_neg_right, neg_nonpos] at hnc_le
  have hterm3 : 0 ≤ (2 / θ) * τ * ⟪ω, xNext - xStar⟫_ℝ := by positivity
  linarith

/-- **Step 1 (`\label{fejer}` setup, `main.tex` line 625)**: under closed convex `Ω`, locally
Lipschitz Mordukhovich-pseudoconvex `F`, `0 < lam k`, and `0 < eps k i`, any unstopped trajectory
(`∀ k, ¬ IsMordukhovichParetoCritical Ω F (x k)`, Remark 3) of `IsProximalAlgorithmSeq` has
`α ≠ 0` at every step by Proposition 3 and Corollary 2, and therefore satisfies
`‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2` for all
`xStar ∈ paretoLowerSet Ω F x` together with `Metric.IsFejerMonotone (paretoLowerSet Ω F x) x`. -/
theorem proximalSeq_isFejerMonotone_of_pseudoconvex {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (hlam : ∀ k, 0 < lam k) (heps : ∀ k i, 0 < eps k i)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x)
    (hnot : ∀ k, ¬ IsMordukhovichParetoCritical Ω F (x k)) :
    (∀ xStar ∈ paretoLowerSet Ω F x, ∀ k,
      ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) ∧
    Metric.IsFejerMonotone (paretoLowerSet Ω F x) x := by
  classical
  cases nonempty_fintype ι
  have hstep : ∀ xStar ∈ paretoLowerSet Ω F x, ∀ k,
      ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2 := by
    intro xStar hxStar k
    obtain ⟨τ, α, β, u₁, u₂, ω, hτ, hα, hβ, hsum, hu₁, hu₂, hω, hcomb⟩ :=
      hx.exists_kkt_multipliers hΩ_closed hnot k (fun i ↦ hLip i (x (k + 1)))
    have hα_ne : α ≠ 0 := fun hα0 ↦
      hnot (k + 1) (isMordukhovichParetoCritical_of_proximal_alpha_eq_zero hΩ_conv
        (hx.mem (k + 1)) hτ hβ hsum hu₂ hω.2 hcomb hα0)
    exact proximal_step_norm_sub_succ_sq_le_of_pseudoconvex hΩ_conv hF hLip
      (hx.mem (k + 1)) (paretoLowerSet_subset_improveSet Ω F x (k + 1) hxStar)
      (hlam k) (heps k) hτ hα hβ hα_ne hu₁ hu₂ hω.2 hcomb
  exact ⟨hstep, isFejerMonotone_of_norm_sub_succ_sq_le hstep⟩

/-- **Step 2 (`main.tex` line 626)**: under closed convex `Ω` and locally Lipschitz
Mordukhovich-pseudoconvex `F`, every weak cluster point of a proximal algorithm trajectory `x`
belongs to `paretoLowerSet Ω F x`. -/
theorem IsMordukhovichPseudoconvexVec.mem_paretoLowerSet_of_clusterPt_toWeakSpace
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} {F : H → ι → ℝ} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) {xStar : H}
    (hcl : ClusterPt (toWeakSpace ℝ H xStar) (map (toWeakSpace ℝ H ∘ x) atTop)) :
    xStar ∈ paretoLowerSet Ω F x := by
  refine mem_paretoLowerSet_iff.2 ⟨?_, fun k ↦ ?_⟩
  · exact (hF.mem_improveSet_of_clusterPt_toWeakSpace hΩ_closed hΩ_conv hLip
      hx.mem (fun m ↦ (hx.mem_improveSet_succ m).2) hcl 0).1
  · exact (hF.mem_improveSet_of_clusterPt_toWeakSpace hΩ_closed hΩ_conv hLip
      hx.mem (fun m ↦ (hx.mem_improveSet_succ m).2) hcl k).2

/-- **Steps 3 and 4 (`main.tex` lines 627–636)**: under `IsParetoCompleteOn Ω F (x 0)`, closed
convex `Ω`, locally Lipschitz Mordukhovich-pseudoconvex `F`, `0 < lam k`, and `0 < eps k i`, every
proximal algorithm trajectory `x` converges weakly to a unique `xHat ∈ paretoLowerSet Ω F x` and
satisfies `‖x (k + 1) - x k‖ → 0`. -/
theorem proximalSeq_tendsto_toWeakSpace_and_norm_sub_zero_of_pseudoconvex {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hcomp : IsParetoCompleteOn Ω F (x 0))
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (hlam : ∀ k, 0 < lam k) (heps : ∀ k i, 0 < eps k i)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) :
    (∃! xHat : H, xHat ∈ paretoLowerSet Ω F x ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xHat))) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  by_cases hstop : ∃ k₀, IsMordukhovichParetoCritical Ω F (x k₀)
  · obtain ⟨k₀, hcrit⟩ := hstop
    obtain ⟨hE, hstrong, hstep0⟩ := stopped_mem_paretoLowerSet_and_tendsto hx hcrit
    have hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H (x k₀))) :=
      continuous_toWeakSpace.continuousAt.tendsto.comp hstrong
    refine ⟨⟨x k₀, ⟨hE, hweak⟩, fun y ⟨_, hy_weak⟩ ↦
      (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_weak hweak)⟩, hstep0⟩
  · have hnot : ∀ k, ¬ IsMordukhovichParetoCritical Ω F (x k) := fun k hk ↦ hstop ⟨k, hk⟩
    have hE_ne : (paretoLowerSet Ω F x).Nonempty :=
      nonempty_paretoLowerSet_of_isParetoCompleteOn hcomp hx.mem
        (fun k ↦ (hx.mem_improveSet_succ k).2)
    obtain ⟨hstep, hfejer⟩ := proximalSeq_isFejerMonotone_of_pseudoconvex hΩ_closed hΩ_conv
      hF hLip hlam heps hx hnot
    refine ⟨existsUnique_mem_and_tendsto_toWeakSpace_of_clusterPt hE_ne hfejer
      (fun z hcl ↦ hF.mem_paretoLowerSet_of_clusterPt_toWeakSpace hΩ_closed hΩ_conv hLip hx hcl),
      tendsto_norm_sub_succ_zero_of_le_sub_sq (hstep hE_ne.choose hE_ne.choose_spec)⟩

/-- **Theorem 6 — Global weak convergence, Pareto criticality, and weak Pareto optimality in
Hilbert spaces (`main.tex` lines 592–638)**: in any complete real inner product space `H`, under
`IsParetoCompleteOn Ω F (x 0)`, closed convex `Ω`, locally Lipschitz Mordukhovich-pseudoconvex `F`,
`0 < a ≤ lam k ≤ b`, and `0 < c ≤ eps k i ≤ d`, every sequence `x` generated by the refined
vectorial PPA (`IsProximalAlgorithmSeq Ω F lam eps x`) converges weakly to a unique point
`xHat ∈ paretoLowerSet Ω F x` with `‖x (k + 1) - x k‖ → 0`, and `xHat` is unconditionally both
Mordukhovich Pareto critical and weakly Pareto efficient for `F` on `Ω`. -/
theorem proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d : ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hcomp : IsParetoCompleteOn Ω F (x 0))
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) :
    (∃! xHat : H, xHat ∈ paretoLowerSet Ω F x ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xHat)) ∧
      IsMordukhovichParetoCritical Ω F xHat ∧
      IsWeaklyEfficient Ω F xHat) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨⟨xHat, ⟨hxHat_E, hweak⟩, huniq⟩, hstep0⟩ :=
    proximalSeq_tendsto_toWeakSpace_and_norm_sub_zero_of_pseudoconvex hΩ_closed hΩ_conv
      hcomp hF hLip (fun k ↦ lt_of_lt_of_le ha (hlam_ge k))
      (fun k i ↦ lt_of_lt_of_le hc (heps_ge k i)) hx
  have heff : IsWeaklyEfficient Ω F xHat := by
    by_cases hstop : ∃ k₀, IsMordukhovichParetoCritical Ω F (x k₀)
    · obtain ⟨k₀, hcrit₀⟩ := hstop
      obtain ⟨hE₀, hstrong₀, _⟩ := stopped_mem_paretoLowerSet_and_tendsto hx hcrit₀
      have heq : x k₀ = xHat :=
        huniq (x k₀) ⟨hE₀, continuous_toWeakSpace.continuousAt.tendsto.comp hstrong₀⟩
      exact heq ▸ hF.isWeaklyEfficient_of_isMordukhovichParetoCritical hcrit₀
    · have hnot : ∀ k, ¬ IsMordukhovichParetoCritical Ω F (x k) := fun k hk ↦ hstop ⟨k, hk⟩
      obtain ⟨_, hfejer⟩ := proximalSeq_isFejerMonotone_of_pseudoconvex hΩ_closed hΩ_conv
        hF hLip (fun k ↦ lt_of_lt_of_le ha (hlam_ge k))
        (fun k i ↦ lt_of_lt_of_le hc (heps_ge k i)) hx hnot
      by_contra hnot_eff
      have hex_dom : ∃ u ∈ Ω, StronglyDominates (F u) (F xHat) := by
        by_contra! hall
        exact hnot_eff (isWeaklyEfficient_iff.mpr ⟨hxHat_E.1, hall⟩)
      obtain ⟨u, huΩ, hdom⟩ := hex_dom
      have hopen : IsOpen (⋂ i : ι, {z : H | F z i < F xHat i}) :=
        isOpen_iInter_of_finite fun i ↦ isOpen_lt (hLip i).continuous continuous_const
      have hu_mem : u ∈ ⋂ i : ι, {z : H | F z i < F xHat i} :=
        Set.mem_iInter.mpr fun i ↦ hdom i
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hu_mem)
      have hu_E : u ∈ paretoLowerSet Ω F x :=
        ⟨huΩ, fun k i ↦ le_trans (hdom i).le (hxHat_E.2 k i)⟩
      have hball_E : Ω ∩ Metric.ball u r ⊆ paretoLowerSet Ω F x := fun z ⟨hzΩ, hz_ball⟩ ↦
        ⟨hzΩ, fun k i ↦ le_trans (Set.mem_iInter.mp (hr_sub hz_ball) i).le (hxHat_E.2 k i)⟩
      have hstrong : Tendsto x atTop (𝓝 xHat) :=
        tendsto_of_inter_ball_subset_toWeakSpace_of_isFejerMonotone hΩ_conv
          (paretoLowerSet_subset Ω F x) hx.mem hfejer hu_E hr hball_E hweak
      have hB_xHat : ∀ k i, (⨅ j, F xHat j) ≤ F (x k) i := fun k i ↦
        le_trans (ciInf_le (Set.finite_range _).bddBelow i) (hxHat_E.2 k i)
      have hcrit_lim : IsMordukhovichParetoCritical Ω F xHat :=
        hx.isMordukhovichParetoCritical_of_clusterPt hΩ_closed hΩ_conv hLip
          ha hlam_ge hlam_le hc heps_ge heps_le hB_xHat (ClusterPt.of_le_nhds hstrong)
      exact hnot_eff (hF.isWeaklyEfficient_of_isMordukhovichParetoCritical hcrit_lim)
  have hcrit : IsMordukhovichParetoCritical Ω F xHat :=
    isMordukhovichParetoCritical_of_isWeaklyEfficient hΩ_closed hΩ_conv (fun i ↦ hLip i xHat) heff
  refine ⟨⟨xHat, ⟨hxHat_E, hweak, hcrit, heff⟩, ?_⟩, hstep0⟩
  rintro y ⟨hy_E, hy_weak, _, _⟩
  exact huniq y ⟨hy_E, hy_weak⟩

/-- **Unit-Euclidean-direction specialization of Theorem 6 (`∑ i, (eps k i) ^ 2 = 1`, `main.tex`
lines 364, 487, 592–594)**: under `0 < a ≤ lam k ≤ b`, `0 < c ≤ eps k i`, and unit Euclidean norm
`∑ i, (eps k i) ^ 2 = 1`, every refined PPA trajectory `x` converges weakly to a unique weak Pareto
efficient and Mordukhovich Pareto critical point `xHat ∈ paretoLowerSet Ω F x` with
`‖x (k + 1) - x k‖ → 0`. -/
theorem proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient_of_norm_eq_one {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c : ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hcomp : IsParetoCompleteOn Ω F (x 0))
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_norm : ∀ k, ∑ i, (eps k i) ^ 2 = 1)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) :
    (∃! xHat : H, xHat ∈ paretoLowerSet Ω F x ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xHat)) ∧
      IsMordukhovichParetoCritical Ω F xHat ∧
      IsWeaklyEfficient Ω F xHat) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have heps_le : ∀ k i, eps k i ≤ 1 := fun k i ↦ by
    have hsq : (eps k i) ^ 2 ≤ 1 := by
      have h1 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (eps k j)) (Finset.mem_univ i)
      linarith [heps_norm k]
    nlinarith [le_trans hc.le (heps_ge k i)]
  exact proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient hΩ_closed hΩ_conv hcomp hF hLip
    ha hlam_ge hlam_le hc heps_ge heps_le hx

/-- **Theorem 6 — Finite-dimensional strong convergence and weak Pareto optimality (`main.tex`
lines 592–638)**: on `[FiniteDimensional ℝ H]`, under `IsParetoCompleteOn Ω F (x 0)`, closed convex
`Ω`, locally Lipschitz Mordukhovich-pseudoconvex `F`, `0 < a ≤ lam k ≤ b`, and
`0 < c ≤ eps k i ≤ d`, every sequence `x` generated by the refined vectorial PPA converges strongly
in norm to a unique `xHat ∈ paretoLowerSet Ω F x` which is both Mordukhovich Pareto critical and
weakly Pareto efficient for `F` on `Ω`. -/
theorem proximalSeq_tendsto_and_isWeaklyEfficient_of_finiteDimensional {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d : ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hcomp : IsParetoCompleteOn Ω F (x 0))
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x) :
    ∃! xHat : H, xHat ∈ paretoLowerSet Ω F x ∧
      Tendsto x atTop (𝓝 xHat) ∧
      IsMordukhovichParetoCritical Ω F xHat ∧
      IsWeaklyEfficient Ω F xHat := by
  obtain ⟨⟨xHat, ⟨hxHat_E, hweak, hcrit, heff⟩, huniq⟩, _⟩ :=
    proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient hΩ_closed hΩ_conv
      hcomp hF hLip ha hlam_ge hlam_le hc heps_ge heps_le hx
  have hstrong : Tendsto x atTop (𝓝 xHat) := by
    have h := continuous_toWeakSpace_symm_of_finiteDimensional.continuousAt.tendsto.comp hweak
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using h
  refine ⟨xHat, ⟨hxHat_E, hstrong, hcrit, heff⟩, ?_⟩
  rintro y ⟨hy_E, hy_lim, hy_crit, hy_eff⟩
  exact huniq y ⟨hy_E, continuous_toWeakSpace.continuousAt.tendsto.comp hy_lim, hy_crit, hy_eff⟩

/-- **Relative-ball Hilbert strong convergence and weak Pareto optimality**: if in addition
`Ω ∩ Metric.ball u r ⊆ paretoLowerSet Ω F x` for some `u ∈ paretoLowerSet Ω F x` and `r > 0`,
then the full refined PPA trajectory `x` converges strongly in norm to its unique limit
`xHat ∈ paretoLowerSet Ω F x`, which is both Mordukhovich Pareto critical and weakly Pareto
efficient for `F` on `Ω`. -/
theorem proximalSeq_tendsto_and_isWeaklyEfficient_of_inter_ball {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d : ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hcomp : IsParetoCompleteOn Ω F (x 0))
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun z ↦ F z i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x)
    {u : H} (hu : u ∈ paretoLowerSet Ω F x) {r : ℝ} (hr : 0 < r)
    (hball : Ω ∩ Metric.ball u r ⊆ paretoLowerSet Ω F x) :
    ∃! xHat : H, xHat ∈ paretoLowerSet Ω F x ∧
      Tendsto x atTop (𝓝 xHat) ∧
      IsMordukhovichParetoCritical Ω F xHat ∧
      IsWeaklyEfficient Ω F xHat := by
  obtain ⟨⟨xHat, ⟨hxHat_E, hweak, hcrit, heff⟩, huniq⟩, _⟩ :=
    proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient hΩ_closed hΩ_conv
      hcomp hF hLip ha hlam_ge hlam_le hc heps_ge heps_le hx
  have hstrong : Tendsto x atTop (𝓝 xHat) := by
    by_cases hstop : ∃ k₀, IsMordukhovichParetoCritical Ω F (x k₀)
    · obtain ⟨k₀, hcrit₀⟩ := hstop
      obtain ⟨hE₀, hstrong₀, _⟩ := stopped_mem_paretoLowerSet_and_tendsto hx hcrit₀
      have heq : x k₀ = xHat := huniq (x k₀)
        ⟨hE₀, continuous_toWeakSpace.continuousAt.tendsto.comp hstrong₀,
          hcrit₀, hF.isWeaklyEfficient_of_isMordukhovichParetoCritical hcrit₀⟩
      exact heq ▸ hstrong₀
    · obtain ⟨_, hfejer⟩ := proximalSeq_isFejerMonotone_of_pseudoconvex hΩ_closed hΩ_conv
        hF hLip (fun k ↦ lt_of_lt_of_le ha (hlam_ge k))
        (fun k i ↦ lt_of_lt_of_le hc (heps_ge k i)) hx (fun k hk ↦ hstop ⟨k, hk⟩)
      exact tendsto_of_inter_ball_subset_toWeakSpace_of_isFejerMonotone hΩ_conv
        (paretoLowerSet_subset Ω F x) hx.mem hfejer hu hr hball hweak
  refine ⟨xHat, ⟨hxHat_E, hstrong, hcrit, heff⟩, ?_⟩
  rintro y ⟨hy_E, hy_lim, hy_crit, hy_eff⟩
  exact huniq y ⟨hy_E, continuous_toWeakSpace.continuousAt.tendsto.comp hy_lim, hy_crit, hy_eff⟩

/-- **Strong-cluster Hilbert norm convergence**: if a refined PPA trajectory `x` in the
Mordukhovich-pseudoconvex regime admits any strong cluster point `z`, then `x` converges strongly
in norm to `z`, which is the unique weak limit in `paretoLowerSet Ω F x` and is both Mordukhovich
Pareto critical and weakly Pareto efficient for `F` on `Ω`. -/
theorem proximalSeq_tendsto_and_isWeaklyEfficient_of_clusterPt {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ}
    {a b c d : ℝ} {z : H}
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hcomp : IsParetoCompleteOn Ω F (x 0))
    (hF : IsMordukhovichPseudoconvexVec F)
    (hLip : ∀ i, IsLocallyLipschitzEverywhere (fun w ↦ F w i))
    (ha : 0 < a) (hlam_ge : ∀ k, a ≤ lam k) (hlam_le : ∀ k, lam k ≤ b)
    (hc : 0 < c) (heps_ge : ∀ k i, c ≤ eps k i) (heps_le : ∀ k i, eps k i ≤ d)
    (hx : IsProximalAlgorithmSeq Ω F lam eps x)
    (hcl : ClusterPt z (map x atTop)) :
    z ∈ paretoLowerSet Ω F x ∧
      Tendsto x atTop (𝓝 z) ∧
      IsMordukhovichParetoCritical Ω F z ∧
      IsWeaklyEfficient Ω F z := by
  obtain ⟨⟨xHat, ⟨hxHat_E, hweak, hcrit, heff⟩, huniq⟩, _⟩ :=
    proximalSeq_tendsto_toWeakSpace_and_isWeaklyEfficient hΩ_closed hΩ_conv
      hcomp hF hLip ha hlam_ge hlam_le hc heps_ge heps_le hx
  obtain ⟨φ, hφ, hφ_lim⟩ := MapClusterPt.tendsto_subseq hcl
  have hz_eq : z = xHat := (toWeakSpace ℝ H).injective
    (tendsto_nhds_unique (continuous_toWeakSpace.continuousAt.tendsto.comp hφ_lim)
      (hweak.comp hφ.tendsto_atTop))
  subst hz_eq
  have hstrong : Tendsto x atTop (𝓝 z) := by
    by_cases hstop : ∃ k₀, IsMordukhovichParetoCritical Ω F (x k₀)
    · obtain ⟨k₀, hcrit₀⟩ := hstop
      obtain ⟨hE₀, hstrong₀, _⟩ := stopped_mem_paretoLowerSet_and_tendsto hx hcrit₀
      have heq : x k₀ = z := huniq (x k₀)
        ⟨hE₀, continuous_toWeakSpace.continuousAt.tendsto.comp hstrong₀,
          hcrit₀, hF.isWeaklyEfficient_of_isMordukhovichParetoCritical hcrit₀⟩
      exact heq ▸ hstrong₀
    · obtain ⟨_, hfejer⟩ := proximalSeq_isFejerMonotone_of_pseudoconvex hΩ_closed hΩ_conv
        hF hLip (fun k ↦ lt_of_lt_of_le ha (hlam_ge k))
        (fun k i ↦ lt_of_lt_of_le hc (heps_ge k i)) hx (fun k hk ↦ hstop ⟨k, hk⟩)
      exact tendsto_of_clusterPt_of_isFejerMonotone hfejer hxHat_E hcl
  exact ⟨hxHat_E, hstrong, hcrit, heff⟩

end PseudoconvexConvergence

end Papers.arxiv_2403_09922
