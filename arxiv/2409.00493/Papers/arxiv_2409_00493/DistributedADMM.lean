module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amir Noori, Babak Tavassoli, and Alireza
Fereidunian, "Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed
Contextual Stochastic Optimization Approach", arXiv:2409.00493 (v1),
https://arxiv.org/abs/2409.00493. Original paper copyright (c) 2024 Amir Noori, Babak Tavassoli,
Alireza Fereidunian, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2409_00493.ProsumerModel

/-!
# Distributed Consensus ADMM and Accelerated Energy Trading Algorithm

Formalization of Section III-D, Algorithm 1, and Appendix A.2 of Amir Noori,
Babak Tavassoli, and Alireza Fereidunian, *Evaluation of Prosumer Networks for Peak Load
Management in Iran: A Distributed Contextual Stochastic Optimization Approach*
(`arXiv:2409.00493v1`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2409_00493`:

* **Consensus splitting**: `IsSplitConsensus`, `isSplitConsensus_iff`,
  `isReciprocalTrade_iff_exists_isSplitConsensus`,
  `CommunityNetwork.isReciprocalTrade_iff_exists_isSplitConsensus`.
* **Augmented Lagrangian**: `prosumerAugLagrangian`, `multiScenarioAugLagrangian`,
  `convexOn_prosumerAugLagrangian`, `continuous_prosumerAugLagrangian`,
  `exists_isMinOn_prosumerAugLagrangian`.
* **Auxiliary update & Appendix A.2 KKT**: `auxUpdatePairObjective`, `auxUpdateClosedForm`,
  `auxUpdateKKTMultiplier`, `auxUpdateClosedForm_skew`, `auxUpdateClosedForm_satisfies_kkt`,
  `auxUpdateClosedForm_isUniqueMin`.
* **Dual update & Goldstein acceleration**: `dualUpdate`, `dualUpdate_after_auxUpdate_symm`,
  `goldsteinNext`, `goldsteinSeq`, `one_le_goldsteinSeq`, `goldsteinSeq_lt_succ`,
  `goldsteinSeq_strictMono`, `two_pow_le_goldsteinSeq`, `goldsteinMomentum`,
  `goldsteinMomentum_nonneg`, `goldsteinMomentum_lt_one`.
* **Algorithm 1 & global social optimality**: `ADMMState`, `IsPrimalUpdate`,
  `exists_isPrimalUpdate`, `admmStep`, `primalResidual`, `dualResidual`, `IsADMMConverged`,
  `admm_stationary_isMinOn_communityTotalCost`.

## Source correspondence

Anchored to `MyManuscript25.tex` (`arXiv:2409.00493v1`):

* Section III-D: `IsSplitConsensus`, `isReciprocalTrade_iff_exists_isSplitConsensus`,
  `prosumerAugLagrangian`, `multiScenarioAugLagrangian`, `convexOn_prosumerAugLagrangian`,
  `exists_isMinOn_prosumerAugLagrangian`, `auxUpdatePairObjective`, `auxUpdateClosedForm`,
  `auxUpdateClosedForm_isUniqueMin`, `dualUpdate`, `dualUpdate_after_auxUpdate_symm`,
  `admm_stationary_isMinOn_communityTotalCost`.
* Algorithm 1: `goldsteinNext`, `goldsteinSeq`, `goldsteinMomentum`, `ADMMState`,
  `IsPrimalUpdate`, `admmStep`, `primalResidual`, `dualResidual`, `IsADMMConverged`.
* Appendix A.2: `auxUpdateKKTMultiplier`, `auxUpdateClosedForm_satisfies_kkt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00493

open scoped NNReal

section ConsensusSplitting

variable {N : Type*} {T : ℕ}

/-- Split-consensus reformulation `\eqref{re}` (`\eqref{re1}`–`\eqref{re2}`) introducing auxiliary
edge variables `zHat n m t` with `zHat n m t + zHat m n t = 0` and `(z n).p2pTrade m t = zHat n m t`
on all bilateral neighbor pairs `m ∈ (P n).neighbors`. -/
def IsSplitConsensus (P : N → ProsumerParams N T) (z : N → ProsumerSchedule N T)
    (zHat : N → N → Fin T → ℝ) : Prop :=
  (∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T, zHat n m t + zHat m n t = 0) ∧
    (∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T, (z n).p2pTrade m t = zHat n m t)

@[simp, grind =] theorem isSplitConsensus_iff {P : N → ProsumerParams N T}
    {z : N → ProsumerSchedule N T} {zHat : N → N → Fin T → ℝ} :
    IsSplitConsensus P z zHat ↔
      (∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T, zHat n m t + zHat m n t = 0) ∧
        (∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T, (z n).p2pTrade m t = zHat n m t) :=
  Iff.rfl

/-- Equivalence between bilateral trade reciprocity `\eqref{recipe1}` and existence of a
skew-symmetric consensus auxiliary field `zHat` satisfying `\eqref{re1}`–`\eqref{re2}`. -/
theorem isReciprocalTrade_iff_exists_isSplitConsensus {P : N → ProsumerParams N T}
    (hsym : ∀ n m : N, m ∈ (P n).neighbors ↔ n ∈ (P m).neighbors)
    (z : N → ProsumerSchedule N T) :
    IsReciprocalTrade P z ↔ ∃ zHat, IsSplitConsensus P z zHat := by
  refine ⟨fun hrec ↦ ⟨fun n m t ↦ (z n).p2pTrade m t, hrec, fun _ _ _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨zHat, hskew, heq⟩ n m hm t
  rw [heq n m hm t, heq m n ((hsym n m).mp hm) t]
  exact hskew n m hm t

/-- Specialization of split-consensus reciprocity equivalence to a `CommunityNetwork`. -/
theorem CommunityNetwork.isReciprocalTrade_iff_exists_isSplitConsensus (C : CommunityNetwork N T)
    (z : N → ProsumerSchedule N T) :
    IsReciprocalTrade C.params z ↔ ∃ zHat, IsSplitConsensus C.params z zHat :=
  Papers.arxiv_2409_00493.isReciprocalTrade_iff_exists_isSplitConsensus C.symm_neighbors z

end ConsensusSplitting

noncomputable section AugmentedLagrangian

variable {N : Type*} {T : ℕ}

private lemma sq_convex_comb_aux {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [← one_mul (a * x ^ 2 + b * y ^ 2), ← hab]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- Single-scenario augmented Lagrangian `\mathcal{L}_n(z_n; \hat{z}_n, \lambda_n)` for prosumer
`n` with penalty parameter `ρ` (single-scenario term of `\eqref{CKNN}`). -/
@[expose] def prosumerAugLagrangian (P : ProsumerParams N T) (Y : PriceScenario N T) (ρ : ℝ)
    (zHat lam : N → Fin T → ℝ) (z : ProsumerSchedule N T) : ℝ :=
  prosumerTotalCost P Y z +
    ∑ m ∈ P.neighbors, ∑ t : Fin T,
      (lam m t * (z.p2pTrade m t - zHat m t) + (ρ / 2) * (z.p2pTrade m t - zHat m t) ^ 2)

/-- Unfolding lemma for `prosumerAugLagrangian`. -/
theorem prosumerAugLagrangian_def (P : ProsumerParams N T) (Y : PriceScenario N T) (ρ : ℝ)
    (zHat lam : N → Fin T → ℝ) (z : ProsumerSchedule N T) :
    prosumerAugLagrangian P Y ρ zHat lam z = prosumerTotalCost P Y z +
      ∑ m ∈ P.neighbors, ∑ t : Fin T,
        (lam m t * (z.p2pTrade m t - zHat m t) + (ρ / 2) * (z.p2pTrade m t - zHat m t) ^ 2) :=
  rfl

/-- When `z.p2pTrade` matches `zHat` on all neighbors, `prosumerAugLagrangian` equals
`prosumerTotalCost`. -/
theorem prosumerAugLagrangian_eq_prosumerTotalCost_of_eq {P : ProsumerParams N T}
    (Y : PriceScenario N T) (ρ : ℝ) {zHat : N → Fin T → ℝ} (lam : N → Fin T → ℝ)
    {z : ProsumerSchedule N T} (heq : ∀ m ∈ P.neighbors, ∀ t : Fin T, z.p2pTrade m t = zHat m t) :
    prosumerAugLagrangian P Y ρ zHat lam z = prosumerTotalCost P Y z := by
  rw [prosumerAugLagrangian_def]
  have hzero :
      (∑ m ∈ P.neighbors, ∑ t : Fin T,
        (lam m t * (z.p2pTrade m t - zHat m t) + (ρ / 2) * (z.p2pTrade m t - zHat m t) ^ 2)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun t _ ↦ by simp [heq m hm t]
  rw [hzero, add_zero]

/-- Convexity of `prosumerAugLagrangian P Y ρ zHat lam` on `Set.univ` when `0 ≤ P.bessWeight`,
`0 ≤ P.shiftWeight`, and `0 ≤ ρ`. -/
theorem convexOn_prosumerAugLagrangian {P : ProsumerParams N T} (hb_wt : 0 ≤ P.bessWeight)
    (hs_wt : 0 ≤ P.shiftWeight) {ρ : ℝ} (hρ : 0 ≤ ρ) (Y : PriceScenario N T)
    (zHat lam : N → Fin T → ℝ) : ConvexOn ℝ Set.univ (prosumerAugLagrangian P Y ρ zHat lam) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hcost := (convexOn_prosumerTotalCost hb_wt hs_wt Y).2 trivial trivial ha hb hab
    (x := z₁) (y := z₂)
  have hpen :
      (∑ m ∈ P.neighbors, ∑ t : Fin T,
        (lam m t * ((a • z₁ + b • z₂).p2pTrade m t - zHat m t) +
          (ρ / 2) * ((a • z₁ + b • z₂).p2pTrade m t - zHat m t) ^ 2)) ≤
      a * (∑ m ∈ P.neighbors, ∑ t : Fin T,
        (lam m t * (z₁.p2pTrade m t - zHat m t) + (ρ / 2) * (z₁.p2pTrade m t - zHat m t) ^ 2)) +
      b * (∑ m ∈ P.neighbors, ∑ t : Fin T,
        (lam m t * (z₂.p2pTrade m t - zHat m t) + (ρ / 2) * (z₂.p2pTrade m t - zHat m t) ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    have hdiff : (a • z₁ + b • z₂).p2pTrade m t - zHat m t =
        a * (z₁.p2pTrade m t - zHat m t) + b * (z₂.p2pTrade m t - zHat m t) := by
      simp only [ProsumerSchedule.add_p2pTrade, ProsumerSchedule.smul_p2pTrade, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      nth_rw 1 [← one_mul (zHat m t)]; rw [← hab]; ring
    rw [hdiff]
    have hsq := sq_convex_comb_aux (x := z₁.p2pTrade m t - zHat m t)
      (y := z₂.p2pTrade m t - zHat m t) ha hb hab
    have hρ2 : 0 ≤ ρ / 2 := div_nonneg hρ (by norm_num)
    nlinarith
  simp only [prosumerAugLagrangian_def, smul_eq_mul] at hcost ⊢
  linarith

/-- Continuity of `prosumerAugLagrangian P Y ρ zHat lam` on `ProsumerSchedule N T`. -/
@[fun_prop] theorem continuous_prosumerAugLagrangian (P : ProsumerParams N T)
    (Y : PriceScenario N T) (ρ : ℝ) (zHat lam : N → Fin T → ℝ) :
    Continuous (prosumerAugLagrangian P Y ρ zHat lam) := by
  change Continuous (fun z ↦ prosumerAugLagrangian P Y ρ zHat lam z)
  simp only [prosumerAugLagrangian_def]
  exact (continuous_prosumerTotalCost P Y).add
    (continuous_finset_sum P.neighbors fun _ _ ↦ continuous_finset_sum _ fun _ _ ↦ by fun_prop)

/-- Weierstrass existence of a global minimizer for the decentralized primal subproblem
`\eqref{zupdate}` over `localFeasibleSet P` whenever `localFeasibleSet P` is nonempty. -/
theorem exists_isMinOn_prosumerAugLagrangian (P : ProsumerParams N T) (Y : PriceScenario N T)
    (ρ : ℝ) (zHat lam : N → Fin T → ℝ) (hne : (localFeasibleSet P).Nonempty) :
    ∃ zStar ∈ localFeasibleSet P,
      IsMinOn (prosumerAugLagrangian P Y ρ zHat lam) (localFeasibleSet P) zStar :=
  (isCompact_localFeasibleSet P).exists_isMinOn hne
    (continuous_prosumerAugLagrangian P Y ρ zHat lam).continuousOn

/-- Multi-scenario sample-averaged augmented Lagrangian `\eqref{CKNN}` across `S` scenarios. -/
@[expose] def multiScenarioAugLagrangian {S : ℕ} (P : ProsumerParams N T)
    (Y : Fin S → PriceScenario N T) (ρ : ℝ) (zHat lam : Fin S → N → Fin T → ℝ)
    (z : Fin S → ProsumerSchedule N T) : ℝ :=
  ∑ i : Fin S, prosumerAugLagrangian P (Y i) ρ (zHat i) (lam i) (z i)

/-- Unfolding lemma for `multiScenarioAugLagrangian`. -/
theorem multiScenarioAugLagrangian_def {S : ℕ} (P : ProsumerParams N T)
    (Y : Fin S → PriceScenario N T) (ρ : ℝ) (zHat lam : Fin S → N → Fin T → ℝ)
    (z : Fin S → ProsumerSchedule N T) :
    multiScenarioAugLagrangian P Y ρ zHat lam z =
      ∑ i : Fin S, prosumerAugLagrangian P (Y i) ρ (zHat i) (lam i) (z i) := rfl

/-- Convexity of `multiScenarioAugLagrangian` across all scenarios on `Set.univ`. -/
theorem convexOn_multiScenarioAugLagrangian {S : ℕ} {P : ProsumerParams N T}
    (hb_wt : 0 ≤ P.bessWeight) (hs_wt : 0 ≤ P.shiftWeight) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Y : Fin S → PriceScenario N T) (zHat lam : Fin S → N → Fin T → ℝ) :
    ConvexOn ℝ Set.univ (multiScenarioAugLagrangian P Y ρ zHat lam) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [multiScenarioAugLagrangian_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    (convexOn_prosumerAugLagrangian hb_wt hs_wt hρ (Y i) (zHat i) (lam i)).2
      trivial trivial ha hb hab

end AugmentedLagrangian

noncomputable section AuxiliaryUpdateKKT

variable {N : Type*} {T : ℕ}

/-- Pairwise edge objective `\eqref{auxUpdate}` minimized over `(\hat{z}_{nm}, \hat{z}_{mn})`
subject to `\hat{z}_{nm} + \hat{z}_{mn} = 0`. -/
@[expose] def auxUpdatePairObjective (lam_nm lam_mn z_nm z_mn ρ zHat_nm zHat_mn : ℝ) : ℝ :=
  -lam_nm * zHat_nm - lam_mn * zHat_mn +
    (ρ / 2) * (zHat_nm - z_nm) ^ 2 + (ρ / 2) * (zHat_mn - z_mn) ^ 2

/-- Unfolding lemma for `auxUpdatePairObjective`. -/
theorem auxUpdatePairObjective_def (lam_nm lam_mn z_nm z_mn ρ zHat_nm zHat_mn : ℝ) :
    auxUpdatePairObjective lam_nm lam_mn z_nm z_mn ρ zHat_nm zHat_mn =
      -lam_nm * zHat_nm - lam_mn * zHat_mn +
        (ρ / 2) * (zHat_nm - z_nm) ^ 2 + (ρ / 2) * (zHat_mn - z_mn) ^ 2 := rfl

/-- Closed-form auxiliary variable update derived in Appendix A.2 from the KKT system of
`\eqref{auxUpdate}`. -/
@[expose] def auxUpdateClosedForm (z : N → ProsumerSchedule N T) (lam : N → N → Fin T → ℝ)
    (ρ : ℝ) (n m : N) (t : Fin T) : ℝ :=
  ((z n).p2pTrade m t - (z m).p2pTrade n t) / 2 + (lam n m t - lam m n t) / (2 * ρ)

/-- Unfolding lemma for `auxUpdateClosedForm`. -/
theorem auxUpdateClosedForm_def (z : N → ProsumerSchedule N T) (lam : N → N → Fin T → ℝ)
    (ρ : ℝ) (n m : N) (t : Fin T) :
    auxUpdateClosedForm z lam ρ n m t =
      ((z n).p2pTrade m t - (z m).p2pTrade n t) / 2 + (lam n m t - lam m n t) / (2 * ρ) := rfl

/-- Lagrange multiplier `\nu` for `\hat{z}_{nm} + \hat{z}_{mn} = 0` in the Appendix A.2 KKT
system of `\eqref{auxUpdate}`. -/
@[expose] def auxUpdateKKTMultiplier (z : N → ProsumerSchedule N T) (lam : N → N → Fin T → ℝ)
    (ρ : ℝ) (n m : N) (t : Fin T) : ℝ :=
  (lam n m t + lam m n t) / 2 + ρ * ((z n).p2pTrade m t + (z m).p2pTrade n t) / 2

/-- Unfolding lemma for `auxUpdateKKTMultiplier`. -/
theorem auxUpdateKKTMultiplier_def (z : N → ProsumerSchedule N T) (lam : N → N → Fin T → ℝ)
    (ρ : ℝ) (n m : N) (t : Fin T) :
    auxUpdateKKTMultiplier z lam ρ n m t =
      (lam n m t + lam m n t) / 2 + ρ * ((z n).p2pTrade m t + (z m).p2pTrade n t) / 2 := rfl

/-- Skew-symmetry `\hat{z}_{nm} + \hat{z}_{mn} = 0` (`\eqref{re1}`) of `auxUpdateClosedForm`. -/
theorem auxUpdateClosedForm_skew (z : N → ProsumerSchedule N T) (lam : N → N → Fin T → ℝ)
    (ρ : ℝ) (n m : N) (t : Fin T) :
    auxUpdateClosedForm z lam ρ n m t + auxUpdateClosedForm z lam ρ m n t = 0 := by
  simp only [auxUpdateClosedForm_def]; ring

/-- Appendix A.2 KKT stationarity and feasibility verification for `\eqref{auxUpdate}` (`ρ ≠ 0`). -/
theorem auxUpdateClosedForm_satisfies_kkt (z : N → ProsumerSchedule N T)
    (lam : N → N → Fin T → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (n m : N) (t : Fin T) :
    let zHat_nm := auxUpdateClosedForm z lam ρ n m t
    let zHat_mn := auxUpdateClosedForm z lam ρ m n t
    let ν := auxUpdateKKTMultiplier z lam ρ n m t
    (-lam n m t + ρ * (zHat_nm - (z n).p2pTrade m t) + ν = 0) ∧
      (-lam m n t + ρ * (zHat_mn - (z m).p2pTrade n t) + ν = 0) ∧
      (zHat_nm + zHat_mn = 0) := by
  dsimp only
  refine ⟨?_, ?_, auxUpdateClosedForm_skew z lam ρ n m t⟩
  · simp only [auxUpdateClosedForm_def, auxUpdateKKTMultiplier_def]; field_simp [hρ]; ring
  · simp only [auxUpdateClosedForm_def, auxUpdateKKTMultiplier_def]; field_simp [hρ]; ring

/-- Exact quadratic excess identity for `auxUpdatePairObjective` on any skew-symmetric pair
`u + v = 0` when `ρ ≠ 0`. -/
theorem auxUpdatePairObjective_sub_closedForm (z : N → ProsumerSchedule N T)
    (lam : N → N → Fin T → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (n m : N) (t : Fin T) {u v : ℝ}
    (huv : u + v = 0) :
    auxUpdatePairObjective (lam n m t) (lam m n t) ((z n).p2pTrade m t) ((z m).p2pTrade n t)
        ρ u v -
      auxUpdatePairObjective (lam n m t) (lam m n t) ((z n).p2pTrade m t) ((z m).p2pTrade n t)
        ρ (auxUpdateClosedForm z lam ρ n m t) (auxUpdateClosedForm z lam ρ m n t) =
      (ρ / 2) * ((u - auxUpdateClosedForm z lam ρ n m t) ^ 2 +
        (v - auxUpdateClosedForm z lam ρ m n t) ^ 2) := by
  have hv : v = -u := eq_neg_of_add_eq_zero_right huv
  subst hv
  simp only [auxUpdatePairObjective_def, auxUpdateClosedForm_def]
  field_simp [hρ]; ring

/-- Global optimality and uniqueness of `auxUpdateClosedForm` for `\eqref{auxUpdate}` when `0 < ρ`:
over all `(u, v)` with `u + v = 0`, the closed-form pair achieves the unique global minimum. -/
theorem auxUpdateClosedForm_isUniqueMin (z : N → ProsumerSchedule N T)
    (lam : N → N → Fin T → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (n m : N) (t : Fin T) {u v : ℝ}
    (huv : u + v = 0) :
    auxUpdatePairObjective (lam n m t) (lam m n t) ((z n).p2pTrade m t) ((z m).p2pTrade n t)
        ρ (auxUpdateClosedForm z lam ρ n m t) (auxUpdateClosedForm z lam ρ m n t) ≤
      auxUpdatePairObjective (lam n m t) (lam m n t) ((z n).p2pTrade m t) ((z m).p2pTrade n t)
        ρ u v ∧
    (auxUpdatePairObjective (lam n m t) (lam m n t) ((z n).p2pTrade m t) ((z m).p2pTrade n t)
        ρ u v =
      auxUpdatePairObjective (lam n m t) (lam m n t) ((z n).p2pTrade m t) ((z m).p2pTrade n t)
        ρ (auxUpdateClosedForm z lam ρ n m t) (auxUpdateClosedForm z lam ρ m n t) ↔
      u = auxUpdateClosedForm z lam ρ n m t ∧ v = auxUpdateClosedForm z lam ρ m n t) := by
  have hexcess := auxUpdatePairObjective_sub_closedForm z lam hρ.ne' n m t huv
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hsq_nonneg : 0 ≤ (u - auxUpdateClosedForm z lam ρ n m t) ^ 2 +
      (v - auxUpdateClosedForm z lam ρ m n t) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨by linarith [mul_nonneg hρ2.le hsq_nonneg], ?_⟩
  rw [← sub_eq_zero, hexcess, mul_eq_zero, or_iff_right hρ2.ne']
  constructor
  · intro hsum
    have hu : (u - auxUpdateClosedForm z lam ρ n m t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v - auxUpdateClosedForm z lam ρ m n t)]
    have hv : (v - auxUpdateClosedForm z lam ρ m n t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u - auxUpdateClosedForm z lam ρ n m t)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hu), sub_eq_zero.mp (sq_eq_zero_iff.mp hv)⟩
  · rintro ⟨rfl, rfl⟩; simp

end AuxiliaryUpdateKKT

noncomputable section DualAndGoldstein

variable {N : Type*} {T : ℕ}

/-- Dual ascent update `\eqref{DDA}`:
`\lambda_{nm}^{\nu+1} = \lambda_{nm}^\nu + \rho (z_{nm}^{\nu+1} - \hat{z}_{nm}^{\nu+1})`. -/
@[expose] def dualUpdate (lam : N → N → Fin T → ℝ) (z : N → ProsumerSchedule N T)
    (zHat : N → N → Fin T → ℝ) (ρ : ℝ) (n m : N) (t : Fin T) : ℝ :=
  lam n m t + ρ * ((z n).p2pTrade m t - zHat n m t)

/-- Unfolding lemma for `dualUpdate`. -/
theorem dualUpdate_def (lam : N → N → Fin T → ℝ) (z : N → ProsumerSchedule N T)
    (zHat : N → N → Fin T → ℝ) (ρ : ℝ) (n m : N) (t : Fin T) :
    dualUpdate lam z zHat ρ n m t = lam n m t + ρ * ((z n).p2pTrade m t - zHat n m t) := rfl

/-- Applying `dualUpdate` immediately after `auxUpdateClosedForm` sets `lam' n m t` equal to
`auxUpdateKKTMultiplier z lam ρ n m t`. -/
theorem dualUpdate_after_auxUpdate_eq_kktMultiplier (z : N → ProsumerSchedule N T)
    (lam : N → N → Fin T → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (n m : N) (t : Fin T) :
    dualUpdate lam z (auxUpdateClosedForm z lam ρ) ρ n m t =
      auxUpdateKKTMultiplier z lam ρ n m t := by
  simp only [dualUpdate_def, auxUpdateClosedForm_def, auxUpdateKKTMultiplier_def]
  field_simp [hρ]; ring

/-- Edge symmetry invariant of the dual update: for `ρ ≠ 0`, applying `dualUpdate` after
`auxUpdateClosedForm` produces symmetric edge multipliers `lam' n m t = lam' m n t` identically. -/
theorem dualUpdate_after_auxUpdate_symm (z : N → ProsumerSchedule N T)
    (lam : N → N → Fin T → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (n m : N) (t : Fin T) :
    let zHat := auxUpdateClosedForm z lam ρ
    let lam' := dualUpdate lam z zHat ρ
    lam' n m t = lam' m n t := by
  dsimp only
  rw [dualUpdate_after_auxUpdate_eq_kktMultiplier z lam hρ n m t,
    dualUpdate_after_auxUpdate_eq_kktMultiplier z lam hρ m n t]
  simp only [auxUpdateKKTMultiplier_def]; ring

/-- One-step Goldstein acceleration parameter recurrence (Algorithm 1, line 13). -/
@[expose] def goldsteinNext (a : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + (4 * a) ^ 2)) / 2

/-- Unfolding lemma for `goldsteinNext`. -/
theorem goldsteinNext_def (a : ℝ) : goldsteinNext a = (1 + Real.sqrt (1 + (4 * a) ^ 2)) / 2 := rfl

/-- Canonical Goldstein acceleration sequence `(a^\nu)_{\nu \ge 0}` initialized at `a^0 = 1`. -/
@[expose] def goldsteinSeq : ℕ → ℝ
  | 0 => 1
  | ν + 1 => goldsteinNext (goldsteinSeq ν)

@[simp, grind =] theorem goldsteinSeq_zero : goldsteinSeq 0 = 1 := rfl

@[simp, grind =] theorem goldsteinSeq_succ (ν : ℕ) :
    goldsteinSeq (ν + 1) = goldsteinNext (goldsteinSeq ν) := rfl

/-- Lower bound `1 ≤ goldsteinSeq ν` for all `ν : ℕ`. -/
theorem one_le_goldsteinSeq (ν : ℕ) : 1 ≤ goldsteinSeq ν := by
  induction ν with
  | zero => simp
  | succ ν _ =>
    rw [goldsteinSeq_succ, goldsteinNext_def]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (4 * goldsteinSeq ν) ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (4 * goldsteinSeq ν) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (4 * goldsteinSeq ν)])
    linarith

/-- One-step strict growth `goldsteinSeq ν < goldsteinSeq (ν + 1)` for all `ν : ℕ`. -/
theorem goldsteinSeq_lt_succ (ν : ℕ) : goldsteinSeq ν < goldsteinSeq (ν + 1) := by
  have ha : 1 ≤ goldsteinSeq ν := one_le_goldsteinSeq ν
  rw [goldsteinSeq_succ, goldsteinNext_def]
  have hsq : (2 * goldsteinSeq ν - 1) ^ 2 < 1 + (4 * goldsteinSeq ν) ^ 2 := by nlinarith
  have hlt : 2 * goldsteinSeq ν - 1 < Real.sqrt (1 + (4 * goldsteinSeq ν) ^ 2) := by
    calc 2 * goldsteinSeq ν - 1
        = Real.sqrt ((2 * goldsteinSeq ν - 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (1 + (4 * goldsteinSeq ν) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

/-- Strict monotonicity of the Goldstein acceleration sequence `goldsteinSeq`. -/
theorem goldsteinSeq_strictMono : StrictMono goldsteinSeq :=
  strictMono_nat_of_lt_succ goldsteinSeq_lt_succ

/-- Exponential growth bound `2 ^ ν ≤ goldsteinSeq ν` for all `ν : ℕ`. -/
theorem two_pow_le_goldsteinSeq (ν : ℕ) : (2 : ℝ) ^ ν ≤ goldsteinSeq ν := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    have ha : 0 ≤ goldsteinSeq ν := le_trans zero_le_one (one_le_goldsteinSeq ν)
    rw [pow_succ', goldsteinSeq_succ, goldsteinNext_def]
    have hrt : 4 * goldsteinSeq ν ≤ Real.sqrt (1 + (4 * goldsteinSeq ν) ^ 2) := by
      calc 4 * goldsteinSeq ν
          = Real.sqrt ((4 * goldsteinSeq ν) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (1 + (4 * goldsteinSeq ν) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    linarith

/-- Goldstein dual extrapolation momentum coefficient `(a^\nu - 1) / a^{\nu+1}`. -/
@[expose] def goldsteinMomentum (ν : ℕ) : ℝ :=
  (goldsteinSeq ν - 1) / goldsteinSeq (ν + 1)

/-- Unfolding lemma for `goldsteinMomentum`. -/
theorem goldsteinMomentum_def (ν : ℕ) :
    goldsteinMomentum ν = (goldsteinSeq ν - 1) / goldsteinSeq (ν + 1) := rfl

/-- Nonnegativity `0 ≤ (goldsteinSeq ν - 1) / goldsteinSeq (ν + 1)`. -/
theorem goldsteinMomentum_nonneg (ν : ℕ) : 0 ≤ (goldsteinSeq ν - 1) / goldsteinSeq (ν + 1) :=
  div_nonneg (sub_nonneg.mpr (one_le_goldsteinSeq ν))
    (lt_of_lt_of_le zero_lt_one (one_le_goldsteinSeq (ν + 1))).le

/-- Strict upper bound `(goldsteinSeq ν - 1) / goldsteinSeq (ν + 1) < 1`. -/
theorem goldsteinMomentum_lt_one (ν : ℕ) : (goldsteinSeq ν - 1) / goldsteinSeq (ν + 1) < 1 := by
  have hpos : 0 < goldsteinSeq (ν + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_goldsteinSeq (ν + 1))
  exact (div_lt_one hpos).mpr (by linarith [goldsteinSeq_lt_succ ν])

end DualAndGoldstein

noncomputable section AlgorithmOneAndOptimality

variable {N : Type*} {T : ℕ}

/-- State `(z^\nu, \hat{z}^\nu, \lambda^\nu, \bar{\lambda}^\nu, a^\nu)` of the accelerated
consensus ADMM algorithm (Algorithm 1). -/
@[ext]
structure ADMMState (N : Type*) (T : ℕ) where
  /-- Current primal schedules `z_n^\nu` for each prosumer `n : N`. -/
  z : N → ProsumerSchedule N T
  /-- Current skew-symmetric consensus auxiliary variables `\hat{z}_{nm}^\nu`. -/
  zHat : N → N → Fin T → ℝ
  /-- Current dual multipliers `\lambda_{nm}^\nu`. -/
  lam : N → N → Fin T → ℝ
  /-- Extrapolated dual multipliers `\bar{\lambda}_{nm}^\nu` used in `\eqref{zupdate}`. -/
  lamBar : N → N → Fin T → ℝ
  /-- Current Goldstein acceleration parameters `a_{nm}^\nu`. -/
  accelParam : N → N → Fin T → ℝ

/-- Primal subproblem optimality condition `\eqref{zupdate}` for iterate `zNext`. -/
def IsPrimalUpdate (P : N → ProsumerParams N T) (Y : N → PriceScenario N T) (ρ : ℝ)
    (st : ADMMState N T) (zNext : N → ProsumerSchedule N T) : Prop :=
  ∀ n : N, zNext n ∈ localFeasibleSet (P n) ∧
    IsMinOn (prosumerAugLagrangian (P n) (Y n) ρ (st.zHat n) (st.lamBar n))
      (localFeasibleSet (P n)) (zNext n)

/-- Existence of a primal update `zNext` solving `\eqref{zupdate}` when every local feasible set is
nonempty. -/
theorem exists_isPrimalUpdate (P : N → ProsumerParams N T) (Y : N → PriceScenario N T) (ρ : ℝ)
    (st : ADMMState N T) (hne : ∀ n : N, (localFeasibleSet (P n)).Nonempty) :
    ∃ zNext, IsPrimalUpdate P Y ρ st zNext := by
  choose zNext hz hmin using fun n ↦
    exists_isMinOn_prosumerAugLagrangian (P n) (Y n) ρ (st.zHat n) (st.lamBar n) (hne n)
  exact ⟨zNext, fun n ↦ ⟨hz n, hmin n⟩⟩

/-- One full iteration of Algorithm 1: given primal iterate `zNext` from
`\eqref{zupdate}`, computes the closed-form auxiliary update `\eqref{auxUpdate}`, dual update
`\eqref{DDA}`, and Goldstein acceleration step. -/
@[expose] def admmStep (ρ : ℝ) (st : ADMMState N T) (zNext : N → ProsumerSchedule N T) :
    ADMMState N T :=
  let zHatNext := auxUpdateClosedForm zNext st.lamBar ρ
  let lamNext := dualUpdate st.lamBar zNext zHatNext ρ
  let accelNext := fun n m t ↦ goldsteinNext (st.accelParam n m t)
  let lamBarNext := fun n m t ↦
    lamNext n m t + ((st.accelParam n m t - 1) / accelNext n m t) * (lamNext n m t - st.lam n m t)
  { z := zNext
    zHat := zHatNext
    lam := lamNext
    lamBar := lamBarNext
    accelParam := accelNext }

/-- Unfolding lemma for `admmStep`. -/
theorem admmStep_def (ρ : ℝ) (st : ADMMState N T) (zNext : N → ProsumerSchedule N T) :
    admmStep ρ st zNext =
      let zHatNext := auxUpdateClosedForm zNext st.lamBar ρ
      let lamNext := dualUpdate st.lamBar zNext zHatNext ρ
      let accelNext := fun n m t ↦ goldsteinNext (st.accelParam n m t)
      let lamBarNext := fun n m t ↦
        lamNext n m t +
          ((st.accelParam n m t - 1) / accelNext n m t) * (lamNext n m t - st.lam n m t)
      { z := zNext, zHat := zHatNext, lam := lamNext, lamBar := lamBarNext,
        accelParam := accelNext } := rfl

/-- Skew-symmetry of `(admmStep ρ st zNext).zHat`. -/
theorem admmStep_zHat_skew (ρ : ℝ) (st : ADMMState N T) (zNext : N → ProsumerSchedule N T)
    (n m : N) (t : Fin T) :
    (admmStep ρ st zNext).zHat n m t + (admmStep ρ st zNext).zHat m n t = 0 :=
  auxUpdateClosedForm_skew zNext st.lamBar ρ n m t

/-- Edge symmetry of `(admmStep ρ st zNext).lam` whenever `ρ ≠ 0`. -/
theorem admmStep_lam_symm {ρ : ℝ} (hρ : ρ ≠ 0) (st : ADMMState N T)
    (zNext : N → ProsumerSchedule N T) (n m : N) (t : Fin T) :
    (admmStep ρ st zNext).lam n m t = (admmStep ρ st zNext).lam m n t :=
  dualUpdate_after_auxUpdate_symm zNext st.lamBar hρ n m t

/-- Primal consensus residual `\max_{n, m \in \mathcal{N}_n, t} |z_{nm}(t) - \hat{z}_{nm}(t)|`. -/
@[expose] def primalResidual [Fintype N] (P : N → ProsumerParams N T)
    (z : N → ProsumerSchedule N T) (zHat : N → N → Fin T → ℝ) : ℝ :=
  ((Finset.univ.sup fun n : N ↦ (P n).neighbors.sup fun m ↦
    Finset.univ.sup fun t : Fin T ↦ Real.toNNReal |(z n).p2pTrade m t - zHat n m t|) : ℝ≥0)

/-- Unfolding lemma for `primalResidual`. -/
theorem primalResidual_def [Fintype N] (P : N → ProsumerParams N T)
    (z : N → ProsumerSchedule N T) (zHat : N → N → Fin T → ℝ) :
    primalResidual P z zHat =
      ((Finset.univ.sup fun n : N ↦ (P n).neighbors.sup fun m ↦
        Finset.univ.sup fun t : Fin T ↦ Real.toNNReal |(z n).p2pTrade m t - zHat n m t|) : ℝ≥0) :=
  rfl

/-- Nonnegativity of `primalResidual`. -/
theorem primalResidual_nonneg [Fintype N] (P : N → ProsumerParams N T)
    (z : N → ProsumerSchedule N T) (zHat : N → N → Fin T → ℝ) :
    0 ≤ primalResidual P z zHat := NNReal.coe_nonneg _

/-- Entrywise upper bound by `primalResidual` on every neighbor edge and period. -/
theorem abs_sub_le_primalResidual [Fintype N] {P : N → ProsumerParams N T}
    {z : N → ProsumerSchedule N T} {zHat : N → N → Fin T → ℝ} {n m : N}
    (hm : m ∈ (P n).neighbors) (t : Fin T) :
    |(z n).p2pTrade m t - zHat n m t| ≤ primalResidual P z zHat := by
  have h1 : Real.toNNReal |(z n).p2pTrade m t - zHat n m t| ≤
      Finset.univ.sup fun s : Fin T ↦ Real.toNNReal |(z n).p2pTrade m s - zHat n m s| :=
    Finset.le_sup (f := fun s : Fin T ↦ Real.toNNReal |(z n).p2pTrade m s - zHat n m s|)
      (Finset.mem_univ t)
  have h2 : (Finset.univ.sup fun s : Fin T ↦ Real.toNNReal |(z n).p2pTrade m s - zHat n m s|) ≤
      (P n).neighbors.sup fun k ↦
        Finset.univ.sup fun s : Fin T ↦ Real.toNNReal |(z n).p2pTrade k s - zHat n k s| :=
    Finset.le_sup (f := fun k ↦
      Finset.univ.sup fun s : Fin T ↦ Real.toNNReal |(z n).p2pTrade k s - zHat n k s|) hm
  have h3 : ((P n).neighbors.sup fun k ↦
      Finset.univ.sup fun s : Fin T ↦ Real.toNNReal |(z n).p2pTrade k s - zHat n k s|) ≤
      Finset.univ.sup fun i : N ↦ (P i).neighbors.sup fun k ↦
        Finset.univ.sup fun s : Fin T ↦ Real.toNNReal |(z i).p2pTrade k s - zHat i k s| :=
    Finset.le_sup (f := fun i : N ↦ (P i).neighbors.sup fun k ↦
      Finset.univ.sup fun s : Fin T ↦ Real.toNNReal |(z i).p2pTrade k s - zHat i k s|)
      (Finset.mem_univ n)
  calc |(z n).p2pTrade m t - zHat n m t|
      = ((Real.toNNReal |(z n).p2pTrade m t - zHat n m t|) : ℝ) :=
        (Real.coe_toNNReal _ (abs_nonneg _)).symm
    _ ≤ primalResidual P z zHat := NNReal.coe_le_coe.mpr (h1.trans (h2.trans h3))

/-- Characterization of `primalResidual P z zHat ≤ epsN` for `0 ≤ epsN`. -/
theorem primalResidual_le_iff [Fintype N] {P : N → ProsumerParams N T}
    {z : N → ProsumerSchedule N T} {zHat : N → N → Fin T → ℝ} {epsN : ℝ} (heps : 0 ≤ epsN) :
    primalResidual P z zHat ≤ epsN ↔
      ∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T, |(z n).p2pTrade m t - zHat n m t| ≤ epsN := by
  refine ⟨fun h n m hm t ↦ (abs_sub_le_primalResidual hm t).trans h, fun hall ↦ ?_⟩
  rw [primalResidual_def, ← Real.coe_toNNReal epsN heps, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine fun n _ ↦ Finset.sup_le_iff.mpr fun m hm ↦ Finset.sup_le_iff.mpr fun t _ ↦ ?_
  exact Real.toNNReal_le_toNNReal (hall n m hm t)

/-- Vanishing of `primalResidual` characterizes exact edge consensus
`(z n).p2pTrade m t = zHat n m t`. -/
theorem primalResidual_eq_zero_iff [Fintype N] {P : N → ProsumerParams N T}
    {z : N → ProsumerSchedule N T} {zHat : N → N → Fin T → ℝ} :
    primalResidual P z zHat = 0 ↔
      ∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T, (z n).p2pTrade m t = zHat n m t := by
  rw [le_antisymm_iff, and_iff_left (primalResidual_nonneg P z zHat), primalResidual_le_iff le_rfl]
  simp [sub_eq_zero]

/-- Dual consensus residual
`\max_{n, m \in \mathcal{N}_n, t} |\rho (\hat{z}_{nm}^{\nu+1} - \hat{z}_{nm}^\nu)|`. -/
@[expose] def dualResidual [Fintype N] (P : N → ProsumerParams N T) (ρ : ℝ)
    (zHatNext zHat : N → N → Fin T → ℝ) : ℝ :=
  ((Finset.univ.sup fun n : N ↦ (P n).neighbors.sup fun m ↦
    Finset.univ.sup fun t : Fin T ↦ Real.toNNReal |ρ * (zHatNext n m t - zHat n m t)|) : ℝ≥0)

/-- Unfolding lemma for `dualResidual`. -/
theorem dualResidual_def [Fintype N] (P : N → ProsumerParams N T) (ρ : ℝ)
    (zHatNext zHat : N → N → Fin T → ℝ) :
    dualResidual P ρ zHatNext zHat =
      ((Finset.univ.sup fun n : N ↦ (P n).neighbors.sup fun m ↦
        Finset.univ.sup fun t : Fin T ↦ Real.toNNReal |ρ * (zHatNext n m t - zHat n m t)|) : ℝ≥0) :=
  rfl

/-- Nonnegativity of `dualResidual`. -/
theorem dualResidual_nonneg [Fintype N] (P : N → ProsumerParams N T) (ρ : ℝ)
    (zHatNext zHat : N → N → Fin T → ℝ) :
    0 ≤ dualResidual P ρ zHatNext zHat := NNReal.coe_nonneg _

/-- Algorithm 1 stopping criterion `\max \|z_{nm} - \hat{z}_{nm}\| \le \epsilon_N` (line 16). -/
def IsADMMConverged [Fintype N] (P : N → ProsumerParams N T) (z : N → ProsumerSchedule N T)
    (zHat : N → N → Fin T → ℝ) (epsN : ℝ) : Prop :=
  primalResidual P z zHat ≤ epsN

@[simp, grind =] theorem isADMMConverged_iff [Fintype N] {P : N → ProsumerParams N T}
    {z : N → ProsumerSchedule N T} {zHat : N → N → Fin T → ℝ} {epsN : ℝ} :
    IsADMMConverged P z zHat epsN ↔ primalResidual P z zHat ≤ epsN := Iff.rfl

/-- Saddle-point / stationary-point global social optimality theorem: if `z` is locally feasible
for every prosumer, `(z, zHat)` satisfies split consensus `\eqref{re}`, `lam` is edge-symmetric
(`lam n m t = lam m n t` on neighbor edges), and each `z n` minimizes its local augmented
Lagrangian over `localFeasibleSet (P n)`, then `z ∈ coupledFeasibleSet P` and `z` globally
minimizes `communityTotalCost P Y` over `coupledFeasibleSet P`. -/
theorem admm_stationary_isMinOn_communityTotalCost [Fintype N] {P : N → ProsumerParams N T}
    (hsym : ∀ n m : N, m ∈ (P n).neighbors ↔ n ∈ (P m).neighbors)
    (hb_wt : ∀ n : N, 0 ≤ (P n).bessWeight) (hs_wt : ∀ n : N, 0 ≤ (P n).shiftWeight)
    {Y : N → PriceScenario N T} {ρ : ℝ} {z : N → ProsumerSchedule N T}
    {zHat lam : N → N → Fin T → ℝ}
    (hz_feas : ∀ n : N, z n ∈ localFeasibleSet (P n))
    (hsplit : IsSplitConsensus P z zHat)
    (hlam : ∀ n : N, ∀ m ∈ (P n).neighbors, ∀ t : Fin T, lam n m t = lam m n t)
    (hmin : ∀ n : N,
      IsMinOn (prosumerAugLagrangian (P n) (Y n) ρ (zHat n) (lam n))
        (localFeasibleSet (P n)) (z n)) :
    z ∈ coupledFeasibleSet P ∧ IsMinOn (communityTotalCost P Y) (coupledFeasibleSet P) z := by
  have hrec : IsReciprocalTrade P z :=
    (isReciprocalTrade_iff_exists_isSplitConsensus hsym z).mpr ⟨zHat, hsplit⟩
  refine ⟨⟨hz_feas, hrec⟩, fun z' hz' ↦ ?_⟩
  change communityTotalCost P Y z ≤ communityTotalCost P Y z'
  let Q : ℝ := ∑ n : N, ∑ m ∈ (P n).neighbors, ∑ t : Fin T,
    (ρ / 2) * ((z' n).p2pTrade m t - zHat n m t) ^ 2
  have hdual_zero :
      (∑ n : N, ∑ m ∈ (P n).neighbors, ∑ t : Fin T,
        lam n m t * ((z' n).p2pTrade m t - zHat n m t)) = 0 := by
    classical
    have hind : ∀ n : N,
        (∑ m ∈ (P n).neighbors, ∑ t : Fin T, lam n m t * ((z' n).p2pTrade m t - zHat n m t)) =
          ∑ m : N, if m ∈ (P n).neighbors then
            ∑ t : Fin T, lam n m t * ((z' n).p2pTrade m t - zHat n m t) else 0 := fun n ↦ by
      rw [← Finset.sum_filter]; congr 1; ext m; simp
    simp_rw [hind]
    have hdouble :
        (∑ n : N, ∑ m : N, if m ∈ (P n).neighbors then
            ∑ t : Fin T, lam n m t * ((z' n).p2pTrade m t - zHat n m t) else 0) +
          (∑ n : N, ∑ m : N, if m ∈ (P n).neighbors then
            ∑ t : Fin T, lam n m t * ((z' n).p2pTrade m t - zHat n m t) else 0) = 0 := by
      nth_rw 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmn : m ∈ (P n).neighbors
      · have hnm : n ∈ (P m).neighbors := (hsym n m).mp hmn
        simp only [hmn, hnm, ↓reduceIte, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have h1 := hlam n m hmn t
        have h2 := hz'.2 n m hmn t
        have h3 := hsplit.1 n m hmn t
        linear_combination
          ((z' n).p2pTrade m t - zHat n m t) * h1 + lam m n t * h2 - lam m n t * h3
      · have hnm : n ∉ (P m).neighbors := fun h ↦ hmn ((hsym n m).mpr h)
        simp [hmn, hnm]
    linarith
  have hθ_bound : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      communityTotalCost P Y z ≤ communityTotalCost P Y z' + θ * Q := by
    intro θ hθ0 hθ1
    have hnode : ∀ n : N,
        prosumerTotalCost (P n) (Y n) (z n) ≤
          prosumerTotalCost (P n) (Y n) (z' n) +
            (∑ m ∈ (P n).neighbors, ∑ t : Fin T,
              lam n m t * ((z' n).p2pTrade m t - zHat n m t)) +
            θ * (∑ m ∈ (P n).neighbors, ∑ t : Fin T,
              (ρ / 2) * ((z' n).p2pTrade m t - zHat n m t) ^ 2) := by
      intro n
      let w : ProsumerSchedule N T := (1 - θ) • z n + θ • z' n
      have hw_mem : w ∈ localFeasibleSet (P n) :=
        convex_localFeasibleSet (P n) (hz_feas n) (hz'.1 n) (by linarith) hθ0.le (by ring)
      have hopt : prosumerAugLagrangian (P n) (Y n) ρ (zHat n) (lam n) (z n) ≤
          prosumerAugLagrangian (P n) (Y n) ρ (zHat n) (lam n) w := hmin n hw_mem
      rw [prosumerAugLagrangian_eq_prosumerTotalCost_of_eq (Y n) ρ (lam n) (hsplit.2 n),
        prosumerAugLagrangian_def] at hopt
      have hconv := (convexOn_prosumerTotalCost (hb_wt n) (hs_wt n) (Y n)).2
      have hcost_conv := @hconv (z n) trivial (z' n) trivial (1 - θ) θ
        (by linarith) hθ0.le (by ring)
      have hpen_eq :
          (∑ m ∈ (P n).neighbors, ∑ t : Fin T,
            (lam n m t * (w.p2pTrade m t - zHat n m t) +
              (ρ / 2) * (w.p2pTrade m t - zHat n m t) ^ 2)) =
          θ * (∑ m ∈ (P n).neighbors, ∑ t : Fin T,
              lam n m t * ((z' n).p2pTrade m t - zHat n m t)) +
            θ * (θ * (∑ m ∈ (P n).neighbors, ∑ t : Fin T,
              (ρ / 2) * ((z' n).p2pTrade m t - zHat n m t) ^ 2)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        have hw_diff : w.p2pTrade m t - zHat n m t =
            θ * ((z' n).p2pTrade m t - zHat n m t) := by
          simp only [w, ProsumerSchedule.add_p2pTrade, ProsumerSchedule.smul_p2pTrade,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsplit.2 n m hm t]
          ring
        rw [hw_diff]; ring
      rw [hpen_eq] at hopt
      simp only [smul_eq_mul] at hcost_conv
      have hmul : θ * prosumerTotalCost (P n) (Y n) (z n) ≤
          θ * (prosumerTotalCost (P n) (Y n) (z' n) +
            (∑ m ∈ (P n).neighbors, ∑ t : Fin T,
              lam n m t * ((z' n).p2pTrade m t - zHat n m t)) +
            θ * (∑ m ∈ (P n).neighbors, ∑ t : Fin T,
              (ρ / 2) * ((z' n).p2pTrade m t - zHat n m t) ^ 2)) := by
        linarith
      exact le_of_mul_le_mul_left hmul hθ0
    have hsum := Finset.sum_le_sum fun n (_ : n ∈ (Finset.univ : Finset N)) ↦ hnode n
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← communityTotalCost_def] at hsum
    have hQeq : (ρ / 2) * (∑ i : N, ∑ m ∈ (P i).neighbors, ∑ t : Fin T,
        ((z' i).p2pTrade m t - zHat i m t) ^ 2) = Q := by simp only [Q, Finset.mul_sum]
    rw [hQeq, hdual_zero, add_zero] at hsum
    exact hsum
  by_cases hQ : Q ≤ 0
  · linarith [hθ_bound 1 zero_lt_one le_rfl]
  · push Not at hQ
    by_contra hlt
    push Not at hlt
    set δ : ℝ := communityTotalCost P Y z - communityTotalCost P Y z'
    have hδ : 0 < δ := sub_pos.mpr hlt
    let θ : ℝ := min 1 (δ / (2 * Q))
    have hθ0 : 0 < θ := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hθ1 : θ ≤ 1 := min_le_left 1 _
    have hθQ : θ * Q ≤ δ / 2 := by
      calc θ * Q ≤ (δ / (2 * Q)) * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le
        _ = δ / 2 := by field_simp [hQ.ne']
    linarith [hθ_bound θ hθ0 hθ1]

end AlgorithmOneAndOptimality

end Papers.arxiv_2409_00493
