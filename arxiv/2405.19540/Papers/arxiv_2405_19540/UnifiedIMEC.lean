module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Sokota, Dylan Sam, Christian
   Schroeder de Witt, Spencer Compton, Jakob Foerster, J. Zico Kolter, "Computing Low-Entropy
   Couplings for Large-Support Distributions", arXiv:2405.19540 (v1),
   https://arxiv.org/abs/2405.19540v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19540.CouplingAndPartitions

/-!
# Unification of Iterative Minimum-Entropy Coupling: Theory, Greediness, TIMEC, and FIMEC

Formalization of the unified partition-based framework for Iterative Minimum-Entropy Coupling
(IMEC) and its tabular (TIMEC) and factored (FIMEC) specializations from Sokota, Sam, Schroeder de
Witt, Compton, Foerster, and Kolter, *Computing Low-Entropy Couplings for Large-Support
Distributions* (`arXiv:2405.19540v1`):
1. **Autoregressive Marginals, Generative Equivalence, and Couplings**: `autoregressiveExtend`,
   `forward_inverse_generative_equiv`, one-step updates (`imecLocalCoupling`, `imecStepCoupling`,
   `condNext_imecStepCoupling_eq_blockCond`), the $m$-step chain (`PrefixSpace`,
   `autoregressiveMarginal`, `imecChainCoupling`, `imecChainCouplingWith`), and the multi-step
   forward/inverse generative processes (`imecForwardCond`, `imecForwardPrefix`,
   `imecForwardJoint`, `imecInverseJoint`, `imecForwardJoint_eq_imecChainCouplingWith`,
   `imecInverseJoint_eq_imecChainCouplingWith`, `imecForwardJoint_eq_imecInverseJoint`).
2. **Maximum-Entropy Partitions, Conditional Chain Rule, and Greediness**:
   `IsMaxEntropyPartitionIn`, `exists_isMaxEntropyPartitionIn`, lifting exact and
   $\varepsilon$-approximate MECs, conditional entropy `condEntropy`, slice decomposition
   `jointEntropy_eq_add_sum_sliceCoupling`, and greedy step-wise optimality
   (`jointEntropy_imecStepCoupling_le_add_eps`,
   `jointEntropy_imecChainCouplingWith_succ_le_add_eps`).
3. **TIMEC, FIMEC, Factorability, and Partition Size Bounds**: `timecPartitionSet`, `coordProj`,
   `coordMarginal`, `IsFactorablePMF`, `productPMF`, `fimecCoordPartition`, `fimecPartitionSet`,
   `coordMarginal_posteriorPMF_fimec_of_ne`, `coordMarginal_posteriorPMF_fimec_self`,
   `isFactorablePMF_posteriorPMF_fimec`, `card_singletonPartition_blocks`,
   `card_fimecCoordPartition_blocks`, and `card_fimecPartitionSet_le`.

## Main declarations

- `Papers.arxiv_2405_19540.autoregressiveExtend`,
  `Papers.arxiv_2405_19540.forward_inverse_generative_equiv`,
  `Papers.arxiv_2405_19540.imecLocalCoupling`, `Papers.arxiv_2405_19540.imecStepCoupling`,
  `Papers.arxiv_2405_19540.condNext_imecStepCoupling_eq_blockCond`,
  `Papers.arxiv_2405_19540.isPMFCoupling_imecStepCoupling`,
  `Papers.arxiv_2405_19540.imecChainCoupling`,
  `Papers.arxiv_2405_19540.isPMFCoupling_imecChainCoupling`,
  `Papers.arxiv_2405_19540.imecChainCouplingWith`,
  `Papers.arxiv_2405_19540.isPMFCoupling_imecChainCouplingWith`,
  `Papers.arxiv_2405_19540.imecChainCoupling_eq_imecChainCouplingWith`,
  `Papers.arxiv_2405_19540.imecForwardCond`,
  `Papers.arxiv_2405_19540.imecForwardCond_apply_of_ne_zero`,
  `Papers.arxiv_2405_19540.imecForwardPrefix`,
  `Papers.arxiv_2405_19540.imecForwardJoint`,
  `Papers.arxiv_2405_19540.imecInverseJoint`,
  `Papers.arxiv_2405_19540.imecForwardJoint_eq_imecChainCouplingWith`,
  `Papers.arxiv_2405_19540.imecInverseJoint_eq_imecChainCouplingWith`,
  `Papers.arxiv_2405_19540.imecForwardJoint_eq_imecInverseJoint`.
- `Papers.arxiv_2405_19540.IsMaxEntropyPartitionIn`,
  `Papers.arxiv_2405_19540.exists_isMaxEntropyPartitionIn`,
  `Papers.arxiv_2405_19540.isApproxMEC_liftBlockCoupling_of_isZeroProbEquivSingleton`,
  `Papers.arxiv_2405_19540.condEntropy`, `Papers.arxiv_2405_19540.sliceCoupling`,
  `Papers.arxiv_2405_19540.jointEntropy_eq_add_sum_sliceCoupling`,
  `Papers.arxiv_2405_19540.jointEntropy_imecStepCoupling_le_add_eps`,
  `Papers.arxiv_2405_19540.condEntropy_imecStepCoupling_le_add_eps`,
  `Papers.arxiv_2405_19540.jointEntropy_imecChainCouplingWith_succ_le_add_eps`,
  `Papers.arxiv_2405_19540.condEntropy_imecChainCouplingWith_succ_le_add_eps`.
- `Papers.arxiv_2405_19540.timecPartitionSet`, `Papers.arxiv_2405_19540.coordMarginal`,
  `Papers.arxiv_2405_19540.IsFactorablePMF`, `Papers.arxiv_2405_19540.productPMF`,
  `Papers.arxiv_2405_19540.fimecCoordPartition`, `Papers.arxiv_2405_19540.fimecPartitionSet`,
  `Papers.arxiv_2405_19540.liftBlockCoupling_fimecCoordPartition_eq_mul_prod_erase`,
  `Papers.arxiv_2405_19540.coordMarginal_posteriorPMF_fimec_of_ne`,
  `Papers.arxiv_2405_19540.coordMarginal_posteriorPMF_fimec_self`,
  `Papers.arxiv_2405_19540.isFactorablePMF_posteriorPMF_fimec`,
  `Papers.arxiv_2405_19540.card_singletonPartition_blocks`,
  `Papers.arxiv_2405_19540.card_fimecCoordPartition_blocks`,
  `Papers.arxiv_2405_19540.card_fimecPartitionSet_le`.

## Source correspondence

In `uai2024-template.tex`:
- Sections 2.3, 2.4, 3, and Appendix A (Algorithms 1–3 and 5–7, lines 186–250, 271–308, 682–728):
  `autoregressiveExtend`, `bind_posteriorPMF_eq`, `bind_posteriorPMF_swap_eq`,
  `forward_inverse_generative_equiv`, `imecLocalCoupling`, `imecStepCoupling`,
  `blockPMF_posteriorPMF_ne_zero_of_ne_zero`, `condNext_imecStepCoupling_eq_blockCond`,
  `imecForwardCond`, `imecForwardCond_apply_of_ne_zero`,
  `imecForwardCond_apply_eq_condNext_of_ne_zero`, `imecForwardPrefix`, `imecForwardJoint`,
  `imecInverseJoint`, `imecForwardJoint_eq_imecChainCouplingWith`,
  `imecInverseJoint_eq_imecChainCouplingWith`, `imecForwardJoint_eq_imecInverseJoint`.
- Section 3.1 (Proposition 3.1 `\label{prop:coupling}`, lines 313–316) and Appendix B.2
  (lines 760–789): `imecStepCoupling_apply_of_isPMFCoupling`, `map_prefix_imecStepCoupling`,
  `isPMFCoupling_imecStepCoupling`, `PrefixSpace`, `autoregressiveMarginal`, `imecChainCoupling`,
  `isPMFCoupling_imecChainCoupling`, `imecChainCouplingWith`,
  `isPMFCoupling_imecChainCouplingWith`, `imecChainCoupling_eq_imecChainCouplingWith`.
- Section 3.1 (Proposition 3.2 `\label{prop:greediness}`, lines 318–321) and Appendix B.3
  (lines 791–810): `IsMaxEntropyPartitionIn`, `exists_isMaxEntropyPartitionIn`,
  `isApproxMEC_liftBlockCoupling_of_isZeroProbEquivSingleton`,
  `isMinimumEntropyCoupling_liftBlockCoupling_of_isZeroProbEquivSingleton`, `condEntropy`,
  `sliceCoupling`, `jointEntropy_eq_add_sum_sliceCoupling`,
  `jointEntropy_imecStepCoupling_le_add_eps`, `condEntropy_imecStepCoupling_le_add_eps`,
  `jointEntropy_imecStepCoupling_le`, `condEntropy_imecStepCoupling_le`,
  `jointEntropy_imecChainCouplingWith_succ_le_add_eps`,
  `condEntropy_imecChainCouplingWith_succ_le_add_eps`.
- Section 2.4 (Assumption 2.1 `\label{ass:fact}`, lines 221–223) and Section 3.2 (lines 330–362):
  `timecPartitionSet`, `isMaxEntropyPartitionIn_timecPartitionSet_iff`, `coordProj`,
  `coordMarginal`, `IsFactorablePMF`, `productPMF`, `fimecCoordPartition`, `fimecPartitionSet`,
  `partitionEntropy_fimecCoordPartition`, `liftBlockCoupling_fimecCoordPartition_eq_mul_prod_erase`,
  `coordMarginal_posteriorPMF_fimec_of_ne`, `coordMarginal_posteriorPMF_fimec_self`,
  `isFactorablePMF_posteriorPMF_fimec`.
- Section 3.1–3.2 and Appendix B.1 (partition size ingredients for Proposition 3.3, Corollary 3.4,
  and Corollary 3.5, lines 325–362, 731–758): `card_singletonPartition_blocks`,
  `card_fimecCoordPartition_blocks`, `card_fimecPartitionSet_le`.

## Formalization Notes

None.
-/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2405_19540
/-! ## Autoregressive Marginals, Generative Processes, and Inductive Couplings -/
section AutoregressiveAndGenerative
variable {X Y H : Type*}
/-- One-step autoregressive marginal extension $\nu(h, y) = \nu_H(h) \cdot \nu_{\mathrm{Cond}}(y
\mid h)$ induced by a prefix marginal $\nu_H : \mathrm{PMF}(H)$ and a conditional kernel
$\nu_{\mathrm{Cond}} : H \to \mathrm{PMF}(Y)$. -/
def autoregressiveExtend (νH : PMF H) (νCond : H → PMF Y) : PMF (H × Y) :=
  νH.bind fun h ↦ (νCond h).map fun y ↦ (h, y)
/-- Definitional unfolding of `autoregressiveExtend`. -/
lemma autoregressiveExtend_def (νH : PMF H) (νCond : H → PMF Y) :
    autoregressiveExtend νH νCond = νH.bind fun h ↦ (νCond h).map fun y ↦ (h, y) := rfl
/-- Pointwise evaluation of `autoregressiveExtend νH νCond` at `z = (z.1, z.2)`. -/
@[simp, grind =] lemma autoregressiveExtend_apply (νH : PMF H) (νCond : H → PMF Y) (z : H × Y) :
    autoregressiveExtend νH νCond z = νH z.1 * νCond z.1 z.2 := by
  classical
  rcases z with ⟨h, y⟩; rw [autoregressiveExtend_def, PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'; simp [hy'.symm]
  · intro h' hh'
    rw [PMF.map_apply, (tsum_congr fun y' ↦ by simp [hh'.symm]).trans tsum_zero, mul_zero]
/-- The first marginal of `autoregressiveExtend νH νCond` recovers the prefix marginal `νH`. -/
@[simp, grind =] theorem map_fst_autoregressiveExtend (νH : PMF H) (νCond : H → PMF Y) :
    (autoregressiveExtend νH νCond).map Prod.fst = νH := by
  refine (PMF.map_fst_eq_iff _ νH).2 fun h ↦ ?_
  simp_rw [autoregressiveExtend_apply, ENNReal.tsum_mul_left, (νCond h).tsum_coe, mul_one]
/-- When $\nu_H(h) \ne 0$, the conditional distribution of $Y$ given $H = h$ under
`autoregressiveExtend νH νCond` recovers $\nu_{\mathrm{Cond}}(h)$. -/
theorem posteriorPMF_swap_autoregressiveExtend [Fintype Y] (νH : PMF H) (νCond : H → PMF Y)
    {h : H} (hh : νH h ≠ 0) :
    posteriorPMF ((autoregressiveExtend νH νCond).map Prod.swap) h = νCond h := by
  have hsnd : ((autoregressiveExtend νH νCond).map Prod.swap).map Prod.snd = νH := by
    rw [PMF.map_comp, show Prod.snd ∘ (Prod.swap : H × Y → Y × H) = Prod.fst from rfl,
      map_fst_autoregressiveExtend]
  have hh' : ((autoregressiveExtend νH νCond).map Prod.swap).map Prod.snd h ≠ 0 := by rwa [hsnd]
  have hswap_apply : ∀ y : Y,
      (autoregressiveExtend νH νCond).map Prod.swap (y, h) = νH h * νCond h y := fun y ↦ by
    classical
    rw [PMF.map_apply, tsum_eq_single (h, y)]
    · simp [autoregressiveExtend_apply]
    · rintro ⟨h', y'⟩ hne
      have hne' : ¬(y = y' ∧ h = h') := fun ⟨hy, hh⟩ ↦ hne (Prod.ext hh.symm hy.symm)
      simp [Prod.ext_iff, hne']
  ext y; rw [posteriorPMF_apply_of_ne_zero hh', hsnd, hswap_apply, mul_comm (νH h), mul_assoc,
    ENNReal.mul_inv_cancel hh (νH.apply_ne_top h), mul_one]
/-- Sampling $Y \sim \gamma_Y$ followed by $X \sim \gamma(X \mid Y = y)$ (`posteriorPMF γ y`)
recovers the joint distribution $\gamma : \mathrm{PMF}(X \times Y)$. -/
theorem bind_posteriorPMF_eq [Fintype X] (γ : PMF (X × Y)) :
    (γ.map Prod.snd).bind (fun y ↦ (posteriorPMF γ y).map fun x ↦ (x, y)) = γ := by
  classical
  ext ⟨x, y⟩; rw [PMF.bind_apply, tsum_eq_single y]
  · have hmap : (posteriorPMF γ y).map (fun x' ↦ (x', y)) (x, y) = posteriorPMF γ y x := by
      rw [PMF.map_apply, tsum_eq_single x]
      · simp
      · intro x' hx'; simp [hx'.symm]
    rw [hmap]
    by_cases hy : γ.map Prod.snd y = 0
    · have hγ0 : γ (x, y) = 0 := by
        have hle : γ (x, y) ≤ γ.map Prod.snd y := by
          rw [γ.map_snd_apply_fintype y]
          exact Finset.single_le_sum (f := fun x' ↦ γ (x', y)) (fun _ _ ↦ zero_le)
            (Finset.mem_univ x)
        exact le_antisymm (hle.trans_eq hy) zero_le
      simp [hy, hγ0]
    · rw [posteriorPMF_apply_of_ne_zero hy, mul_comm (γ.map Prod.snd y), mul_assoc,
        ENNReal.inv_mul_cancel hy ((γ.map Prod.snd).apply_ne_top y), mul_one]
  · intro y' hy'
    have h0 : (posteriorPMF γ y').map (fun x' ↦ (x', y')) (x, y) = 0 := by
      rw [PMF.map_apply]; exact (tsum_congr fun x' ↦ by simp [hy'.symm]).trans tsum_zero
    rw [h0, mul_zero]
/-- For any coupling $\gamma \in \Gamma(\mu, \nu)$, multiplying $\nu(y)$ by `posteriorPMF γ y x`
recovers $\gamma(x, y)$. -/
lemma mul_posteriorPMF_eq_of_isPMFCoupling [Fintype X]
    {γ : PMF (X × H)} {μ : PMF X} {ν : PMF H} (hγ : IsPMFCoupling γ μ ν) (x : X) (h : H) :
    ν h * posteriorPMF γ h x = γ (x, h) := by
  by_cases hh : ν h = 0
  · have hγ0 : γ (x, h) = 0 := by
      have hle : γ (x, h) ≤ ∑ x' : X, γ (x', h) :=
        Finset.single_le_sum (f := fun x' ↦ γ (x', h)) (fun _ _ ↦ zero_le) (Finset.mem_univ x)
      exact le_antisymm (hle.trans_eq ((hγ.sum_fst_eq h).trans hh)) zero_le
    simp [hh, hγ0]
  · rw [posteriorPMF_apply_of_isPMFCoupling hγ hh x, mul_comm (ν h), mul_assoc,
      ENNReal.inv_mul_cancel hh (ν.apply_ne_top h), mul_one]
/-- Sampling $X \sim \gamma_X$ followed by $Y \sim \gamma(Y \mid X = x)$ (`posteriorPMF (γ.map
Prod.swap) x`) recovers the joint distribution $\gamma : \mathrm{PMF}(X \times Y)$. -/
theorem bind_posteriorPMF_swap_eq [Fintype Y] (γ : PMF (X × Y)) : (γ.map Prod.fst).bind
      (fun x ↦ (posteriorPMF (γ.map Prod.swap) x).map fun y ↦ (x, y)) = γ := by
  have h1 := bind_posteriorPMF_eq (γ.map Prod.swap)
  have hsnd : (γ.map Prod.swap).map Prod.snd = γ.map Prod.fst := PMF.map_comp Prod.swap γ Prod.snd
  have hswap := congrArg (fun p : PMF (Y × X) ↦ p.map Prod.swap) h1
  rw [hsnd, PMF.map_bind] at hswap
  have hinner : ∀ x : X,
      ((posteriorPMF (γ.map Prod.swap) x).map fun x_1 ↦ (x_1, x)).map Prod.swap =
        (posteriorPMF (γ.map Prod.swap) x).map fun y ↦ (x, y) := fun x ↦ by
    rw [PMF.map_comp]; rfl
  simp_rw [hinner] at hswap
  have hrhs : (γ.map Prod.swap).map Prod.swap = γ := by
    rw [PMF.map_comp, show (Prod.swap : Y × X → X × Y) ∘ Prod.swap = id from funext fun _ ↦ rfl,
      PMF.map_id]
  rwa [hrhs] at hswap
/-- **Equivalence of forward and inverse conditional generative processes**: for any coupling
$\gamma \in \Gamma(\mu, \nu)$, sampling $X \sim \mu$ followed by $Y \sim \gamma(Y \mid X = x)$
and sampling $Y \sim \nu$ followed by $X \sim \gamma(X \mid Y = y)$ both generate $\gamma$. -/
theorem forward_inverse_generative_equiv [Fintype X] [Fintype Y]
    {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν) :
    μ.bind (fun x ↦ (posteriorPMF (γ.map Prod.swap) x).map fun y ↦ (x, y)) =
      ν.bind (fun y ↦ (posteriorPMF γ y).map fun x ↦ (x, y)) := by
  rw [← hγ.map_fst, ← hγ.map_snd, bind_posteriorPMF_swap_eq, bind_posteriorPMF_eq]
end AutoregressiveAndGenerative
section IMECStepAndChain
variable {X Y H : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
/-- One-step conditional coupling $\gamma(X, Y_j \mid Y_{1:j-1} = h)$ at history $h \in H$,
obtained by lifting the block coupling $\gamma_{B, h} \in \Gamma(\mathcal{B}_{P_h\#}\gamma(X \mid
h), \nu_{\mathrm{Cond}}(h))$ along the partition $P_h$. -/
def imecLocalCoupling (γH : PMF (X × H)) {νCond : H → PMF Y} (P : H → SetPartition X)
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    (h : H) : PMF (X × Y) := liftBlockCoupling (P h) (posteriorPMF γH h) (γB h) (hγB h)
/-- Definitional unfolding of `imecLocalCoupling`. -/
lemma imecLocalCoupling_def (γH : PMF (X × H)) {νCond : H → PMF Y} (P : H → SetPartition X)
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h)) (h : H) :
    imecLocalCoupling γH P γB hγB h =
      liftBlockCoupling (P h) (posteriorPMF γH h) (γB h) (hγB h) := rfl
/-- Pointwise evaluation of `imecLocalCoupling`. -/
@[simp, grind =]
lemma imecLocalCoupling_apply (γH : PMF (X × H)) {νCond : H → PMF Y} (P : H → SetPartition X)
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    (h : H) (z : X × Y) : imecLocalCoupling γH P γB hγB h z = posteriorPMF γH h z.1 *
        ((P h).blockPMF (posteriorPMF γH h) ((P h).blockFun z.1))⁻¹ *
          γB h ((P h).blockFun z.1, z.2) := rfl
/-- For every history $h \in H$, `imecLocalCoupling γH P γB hγB h` is a coupling of `posteriorPMF
γH h` and `νCond h`. -/
theorem isPMFCoupling_imecLocalCoupling (γH : PMF (X × H)) {νCond : H → PMF Y}
    (P : H → SetPartition X) (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h)) (h : H) :
    IsPMFCoupling (imecLocalCoupling γH P γB hγB h) (posteriorPMF γH h) (νCond h) :=
  isPMFCoupling_liftBlockCoupling (P h) (posteriorPMF γH h) (γB h) (hγB h)
/-- Updated joint distribution $\gamma(X, (Y_{1:j-1}, Y_j)) : \mathrm{PMF}(X \times (H \times
Y))$ produced by one step of generic IMEC from a prefix joint distribution $\gamma_H :
\mathrm{PMF}(X \times H)$, history marginal $\nu_H : \mathrm{PMF}(H)$, partition family $P : H
\to \mathrm{SetPartition}(X)$, and block couplings $\gamma_B$. -/
def imecStepCoupling (γH : PMF (X × H)) (νH : PMF H) {νCond : H → PMF Y}
    (P : H → SetPartition X) (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h)) :
    PMF (X × (H × Y)) :=
  νH.bind fun h ↦ (imecLocalCoupling γH P γB hγB h).map fun xy ↦ (xy.1, (h, xy.2))
/-- Definitional unfolding of `imecStepCoupling`. -/
lemma imecStepCoupling_def (γH : PMF (X × H)) (νH : PMF H) {νCond : H → PMF Y}
    (P : H → SetPartition X) (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h)) :
    imecStepCoupling γH νH P γB hγB =
      νH.bind fun h ↦ (imecLocalCoupling γH P γB hγB h).map fun xy ↦ (xy.1, (h, xy.2)) := rfl
/-- Pointwise evaluation of `imecStepCoupling` at `z = (x, (h, y))`. -/
@[simp, grind =] lemma imecStepCoupling_apply (γH : PMF (X × H)) (νH : PMF H) {νCond : H → PMF Y}
    (P : H → SetPartition X) (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    (z : X × (H × Y)) : imecStepCoupling γH νH P γB hγB z =
      νH z.2.1 * imecLocalCoupling γH P γB hγB z.2.1 (z.1, z.2.2) := by
  classical
  rcases z with ⟨x, ⟨h, y⟩⟩; rw [imecStepCoupling_def, PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.map_apply, tsum_eq_single (x, y)]
    · simp
    · rintro ⟨x', y'⟩ hne
      have hne' : ¬(x = x' ∧ y = y') := fun ⟨hx, hy⟩ ↦ hne (Prod.ext hx.symm hy.symm)
      simp [Prod.ext_iff, hne']
  · intro h' hh'
    rw [PMF.map_apply, (tsum_congr fun xy ↦ by simp [hh'.symm]).trans tsum_zero, mul_zero]
/-- When $\gamma_H \in \Gamma(\mu, \nu_H)$, `imecStepCoupling` evaluates at $(x, (h, y))$ to
$\gamma_H(x, h) \cdot \gamma(B_{P_h} = \mathcal{B}_{P_h}(x) \mid h)^{-1} \cdot \gamma_{B,
h}(\mathcal{B}_{P_h}(x), y)$. -/
theorem imecStepCoupling_apply_of_isPMFCoupling {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H}
    {νCond : H → PMF Y} (hγH : IsPMFCoupling γH μ νH) (P : H → SetPartition X)
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    (x : X) (h : H) (y : Y) : imecStepCoupling γH νH P γB hγB (x, (h, y)) =
      γH (x, h) * ((P h).blockPMF (posteriorPMF γH h) ((P h).blockFun x))⁻¹ *
        γB h ((P h).blockFun x, y) := by
  rw [imecStepCoupling_apply, imecLocalCoupling_apply, ← mul_assoc, ← mul_assoc,
    mul_posteriorPMF_eq_of_isPMFCoupling hγH x h]
/-- When $\gamma_H \in \Gamma(\mu, \nu_H)$ assigns nonzero probability to $(x, h)$, the block
containing $x$ under any partition $P_h$ has nonzero posterior probability under `posteriorPMF γH
h`. -/
theorem blockPMF_posteriorPMF_ne_zero_of_ne_zero {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H}
    (hγH : IsPMFCoupling γH μ νH) (P : H → SetPartition X) {x : X} {h : H}
    (hxh : γH (x, h) ≠ 0) :
    (P h).blockPMF (posteriorPMF γH h) ((P h).blockFun x) ≠ 0 := by
  have hpost : posteriorPMF γH h x ≠ 0 := by
    intro h0
    have hmul := mul_posteriorPMF_eq_of_isPMFCoupling hγH x h
    rw [h0, mul_zero] at hmul
    exact hxh hmul.symm
  intro hblock
  have hle : posteriorPMF γH h x ≤ (P h).blockPMF (posteriorPMF γH h) ((P h).blockFun x) := by
    rw [SetPartition.blockPMF_apply, SetPartition.coe_blockFun]
    exact Finset.single_le_sum (f := fun x' ↦ posteriorPMF γH h x') (fun _ _ ↦ zero_le)
      ((P h).mem_blockOf_self x)
  exact hpost (le_antisymm (hle.trans_eq hblock) zero_le)
/-- **Conditional-sampling identity for one IMEC step**: for $\gamma_H \in \Gamma(\mu, \nu_H)$ with
$\gamma_H(x, h) \ne 0$, the conditional probability of sampling $Y_j = y$ given $(X, Y_{1:j-1}) =
(x, h)$ under `imecStepCoupling` equals the block-level conditional probability
$\gamma_{B, h}(\mathcal{B}_{P_h}(x), y) \cdot \gamma(B_{P_h} = \mathcal{B}_{P_h}(x) \mid h)^{-1}$.
-/
theorem condNext_imecStepCoupling_eq_blockCond {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H}
    {νCond : H → PMF Y} (hγH : IsPMFCoupling γH μ νH) (P : H → SetPartition X)
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    {x : X} {h : H} (hxh : γH (x, h) ≠ 0) (y : Y) :
    imecStepCoupling γH νH P γB hγB (x, (h, y)) * (γH (x, h))⁻¹ =
      γB h ((P h).blockFun x, y) *
        ((P h).blockPMF (posteriorPMF γH h) ((P h).blockFun x))⁻¹ := by
  rw [imecStepCoupling_apply_of_isPMFCoupling hγH P γB hγB x h y]
  calc
    γH (x, h) * ((P h).blockPMF (posteriorPMF γH h) ((P h).blockFun x))⁻¹ *
        γB h ((P h).blockFun x, y) * (γH (x, h))⁻¹
      = γH (x, h) * (γH (x, h))⁻¹ *
          (γB h ((P h).blockFun x, y) *
            ((P h).blockPMF (posteriorPMF γH h) ((P h).blockFun x))⁻¹) := by ring
    _ = γB h ((P h).blockFun x, y) *
          ((P h).blockPMF (posteriorPMF γH h) ((P h).blockFun x))⁻¹ := by
      rw [ENNReal.mul_inv_cancel hxh (γH.apply_ne_top (x, h)), one_mul]
/-- Projecting `imecStepCoupling γH νH P γB hγB` onto $(X, H)$ preserves the prefix joint
distribution $\gamma_H$ whenever $\gamma_H \in \Gamma(\mu, \nu_H)$. -/
theorem map_prefix_imecStepCoupling {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H}
    {νCond : H → PMF Y} (hγH : IsPMFCoupling γH μ νH) (P : H → SetPartition X)
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h)) :
    (imecStepCoupling γH νH P γB hγB).map (fun z ↦ (z.1, z.2.1)) = γH := by
  rw [imecStepCoupling_def, PMF.map_bind]
  have hinner : ∀ h : H,
      ((imecLocalCoupling γH P γB hγB h).map fun xy ↦ (xy.1, (h, xy.2))).map
          (fun z ↦ (z.1, z.2.1)) =
        (posteriorPMF γH h).map fun x ↦ (x, h) := fun h ↦ by
    rw [← (isPMFCoupling_imecLocalCoupling γH P γB hγB h).map_fst, PMF.map_comp, PMF.map_comp]; rfl
  simp_rw [hinner, ← hγH.map_snd, bind_posteriorPMF_eq]
/-- **Inductive IMEC coupling step**: if $\gamma_H \in \Gamma(\mu, \nu_H)$, then
`imecStepCoupling γH νH P γB hγB` is a coupling of $\mu$ and `autoregressiveExtend νH νCond`. -/
theorem isPMFCoupling_imecStepCoupling {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H}
    {νCond : H → PMF Y} (hγH : IsPMFCoupling γH μ νH) (P : H → SetPartition X)
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h)) :
    IsPMFCoupling (imecStepCoupling γH νH P γB hγB) μ (autoregressiveExtend νH νCond) := by
  refine ⟨?_, ?_⟩
  · have hcomp : (Prod.fst : X × (H × Y) → X) = Prod.fst ∘ (fun z : X × (H × Y) ↦ (z.1, z.2.1)) :=
      rfl
    rw [hcomp, ← PMF.map_comp, map_prefix_imecStepCoupling hγH P γB hγB, hγH.map_fst]
  · rw [imecStepCoupling_def, PMF.map_bind, autoregressiveExtend_def]
    congr 1; ext h
    rw [← (isPMFCoupling_imecLocalCoupling γH P γB hγB h).map_snd, PMF.map_comp, PMF.map_comp]; rfl
/-- Inductive prefix trajectory space $Y_{1:m} = ((() \times Y_0) \times \dots \times Y_{m-1})$
for an $m$-step autoregressive process with component spaces `Y : ℕ → Type*`. -/
def PrefixSpace (Y : ℕ → Type*) : ℕ → Type _
  | 0 => PUnit
  | m + 1 => PrefixSpace Y m × Y m
/-- `Fintype` instance on `PrefixSpace Y m` when each component space `Y j` is finite. -/
instance instFintypePrefixSpace {Y : ℕ → Type*} [∀ j, Fintype (Y j)] :
    ∀ m : ℕ, Fintype (PrefixSpace Y m)
  | 0 => inferInstanceAs (Fintype PUnit)
  | m + 1 => @instFintypeProd (PrefixSpace Y m) (Y m) (instFintypePrefixSpace m) (by infer_instance)
/-- `DecidableEq` instance on `PrefixSpace Y m` when each component space `Y j` has decidable
equality. -/
instance instDecidableEqPrefixSpace {Y : ℕ → Type*} [∀ j, DecidableEq (Y j)] :
    ∀ m : ℕ, DecidableEq (PrefixSpace Y m)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | m + 1 =>
      @instDecidableEqProd (PrefixSpace Y m) (Y m) (instDecidableEqPrefixSpace m)
        (by infer_instance)
/-- $m$-step autoregressive target marginal $\nu_m : \mathrm{PMF}(\mathrm{PrefixSpace}\,Y\,m)$
generated from conditional kernels `νCond : ∀ m, PrefixSpace Y m → PMF (Y m)`. -/
def autoregressiveMarginal {Y : ℕ → Type*}
    (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) : ∀ m : ℕ, PMF (PrefixSpace Y m)
  | 0 => PMF.pure PUnit.unit
  | m + 1 => autoregressiveExtend (autoregressiveMarginal νCond m) (νCond m)
/-- Base case $m = 0$ of `autoregressiveMarginal`. -/
@[simp, grind =]
lemma autoregressiveMarginal_zero {Y : ℕ → Type*} (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) :
    autoregressiveMarginal νCond 0 = PMF.pure PUnit.unit := rfl
/-- Inductive step of `autoregressiveMarginal`. -/
@[simp, grind =] lemma autoregressiveMarginal_succ {Y : ℕ → Type*}
    (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)) (m : ℕ) : autoregressiveMarginal νCond (m + 1) =
      autoregressiveExtend (autoregressiveMarginal νCond m) (νCond m) := rfl
/-- Multi-step $m$-iteration IMEC joint distribution $\gamma_m : \mathrm{PMF}(X \times
\mathrm{PrefixSpace}\,Y\,m)$ built inductively from prior $\mu : \mathrm{PMF}(X)$, autoregressive
conditional kernels `νCond`, and partition choices `P`. -/
def imecChainCoupling {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X) : ∀ m : ℕ, PMF (X × PrefixSpace Y m)
  | 0 => indepCoupling μ (PMF.pure PUnit.unit)
  | m + 1 =>
      imecStepCoupling (imecChainCoupling μ νCond P m) (autoregressiveMarginal νCond m) (P m)
        (fun h ↦ exactMEC ((P m h).blockPMF (posteriorPMF (imecChainCoupling μ νCond P m) h))
          (νCond m h))
        (fun _ ↦ isPMFCoupling_exactMEC _ _)
/-- **Multi-step IMEC coupling theorem**: for every number of iterations $m \in \mathbb{N}$, the
$m$-step IMEC trajectory distribution `imecChainCoupling μ νCond P m` is a valid coupling of
$\mu$ and the $m$-step autoregressive marginal `autoregressiveMarginal νCond m`. -/
theorem isPMFCoupling_imecChainCoupling {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X) :
    ∀ m : ℕ, IsPMFCoupling (imecChainCoupling μ νCond P m) μ (autoregressiveMarginal νCond m)
  | 0 => isPMFCoupling_indepCoupling μ (PMF.pure PUnit.unit)
  | m + 1 =>
      isPMFCoupling_imecStepCoupling (isPMFCoupling_imecChainCoupling μ νCond P m) (P m) _ _
/-- Multi-step $m$-iteration IMEC joint distribution $\gamma_m : \mathrm{PMF}(X \times
\mathrm{PrefixSpace}\,Y\,m)$ parameterized by an arbitrary block-level coupling subroutine `mec`
(covering exact MEC, approximate MEC, or any valid block coupling oracle). -/
def imecChainCouplingWith {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((P m h).blocks × Y m) // IsPMFCoupling γB ((P m h).blockPMF p) (νCond m h)}) :
    ∀ m : ℕ, PMF (X × PrefixSpace Y m)
  | 0 => indepCoupling μ (PMF.pure PUnit.unit)
  | m + 1 =>
      imecStepCoupling (imecChainCouplingWith μ νCond P mec m) (autoregressiveMarginal νCond m)
        (P m)
        (fun h ↦ (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).1)
        (fun h ↦ (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).2)
/-- Base case $m = 0$ of `imecChainCouplingWith`. -/
@[simp, grind =] lemma imecChainCouplingWith_zero {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((P m h).blocks × Y m) // IsPMFCoupling γB ((P m h).blockPMF p) (νCond m h)}) :
    imecChainCouplingWith μ νCond P mec 0 = indepCoupling μ (PMF.pure PUnit.unit) := rfl
/-- Inductive step of `imecChainCouplingWith`. -/
@[simp, grind =] lemma imecChainCouplingWith_succ {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((P m h).blocks × Y m) // IsPMFCoupling γB ((P m h).blockPMF p) (νCond m h)})
    (m : ℕ) :
    imecChainCouplingWith μ νCond P mec (m + 1) =
      imecStepCoupling (imecChainCouplingWith μ νCond P mec m) (autoregressiveMarginal νCond m)
        (P m)
        (fun h ↦ (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).1)
        (fun h ↦ (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).2) := rfl
/-- **Generalized multi-step IMEC coupling theorem**: for any block-level coupling subroutine `mec`
and every number of iterations $m \in \mathbb{N}$, `imecChainCouplingWith μ νCond P mec m` is a
valid coupling of $\mu$ and `autoregressiveMarginal νCond m`. -/
theorem isPMFCoupling_imecChainCouplingWith {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((P m h).blocks × Y m) // IsPMFCoupling γB ((P m h).blockPMF p) (νCond m h)}) :
    ∀ m : ℕ,
      IsPMFCoupling (imecChainCouplingWith μ νCond P mec m) μ (autoregressiveMarginal νCond m)
  | 0 => isPMFCoupling_indepCoupling μ (PMF.pure PUnit.unit)
  | m + 1 =>
      isPMFCoupling_imecStepCoupling
        (isPMFCoupling_imecChainCouplingWith μ νCond P mec m) (P m) _ _
/-- `imecChainCoupling` is the exact-MEC specialization of `imecChainCouplingWith`. -/
theorem imecChainCoupling_eq_imecChainCouplingWith {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X) :
    ∀ m : ℕ,
      imecChainCoupling μ νCond P m =
        imecChainCouplingWith μ νCond P
          (fun m h p ↦ ⟨exactMEC ((P m h).blockPMF p) (νCond m h),
            isPMFCoupling_exactMEC _ _⟩) m
  | 0 => rfl
  | m + 1 => by
      have ih := imecChainCoupling_eq_imecChainCouplingWith μ νCond P m
      change imecStepCoupling (imecChainCoupling μ νCond P m) (autoregressiveMarginal νCond m) (P m)
          (fun h ↦ exactMEC ((P m h).blockPMF (posteriorPMF (imecChainCoupling μ νCond P m) h))
            (νCond m h))
          (fun _ ↦ isPMFCoupling_exactMEC _ _) =
        imecStepCoupling _ (autoregressiveMarginal νCond m) (P m) _ _
      ext z
      rw [imecStepCoupling_apply, imecStepCoupling_apply, imecLocalCoupling_apply,
        imecLocalCoupling_apply, ih]
section ForwardInverse
variable {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
  (μ : PMF X) (νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m))
  (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X)
  (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
    {γB : PMF ((P m h).blocks × Y m) // IsPMFCoupling γB ((P m h).blockPMF p) (νCond m h)})
/-- Step-$m$ forward conditional distribution $\gamma(Y_m \mid X = x, Y_{0:m-1} = h)$ for the
forward generative process (Algorithms 1–3 of `arXiv:2405.19540v1`). -/
def imecForwardCond (m : ℕ) (x : X) (h : PrefixSpace Y m) : PMF (Y m) :=
  posteriorPMF
    ((imecLocalCoupling (imecChainCouplingWith μ νCond P mec m) (P m)
      (fun h' ↦ (mec m h' (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h')).1)
      (fun h' ↦ (mec m h' (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h')).2)
      h).map Prod.swap)
    x
/-- Definitional unfolding of `imecForwardCond`. -/
lemma imecForwardCond_def (m : ℕ) (x : X) (h : PrefixSpace Y m) :
    imecForwardCond μ νCond P mec m x h =
      posteriorPMF
        ((imecLocalCoupling (imecChainCouplingWith μ νCond P mec m) (P m)
          (fun h' ↦ (mec m h' (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h')).1)
          (fun h' ↦ (mec m h' (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h')).2)
          h).map Prod.swap)
        x := rfl
/-- When `imecChainCouplingWith μ νCond P mec m (x, h) ≠ 0`, `imecForwardCond` evaluates at `y`
to the block-level conditional probability
$\gamma_{B, h}(\mathcal{B}_{P_m(h)}(x), y) \cdot \gamma(B_{P_m(h)} = \mathcal{B}_{P_m(h)}(x) \mid
h)^{-1}$. -/
theorem imecForwardCond_apply_of_ne_zero {m : ℕ} {x : X} {h : PrefixSpace Y m}
    (hxh : imecChainCouplingWith μ νCond P mec m (x, h) ≠ 0) (y : Y m) :
    imecForwardCond μ νCond P mec m x h y =
      (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).1
          ((P m h).blockFun x, y) *
        ((P m h).blockPMF (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)
          ((P m h).blockFun x))⁻¹ := by
  let γm := imecChainCouplingWith μ νCond P mec m
  have hγm := isPMFCoupling_imecChainCouplingWith μ νCond P mec m
  let γB : ∀ h' : PrefixSpace Y m, PMF ((P m h').blocks × Y m) :=
    fun h' ↦ (mec m h' (posteriorPMF γm h')).1
  let hγB : ∀ h' : PrefixSpace Y m,
      IsPMFCoupling (γB h') ((P m h').blockPMF (posteriorPMF γm h')) (νCond m h') :=
    fun h' ↦ (mec m h' (posteriorPMF γm h')).2
  have hpost : posteriorPMF γm h x ≠ 0 := by
    intro h0
    have hmul := mul_posteriorPMF_eq_of_isPMFCoupling hγm x h
    rw [h0, mul_zero] at hmul
    exact hxh hmul.symm
  have hL := isPMFCoupling_imecLocalCoupling γm (P m) γB hγB h
  have hswap :
      ((imecLocalCoupling γm (P m) γB hγB h).map Prod.swap) (y, x) =
        imecLocalCoupling γm (P m) γB hγB h (x, y) := by
    classical
    rw [PMF.map_apply, tsum_eq_single (x, y)]
    · simp
    · rintro ⟨x', y'⟩ hne
      have hne' : ¬(y = y' ∧ x = x') := fun ⟨hy, hx⟩ ↦ hne (Prod.ext hx.symm hy.symm)
      simp [Prod.ext_iff, hne']
  rw [imecForwardCond_def, posteriorPMF_apply_of_isPMFCoupling hL.swap hpost y, hswap,
    imecLocalCoupling_apply]
  calc
    posteriorPMF γm h x *
        ((P m h).blockPMF (posteriorPMF γm h) ((P m h).blockFun x))⁻¹ *
        γB h ((P m h).blockFun x, y) * (posteriorPMF γm h x)⁻¹
      = posteriorPMF γm h x * (posteriorPMF γm h x)⁻¹ *
          (γB h ((P m h).blockFun x, y) *
            ((P m h).blockPMF (posteriorPMF γm h) ((P m h).blockFun x))⁻¹) := by ring
    _ = γB h ((P m h).blockFun x, y) *
          ((P m h).blockPMF (posteriorPMF γm h) ((P m h).blockFun x))⁻¹ := by
      rw [ENNReal.mul_inv_cancel hpost ((posteriorPMF γm h).apply_ne_top x), one_mul]
/-- Connecting `imecForwardCond` to `condNext_imecStepCoupling_eq_blockCond`: when
`imecChainCouplingWith μ νCond P mec m (x, h) ≠ 0`, `imecForwardCond` equals the step-`(m + 1)`
conditional probability `γ_{m+1}(x, (h, y)) * γ_m(x, h)⁻¹`. -/
theorem imecForwardCond_apply_eq_condNext_of_ne_zero {m : ℕ} {x : X} {h : PrefixSpace Y m}
    (hxh : imecChainCouplingWith μ νCond P mec m (x, h) ≠ 0) (y : Y m) :
    imecForwardCond μ νCond P mec m x h y =
      imecChainCouplingWith μ νCond P mec (m + 1) (x, (h, y)) *
        (imecChainCouplingWith μ νCond P mec m (x, h))⁻¹ := by
  rw [imecForwardCond_apply_of_ne_zero μ νCond P mec hxh y]
  exact (condNext_imecStepCoupling_eq_blockCond
    (isPMFCoupling_imecChainCouplingWith μ νCond P mec m) (P m)
    (fun h' ↦ (mec m h' (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h')).1)
    (fun h' ↦ (mec m h' (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h')).2) hxh y).symm
/-- Forward autoregressive trajectory generator $Y_{0:m-1} \mid X = x$ for generic IMEC
(Algorithms 1–3 of `arXiv:2405.19540v1`). -/
def imecForwardPrefix (x : X) : ∀ m : ℕ, PMF (PrefixSpace Y m)
  | 0 => PMF.pure PUnit.unit
  | m + 1 =>
      (imecForwardPrefix x m).bind fun h ↦
        (imecForwardCond μ νCond P mec m x h).map fun y ↦ (h, y)
/-- Base case $m = 0$ of `imecForwardPrefix`. -/
@[simp, grind =] lemma imecForwardPrefix_zero (x : X) :
    imecForwardPrefix μ νCond P mec x 0 = PMF.pure PUnit.unit := rfl
/-- Inductive step of `imecForwardPrefix`. -/
@[grind =] lemma imecForwardPrefix_succ (x : X) (m : ℕ) :
    imecForwardPrefix μ νCond P mec x (m + 1) =
      (imecForwardPrefix μ νCond P mec x m).bind fun h ↦
        (imecForwardCond μ νCond P mec m x h).map fun y ↦ (h, y) := rfl
/-- Pointwise evaluation of `imecForwardPrefix` at step `m + 1`. -/
@[simp, grind =] lemma imecForwardPrefix_succ_apply (x : X) (m : ℕ) (z : PrefixSpace Y (m + 1)) :
    imecForwardPrefix μ νCond P mec x (m + 1) z =
      imecForwardPrefix μ νCond P mec x m z.1 *
        imecForwardCond μ νCond P mec m x z.1 z.2 :=
  autoregressiveExtend_apply (imecForwardPrefix μ νCond P mec x m)
    (imecForwardCond μ νCond P mec m x) z
/-- Forward multi-step joint distribution generated by sampling $X \sim \mu$ followed by
$Y_{0:m-1} \sim \mathrm{imecForwardPrefix}(x, m)$ (Algorithms 1–3 of `arXiv:2405.19540v1`). -/
def imecForwardJoint (m : ℕ) : PMF (X × PrefixSpace Y m) :=
  μ.bind fun x ↦ (imecForwardPrefix μ νCond P mec x m).map fun h ↦ (x, h)
/-- Definitional unfolding of `imecForwardJoint`. -/
lemma imecForwardJoint_def (m : ℕ) :
    imecForwardJoint μ νCond P mec m =
      μ.bind fun x ↦ (imecForwardPrefix μ νCond P mec x m).map fun h ↦ (x, h) := rfl
/-- Base case $m = 0$ of `imecForwardJoint`. -/
@[simp, grind =] lemma imecForwardJoint_zero :
    imecForwardJoint μ νCond P mec 0 = indepCoupling μ (PMF.pure PUnit.unit) := rfl
/-- Pointwise evaluation of `imecForwardJoint`. -/
@[simp, grind =] lemma imecForwardJoint_apply (m : ℕ) (z : X × PrefixSpace Y m) :
    imecForwardJoint μ νCond P mec m z =
      μ z.1 * imecForwardPrefix μ νCond P mec z.1 m z.2 := by
  classical
  rcases z with ⟨x, h⟩
  rw [imecForwardJoint_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single h]
    · simp
    · intro h' hh'; simp [hh'.symm]
  · intro x' hx'
    rw [PMF.map_apply, (tsum_congr fun h' ↦ by simp [hx'.symm]).trans tsum_zero, mul_zero]
/-- Pointwise recurrence of `imecForwardJoint` at step `m + 1`. -/
lemma imecForwardJoint_succ_apply (m : ℕ) (x : X) (h : PrefixSpace Y m) (y : Y m) :
    imecForwardJoint μ νCond P mec (m + 1) (x, (h, y)) =
      imecForwardJoint μ νCond P mec m (x, h) * imecForwardCond μ νCond P mec m x h y := by
  rw [imecForwardJoint_apply, imecForwardPrefix_succ_apply, imecForwardJoint_apply, mul_assoc]
/-- Inverse multi-step joint distribution generated by sampling $Y_{0:m-1} \sim \nu_m$ followed by
$X \sim \gamma_m(X \mid Y_{0:m-1} = h)$ (Algorithms 5–7 of `arXiv:2405.19540v1`). -/
def imecInverseJoint (m : ℕ) : PMF (X × PrefixSpace Y m) :=
  (autoregressiveMarginal νCond m).bind fun h ↦
    (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h).map fun x ↦ (x, h)
/-- Definitional unfolding of `imecInverseJoint`. -/
lemma imecInverseJoint_def (m : ℕ) :
    imecInverseJoint μ νCond P mec m =
      (autoregressiveMarginal νCond m).bind fun h ↦
        (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h).map fun x ↦ (x, h) := rfl
/-- Inductive step unfolding of `imecInverseJoint`. -/
@[simp, grind =] lemma imecInverseJoint_succ (m : ℕ) :
    imecInverseJoint μ νCond P mec (m + 1) =
      (autoregressiveExtend (autoregressiveMarginal νCond m) (νCond m)).bind fun h ↦
        (posteriorPMF (imecChainCouplingWith μ νCond P mec (m + 1)) h).map fun x ↦ (x, h) := rfl
/-- **Inverse generative process equals the multi-step IMEC coupling**: for every $m \in
\mathbb{N}$, `imecInverseJoint μ νCond P mec m = imecChainCouplingWith μ νCond P mec m`. -/
theorem imecInverseJoint_eq_imecChainCouplingWith (m : ℕ) :
    imecInverseJoint μ νCond P mec m = imecChainCouplingWith μ νCond P mec m := by
  rw [imecInverseJoint_def, ← (isPMFCoupling_imecChainCouplingWith μ νCond P mec m).map_snd,
    bind_posteriorPMF_eq]
/-- Base case $m = 0$ of `imecInverseJoint`. -/
@[simp, grind =] lemma imecInverseJoint_zero :
    imecInverseJoint μ νCond P mec 0 = indepCoupling μ (PMF.pure PUnit.unit) := by
  rw [imecInverseJoint_eq_imecChainCouplingWith, imecChainCouplingWith_zero]
/-- **Forward generative process equals the multi-step IMEC coupling**: for every $m \in
\mathbb{N}$, `imecForwardJoint μ νCond P mec m = imecChainCouplingWith μ νCond P mec m`. -/
theorem imecForwardJoint_eq_imecChainCouplingWith :
    ∀ m : ℕ, imecForwardJoint μ νCond P mec m = imecChainCouplingWith μ νCond P mec m
  | 0 => rfl
  | m + 1 => by
      have ih := imecForwardJoint_eq_imecChainCouplingWith m
      ext ⟨x, ⟨h, y⟩⟩
      rw [imecForwardJoint_succ_apply, ih]
      by_cases hxh : imecChainCouplingWith μ νCond P mec m (x, h) = 0
      · have hrhs : imecChainCouplingWith μ νCond P mec (m + 1) (x, (h, y)) = 0 := by
          change imecStepCoupling (imecChainCouplingWith μ νCond P mec m)
              (autoregressiveMarginal νCond m) (P m) _ _ (x, (h, y)) = 0
          rw [imecStepCoupling_apply_of_isPMFCoupling
              (isPMFCoupling_imecChainCouplingWith μ νCond P mec m) (P m) _ _ x h y,
            hxh, zero_mul, zero_mul]
        rw [hxh, zero_mul, hrhs]
      · rw [imecForwardCond_apply_eq_condNext_of_ne_zero μ νCond P mec hxh y,
          mul_left_comm, ENNReal.mul_inv_cancel hxh
            ((imecChainCouplingWith μ νCond P mec m).apply_ne_top (x, h)),
          mul_one]
/-- **Equivalence of multi-step forward and inverse IMEC generative processes**: for every $m \in
\mathbb{N}$, `imecForwardJoint μ νCond P mec m = imecInverseJoint μ νCond P mec m`. -/
theorem imecForwardJoint_eq_imecInverseJoint (m : ℕ) :
    imecForwardJoint μ νCond P mec m = imecInverseJoint μ νCond P mec m := by
  rw [imecForwardJoint_eq_imecChainCouplingWith, imecInverseJoint_eq_imecChainCouplingWith]
end ForwardInverse
end IMECStepAndChain
/-! ## Maximum-Entropy Partitions, Slice Decompositions, and Greedy Optimality -/
section MaxEntropyPartitionAndLift
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
/-- On a finite type $X$, the type `SetPartition X` of all partitions of $X$ is finite. -/
instance instFintypeSetPartition : Fintype (SetPartition X) :=
  Fintype.ofInjective SetPartition.blocks fun _ _ ↦ SetPartition.ext
/-- A partition $P \in \mathfrak{P}$ is a maximum-entropy partition in $\mathfrak{P}$ under $p :
\mathrm{PMF}(X)$ if $P \in \mathfrak{P}$ and $\mathcal{H}(p(B_Q)) \le \mathcal{H}(p(B_P))$ for
all $Q \in \mathfrak{P}$. -/
def IsMaxEntropyPartitionIn (𝔓 : Set (SetPartition X)) (p : PMF X) (P : SetPartition X) : Prop :=
  P ∈ 𝔓 ∧ ∀ Q ∈ 𝔓, Q.partitionEntropy p ≤ P.partitionEntropy p
/-- Definitional unfolding of `IsMaxEntropyPartitionIn`. -/
lemma isMaxEntropyPartitionIn_def (𝔓 : Set (SetPartition X)) (p : PMF X) (P : SetPartition X) :
    IsMaxEntropyPartitionIn 𝔓 p P =
      (P ∈ 𝔓 ∧ ∀ Q ∈ 𝔓, Q.partitionEntropy p ≤ P.partitionEntropy p) := rfl
/-- Characterization of `IsMaxEntropyPartitionIn`. -/
@[simp, grind =]
lemma isMaxEntropyPartitionIn_iff (𝔓 : Set (SetPartition X)) (p : PMF X) (P : SetPartition X) :
    IsMaxEntropyPartitionIn 𝔓 p P ↔
      P ∈ 𝔓 ∧ ∀ Q ∈ 𝔓, Q.partitionEntropy p ≤ P.partitionEntropy p := Iff.rfl
/-- Membership projection of `IsMaxEntropyPartitionIn`. -/
lemma IsMaxEntropyPartitionIn.mem {𝔓 : Set (SetPartition X)} {p : PMF X} {P : SetPartition X}
    (h : IsMaxEntropyPartitionIn 𝔓 p P) : P ∈ 𝔓 := h.1
/-- Optimality projection of `IsMaxEntropyPartitionIn`. -/
lemma IsMaxEntropyPartitionIn.partitionEntropy_le {𝔓 : Set (SetPartition X)} {p : PMF X}
    {P Q : SetPartition X} (h : IsMaxEntropyPartitionIn 𝔓 p P) (hQ : Q ∈ 𝔓) :
    Q.partitionEntropy p ≤ P.partitionEntropy p := h.2 Q hQ
/-- Every nonempty candidate set $\mathfrak{P}$ of partitions of a finite type $X$ contains a
maximum-entropy partition under any $p : \mathrm{PMF}(X)$. -/
theorem exists_isMaxEntropyPartitionIn {𝔓 : Set (SetPartition X)} (h𝔓 : 𝔓.Nonempty) (p : PMF X) :
    ∃ P : SetPartition X, IsMaxEntropyPartitionIn 𝔓 p P := by
  classical
  obtain ⟨P, hP_mem, hP_max⟩ :=
    𝔓.toFinset.exists_max_image (fun Q : SetPartition X ↦ Q.partitionEntropy p)
      (Set.toFinset_nonempty.2 h𝔓)
  exact ⟨P, Set.mem_toFinset.1 hP_mem, fun Q hQ ↦ hP_max Q (Set.mem_toFinset.2 hQ)⟩
/-- If `singletonPartition X ∈ 𝔓`, then any $P$ satisfying `IsMaxEntropyPartitionIn 𝔓 p P`
achieves the full Shannon entropy $\mathcal{H}(p(B_P)) = \mathcal{H}(p)$. -/
theorem IsMaxEntropyPartitionIn.partitionEntropy_eq_of_singletonPartition_mem
    {𝔓 : Set (SetPartition X)} {p : PMF X} {P : SetPartition X}
    (hP : IsMaxEntropyPartitionIn 𝔓 p P) (hs : singletonPartition X ∈ 𝔓) :
    P.partitionEntropy p = pmfShannonEntropyReal p :=
  le_antisymm (P.partitionEntropy_le_pmfShannonEntropyReal p)
    ((partitionEntropy_singletonPartition p).symm.trans_le (hP.partitionEntropy_le hs))
/-- If `singletonPartition X ∈ 𝔓`, then any $P$ satisfying `IsMaxEntropyPartitionIn 𝔓 p P` is
equivalent to the partition of singletons up to zero-probability elements under $p$. -/
theorem IsMaxEntropyPartitionIn.isZeroProbEquivSingleton_of_singletonPartition_mem
    {𝔓 : Set (SetPartition X)} {p : PMF X} {P : SetPartition X}
    (hP : IsMaxEntropyPartitionIn 𝔓 p P) (hs : singletonPartition X ∈ 𝔓) :
    P.IsZeroProbEquivSingleton p :=
  (P.partitionEntropy_eq_pmfShannonEntropyReal_iff p).1
    (hP.partitionEntropy_eq_of_singletonPartition_mem hs)
/-- When $P$ is equivalent to the partition of singletons up to zero-probability elements under
$p$, lifting an $\varepsilon$-approximate minimum-entropy coupling $\gamma_B \in \Gamma(p(B_P),
q)$ via `liftBlockCoupling` yields an $\varepsilon$-approximate minimum-entropy coupling of $p$
and $q$ on $X \times Y$. -/
theorem isApproxMEC_liftBlockCoupling_of_isZeroProbEquivSingleton
    {ε : ℝ} {P : SetPartition X} {p : PMF X} {q : PMF Y}
    {γB : PMF (P.blocks × Y)} (hMEC : IsApproxMEC ε γB (P.blockPMF p) q)
    (hP : P.IsZeroProbEquivSingleton p) : IsApproxMEC ε (liftBlockCoupling P p γB hMEC.1) p q := by
  refine ⟨isPMFCoupling_liftBlockCoupling P p γB hMEC.1, fun γ' hγ' ↦ ?_⟩
  let f : X × Y → P.blocks × Y := fun z ↦ (P.blockFun z.1, z.2)
  have hγ'_block : IsPMFCoupling (γ'.map f) (P.blockPMF p) q := by
    refine ⟨?_, ?_⟩
    · rw [PMF.map_comp, show Prod.fst ∘ f = P.blockFun ∘ Prod.fst from rfl, ← PMF.map_comp,
        hγ'.map_fst, SetPartition.blockPMF_def]
    · rw [PMF.map_comp, show Prod.snd ∘ f = Prod.snd from rfl, hγ'.map_snd]
  have h1 := jointEntropy_liftBlockCoupling_eq_of_isZeroProbEquivSingleton P p γB hMEC.1 hP
  have h2 := hMEC.2 (γ'.map f) hγ'_block
  have h3 : jointEntropy (γ'.map f) ≤ jointEntropy γ' := pmfShannonEntropyReal_map_le γ' f
  linarith
/-- When $P$ is equivalent to the partition of singletons up to zero-probability elements under
$p$, lifting an exact minimum-entropy coupling $\gamma_B \in \Gamma(p(B_P), q)$ via
`liftBlockCoupling` yields an exact minimum-entropy coupling of $p$ and $q$ on $X \times Y$. -/
theorem isMinimumEntropyCoupling_liftBlockCoupling_of_isZeroProbEquivSingleton
    {P : SetPartition X} {p : PMF X} {q : PMF Y}
    {γB : PMF (P.blocks × Y)} (hMEC : IsMinimumEntropyCoupling γB (P.blockPMF p) q)
    (hP : P.IsZeroProbEquivSingleton p) :
    IsMinimumEntropyCoupling (liftBlockCoupling P p γB hMEC.1) p q := by
  rw [← isApproxMEC_zero_iff] at hMEC ⊢
  exact isApproxMEC_liftBlockCoupling_of_isZeroProbEquivSingleton hMEC hP
end MaxEntropyPartitionAndLift
section CondEntropyAndSlices
variable {X Y H : Type*}
/-- Reassociation map $(x, (h, y)) \mapsto ((x, y), h)$ isolating the history coordinate $h \in
H$ as the second component. -/
def reassocHistory (z : X × (H × Y)) : (X × Y) × H := ((z.1, z.2.2), z.2.1)
private lemma map_reassocHistory_apply (γ : PMF (X × (H × Y))) (x : X) (y : Y) (h : H) :
    γ.map reassocHistory ((x, y), h) = γ (x, (h, y)) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (x, (h, y))]
  · simp [reassocHistory]
  · rintro ⟨x', ⟨h', y'⟩⟩ hne
    have hne' : ¬((x = x' ∧ y = y') ∧ h = h') :=
      fun ⟨⟨hx, hy⟩, hh⟩ ↦ hne (Prod.ext hx.symm (Prod.ext hh.symm hy.symm))
    simp [reassocHistory, Prod.ext_iff, hne']
private lemma map_snd_map_reassocHistory (γ : PMF (X × (H × Y))) :
    (γ.map reassocHistory).map Prod.snd = γ.map (fun z ↦ z.2.1) := by rw [PMF.map_comp]; rfl
variable [Fintype X] [Fintype Y]
/-- Conditional Shannon entropy $\mathcal{H}(Y \mid X) = \mathcal{H}(X, Y) - \mathcal{H}(X)$ of a
joint distribution $\gamma : \mathrm{PMF}(X \times Y)$. -/
def condEntropy (γ : PMF (X × Y)) : ℝ := jointEntropy γ - pmfShannonEntropyReal (γ.map Prod.fst)
/-- Definitional unfolding of `condEntropy`. -/
lemma condEntropy_def (γ : PMF (X × Y)) :
    condEntropy γ = jointEntropy γ - pmfShannonEntropyReal (γ.map Prod.fst) := rfl
/-- Chain rule $\mathcal{H}(X, Y) = \mathcal{H}(X) + \mathcal{H}(Y \mid X)$ for joint and
conditional Shannon entropy. -/
theorem jointEntropy_eq_pmfShannonEntropyReal_fst_add_condEntropy (γ : PMF (X × Y)) :
    jointEntropy γ = pmfShannonEntropyReal (γ.map Prod.fst) + condEntropy γ := by
  rw [condEntropy_def]; ring
/-- For a coupling $\gamma \in \Gamma(\mu, \nu)$, $\mathcal{H}(\gamma) = \mathcal{H}(\mu) +
\mathcal{H}(Y \mid X)$. -/
theorem IsPMFCoupling.jointEntropy_eq_add_condEntropy {γ : PMF (X × Y)} {μ : PMF X} {ν : PMF Y}
    (hγ : IsPMFCoupling γ μ ν) : jointEntropy γ = pmfShannonEntropyReal μ + condEntropy γ := by
  rw [← hγ.map_fst, jointEntropy_eq_pmfShannonEntropyReal_fst_add_condEntropy]
/-- Conditional Shannon entropy is nonnegative. -/
theorem condEntropy_nonneg (γ : PMF (X × Y)) : 0 ≤ condEntropy γ :=
  sub_nonneg.2 (pmfShannonEntropyReal_map_le γ Prod.fst)
/-- Conditional distribution $\gamma(X, Y \mid H = h) : \mathrm{PMF}(X \times Y)$ of $(X, Y)$
given history $H = h$ under a joint distribution $\gamma : \mathrm{PMF}(X \times (H \times Y))$. -/
def sliceCoupling (γ : PMF (X × (H × Y))) (h : H) : PMF (X × Y) :=
  posteriorPMF (γ.map reassocHistory) h
/-- Definitional unfolding of `sliceCoupling`. -/
lemma sliceCoupling_def (γ : PMF (X × (H × Y))) (h : H) :
    sliceCoupling γ h = posteriorPMF (γ.map reassocHistory) h := rfl
/-- For any $\gamma : \mathrm{PMF}(X \times (H \times Y))$ whose $H$-marginal is $\nu_H$,
$\gamma(x, (h, y)) = \nu_H(h) \cdot \mathrm{sliceCoupling}\,\gamma\,h\,(x, y)$. -/
theorem mul_sliceCoupling_eq {γ : PMF (X × (H × Y))} {νH : PMF H}
    (hH : γ.map (fun z ↦ z.2.1) = νH) (x : X) (h : H) (y : Y) :
    νH h * sliceCoupling γ h (x, y) = γ (x, (h, y)) := by
  have hcoup : IsPMFCoupling (γ.map reassocHistory) ((γ.map reassocHistory).map Prod.fst) νH :=
    ⟨rfl, (map_snd_map_reassocHistory γ).trans hH⟩
  rw [sliceCoupling_def, mul_posteriorPMF_eq_of_isPMFCoupling hcoup (x, y) h,
    map_reassocHistory_apply]
/-- When $\tilde{\gamma} \in \Gamma(\mu,
\mathrm{autoregressiveExtend}\,\nu_H\,\nu_{\mathrm{Cond}})$ extends $\gamma_H \in \Gamma(\mu,
\nu_H)$ (i.e. $\tilde{\gamma}_{X, H} = \gamma_H$), the history-$h$ slice `sliceCoupling γ_tilde
h` is a coupling of `posteriorPMF γH h` and `νCond h` for every $h \in H$ with $\nu_H(h) \ne 0$. -/
theorem isPMFCoupling_sliceCoupling_of_extends {γ_tilde : PMF (X × (H × Y))} {γH : PMF (X × H)}
    {μ : PMF X} {νH : PMF H} {νCond : H → PMF Y} (hγH : IsPMFCoupling γH μ νH)
    (hγ_tilde : IsPMFCoupling γ_tilde μ (autoregressiveExtend νH νCond))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = γH) {h : H} (hh : νH h ≠ 0) :
    IsPMFCoupling (sliceCoupling γ_tilde h) (posteriorPMF γH h) (νCond h) := by
  have hH : γ_tilde.map (fun z ↦ z.2.1) = νH := by
    have hcomp : (fun z : X × (H × Y) ↦ z.2.1) = Prod.snd ∘ (fun z : X × (H × Y) ↦ (z.1, z.2.1)) :=
      rfl
    rw [hcomp, ← PMF.map_comp, hpref, hγH.map_snd]
  refine (isPMFCoupling_iff_sum_fintype _ _ _).2 ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsum : νH h * ∑ x : X, sliceCoupling γ_tilde h (x, y) = νH h * νCond h y := by
      rw [Finset.mul_sum]
      simp_rw [mul_sliceCoupling_eq hH, hγ_tilde.sum_fst_eq (h, y), autoregressiveExtend_apply]
    have hinv := congrArg ((νH h)⁻¹ * ·) hsum
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hh (νH.apply_ne_top h),
      one_mul, one_mul] at hinv
  · have hsum : νH h * ∑ y : Y, sliceCoupling γ_tilde h (x, y) = νH h * posteriorPMF γH h x := by
      rw [Finset.mul_sum]; simp_rw [mul_sliceCoupling_eq hH]
      rw [mul_posteriorPMF_eq_of_isPMFCoupling hγH x h, ← hpref]
      let re : X × (H × Y) → (X × H) × Y := fun z ↦ ((z.1, z.2.1), z.2.2)
      have hmap_re : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = (γ_tilde.map re).map Prod.fst := by
        rw [PMF.map_comp]; rfl
      rw [hmap_re, (γ_tilde.map re).map_fst_apply_fintype (x, h)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      classical
      rw [PMF.map_apply, tsum_eq_single (x, (h, y))]
      · simp [re]
      · rintro ⟨x', ⟨h', y'⟩⟩ hne
        have hne' : ¬((x = x' ∧ h = h') ∧ y = y') :=
          fun ⟨⟨hx, hh'⟩, hy⟩ ↦ hne (Prod.ext hx.symm (Prod.ext hh'.symm hy.symm))
        simp [re, Prod.ext_iff, hne']
    have hinv := congrArg ((νH h)⁻¹ * ·) hsum
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hh (νH.apply_ne_top h),
      one_mul, one_mul] at hinv
/-- **History-slice joint entropy decomposition**: for any joint distribution $\tilde{\gamma} :
\mathrm{PMF}(X \times (H \times Y))$ whose $H$-marginal is $\nu_H$, $\mathcal{H}(\tilde{\gamma})
= \mathcal{H}(\nu_H) + \sum_{h \in H} \nu_H(h) \, \mathcal{H}(\tilde{\gamma}(X, Y \mid H = h))$. -/
theorem jointEntropy_eq_add_sum_sliceCoupling [Fintype H]
    {γ : PMF (X × (H × Y))} {νH : PMF H} (hH : γ.map (fun z ↦ z.2.1) = νH) : jointEntropy γ =
      pmfShannonEntropyReal νH + ∑ h : H, (νH h).toReal * jointEntropy (sliceCoupling γ h) := by
  rw [jointEntropy_eq_sum]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hpoint : ∀ (h : H) (x : X) (y : Y),
      Real.negMulLog (γ (x, (h, y))).toReal =
        (sliceCoupling γ h (x, y)).toReal * Real.negMulLog (νH h).toReal +
          (νH h).toReal * Real.negMulLog (sliceCoupling γ h (x, y)).toReal := fun h x y ↦ by
    rw [← mul_sliceCoupling_eq hH x h y, ENNReal.toReal_mul, Real.negMulLog_mul]
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum1 : ∀ h : H, ∑ x : X, ∑ y : Y, (sliceCoupling γ h (x, y)).toReal = 1 := fun h ↦
    (Fintype.sum_prod_type fun z : X × Y ↦ (sliceCoupling γ h z).toReal).symm.trans
      (sliceCoupling γ h).sum_toReal_eq_one
  simp_rw [hsum1, one_mul, ← jointEntropy_eq_sum, pmfShannonEntropyReal_def]
end CondEntropyAndSlices
section Greediness
variable {X Y H : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
/-- For any history $h \in H$ with $\nu_H(h) \ne 0$, the history-$h$ slice of `imecStepCoupling
γH νH P γB hγB` coincides with `imecLocalCoupling γH P γB hγB h`. -/
theorem sliceCoupling_imecStepCoupling_of_ne_zero {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H}
    {νCond : H → PMF Y} (hγH : IsPMFCoupling γH μ νH) (P : H → SetPartition X)
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    {h : H} (hh : νH h ≠ 0) :
    sliceCoupling (imecStepCoupling γH νH P γB hγB) h = imecLocalCoupling γH P γB hγB h := by
  have hH : (imecStepCoupling γH νH P γB hγB).map (fun z ↦ z.2.1) = νH := by
    have hcomp : (fun z : X × (H × Y) ↦ z.2.1) = Prod.fst ∘ (Prod.snd : X × (H × Y) → H × Y) := rfl
    rw [hcomp, ← PMF.map_comp, (isPMFCoupling_imecStepCoupling hγH P γB hγB).map_snd,
      map_fst_autoregressiveExtend]
  ext ⟨x, y⟩
  have hmul : νH h * sliceCoupling (imecStepCoupling γH νH P γB hγB) h (x, y) =
      νH h * imecLocalCoupling γH P γB hγB h (x, y) := by
    rw [mul_sliceCoupling_eq hH, imecStepCoupling_apply]
  have hinv := congrArg ((νH h)⁻¹ * ·) hmul
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hh (νH.apply_ne_top h),
    one_mul, one_mul] at hinv
variable [Fintype H]
/-- **Greedy step-wise approximate optimality of IMEC (joint entropy)**: if `singletonPartition X
∈ 𝔓`, each partition $P_h$ satisfies `IsMaxEntropyPartitionIn 𝔓 (posteriorPMF γH h) (P h)`, and
each block coupling $\gamma_{B, h}$ is an $\varepsilon$-approximate minimum-entropy coupling,
then `imecStepCoupling γH νH P γB hγB` achieves joint entropy within $\varepsilon$ of **every**
coupling $\tilde{\gamma} \in \Gamma(\mu,
\mathrm{autoregressiveExtend}\,\nu_H\,\nu_{\mathrm{Cond}})$ extending $\gamma_H$. -/
theorem jointEntropy_imecStepCoupling_le_add_eps
    {𝔓 : Set (SetPartition X)} (hs : singletonPartition X ∈ 𝔓)
    {ε : ℝ} {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H} {νCond : H → PMF Y}
    (hγH : IsPMFCoupling γH μ νH)
    (P : H → SetPartition X) (hP : ∀ h : H, IsMaxEntropyPartitionIn 𝔓 (posteriorPMF γH h) (P h))
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hMEC : ∀ h : H, IsApproxMEC ε (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    {γ_tilde : PMF (X × (H × Y))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ (autoregressiveExtend νH νCond))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = γH) :
    jointEntropy (imecStepCoupling γH νH P γB (fun h ↦ (hMEC h).1)) ≤ jointEntropy γ_tilde + ε := by
  let hγB : ∀ h : H, IsPMFCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h) :=
    fun h ↦ (hMEC h).1
  have hH_step : (imecStepCoupling γH νH P γB hγB).map (fun z ↦ z.2.1) = νH := by
    have hcomp : (fun z : X × (H × Y) ↦ z.2.1) = Prod.fst ∘ (Prod.snd : X × (H × Y) → H × Y) := rfl
    rw [hcomp, ← PMF.map_comp, (isPMFCoupling_imecStepCoupling hγH P γB hγB).map_snd,
      map_fst_autoregressiveExtend]
  have hH_tilde : γ_tilde.map (fun z ↦ z.2.1) = νH := by
    have hcomp : (fun z : X × (H × Y) ↦ z.2.1) = Prod.fst ∘ (Prod.snd : X × (H × Y) → H × Y) := rfl
    rw [hcomp, ← PMF.map_comp, hγ_tilde.map_snd, map_fst_autoregressiveExtend]
  rw [jointEntropy_eq_add_sum_sliceCoupling hH_step, jointEntropy_eq_add_sum_sliceCoupling hH_tilde]
  have hε_sum : ε = ∑ h : H, (νH h).toReal * ε := by
    rw [← Finset.sum_mul, νH.sum_toReal_eq_one, one_mul]
  rw [add_assoc, hε_sum, ← Finset.sum_add_distrib]
  have hsum_le :
      (∑ h : H, (νH h).toReal * jointEntropy (sliceCoupling (imecStepCoupling γH νH P γB hγB) h)) ≤
        ∑ h : H, ((νH h).toReal * jointEntropy (sliceCoupling γ_tilde h) + (νH h).toReal * ε) := by
    refine Finset.sum_le_sum fun h _ ↦ ?_
    by_cases hh : νH h = 0
    · simp [hh]
    · rw [sliceCoupling_imecStepCoupling_of_ne_zero hγH P γB hγB hh, imecLocalCoupling_def,
        ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hSing : (P h).IsZeroProbEquivSingleton (posteriorPMF γH h) :=
        (hP h).isZeroProbEquivSingleton_of_singletonPartition_mem hs
      have hLiftMEC := isApproxMEC_liftBlockCoupling_of_isZeroProbEquivSingleton (hMEC h) hSing
      exact hLiftMEC.2 (sliceCoupling γ_tilde h)
        (isPMFCoupling_sliceCoupling_of_extends hγH hγ_tilde hpref hh)
  linarith
/-- **Greedy step-wise approximate optimality of IMEC (conditional entropy)**: if
`singletonPartition X ∈ 𝔓`, each partition $P_h$ satisfies `IsMaxEntropyPartitionIn 𝔓
(posteriorPMF γH h) (P h)`, and each block coupling $\gamma_{B, h}$ is an
$\varepsilon$-approximate minimum-entropy coupling, then `imecStepCoupling` achieves conditional
entropy $\mathcal{H}(Y_{1:j} \mid X)$ within $\varepsilon$ of every coupling $\tilde{\gamma}$
extending $\gamma_H$. -/
theorem condEntropy_imecStepCoupling_le_add_eps
    {𝔓 : Set (SetPartition X)} (hs : singletonPartition X ∈ 𝔓)
    {ε : ℝ} {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H} {νCond : H → PMF Y}
    (hγH : IsPMFCoupling γH μ νH)
    (P : H → SetPartition X) (hP : ∀ h : H, IsMaxEntropyPartitionIn 𝔓 (posteriorPMF γH h) (P h))
    (γB : ∀ h : H, PMF ((P h).blocks × Y))
    (hMEC : ∀ h : H, IsApproxMEC ε (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    {γ_tilde : PMF (X × (H × Y))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ (autoregressiveExtend νH νCond))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = γH) :
    condEntropy (imecStepCoupling γH νH P γB (fun h ↦ (hMEC h).1)) ≤ condEntropy γ_tilde + ε := by
  have hjoint := jointEntropy_imecStepCoupling_le_add_eps hs hγH P hP γB hMEC hγ_tilde hpref
  have hfst_step := (isPMFCoupling_imecStepCoupling hγH P γB (fun h ↦ (hMEC h).1)).map_fst
  rw [condEntropy_def, condEntropy_def, hfst_step, hγ_tilde.map_fst]; linarith
/-- **Greedy step-wise exact optimality of IMEC (joint entropy)**: when `singletonPartition X ∈
𝔓` and each block coupling $\gamma_{B, h}$ is an exact minimum-entropy coupling,
`imecStepCoupling` minimizes $\mathcal{H}(X, Y_{1:j})$ among all couplings $\tilde{\gamma} \in
\Gamma(\mu, \mathrm{autoregressiveExtend}\,\nu_H\,\nu_{\mathrm{Cond}})$ extending $\gamma_H$. -/
theorem jointEntropy_imecStepCoupling_le {𝔓 : Set (SetPartition X)} (hs : singletonPartition X ∈ 𝔓)
    {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H} {νCond : H → PMF Y} (hγH : IsPMFCoupling γH μ νH)
    (P : H → SetPartition X) (hP : ∀ h : H, IsMaxEntropyPartitionIn 𝔓 (posteriorPMF γH h) (P h))
    (γB : ∀ h : H, PMF ((P h).blocks × Y)) (hMEC : ∀ h : H,
      IsMinimumEntropyCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    {γ_tilde : PMF (X × (H × Y))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ (autoregressiveExtend νH νCond))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = γH) :
    jointEntropy (imecStepCoupling γH νH P γB (fun h ↦ (hMEC h).1)) ≤ jointEntropy γ_tilde := by
  have h0 : ∀ h : H, IsApproxMEC 0 (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h) :=
    fun h ↦ (isApproxMEC_zero_iff _ _ _).2 (hMEC h)
  simpa only [add_zero] using
    jointEntropy_imecStepCoupling_le_add_eps hs hγH P hP γB h0 hγ_tilde hpref
/-- **Greedy step-wise exact optimality of IMEC (conditional entropy)**: when `singletonPartition
X ∈ 𝔓` and each block coupling $\gamma_{B, h}$ is an exact minimum-entropy coupling,
`imecStepCoupling` minimizes $\mathcal{H}(Y_{1:j} \mid X)$ among all couplings $\tilde{\gamma}$
extending $\gamma_H$. -/
theorem condEntropy_imecStepCoupling_le {𝔓 : Set (SetPartition X)} (hs : singletonPartition X ∈ 𝔓)
    {γH : PMF (X × H)} {μ : PMF X} {νH : PMF H} {νCond : H → PMF Y} (hγH : IsPMFCoupling γH μ νH)
    (P : H → SetPartition X) (hP : ∀ h : H, IsMaxEntropyPartitionIn 𝔓 (posteriorPMF γH h) (P h))
    (γB : ∀ h : H, PMF ((P h).blocks × Y)) (hMEC : ∀ h : H,
      IsMinimumEntropyCoupling (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h))
    {γ_tilde : PMF (X × (H × Y))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ (autoregressiveExtend νH νCond))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = γH) :
    condEntropy (imecStepCoupling γH νH P γB (fun h ↦ (hMEC h).1)) ≤ condEntropy γ_tilde := by
  have h0 : ∀ h : H, IsApproxMEC 0 (γB h) ((P h).blockPMF (posteriorPMF γH h)) (νCond h) :=
    fun h ↦ (isApproxMEC_zero_iff _ _ _).2 (hMEC h)
  simpa only [add_zero] using
    condEntropy_imecStepCoupling_le_add_eps hs hγH P hP γB h0 hγ_tilde hpref
/-- **Multi-step greedy approximate optimality of IMEC (joint entropy)**: at iteration $m + 1$ of
`imecChainCouplingWith`, if `singletonPartition X ∈ 𝔓`, each partition $P_m(h)$ is a
maximum-entropy partition in $\mathfrak{P}$ under the step-$m$ posterior, and each block coupling
`mec m h` is an $\varepsilon$-approximate minimum-entropy coupling, then the step-$(m + 1)$ chain
coupling achieves joint entropy within $\varepsilon$ of **every** coupling $\tilde{\gamma} \in
\Gamma(\mu, \nu_{m + 1})$ extending the step-$m$ chain coupling. -/
theorem jointEntropy_imecChainCouplingWith_succ_le_add_eps
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    {𝔓 : Set (SetPartition X)} (hs : singletonPartition X ∈ 𝔓)
    {ε : ℝ} {μ : PMF X}
    {νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)}
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((P m h).blocks × Y m) // IsPMFCoupling γB ((P m h).blockPMF p) (νCond m h)})
    (m : ℕ)
    (hP : ∀ h : PrefixSpace Y m,
      IsMaxEntropyPartitionIn 𝔓 (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h) (P m h))
    (hMEC : ∀ h : PrefixSpace Y m,
      IsApproxMEC ε
        (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).1
        ((P m h).blockPMF (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h))
        (νCond m h))
    {γ_tilde : PMF (X × PrefixSpace Y (m + 1))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ (autoregressiveMarginal νCond (m + 1)))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = imecChainCouplingWith μ νCond P mec m) :
    jointEntropy (imecChainCouplingWith μ νCond P mec (m + 1)) ≤ jointEntropy γ_tilde + ε :=
  jointEntropy_imecStepCoupling_le_add_eps hs
    (isPMFCoupling_imecChainCouplingWith μ νCond P mec m) (P m) hP
    (fun h ↦ (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).1) hMEC
    hγ_tilde hpref
/-- **Multi-step greedy approximate optimality of IMEC (conditional entropy)**: at iteration $m + 1$
of `imecChainCouplingWith`, if `singletonPartition X ∈ 𝔓`, each partition $P_m(h)$ is a
maximum-entropy partition in $\mathfrak{P}$ under the step-$m$ posterior, and each block coupling
`mec m h` is an $\varepsilon$-approximate minimum-entropy coupling, then the step-$(m + 1)$ chain
coupling achieves conditional entropy $\mathcal{H}(Y_{1:m+1} \mid X)$ within $\varepsilon$ of
**every** coupling $\tilde{\gamma} \in \Gamma(\mu, \nu_{m + 1})$ extending the step-$m$ chain
coupling. -/
theorem condEntropy_imecChainCouplingWith_succ_le_add_eps
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    {𝔓 : Set (SetPartition X)} (hs : singletonPartition X ∈ 𝔓)
    {ε : ℝ} {μ : PMF X}
    {νCond : ∀ m : ℕ, PrefixSpace Y m → PMF (Y m)}
    (P : ∀ m : ℕ, PrefixSpace Y m → SetPartition X)
    (mec : ∀ (m : ℕ) (h : PrefixSpace Y m) (p : PMF X),
      {γB : PMF ((P m h).blocks × Y m) // IsPMFCoupling γB ((P m h).blockPMF p) (νCond m h)})
    (m : ℕ)
    (hP : ∀ h : PrefixSpace Y m,
      IsMaxEntropyPartitionIn 𝔓 (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h) (P m h))
    (hMEC : ∀ h : PrefixSpace Y m,
      IsApproxMEC ε
        (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).1
        ((P m h).blockPMF (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h))
        (νCond m h))
    {γ_tilde : PMF (X × PrefixSpace Y (m + 1))}
    (hγ_tilde : IsPMFCoupling γ_tilde μ (autoregressiveMarginal νCond (m + 1)))
    (hpref : γ_tilde.map (fun z ↦ (z.1, z.2.1)) = imecChainCouplingWith μ νCond P mec m) :
    condEntropy (imecChainCouplingWith μ νCond P mec (m + 1)) ≤ condEntropy γ_tilde + ε :=
  condEntropy_imecStepCoupling_le_add_eps hs
    (isPMFCoupling_imecChainCouplingWith μ νCond P mec m) (P m) hP
    (fun h ↦ (mec m h (posteriorPMF (imecChainCouplingWith μ νCond P mec m) h)).1) hMEC
    hγ_tilde hpref
end Greediness
/-! ## Special Cases: Tabular IMEC (TIMEC), Factored IMEC (FIMEC), and Factorability -/
section TIMEC
variable (X : Type*) [Fintype X] [DecidableEq X]
/-- The candidate partition set $\mathfrak{P}_{\mathrm{TIMEC}} = \mathrm{Set.univ}$ of all
partitions of $X$ used by Tabular IMEC. -/
def timecPartitionSet : Set (SetPartition X) := Set.univ
/-- Definitional unfolding of `timecPartitionSet`. -/
lemma timecPartitionSet_def : timecPartitionSet X = Set.univ := rfl
/-- The singleton partition belongs to `timecPartitionSet X`. -/
theorem singletonPartition_mem_timecPartitionSet :
    singletonPartition X ∈ timecPartitionSet X := Set.mem_univ _
variable {X}
/-- Every partition $P$ of $X$ belongs to `timecPartitionSet X`. -/
@[simp] lemma mem_timecPartitionSet (P : SetPartition X) : P ∈ timecPartitionSet X := Set.mem_univ P
/-- A partition $P$ is a maximum-entropy partition in `timecPartitionSet X` under $p$ if and only
if $P$ is equivalent to the partition of singletons up to zero-probability elements under $p$. -/
theorem isMaxEntropyPartitionIn_timecPartitionSet_iff (p : PMF X) (P : SetPartition X) :
    IsMaxEntropyPartitionIn (timecPartitionSet X) p P ↔ P.IsZeroProbEquivSingleton p := by
  simp [IsMaxEntropyPartitionIn, timecPartitionSet,
    P.forall_partitionEntropy_le_iff_isZeroProbEquivSingleton p]
/-- The singleton partition `singletonPartition X` is always a maximum-entropy partition in
`timecPartitionSet X` for every distribution $p : \mathrm{PMF}(X)$. -/
theorem isMaxEntropyPartitionIn_timecPartitionSet_singletonPartition (p : PMF X) :
    IsMaxEntropyPartitionIn (timecPartitionSet X) p (singletonPartition X) :=
  (isMaxEntropyPartitionIn_timecPartitionSet_iff p (singletonPartition X)).2
    (SetPartition.isZeroProbEquivSingleton_singletonPartition p)
end TIMEC
section FIMEC
variable {ι : Type*} {X : ι → Type*}
/-- Coordinate projection $\pi_i : (\prod_{j \in \iota} X_j) \to X_i$ mapping a vector $x$ to its
$i$-th component $x_i$. -/
def coordProj (i : ι) (x : ∀ j, X j) : X i := x i
/-- Definitional unfolding of `coordProj`. -/
lemma coordProj_def (i : ι) (x : ∀ j, X j) : coordProj i x = x i := rfl
/-- Pointwise evaluation of `coordProj`. -/
@[simp, grind =] lemma coordProj_apply (i : ι) (x : ∀ j, X j) : coordProj i x = x i := rfl
/-- The $i$-th coordinate marginal $\mu_i = (\pi_i)_\# \mu : \mathrm{PMF}(X_i)$ of a distribution
$\mu : \mathrm{PMF}(\prod_{j \in \iota} X_j)$. -/
def coordMarginal (μ : PMF (∀ j, X j)) (i : ι) : PMF (X i) := μ.map (coordProj i)
/-- Definitional unfolding of `coordMarginal`. -/
lemma coordMarginal_def (μ : PMF (∀ j, X j)) (i : ι) :
    coordMarginal μ i = μ.map (coordProj i) := rfl
/-- Pointwise evaluation of `coordMarginal μ i a` as the sum of $\mu(x)$ over the coordinate
slice $\{x \mid x_i = a\}$. -/
theorem coordMarginal_apply [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] (μ : PMF (∀ j, X j)) (i : ι) (a : X i) :
    coordMarginal μ i a = ∑ x : ∀ j, X j with x i = a, μ x := by
  rw [coordMarginal_def, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : a = x i
  · rw [coordProj_apply, ite_eq_left h, ite_eq_left h.symm]
  · rw [coordProj_apply, ite_eq_right h, ite_eq_right (Ne.symm h)]
/-- **Factorability of a multivariate distribution**: a distribution $\mu : \mathrm{PMF}(\prod_{j
\in \iota} X_j)$ is factorable if $\mu(x) = \prod_{i \in \iota} \mu_i(x_i)$ for all $x \in
\prod_{j \in \iota} X_j$. -/
def IsFactorablePMF [Fintype ι] (μ : PMF (∀ j, X j)) : Prop :=
  ∀ x : ∀ j, X j, μ x = ∏ i : ι, coordMarginal μ i (x i)
/-- Definitional unfolding of `IsFactorablePMF`. -/
lemma isFactorablePMF_def [Fintype ι] (μ : PMF (∀ j, X j)) :
    IsFactorablePMF μ = (∀ x : ∀ j, X j, μ x = ∏ i : ι, coordMarginal μ i (x i)) := rfl
/-- Characterization of `IsFactorablePMF`. -/
@[simp, grind =] lemma isFactorablePMF_iff [Fintype ι] (μ : PMF (∀ j, X j)) :
    IsFactorablePMF μ ↔ ∀ x : ∀ j, X j, μ x = ∏ i : ι, coordMarginal μ i (x i) := Iff.rfl
private lemma sum_prod_pi_eq_one [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)]
    (μs : ∀ i, PMF (X i)) : ∑ x : ∀ j, X j, ∏ i : ι, μs i (x i) = 1 := by
  rw [← Fintype.prod_sum fun i a ↦ μs i a]
  exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype fun a ↦ μs i a).symm.trans (μs i).tsum_coe
/-- The product probability mass function $\bigotimes_{i \in \iota} \mu_i$ on $\prod_{j \in
\iota} X_j$ with independent coordinate marginals `μs : ∀ i, PMF (X i)`. -/
def productPMF [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)]
    (μs : ∀ i, PMF (X i)) : PMF (∀ j, X j) :=
  PMF.ofFintype (fun x ↦ ∏ i : ι, μs i (x i)) (by exact sum_prod_pi_eq_one μs)
/-- Definitional unfolding of `productPMF`. -/
lemma productPMF_def [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)] (μs : ∀ i, PMF (X i)) :
    productPMF μs =
      PMF.ofFintype (fun x ↦ ∏ i : ι, μs i (x i)) (by exact sum_prod_pi_eq_one μs) := rfl
/-- Pointwise evaluation of `productPMF μs`. -/
@[simp, grind =] lemma productPMF_apply [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)]
    (μs : ∀ i, PMF (X i)) (x : ∀ j, X j) : productPMF μs x = ∏ i : ι, μs i (x i) := rfl
private lemma sum_prod_filter_coord_eq [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] (f : ∀ i, X i → ℝ≥0∞) (i₀ : ι) (a : X i₀) :
    (∑ x : ∀ j, X j with x i₀ = a, ∏ i : ι, f i (x i)) =
      f i₀ a * ∏ i ∈ Finset.univ.erase i₀, ∑ b : X i, f i b := by
  let g : ∀ i : ι, X i → ℝ≥0∞ := fun i b ↦
    if h : i = i₀ then (if h ▸ b = a then f i b else 0) else f i b
  have hpoint : ∀ x : ∀ j, X j,
      (if x i₀ = a then ∏ i : ι, f i (x i) else 0) = ∏ i : ι, g i (x i) := fun x ↦ by
    by_cases hxa : x i₀ = a
    · rw [ite_eq_left hxa]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [g]
      split_ifs with hi hba
      · rfl
      · subst hi; exact (hba hxa).elim
      · rfl
    · rw [ite_eq_right hxa]
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      dsimp [g]; rw [dite_eq_left rfl, ite_eq_right hxa]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun x _ ↦ hpoint x, ← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ b : X i, g i b) (Finset.mem_univ i₀)]
  congr 1
  · have hg₀ : ∀ b : X i₀, g i₀ b = if b = a then f i₀ b else 0 := fun b ↦ dite_eq_left rfl
    simp_rw [hg₀]; rw [Finset.sum_ite_eq' Finset.univ a (f i₀), ite_eq_left (Finset.mem_univ a)]
  · exact Finset.prod_congr rfl fun i hi ↦ Finset.sum_congr rfl fun b _ ↦
      dite_eq_right (Finset.ne_of_mem_erase hi)
/-- The $i$-th coordinate marginal of `productPMF μs` recovers `μs i`. -/
@[simp, grind =] theorem coordMarginal_productPMF [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)]
    (μs : ∀ i, PMF (X i)) (i : ι) : coordMarginal (productPMF μs) i = μs i := by
  classical
  ext a; rw [coordMarginal_apply]
  simp_rw [productPMF_apply]; rw [sum_prod_filter_coord_eq (fun j b ↦ μs j b) i a,
    Finset.prod_eq_one fun j _ ↦ (tsum_fintype fun b ↦ μs j b).symm.trans (μs j).tsum_coe,
    mul_one]
/-- Every product distribution `productPMF μs` satisfies `IsFactorablePMF`. -/
theorem isFactorablePMF_productPMF [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)]
    (μs : ∀ i, PMF (X i)) :
    IsFactorablePMF (productPMF μs) := fun x ↦ by simp [coordMarginal_productPMF]
variable (X) [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
/-- Coordinate slice $\{x \in \prod_{j \in \iota} X_j \mid x_i = a\}$ fixing coordinate $i$ to
$a$. -/
def coordSlice (i : ι) (a : X i) : Finset (∀ j, X j) := Finset.univ.filter fun x ↦ x i = a
/-- Membership in `coordSlice X i a`. -/
@[simp, grind =] lemma mem_coordSlice {i : ι} {a : X i} {x : ∀ j, X j} :
    x ∈ coordSlice X i a ↔ x i = a := by simp [coordSlice]
/-- The $i$-th coordinate partition $\mathcal{P}_i = \{\{x \mid x_i = a\} \mid a \in X_i\}$ of
$\prod_{j \in \iota} X_j$ used by Factored IMEC. -/
def fimecCoordPartition (i : ι) : SetPartition (∀ j, X j) where
  blocks := Finset.univ.image (coordSlice X i)
  pairwiseDisjoint := by
    rintro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.1 hB₁ with ⟨a₁, -, rfl⟩
    rcases Finset.mem_image.1 hB₂ with ⟨a₂, -, rfl⟩
    refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
    rw [← (mem_coordSlice X).1 hx₁, ← (mem_coordSlice X).1 hx₂]
  cover := fun x ↦
    ⟨coordSlice X i (x i), Finset.mem_image.2 ⟨x i, Finset.mem_univ _, rfl⟩,
      (mem_coordSlice X).2 rfl⟩
/-- The candidate partition set $\mathfrak{P}_{\mathrm{FIMEC}} = \{\mathcal{P}_i \mid i \in
\iota\}$ of coordinate partitions used by Factored IMEC. -/
def fimecPartitionSet : Set (SetPartition (∀ j, X j)) := Set.range (fimecCoordPartition X)
/-- Definitional unfolding of `fimecPartitionSet`. -/
lemma fimecPartitionSet_def : fimecPartitionSet X = Set.range (fimecCoordPartition X) := rfl
/-- Under `fimecCoordPartition X i`, the block containing $x$ is `coordSlice X i (x i)`. -/
@[simp, grind =] lemma blockOf_fimecCoordPartition (i : ι) (x : ∀ j, X j) :
    (fimecCoordPartition X i).blockOf x = coordSlice X i (x i) :=
  ((fimecCoordPartition X i).blockOf_eq_iff
    (Finset.mem_image.2 ⟨x i, Finset.mem_univ _, rfl⟩)).2 ((mem_coordSlice X).2 rfl)
/-- The block subtype element of `fimecCoordPartition X i` corresponding to $a \in X_i$. -/
def fimecSliceBlock (i : ι) (a : X i) : (fimecCoordPartition X i).blocks :=
  ⟨coordSlice X i a, Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩⟩
/-- `(fimecCoordPartition X i).blockFun x` equals `fimecSliceBlock X i (x i)`. -/
@[simp, grind =] lemma blockFun_fimecCoordPartition (i : ι) (x : ∀ j, X j) :
    (fimecCoordPartition X i).blockFun x = fimecSliceBlock X i (x i) := by
  ext; simp [fimecSliceBlock]
/-- When all component spaces $X_j$ are nonempty, `coordSlice X i` is injective. -/
theorem injective_coordSlice [∀ j, Nonempty (X j)] (i : ι) :
    Function.Injective (coordSlice X i) := fun a₁ a₂ h ↦ by
  let x₀ : ∀ j, X j := fun j ↦ Classical.arbitrary (X j)
  have hx : Function.update x₀ i a₁ ∈ coordSlice X i a₂ := by
    rw [← h, mem_coordSlice, Function.update_self]
  simpa [Function.update_self] using (mem_coordSlice X).1 hx
/-- When all component spaces $X_j$ are nonempty, `fimecSliceBlock X i` is injective. -/
theorem injective_fimecSliceBlock [∀ j, Nonempty (X j)] (i : ι) :
    Function.Injective (fimecSliceBlock X i) := fun _ _ h ↦
  injective_coordSlice X i (congrArg Subtype.val h)
variable {X}
/-- Pointwise evaluation of `(fimecCoordPartition X i).blockPMF μ` at `fimecSliceBlock X i a`
equals the $i$-th coordinate marginal `coordMarginal μ i a`. -/
@[grind =] lemma blockPMF_fimecCoordPartition_slice (μ : PMF (∀ j, X j)) (i : ι) (a : X i) :
    (fimecCoordPartition X i).blockPMF μ (fimecSliceBlock X i a) = coordMarginal μ i a := by
  rw [SetPartition.blockPMF_apply, coordMarginal_apply]; rfl
/-- The partition entropy of `fimecCoordPartition X i` under $\mu$ equals the Shannon entropy of
the $i$-th coordinate marginal `coordMarginal μ i`. -/
theorem partitionEntropy_fimecCoordPartition [∀ j, Nonempty (X j)] (μ : PMF (∀ j, X j)) (i : ι) :
    (fimecCoordPartition X i).partitionEntropy μ = pmfShannonEntropyReal (coordMarginal μ i) := by
  have hmap : (fimecCoordPartition X i).blockPMF μ =
      (coordMarginal μ i).map (fimecSliceBlock X i) := by
    rw [SetPartition.blockPMF_def, coordMarginal_def, PMF.map_comp]
    congr 1; exact funext (blockFun_fimecCoordPartition X i)
  rw [SetPartition.partitionEntropy_def, hmap,
    pmfShannonEntropyReal_map_of_injective _ (injective_fimecSliceBlock X i)]
/-- Selecting a maximum-entropy partition in `fimecPartitionSet X` under $p$ is equivalent to
selecting a coordinate $i^* \in \iota$ maximizing $\mathcal{H}(p_{i^*})$. -/
theorem isMaxEntropyPartitionIn_fimecPartitionSet_iff [∀ j, Nonempty (X j)]
    (p : PMF (∀ j, X j)) (iStar : ι) :
    IsMaxEntropyPartitionIn (fimecPartitionSet X) p (fimecCoordPartition X iStar) ↔
      ∀ i : ι, pmfShannonEntropyReal (coordMarginal p i) ≤
        pmfShannonEntropyReal (coordMarginal p iStar) := by
  simp only [IsMaxEntropyPartitionIn, fimecPartitionSet, Set.mem_range, exists_apply_eq_apply,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, partitionEntropy_fimecCoordPartition]
/-- **Factored FIMEC one-step coupling formula**: when $p$ satisfies `IsFactorablePMF p`, lifting
a block coupling $\gamma_B$ along `fimecCoordPartition X iStar` produces $\gamma(x, y) =
\gamma_B(\mathcal{B}_{\mathcal{P}_{i^*}}(x), y) \cdot \prod_{i \ne i^*} p_i(x_i)$. -/
theorem liftBlockCoupling_fimecCoordPartition_eq_mul_prod_erase {Y : Type*} [Fintype Y]
    {p : PMF (∀ j, X j)} (hp : IsFactorablePMF p) {q : PMF Y} (iStar : ι)
    (γB : PMF ((fimecCoordPartition X iStar).blocks × Y))
    (hγB : IsPMFCoupling γB ((fimecCoordPartition X iStar).blockPMF p) q) (x : ∀ j, X j) (y : Y) :
    liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB (x, y) =
      γB ((fimecCoordPartition X iStar).blockFun x, y) *
        ∏ i ∈ Finset.univ.erase iStar, coordMarginal p i (x i) := by
  rw [liftBlockCoupling_apply]; dsimp only
  rw [blockFun_fimecCoordPartition, blockPMF_fimecCoordPartition_slice,
    hp x, ← Finset.mul_prod_erase Finset.univ (fun i ↦ coordMarginal p i (x i))
      (Finset.mem_univ iStar)]
  by_cases h0 : coordMarginal p iStar (x iStar) = 0
  · have hγ0 : γB (fimecSliceBlock X iStar (x iStar), y) = 0 := by
      have hle : γB (fimecSliceBlock X iStar (x iStar), y) ≤
          ∑ y' : Y, γB (fimecSliceBlock X iStar (x iStar), y') :=
        Finset.single_le_sum (f := fun y' ↦ γB (fimecSliceBlock X iStar (x iStar), y'))
          (fun _ _ ↦ zero_le) (Finset.mem_univ y)
      have hsum := (hγB.sum_snd_eq (fimecSliceBlock X iStar (x iStar))).trans
        ((blockPMF_fimecCoordPartition_slice p iStar (x iStar)).trans h0)
      exact le_antisymm (hle.trans_eq hsum) zero_le
    simp [h0, hγ0]
  · rw [mul_right_comm (coordMarginal p iStar (x iStar)),
      ENNReal.mul_inv_cancel h0 ((coordMarginal p iStar).apply_ne_top _), one_mul, mul_comm]
private lemma posteriorPMF_fimec_apply_eq_mul_prod_erase {Y : Type*} [Fintype Y]
    {p : PMF (∀ j, X j)} (hp : IsFactorablePMF p) {q : PMF Y} (iStar : ι)
    (γB : PMF ((fimecCoordPartition X iStar).blocks × Y))
    (hγB : IsPMFCoupling γB ((fimecCoordPartition X iStar).blockPMF p) q)
    {y : Y} (hy : q y ≠ 0) (x : ∀ j, X j) :
    posteriorPMF (liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB) y x =
      (γB (fimecSliceBlock X iStar (x iStar), y) * (q y)⁻¹) *
        ∏ i ∈ Finset.univ.erase iStar, coordMarginal p i (x i) := by
  have hL := isPMFCoupling_liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB
  rw [posteriorPMF_apply_of_isPMFCoupling hL hy x,
    liftBlockCoupling_fimecCoordPartition_eq_mul_prod_erase hp iStar γB hγB x y,
    blockFun_fimecCoordPartition, mul_right_comm]
private lemma sum_fimec_block_mul_inv_eq_one {Y : Type*} [∀ j, Nonempty (X j)]
    {p : PMF (∀ j, X j)} {q : PMF Y} (iStar : ι)
    (γB : PMF ((fimecCoordPartition X iStar).blocks × Y))
    (hγB : IsPMFCoupling γB ((fimecCoordPartition X iStar).blockPMF p) q)
    {y : Y} (hy : q y ≠ 0) :
    ∑ b : X iStar, γB (fimecSliceBlock X iStar b, y) * (q y)⁻¹ = 1 := by
  rw [← Finset.sum_mul]
  have hbij : (∑ b : X iStar, γB (fimecSliceBlock X iStar b, y)) =
      ∑ B : (fimecCoordPartition X iStar).blocks, γB (B, y) := by
    refine Finset.sum_bij (fun b _ ↦ fimecSliceBlock X iStar b) (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ injective_fimecSliceBlock X iStar h) (fun B _ ↦ ?_) (fun _ _ ↦ rfl)
    rcases Finset.mem_image.1 B.2 with ⟨a, -, ha⟩
    exact ⟨a, Finset.mem_univ a, Subtype.ext ha⟩
  rw [hbij, hγB.sum_fst_eq y, ENNReal.mul_inv_cancel hy (q.apply_ne_top y)]
/-- **FIMEC selected-coordinate marginal update law**: when $p$ satisfies `IsFactorablePMF p` and
$q(y) \ne 0$, the updated $i^*$-th coordinate marginal of the FIMEC Bayes posterior at $a \in
X_{i^*}$ equals $\gamma_B(\mathcal{B}_{\mathcal{P}_{i^*}}(a), y) \cdot q(y)^{-1}$. -/
theorem coordMarginal_posteriorPMF_fimec_self {Y : Type*} [Fintype Y]
    {p : PMF (∀ j, X j)} (hp : IsFactorablePMF p) {q : PMF Y} (iStar : ι)
    (γB : PMF ((fimecCoordPartition X iStar).blocks × Y))
    (hγB : IsPMFCoupling γB ((fimecCoordPartition X iStar).blockPMF p) q)
    {y : Y} (hy : q y ≠ 0) (a : X iStar) :
    coordMarginal (posteriorPMF (liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB) y)
        iStar a =
      γB (fimecSliceBlock X iStar a, y) * (q y)⁻¹ := by
  let f : ∀ i : ι, X i → ℝ≥0∞ := fun i b ↦
    if h : i = iStar then γB (fimecSliceBlock X iStar (h ▸ b), y) * (q y)⁻¹
    else coordMarginal p i b
  have hpost : ∀ x : ∀ j, X j,
      posteriorPMF (liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB) y x =
        ∏ i : ι, f i (x i) := fun x ↦ by
    rw [posteriorPMF_fimec_apply_eq_mul_prod_erase hp iStar γB hγB hy x,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (x i)) (Finset.mem_univ iStar)]
    congr 1
    · dsimp only [f]; rw [dite_eq_left rfl]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        dsimp only [f]; rw [dite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [coordMarginal_apply]
  simp_rw [hpost]
  rw [sum_prod_filter_coord_eq f iStar a]
  have hprod1 : ∏ i ∈ Finset.univ.erase iStar, ∑ b : X i, f i b = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp_rw [show ∀ b : X i, f i b = coordMarginal p i b from
        fun _ ↦ dite_eq_right (Finset.ne_of_mem_erase hi)]
      exact (tsum_fintype fun b ↦ coordMarginal p i b).symm.trans (coordMarginal p i).tsum_coe
  rw [hprod1, mul_one]
  exact dite_eq_left rfl
/-- **FIMEC unselected-coordinate marginal invariance law**: when $p$ satisfies `IsFactorablePMF p`
and $q(y) \ne 0$, every coordinate marginal $i \ne i^*$ of the FIMEC Bayes posterior is unchanged
from `coordMarginal p i`. -/
theorem coordMarginal_posteriorPMF_fimec_of_ne {Y : Type*} [Fintype Y]
    [∀ j, Nonempty (X j)] {p : PMF (∀ j, X j)} (hp : IsFactorablePMF p) {q : PMF Y} (iStar : ι)
    (γB : PMF ((fimecCoordPartition X iStar).blocks × Y))
    (hγB : IsPMFCoupling γB ((fimecCoordPartition X iStar).blockPMF p) q)
    {y : Y} (hy : q y ≠ 0) {i : ι} (hi : i ≠ iStar) :
    coordMarginal (posteriorPMF (liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB) y) i =
      coordMarginal p i := by
  let f : ∀ j : ι, X j → ℝ≥0∞ := fun j b ↦
    if h : j = iStar then γB (fimecSliceBlock X iStar (h ▸ b), y) * (q y)⁻¹
    else coordMarginal p j b
  have hpost : ∀ x : ∀ j, X j,
      posteriorPMF (liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB) y x =
        ∏ j : ι, f j (x j) := fun x ↦ by
    rw [posteriorPMF_fimec_apply_eq_mul_prod_erase hp iStar γB hγB hy x,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ iStar)]
    congr 1
    · dsimp only [f]; rw [dite_eq_left rfl]
    · exact Finset.prod_congr rfl fun j hj ↦ by
        dsimp only [f]; rw [dite_eq_right (Finset.ne_of_mem_erase hj)]
  have hsum_f : ∀ j : ι, ∑ b : X j, f j b = 1 := fun j ↦ by
    by_cases hj : j = iStar
    · subst hj
      simp_rw [show ∀ b : X j, f j b = γB (fimecSliceBlock X j b, y) * (q y)⁻¹ from
        fun _ ↦ dite_eq_left rfl]
      exact sum_fimec_block_mul_inv_eq_one j γB hγB hy
    · simp_rw [show ∀ b : X j, f j b = coordMarginal p j b from fun _ ↦ dite_eq_right hj]
      exact (tsum_fintype fun b ↦ coordMarginal p j b).symm.trans (coordMarginal p j).tsum_coe
  ext a
  rw [coordMarginal_apply]
  simp_rw [hpost]
  rw [sum_prod_filter_coord_eq f i a, Finset.prod_eq_one fun j _ ↦ hsum_f j, mul_one]
  exact dite_eq_right hi
/-- **Preservation of factorability under FIMEC Bayes posterior updates**: when $p$ satisfies
`IsFactorablePMF p`, for any coordinate $i^* \in \iota$, block coupling $\gamma_B$, and
observation $y \in Y$, the updated posterior `posteriorPMF (liftBlockCoupling
(fimecCoordPartition X iStar) p γB hγB) y` also satisfies `IsFactorablePMF`. -/
theorem isFactorablePMF_posteriorPMF_fimec {Y : Type*} [Fintype Y]
    [∀ j, Nonempty (X j)] {p : PMF (∀ j, X j)} (hp : IsFactorablePMF p) {q : PMF Y} (iStar : ι)
    (γB : PMF ((fimecCoordPartition X iStar).blocks × Y))
    (hγB : IsPMFCoupling γB ((fimecCoordPartition X iStar).blockPMF p) q) (y : Y) : IsFactorablePMF
      (posteriorPMF (liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB) y) := by
  have hL := isPMFCoupling_liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB
  by_cases hy : q y = 0
  · have hy' : ¬(liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB).map Prod.snd y ≠ 0 := by
      rw [hL.map_snd]; exact not_not.2 hy
    rw [posteriorPMF_def, dite_eq_right hy', hL.map_fst]; exact hp
  · intro x
    rw [posteriorPMF_fimec_apply_eq_mul_prod_erase hp iStar γB hγB hy x,
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ coordMarginal
          (posteriorPMF (liftBlockCoupling (fimecCoordPartition X iStar) p γB hγB) y) i (x i))
        (Finset.mem_univ iStar)]
    congr 1
    · exact (coordMarginal_posteriorPMF_fimec_self hp iStar γB hγB hy (x iStar)).symm
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [coordMarginal_posteriorPMF_fimec_of_ne hp iStar γB hγB hy (Finset.ne_of_mem_erase hi)]
end FIMEC
/-! ## Partition Size Bounds -/
section ComplexityBounds
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- The number of blocks in `singletonPartition X` equals `Fintype.card X`. -/
@[simp, grind =] theorem card_singletonPartition_blocks :
    (singletonPartition X).blocks.card = Fintype.card X := by
  rw [singletonPartition_blocks,
    Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_inj.1 h, Finset.card_univ]
/-- The number of blocks in `fimecCoordPartition X i` equals `Fintype.card (X i)`. -/
@[simp, grind =] theorem card_fimecCoordPartition_blocks {ι : Type*} (X : ι → Type*)
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Nonempty (X j)] (i : ι) : (fimecCoordPartition X i).blocks.card = Fintype.card (X i) := by
  change (Finset.univ.image (coordSlice X i)).card = Fintype.card (X i)
  rw [Finset.card_image_of_injective _ (injective_coordSlice X i), Finset.card_univ]
/-- The candidate set `fimecPartitionSet X` of coordinate partitions is covered by a finite set
of cardinality at most $|\iota| = n$. -/
theorem card_fimecPartitionSet_le {ι : Type*} (X : ι → Type*)
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] :
    ∃ s : Finset (SetPartition (∀ j, X j)),
      (s : Set (SetPartition (∀ j, X j))) = fimecPartitionSet X ∧ s.card ≤ Fintype.card ι := by
  classical
  refine ⟨Finset.univ.image (fimecCoordPartition X), ?_, Finset.card_image_le⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, fimecPartitionSet_def]
end ComplexityBounds
end Papers.arxiv_2405_19540
end
