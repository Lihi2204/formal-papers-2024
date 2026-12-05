module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Cache-Aided MIMO Communications: DoF Analysis and Transmitter
   Optimization", arXiv:2407.15743 (v3), https://arxiv.org/abs/2407.15743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetTangent
public import Papers.arxiv_2407_15743.SystemModel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Multicast Transmit Covariance Matrix Design for MIMO-CC (Supplementary)

This module is a supplementary formalization of the general multi-group multicast multiple-access
channel (MAC) log-determinant transmit covariance successive convex approximation (SCA) design
under standard Lean axioms. This material was present in an earlier revision of *Cache-Aided MIMO
Communications: DoF Analysis and Transmitter Optimization* and is omitted from the compiled
`arXiv:2407.15743v3` text (where `%\input{LogDet}` is commented out at `main.tex:241`):

1. **Multicast codeword index sets (`multicastGroups`, `intendedGroups`,
   `interferenceGroups`)**: `(t + 1)`-element user subsets `multicastGroups U t` within an
   active user set `U`, partitioned for each user `k` into intended multicast groups
   `intendedGroups U t k` (`k ∈ T`) and interfering multicast groups `interferenceGroups U t k`
   (`k ∉ T`), with cardinalities `Nat.choose (#U - 1) t` and `Nat.choose (#U - 1) (t + 1)`.
2. **Transmit covariance cone, interference-plus-noise covariance, and MAC rate bounds**:
   convexity of the positive-semidefinite covariance cone `psdCovCone`, nonnegativity of
   `totalCovPower`, positive definiteness of `interferenceNoiseCov` and
   `signalPlusInterfCov`, exact identity `macRateBound_eq_macRateDiff` rewriting the
   multiple-access channel (MAC) log-determinant rate bound as a difference of convex
   log-determinants, and `macSymmetricRate_epigraph_equiv` reducing codeword rate tuples to a
   single symmetric rate `R`.
3. **DC first-order Taylor lower bound and SCA convex subproblem**: first-order tangent minorant
   `scaNegLogDetSurrogate` for `-Real.log (RCLike.re Q_k.det)`
   (`scaNegLogDetSurrogate_le_neg_log_det`, strict inequality away from the base point, and
   equality at `Kx = Kbar`), concave rate surrogate `scaRateSurrogate`
   (`scaRateSurrogate_le_macRate`, `scaRateSurrogate_self`, `concaveOn_scaRateSurrogate`),
   convexity of the SCA subproblem feasible set, and feasibility preservation across SCA
   iterations (`scaStep_feasible_of_prev`, `macFeasible_of_scaStep`).
4. **Concrete non-degenerate complex MIMO-CC instantiation (`logDet_sca_witness`)**:
   explicit complex `K = 3, L = 3, G = 2, t = 1, Ω = 3, N₀ = 1, P_T = 3` benchmark verifying
   positive definiteness, power budget, strict inner-approximation inequality, and base-point
   tightness.

## Main declarations

- `Papers.arxiv_2407_15743.multicastGroups`, `Papers.arxiv_2407_15743.intendedGroups`,
  `Papers.arxiv_2407_15743.interferenceGroups`,
  `Papers.arxiv_2407_15743.card_multicastGroups`,
  `Papers.arxiv_2407_15743.card_intendedGroups`,
  `Papers.arxiv_2407_15743.card_interferenceGroups`,
  `Papers.arxiv_2407_15743.intendedGroups_nonempty`
- `Papers.arxiv_2407_15743.psdCovCone`, `Papers.arxiv_2407_15743.convex_psdCovCone`,
  `Papers.arxiv_2407_15743.totalCovPower`, `Papers.arxiv_2407_15743.totalCovPower_nonneg`
- `Papers.arxiv_2407_15743.interferenceNoiseCov`,
  `Papers.arxiv_2407_15743.interferenceNoiseCov_posDef`,
  `Papers.arxiv_2407_15743.signalPlusInterfCov`,
  `Papers.arxiv_2407_15743.signalPlusInterfCov_posDef`
- `Papers.arxiv_2407_15743.macRateBound`, `Papers.arxiv_2407_15743.macRateDiff`,
  `Papers.arxiv_2407_15743.macRateBound_eq_macRateDiff`,
  `Papers.arxiv_2407_15743.macSymmetricRate_epigraph_equiv`
- `Papers.arxiv_2407_15743.scaNegLogDetSurrogate`,
  `Papers.arxiv_2407_15743.scaNegLogDetSurrogate_le_neg_log_det`,
  `Papers.arxiv_2407_15743.scaNegLogDetSurrogate_lt_neg_log_det`,
  `Papers.arxiv_2407_15743.scaNegLogDetSurrogate_self`
- `Papers.arxiv_2407_15743.scaRateSurrogate`,
  `Papers.arxiv_2407_15743.scaRateSurrogate_le_macRate`,
  `Papers.arxiv_2407_15743.scaRateSurrogate_self`,
  `Papers.arxiv_2407_15743.concaveOn_scaRateSurrogate`,
  `Papers.arxiv_2407_15743.IsMacFeasible`,
  `Papers.arxiv_2407_15743.IsScaSubproblemFeasible`,
  `Papers.arxiv_2407_15743.convex_scaSubproblemFeasible`,
  `Papers.arxiv_2407_15743.scaStep_feasible_of_prev`,
  `Papers.arxiv_2407_15743.macFeasible_of_scaStep`
- `Papers.arxiv_2407_15743.logDet_sca_witness`
-/

public section

namespace Papers.arxiv_2407_15743

open scoped ComplexOrder Matrix

/-! ### 1. Multicast Codeword Index Sets -/

section MulticastGroups

open Finset

/-- Superset `S^K` of all `(t + 1)`-element multicast user subsets `T ⊆ U`. -/
def multicastGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ) : Finset (Finset (Fin K)) :=
  U.powersetCard (t + 1)

/-- Definitional unfolding of `multicastGroups`. -/
lemma multicastGroups_def {K : ℕ} (U : Finset (Fin K)) (t : ℕ) :
    multicastGroups U t = U.powersetCard (t + 1) := by rfl

/-- Membership characterization for `multicastGroups`. -/
@[grind =]
lemma mem_multicastGroups_iff {K : ℕ} {U : Finset (Fin K)} {t : ℕ} {T : Finset (Fin K)} :
    T ∈ multicastGroups U t ↔ T ⊆ U ∧ #T = t + 1 :=
  Finset.mem_powersetCard

/-- Subset `S_k^K` of multicast groups in `multicastGroups U t` containing user `k`. -/
def intendedGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  (multicastGroups U t).filter (k ∈ ·)

/-- Definitional unfolding of `intendedGroups`. -/
lemma intendedGroups_def {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    intendedGroups U t k = (multicastGroups U t).filter (k ∈ ·) := by rfl

/-- Membership characterization for `intendedGroups`. -/
@[grind =]
lemma mem_intendedGroups_iff {K : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    {T : Finset (Fin K)} :
    T ∈ intendedGroups U t k ↔ T ⊆ U ∧ #T = t + 1 ∧ k ∈ T := by
  simp [intendedGroups, mem_multicastGroups_iff, and_assoc]

/-- Subset `\bar{S}_k^K` of multicast groups in `multicastGroups U t` not containing `k`. -/
def interferenceGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  multicastGroups U t \ intendedGroups U t k

/-- Definitional unfolding of `interferenceGroups`. -/
lemma interferenceGroups_def {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    interferenceGroups U t k = multicastGroups U t \ intendedGroups U t k := by rfl

/-- Membership characterization for `interferenceGroups`. -/
@[grind =]
lemma mem_interferenceGroups_iff {K : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    {T : Finset (Fin K)} :
    T ∈ interferenceGroups U t k ↔ T ⊆ U ∧ #T = t + 1 ∧ k ∉ T := by
  simp only [interferenceGroups, Finset.mem_sdiff, mem_multicastGroups_iff,
    mem_intendedGroups_iff]
  tauto

/-- Every intended multicast group for user `k` belongs to `multicastGroups U t`. -/
lemma intendedGroups_subset_multicastGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    intendedGroups U t k ⊆ multicastGroups U t :=
  Finset.filter_subset _ _

/-- Every interfering multicast group for user `k` belongs to `multicastGroups U t`. -/
lemma interferenceGroups_subset_multicastGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (k : Fin K) :
    interferenceGroups U t k ⊆ multicastGroups U t :=
  Finset.sdiff_subset

/-- Intended and interfering multicast groups partition `multicastGroups U t`. -/
theorem intendedGroups_union_interferenceGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (k : Fin K) :
    intendedGroups U t k ∪ interferenceGroups U t k = multicastGroups U t := by
  rw [interferenceGroups_def]
  exact Finset.union_sdiff_of_subset (intendedGroups_subset_multicastGroups U t k)

/-- Intended and interfering multicast groups for user `k` are disjoint. -/
theorem disjoint_intendedGroups_interferenceGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (k : Fin K) :
    Disjoint (intendedGroups U t k) (interferenceGroups U t k) := by
  rw [interferenceGroups_def]
  exact Finset.disjoint_sdiff

/-- Total number of multicast groups in `multicastGroups U t` equals `Nat.choose (#U) (t + 1)`. -/
theorem card_multicastGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ) :
    #(multicastGroups U t) = Nat.choose (#U) (t + 1) := by
  rw [multicastGroups_def, Finset.card_powersetCard]

/-- Bijective characterization of `intendedGroups U t k` via inserting `k` into `t`-subsets of
`U.erase k`. -/
theorem intendedGroups_eq_image_insert {K : ℕ} {U : Finset (Fin K)} {k : Fin K} (hk : k ∈ U)
    (t : ℕ) :
    intendedGroups U t k = ((U.erase k).powersetCard t).image (insert k) := by
  ext T
  simp only [mem_intendedGroups_iff, Finset.mem_image, Finset.mem_powersetCard,
    Finset.subset_erase]
  constructor
  · rintro ⟨hTU, hcard, hkT⟩
    refine ⟨T.erase k, ⟨⟨Finset.erase_subset_erase k hTU |>.trans (Finset.erase_subset k U),
      Finset.notMem_erase k T⟩, ?_⟩, Finset.insert_erase hkT⟩
    rw [Finset.card_erase_of_mem hkT, hcard, Nat.add_sub_cancel]
  · rintro ⟨Q, ⟨⟨hQU, hkQ⟩, hcard⟩, rfl⟩
    exact ⟨Finset.insert_subset_iff.mpr ⟨hk, hQU⟩,
      by rw [Finset.card_insert_of_notMem hkQ, hcard], Finset.mem_insert_self k Q⟩

/-- For `k ∈ U`, user `k` participates in `Nat.choose (#U - 1) t` intended multicast groups. -/
theorem card_intendedGroups {K : ℕ} {U : Finset (Fin K)} {k : Fin K} (hk : k ∈ U) (t : ℕ) :
    #(intendedGroups U t k) = Nat.choose (#U - 1) t := by
  rw [intendedGroups_eq_image_insert hk t, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem hk]
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    have hk₁ : k ∉ Q₁ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hQ₁).1).2
    have hk₂ : k ∉ Q₂ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hQ₂).1).2
    have h1 := congrArg (fun S : Finset (Fin K) ↦ S.erase k) heq
    simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using h1

/-- Characterization of `interferenceGroups U t k` as `(U.erase k).powersetCard (t + 1)`. -/
theorem interferenceGroups_eq_powersetCard {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    interferenceGroups U t k = (U.erase k).powersetCard (t + 1) := by
  ext T
  simp only [mem_interferenceGroups_iff, Finset.mem_powersetCard, Finset.subset_erase]
  tauto

/-- For `k ∈ U`, user `k` experiences interference from `Nat.choose (#U - 1) (t + 1)`
multicast groups. -/
theorem card_interferenceGroups {K : ℕ} {U : Finset (Fin K)} {k : Fin K} (hk : k ∈ U)
    (t : ℕ) :
    #(interferenceGroups U t k) = Nat.choose (#U - 1) (t + 1) := by
  rw [interferenceGroups_eq_powersetCard U t k, Finset.card_powersetCard,
    Finset.card_erase_of_mem hk]

/-- When `k ∈ U` and `t + 1 ≤ #U`, `intendedGroups U t k` is nonempty. -/
theorem intendedGroups_nonempty {K : ℕ} {U : Finset (Fin K)} {k : Fin K} {t : ℕ} (hk : k ∈ U)
    (hcard : t + 1 ≤ #U) :
    (intendedGroups U t k).Nonempty := by
  rw [← Finset.card_pos, card_intendedGroups hk t]
  exact Nat.choose_pos (Nat.le_sub_one_of_lt hcard)

/-- Multicast MAC baseband signal decomposition at user `k`: splitting the transmitted multicast
superposition `\sum_{T \in \mathrm{multicastGroups}\ U\ t} x_T` into intended and interfering
groups gives `H_k (\sum_{T \in \mathrm{intended}} x_T) + H_k (\sum_{T \in \mathrm{interf}} x_T)
+ z_k`. -/
theorem rxSignal_mac_decomp {K G L : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K) (x : Finset (Fin K) → Fin L → ℂ)
    (z : Fin K → Fin G → ℂ) :
    rxSignal (H k) (∑ T ∈ multicastGroups U t, x T) (z k) =
      (∑ T ∈ intendedGroups U t k, H k *ᵥ x T) +
        (∑ T ∈ interferenceGroups U t k, H k *ᵥ x T) + z k := by
  rw [rxSignal_def, ← intendedGroups_union_interferenceGroups U t k,
    Finset.sum_union (disjoint_intendedGroups_interferenceGroups U t k),
    Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]

end MulticastGroups

/-! ### 2. Transmit Covariance Cone, Interference-Plus-Noise Covariance, and MAC Rate Bounds -/

section CovarianceAndMACRates

open Finset

/-- Convex cone of complex `L × L` positive-semidefinite transmit covariance assignments
indexed by multicast groups `T ∈ groups`. -/
def psdCovCone {K : ℕ} (L : ℕ) (groups : Finset (Finset (Fin K))) :
    Set (Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :=
  {Kx | ∀ T ∈ groups, (Kx T).PosSemidef}

/-- Definitional unfolding of `psdCovCone`. -/
lemma psdCovCone_def {K : ℕ} (L : ℕ) (groups : Finset (Finset (Fin K))) :
    psdCovCone L groups = {Kx | ∀ T ∈ groups, (Kx T).PosSemidef} := by rfl

/-- Membership characterization for `psdCovCone`. -/
@[grind =]
lemma mem_psdCovCone_iff {K L : ℕ} {groups : Finset (Finset (Fin K))}
    {Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ} :
    Kx ∈ psdCovCone L groups ↔ ∀ T ∈ groups, (Kx T).PosSemidef := by rfl

/-- The positive-semidefinite covariance assignment cone `psdCovCone L groups` is convex
over `ℝ`. -/
theorem convex_psdCovCone {K : ℕ} (L : ℕ) (groups : Finset (Finset (Fin K))) :
    Convex ℝ (psdCovCone L groups) := by
  rw [convex_iff_forall_pos]
  intro Kx hKx Ky hKy a b ha hb _ T hT
  exact (hKx T hT).smul ha.le |>.add ((hKy T hT).smul hb.le)

/-- Summing a positive-semidefinite covariance assignment over any subcollection `S ⊆ groups`
yields a positive-semidefinite matrix. -/
lemma sum_posSemidef_of_mem_psdCovCone {K L : ℕ} {groups S : Finset (Finset (Fin K))}
    {Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L groups) (hS : S ⊆ groups) :
    (∑ T ∈ S, Kx T).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact Matrix.PosSemidef.zero
  | @insert T S' hT ih =>
      rw [Finset.sum_insert hT]
      have hSub : insert T S' ⊆ groups := hS
      exact (hKx T (hSub (Finset.mem_insert_self T S'))).add
        (ih (Finset.Subset.trans (Finset.subset_insert T S') hSub))

/-- Total transmit covariance power `∑ T ∈ groups, Re(Tr(K_{x_T}))`. -/
noncomputable def totalCovPower {K L : ℕ} (groups : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  ∑ T ∈ groups, RCLike.re (Kx T).trace

/-- Definitional unfolding of `totalCovPower`. -/
lemma totalCovPower_def {K L : ℕ} (groups : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    totalCovPower groups Kx = ∑ T ∈ groups, RCLike.re (Kx T).trace := by rfl

/-- On `psdCovCone L groups`, `totalCovPower groups Kx` is nonnegative. -/
theorem totalCovPower_nonneg {K L : ℕ} {groups : Finset (Finset (Fin K))}
    {Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L groups) :
    0 ≤ totalCovPower groups Kx := by
  rw [totalCovPower_def]
  refine Finset.sum_nonneg fun T hT ↦ ?_
  exact (RCLike.nonneg_iff.mp (hKx T hT).trace_nonneg).1

/-- Linearity of `totalCovPower` under convex combinations `a • Kx + b • Ky`. -/
lemma totalCovPower_smul_add {K L : ℕ} (groups : Finset (Finset (Fin K)))
    (a b : ℝ) (Kx Ky : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    totalCovPower groups (a • Kx + b • Ky) =
      a * totalCovPower groups Kx + b * totalCovPower groups Ky := by
  simp only [totalCovPower_def, Pi.add_apply, Pi.smul_apply, Matrix.trace_add,
    Matrix.trace_smul, map_add, RCLike.smul_re, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Interference-plus-noise covariance matrix
`Q_k = N₀ I + H_k (∑ T ∈ interferenceGroups U t k, K_{x_T}) H_k^H` at user `k`. -/
noncomputable def interferenceNoiseCov {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (N₀ : ℂ) • 1 + H k * (∑ T ∈ interferenceGroups U t k, Kx T) * (H k)ᴴ

/-- Definitional unfolding of `interferenceNoiseCov`. -/
lemma interferenceNoiseCov_def {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    interferenceNoiseCov H N₀ U t k Kx =
      (N₀ : ℂ) • 1 + H k * (∑ T ∈ interferenceGroups U t k, Kx T) * (H k)ᴴ := by rfl

/-- For `0 < N₀` and `Kx ∈ psdCovCone L (multicastGroups U t)`, the interference-plus-noise
covariance `interferenceNoiseCov H N₀ U t k Kx` is positive definite. -/
theorem interferenceNoiseCov_posDef {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L (multicastGroups U t)) :
    (interferenceNoiseCov H N₀ U t k Kx).PosDef := by
  rw [interferenceNoiseCov_def]
  have hsum : (∑ T ∈ interferenceGroups U t k, Kx T).PosSemidef :=
    sum_posSemidef_of_mem_psdCovCone hKx (interferenceGroups_subset_multicastGroups U t k)
  exact Matrix.posDef_smul_one_add_posSemidef hN₀ (hsum.mul_mul_conjTranspose_same (H k))

/-- Signal-plus-interference-plus-noise covariance matrix
`Q_k + H_k (∑ T ∈ B, K_{x_T}) H_k^H` at user `k` for a subset `B` of intended groups. -/
noncomputable def signalPlusInterfCov {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  interferenceNoiseCov H N₀ U t k Kx + H k * (∑ T ∈ B, Kx T) * (H k)ᴴ

/-- Definitional unfolding of `signalPlusInterfCov`. -/
lemma signalPlusInterfCov_def {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    signalPlusInterfCov H N₀ U t k B Kx =
      interferenceNoiseCov H N₀ U t k Kx + H k * (∑ T ∈ B, Kx T) * (H k)ᴴ := by rfl

/-- Expanded form of `signalPlusInterfCov` grouping intended and interfering covariances. -/
theorem signalPlusInterfCov_eq_expanded {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    signalPlusInterfCov H N₀ U t k B Kx =
      (N₀ : ℂ) • 1 +
        H k * (∑ T ∈ B, Kx T + ∑ T ∈ interferenceGroups U t k, Kx T) * (H k)ᴴ := by
  rw [signalPlusInterfCov_def, interferenceNoiseCov_def]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- For `0 < N₀`, `B ⊆ intendedGroups U t k`, and `Kx ∈ psdCovCone L (multicastGroups U t)`,
`signalPlusInterfCov H N₀ U t k B Kx` is positive definite. -/
theorem signalPlusInterfCov_posDef {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {B : Finset (Finset (Fin K))} (hB : B ⊆ intendedGroups U t k)
    {Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L (multicastGroups U t)) :
    (signalPlusInterfCov H N₀ U t k B Kx).PosDef := by
  rw [signalPlusInterfCov_def]
  have hQ : (interferenceNoiseCov H N₀ U t k Kx).PosDef :=
    interferenceNoiseCov_posDef H hN₀ U t k hKx
  have hBsub : B ⊆ multicastGroups U t :=
    hB.trans (intendedGroups_subset_multicastGroups U t k)
  have hS : (H k * (∑ T ∈ B, Kx T) * (H k)ᴴ).PosSemidef :=
    (sum_posSemidef_of_mem_psdCovCone hKx hBsub).mul_mul_conjTranspose_same (H k)
  exact hQ.add_posSemidef hS

/-- MAC sum-rate log-determinant bound
`log |I + H_k (∑ T ∈ B, K_{x_T}) H_k^H Q_k⁻¹|` for subset `B` of intended multicast groups. -/
noncomputable def macRateBound {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  Real.log (RCLike.re
    ((1 + H k * (∑ T ∈ B, Kx T) * (H k)ᴴ * (interferenceNoiseCov H N₀ U t k Kx)⁻¹).det))

/-- Definitional unfolding of `macRateBound`. -/
lemma macRateBound_def {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    macRateBound H N₀ U t k B Kx =
      Real.log (RCLike.re
        ((1 + H k * (∑ T ∈ B, Kx T) * (H k)ᴴ *
          (interferenceNoiseCov H N₀ U t k Kx)⁻¹).det)) := by rfl

/-- Difference-of-convex-functions rewriting
`log |Q_k + H_k (∑ T ∈ B, K_{x_T}) H_k^H| - log |Q_k|` of the MAC sum-rate bound. -/
noncomputable def macRateDiff {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  Real.log (RCLike.re (signalPlusInterfCov H N₀ U t k B Kx).det) -
    Real.log (RCLike.re (interferenceNoiseCov H N₀ U t k Kx).det)

/-- Definitional unfolding of `macRateDiff`. -/
lemma macRateDiff_def {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    macRateDiff H N₀ U t k B Kx =
      Real.log (RCLike.re (signalPlusInterfCov H N₀ U t k B Kx).det) -
        Real.log (RCLike.re (interferenceNoiseCov H N₀ U t k Kx).det) := by rfl

/-- Exact identity `macRateBound = macRateDiff` for positive-definite `interferenceNoiseCov`
and `signalPlusInterfCov`. -/
theorem macRateBound_eq_macRateDiff {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {B : Finset (Finset (Fin K))} (hB : B ⊆ intendedGroups U t k)
    {Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L (multicastGroups U t)) :
    macRateBound H N₀ U t k B Kx = macRateDiff H N₀ U t k B Kx := by
  set Q := interferenceNoiseCov H N₀ U t k Kx
  set S := H k * (∑ T ∈ B, Kx T) * (H k)ᴴ
  set M := signalPlusInterfCov H N₀ U t k B Kx
  have hQ : Q.PosDef := interferenceNoiseCov_posDef H hN₀ U t k hKx
  have hM : M.PosDef := signalPlusInterfCov_posDef H hN₀ U t k hB hKx
  have hQ_unit : IsUnit Q.det :=
    isUnit_iff_ne_zero.mpr (fun h ↦ hQ.re_det_pos_rclike.ne' (by simp [h]))
  have hM_eq : M = (1 + S * Q⁻¹) * Q := by
    calc M = Q + S := rfl
      _ = 1 * Q + S * (Q⁻¹ * Q) := by
          rw [Matrix.one_mul, Matrix.nonsing_inv_mul Q hQ_unit, Matrix.mul_one]
      _ = (1 + S * Q⁻¹) * Q := by
          rw [Matrix.add_mul, Matrix.mul_assoc S Q⁻¹ Q]
  have hdet_mul : M.det = (1 + S * Q⁻¹).det * Q.det := by
    rw [hM_eq, Matrix.det_mul]
  have hQ_re_pos : 0 < RCLike.re Q.det := hQ.re_det_pos_rclike
  have hM_re_pos : 0 < RCLike.re M.det := hM.re_det_pos_rclike
  have hratio : RCLike.re (1 + S * Q⁻¹).det = RCLike.re M.det / RCLike.re Q.det := by
    have h1 : (1 + S * Q⁻¹).det * Q.det = M.det := hdet_mul.symm
    rw [hM.isHermitian.det_eq_ofReal_re, hQ.isHermitian.det_eq_ofReal_re] at h1
    have hQ_C_ne : ((RCLike.re Q.det : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hQ_re_pos.ne'
    have h2 : (1 + S * Q⁻¹).det = ((RCLike.re M.det / RCLike.re Q.det : ℝ) : ℂ) := by
      rw [eq_div_of_mul_eq hQ_C_ne h1, Complex.ofReal_div]
      rfl
    simpa using congrArg RCLike.re h2
  rw [macRateBound_def, macRateDiff_def]
  change Real.log (RCLike.re (1 + S * Q⁻¹).det) =
    Real.log (RCLike.re M.det) - Real.log (RCLike.re Q.det)
  rw [hratio, Real.log_div hM_re_pos.ne' hQ_re_pos.ne']

/-- Exact epigraph equivalence between MAC codeword rate tuple feasibility and the single scalar
symmetric rate `R` bounded by every normalized MAC sum-rate `macRateBound / |B|`. -/
theorem macSymmetricRate_epigraph_equiv {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ)
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) (R : ℝ) :
    (∃ r : Finset (Fin K) → ℝ,
      (∀ k ∈ U, ∀ B ⊆ intendedGroups U t k, B.Nonempty →
        R ≤ (∑ T ∈ B, r T) / (#B : ℝ)) ∧
      (∀ k ∈ U, ∀ B ⊆ intendedGroups U t k, B.Nonempty →
        ∑ T ∈ B, r T ≤ macRateBound H N₀ U t k B Kx)) ↔
      (∀ k ∈ U, ∀ B ⊆ intendedGroups U t k, B.Nonempty →
        R ≤ macRateBound H N₀ U t k B Kx / (#B : ℝ)) := by
  constructor
  · rintro ⟨r, hr_low, hr_mac⟩ k hk B hBU hB
    exact (hr_low k hk B hBU hB).trans
      (div_le_div_of_nonneg_right (hr_mac k hk B hBU hB) (Nat.cast_nonneg _))
  · intro hR
    refine ⟨fun _ ↦ R, ?_, ?_⟩
    · intro k hk B hBU hB
      have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
      simp only [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ R hB_pos.ne', le_refl]
    · intro k hk B hBU hB
      have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm]
      exact (le_div_iff₀ hB_pos).mp (hR k hk B hBU hB)

end CovarianceAndMACRates

/-! ### 3. DC First-Order Taylor Lower Bound and SCA Convex Subproblem -/

section SCASurrogate

open Finset

/-- First-order Taylor concave lower-bound surrogate
`Re(Tr(\bar{Q}_k^{-1} H_k (∑ T ∈ interferenceGroups U t k, \bar{K}_{x_T} - K_{x_T}) H_k^H))`
`- log |\bar{Q}_k|` for `-log |Q_k|`. -/
noncomputable def scaNegLogDetSurrogate {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  RCLike.re (((interferenceNoiseCov H N₀ U t k Kbar)⁻¹ *
    (H k * (∑ T ∈ interferenceGroups U t k, (Kbar T - Kx T)) * (H k)ᴴ)).trace) -
    Real.log (RCLike.re (interferenceNoiseCov H N₀ U t k Kbar).det)

/-- Definitional unfolding of `scaNegLogDetSurrogate`. -/
lemma scaNegLogDetSurrogate_def {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    scaNegLogDetSurrogate H N₀ U t k Kx Kbar =
      RCLike.re (((interferenceNoiseCov H N₀ U t k Kbar)⁻¹ *
        (H k * (∑ T ∈ interferenceGroups U t k, (Kbar T - Kx T)) * (H k)ᴴ)).trace) -
        Real.log (RCLike.re (interferenceNoiseCov H N₀ U t k Kbar).det) := by rfl

private lemma interferenceNoiseCov_sub_eq {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    interferenceNoiseCov H N₀ U t k Kx - interferenceNoiseCov H N₀ U t k Kbar =
      -(H k * (∑ T ∈ interferenceGroups U t k, (Kbar T - Kx T)) * (H k)ᴴ) := by
  rw [interferenceNoiseCov_def, interferenceNoiseCov_def]
  have hsum :
      (∑ T ∈ interferenceGroups U t k, Kx T) -
        (∑ T ∈ interferenceGroups U t k, Kbar T) =
        -(∑ T ∈ interferenceGroups U t k, (Kbar T - Kx T)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    abel
  calc ((N₀ : ℂ) • 1 + H k * (∑ T ∈ interferenceGroups U t k, Kx T) * (H k)ᴴ) -
        ((N₀ : ℂ) • 1 + H k * (∑ T ∈ interferenceGroups U t k, Kbar T) * (H k)ᴴ)
      = H k * ((∑ T ∈ interferenceGroups U t k, Kx T) -
          (∑ T ∈ interferenceGroups U t k, Kbar T)) * (H k)ᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
          abel
    _ = -(H k * (∑ T ∈ interferenceGroups U t k, (Kbar T - Kx T)) * (H k)ᴴ) := by
          rw [hsum, Matrix.mul_neg, Matrix.neg_mul]

private lemma scaNegLogDetSurrogate_tangent_identity {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    RCLike.re (((interferenceNoiseCov H N₀ U t k Kbar)⁻¹ *
      (interferenceNoiseCov H N₀ U t k Kx -
        interferenceNoiseCov H N₀ U t k Kbar)).trace) =
      -RCLike.re (((interferenceNoiseCov H N₀ U t k Kbar)⁻¹ *
        (H k * (∑ T ∈ interferenceGroups U t k, (Kbar T - Kx T)) * (H k)ᴴ)).trace) := by
  rw [interferenceNoiseCov_sub_eq, Matrix.mul_neg, Matrix.trace_neg, map_neg]

/-- Global first-order Taylor lower bound:
`scaNegLogDetSurrogate H N₀ U t k Kx Kbar ≤ -log |Q_k(Kx)|`. -/
theorem scaNegLogDetSurrogate_le_neg_log_det {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L (multicastGroups U t))
    (hKbar : Kbar ∈ psdCovCone L (multicastGroups U t)) :
    scaNegLogDetSurrogate H N₀ U t k Kx Kbar ≤
      -Real.log (RCLike.re (interferenceNoiseCov H N₀ U t k Kx).det) := by
  have hQ : (interferenceNoiseCov H N₀ U t k Kx).PosDef :=
    interferenceNoiseCov_posDef H hN₀ U t k hKx
  have hQbar : (interferenceNoiseCov H N₀ U t k Kbar).PosDef :=
    interferenceNoiseCov_posDef H hN₀ U t k hKbar
  have htan := hQbar.log_re_det_le_add_re_trace_mul_sub hQ
  rw [scaNegLogDetSurrogate_tangent_identity] at htan
  rw [scaNegLogDetSurrogate_def]
  linarith

/-- Strict first-order Taylor lower bound when `interferenceNoiseCov H N₀ U t k Kx` differs from
`interferenceNoiseCov H N₀ U t k Kbar`. -/
theorem scaNegLogDetSurrogate_lt_neg_log_det {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L (multicastGroups U t))
    (hKbar : Kbar ∈ psdCovCone L (multicastGroups U t))
    (hne : interferenceNoiseCov H N₀ U t k Kx ≠ interferenceNoiseCov H N₀ U t k Kbar) :
    scaNegLogDetSurrogate H N₀ U t k Kx Kbar <
      -Real.log (RCLike.re (interferenceNoiseCov H N₀ U t k Kx).det) := by
  have hQ : (interferenceNoiseCov H N₀ U t k Kx).PosDef :=
    interferenceNoiseCov_posDef H hN₀ U t k hKx
  have hQbar : (interferenceNoiseCov H N₀ U t k Kbar).PosDef :=
    interferenceNoiseCov_posDef H hN₀ U t k hKbar
  have htan := hQbar.log_re_det_lt_add_re_trace_mul_sub hQ hne.symm
  rw [scaNegLogDetSurrogate_tangent_identity] at htan
  rw [scaNegLogDetSurrogate_def]
  linarith

/-- Tightness of `scaNegLogDetSurrogate` at the base point `Kx = Kbar`. -/
@[simp]
theorem scaNegLogDetSurrogate_self {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    scaNegLogDetSurrogate H N₀ U t k Kbar Kbar =
      -Real.log (RCLike.re (interferenceNoiseCov H N₀ U t k Kbar).det) := by
  simp [scaNegLogDetSurrogate_def]

/-- Concave SCA rate surrogate
`(log |Q_k + H_k (∑ T ∈ B, K_{x_T}) H_k^H| + scaNegLogDetSurrogate) / |B|` for subset `B`. -/
noncomputable def scaRateSurrogate {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  (Real.log (RCLike.re (signalPlusInterfCov H N₀ U t k B Kx).det) +
    scaNegLogDetSurrogate H N₀ U t k Kx Kbar) / (#B : ℝ)

/-- Definitional unfolding of `scaRateSurrogate`. -/
lemma scaRateSurrogate_def {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K)))
    (Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    scaRateSurrogate H N₀ U t k B Kx Kbar =
      (Real.log (RCLike.re (signalPlusInterfCov H N₀ U t k B Kx).det) +
        scaNegLogDetSurrogate H N₀ U t k Kx Kbar) / (#B : ℝ) := by rfl

/-- Global inner-approximation soundness: for any `Kx, Kbar ∈ psdCovCone L (multicastGroups U t)`,
`scaRateSurrogate` minorizes the exact normalized MAC rate bound `macRateBound / |B|`. -/
theorem scaRateSurrogate_le_macRate {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {B : Finset (Finset (Fin K))} (hB : B ⊆ intendedGroups U t k)
    {Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L (multicastGroups U t))
    (hKbar : Kbar ∈ psdCovCone L (multicastGroups U t)) :
    scaRateSurrogate H N₀ U t k B Kx Kbar ≤ macRateBound H N₀ U t k B Kx / (#B : ℝ) := by
  rw [macRateBound_eq_macRateDiff H hN₀ U t k hB hKx, macRateDiff_def, scaRateSurrogate_def]
  have hsurr := scaNegLogDetSurrogate_le_neg_log_det H hN₀ U t k hKx hKbar
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Strict inner-approximation inequality for `scaRateSurrogate` when `B.Nonempty` and
`interferenceNoiseCov H N₀ U t k Kx ≠ interferenceNoiseCov H N₀ U t k Kbar`. -/
theorem scaRateSurrogate_lt_macRate {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {B : Finset (Finset (Fin K))} (hB : B ⊆ intendedGroups U t k) (hB_ne : B.Nonempty)
    {Kx Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKx : Kx ∈ psdCovCone L (multicastGroups U t))
    (hKbar : Kbar ∈ psdCovCone L (multicastGroups U t))
    (hne : interferenceNoiseCov H N₀ U t k Kx ≠ interferenceNoiseCov H N₀ U t k Kbar) :
    scaRateSurrogate H N₀ U t k B Kx Kbar < macRateBound H N₀ U t k B Kx / (#B : ℝ) := by
  rw [macRateBound_eq_macRateDiff H hN₀ U t k hB hKx, macRateDiff_def, scaRateSurrogate_def]
  have hsurr := scaNegLogDetSurrogate_lt_neg_log_det H hN₀ U t k hKx hKbar hne
  exact div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hB_ne.card_pos)

/-- Base-point equality: at `Kx = Kbar`, `scaRateSurrogate` matches `macRateBound / |B|`
identically. -/
theorem scaRateSurrogate_self {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {B : Finset (Finset (Fin K))} (hB : B ⊆ intendedGroups U t k)
    {Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKbar : Kbar ∈ psdCovCone L (multicastGroups U t)) :
    scaRateSurrogate H N₀ U t k B Kbar Kbar = macRateBound H N₀ U t k B Kbar / (#B : ℝ) := by
  rw [macRateBound_eq_macRateDiff H hN₀ U t k hB hKbar, macRateDiff_def, scaRateSurrogate_def,
    scaNegLogDetSurrogate_self]
  rfl

private lemma signalPlusInterfCov_smul_add {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (B : Finset (Finset (Fin K))) {a b : ℝ} (hab : a + b = 1)
    (Kx Ky : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    signalPlusInterfCov H N₀ U t k B (a • Kx + b • Ky) =
      a • signalPlusInterfCov H N₀ U t k B Kx +
        b • signalPlusInterfCov H N₀ U t k B Ky := by
  rw [signalPlusInterfCov_eq_expanded, signalPlusInterfCov_eq_expanded,
    signalPlusInterfCov_eq_expanded]
  have hnoise :
      a • ((N₀ : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ)) +
        b • ((N₀ : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ)) =
        (N₀ : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ) := by
    rw [← add_smul, hab, one_smul]
  have hsumB :
      (∑ T ∈ B, (a • Kx + b • Ky) T) =
        a • (∑ T ∈ B, Kx T) + b • (∑ T ∈ B, Ky T) := by
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hsumI :
      (∑ T ∈ interferenceGroups U t k, (a • Kx + b • Ky) T) =
        a • (∑ T ∈ interferenceGroups U t k, Kx T) +
          b • (∑ T ∈ interferenceGroups U t k, Ky T) := by
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hsumB, hsumI]
  conv_lhs => rw [← hnoise]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
  abel

private lemma scaNegLogDetSurrogate_smul_add {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K) {a b : ℝ} (hab : a + b = 1)
    (Kx Ky Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    scaNegLogDetSurrogate H N₀ U t k (a • Kx + b • Ky) Kbar =
      a * scaNegLogDetSurrogate H N₀ U t k Kx Kbar +
        b * scaNegLogDetSurrogate H N₀ U t k Ky Kbar := by
  rw [scaNegLogDetSurrogate_def, scaNegLogDetSurrogate_def, scaNegLogDetSurrogate_def]
  have hdiff :
      (∑ T ∈ interferenceGroups U t k, (Kbar T - (a • Kx + b • Ky) T)) =
        a • (∑ T ∈ interferenceGroups U t k, (Kbar T - Kx T)) +
          b • (∑ T ∈ interferenceGroups U t k, (Kbar T - Ky T)) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply]
    calc Kbar T - (a • Kx T + b • Ky T)
        = (a + b) • Kbar T - (a • Kx T + b • Ky T) := by rw [hab, one_smul]
      _ = a • (Kbar T - Kx T) + b • (Kbar T - Ky T) := by module
  rw [hdiff]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re]
  set c := Real.log (RCLike.re (interferenceNoiseCov H N₀ U t k Kbar).det)
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

/-- Concavity of `Kx ↦ scaRateSurrogate H N₀ U t k B Kx Kbar` over `ℝ` on the convex
positive-semidefinite covariance cone `psdCovCone L (multicastGroups U t)`. -/
theorem concaveOn_scaRateSurrogate {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    {B : Finset (Finset (Fin K))} (hB : B ⊆ intendedGroups U t k)
    (Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    ConcaveOn ℝ (psdCovCone L (multicastGroups U t))
      (fun Kx ↦ scaRateSurrogate H N₀ U t k B Kx Kbar) := by
  refine ⟨convex_psdCovCone L (multicastGroups U t), ?_⟩
  intro Kx hKx Ky hKy a b ha hb hab
  have hPosX := signalPlusInterfCov_posDef H hN₀ U t k hB hKx
  have hPosY := signalPlusInterfCov_posDef H hN₀ U t k hB hKy
  have hlog := Matrix.log_re_det_convex_combination_ge hPosX hPosY ha hb hab
  rw [← signalPlusInterfCov_smul_add H N₀ U t k B hab Kx Ky] at hlog
  have hlin := scaNegLogDetSurrogate_smul_add H N₀ U t k hab Kx Ky Kbar
  simp only [scaRateSurrogate_def, smul_eq_mul]
  have hnum :
      a * ((Real.log (RCLike.re (signalPlusInterfCov H N₀ U t k B Kx).det) +
          scaNegLogDetSurrogate H N₀ U t k Kx Kbar) / (#B : ℝ)) +
        b * ((Real.log (RCLike.re (signalPlusInterfCov H N₀ U t k B Ky).det) +
          scaNegLogDetSurrogate H N₀ U t k Ky Kbar) / (#B : ℝ)) =
        ((a * Real.log (RCLike.re (signalPlusInterfCov H N₀ U t k B Kx).det) +
            b * Real.log (RCLike.re (signalPlusInterfCov H N₀ U t k B Ky).det)) +
          scaNegLogDetSurrogate H N₀ U t k (a • Kx + b • Ky) Kbar) / (#B : ℝ) := by
    rw [hlin]
    ring
  rw [hnum]
  exact div_le_div_of_nonneg_right (add_le_add_left hlog _) (Nat.cast_nonneg _)

/-- Feasible transmit covariance and symmetric rate pair `(Kx, R)` for the MAC rate
maximization problem at total power budget `P_T`. -/
def IsMacFeasible {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ P_T : ℝ)
    (U : Finset (Fin K)) (t : ℕ)
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) (R : ℝ) : Prop :=
  Kx ∈ psdCovCone L (multicastGroups U t) ∧
    totalCovPower (multicastGroups U t) Kx ≤ P_T ∧
    ∀ k ∈ U, ∀ B ⊆ intendedGroups U t k, B.Nonempty →
      R ≤ macRateBound H N₀ U t k B Kx / (#B : ℝ)

/-- Definitional unfolding of `IsMacFeasible`. -/
lemma isMacFeasible_def {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ P_T : ℝ)
    (U : Finset (Fin K)) (t : ℕ)
    (Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) (R : ℝ) :
    IsMacFeasible H N₀ P_T U t Kx R ↔
      Kx ∈ psdCovCone L (multicastGroups U t) ∧
        totalCovPower (multicastGroups U t) Kx ≤ P_T ∧
        ∀ k ∈ U, ∀ B ⊆ intendedGroups U t k, B.Nonempty →
          R ≤ macRateBound H N₀ U t k B Kx / (#B : ℝ) := by rfl

/-- Feasible transmit covariance and symmetric rate pair `(Kx, R)` for the convex SCA
subproblem linearized around base covariance assignment `Kbar`. -/
def IsScaSubproblemFeasible {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ P_T : ℝ)
    (U : Finset (Fin K)) (t : ℕ)
    (Kbar Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) (R : ℝ) : Prop :=
  Kx ∈ psdCovCone L (multicastGroups U t) ∧
    totalCovPower (multicastGroups U t) Kx ≤ P_T ∧
    ∀ k ∈ U, ∀ B ⊆ intendedGroups U t k, B.Nonempty →
      R ≤ scaRateSurrogate H N₀ U t k B Kx Kbar

/-- Definitional unfolding of `IsScaSubproblemFeasible`. -/
lemma isScaSubproblemFeasible_def {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ P_T : ℝ)
    (U : Finset (Fin K)) (t : ℕ)
    (Kbar Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) (R : ℝ) :
    IsScaSubproblemFeasible H N₀ P_T U t Kbar Kx R ↔
      Kx ∈ psdCovCone L (multicastGroups U t) ∧
        totalCovPower (multicastGroups U t) Kx ≤ P_T ∧
        ∀ k ∈ U, ∀ B ⊆ intendedGroups U t k, B.Nonempty →
          R ≤ scaRateSurrogate H N₀ U t k B Kx Kbar := by rfl

/-- Convexity over `ℝ` of the joint feasible set `{(Kx, R) | IsScaSubproblemFeasible ...}` of
the linearized SCA subproblem. -/
theorem convex_scaSubproblemFeasible {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀) (P_T : ℝ)
    (U : Finset (Fin K)) (t : ℕ)
    (Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) :
    Convex ℝ
      {p : (Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ) × ℝ |
        IsScaSubproblemFeasible H N₀ P_T U t Kbar p.1 p.2} := by
  rw [convex_iff_forall_pos]
  rintro ⟨Kx, Rx⟩ ⟨hKx, hPx, hRx⟩ ⟨Ky, Ry⟩ ⟨hKy, hPy, hRy⟩ a b ha hb hab
  refine ⟨convex_psdCovCone L (multicastGroups U t) hKx hKy ha.le hb.le hab, ?_, ?_⟩
  · change totalCovPower (multicastGroups U t) (a • Kx + b • Ky) ≤ P_T
    rw [totalCovPower_smul_add]
    calc a * totalCovPower (multicastGroups U t) Kx +
          b * totalCovPower (multicastGroups U t) Ky
        ≤ a * P_T + b * P_T := by gcongr
      _ = P_T := by rw [← add_mul, hab, one_mul]
  · intro k hk B hB hB_ne
    change a * Rx + b * Ry ≤ scaRateSurrogate H N₀ U t k B (a • Kx + b • Ky) Kbar
    have hconc := (concaveOn_scaRateSurrogate H hN₀ U t k hB Kbar).2 hKx hKy ha.le hb.le hab
    have hRxy : a * Rx + b * Ry ≤
        a * scaRateSurrogate H N₀ U t k B Kx Kbar +
          b * scaRateSurrogate H N₀ U t k B Ky Kbar := by
      gcongr
      · exact hRx k hk B hB hB_ne
      · exact hRy k hk B hB hB_ne
    exact hRxy.trans hconc

/-- Any MAC-feasible pair `(Kbar, Rbar)` is feasible for the convex SCA subproblem linearized at
`Kbar`, ensuring monotone symmetric-rate non-decrease across SCA updates. -/
theorem scaStep_feasible_of_prev {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀) (P_T : ℝ)
    (U : Finset (Fin K)) (t : ℕ)
    {Kbar : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ} {Rbar : ℝ}
    (hprev : IsMacFeasible H N₀ P_T U t Kbar Rbar) :
    IsScaSubproblemFeasible H N₀ P_T U t Kbar Kbar Rbar := by
  rcases hprev with ⟨hKbar, hPbar, hRbar⟩
  refine ⟨hKbar, hPbar, fun k hk B hB _ ↦ ?_⟩
  rw [scaRateSurrogate_self H hN₀ U t k hB hKbar]
  exact hRbar k hk B hB ‹_›

/-- Every feasible solution `(Kx, R)` of the convex SCA subproblem linearized at
`Kbar ∈ psdCovCone` is feasible for the original non-convex MAC problem with the same symmetric
rate `R`. -/
theorem macFeasible_of_scaStep {K G L : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀) (P_T : ℝ)
    (U : Finset (Fin K)) (t : ℕ)
    {Kbar Kx : Finset (Fin K) → Matrix (Fin L) (Fin L) ℂ}
    (hKbar : Kbar ∈ psdCovCone L (multicastGroups U t)) {R : ℝ}
    (hsca : IsScaSubproblemFeasible H N₀ P_T U t Kbar Kx R) :
    IsMacFeasible H N₀ P_T U t Kx R := by
  rcases hsca with ⟨hKx, hPx, hRx⟩
  refine ⟨hKx, hPx, fun k hk B hB hB_ne ↦ ?_⟩
  exact (hRx k hk B hB hB_ne).trans (scaRateSurrogate_le_macRate H hN₀ U t k hB hKx hKbar)

end SCASurrogate

/-! ### 4. Concrete Non-Degenerate Complex MIMO-CC Instantiation -/

section Witness

open Finset

/-- Concrete non-real complex MIMO-CC instantiation on `K = 3, L = 3, G = 2, t = 1, Ω = 3`,
`N₀ = 1`, `P_T = 3`: verifies distinct non-real positive-semidefinite covariance assignments
`Kx ≠ Kbar`, power budget `totalCovPower ≤ 3`, positive definiteness of `interferenceNoiseCov`
and `signalPlusInterfCov`, strict inner-approximation inequality
`scaRateSurrogate < macRateBound / |B|`, and base-point equality at `Kx = Kbar`. -/
theorem logDet_sca_witness :
    let net := CacheNetwork.threeUserExmpNetwork
    let U : Finset (Fin 3) := Finset.univ
    let H : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ :=
      fun k ↦ Matrix.of ![![1, 0, (k : ℂ)], ![0, 1, 0]]
    let v₁ : Fin 3 → ℂ := ![1, Complex.I, 0]
    let v₂ : Fin 3 → ℂ := ![0, 1, Complex.I]
    let M₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      (1 / 2 : ℝ) • Matrix.vecMulVec v₁ (star v₁)
    let M₂ : Matrix (Fin 3) (Fin 3) ℂ :=
      (1 / 2 : ℝ) • Matrix.vecMulVec v₂ (star v₂)
    let T₀ : Finset (Fin 3) := {1, 2}
    let B₀ : Finset (Finset (Fin 3)) := {{0, 1}}
    let Kbar : Finset (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ :=
      fun T ↦ if T = T₀ then M₁ else M₂
    let Kx : Finset (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ :=
      fun T ↦ if T = T₀ then M₂ else M₁
    net.K = 3 ∧ net.L = 3 ∧ net.G = 2 ∧ net.t = 1 ∧ #U = net.Ω ∧
      #(multicastGroups U 1) = 3 ∧
      #(intendedGroups U 1 0) = 2 ∧
      #(interferenceGroups U 1 0) = 1 ∧
      Kx ≠ Kbar ∧
      Kbar ∈ psdCovCone 3 (multicastGroups U 1) ∧
      Kx ∈ psdCovCone 3 (multicastGroups U 1) ∧
      totalCovPower (multicastGroups U 1) Kbar ≤ 3 ∧
      totalCovPower (multicastGroups U 1) Kx ≤ 3 ∧
      (interferenceNoiseCov H 1 U 1 0 Kbar).PosDef ∧
      (interferenceNoiseCov H 1 U 1 0 Kx).PosDef ∧
      (signalPlusInterfCov H 1 U 1 0 B₀ Kx).PosDef ∧
      (interferenceNoiseCov H 1 U 1 0 Kbar) 0 1 ∉ Set.range ((↑) : ℝ → ℂ) ∧
      scaNegLogDetSurrogate H 1 U 1 0 Kx Kbar <
        -Real.log (RCLike.re (interferenceNoiseCov H 1 U 1 0 Kx).det) ∧
      scaRateSurrogate H 1 U 1 0 B₀ Kx Kbar <
        macRateBound H 1 U 1 0 B₀ Kx / (#B₀ : ℝ) ∧
      scaRateSurrogate H 1 U 1 0 B₀ Kbar Kbar =
        macRateBound H 1 U 1 0 B₀ Kbar / (#B₀ : ℝ) := by
  dsimp only
  set U : Finset (Fin 3) := Finset.univ
  set H : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ :=
    fun k ↦ Matrix.of ![![1, 0, (k : ℂ)], ![0, 1, 0]]
  set v₁ : Fin 3 → ℂ := ![1, Complex.I, 0]
  set v₂ : Fin 3 → ℂ := ![0, 1, Complex.I]
  set M₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    (1 / 2 : ℝ) • Matrix.vecMulVec v₁ (star v₁)
  set M₂ : Matrix (Fin 3) (Fin 3) ℂ :=
    (1 / 2 : ℝ) • Matrix.vecMulVec v₂ (star v₂)
  set T₀ : Finset (Fin 3) := {1, 2}
  set B₀ : Finset (Finset (Fin 3)) := {{0, 1}}
  set Kbar : Finset (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ :=
    fun T ↦ if T = T₀ then M₁ else M₂
  set Kx : Finset (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ :=
    fun T ↦ if T = T₀ then M₂ else M₁
  have hM₁_psd : M₁.PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star v₁).smul (by norm_num)
  have hM₂_psd : M₂.PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star v₂).smul (by norm_num)
  have hKbar_cone : Kbar ∈ psdCovCone 3 (multicastGroups U 1) := by
    intro T _
    dsimp only [Kbar]
    split_ifs <;> assumption
  have hKx_cone : Kx ∈ psdCovCone 3 (multicastGroups U 1) := by
    intro T _
    dsimp only [Kx]
    split_ifs <;> assumption
  have hne_cov : Kx ≠ Kbar := by
    intro h
    have h00 := congrFun (congrFun (congrFun h T₀) 0) 0
    have hT₀ : Kx T₀ 0 0 = 0 := by
      simp only [Kx, ↓reduceIte, M₂, v₂, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Matrix.cons_val_zero, zero_mul, smul_zero]
    have hT₀' : Kbar T₀ 0 0 = (1 / 2 : ℂ) := by
      simp only [Kbar, ↓reduceIte, M₁, v₁, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.cons_val_zero, star_one, mul_one, Complex.real_smul]
      norm_num
    rw [hT₀, hT₀'] at h00
    norm_num at h00
  have hM₁_tr : RCLike.re M₁.trace = 1 := by
    simp only [M₁, Matrix.trace_smul, Matrix.trace_vecMulVec, RCLike.smul_re]
    have hdot : RCLike.re (star v₁ ⬝ᵥ v₁) = 2 := by
      simp [v₁, dotProduct, Fin.sum_univ_three]
      norm_num
    rw [dotProduct_comm, hdot]
    norm_num
  have hM₂_tr : RCLike.re M₂.trace = 1 := by
    simp only [M₂, Matrix.trace_smul, Matrix.trace_vecMulVec, RCLike.smul_re]
    have hdot : RCLike.re (star v₂ ⬝ᵥ v₂) = 2 := by
      simp [v₂, dotProduct, Fin.sum_univ_three]
      norm_num
    rw [dotProduct_comm, hdot]
    norm_num
  have hcard_mc : #(multicastGroups U 1) = 3 := by decide
  have hPbar : totalCovPower (multicastGroups U 1) Kbar ≤ 3 := by
    rw [totalCovPower_def]
    have hsum : ∑ T ∈ multicastGroups U 1, RCLike.re (Kbar T).trace = 3 := by
      have hconst :
          ∑ T ∈ multicastGroups U 1, RCLike.re (Kbar T).trace =
            ∑ _T ∈ multicastGroups U 1, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        dsimp only [Kbar]
        split_ifs <;> simp [hM₁_tr, hM₂_tr]
      rw [hconst, Finset.sum_const, hcard_mc]
      norm_num
    linarith
  have hPx : totalCovPower (multicastGroups U 1) Kx ≤ 3 := by
    rw [totalCovPower_def]
    have hsum : ∑ T ∈ multicastGroups U 1, RCLike.re (Kx T).trace = 3 := by
      have hconst :
          ∑ T ∈ multicastGroups U 1, RCLike.re (Kx T).trace =
            ∑ _T ∈ multicastGroups U 1, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        dsimp only [Kx]
        split_ifs <;> simp [hM₁_tr, hM₂_tr]
      rw [hconst, Finset.sum_const, hcard_mc]
      norm_num
    linarith
  have hN₀ : (0 : ℝ) < 1 := by norm_num
  have hQbar_pd : (interferenceNoiseCov H 1 U 1 0 Kbar).PosDef :=
    interferenceNoiseCov_posDef H hN₀ U 1 0 hKbar_cone
  have hQx_pd : (interferenceNoiseCov H 1 U 1 0 Kx).PosDef :=
    interferenceNoiseCov_posDef H hN₀ U 1 0 hKx_cone
  have hB₀_sub : B₀ ⊆ intendedGroups U 1 0 := by decide
  have hB₀_ne : B₀.Nonempty := ⟨{0, 1}, Finset.mem_singleton_self _⟩
  have hM_pd : (signalPlusInterfCov H 1 U 1 0 B₀ Kx).PosDef :=
    signalPlusInterfCov_posDef H hN₀ U 1 0 hB₀_sub hKx_cone
  have hInterf_eq : interferenceGroups U 1 0 = {T₀} := by decide
  have hQbar_01 : (interferenceNoiseCov H 1 U 1 0 Kbar) 0 1 = -Complex.I / 2 := by
    rw [interferenceNoiseCov_def, hInterf_eq, Finset.sum_singleton]
    have hKT₀ : Kbar T₀ = M₁ := by simp [Kbar]
    rw [hKT₀]
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, zero_add, Matrix.mul_apply,
      Matrix.conjTranspose_apply, H, M₁, v₁, Matrix.vecMulVec_apply, Pi.star_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.real_smul, RCLike.star_def, Complex.conj_I, map_one, map_zero]
    norm_num
    ring
  have hQbar_nonreal :
      (interferenceNoiseCov H 1 U 1 0 Kbar) 0 1 ∉ Set.range ((↑) : ℝ → ℂ) := by
    rw [hQbar_01]
    rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    simp at him
    norm_num at him
  have hQx_01 : (interferenceNoiseCov H 1 U 1 0 Kx) 0 1 = 0 := by
    rw [interferenceNoiseCov_def, hInterf_eq, Finset.sum_singleton]
    have hKT₀ : Kx T₀ = M₂ := by simp [Kx]
    rw [hKT₀]
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, zero_add, Matrix.mul_apply,
      Matrix.conjTranspose_apply, H, M₂, v₂, Matrix.vecMulVec_apply, Pi.star_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.real_smul]
    norm_num
  have hQ_ne :
      interferenceNoiseCov H 1 U 1 0 Kx ≠
        interferenceNoiseCov H 1 U 1 0 Kbar := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hQx_01, hQbar_01] at h01
    have him := congrArg Complex.im h01
    simp at him
    norm_num at him
  refine ⟨rfl, rfl, rfl, rfl, by decide, hcard_mc, by decide, by decide, hne_cov,
    hKbar_cone, hKx_cone, hPbar, hPx, hQbar_pd, hQx_pd, hM_pd, hQbar_nonreal, ?_, ?_, ?_⟩
  · exact scaNegLogDetSurrogate_lt_neg_log_det H hN₀ U 1 0 hKx_cone hKbar_cone hQ_ne
  · exact scaRateSurrogate_lt_macRate H hN₀ U 1 0 hB₀_sub hB₀_ne hKx_cone hKbar_cone hQ_ne
  · exact scaRateSurrogate_self H hN₀ U 1 0 hB₀_sub hKbar_cone

end Witness

end Papers.arxiv_2407_15743
