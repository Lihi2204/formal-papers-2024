module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Watanabe, "On perturbation around
   closed exclusion processes", arXiv:2406.02675 (v3), https://arxiv.org/abs/2406.02675v3, DOI:
   https://doi.org/10.21468/SciPostPhys.17.3.092. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2406_02675.Defs

/-!
# Degenerate Perturbation Theory for Closed Exclusion Processes with Adsorption and Desorption

Formalization of the sector direct-sum decomposition, probability conservation, degenerate
perturbation theory construction of the leading-order stationary state (Theorem 1), homogeneous
Langmuir kinetics specialization (Corollary 1), and the effective birth-death Markov chain on
particle-number sectors (Appendix A) from Masataka Watanabe, *On perturbation around closed
exclusion processes* (`arXiv:2406.02675v3`).

## Main declarations

- `Papers.arxiv_2406_02675.projSector_idem`,
  `Papers.arxiv_2406_02675.projSector_orthogonal`,
  `Papers.arxiv_2406_02675.card_finset_le`,
  `Papers.arxiv_2406_02675.sum_projSector_eq_self`,
  `Papers.arxiv_2406_02675.totalProb_eq_sum_stateInner_leftSectorVec`: idempotence and
  orthogonality of sector projections and the direct-sum decomposition
  $V = \bigoplus_{N=0}^L W_N$.
- `Papers.arxiv_2406_02675.totalProb_siteAdDesorpOp_eq_zero`,
  `Papers.arxiv_2406_02675.totalProb_adDesorpGenerator_eq_zero`,
  `Papers.arxiv_2406_02675.IsParticleConservingMarkov.totalProb_eq_zero`,
  `Papers.arxiv_2406_02675.IsParticleConservingMarkov.totalProb_perturbedMarkov_eq_zero`:
  conservation of total probability by $h_i$, $H$, $M_0$, and $M = M_0 + \epsilon H$.
- `Papers.arxiv_2406_02675.sectorAdsorptionRate_zero`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate_zero`,
  `Papers.arxiv_2406_02675.sectorAdsorptionRate_top`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate_top`: boundary identities for
  $A_0, B_0, A_L, B_L$.
- `Papers.arxiv_2406_02675.projSector_adDesorpGenerator_eq_zero_of_ne`,
  `Papers.arxiv_2406_02675.stateInner_leftSectorVec_adDesorpGenerator_eq_zero_of_ne`,
  `Papers.arxiv_2406_02675.projSector_adDesorpGenerator_pred`,
  `Papers.arxiv_2406_02675.stateInner_leftSectorVec_adDesorpGenerator_pred`,
  `Papers.arxiv_2406_02675.projSector_adDesorpGenerator_self`,
  `Papers.arxiv_2406_02675.stateInner_leftSectorVec_adDesorpGenerator_self`,
  `Papers.arxiv_2406_02675.projSector_adDesorpGenerator_succ`,
  `Papers.arxiv_2406_02675.stateInner_leftSectorVec_adDesorpGenerator_succ`: explicit sector
  projections $H \lvert S_M \rangle \big|_{W_N}$ and left-eigenvector overlaps
  $\langle L_N \vert H \vert S_M \rangle$.
- `Papers.arxiv_2406_02675.forall_stateInner_adDesorpGenerator_eq_zero_iff_recursion`,
  `Papers.arxiv_2406_02675.sectorWeight_succ`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate_mul_sectorWeight`,
  `Papers.arxiv_2406_02675.stationary_leadingStationaryState`,
  `Papers.arxiv_2406_02675.totalProb_leadingStationaryState`,
  `Papers.arxiv_2406_02675.stateInner_leftSectorVec_adDesorpGenerator_leadingStationaryState`,
  `Papers.arxiv_2406_02675.eq_leadingStationaryState_of_secular`,
  `Papers.arxiv_2406_02675.exists_firstOrderCorrection_leadingStationaryState`: reduction of the
  secular equation $\langle L_N \vert H \vert S \rangle = 0$ to the two-term recursion
  $(A_L - A_{N-1}) p_{N-1} = B_N p_N$ and the full statement of Theorem 1.
- `Papers.arxiv_2406_02675.sectorAdsorptionRate_const`,
  `Papers.arxiv_2406_02675.sectorDesorptionRate_const_one`,
  `Papers.arxiv_2406_02675.sectorWeight_homogeneous`,
  `Papers.arxiv_2406_02675.sum_sectorWeight_homogeneous`,
  `Papers.arxiv_2406_02675.leadingStationaryState_homogeneous`: homogeneous Langmuir kinetics
  specialization (Corollary 1).
- `Papers.arxiv_2406_02675.effectiveSectorMatrix`,
  `Papers.arxiv_2406_02675.sum_col_effectiveSectorMatrix_eq_zero`,
  `Papers.arxiv_2406_02675.mulVec_effectiveSectorMatrix_comp_eq_zero_iff`: effective birth-death
  Markov generator on the $L+1$ particle-number sectors $0, \dots, L$
  (Appendix A).

## Source correspondence

- `scipost.tex` (`arXiv:2406.02675v3`):
  - Section 2, eq. (2.4)–(2.5) and eq. (2.9).
  - Section 3, Theorem 1, Corollary 1, eq. (3.1)–(3.24).
  - Appendix A, eq. (A.1).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2406_02675

noncomputable section

/-! ### Sector decomposition and probability conservation -/

/-- Idempotence of the $N$-particle sector projection `projSector L N`. -/
@[simp, grind =]
theorem projSector_idem (L N : ℕ) (ψ : StateSpace L) :
    projSector L N (projSector L N ψ) = projSector L N ψ := by
  ext s
  simp only [projSector_apply]
  split_ifs <;> rfl

/-- A state vector in the $N$-particle sector submodule $W_N$ is fixed by `projSector L N`. -/
theorem projSector_eq_self_of_mem {L N : ℕ} {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L N) :
    projSector L N ψ = ψ := by
  rcases hψ with ⟨φ, rfl⟩
  exact projSector_idem L N φ

/-- Orthogonality of projections onto distinct particle-number sectors $W_N$ and $W_M$. -/
theorem projSector_orthogonal (L : ℕ) {N M : ℕ} (hNM : N ≠ M) (ψ : StateSpace L) :
    projSector L N (projSector L M ψ) = 0 := by
  ext s
  simp only [projSector_apply, Pi.zero_apply]
  split_ifs with hN hM
  · exact False.elim (hNM (hN.symm.trans hM))
  · rfl
  · rfl

/-- If $\psi \in W_M$ and $N \ne M$, then the projection of $\psi$ onto $W_N$ vanishes. -/
theorem projSector_eq_zero_of_mem_of_ne {L N M : ℕ} {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L M) (hNM : N ≠ M) :
    projSector L N ψ = 0 := by
  rw [← projSector_eq_self_of_mem hψ, projSector_orthogonal L hNM]

/-- Every configuration subset `s : Finset (Fin L)` has cardinality at most `L`. -/
theorem card_finset_le (L : ℕ) (s : Finset (Fin L)) : s.card ≤ L := by
  simpa using s.card_le_univ

/-- Direct-sum decomposition $V = \bigoplus_{N=0}^L W_N$: every state vector $\psi \in V$ equals
the sum of its sector projections $\sum_{N=0}^L \psi\big|_{W_N}$. -/
theorem sum_projSector_eq_self (L : ℕ) (ψ : StateSpace L) :
    ∑ N ∈ Finset.range (L + 1), projSector L N ψ = ψ := by
  ext s
  rw [Finset.sum_apply]
  simp only [projSector_apply]
  have hs : s.card ∈ Finset.range (L + 1) := by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (card_finset_le L s)
  rw [Finset.sum_ite_eq]
  simp [hs]

/-- Linearity of `stateInner` in the right argument: addition. -/
@[simp, grind =]
theorem stateInner_add_right {L : ℕ} (φ ψ₁ ψ₂ : StateSpace L) :
    stateInner φ (ψ₁ + ψ₂) = stateInner φ ψ₁ + stateInner φ ψ₂ := by
  simp only [stateInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `stateInner` in the right argument: scalar multiplication. -/
@[simp, grind =]
theorem stateInner_smul_right {L : ℕ} (φ : StateSpace L) (c : ℝ) (ψ : StateSpace L) :
    stateInner φ (c • ψ) = c * stateInner φ ψ := by
  simp only [stateInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Linearity of `stateInner` in the right argument: negation. -/
@[simp, grind =]
theorem stateInner_neg_right {L : ℕ} (φ ψ : StateSpace L) :
    stateInner φ (-ψ) = -stateInner φ ψ := by
  simp only [stateInner_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Linearity of `stateInner` in the right argument: finite sums. -/
theorem stateInner_sum_right {L : ℕ} {ι : Type*} (φ : StateSpace L) (s : Finset ι)
    (f : ι → StateSpace L) :
    stateInner φ (∑ i ∈ s, f i) = ∑ i ∈ s, stateInner φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stateInner_def]
  | @insert a s ha ih => rw [Finset.sum_insert ha, stateInner_add_right, ih, Finset.sum_insert ha]

/-- Linearity of `totalProb`: addition. -/
@[simp, grind =]
theorem totalProb_add {L : ℕ} (ψ₁ ψ₂ : StateSpace L) :
    totalProb (ψ₁ + ψ₂) = totalProb ψ₁ + totalProb ψ₂ := by
  simp only [totalProb_def, Pi.add_apply, Finset.sum_add_distrib]

/-- Linearity of `totalProb`: scalar multiplication. -/
@[simp, grind =]
theorem totalProb_smul {L : ℕ} (c : ℝ) (ψ : StateSpace L) :
    totalProb (c • ψ) = c * totalProb ψ := by
  simp only [totalProb_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Linearity of `totalProb`: finite sums. -/
theorem totalProb_sum {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → StateSpace L) :
    totalProb (∑ i ∈ s, f i) = ∑ i ∈ s, totalProb (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [totalProb_def]
  | @insert a s ha ih => rw [Finset.sum_insert ha, totalProb_add, ih, Finset.sum_insert ha]

/-- Pairing with the left sector vector $\lvert L_N \rangle$ factors through `projSector L N`. -/
@[simp, grind =]
theorem stateInner_leftSectorVec_projSector (L N : ℕ) (ψ : StateSpace L) :
    stateInner (leftSectorVec L N) (projSector L N ψ) =
      stateInner (leftSectorVec L N) ψ := by
  rw [stateInner_leftSectorVec, stateInner_leftSectorVec]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [mem_sectorFinset] at hs
  simp [hs]

/-- The pairing $\langle L_N \vert \psi \rangle$ equals the total probability weight of the
$N$-particle projection $\psi\big|_{W_N}$. -/
theorem stateInner_leftSectorVec_eq_totalProb_projSector (L N : ℕ) (ψ : StateSpace L) :
    stateInner (leftSectorVec L N) ψ = totalProb (projSector L N ψ) := by
  rw [stateInner_def, totalProb_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [leftSectorVec_apply, projSector_apply]
  split_ifs <;> ring

/-- Decomposition of total probability across particle-number sectors:
$\mathrm{totalProb}\,\psi = \sum_{N=0}^L \langle L_N \vert \psi \rangle$. -/
theorem totalProb_eq_sum_stateInner_leftSectorVec (L : ℕ) (ψ : StateSpace L) :
    totalProb ψ = ∑ N ∈ Finset.range (L + 1), stateInner (leftSectorVec L N) ψ := by
  simp_rw [stateInner_leftSectorVec_eq_totalProb_projSector, ← totalProb_sum,
    sum_projSector_eq_self]

/-- Each local adsorption/desorption operator $h_i$ has vanishing column sums and therefore
conserves total probability: $\mathrm{totalProb}(h_i \psi) = 0$. -/
theorem totalProb_siteAdDesorpOp_eq_zero (L : ℕ) (α β : Fin L → ℝ) (i : Fin L)
    (ψ : StateSpace L) :
    totalProb (siteAdDesorpOp L α β i ψ) = 0 := by
  rw [totalProb_def]
  simp only [siteAdDesorpOp_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin L) ↦ i ∈ s)]
  have h1 :
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s),
        (if i ∈ s then α i * ψ (s.erase i) - β i * ψ s
         else -α i * ψ s + β i * ψ (insert i s))) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s),
        (α i * ψ (s.erase i) - β i * ψ s) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_filter] at hs
    simp [hs.2]
  have h2 :
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∉ s),
        (if i ∈ s then α i * ψ (s.erase i) - β i * ψ s
         else -α i * ψ s + β i * ψ (insert i s))) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∉ s),
        (-α i * ψ s + β i * ψ (insert i s)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_filter] at hs
    simp [hs.2]
  rw [h1, h2]
  have hbij :
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin L) ↦ i ∈ s),
        (α i * ψ (s.erase i) - β i * ψ s)) =
      ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin L) ↦ i ∉ t),
        (α i * ψ t - β i * ψ (insert i t)) := by
    refine Finset.sum_nbij' (fun s ↦ s.erase i) (fun t ↦ insert i t) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp [Finset.mem_erase]
    · intro t ht
      simp
    · intro s hs
      rw [Finset.mem_filter] at hs
      exact Finset.insert_erase hs.2
    · intro t ht
      rw [Finset.mem_filter] at ht
      exact Finset.erase_insert ht.2
    · intro s hs
      rw [Finset.mem_filter] at hs
      rw [Finset.insert_erase hs.2]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  ring

/-- The total adsorption/desorption perturbation generator $H = \sum_{i=1}^L h_i$ conserves total
probability: $\mathrm{totalProb}(H \psi) = 0$. -/
theorem totalProb_adDesorpGenerator_eq_zero (L : ℕ) (α β : Fin L → ℝ) (ψ : StateSpace L) :
    totalProb (adDesorpGenerator L α β ψ) = 0 := by
  have hexp : adDesorpGenerator L α β ψ = ∑ i : Fin L, siteAdDesorpOp L α β i ψ := by
    ext s
    rw [Finset.sum_apply]
    exact adDesorpGenerator_apply L α β ψ s
  rw [hexp, totalProb_sum]
  exact Finset.sum_eq_zero fun i _ ↦ totalProb_siteAdDesorpOp_eq_zero L α β i ψ

/-- Any particle-number conserving Markov generator $M_0$ conserves total probability:
$\mathrm{totalProb}(M_0 \psi) = 0$. -/
theorem IsParticleConservingMarkov.totalProb_eq_zero {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} (hM₀ : IsParticleConservingMarkov L M₀)
    (ψ : StateSpace L) :
    totalProb (M₀ ψ) = 0 := by
  rw [totalProb_eq_sum_stateInner_leftSectorVec]
  exact Finset.sum_eq_zero fun N _ ↦ hM₀.left_zero N ψ

/-- The perturbed Markov generator $M = M_0 + \epsilon H$ conserves total probability:
$\mathrm{totalProb}((M_0 + \epsilon H) \psi) = 0$. -/
theorem IsParticleConservingMarkov.totalProb_perturbedMarkov_eq_zero {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} (hM₀ : IsParticleConservingMarkov L M₀)
    (α β : Fin L → ℝ) (ε : ℝ) (ψ : StateSpace L) :
    totalProb (perturbedMarkov L M₀ α β ε ψ) = 0 := by
  simp only [perturbedMarkov_def, LinearMap.add_apply, LinearMap.smul_apply, totalProb_add,
    totalProb_smul, hM₀.totalProb_eq_zero, totalProb_adDesorpGenerator_eq_zero, mul_zero, add_zero]

/-! ### Boundary identities for $A_N$, $B_N$ and first-order secular orthogonality -/

/-- The $0$-particle sector consists solely of the empty configuration $\emptyset$. -/
@[simp, grind =]
theorem sectorFinset_zero (L : ℕ) :
    sectorFinset L 0 = {∅} := by
  simp [sectorFinset_def]

/-- The $L$-particle sector on $L$ sites consists solely of the full configuration
`Finset.univ`. -/
@[simp, grind =]
theorem sectorFinset_self (L : ℕ) :
    sectorFinset L L = {Finset.univ} := by
  ext s
  simp only [mem_sectorFinset, Finset.mem_singleton]
  constructor
  · intro hs
    exact Finset.eq_univ_of_card s (by simpa using hs)
  · rintro rfl
    simp

/-- The $0$-particle sector adsorption rate vanishes: $A_0 = 0$. -/
@[simp, grind =]
theorem sectorAdsorptionRate_zero (L : ℕ) (S : ℕ → StateSpace L) (α : Fin L → ℝ) :
    sectorAdsorptionRate L S α 0 = 0 := by
  simp [sectorAdsorptionRate_def]

/-- The $0$-particle sector desorption rate vanishes: $B_0 = 0$. -/
@[simp, grind =]
theorem sectorDesorptionRate_zero (L : ℕ) (S : ℕ → StateSpace L) (β : Fin L → ℝ) :
    sectorDesorptionRate L S β 0 = 0 := by
  simp [sectorDesorptionRate_def]

/-- If the $L$-particle state $\lvert S_L \rangle$ is normalized by
$\langle L_L \vert S_L \rangle = 1$, then $A_L = \sum_{i=1}^L \alpha_i$. -/
theorem sectorAdsorptionRate_top_of_normalized {L : ℕ} {S : ℕ → StateSpace L} (α : Fin L → ℝ)
    (hSL : stateInner (leftSectorVec L L) (S L) = 1) :
    sectorAdsorptionRate L S α L = ∑ i : Fin L, α i := by
  rw [ stateInner_leftSectorVec, sectorFinset_self, Finset.sum_singleton] at hSL
  rw [sectorAdsorptionRate_def, sectorFinset_self, Finset.sum_singleton, hSL, one_mul]

/-- For a normalized sector-stationary family `S`, the top-sector adsorption rate is
$A_L = \sum_{i=1}^L \alpha_i$. -/
theorem sectorAdsorptionRate_top {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α : Fin L → ℝ) :
    sectorAdsorptionRate L S α L = ∑ i : Fin L, α i :=
  sectorAdsorptionRate_top_of_normalized α (hS.normalized L le_rfl)

/-- If the $L$-particle state $\lvert S_L \rangle$ is normalized by
$\langle L_L \vert S_L \rangle = 1$, then $B_L = \sum_{i=1}^L \beta_i$. -/
theorem sectorDesorptionRate_top_of_normalized {L : ℕ} {S : ℕ → StateSpace L} (β : Fin L → ℝ)
    (hSL : stateInner (leftSectorVec L L) (S L) = 1) :
    sectorDesorptionRate L S β L = ∑ i : Fin L, β i :=
  sectorAdsorptionRate_top_of_normalized β hSL

/-- For a normalized sector-stationary family `S`, the top-sector desorption rate is
$B_L = \sum_{i=1}^L \beta_i$. -/
theorem sectorDesorptionRate_top {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (β : Fin L → ℝ) :
    sectorDesorptionRate L S β L = ∑ i : Fin L, β i :=
  sectorDesorptionRate_top_of_normalized β (hS.normalized L le_rfl)

/-- Orthogonality between left sector eigenvectors $\lvert L_N \rangle$ and sector-stationary
states $\lvert S_M \rangle$: $\langle L_N \vert S_M \rangle = \delta_{N, M}$. -/
theorem IsSectorStationaryFamily.stateInner_leftSectorVec_eq_ite {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) {N M : ℕ} (hM : M ≤ L) :
    stateInner (leftSectorVec L N) (S M) = if N = M then 1 else 0 := by
  split_ifs with hNM
  · subst hNM
    exact hS.normalized N hM
  · rw [← stateInner_leftSectorVec_projSector,
      projSector_eq_zero_of_mem_of_ne (hS.mem_sector M hM) hNM]
    simp [stateInner_def]

/-- Every member $\lvert S_N \rangle$ ($0 \le N \le L$) of a normalized sector-stationary family
has total probability $1$. -/
theorem IsSectorStationaryFamily.totalProb_eq_one {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) {N : ℕ} (hN : N ≤ L) :
    totalProb (S N) = 1 := by
  rw [totalProb_eq_sum_stateInner_leftSectorVec]
  have hmem : N ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hN)
  rw [Finset.sum_eq_single N]
  · exact hS.normalized N hN
  · intro K _ hKN
    simp [hS.stateInner_leftSectorVec_eq_ite hN, hKN]
  · intro hN'
    exact False.elim (hN' hmem)

/-- First-order perturbative expansion: if $M_0 \psi = 0$ and $M_0 v + H \psi = 0$, then
$(M_0 + \epsilon H)(\psi + \epsilon v) = \epsilon^2 H v$. -/
theorem perturbedMarkov_firstOrder_stationary {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {α β : Fin L → ℝ} {ψ v : StateSpace L}
    (hψ : M₀ ψ = 0) (hv : M₀ v + adDesorpGenerator L α β ψ = 0) (ε : ℝ) :
    perturbedMarkov L M₀ α β ε (ψ + ε • v) =
      (ε ^ 2) • adDesorpGenerator L α β v := by
  ext s
  have hvs := congrFun hv s
  have hψs := congrFun hψ s
  simp only [perturbedMarkov_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hvs hψs ⊢
  linear_combination ε * hvs + hψs

/-- First-order secular condition: if $M_0$ is particle-number conserving and
$M_0 v + H \psi = 0$, then $\langle L_N \vert H \psi \rangle = 0$ for every sector $N$. -/
theorem stateInner_leftSectorVec_adDesorpGenerator_eq_zero_of_firstOrder {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} (hM₀ : IsParticleConservingMarkov L M₀)
    {α β : Fin L → ℝ} {ψ v : StateSpace L}
    (hv : M₀ v + adDesorpGenerator L α β ψ = 0) (N : ℕ) :
    stateInner (leftSectorVec L N) (adDesorpGenerator L α β ψ) = 0 := by
  have h1 : adDesorpGenerator L α β ψ = -M₀ v := eq_neg_of_add_eq_zero_right hv
  rw [h1, stateInner_neg_right, hM₀.left_zero N v, neg_zero]

/-! ### Sector projections and overlaps of $H \psi$ -/

/-- Decomposition of `(adDesorpGenerator L α β ψ) s` into particle-creation ($i \in s$),
diagonal, and particle-annihilation ($i \notin s$) contributions. -/
theorem adDesorpGenerator_apply_split (L : ℕ) (α β : Fin L → ℝ)
    (ψ : StateSpace L) (s : Finset (Fin L)) :
    adDesorpGenerator L α β ψ s =
      (∑ i ∈ s, α i * ψ (s.erase i)) -
        ((∑ i ∈ sᶜ, α i) + (∑ i ∈ s, β i)) * ψ s +
      (∑ i ∈ sᶜ, β i * ψ (insert i s)) := by
  rw [adDesorpGenerator_apply]
  simp only [siteAdDesorpOp_apply]
  rw [← Finset.sum_add_sum_compl s (fun i ↦
    if i ∈ s then α i * ψ (s.erase i) - β i * ψ s else -α i * ψ s + β i * ψ (insert i s))]
  have h1 :
      (∑ i ∈ s,
        (if i ∈ s then α i * ψ (s.erase i) - β i * ψ s
         else -α i * ψ s + β i * ψ (insert i s))) =
      (∑ i ∈ s, α i * ψ (s.erase i)) - (∑ i ∈ s, β i) * ψ s := by
    trans ∑ i ∈ s, (α i * ψ (s.erase i) - β i * ψ s)
    · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    · rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h2 :
      (∑ i ∈ sᶜ,
        (if i ∈ s then α i * ψ (s.erase i) - β i * ψ s
         else -α i * ψ s + β i * ψ (insert i s))) =
      -(∑ i ∈ sᶜ, α i) * ψ s + (∑ i ∈ sᶜ, β i * ψ (insert i s)) := by
    trans ∑ i ∈ sᶜ, (-α i * ψ s + β i * ψ (insert i s))
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_compl] at hi
      simp [hi]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [h1, h2]
  ring

/-- Fiber bijection between pairs $(s, i)$ with $\lvert s \rvert = N, i \notin s$ and pairs
$(t, i)$ with $\lvert t \rvert = N + 1, i \in t$ via $(s, i) \leftrightarrow (s \cup \{i\}, i)$. -/
theorem sum_sectorFinset_compl_insert (L N : ℕ) (f : Finset (Fin L) → Fin L → ℝ) :
    (∑ s ∈ sectorFinset L N, ∑ i ∈ sᶜ, f (insert i s) i) =
      ∑ t ∈ sectorFinset L (N + 1), ∑ i ∈ t, f t i := by
  rw [Finset.sum_sigma' (sectorFinset L N) (fun s ↦ sᶜ) (fun s i ↦ f (insert i s) i),
    Finset.sum_sigma' (sectorFinset L (N + 1)) (fun t ↦ t) f]
  refine Finset.sum_nbij' (fun x ↦ ⟨insert x.2 x.1, x.2⟩) (fun y ↦ ⟨y.1.erase y.2, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, mem_sectorFinset, Finset.mem_compl] at hx ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hx.2, hx.1], Finset.mem_insert_self x.2 x.1⟩
  · intro y hy
    simp only [Finset.mem_sigma, mem_sectorFinset, Finset.mem_compl] at hy ⊢
    exact ⟨by rw [Finset.card_erase_of_mem hy.2, hy.1, Nat.add_sub_cancel],
      Finset.notMem_erase y.2 y.1⟩
  · intro x hx
    simp only [Finset.mem_sigma, mem_sectorFinset, Finset.mem_compl] at hx
    exact Sigma.ext (Finset.erase_insert hx.2) (heq_of_eq rfl)
  · intro y hy
    simp only [Finset.mem_sigma, mem_sectorFinset] at hy
    exact Sigma.ext (Finset.insert_erase hy.2) (heq_of_eq rfl)
  · intro x _
    rfl

/-- For $\psi \in W_M$, the projection of $H \psi$ onto $W_N$ vanishes whenever
$N \notin \{M - 1, M, M + 1\}$. -/
theorem projSector_adDesorpGenerator_eq_zero_of_ne {L N M : ℕ} {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L M) (h1 : N ≠ M - 1) (h2 : N ≠ M) (h3 : N ≠ M + 1)
    (α β : Fin L → ℝ) :
    projSector L N (adDesorpGenerator L α β ψ) = 0 := by
  rw [mem_sectorSubmodule_iff] at hψ
  ext s
  simp only [projSector_apply, Pi.zero_apply]
  split_ifs with hs
  · rw [adDesorpGenerator_apply_split]
    have hcreate : ∑ i ∈ s, α i * ψ (s.erase i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hcard : (s.erase i).card ≠ M := by
        rw [Finset.card_erase_of_mem hi, hs]
        have hNpos : 1 ≤ N := by
          rw [← hs]
          exact Finset.card_pos.mpr ⟨i, hi⟩
        omega
      rw [hψ _ hcard, mul_zero]
    have hdiag : ψ s = 0 := hψ s (by omega)
    have hann : ∑ i ∈ sᶜ, β i * ψ (insert i s) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_compl] at hi
      have hcard : (insert i s).card ≠ M := by
        rw [Finset.card_insert_of_notMem hi, hs]
        omega
      rw [hψ _ hcard, mul_zero]
    rw [hcreate, hdiag, hann]
    ring
  · rfl

/-- For $\psi \in W_M$, the overlap $\langle L_N \vert H \psi \rangle$ vanishes whenever
$N \notin \{M - 1, M, M + 1\}$. -/
theorem stateInner_leftSectorVec_adDesorpGenerator_eq_zero_of_ne {L N M : ℕ} {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L M) (h1 : N ≠ M - 1) (h2 : N ≠ M) (h3 : N ≠ M + 1)
    (α β : Fin L → ℝ) :
    stateInner (leftSectorVec L N) (adDesorpGenerator L α β ψ) = 0 := by
  rw [← stateInner_leftSectorVec_projSector,
    projSector_adDesorpGenerator_eq_zero_of_ne hψ h1 h2 h3]
  simp [stateInner_def]

/-- Pointwise evaluation of the $(N-1) \to N$ sector projection $H \psi\big|_{W_N}$ for
$\psi \in W_{N-1}$ ($1 \le N$). -/
theorem projSector_adDesorpGenerator_pred_apply {L N : ℕ} (hN : 1 ≤ N) {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L (N - 1)) (α β : Fin L → ℝ) (s : Finset (Fin L)) :
    projSector L N (adDesorpGenerator L α β ψ) s =
      if s.card = N then ∑ i ∈ s, α i * ψ (s.erase i) else 0 := by
  rw [mem_sectorSubmodule_iff] at hψ
  simp only [projSector_apply]
  split_ifs with hs
  · rw [adDesorpGenerator_apply_split]
    have hdiag : ψ s = 0 := hψ s (by omega)
    have hann : ∑ i ∈ sᶜ, β i * ψ (insert i s) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_compl] at hi
      have hcard : (insert i s).card ≠ N - 1 := by
        rw [Finset.card_insert_of_notMem hi, hs]
        omega
      rw [hψ _ hcard, mul_zero]
    rw [hdiag, hann]
    ring
  · rfl

/-- Ket-sum expansion of the $(N-1) \to N$ sector projection:
$H \psi\big|_{W_N} = \sum_{(n)_{N-1}} \psi[(n)_{N-1}] \sum_{n \notin (n)_{N-1}} \alpha_n
\lvert (n)_{N-1} \cup \{n\} \rangle$. -/
theorem projSector_adDesorpGenerator_pred {L N : ℕ} (hN : 1 ≤ N) {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L (N - 1)) (α β : Fin L → ℝ) :
    projSector L N (adDesorpGenerator L α β ψ) =
      ∑ t ∈ sectorFinset L (N - 1),
        ψ t • ∑ i ∈ tᶜ, α i • basisKet (insert i t) := by
  ext s
  rw [projSector_adDesorpGenerator_pred_apply hN hψ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hbij := sum_sectorFinset_compl_insert L (N - 1)
    (fun u i ↦ ψ (u.erase i) * (α i * basisKet u s))
  have hrew :
      (∑ t ∈ sectorFinset L (N - 1), ∑ i ∈ tᶜ, ψ t * (α i * basisKet (insert i t) s)) =
      ∑ t ∈ sectorFinset L (N - 1), ∑ i ∈ tᶜ,
        ψ ((insert i t).erase i) * (α i * basisKet (insert i t) s) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_compl] at hi
    rw [Finset.erase_insert hi]
  rw [hrew, hbij, Nat.sub_add_cancel hN]
  split_ifs with hs
  · have hsmem : s ∈ sectorFinset L N := mem_sectorFinset.mpr hs
    rw [Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [basisKet_self]
      ring
    · intro u _ hus
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [basisKet_of_ne (Ne.symm hus)]
      ring
    · intro hs'
      exact False.elim (hs' hsmem)
  · refine (Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [mem_sectorFinset] at hu
    have hus : s ≠ u := fun h ↦ hs (h ▸ hu)
    rw [basisKet_of_ne hus]
    ring

/-- The $(N-1) \to N$ sector overlap $\langle L_N \vert H \vert S_{N-1} \rangle =
A_L - A_{N-1}$ for $1 \le N \le L$. -/
theorem stateInner_leftSectorVec_adDesorpGenerator_pred {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) {N : ℕ}
    (h1 : 1 ≤ N) (hN : N ≤ L) :
    stateInner (leftSectorVec L N) (adDesorpGenerator L α β (S (N - 1))) =
      sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1) := by
  have hN1 : N - 1 ≤ L := by omega
  rw [← stateInner_leftSectorVec_projSector, stateInner_leftSectorVec]
  have hsum :
      (∑ s ∈ sectorFinset L N, projSector L N (adDesorpGenerator L α β (S (N - 1))) s) =
      ∑ s ∈ sectorFinset L N, ∑ i ∈ s, α i * S (N - 1) (s.erase i) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [projSector_adDesorpGenerator_pred_apply h1 (hS.mem_sector (N - 1) hN1)]
    rw [mem_sectorFinset] at hs
    simp [hs]
  rw [hsum]
  have hbij := (sum_sectorFinset_compl_insert L (N - 1)
    (fun u i ↦ α i * S (N - 1) (u.erase i))).symm
  rw [Nat.sub_add_cancel h1] at hbij
  rw [hbij]
  have hcompl :
      (∑ s ∈ sectorFinset L (N - 1), ∑ i ∈ sᶜ, α i * S (N - 1) ((insert i s).erase i)) =
      ∑ s ∈ sectorFinset L (N - 1), S (N - 1) s * ((∑ i : Fin L, α i) - ∑ i ∈ s, α i) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hinner :
        (∑ i ∈ sᶜ, α i * S (N - 1) ((insert i s).erase i)) =
        S (N - 1) s * ∑ i ∈ sᶜ, α i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_compl] at hi
      rw [Finset.erase_insert hi, mul_comm]
    rw [hinner]
    congr 1
    exact eq_sub_of_add_eq' (Finset.sum_add_sum_compl s α)
  rw [hcompl]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hnorm := hS.normalized (N - 1) hN1
  rw [stateInner_leftSectorVec] at hnorm
  rw [hnorm, one_mul, ← sectorAdsorptionRate_top hS α, ← sectorAdsorptionRate_def]

/-- Pointwise evaluation of the diagonal $N \to N$ sector projection $H \psi\big|_{W_N}$ for
$\psi \in W_N$. -/
theorem projSector_adDesorpGenerator_self_apply {L N : ℕ} {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L N) (α β : Fin L → ℝ) (s : Finset (Fin L)) :
    projSector L N (adDesorpGenerator L α β ψ) s =
      if s.card = N then -((∑ i ∈ sᶜ, α i) + (∑ i ∈ s, β i)) * ψ s else 0 := by
  rw [mem_sectorSubmodule_iff] at hψ
  simp only [projSector_apply]
  split_ifs with hs
  · rw [adDesorpGenerator_apply_split]
    have hcreate : ∑ i ∈ s, α i * ψ (s.erase i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hcard : (s.erase i).card ≠ N := by
        rw [Finset.card_erase_of_mem hi, hs]
        have hNpos : 1 ≤ N := by
          rw [← hs]
          exact Finset.card_pos.mpr ⟨i, hi⟩
        omega
      rw [hψ _ hcard, mul_zero]
    have hann : ∑ i ∈ sᶜ, β i * ψ (insert i s) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_compl] at hi
      have hcard : (insert i s).card ≠ N := by
        rw [Finset.card_insert_of_notMem hi, hs]
        omega
      rw [hψ _ hcard, mul_zero]
    rw [hcreate, hann]
    ring
  · rfl

/-- Ket-sum expansion of the diagonal $N \to N$ sector projection:
$H \psi\big|_{W_N} = -\sum_{(n)_N} \psi[(n)_N] \left(\sum_{n \notin (n)_N} \alpha_n +
\sum_{n \in (n)_N} \beta_n\right) \lvert (n)_N \rangle$. -/
theorem projSector_adDesorpGenerator_self {L N : ℕ} {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L N) (α β : Fin L → ℝ) :
    projSector L N (adDesorpGenerator L α β ψ) =
      -∑ s ∈ sectorFinset L N,
        (ψ s * ((∑ i ∈ sᶜ, α i) + (∑ i ∈ s, β i))) • basisKet s := by
  ext s
  rw [projSector_adDesorpGenerator_self_apply hψ]
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hs
  · have hsmem : s ∈ sectorFinset L N := mem_sectorFinset.mpr hs
    rw [Finset.sum_eq_single s]
    · rw [basisKet_self]
      ring
    · intro u _ hus
      rw [basisKet_of_ne (Ne.symm hus), mul_zero]
    · intro hs'
      exact False.elim (hs' hsmem)
  · rw [Finset.sum_eq_zero]
    · ring
    · intro u hu
      rw [mem_sectorFinset] at hu
      have hus : s ≠ u := fun h ↦ hs (h ▸ hu)
      rw [basisKet_of_ne hus, mul_zero]

/-- The diagonal $N \to N$ sector overlap
$\langle L_N \vert H \vert S_N \rangle = -(A_L - A_N + B_N)$ for $0 \le N \le L$. -/
theorem stateInner_leftSectorVec_adDesorpGenerator_self {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) {N : ℕ} (hN : N ≤ L) :
    stateInner (leftSectorVec L N) (adDesorpGenerator L α β (S N)) =
      -(sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α N +
        sectorDesorptionRate L S β N) := by
  rw [← stateInner_leftSectorVec_projSector, stateInner_leftSectorVec]
  have hsum :
      (∑ s ∈ sectorFinset L N, projSector L N (adDesorpGenerator L α β (S N)) s) =
      ∑ s ∈ sectorFinset L N,
        -(S N s * (((∑ i : Fin L, α i) - ∑ i ∈ s, α i) + ∑ i ∈ s, β i)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [projSector_adDesorpGenerator_self_apply (hS.mem_sector N hN)]
    rw [mem_sectorFinset] at hs
    have hcompl : (∑ i ∈ sᶜ, α i) = (∑ i : Fin L, α i) - ∑ i ∈ s, α i :=
      eq_sub_of_add_eq' (Finset.sum_add_sum_compl s α)
    simp only [hs, ↓reduceIte, hcompl]
    ring
  rw [hsum, Finset.sum_neg_distrib]
  congr 1
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hnorm := hS.normalized N hN
  rw [stateInner_leftSectorVec] at hnorm
  rw [hnorm, one_mul, ← sectorAdsorptionRate_top hS α, ← sectorAdsorptionRate_def,
    ← sectorDesorptionRate_def]

/-- Pointwise evaluation of the $(N+1) \to N$ sector projection $H \psi\big|_{W_N}$ for
$\psi \in W_{N+1}$. -/
theorem projSector_adDesorpGenerator_succ_apply {L N : ℕ} {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L (N + 1)) (α β : Fin L → ℝ) (s : Finset (Fin L)) :
    projSector L N (adDesorpGenerator L α β ψ) s =
      if s.card = N then ∑ i ∈ sᶜ, β i * ψ (insert i s) else 0 := by
  rw [mem_sectorSubmodule_iff] at hψ
  simp only [projSector_apply]
  split_ifs with hs
  · rw [adDesorpGenerator_apply_split]
    have hcreate : ∑ i ∈ s, α i * ψ (s.erase i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hcard : (s.erase i).card ≠ N + 1 := by
        rw [Finset.card_erase_of_mem hi, hs]
        omega
      rw [hψ _ hcard, mul_zero]
    have hdiag : ψ s = 0 := hψ s (by omega)
    rw [hcreate, hdiag]
    ring
  · rfl

/-- Ket-sum expansion of the $(N+1) \to N$ sector projection:
$H \psi\big|_{W_N} = \sum_{(n)_{N+1}} \psi[(n)_{N+1}] \sum_{n \in (n)_{N+1}} \beta_n
\lvert (n)_{N+1} \setminus \{n\} \rangle$. -/
theorem projSector_adDesorpGenerator_succ {L N : ℕ} {ψ : StateSpace L}
    (hψ : ψ ∈ sectorSubmodule L (N + 1)) (α β : Fin L → ℝ) :
    projSector L N (adDesorpGenerator L α β ψ) =
      ∑ t ∈ sectorFinset L (N + 1),
        ψ t • ∑ i ∈ t, β i • basisKet (t.erase i) := by
  ext s
  rw [projSector_adDesorpGenerator_succ_apply hψ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hbij := (sum_sectorFinset_compl_insert L N
    (fun t i ↦ ψ t * (β i * basisKet (t.erase i) s))).symm
  rw [hbij]
  have hrew :
      (∑ u ∈ sectorFinset L N, ∑ i ∈ uᶜ,
        ψ (insert i u) * (β i * basisKet ((insert i u).erase i) s)) =
      ∑ u ∈ sectorFinset L N, ∑ i ∈ uᶜ,
        ψ (insert i u) * (β i * basisKet u s) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_compl] at hi
    rw [Finset.erase_insert hi]
  rw [hrew]
  split_ifs with hs
  · have hsmem : s ∈ sectorFinset L N := mem_sectorFinset.mpr hs
    rw [Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [basisKet_self]
      ring
    · intro u _ hus
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [basisKet_of_ne (Ne.symm hus)]
      ring
    · intro hs'
      exact False.elim (hs' hsmem)
  · refine (Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [mem_sectorFinset] at hu
    have hus : s ≠ u := fun h ↦ hs (h ▸ hu)
    rw [basisKet_of_ne hus]
    ring

/-- The $(N+1) \to N$ sector overlap $\langle L_N \vert H \vert S_{N+1} \rangle = B_{N+1}$
for $N + 1 \le L$. -/
theorem stateInner_leftSectorVec_adDesorpGenerator_succ {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) {N : ℕ} (hN : N + 1 ≤ L) :
    stateInner (leftSectorVec L N) (adDesorpGenerator L α β (S (N + 1))) =
      sectorDesorptionRate L S β (N + 1) := by
  rw [← stateInner_leftSectorVec_projSector, stateInner_leftSectorVec]
  have hsum :
      (∑ s ∈ sectorFinset L N, projSector L N (adDesorpGenerator L α β (S (N + 1))) s) =
      ∑ s ∈ sectorFinset L N, ∑ i ∈ sᶜ, β i * S (N + 1) (insert i s) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [projSector_adDesorpGenerator_succ_apply (hS.mem_sector (N + 1) hN)]
    rw [mem_sectorFinset] at hs
    simp [hs]
  rw [hsum, sum_sectorFinset_compl_insert L N (fun t i ↦ β i * S (N + 1) t),
    sectorDesorptionRate_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-! ### Three-term and two-term recursion relations and Theorem 1 -/

/-- Probability flux $(A_L - A_{N-1}) p_{N-1} - B_N p_N$ across the bond between sector $N - 1$
and sector $N$ (with boundary values $0$ at $N = 0$ and $N > L$). -/
def sectorProbabilityFlux (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ)
    (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  if 1 ≤ N ∧ N ≤ L then
    (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * p (N - 1) -
      sectorDesorptionRate L S β N * p N
  else 0

@[simp, grind =]
theorem sectorProbabilityFlux_zero (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ)
    (p : ℕ → ℝ) :
    sectorProbabilityFlux L S α β p 0 = 0 := by
  simp [sectorProbabilityFlux]

@[simp, grind =]
theorem sectorProbabilityFlux_succ_self (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ)
    (p : ℕ → ℝ) :
    sectorProbabilityFlux L S α β p (L + 1) = 0 := by
  simp [sectorProbabilityFlux]

theorem sectorProbabilityFlux_of_mem_Icc (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ)
    (p : ℕ → ℝ) {N : ℕ} (h1 : 1 ≤ N) (hN : N ≤ L) :
    sectorProbabilityFlux L S α β p N =
      (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * p (N - 1) -
        sectorDesorptionRate L S β N * p N := by
  simp [sectorProbabilityFlux, h1, hN]

/-- For any sector linear combination $\sum_{M=0}^L p_M \lvert S_M \rangle$, the $N$-particle
overlap $\langle L_N \vert H (\sum_{M=0}^L p_M \lvert S_M \rangle) \rangle$ equals the discrete
divergence of the sector probability flux $J(N) - J(N + 1)$. -/
theorem stateInner_leftSectorVec_adDesorpGenerator_sum_eq_flux_sub {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) (p : ℕ → ℝ)
    {N : ℕ} (hN : N ≤ L) :
    stateInner (leftSectorVec L N)
      (adDesorpGenerator L α β (∑ M ∈ Finset.range (L + 1), p M • S M)) =
      sectorProbabilityFlux L S α β p N - sectorProbabilityFlux L S α β p (N + 1) := by
  rw [map_sum, stateInner_sum_right]
  have hterm :
      ∀ M ∈ Finset.range (L + 1),
        stateInner (leftSectorVec L N) (adDesorpGenerator L α β (p M • S M)) =
          (if 1 ≤ N ∧ M = N - 1 then
            (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * p (N - 1)
           else 0) -
          (if M = N then
            (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α N +
              sectorDesorptionRate L S β N) * p N
           else 0) +
          (if N + 1 ≤ L ∧ M = N + 1 then
            sectorDesorptionRate L S β (N + 1) * p (N + 1)
           else 0) := by
    intro M hM
    rw [Finset.mem_range] at hM
    have hML : M ≤ L := Nat.le_of_lt_succ hM
    rw [map_smul, stateInner_smul_right]
    by_cases hpred : 1 ≤ N ∧ M = N - 1
    · rcases hpred with ⟨h1, rfl⟩
      have hne1 : N - 1 ≠ N := by omega
      have hne2 : ¬(N + 1 ≤ L ∧ N - 1 = N + 1) := by omega
      simp only [h1, true_and, ↓reduceIte, hne1, hne2,
        stateInner_leftSectorVec_adDesorpGenerator_pred hS α β h1 hN]
      ring
    · by_cases hself : M = N
      · subst M
        have hne2 : ¬(N + 1 ≤ L ∧ N = N + 1) := by omega
        simp only [hpred, ↓reduceIte, hne2,
          stateInner_leftSectorVec_adDesorpGenerator_self hS α β hN]
        ring
      · by_cases hsucc : N + 1 ≤ L ∧ M = N + 1
        · rcases hsucc with ⟨hNL, rfl⟩
          simp only [hpred, ↓reduceIte, hself, hNL, true_and,
            stateInner_leftSectorVec_adDesorpGenerator_succ hS α β hNL]
          ring
        · have hne1 : N ≠ M - 1 := by omega
          have hne2 : N ≠ M := Ne.symm hself
          have hne3 : N ≠ M + 1 := by omega
          simp only [hpred, ↓reduceIte, hself, hsucc,
            stateInner_leftSectorVec_adDesorpGenerator_eq_zero_of_ne
              (hS.mem_sector M hML) hne1 hne2 hne3, mul_zero]
          ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum1 :
      (∑ M ∈ Finset.range (L + 1),
        if 1 ≤ N ∧ M = N - 1 then
          (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * p (N - 1)
        else 0) =
      if 1 ≤ N then
        (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * p (N - 1)
      else 0 := by
    by_cases h1 : 1 ≤ N
    · have hmem : N - 1 ∈ Finset.range (L + 1) := by
        rw [Finset.mem_range]
        omega
      simp [h1, hmem]
    · simp [h1]
  have hsum2 :
      (∑ M ∈ Finset.range (L + 1),
        if M = N then
          (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α N +
            sectorDesorptionRate L S β N) * p N
        else 0) =
      (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α N +
        sectorDesorptionRate L S β N) * p N := by
    have hmem : N ∈ Finset.range (L + 1) := by
      rw [Finset.mem_range]
      omega
    simp [hmem]
  have hsum3 :
      (∑ M ∈ Finset.range (L + 1),
        if N + 1 ≤ L ∧ M = N + 1 then
          sectorDesorptionRate L S β (N + 1) * p (N + 1)
        else 0) =
      if N + 1 ≤ L then
        sectorDesorptionRate L S β (N + 1) * p (N + 1)
      else 0 := by
    by_cases hNL : N + 1 ≤ L
    · have hmem : N + 1 ∈ Finset.range (L + 1) := by
        rw [Finset.mem_range]
        omega
      simp [hNL, hmem]
    · simp [hNL]
  rw [hsum1, hsum2, hsum3]
  by_cases h1 : 1 ≤ N
  · by_cases hNL : N + 1 ≤ L
    · simp only [h1, hNL, ↓reduceIte, sectorProbabilityFlux_of_mem_Icc L S α β p h1 hN,
        sectorProbabilityFlux_of_mem_Icc L S α β p (by omega : 1 ≤ N + 1) hNL,
        Nat.add_sub_cancel]
      ring
    · have hNL_eq : N = L := by omega
      subst N
      simp only [h1, hNL, ↓reduceIte, sectorProbabilityFlux_of_mem_Icc L S α β p h1 le_rfl,
        sectorProbabilityFlux_succ_self]
      ring
  · have hN0 : N = 0 := by omega
    subst N
    by_cases hL : 1 ≤ L
    · simp only [h1, ↓reduceIte, zero_add, hL, sectorProbabilityFlux_zero,
        sectorProbabilityFlux_of_mem_Icc L S α β p le_rfl hL, Nat.sub_self,
        sectorDesorptionRate_zero]
      ring
    · have hL0 : L = 0 := by omega
      subst L
      simp only [h1, ↓reduceIte, zero_add, sectorProbabilityFlux_zero,
        sectorProbabilityFlux_succ_self, sectorDesorptionRate_zero]
      ring

/-- Three-term recursion relation at an interior sector $1 \le N < L$:
$\langle L_N \vert H (\sum_{M=0}^L p_M \lvert S_M \rangle) \rangle =
(A_L - A_{N-1}) p_{N-1} - (A_L - A_N + B_N) p_N + B_{N+1} p_{N+1}$. -/
theorem stateInner_leftSectorVec_adDesorpGenerator_sum_interior {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) (p : ℕ → ℝ)
    {N : ℕ} (h1 : 1 ≤ N) (hNL : N + 1 ≤ L) :
    stateInner (leftSectorVec L N)
      (adDesorpGenerator L α β (∑ M ∈ Finset.range (L + 1), p M • S M)) =
      (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * p (N - 1) -
        (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α N +
          sectorDesorptionRate L S β N) * p N +
        sectorDesorptionRate L S β (N + 1) * p (N + 1) := by
  rw [stateInner_leftSectorVec_adDesorpGenerator_sum_eq_flux_sub hS α β p (by omega),
    sectorProbabilityFlux_of_mem_Icc L S α β p h1 (by omega),
    sectorProbabilityFlux_of_mem_Icc L S α β p (by omega) hNL, Nat.add_sub_cancel]
  ring

/-- The secular equations $\langle L_N \vert H (\sum_{M=0}^L p_M \lvert S_M \rangle) \rangle = 0$
for all $0 \le N \le L$ hold if and only if the two-term detailed-balance recursion
$(A_L - A_{N-1}) p_{N-1} = B_N p_N$ holds for all $1 \le N \le L$. -/
theorem forall_stateInner_adDesorpGenerator_eq_zero_iff_recursion {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) (p : ℕ → ℝ) :
    (∀ N ≤ L,
      stateInner (leftSectorVec L N)
        (adDesorpGenerator L α β (∑ M ∈ Finset.range (L + 1), p M • S M)) = 0) ↔
    (∀ N ∈ Finset.Icc 1 L,
      (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * p (N - 1) =
        sectorDesorptionRate L S β N * p N) := by
  constructor
  · intro hsec
    have hflux : ∀ N ≤ L, sectorProbabilityFlux L S α β p N = 0 := by
      intro N
      induction N with
      | zero =>
        intro _
        exact sectorProbabilityFlux_zero L S α β p
      | succ K ih =>
        intro hKL
        have hK : K ≤ L := by omega
        have hstep := hsec K hK
        rw [stateInner_leftSectorVec_adDesorpGenerator_sum_eq_flux_sub hS α β p hK,
          ih hK, zero_sub, neg_eq_zero] at hstep
        exact hstep
    intro N hN
    rw [Finset.mem_Icc] at hN
    have h0 := hflux N hN.2
    rw [sectorProbabilityFlux_of_mem_Icc L S α β p hN.1 hN.2, sub_eq_zero] at h0
    exact h0
  · intro hrec N hN
    have hflux : ∀ K, sectorProbabilityFlux L S α β p K = 0 := by
      intro K
      by_cases hK : 1 ≤ K ∧ K ≤ L
      · rw [sectorProbabilityFlux_of_mem_Icc L S α β p hK.1 hK.2, sub_eq_zero]
        exact hrec K (Finset.mem_Icc.mpr hK)
      · simp [sectorProbabilityFlux, hK]
    rw [stateInner_leftSectorVec_adDesorpGenerator_sum_eq_flux_sub hS α β p hN,
      hflux N, hflux (N + 1), sub_self]

/-- Step relation for the unnormalized sector weight
$p_{N+1} = p_N \frac{A_L - A_N}{B_{N+1}}$. -/
theorem sectorWeight_succ (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ) (N : ℕ) :
    sectorWeight L S α β (N + 1) =
      sectorWeight L S α β N *
        ((sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α N) /
          sectorDesorptionRate L S β (N + 1)) := by
  rw [sectorWeight_def, sectorWeight_def]
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : N + 1 ∉ Finset.Icc 1 N := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.prod_insert hnotMem, Nat.add_sub_cancel, mul_comm]

/-- The product weights `sectorWeight L S α β` satisfy the two-term recursion
$B_N p_N = (A_L - A_{N-1}) p_{N-1}$ whenever $1 \le N$ and $B_N \ne 0$. -/
theorem sectorDesorptionRate_mul_sectorWeight (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ)
    {N : ℕ} (h1 : 1 ≤ N) (hB : sectorDesorptionRate L S β N ≠ 0) :
    sectorDesorptionRate L S β N * sectorWeight L S α β N =
      (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) *
        sectorWeight L S α β (N - 1) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [Nat.add_sub_cancel, sectorWeight_succ]
  calc
    sectorDesorptionRate L S β (K + 1) *
        (sectorWeight L S α β K *
          ((sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α K) /
            sectorDesorptionRate L S β (K + 1)))
      = sectorWeight L S α β K *
          (sectorDesorptionRate L S β (K + 1) *
            ((sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α K) /
              sectorDesorptionRate L S β (K + 1))) := by ring
    _ = sectorWeight L S α β K *
          (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α K) := by
        rw [mul_div_cancel₀ _ hB]
    _ = (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α K) *
          sectorWeight L S α β K := by ring

/-- The leading-order stationary state $\lvert S \rangle$ is a zero-eigenvector of the unperturbed
Markov operator $M_0$: $M_0 \lvert S \rangle = 0$. -/
theorem stationary_leadingStationaryState {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) :
    M₀ (leadingStationaryState L S α β) = 0 := by
  rw [leadingStationaryState_def, map_smul, map_sum]
  have hzero :
      (∑ N ∈ Finset.range (L + 1), M₀ (sectorWeight L S α β N • S N)) = 0 := by
    refine Finset.sum_eq_zero fun N hN ↦ ?_
    rw [Finset.mem_range] at hN
    rw [map_smul, hS.stationary N (Nat.le_of_lt_succ hN), smul_zero]
  rw [hzero, smul_zero]

/-- The leading-order stationary state $\lvert S \rangle$ is properly normalized to unit total
probability whenever $\sum_{N=0}^L p_N \ne 0$. -/
theorem totalProb_leadingStationaryState {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ)
    (hsum : ∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N ≠ 0) :
    totalProb (leadingStationaryState L S α β) = 1 := by
  rw [leadingStationaryState_def, totalProb_smul, totalProb_sum]
  have h1 :
      (∑ N ∈ Finset.range (L + 1), totalProb (sectorWeight L S α β N • S N)) =
      ∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N := by
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [Finset.mem_range] at hN
    rw [totalProb_smul, hS.totalProb_eq_one (Nat.le_of_lt_succ hN), mul_one]
  rw [h1, inv_mul_cancel₀ hsum]

/-- The leading-order stationary state $\lvert S \rangle$ satisfies all degenerate-perturbation
secular conditions $\langle L_N \vert H \vert S \rangle = 0$ for $0 \le N \le L$. -/
theorem stateInner_leftSectorVec_adDesorpGenerator_leadingStationaryState {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ)
    (hB : ∀ i ∈ Finset.Icc 1 L, sectorDesorptionRate L S β i ≠ 0)
    {N : ℕ} (hN : N ≤ L) :
    stateInner (leftSectorVec L N)
      (adDesorpGenerator L α β (leadingStationaryState L S α β)) = 0 := by
  rw [leadingStationaryState_def, map_smul, stateInner_smul_right]
  have hsec :
      ∀ K ≤ L,
        stateInner (leftSectorVec L K)
          (adDesorpGenerator L α β
            (∑ M ∈ Finset.range (L + 1), sectorWeight L S α β M • S M)) = 0 := by
    rw [forall_stateInner_adDesorpGenerator_eq_zero_iff_recursion hS α β
      (sectorWeight L S α β)]
    intro i hi
    exact (sectorDesorptionRate_mul_sectorWeight L S α β (Finset.mem_Icc.mp hi).1 (hB i hi)).symm
  rw [hsec N hN, mul_zero]

/-- Any sequence `c : ℕ → ℝ` satisfying the two-term recursion
$(A_L - A_{N-1}) c_{N-1} = B_N c_N$ for $1 \le N \le L$ is proportional to
`sectorWeight L S α β`: $c_N = c_0 p_N$ for all $N \le L$. -/
theorem eq_mul_sectorWeight_of_recursion {L : ℕ} {S : ℕ → StateSpace L} {α β : Fin L → ℝ}
    (hB : ∀ i ∈ Finset.Icc 1 L, sectorDesorptionRate L S β i ≠ 0)
    {c : ℕ → ℝ}
    (hrec : ∀ N ∈ Finset.Icc 1 L,
      (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * c (N - 1) =
        sectorDesorptionRate L S β N * c N)
    {N : ℕ} (hN : N ≤ L) :
    c N = c 0 * sectorWeight L S α β N := by
  induction N with
  | zero => simp
  | succ K ih =>
    have hK : K ≤ L := by omega
    have hmem : K + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, hN⟩
    have hstep := hrec (K + 1) hmem
    rw [Nat.add_sub_cancel] at hstep
    have hBK := hB (K + 1) hmem
    have hc :
        c (K + 1) =
          c K *
            ((sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α K) /
              sectorDesorptionRate L S β (K + 1)) := by
      rw [mul_div_assoc', eq_div_iff hBK]
      linear_combination -hstep
    rw [hc, ih hK, sectorWeight_succ, mul_assoc]

/-- Uniqueness of the secular leading-order stationary state: any linear combination
$\psi = \sum_{N=0}^L c_N \lvert S_N \rangle$ with $\mathrm{totalProb}\,\psi = 1$ and
$\langle L_N \vert H \psi \rangle = 0$ for all $0 \le N \le L$ equals
`leadingStationaryState L S α β`. -/
theorem eq_leadingStationaryState_of_secular {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ)
    (hB : ∀ i ∈ Finset.Icc 1 L, sectorDesorptionRate L S β i ≠ 0)
    {c : ℕ → ℝ} {ψ : StateSpace L}
    (hψ : ψ = ∑ N ∈ Finset.range (L + 1), c N • S N)
    (hprob : totalProb ψ = 1)
    (hsec : ∀ N ≤ L, stateInner (leftSectorVec L N) (adDesorpGenerator L α β ψ) = 0) :
    ψ = leadingStationaryState L S α β := by
  have hsec' :
      ∀ N ≤ L,
        stateInner (leftSectorVec L N)
          (adDesorpGenerator L α β (∑ M ∈ Finset.range (L + 1), c M • S M)) = 0 := by
    simpa [← hψ] using hsec
  have hrec := (forall_stateInner_adDesorpGenerator_eq_zero_iff_recursion hS α β c).mp hsec'
  have hc : ∀ N ∈ Finset.range (L + 1), c N = c 0 * sectorWeight L S α β N := by
    intro N hN
    exact eq_mul_sectorWeight_of_recursion hB hrec (Nat.le_of_lt_succ (Finset.mem_range.mp hN))
  have hψ_prop :
      ψ = c 0 • ∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N • S N := by
    rw [hψ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [hc N hN, mul_smul]
  have hprob' :
      c 0 * (∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N) = 1 := by
    rw [← hprob, hψ_prop, totalProb_smul, totalProb_sum]
    congr 1
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [Finset.mem_range] at hN
    rw [totalProb_smul, hS.totalProb_eq_one (Nat.le_of_lt_succ hN), mul_one]
  have hc0 : c 0 = (∑ N ∈ Finset.range (L + 1), sectorWeight L S α β N)⁻¹ :=
    eq_inv_of_mul_eq_one_left hprob'
  rw [hψ_prop, hc0, ← leadingStationaryState_def]

/-- Existence of the first-order perturbative correction $\lvert v \rangle$: if the image of $M_0$
consists of all state vectors orthogonal to $\lvert L_0 \rangle, \dots, \lvert L_L \rangle$, then
there exists $\lvert v \rangle \in V$ such that
$M_0 \lvert v \rangle + H \lvert S \rangle = 0$ and
$(M_0 + \epsilon H)(\lvert S \rangle + \epsilon \lvert v \rangle) = \epsilon^2 H \lvert v \rangle$
for all $\epsilon \in \mathbb{R}$. -/
theorem exists_firstOrderCorrection_leadingStationaryState {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ)
    (hB : ∀ i ∈ Finset.Icc 1 L, sectorDesorptionRate L S β i ≠ 0)
    (hIm : ∀ φ : StateSpace L,
      (∀ N ≤ L, stateInner (leftSectorVec L N) φ = 0) → φ ∈ LinearMap.range M₀) :
    ∃ v : StateSpace L,
      M₀ v + adDesorpGenerator L α β (leadingStationaryState L S α β) = 0 ∧
      ∀ ε : ℝ,
        perturbedMarkov L M₀ α β ε (leadingStationaryState L S α β + ε • v) =
          (ε ^ 2) • adDesorpGenerator L α β v := by
  have hmem :
      -adDesorpGenerator L α β (leadingStationaryState L S α β) ∈ LinearMap.range M₀ := by
    refine hIm _ fun N hN ↦ ?_
    rw [stateInner_neg_right,
      stateInner_leftSectorVec_adDesorpGenerator_leadingStationaryState hS α β hB hN, neg_zero]
  rcases hmem with ⟨v, hv⟩
  have hv' : M₀ v + adDesorpGenerator L α β (leadingStationaryState L S α β) = 0 := by
    rw [hv, neg_add_cancel]
  refine ⟨v, hv', fun ε ↦ ?_⟩
  exact perturbedMarkov_firstOrder_stationary (stationary_leadingStationaryState hS α β) hv' ε

/-! ### Homogeneous Langmuir kinetics specialization -/

/-- Under homogeneous adsorption rates $\alpha_i = \alpha$, the $N$-particle sector adsorption
rate is $A_N = N \alpha$. -/
theorem sectorAdsorptionRate_const {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α : ℝ)
    {N : ℕ} (hN : N ≤ L) :
    sectorAdsorptionRate L S (fun _ ↦ α) N = (N : ℝ) * α := by
  rw [sectorAdsorptionRate_def]
  have hrew :
      (∑ s ∈ sectorFinset L N, S N s * ∑ _i ∈ s, α) =
      (∑ s ∈ sectorFinset L N, S N s) * ((N : ℝ) * α) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [mem_sectorFinset] at hs
    simp [hs, nsmul_eq_mul]
  rw [hrew]
  have hnorm := hS.normalized N hN
  rw [stateInner_leftSectorVec] at hnorm
  rw [hnorm, one_mul]

/-- Under unit homogeneous desorption rates $\beta_i = 1$, the $N$-particle sector desorption
rate is $B_N = N$. -/
theorem sectorDesorptionRate_const_one {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S)
    {N : ℕ} (hN : N ≤ L) :
    sectorDesorptionRate L S (fun _ ↦ (1 : ℝ)) N = (N : ℝ) := by
  change sectorAdsorptionRate L S (fun _ ↦ (1 : ℝ)) N = (N : ℝ)
  rw [sectorAdsorptionRate_const hS 1 hN, mul_one]

/-- Under homogeneous Langmuir kinetics ($\alpha_i = \alpha$, $\beta_i = 1$), the unnormalized
sector weights are given by the binomial formula $p_N = \binom{L}{N} \alpha^N$. -/
theorem sectorWeight_homogeneous {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α : ℝ)
    {N : ℕ} (hN : N ≤ L) :
    sectorWeight L S (fun _ ↦ α) (fun _ ↦ (1 : ℝ)) N = (L.choose N : ℝ) * α ^ N := by
  induction N with
  | zero => simp
  | succ K ih =>
    have hK : K ≤ L := by omega
    rw [sectorWeight_succ, ih hK,
      sectorAdsorptionRate_const hS α le_rfl,
      sectorAdsorptionRate_const hS α hK,
      sectorDesorptionRate_const_one hS hN]
    have hchoose : (L.choose (K + 1) * (K + 1) : ℕ) = L.choose K * (L - K) :=
      Nat.choose_succ_right_eq L K
    have hchooseR :
        (L.choose (K + 1) : ℝ) * ((K + 1 : ℕ) : ℝ) =
          (L.choose K : ℝ) * ((L - K : ℕ) : ℝ) := by
      exact_mod_cast hchoose
    have hsub : (L : ℝ) * α - (K : ℝ) * α = ((L - K : ℕ) : ℝ) * α := by
      rw [Nat.cast_sub hK]
      ring
    have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hsub, mul_div_assoc', div_eq_iff hK1]
    calc
      (L.choose K : ℝ) * α ^ K * (((L - K : ℕ) : ℝ) * α)
        = ((L.choose K : ℝ) * ((L - K : ℕ) : ℝ)) * α ^ (K + 1) := by
          rw [pow_succ]
          ring
      _ = ((L.choose (K + 1) : ℝ) * ((K + 1 : ℕ) : ℝ)) * α ^ (K + 1) := by
          rw [← hchooseR]
      _ = (L.choose (K + 1) : ℝ) * α ^ (K + 1) * ((K + 1 : ℕ) : ℝ) := by ring

/-- Under homogeneous Langmuir kinetics ($\alpha_i = \alpha$, $\beta_i = 1$), the partition sum
of sector weights is $\sum_{N=0}^L p_N = (1 + \alpha)^L$. -/
theorem sum_sectorWeight_homogeneous {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α : ℝ) :
    ∑ N ∈ Finset.range (L + 1), sectorWeight L S (fun _ ↦ α) (fun _ ↦ (1 : ℝ)) N =
      (1 + α) ^ L := by
  have hbinom := add_pow α (1 : ℝ) L
  rw [add_comm α 1] at hbinom
  rw [hbinom]
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  rw [Finset.mem_range] at hN
  rw [sectorWeight_homogeneous hS α (Nat.le_of_lt_succ hN), one_pow, mul_one, mul_comm]

/-- Homogeneous Langmuir kinetics leading-order stationary state formula:
$\lvert S \rangle = \frac{1}{(1 + \alpha)^L} \sum_{N=0}^L \binom{L}{N} \alpha^N \lvert S_N \rangle$.
-/
theorem leadingStationaryState_homogeneous {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α : ℝ) :
    leadingStationaryState L S (fun _ ↦ α) (fun _ ↦ (1 : ℝ)) =
      ((1 + α) ^ L)⁻¹ • ∑ N ∈ Finset.range (L + 1), ((L.choose N : ℝ) * α ^ N) • S N := by
  rw [leadingStationaryState_def, sum_sectorWeight_homogeneous hS α]
  congr 1
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  rw [Finset.mem_range] at hN
  rw [sectorWeight_homogeneous hS α (Nat.le_of_lt_succ hN)]

/-! ### Effective birth-death Markov matrix on particle-number sectors -/

/-- The $(L + 1) \times (L + 1)$ effective Markov generator matrix
$(M^{\mathrm{eff}})_{N, M} = \langle L_N \vert H \vert S_M \rangle$ describing the
induced birth-death random walk on the particle-number sectors $0, \dots, L$. -/
def effectiveSectorMatrix (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  fun N M ↦ stateInner (leftSectorVec L N.1) (adDesorpGenerator L α β (S M.1))

theorem effectiveSectorMatrix_def (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ) :
    effectiveSectorMatrix L S α β =
      fun N M ↦ stateInner (leftSectorVec L N.1) (adDesorpGenerator L α β (S M.1)) := rfl

@[simp, grind =]
theorem effectiveSectorMatrix_apply (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ)
    (N M : Fin (L + 1)) :
    effectiveSectorMatrix L S α β N M =
      stateInner (leftSectorVec L N.1) (adDesorpGenerator L α β (S M.1)) := rfl

/-- Subdiagonal entries $(N = M + 1)$ of the effective sector Markov matrix equal the particle
creation rate $A_L - A_{N-1} = A_L - A_M$. -/
theorem effectiveSectorMatrix_subDiagonal {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ)
    (N M : Fin (L + 1)) (hNM : N.1 = M.1 + 1) :
    effectiveSectorMatrix L S α β N M =
      sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α M.1 := by
  have h1 : 1 ≤ N.1 := by omega
  have hNL : N.1 ≤ L := Nat.le_of_lt_succ N.2
  have hM : M.1 = N.1 - 1 := by omega
  rw [effectiveSectorMatrix_apply, hM,
    stateInner_leftSectorVec_adDesorpGenerator_pred hS α β h1 hNL]

/-- Diagonal entries $(N = M)$ of the effective sector Markov matrix equal the total escape rate
$-(A_L - A_N + B_N)$. -/
theorem effectiveSectorMatrix_diag {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ)
    (N : Fin (L + 1)) :
    effectiveSectorMatrix L S α β N N =
      -(sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α N.1 +
        sectorDesorptionRate L S β N.1) := by
  exact stateInner_leftSectorVec_adDesorpGenerator_self hS α β (Nat.le_of_lt_succ N.2)

/-- Superdiagonal entries $(M = N + 1)$ of the effective sector Markov matrix equal the particle
annihilation rate $B_{N+1} = B_M$. -/
theorem effectiveSectorMatrix_superDiagonal {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ)
    (N M : Fin (L + 1)) (hNM : N.1 + 1 = M.1) :
    effectiveSectorMatrix L S α β N M = sectorDesorptionRate L S β M.1 := by
  have hNL : N.1 + 1 ≤ L := by omega
  rw [effectiveSectorMatrix_apply, ← hNM,
    stateInner_leftSectorVec_adDesorpGenerator_succ hS α β hNL]

/-- Entries of the effective sector Markov matrix outside the tridiagonal band vanish. -/
theorem effectiveSectorMatrix_eq_zero_of_ne {L : ℕ} {M₀ : StateSpace L →ₗ[ℝ] StateSpace L}
    {S : ℕ → StateSpace L} (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ)
    (N M : Fin (L + 1)) (h1 : N.1 ≠ M.1 - 1) (h2 : N.1 ≠ M.1) (h3 : N.1 ≠ M.1 + 1) :
    effectiveSectorMatrix L S α β N M = 0 :=
  stateInner_leftSectorVec_adDesorpGenerator_eq_zero_of_ne
    (hS.mem_sector M.1 (Nat.le_of_lt_succ M.2)) h1 h2 h3 α β

/-- Every column of `effectiveSectorMatrix L S α β` sums to zero. -/
theorem sum_col_effectiveSectorMatrix_eq_zero (L : ℕ) (S : ℕ → StateSpace L) (α β : Fin L → ℝ)
    (M : Fin (L + 1)) :
    ∑ N : Fin (L + 1), effectiveSectorMatrix L S α β N M = 0 := by
  simp only [effectiveSectorMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun n ↦ stateInner (leftSectorVec L n) (adDesorpGenerator L α β (S M.1))),
    ← totalProb_eq_sum_stateInner_leftSectorVec,
    totalProb_adDesorpGenerator_eq_zero]

/-- Action of `effectiveSectorMatrix L S α β` on a sector weight vector `p : ℕ → ℝ` restricted to
`Fin (L + 1)`. -/
theorem mulVec_effectiveSectorMatrix_comp_apply (L : ℕ) (S : ℕ → StateSpace L)
    (α β : Fin L → ℝ) (p : ℕ → ℝ) (N : Fin (L + 1)) :
    Matrix.mulVec (effectiveSectorMatrix L S α β) (fun M : Fin (L + 1) ↦ p M.1) N =
      stateInner (leftSectorVec L N.1)
        (adDesorpGenerator L α β (∑ M ∈ Finset.range (L + 1), p M • S M)) := by
  simp only [Matrix.mulVec, dotProduct, effectiveSectorMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ stateInner (leftSectorVec L N.1) (adDesorpGenerator L α β (S m)) * p m),
    map_sum, stateInner_sum_right]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, stateInner_smul_right, mul_comm]

/-- A sector distribution $\tilde{p}_N = p(N)$ ($0 \le N \le L$) is a stationary state of the
effective birth-death Markov matrix $M^{\mathrm{eff}}$ if and only if it satisfies the two-term
detailed-balance recursion $B_N \tilde{p}_N = (A_L - A_{N-1}) \tilde{p}_{N-1}$ for all
$1 \le N \le L$. -/
theorem mulVec_effectiveSectorMatrix_comp_eq_zero_iff {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) (p : ℕ → ℝ) :
    Matrix.mulVec (effectiveSectorMatrix L S α β) (fun M : Fin (L + 1) ↦ p M.1) = 0 ↔
      ∀ N ∈ Finset.Icc 1 L,
        sectorDesorptionRate L S β N * p N =
          (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) * p (N - 1) := by
  rw [funext_iff]
  simp only [Pi.zero_apply, mulVec_effectiveSectorMatrix_comp_apply]
  have hfin :
      (∀ N : Fin (L + 1),
        stateInner (leftSectorVec L N.1)
          (adDesorpGenerator L α β (∑ M ∈ Finset.range (L + 1), p M • S M)) = 0) ↔
      (∀ N ≤ L,
        stateInner (leftSectorVec L N)
          (adDesorpGenerator L α β (∑ M ∈ Finset.range (L + 1), p M • S M)) = 0) := by
    constructor
    · intro h N hN
      exact h ⟨N, Nat.lt_succ_of_le hN⟩
    · intro h N
      exact h N.1 (Nat.le_of_lt_succ N.2)
  rw [hfin, forall_stateInner_adDesorpGenerator_eq_zero_iff_recursion hS α β p]
  refine forall₂_congr fun N _ ↦ ?_
  exact eq_comm

/-- Direct characterization of stationary vectors $\tilde{p} : \mathrm{Fin}\,(L + 1) \to \mathbb{R}$
of the effective sector Markov matrix $M^{\mathrm{eff}} \tilde{p} = 0$ by the two-term recursion
$B_N \tilde{p}_N = (A_L - A_{N-1}) \tilde{p}_{N-1}$. -/
theorem mulVec_effectiveSectorMatrix_eq_zero_iff {L : ℕ}
    {M₀ : StateSpace L →ₗ[ℝ] StateSpace L} {S : ℕ → StateSpace L}
    (hS : IsSectorStationaryFamily L M₀ S) (α β : Fin L → ℝ) (p : Fin (L + 1) → ℝ) :
    Matrix.mulVec (effectiveSectorMatrix L S α β) p = 0 ↔
      ∀ (N : ℕ) (h1 : 1 ≤ N) (hN : N ≤ L),
        sectorDesorptionRate L S β N * p ⟨N, Nat.lt_succ_of_le hN⟩ =
          (sectorAdsorptionRate L S α L - sectorAdsorptionRate L S α (N - 1)) *
            p ⟨N - 1, by omega⟩ := by
  let pNat : ℕ → ℝ := fun n ↦ if h : n < L + 1 then p ⟨n, h⟩ else 0
  have hp : p = fun M : Fin (L + 1) ↦ pNat M.1 := by
    ext M
    dsimp [pNat]
    split_ifs with h
    · rfl
    · exact False.elim (h M.2)
  rw [hp, mulVec_effectiveSectorMatrix_comp_eq_zero_iff hS α β pNat]
  constructor
  · intro h N h1 hN
    have hmem : N ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨h1, hN⟩
    have hstep := h N hmem
    have hlt1 : N < L + 1 := Nat.lt_succ_of_le hN
    have hlt2 : N - 1 < L + 1 := by omega
    simpa [pNat, hlt1, hlt2] using hstep
  · intro h N hmem
    rw [Finset.mem_Icc] at hmem
    have hlt1 : N < L + 1 := Nat.lt_succ_of_le hmem.2
    have hlt2 : N - 1 < L + 1 := by omega
    simpa [pNat, hlt1, hlt2] using h N hmem.1 hmem.2

end

end Papers.arxiv_2406_02675
